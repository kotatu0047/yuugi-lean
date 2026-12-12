import CardGen.Next.Continuous
import CardGen.Next.WellFormed

/-!
# 版 12：ターンのある対戦（段階 5a・5b）

`ルール設計メモ.md` の「ターンの定義」のうち、シーケンス・基本アクション・優先権・攻撃の部分。
効果の発動・スタック・誘発の待ちは段階 5c で足す。

- 1ターンは、ルールの `turn`（シーケンスの並び `Phase` の列）を先頭から順に進む
- シーケンスに入ると、その始めの基本アクション（ドロー）を行う（発生条件を満たすものだけ。例：先攻の最初のターンは引かない）
- ターンプレイヤーは、優先権を持つとき、今のシーケンスの任意の基本アクションを行える（発生条件と回数の上限の範囲で）。
  回数は、基本アクションの物理名ごとに、ターンかシーケンスで数える
- 次のシーケンスへ進む（`advance`）のはターンプレイヤーで、優先権を持ち、攻撃の途中でなく、今のシーケンスの終わりの
  基本アクション（手札の上限）を満たしているときだけ。最後のシーケンスを終えると、ダメージと一時的な補正を消し、
  相手のターンになる
- 優先権：動いた本人が持ち続ける。パスすると相手に移る。両者が続けてパスしたら、攻撃の途中なら攻撃の次の区切りに進み、
  そうでなければ何も起きない。どのあとも、優先権はターンプレイヤーに戻る

攻撃（段階 5b）：
- 攻撃は基本アクションの1つ（`BasicKind.attack`）。発生条件と回数の上限はほかの基本アクションと同じ。それに加えて、
  ユニット1枚につき1ターンに1回（`TurnInfo.attacked`）
- 宣言（`Move.attack`）：攻撃するのは、「フィールド上」の表側表示のユニット（`attackTaps` なら、タップしていないもの。
  宣言でタップする）。遊戯王式は、相手のユニットを選ぶか、相手にユニットがなければ直接攻撃する。MTG 式は、相手を選ばない
- 宣言のあとは応答の区切り（段階 5c で効果の発動を入れる）。両者が続けてパスしたら：
  - 遊戯王式：戦闘の結果（`duelOps`）
  - MTG 式：攻撃されたプレイヤーに優先権が移り、ブロックするユニットを選ぶ（`Move.block`）と戦闘の結果（`blockOps`）
    と状態の確認（`sweep`）
- 攻撃したユニットや攻撃されたユニットが、結果の前にフィールドを離れていたら、何も起きない

証明：
- `TReachable.flows`：対戦のどの盤面も、カードの流れを守る。ここから、カードはデッキの並べ替え（`TReachable.cards_perm`）、
  デッキは開始時のデッキの後ろの部分（`TReachable.deck_suffix`）、が出る
- `TReachable.uses_le`：どの基本アクションも、決めた回数を超えて実行されない（今の版の `summons_le`・`placed_le` に当たる）
- `TReachable.attacked_nodup`：どのユニットも、1ターンに2回は攻撃しない（今の版の `attacked_bagLe` に当たる）
-/

namespace CardGen.Next

/-- 攻撃したユニットの見分け方：置かれたゾーンとマスとカード -/
structure UnitKey where
  zone : Nat
  cell : Nat
  card : Card
deriving Repr, DecidableEq

def Slot.key (sl : Slot) : UnitKey := ⟨sl.zone, sl.cell, sl.card⟩

/-- フィールドで、見分け方 `key` のカードの位置とカード -/
def locate (l : List Slot) (key : UnitKey) : Option (Nat × Slot) :=
  (l.zipIdx.find? (·.1.key == key)).map fun x => (x.2, x.1)

/-- 途中の攻撃 -/
structure Attack where
  /-- 攻撃するユニット（ターンプレイヤーのフィールド） -/
  attacker : UnitKey
  /-- 攻撃されるユニット（相手のフィールド。`none` なら直接攻撃か、MTG 式） -/
  target : Option UnitKey
  /-- MTG 式で、ブロックを選ぶところか -/
  blockStep : Bool := false
deriving Repr, DecidableEq

/-- スタックに積まれた、発動した効果 -/
structure StackItem where
  /-- 発動したプレイヤー -/
  p : PlayerId
  card : Card
  /-- 発動したカード（発動したときのフィールドのカード） -/
  key : UnitKey
  /-- カードの何番目の効果か -/
  eff : Nat
  /-- 選んだ対象（プレイヤーとカード） -/
  target : Option (PlayerId × UnitKey)
  /-- 解決するときに、発動した人が選ぶもの（召喚するカードとマス・捨てるカード） -/
  picks : List Op
deriving Repr, DecidableEq

/-- 誘発して、解決を待っている効果 -/
structure Pending where
  /-- 効果の持ち主 -/
  p : PlayerId
  card : Card
  /-- 誘発したときにフィールドにあったなら、そのカード -/
  key : Option UnitKey
  /-- カードの何番目の効果か -/
  eff : Nat
deriving Repr, DecidableEq

/-- ターンの情報 -/
structure TurnInfo where
  /-- ターンプレイヤー -/
  tp : PlayerId
  /-- 何ターン目か（1 から） -/
  count : Nat := 1
  /-- ターンの流れの何番目のシーケンスか -/
  phase : Nat := 0
  /-- 優先権を持つプレイヤー -/
  prio : PlayerId
  /-- 直前の手がパスだったか -/
  passed : Bool := false
  /-- このターンに行った基本アクションの物理名 -/
  turnUses : List String := []
  /-- 今のシーケンスで行った基本アクションの物理名 -/
  seqUses : List String := []
  /-- このターンに攻撃したユニット -/
  attacked : List UnitKey := []
  /-- 途中の攻撃 -/
  attack : Option Attack := none
  /-- スタック（一番上が先頭） -/
  stack : List StackItem := []
  /-- 誘発して、解決を待っている効果（入った順） -/
  pending : List Pending := []
  /-- このターンの始めに、ターンプレイヤーが引くべきカードがデッキになかった（負け） -/
  decked : Bool := false
deriving Repr, DecidableEq

/-- ターンのある対戦の状態 -/
structure Match where
  g : State
  turn : TurnInfo

/-- 対戦の手 -/
inductive Move
  /-- ターンプレイヤーが、今のシーケンスの `i` 番目の任意の基本アクションを行う（選ぶものがあれば `o`） -/
  | basic (i : Nat) (o : Option Op)
  /-- ターンプレイヤーが、今のシーケンスの `i` 番目の攻撃の基本アクションで、フィールドの `k` 番目のユニットで攻撃する。
  遊戯王式なら `target` は相手のフィールドの攻撃するユニットの位置（`none` なら直接攻撃） -/
  | attack (i k : Nat) (target : Option Nat)
  /-- MTG 式で、攻撃されたプレイヤーが、フィールドの `js` 番目のユニットでブロックする（空ならブロックしない） -/
  | block (js : List Nat)
  /-- ターンプレイヤーが、今のシーケンスの `i` 番目の終わりの基本アクションのために、`o` を行う（手札を捨てる） -/
  | fulfill (i : Nat) (o : Op)
  /-- 優先権を持つプレイヤーがパスする -/
  | pass
  /-- ターンプレイヤーが次のシーケンスへ進む（最後のシーケンスなら、ターンを終える） -/
  | advance
  /-- `p`（優先権を持つプレイヤー）が、フィールドの `k` 番目のカードの `e` 番目の効果を発動する。`target`：対象の位置。
  `cost`：コストのために選ぶもの。`picks`：解決するときに選ぶもの -/
  | activate (p : PlayerId) (k e : Nat) (target : Option (PlayerId × Nat)) (cost picks : List Op)
  /-- 待ちの `i` 番目の誘発した効果を解決する（`skip`：行わない。`target`：対象の位置。`picks`：コストと解決で選ぶもの） -/
  | trigger (i : Nat) (skip : Bool) (target : Option (PlayerId × Nat)) (picks : List Op)
deriving Repr, DecidableEq

/-! ## 基本アクションの意味 -/

def TurnCond.holds (t : TurnInfo) : TurnCond → Bool
  | .always => true
  | .notFirstTurn => t.count != 1

/-- 回数の上限の範囲か -/
def Limit.allows (t : TurnInfo) (id : String) : Option Limit → Bool
  | none => true
  | some ⟨n, .turn⟩ => decide (t.turnUses.count id < n)
  | some ⟨n, .sequence⟩ => decide (t.seqUses.count id < n)

/-- 種類 `ks`（空ならどれでも）のカードか -/
def Rules.kindIn (r : Rules) (ks : List String) (c : Card) : Bool :=
  ks.isEmpty || ((r.kindOf? c).map ks.contains).getD false

/-- プレイヤーのパラメータの値（なければ 0） -/
def PState.param (s : PState) (id : String) : Int := ((s.params.find? (·.param == id)).map (·.value)).getD 0

/-- 基本アクションを、プレイヤー `p` が盤面 `g` で、選んだもの `o` で行うときの `Op` の列（できなければ `none`）。
攻撃は `Move.attack` で行う -/
def BasicKind.ops? (r : Rules) (g : State) (p : PlayerId) (o : Option Op) : BasicKind → Option (List Op)
  | .draw n => some (List.replicate n (.draw p))
  | .summon ks cost =>
    match o with
    | some (.summon q c i j up) =>
      if q == p && r.kindIn ks c && (Op.summon q c i j up).ok r g then
        match cost with
        | none => some [.summon q c i j up]
        | some (cp, pp) =>
          let v := (c.param? cp).getD 0
          if v ≤ (g p).param pp then some [.summon q c i j up, .addPlayer p pp (-v)] else none
      else none
    | _ => none
  | .discardTo lim =>
    match o with
    | some (.discard q c) =>
      if q == p && decide (lim < (g p).hand.length) && (Op.discard q c).ok r g then some [.discard q c] else none
    | _ => none
  | .tapFor ks pp n =>
    match o with
    | some (.setTapped q [k] true) =>
      match (g p).field[k]? with
      | some sl =>
        if q == p && sl.faceUp && !sl.tapped && r.onFieldZone sl.zone && r.kindIn ks sl.card then
          some [.setTapped q [k] true, .addPlayer p pp n]
        else none
      | none => none
    | _ => none
  | .attack => none

/-- 終わりの基本アクションを満たしているか（手札が上限以下） -/
def BasicKind.done (g : State) (p : PlayerId) : BasicKind → Bool
  | .discardTo lim => decide ((g p).hand.length ≤ lim)
  | _ => true

/-! ## 効果の取り出しと、出来事の見方 -/

/-- カードの `e` 番目の、発動する効果 -/
def Card.activated? (c : Card) (e : Nat) : Option (Option Event × List Act × List Act) :=
  match c.effects[e]? with
  | some (.activated w cost acts) => some (w, cost, acts)
  | _ => none

/-- カードの `e` 番目の、誘発する効果 -/
def Card.triggered? (c : Card) (e : Nat) : Option (Event × Bool × List Act × List Act) :=
  match c.effects[e]? with
  | some (.triggered on opt cost acts) => some (on, opt, cost, acts)
  | _ => none

/-- 効果を出したもの：持ち主 `p`、効果を持つカード `key`（フィールドにあれば）、対象 `target` -/
def srcFor (r : Rules) (g : State) (p : PlayerId) (key : Option UnitKey) (target : Option (PlayerId × UnitKey)) : Src :=
  let here := key.bind fun k => locate (g p).field k
  { p, self := here.map fun x => (p, x.1), cell := here.bind fun x => r.cellOf p x.2,
    target := target.bind fun x => (locate (g x.1).field x.2).map fun y => (x.1, y.1) }

/-- 出来事のカードを、効果を出したもの `src` から見た情報（自分自身かどうかは `isSelf` で与える） -/
def evView (r : Rules) (q : PlayerId) (sl : Slot) (src : Src) (isSelf : Bool) : View :=
  { sl.view r q 0 src with isSelf, isTarget := false }

/-- 出来事が条件に合うか（`key`：効果を持つカード） -/
def Event.matchEv (r : Rules) (src : Src) (key : Option UnitKey) : Event → Ev → Bool
  | .summoned sel, .summoned q sl => sel.matches (evView r q sl src (key == some sl.key))
  | .sentToGrave sel, .sentToGrave q sl => sel.matches (evView r q sl src (key == some sl.key))
  | .attackDeclared sel, .attackDeclared q sl => sel.matches (evView r q sl src (key == some sl.key))
  | .sequenceStart s, .sequenceStart q s' => q == src.p && s == s'
  | _, _ => false

/-- カード `c`（持ち主 `q`、フィールドにあれば `key`）の誘発する効果のうち、出来事 `evs` で誘発するもの -/
def cardTriggers (r : Rules) (g : State) (evs : List Ev) (q : PlayerId) (c : Card) (key : Option UnitKey) :
    List Pending :=
  (List.range c.effects.length).filterMap fun i =>
    match c.triggered? i with
    | some (on, _, _, _) => if evs.any (on.matchEv r (srcFor r g q key none) key) then some ⟨q, c, key, i⟩ else none
    | none => none

/-- 出来事 `evs` で誘発する効果（ターンプレイヤー `tp` のものが先）。誘発するのは、フィールドの表側表示のカードと、
フィールドから墓地へ送られたカード -/
def triggersFor (r : Rules) (g : State) (tp : PlayerId) (evs : List Ev) : List Pending :=
  if evs.isEmpty then [] else
  [tp, !tp].flatMap fun q =>
    let here := ((g q).field.zipIdx.filter fun x => x.1.faceUp && !g.negatedAt r q x.2).map
      fun x => (x.1.card, some x.1.key)
    let gone := evs.filterMap fun
      | .sentToGrave q' sl => if q' == q then some (sl.card, some sl.key) else none
      | _ => none
    (here ++ gone).flatMap fun x => cardTriggers r g evs q x.1 x.2

/-- 出来事のあと：誘発した効果を待ちに加える -/
def Match.finish (r : Rules) (m : Match) (evs : List Ev) : Match :=
  { m with turn := { m.turn with pending := m.turn.pending ++ triggersFor r m.g m.turn.tp evs } }

/-! ## 対戦の進行 -/

/-- 今のシーケンスに入ったときの盤面：始めの基本アクション（ドロー）のうち、発生条件を満たすものを行い、
シーケンスの始めの出来事を起こす -/
def Match.enter (r : Rules) (m : Match) : Match :=
  match r.turn[m.turn.phase]? with
  | some ph =>
    let os := (ph.atStart.filter (·.cond.holds m.turn)).flatMap fun a => (a.kind.ops? r m.g m.turn.tp none).getD []
    let t : TurnInfo := { m.turn with decked := m.turn.decked || decide ((m.g m.turn.tp).deck.length < os.length) }
    Match.finish r { g := Op.applyAll os m.g, turn := t } [.sequenceStart m.turn.tp ph.seq]
  | none => m

/-- 対戦の始め：デッキ `decks`、先攻 `first`。どちらも初期手札を引き、先攻の最初のシーケンスに入る -/
def Match.start (r : Rules) (decks : PlayerId → List Card) (first : PlayerId) : Match :=
  Match.enter r
    { g := Op.applyAll (List.replicate r.handSize (.draw true) ++ List.replicate r.handSize (.draw false))
        (State.mk' fun q => r.startState (decks q)),
      turn := { tp := first, prio := first } }

/-- 基本アクション `a` を行ったことを記録する -/
def TurnInfo.use (t : TurnInfo) (a : BasicAction) : TurnInfo :=
  { t with turnUses := a.name.id :: t.turnUses, seqUses := a.name.id :: t.seqUses, passed := false }

/-- スタックも攻撃もない（ターンプレイヤーが基本アクションを行い、シーケンスを進められる） -/
def TurnInfo.open (t : TurnInfo) : Bool := t.prio == t.tp && t.attack.isNone && t.stack.isEmpty

/-- 基本アクション `a` を今行えるか（優先権・スタックも攻撃もない・発生条件・回数の上限） -/
def TurnInfo.canUse (t : TurnInfo) (a : BasicAction) : Bool :=
  t.open && a.cond.holds t && Limit.allows t a.name.id a.limit

/-- 今のシーケンスの `i` 番目の任意の基本アクション -/
def Match.action? (r : Rules) (m : Match) (i : Nat) : Option BasicAction :=
  (r.turn[m.turn.phase]?).bind (·.actions[i]?)

/-- 任意の基本アクション（攻撃以外） -/
def Match.basic? (r : Rules) (m : Match) (i : Nat) (o : Option Op) : Option Match :=
  match m.action? r i with
  | none => none
  | some a =>
    if m.turn.canUse a && !m.g.forbidsAction r m.turn.tp a.name.id then
      match a.kind.ops? r m.g m.turn.tp o with
      | some os =>
        let x := Op.applyAllEv r os m.g
        some (Match.finish r { g := x.1, turn := m.turn.use a } x.2)
      | none => none
    else none

/-- 遊戯王式の攻撃の相手として選べるか -/
def Match.attackTargetOK (r : Rules) (m : Match) : Option Nat → Bool
  | none => r.combat == .block || (m.g (!m.turn.tp)).field.all (!r.isUnit ·)
  | some j => r.combat == .duel && (((m.g (!m.turn.tp)).field[j]?).map r.isUnit).getD false

/-- 攻撃の宣言 -/
def Match.declare? (r : Rules) (m : Match) (i k : Nat) (t : Option Nat) : Option Match :=
  match m.action? r i, (m.g m.turn.tp).field[k]? with
  | some a, some sl =>
    if a.kind == .attack && m.turn.canUse a && !m.g.forbidsAction r m.turn.tp a.name.id && r.isUnit sl && sl.faceUp && !m.turn.attacked.contains sl.key &&
        (!r.attackTaps || !sl.tapped) && m.attackTargetOK r t then
      let tk := t.bind fun j => ((m.g (!m.turn.tp)).field[j]?).map Slot.key
      let tu : TurnInfo := { m.turn.use a with attacked := sl.key :: m.turn.attacked, attack := some ⟨sl.key, tk, false⟩ }
      let g' := Op.applyAll (if r.attackTaps then [.setTapped m.turn.tp [k] true] else []) m.g
      some (Match.finish r { g := g', turn := tu } [.attackDeclared m.turn.tp sl])
    else none
  | _, _ => none

/-- 遊戯王式の攻撃の結果の盤面と出来事 -/
def Match.duelResult (r : Rules) (m : Match) (atk : Attack) : State × List Ev :=
  match locate (effState r m.g m.turn.tp).field atk.attacker with
  | none => (m.g, [])
  | some (k, sl) =>
    match atk.target with
    | none => Op.applyAllEv r (duelOps r m.turn.tp k sl none) m.g
    | some tk =>
      match locate (effState r m.g (!m.turn.tp)).field tk with
      | none => (m.g, [])
      | some jt => Op.applyAllEv r (duelOps r m.turn.tp k sl (some jt)) m.g

/-- 状態の確認をして、出来事を加える -/
def sweepEv (r : Rules) (x : State × List Ev) : State × List Ev :=
  let y := Op.applyAllEv r (sweepOps r (effState r x.1)) x.1
  (y.1, x.2 ++ y.2)

/-- スタックの一番上を解決する -/
def Match.resolveTop (r : Rules) (m : Match) (it : StackItem) (rest : List StackItem) : Match :=
  let t : TurnInfo := { m.turn with stack := rest, prio := m.turn.tp, passed := false }
  match it.card.activated? it.eff with
  | none => { m with turn := t }
  | some (_, _, acts) =>
    let src := srcFor r m.g it.p (some it.key) it.target
    let live := match src.self with
      | some (q, k) => !m.g.negatedAt r q k
      | none => true
    let picks := if actsOK r src acts it.picks m.g then it.picks else []
    let x := if live then resolveActsEv r src acts picks m.g else (m.g, [])
    let consumed := ((r.typeOf? it.card).map (·.consumed)).getD false
    let y : State × List Ev :=
      match consumed, locate (x.1 it.p).field it.key with
      | true, some (k, _) =>
        let z := Op.applyAllEv r [.toGrave it.p [k]] x.1
        (z.1, x.2 ++ z.2)
      | _, _ => x
    let w := sweepEv r y
    Match.finish r { g := w.1, turn := t } w.2

/-- 両者が続けてパスしたあと：スタックがあれば一番上を解決し、攻撃の途中なら次の区切りへ、どちらでもなければ
何も起きない。どのあとも、優先権はターンプレイヤーに戻る（MTG 式のブロックでは、攻撃されたプレイヤーに移る） -/
def Match.afterPasses (r : Rules) (m : Match) : Option Match :=
  match m.turn.stack with
  | it :: rest => some (m.resolveTop r it rest)
  | [] =>
    match m.turn.attack with
    | none => some { m with turn := { m.turn with prio := m.turn.tp, passed := false } }
    | some atk =>
      if atk.blockStep then none
      else match r.combat with
        | .duel =>
          let x := sweepEv r (m.duelResult r atk)
          let t : TurnInfo := { m.turn with attack := none, prio := m.turn.tp, passed := false }
          some (Match.finish r { g := x.1, turn := t } x.2)
        | .block =>
          let t : TurnInfo := { m.turn with attack := some { atk with blockStep := true }, prio := !m.turn.tp, passed := false }
          some { m with turn := t }

/-- MTG 式のブロック -/
def Match.block? (r : Rules) (m : Match) (js : List Nat) : Option Match :=
  match m.turn.attack with
  | some atk =>
    if atk.blockStep && m.turn.prio == !m.turn.tp && js.Nodup then
      match locate (effState r m.g m.turn.tp).field atk.attacker,
          js.mapM fun j => ((effState r m.g (!m.turn.tp)).field[j]?).map (j, ·) with
      | some (k, sl), some bs =>
        if bs.all (fun x => r.isUnit x.2 && (!r.attackTaps || !x.2.tapped)) then
          let t : TurnInfo := { m.turn with attack := none, prio := m.turn.tp, passed := false }
          let x := sweepEv r (Op.applyAllEv r (blockOps r m.turn.tp k sl bs) m.g)
          some (Match.finish r { g := x.1, turn := t } x.2)
        else none
      | none, _ =>
        let t : TurnInfo := { m.turn with attack := none, prio := m.turn.tp, passed := false }
        some { m with turn := t }
      | _, none => none
    else none
  | none => none

/-- 終わりの基本アクションのために行う -/
def Match.fulfill? (r : Rules) (m : Match) (i : Nat) (o : Op) : Option Match :=
  match (r.turn[m.turn.phase]?).bind (·.atEnd[i]?) with
  | none => none
  | some a =>
    if m.turn.open then
      match a.kind.ops? r m.g m.turn.tp (some o) with
      | some os => some { g := Op.applyAll os m.g, turn := { m.turn with passed := false } }
      | none => none
    else none

/-- 次のシーケンスへ進む（最後のシーケンスなら、ターンを終える） -/
def Match.advance? (r : Rules) (m : Match) : Option Match :=
  match r.turn[m.turn.phase]? with
  | none => none
  | some ph =>
    if m.turn.open && ph.atEnd.all (·.kind.done m.g m.turn.tp) then
      if m.turn.phase + 1 < r.turn.length then
        let t : TurnInfo := { m.turn with phase := m.turn.phase + 1, seqUses := [], passed := false }
        some (Match.enter r { m with turn := t })
      else
        let t : TurnInfo := { tp := !m.turn.tp, count := m.turn.count + 1, prio := !m.turn.tp }
        some (Match.enter r { g := Op.applyAll [.clearTemp true, .clearTemp false] m.g, turn := t })
    else none

/-- 発動条件（攻撃の宣言時）を満たすか -/
def Match.whenOK (r : Rules) (m : Match) (src : Src) : Option Event → Bool
  | none => true
  | some (.attackDeclared sel) =>
    match m.turn.attack with
    | some atk =>
      !atk.blockStep &&
      match locate (m.g m.turn.tp).field atk.attacker with
      | some (_, sl) => sel.matches (evView r m.turn.tp sl src false)
      | none => false
    | none => false
  | some _ => false

/-- 発動したときの、効果を出したもの -/
def actSrc (r : Rules) (p : PlayerId) (k : Nat) (sl : Slot) (target : Option (PlayerId × Nat)) : Src :=
  { p, self := some (p, k), cell := r.cellOf p sl, target }

/-- 効果を発動できるか：優先権を持ち、いつでも発動できるカードでなければ自分のターンでスタックも攻撃もなく、
発動条件・対象・コストを満たす -/
def Match.canActivate (r : Rules) (m : Match) (p : PlayerId) (k : Nat) (sl : Slot) (w : Option Event)
    (cs acts : List Act) (target : Option (PlayerId × Nat)) (cost : List Op) : Bool :=
  p == m.turn.prio &&
    (((r.typeOf? sl.card).map (·.anytime)).getD false ||
      (p == m.turn.tp && m.turn.attack.isNone && m.turn.stack.isEmpty)) &&
    m.whenOK r (actSrc r p k sl target) w && targetOK r m.g (actSrc r p k sl target) acts &&
    actsOK r (actSrc r p k sl target) cs cost m.g && !m.g.negatedAt r p k && !m.g.forbidsActivate r p k sl

/-- 効果の発動：コストを払い、スタックに積む -/
def Match.activate? (r : Rules) (m : Match) (p : PlayerId) (k e : Nat) (target : Option (PlayerId × Nat))
    (cost picks : List Op) : Option Match :=
  match (m.g p).field[k]? with
  | none => none
  | some sl =>
    match sl.card.activated? e with
    | none => none
    | some (w, cs, acts) =>
      if m.canActivate r p k sl w cs acts target cost then
        let tk := target.bind fun x => ((m.g x.1).field[x.2]?).map fun y => (x.1, y.key)
        let x := resolveActsEv r (actSrc r p k sl target) cs cost m.g
        let t : TurnInfo := { m.turn with stack := ⟨p, sl.card, sl.key, e, tk, picks⟩ :: m.turn.stack, passed := false }
        some (Match.finish r { g := x.1, turn := t } x.2)
      else none

/-- 待ちの効果に対象があるか -/
def hasTarget (r : Rules) (g : State) (src : Src) (acts : List Act) : Bool :=
  [true, false].any fun q => (List.range (g q).field.length).any fun j => targetOK r g { src with target := some (q, j) } acts

/-- 待ちのうち、先に解決するプレイヤー（ターンプレイヤーの待ちがあればターンプレイヤー） -/
def TurnInfo.triggerFirst (t : TurnInfo) : PlayerId :=
  if t.pending.any (·.p == t.tp) then t.tp else !t.tp

/-- 行わないことを選べるか -/
def canSkip (r : Rules) (g : State) (src : Src) (opt : Bool) (cs acts : List Act) : Bool :=
  opt || (acts.findSome? Act.targetSel?).isSome && !hasTarget r g src acts || (cs ++ acts).any Act.picks

def TurnInfo.dropPending (t : TurnInfo) (i : Nat) : TurnInfo :=
  { t with pending := t.pending.eraseIdx i, passed := false }

/-- 待ちの `i` 番目の誘発した効果を解決する。解決するのは、ターンプレイヤーの待ちがあればそれ、なければ相手の待ち。
行わない（`skip`）を選べるのは、「〜できる」効果か、対象を選ぶのに対象がないか、発動した人が選ぶものがある効果 -/
def Match.trigger? (r : Rules) (m : Match) (i : Nat) (skip : Bool) (target : Option (PlayerId × Nat))
    (picks : List Op) : Option Match :=
  match m.turn.pending[i]? with
  | none => none
  | some pe =>
    match pe.card.triggered? pe.eff with
    | none => none
    | some (_, opt, cs, acts) =>
      if pe.p != m.turn.triggerFirst then none
      else if skip then
        if canSkip r m.g { srcFor r m.g pe.p pe.key none with target } opt cs acts then
          some { m with turn := m.turn.dropPending i }
        else none
      else if targetOK r m.g { srcFor r m.g pe.p pe.key none with target } acts &&
          actsOK r { srcFor r m.g pe.p pe.key none with target } (cs ++ acts) picks m.g then
        let x := sweepEv r (resolveActsEv r { srcFor r m.g pe.p pe.key none with target } (cs ++ acts) picks m.g)
        some (Match.finish r { g := x.1, turn := m.turn.dropPending i } x.2)
      else none

/-- 対戦が終わっている：どちらかのライフ（ライフの役割のパラメータ）が0以下か、ターンの始めにターンプレイヤーが
引くべきカードがデッキになかった -/
def Match.over (r : Rules) (m : Match) : Bool :=
  m.turn.decked ||
    match r.lifeParam? with
    | some id => decide ((m.g true).param id ≤ 0) || decide ((m.g false).param id ≤ 0)
    | none => false

/-- 1つの手を指したあとの対戦（指せない手なら `none`）。誘発の待ちがある間は、その解決しかできない -/
def Match.step? (r : Rules) (m : Match) : Move → Option Match
  | .trigger i skip target picks => if m.over r then none else m.trigger? r i skip target picks
  | mv =>
    if m.over r || !m.turn.pending.isEmpty then none else
    match mv with
    | .basic i o => m.basic? r i o
    | .attack i k t => m.declare? r i k t
    | .block js => m.block? r js
    | .fulfill i o => m.fulfill? r i o
    | .activate p k e target cost picks => m.activate? r p k e target cost picks
    | .pass =>
      if (m.turn.attack.map (·.blockStep)).getD false then none
      else if m.turn.passed then m.afterPasses r
      else some { m with turn := { m.turn with prio := !m.turn.prio, passed := true } }
    | .advance => m.advance? r
    | .trigger .. => none

/-- 対戦の始めから、手を指して到達できる -/
inductive TReachable (r : Rules) (decks : PlayerId → List Card) (first : PlayerId) : Match → Prop
  | start : TReachable r decks first (Match.start r decks first)
  | step {m m' : Match} {mv : Move} : TReachable r decks first m → m.step? r mv = some m' →
      TReachable r decks first m'

/-! ## 不変条件

1つの手で守られる性質をまとめて扱う：
- カードの流れ（`Flows`）
- 回数の上限と、攻撃したユニットに重なりがないこと（`TurnOK`）
- 待ちには、カードの誘発する効果だけが入る（`PendOK`）
-/

theorem Rules.mem_allActions {r : Rules} {ph : Phase} (hph : ph ∈ r.turn) {a : BasicAction} (ha : a ∈ ph.actions) :
    a ∈ r.allActions := by
  simp only [allActions, List.mem_flatMap, List.mem_append]
  exact ⟨ph, hph, .inl (.inr ha)⟩

theorem Match.action?_mem {r : Rules} {m : Match} {i : Nat} {a : BasicAction} (h : m.action? r i = some a) :
    a ∈ r.allActions := by
  unfold action? at h
  cases hph : r.turn[m.turn.phase]? with
  | none => simp [hph] at h
  | some ph =>
    simp only [hph, Option.bind_some] at h
    exact Rules.mem_allActions (List.mem_of_getElem? hph) (List.mem_of_getElem? h)

/-- 回数の上限を守っている -/
def UsesOK (r : Rules) (t : TurnInfo) : Prop :=
  ∀ a ∈ r.allActions, ∀ n,
    (a.limit = some ⟨n, .turn⟩ → t.turnUses.count a.name.id ≤ n) ∧
    (a.limit = some ⟨n, .sequence⟩ → t.seqUses.count a.name.id ≤ n)

theorem usesOK_empty (r : Rules) (t : TurnInfo) (h1 : t.turnUses = []) (h2 : t.seqUses = []) : UsesOK r t := by
  intro a _ n
  simp [h1, h2]

/-- 回数の上限の範囲で基本アクションを記録しても、上限を守る -/
theorem UsesOK.use {r : Rules} (wf : r.WellFormed) {t : TurnInfo} (hu : UsesOK r t) {a : BasicAction}
    (ha : a ∈ r.allActions) (hlim : Limit.allows t a.name.id a.limit = true) (t' : TurnInfo)
    (h1 : t'.turnUses = a.name.id :: t.turnUses) (h2 : t'.seqUses = a.name.id :: t.seqUses) : UsesOK r t' := by
  intro b hb n
  rw [h1, h2]
  by_cases hid : b.name.id = a.name.id
  · have hab : b = a := Rules.wf_actions wf b hb a ha hid
    subst hab
    constructor
    · intro hl
      rw [hl] at hlim
      simp only [Limit.allows, decide_eq_true_eq] at hlim
      simp only [List.count_cons_self]
      omega
    · intro hl
      rw [hl] at hlim
      simp only [Limit.allows, decide_eq_true_eq] at hlim
      simp only [List.count_cons_self]
      omega
  · have hne : (a.name.id == b.name.id) = false := by simp [Ne.symm hid]
    simp only [List.count_cons, hne]
    simpa using hu b hb n

theorem TurnInfo.canUse_allows {t : TurnInfo} {a : BasicAction} (h : t.canUse a = true) :
    Limit.allows t a.name.id a.limit = true := by
  simp only [canUse, Bool.and_eq_true] at h
  exact h.2

/-- 待ちの効果は、カードの誘発する効果 -/
def Pending.OK (x : Pending) : Prop := (x.card.triggered? x.eff).isSome

/-- ターンの情報の不変条件 -/
def TurnOK (r : Rules) (t : TurnInfo) : Prop := (r.WellFormed → UsesOK r t) ∧ t.attacked.Nodup ∧ ∀ x ∈ t.pending, x.OK

/-- 1つの手で守られること -/
def Good (r : Rules) (m m' : Match) : Prop := Flows m.g m'.g ∧ (TurnOK r m.turn → TurnOK r m'.turn)

/-- 回数・攻撃・待ちを変えない -/
theorem Good.same {r : Rules} {m m' : Match} (hf : Flows m.g m'.g) (h1 : m'.turn.turnUses = m.turn.turnUses)
    (h2 : m'.turn.seqUses = m.turn.seqUses) (h3 : m'.turn.attacked = m.turn.attacked)
    (h4 : ∀ x ∈ m'.turn.pending, x ∈ m.turn.pending) : Good r m m' := by
  refine ⟨hf, fun ⟨hu, ha, hp⟩ => ⟨?_, h3 ▸ ha, fun x hx => hp x (h4 x hx)⟩⟩
  intro wf a hb n
  rw [h1, h2]
  exact hu wf a hb n

theorem Good.trans {r : Rules} {m m' m'' : Match} (h₁ : Good r m m') (h₂ : Good r m' m'') : Good r m m'' :=
  ⟨h₁.1.trans h₂.1, fun h => h₂.2 (h₁.2 h)⟩

theorem cardTriggers_ok {r : Rules} {g : State} {evs : List Ev} {q : PlayerId} {c : Card} {key : Option UnitKey}
    {x : Pending} (hx : x ∈ cardTriggers r g evs q c key) : x.OK := by
  simp only [cardTriggers, List.mem_filterMap] at hx
  obtain ⟨i, -, hi⟩ := hx
  split at hi
  · rename_i on _ _ _ ht
    split at hi
    · cases hi
      simp [Pending.OK, ht]
    · simp at hi
  · simp at hi

theorem triggersFor_ok {r : Rules} {g : State} {tp : PlayerId} {evs : List Ev} {x : Pending}
    (hx : x ∈ triggersFor r g tp evs) : x.OK := by
  unfold triggersFor at hx
  split at hx
  · simp at hx
  · simp only [List.mem_flatMap] at hx
    obtain ⟨q, -, y, -, hy⟩ := hx
    exact cardTriggers_ok hy

/-- 誘発した効果を待ちに加えても、不変条件を守る -/
theorem Match.finish_good (r : Rules) (m : Match) (evs : List Ev) : Good r m (Match.finish r m evs) := by
  refine ⟨Flows.refl _, fun ⟨hu, ha, hp⟩ => ⟨hu, ha, ?_⟩⟩
  intro x hx
  simp only [finish, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · exact triggersFor_ok hx

theorem Match.finish_g (r : Rules) (m : Match) (evs : List Ev) : (Match.finish r m evs).g = m.g := rfl

/-- 盤面が `g'` になり、ターンの情報が `t'` になって、出来事 `evs` のあと -/
theorem Good.finish {r : Rules} {m m' : Match} {evs : List Ev}
    (h : Good r m m') : Good r m (Match.finish r m' evs) :=
  h.trans (Match.finish_good r _ evs)

theorem Match.enter_good (r : Rules) (m : Match) : Good r m (Match.enter r m) := by
  unfold enter
  split
  · refine Good.finish (Good.same ?_ rfl rfl rfl (fun _ h => h))
    exact Op.applyAll_flows _ _
  · exact ⟨Flows.refl _, id⟩

theorem sweepEv_flows (r : Rules) (x : State × List Ev) : Flows x.1 (sweepEv r x).1 := by
  simp only [sweepEv, Op.applyAllEv_fst]
  exact Op.applyAll_flows _ _

theorem Match.duelResult_flows (r : Rules) (m : Match) (atk : Attack) : Flows m.g (m.duelResult r atk).1 := by
  unfold duelResult
  split
  · exact Flows.refl _
  · split
    · rw [Op.applyAllEv_fst]; exact Op.applyAll_flows _ _
    · split
      · exact Flows.refl _
      · rw [Op.applyAllEv_fst]; exact Op.applyAll_flows _ _

theorem Match.basic?_good {r : Rules} {m m' : Match} {i : Nat} {o : Option Op}
    (h : m.basic? r i o = some m') : Good r m m' := by
  unfold basic? at h
  split at h; · simp at h
  rename_i a ha
  split at h
  · rename_i hc
    split at h
    · cases h
      refine Good.finish ⟨by rw [Op.applyAllEv_fst]; exact Op.applyAll_flows _ _, fun ⟨hu, hat, hp⟩ => ?_⟩
      simp only [Bool.and_eq_true] at hc
      exact ⟨fun wf => (hu wf).use wf (Match.action?_mem ha) (TurnInfo.canUse_allows hc.1) _ rfl rfl, hat, hp⟩
    · simp at h
  · simp at h

theorem Match.declare?_good {r : Rules} {m m' : Match} {i k : Nat} {t : Option Nat}
    (h : m.declare? r i k t = some m') : Good r m m' := by
  unfold declare? at h
  split at h
  · rename_i a sl ha hsl
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨-, hcan⟩, -⟩, -⟩, -⟩, hnot⟩, -⟩, -⟩ := hc
      refine Good.finish ⟨Op.applyAll_flows _ _, fun ⟨hu, hat, hp⟩ => ?_⟩
      refine ⟨fun wf => (hu wf).use wf (Match.action?_mem ha) (TurnInfo.canUse_allows hcan) _ rfl rfl, ?_, hp⟩
      exact List.nodup_cons.2 ⟨by simpa using hnot, hat⟩
    · simp at h
  · simp at h

theorem flows_ite_ev {g : State} (c : Bool) {x : State × List Ev} (h : Flows g x.1) :
    Flows g (if c then x else (g, [])).1 := by
  cases c
  · exact Flows.refl _
  · exact h

theorem Match.resolveTop_good (r : Rules) (m : Match) (it : StackItem) (rest : List StackItem) :
    Good r m (m.resolveTop r it rest) := by
  unfold resolveTop
  split
  · exact Good.same (Flows.refl _) rfl rfl rfl (fun _ h => h)
  · refine Good.finish (Good.same ?_ rfl rfl rfl (fun _ h => h))
    refine Flows.trans ?_ (sweepEv_flows r _)
    rename_i acts _
    have h1 := resolveActs_flows r (srcFor r m.g it.p (some it.key) it.target) acts
      (if actsOK r (srcFor r m.g it.p (some it.key) it.target) acts it.picks m.g then it.picks else []) m.g
    rw [← resolveActsEv_fst] at h1
    have h0 := flows_ite_ev (match (srcFor r m.g it.p (some it.key) it.target).self with
      | some (q, k) => !State.negatedAt r m.g q k
      | none => true) h1
    split
    · simp only [Op.applyAllEv_fst]
      exact h0.trans (Op.applyAll_flows _ _)
    · exact h0

theorem Match.afterPasses_good {r : Rules} {m m' : Match} (h : m.afterPasses r = some m') : Good r m m' := by
  unfold afterPasses at h
  split at h
  · cases h; exact m.resolveTop_good r _ _
  · split at h
    · cases h; exact Good.same (Flows.refl _) rfl rfl rfl (fun _ h => h)
    · split at h
      · simp at h
      · split at h
        · cases h
          refine Good.finish (Good.same ?_ rfl rfl rfl (fun _ h => h))
          exact (m.duelResult_flows r _).trans (sweepEv_flows r _)
        · cases h; exact Good.same (Flows.refl _) rfl rfl rfl (fun _ h => h)

theorem Match.block?_good {r : Rules} {m m' : Match} {js : List Nat} (h : m.block? r js = some m') : Good r m m' := by
  unfold block? at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          refine Good.finish (Good.same ?_ rfl rfl rfl (fun _ h => h))
          refine Flows.trans ?_ (sweepEv_flows r _)
          show Flows m.g (Op.applyAllEv r _ m.g).1
          rw [Op.applyAllEv_fst]; exact Op.applyAll_flows _ _
        · simp at h
      · cases h; exact Good.same (Flows.refl _) rfl rfl rfl (fun _ h => h)
      · simp at h
    · simp at h
  · simp at h

theorem Match.fulfill?_good {r : Rules} {m m' : Match} {i : Nat} {o : Op} (h : m.fulfill? r i o = some m') :
    Good r m m' := by
  unfold fulfill? at h
  split at h; · simp at h
  split at h
  · split at h
    · cases h; exact Good.same (Op.applyAll_flows _ _) rfl rfl rfl (fun _ h => h)
    · simp at h
  · simp at h

theorem Match.advance?_good {r : Rules} {m m' : Match} (h : m.advance? r = some m') : Good r m m' := by
  unfold advance? at h
  split at h; · simp at h
  split at h
  · split at h
    · cases h
      refine Good.trans ?_ (Match.enter_good r _)
      refine ⟨Flows.refl _, fun ⟨hu, hat, hp⟩ => ⟨fun wf a ha n => ⟨(hu wf a ha n).1, fun _ => by simp⟩, hat, hp⟩⟩
    · cases h
      refine Good.trans ?_ (Match.enter_good r _)
      exact ⟨Op.applyAll_flows _ _, fun _ => ⟨fun _ => usesOK_empty r _ rfl rfl, List.nodup_nil, fun _ h => by simp at h⟩⟩
  · simp at h

theorem Match.activate?_good {r : Rules} {m m' : Match} {p : PlayerId} {k e : Nat} {target : Option (PlayerId × Nat)}
    {cost picks : List Op} (h : m.activate? r p k e target cost picks = some m') : Good r m m' := by
  unfold activate? at h
  split at h; · simp at h
  split at h; · simp at h
  split at h
  · cases h
    refine Good.finish (Good.same ?_ rfl rfl rfl (fun _ h => h))
    show Flows m.g (resolveActsEv r _ _ cost m.g).1
    rw [resolveActsEv_fst]; exact resolveActs_flows _ _ _ _ _
  · simp at h

theorem Match.trigger?_good {r : Rules} {m m' : Match} {i : Nat} {skip : Bool} {target : Option (PlayerId × Nat)}
    {picks : List Op} (h : m.trigger? r i skip target picks = some m') : Good r m m' := by
  have hsub : ∀ x ∈ (m.turn.dropPending i).pending, x ∈ m.turn.pending :=
    fun _ hx => List.mem_of_mem_eraseIdx hx
  unfold trigger? at h
  split at h; · simp at h
  split at h; · simp at h
  split at h
  · simp at h
  · split at h
    · split at h
      · cases h; exact Good.same (Flows.refl _) rfl rfl rfl hsub
      · simp at h
    · split at h
      · cases h
        refine Good.finish (Good.same ?_ rfl rfl rfl hsub)
        refine Flows.trans ?_ (sweepEv_flows r _)
        rw [resolveActsEv_fst]; exact resolveActs_flows _ _ _ _ _
      · simp at h

theorem Match.step?_good {r : Rules} {m m' : Match} {mv : Move}
    (h : m.step? r mv = some m') : Good r m m' := by
  cases mv with
  | trigger i skip target picks =>
    simp only [step?] at h
    split at h; · simp at h
    exact Match.trigger?_good h
  | basic i o =>
    simp only [step?] at h
    split at h; · simp at h
    exact Match.basic?_good h
  | attack i k t =>
    simp only [step?] at h
    split at h; · simp at h
    exact Match.declare?_good h
  | block js =>
    simp only [step?] at h
    split at h; · simp at h
    exact Match.block?_good h
  | fulfill i o =>
    simp only [step?] at h
    split at h; · simp at h
    exact Match.fulfill?_good h
  | activate p k e target cost picks =>
    simp only [step?] at h
    split at h; · simp at h
    exact Match.activate?_good h
  | pass =>
    simp only [step?] at h
    split at h; · simp at h
    split at h
    · simp at h
    · split at h
      · exact Match.afterPasses_good h
      · cases h; exact Good.same (Flows.refl _) rfl rfl rfl (fun _ h => h)
  | advance =>
    simp only [step?] at h
    split at h; · simp at h
    exact Match.advance?_good h

/-- 対戦の始めの盤面（初期手札を引く前） -/
def Rules.initial (r : Rules) (decks : PlayerId → List Card) : State := State.mk' fun q => r.startState (decks q)

theorem TReachable.good {r : Rules} {decks : PlayerId → List Card} {first : PlayerId} {m : Match}
    (h : TReachable r decks first m) : Flows (r.initial decks) m.g ∧ TurnOK r m.turn := by
  induction h with
  | start =>
    have h1 : Good r ⟨r.initial decks, { tp := first, prio := first }⟩
        ⟨Op.applyAll (List.replicate r.handSize (.draw true) ++ List.replicate r.handSize (.draw false))
          (r.initial decks), { tp := first, prio := first }⟩ :=
      Good.same (Op.applyAll_flows _ _) rfl rfl rfl (fun _ h => h)
    have h0 : Good r ⟨r.initial decks, { tp := first, prio := first }⟩ (Match.start r decks first) :=
      h1.trans (Match.enter_good r _)
    exact ⟨h0.1, h0.2 ⟨fun _ => usesOK_empty r _ rfl rfl, List.nodup_nil, fun _ h => by simp at h⟩⟩
  | step _ hs ih =>
    have := Match.step?_good hs
    exact ⟨ih.1.trans this.1, this.2 ih.2⟩

/-! ## 性質 -/

/-- 対戦のどの盤面でも、各プレイヤーのカードすべては、開始時のデッキの並べ替え -/
theorem TReachable.cards_perm {r : Rules} {decks : PlayerId → List Card} {first : PlayerId}
    {m : Match} (h : TReachable r decks first m) (q : PlayerId) : (m.g q).cards.Perm (decks q) := by
  have := (h.good.1 q).1
  simpa [Rules.initial, Rules.startState, PState.cards] using this

/-- 1つの手の前後で、墓地は後ろに足されるだけ -/
theorem Match.step?_grave_prefix {r : Rules} {m m' : Match} {mv : Move}
    (h : m.step? r mv = some m') (q : PlayerId) : (m.g q).grave <+: (m'.g q).grave :=
  ((Match.step?_good h).1 q).2.1

/-- どの基本アクションも、決めた回数を超えて実行されない（ターンで数えるものも、シーケンスで数えるものも） -/
theorem TReachable.uses_le {r : Rules} (wf : r.WellFormed) {decks : PlayerId → List Card} {first : PlayerId}
    {m : Match} (h : TReachable r decks first m) : UsesOK r m.turn := h.good.2.1 wf

/-- どのユニットも、1ターンに2回は攻撃しない -/
theorem TReachable.attacked_nodup {r : Rules} {decks : PlayerId → List Card} {first : PlayerId}
    {m : Match} (h : TReachable r decks first m) : m.turn.attacked.Nodup := h.good.2.2.1

/-- 待ちに入るのは、カードの誘発する効果だけ（今の版の `pending_triggered`） -/
theorem TReachable.pending_triggered {r : Rules} {decks : PlayerId → List Card}
    {first : PlayerId} {m : Match} (h : TReachable r decks first m) :
    ∀ x ∈ m.turn.pending, ∃ on opt cost acts, x.card.triggered? x.eff = some (on, opt, cost, acts) := by
  intro x hx
  have := h.good.2.2.2 x hx
  simp only [Pending.OK] at this
  cases hc : x.card.triggered? x.eff with
  | none => simp [hc] at this
  | some v => exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, rfl⟩

/-- 待ちがあるうちは、待ちの解決しかできない（今の版の `step?_pending`） -/
theorem Match.step?_pending {r : Rules} {m : Match} (hp : m.turn.pending ≠ []) {mv : Move}
    (hmv : ∀ i skip target picks, mv ≠ .trigger i skip target picks) : m.step? r mv = none := by
  cases mv with
  | trigger i skip target picks => exact absurd rfl (hmv i skip target picks)
  | _ =>
    simp only [step?]
    have : (!m.turn.pending.isEmpty) = true := by simpa using hp
    simp [this]

/-- 発動できるのは優先権を持つプレイヤーだけ。基本アクション・攻撃・シーケンスを進めるのは、優先権を持つ
ターンプレイヤーだけ（今の版の `step?_prio`） -/
theorem Match.activate_prio {r : Rules} {m m' : Match} {p : PlayerId} {k e : Nat} {target : Option (PlayerId × Nat)}
    {cost picks : List Op} (h : m.step? r (.activate p k e target cost picks) = some m') : p = m.turn.prio := by
  simp only [step?] at h
  split at h; · simp at h
  unfold activate? at h
  split at h; · simp at h
  split at h; · simp at h
  split at h
  · rename_i hc
    simp only [canActivate, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1.1.1.1
  · simp at h

theorem TurnInfo.open_prio {t : TurnInfo} (h : t.open = true) : t.prio = t.tp := by
  simp only [TurnInfo.open, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem Match.basic_prio {r : Rules} {m m' : Match} {i : Nat} {o : Option Op}
    (h : m.step? r (.basic i o) = some m') : m.turn.prio = m.turn.tp := by
  simp only [step?] at h
  split at h; · simp at h
  unfold basic? at h
  split at h; · simp at h
  split at h
  · rename_i hc
    simp only [TurnInfo.canUse, Bool.and_eq_true] at hc
    exact TurnInfo.open_prio hc.1.1.1
  · simp at h

theorem Match.advance_prio {r : Rules} {m m' : Match} (h : m.step? r .advance = some m') :
    m.turn.prio = m.turn.tp := by
  simp only [step?] at h
  split at h; · simp at h
  unfold advance? at h
  split at h; · simp at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact TurnInfo.open_prio hc.1
  · simp at h

/-! ## ゲームの終わりと、ターンの終わり -/

/-- 対戦が終わったら、どの手も指せない（今の版の `step?_over`） -/
theorem Match.step?_over {r : Rules} {m : Match} (h : m.over r = true) (mv : Move) : m.step? r mv = none := by
  cases mv <;> simp [step?, h]

def Op.isDraw : Op → Bool
  | .draw _ => true
  | _ => false

theorem Op.run_draw_field (p : PlayerId) (s : PState) : (Op.run (.draw p) s).field = s.field := by
  simp only [Op.run]; split <;> rfl

theorem Op.run_draw_deck (p : PlayerId) (s : PState) : (Op.run (.draw p) s).deck = s.deck.tail := by
  simp only [Op.run]; split <;> simp_all

theorem Op.applyAll_cons (o : Op) (os : List Op) (g : State) : Op.applyAll (o :: os) g = Op.applyAll os (o.apply g) := rfl

theorem Op.applyAll_append (as bs : List Op) (g : State) :
    Op.applyAll (as ++ bs) g = Op.applyAll bs (Op.applyAll as g) := by
  simp [Op.applyAll, List.foldl_append]

/-- ドローだけの列は、フィールドを変えない -/
theorem Op.applyAll_draws_field {os : List Op} (h : ∀ o ∈ os, o.isDraw = true) (g : State) (q : PlayerId) :
    (Op.applyAll os g q).field = (g q).field := by
  induction os generalizing g with
  | nil => rfl
  | cons o os ih =>
    rw [Op.applyAll_cons, ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    have ho := h o (List.mem_cons_self ..)
    cases o <;> simp [Op.isDraw] at ho
    rcases Op.apply_at (.draw _) g q with he | he <;> rw [he]
    exact Op.run_draw_field _ _

/-- 引数なしで行える基本アクションは、ドローだけ -/
theorem BasicKind.ops?_none_draws (r : Rules) (g : State) (p : PlayerId) (k : BasicKind) :
    ∀ o ∈ (k.ops? r g p none).getD [], o.isDraw = true := by
  intro o ho
  cases k <;> simp [BasicKind.ops?] at ho
  rw [ho.2]; rfl

theorem Match.enter_tp (r : Rules) (m : Match) : (Match.enter r m).turn.tp = m.turn.tp := by
  unfold enter; split <;> rfl

theorem Match.enter_field (r : Rules) (m : Match) (q : PlayerId) : ((Match.enter r m).g q).field = (m.g q).field := by
  unfold enter
  split
  · rw [Match.finish_g]
    apply Op.applyAll_draws_field
    intro o ho
    simp only [List.mem_flatMap] at ho
    obtain ⟨a, -, ha⟩ := ho
    exact BasicKind.ops?_none_draws r m.g m.turn.tp a.kind o ha
  · rfl

/-- ターンが終わると、どのカードのダメージと一時的な補正も消えている（今の版の `endTurn_clean`） -/
theorem Match.endTurn_clean {r : Rules} {m m' : Match} (h : m.step? r .advance = some m')
    (htp : m'.turn.tp ≠ m.turn.tp) : ∀ q, ∀ sl ∈ (m'.g q).field, sl.damage = 0 ∧ sl.bonus = [] := by
  simp only [step?] at h
  split at h; · simp at h
  unfold advance? at h
  split at h; · simp at h
  split at h
  · split at h
    · cases h; rw [Match.enter_tp] at htp; exact absurd rfl htp
    · cases h
      intro q sl hsl
      rw [Match.enter_field] at hsl
      simp only [Op.applyAll_cons, Op.applyAll] at hsl
      cases q
      · simp [Op.apply, Op.player, State.set, Op.run, State.of, State.get] at hsl
        obtain ⟨a, -, rfl⟩ := hsl; exact ⟨rfl, rfl⟩
      · simp [Op.apply, Op.player, State.set, Op.run, State.of, State.get] at hsl
        obtain ⟨a, -, rfl⟩ := hsl; exact ⟨rfl, rfl⟩
  · simp at h

/-- シーケンスを進める（ターンを終える）とき、終わりの基本アクションの手札の上限は満たされている
（今の版の `endTurn_hand`） -/
theorem Match.advance_hand {r : Rules} {m m' : Match} (h : m.step? r .advance = some m') {ph : Phase}
    (hph : r.turn[m.turn.phase]? = some ph) : ∀ a ∈ ph.atEnd, ∀ n, a.kind = .discardTo n →
      (m.g m.turn.tp).hand.length ≤ n := by
  intro a ha n hk
  simp only [step?] at h
  split at h; · simp at h
  unfold advance? at h
  rw [hph] at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have := hc.2 a ha
    rw [hk] at this
    simpa [BasicKind.done] using this
  · simp at h

/-! ## デッキ -/

theorem Op.applyAll_draws_deck (n : Nat) (p q : PlayerId) (g : State) :
    (Op.applyAll (List.replicate n (.draw p)) g q).deck = if q = p then (g q).deck.drop n else (g q).deck := by
  induction n generalizing g with
  | zero => simp [Op.applyAll]
  | succ n ih =>
    rw [List.replicate_succ, Op.applyAll_cons, ih]
    by_cases hq : q = p
    · subst hq
      simp only [Op.apply, Op.player, State.set_same, ↓reduceIte, Op.run_draw_deck, List.drop_tail]
    · simp [hq, Op.apply, Op.player, State.set_other _ _ hq]

/-- 初期手札を引いたあとの盤面 -/
def Rules.drawn (r : Rules) (decks : PlayerId → List Card) : State :=
  Op.applyAll (List.replicate r.handSize (.draw true) ++ List.replicate r.handSize (.draw false)) (r.initial decks)

theorem Rules.drawn_deck (r : Rules) (decks : PlayerId → List Card) (q : PlayerId) :
    (r.drawn decks q).deck = (decks q).drop r.handSize := by
  unfold drawn
  rw [Op.applyAll_append, Op.applyAll_draws_deck, Op.applyAll_draws_deck]
  cases q <;> simp [Rules.initial, Rules.startState]

theorem TReachable.flows_drawn {r : Rules} {decks : PlayerId → List Card} {first : PlayerId} {m : Match}
    (h : TReachable r decks first m) : Flows (r.drawn decks) m.g := by
  induction h with
  | start => exact (Match.enter_good r _).1
  | step _ hs ih => exact ih.trans (Match.step?_good hs).1

/-- 対戦のどの盤面でも、デッキは、開始時のデッキから初期手札を引いた残りの後ろの部分（今の版の `deck_suffix`） -/
theorem TReachable.deck_suffix {r : Rules} {decks : PlayerId → List Card} {first : PlayerId} {m : Match}
    (h : TReachable r decks first m) (q : PlayerId) : (m.g q).deck <:+ (decks q).drop r.handSize := by
  have := (h.flows_drawn q).2.2
  rwa [Rules.drawn_deck] at this

end CardGen.Next
