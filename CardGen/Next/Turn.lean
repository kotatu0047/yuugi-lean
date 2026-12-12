import CardGen.Next.Combat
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

/-! ## 対戦の進行 -/

/-- 今のシーケンスに入ったときの盤面：始めの基本アクション（ドロー）のうち、発生条件を満たすものを行う -/
def Match.enter (r : Rules) (m : Match) : Match :=
  match r.turn[m.turn.phase]? with
  | some ph =>
    { m with g := Op.applyAll ((ph.atStart.filter (·.cond.holds m.turn)).flatMap fun a =>
        ((a.kind.ops? r m.g m.turn.tp none).getD [])) m.g }
  | none => m

/-- 対戦の始め：デッキ `decks`、先攻 `first`。どちらも初期手札を引き、先攻の最初のシーケンスに入る -/
def Match.start (r : Rules) (decks : PlayerId → List Card) (first : PlayerId) : Match :=
  Match.enter r
    { g := Op.applyAll (List.replicate r.handSize (.draw true) ++ List.replicate r.handSize (.draw false))
        (fun q => r.startState (decks q)),
      turn := { tp := first, prio := first } }

/-- 基本アクション `a` を行ったことを記録する -/
def TurnInfo.use (t : TurnInfo) (a : BasicAction) : TurnInfo :=
  { t with turnUses := a.name.id :: t.turnUses, seqUses := a.name.id :: t.seqUses, passed := false }

/-- 基本アクション `a` を今行えるか（優先権・攻撃の途中でない・発生条件・回数の上限） -/
def TurnInfo.canUse (t : TurnInfo) (a : BasicAction) : Bool :=
  t.prio == t.tp && t.attack.isNone && a.cond.holds t && Limit.allows t a.name.id a.limit

/-- 今のシーケンスの `i` 番目の任意の基本アクション -/
def Match.action? (r : Rules) (m : Match) (i : Nat) : Option BasicAction :=
  (r.turn[m.turn.phase]?).bind (·.actions[i]?)

/-- 遊戯王式の攻撃の相手として選べるか -/
def Match.targetOK (r : Rules) (m : Match) : Option Nat → Bool
  | none => r.combat == .block || (m.g (!m.turn.tp)).field.all (!r.isUnit ·)
  | some j => r.combat == .duel && (((m.g (!m.turn.tp)).field[j]?).map r.isUnit).getD false

/-- 攻撃の宣言 -/
def Match.declare? (r : Rules) (m : Match) (i k : Nat) (t : Option Nat) : Option Match :=
  match m.action? r i, (m.g m.turn.tp).field[k]? with
  | some a, some sl =>
    if a.kind == .attack && m.turn.canUse a && r.isUnit sl && sl.faceUp && !m.turn.attacked.contains sl.key &&
        (!r.attackTaps || !sl.tapped) && m.targetOK r t then
      let tk := t.bind fun j => ((m.g (!m.turn.tp)).field[j]?).map Slot.key
      some { g := Op.applyAll (if r.attackTaps then [.setTapped m.turn.tp [k] true] else []) m.g,
             turn := { m.turn.use a with attacked := sl.key :: m.turn.attacked, attack := some ⟨sl.key, tk, false⟩ } }
    else none
  | _, _ => none

/-- 遊戯王式の攻撃の結果の盤面 -/
def Match.duelResult (r : Rules) (m : Match) (atk : Attack) : State :=
  match locate (m.g m.turn.tp).field atk.attacker with
  | none => m.g
  | some (k, sl) =>
    match atk.target with
    | none => Op.applyAll (duelOps r m.turn.tp k sl none) m.g
    | some tk =>
      match locate (m.g (!m.turn.tp)).field tk with
      | none => m.g
      | some jt => Op.applyAll (duelOps r m.turn.tp k sl (some jt)) m.g

/-- 両者が続けてパスしたあと：攻撃の途中なら次の区切りへ、そうでなければ何も起きない -/
def Match.afterPasses (r : Rules) (m : Match) : Option Match :=
  match m.turn.attack with
  | none => some { m with turn := { m.turn with prio := m.turn.tp, passed := false } }
  | some atk =>
    if atk.blockStep then none
    else match r.combat with
      | .duel => some { g := m.duelResult r atk, turn := { m.turn with attack := none, prio := m.turn.tp, passed := false } }
      | .block =>
        let t : TurnInfo := { m.turn with attack := some { atk with blockStep := true }, prio := !m.turn.tp, passed := false }
        some { m with turn := t }

/-- MTG 式のブロック -/
def Match.block? (r : Rules) (m : Match) (js : List Nat) : Option Match :=
  match m.turn.attack with
  | some atk =>
    if atk.blockStep && m.turn.prio == !m.turn.tp && js.Nodup then
      match locate (m.g m.turn.tp).field atk.attacker, js.mapM fun j => ((m.g (!m.turn.tp)).field[j]?).map (j, ·) with
      | some (k, sl), some bs =>
        if bs.all (fun x => r.isUnit x.2 && (!r.attackTaps || !x.2.tapped)) then
          let t : TurnInfo := { m.turn with attack := none, prio := m.turn.tp, passed := false }
          some { g := sweep r (Op.applyAll (blockOps r m.turn.tp k sl bs) m.g), turn := t }
        else none
      | none, _ =>
        let t : TurnInfo := { m.turn with attack := none, prio := m.turn.tp, passed := false }
        some { m with turn := t }
      | _, none => none
    else none
  | none => none

/-- 1つの手を指したあとの対戦（指せない手なら `none`） -/
def Match.step? (r : Rules) (m : Match) : Move → Option Match
  | .basic i o =>
    match m.action? r i with
    | none => none
    | some a =>
      if m.turn.canUse a then
        match a.kind.ops? r m.g m.turn.tp o with
        | some os => some { g := Op.applyAll os m.g, turn := m.turn.use a }
        | none => none
      else none
  | .attack i k t => m.declare? r i k t
  | .block js => m.block? r js
  | .fulfill i o =>
    match (r.turn[m.turn.phase]?).bind (·.atEnd[i]?) with
    | none => none
    | some a =>
      if m.turn.prio == m.turn.tp && m.turn.attack.isNone then
        match a.kind.ops? r m.g m.turn.tp (some o) with
        | some os => some { g := Op.applyAll os m.g, turn := { m.turn with passed := false } }
        | none => none
      else none
  | .pass =>
    if (m.turn.attack.map (·.blockStep)).getD false then none
    else if m.turn.passed then m.afterPasses r
    else some { m with turn := { m.turn with prio := !m.turn.prio, passed := true } }
  | .advance =>
    match r.turn[m.turn.phase]? with
    | none => none
    | some ph =>
      if m.turn.prio == m.turn.tp && m.turn.attack.isNone && ph.atEnd.all (·.kind.done m.g m.turn.tp) then
        if m.turn.phase + 1 < r.turn.length then
          let t : TurnInfo := { m.turn with phase := m.turn.phase + 1, seqUses := [], passed := false }
          some (Match.enter r { m with turn := t })
        else
          let t : TurnInfo := { tp := !m.turn.tp, count := m.turn.count + 1, prio := !m.turn.tp }
          some (Match.enter r { g := Op.applyAll [.clearTemp true, .clearTemp false] m.g, turn := t })
      else none

/-- 対戦の始めから、手を指して到達できる -/
inductive TReachable (r : Rules) (decks : PlayerId → List Card) (first : PlayerId) : Match → Prop
  | start : TReachable r decks first (Match.start r decks first)
  | step {m m' : Match} {mv : Move} : TReachable r decks first m → m.step? r mv = some m' →
      TReachable r decks first m'

/-! ## カードの流れ -/

theorem Match.enter_flows (r : Rules) (m : Match) : Flows m.g (Match.enter r m).g := by
  unfold enter
  split
  · exact Op.applyAll_flows _ _
  · exact Flows.refl _

theorem Match.enter_turn (r : Rules) (m : Match) : (Match.enter r m).turn = m.turn := by
  unfold enter
  split <;> rfl

theorem Match.duelResult_flows (r : Rules) (m : Match) (atk : Attack) : Flows m.g (m.duelResult r atk) := by
  unfold duelResult
  split
  · exact Flows.refl _
  · split
    · exact Op.applyAll_flows _ _
    · split
      · exact Flows.refl _
      · exact Op.applyAll_flows _ _

theorem Match.declare?_flows {r : Rules} {m m' : Match} {i k : Nat} {t : Option Nat}
    (h : m.declare? r i k t = some m') : Flows m.g m'.g := by
  unfold declare? at h
  split at h
  · split at h
    · cases h; exact Op.applyAll_flows _ _
    · simp at h
  · simp at h

theorem Match.afterPasses_flows {r : Rules} {m m' : Match} (h : m.afterPasses r = some m') : Flows m.g m'.g := by
  unfold afterPasses at h
  split at h
  · cases h; exact Flows.refl _
  · split at h
    · simp at h
    · split at h
      · cases h; exact m.duelResult_flows r _
      · cases h; exact Flows.refl _

theorem Match.block?_flows {r : Rules} {m m' : Match} {js : List Nat} (h : m.block? r js = some m') :
    Flows m.g m'.g := by
  unfold block? at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; exact (Op.applyAll_flows _ _).trans (sweep_flows _ _)
        · simp at h
      · cases h; exact Flows.refl _
      · simp at h
    · simp at h
  · simp at h

theorem Match.step?_flows {r : Rules} {m m' : Match} {mv : Move} (h : m.step? r mv = some m') : Flows m.g m'.g := by
  cases mv with
  | basic i o =>
    simp only [step?] at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h; exact Op.applyAll_flows _ _
      · simp at h
    · simp at h
  | attack i k t => exact Match.declare?_flows h
  | block js => exact Match.block?_flows h
  | fulfill i o =>
    simp only [step?] at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h; exact Op.applyAll_flows _ _
      · simp at h
    · simp at h
  | pass =>
    simp only [step?] at h
    split at h
    · simp at h
    · split at h
      · exact Match.afterPasses_flows h
      · cases h; exact Flows.refl _
  | advance =>
    simp only [step?] at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h; exact Match.enter_flows r _
      · cases h
        exact (Op.applyAll_flows _ m.g).trans (Match.enter_flows r _)
    · simp at h

/-- 対戦の始めの盤面（初期手札を引く前） -/
def Rules.initial (r : Rules) (decks : PlayerId → List Card) : State := fun q => r.startState (decks q)

theorem TReachable.flows {r : Rules} {decks : PlayerId → List Card} {first : PlayerId} {m : Match}
    (h : TReachable r decks first m) : Flows (r.initial decks) m.g := by
  induction h with
  | start =>
    exact (Op.applyAll_flows _ _).trans (Match.enter_flows r _)
  | step _ hs ih => exact ih.trans (Match.step?_flows hs)

/-- 対戦のどの盤面でも、各プレイヤーのカードすべては、開始時のデッキの並べ替え -/
theorem TReachable.cards_perm {r : Rules} {decks : PlayerId → List Card} {first : PlayerId} {m : Match}
    (h : TReachable r decks first m) (q : PlayerId) : (m.g q).cards.Perm (decks q) := by
  have := (h.flows q).1
  simpa [Rules.initial, Rules.startState, PState.cards] using this

/-- 対戦のどの盤面でも、デッキは開始時のデッキの後ろの部分（上から引かれるだけ） -/
theorem TReachable.deck_suffix {r : Rules} {decks : PlayerId → List Card} {first : PlayerId} {m : Match}
    (h : TReachable r decks first m) (q : PlayerId) : (m.g q).deck <:+ decks q := by
  have := (h.flows q).2.2
  simpa [Rules.initial, Rules.startState] using this

/-! ## 基本アクションの回数と、攻撃の回数 -/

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

/-- ターンの情報の不変条件：回数の上限を守り、攻撃したユニットに重なりがない -/
def TurnOK (r : Rules) (t : TurnInfo) : Prop := UsesOK r t ∧ t.attacked.Nodup

theorem Match.declare?_turnOK {r : Rules} (wf : r.WellFormed) {m m' : Match} {i k : Nat} {t : Option Nat}
    (h : m.declare? r i k t = some m') (hu : TurnOK r m.turn) : TurnOK r m'.turn := by
  unfold declare? at h
  split at h
  · rename_i a sl ha hsl
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨⟨-, hcan⟩, -⟩, -⟩, hnot⟩, -⟩, -⟩ := hc
      refine ⟨hu.1.use wf (Match.action?_mem ha) (TurnInfo.canUse_allows hcan) _ rfl rfl, ?_⟩
      refine List.nodup_cons.2 ⟨?_, hu.2⟩
      simpa using hnot
    · simp at h
  · simp at h

theorem Match.afterPasses_turnOK {r : Rules} {m m' : Match} (h : m.afterPasses r = some m') (hu : TurnOK r m.turn) :
    TurnOK r m'.turn := by
  unfold afterPasses at h
  split at h
  · cases h; exact hu
  · split at h
    · simp at h
    · split at h <;> (cases h; exact hu)

theorem Match.block?_turnOK {r : Rules} {m m' : Match} {js : List Nat} (h : m.block? r js = some m')
    (hu : TurnOK r m.turn) : TurnOK r m'.turn := by
  unfold block? at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; exact hu
        · simp at h
      · cases h; exact hu
      · simp at h
    · simp at h
  · simp at h

theorem Match.step?_turnOK {r : Rules} (wf : r.WellFormed) {m m' : Match} {mv : Move}
    (h : m.step? r mv = some m') (hu : TurnOK r m.turn) : TurnOK r m'.turn := by
  cases mv with
  | basic i o =>
    simp only [step?] at h
    split at h; · simp at h
    rename_i a ha
    split at h
    · rename_i hc
      split at h
      · cases h
        exact ⟨hu.1.use wf (Match.action?_mem ha) (TurnInfo.canUse_allows hc) _ rfl rfl, hu.2⟩
      · simp at h
    · simp at h
  | attack i k t => exact Match.declare?_turnOK wf h hu
  | block js => exact Match.block?_turnOK h hu
  | fulfill i o =>
    simp only [step?] at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h; exact hu
      · simp at h
    · simp at h
  | pass =>
    simp only [step?] at h
    split at h
    · simp at h
    · split at h
      · exact Match.afterPasses_turnOK h hu
      · cases h; exact hu
  | advance =>
    simp only [step?] at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h
        rw [Match.enter_turn]
        exact ⟨fun a ha n => ⟨(hu.1 a ha n).1, fun _ => by simp⟩, hu.2⟩
      · cases h
        rw [Match.enter_turn]
        exact ⟨usesOK_empty r _ rfl rfl, List.nodup_nil⟩
    · simp at h

theorem TReachable.turnOK {r : Rules} (wf : r.WellFormed) {decks : PlayerId → List Card} {first : PlayerId}
    {m : Match} (h : TReachable r decks first m) : TurnOK r m.turn := by
  induction h with
  | start =>
    simp only [Match.start, Match.enter_turn]
    exact ⟨usesOK_empty r _ rfl rfl, List.nodup_nil⟩
  | step _ hs ih => exact Match.step?_turnOK wf hs ih

/-- どの基本アクションも、決めた回数を超えて実行されない（ターンで数えるものも、シーケンスで数えるものも） -/
theorem TReachable.uses_le {r : Rules} (wf : r.WellFormed) {decks : PlayerId → List Card} {first : PlayerId}
    {m : Match} (h : TReachable r decks first m) : UsesOK r m.turn := (h.turnOK wf).1

/-- どのユニットも、1ターンに2回は攻撃しない -/
theorem TReachable.attacked_nodup {r : Rules} (wf : r.WellFormed) {decks : PlayerId → List Card} {first : PlayerId}
    {m : Match} (h : TReachable r decks first m) : m.turn.attacked.Nodup := (h.turnOK wf).2

end CardGen.Next
