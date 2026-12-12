import CardGen.Next.Flow

/-!
# 版 12：効果の解決（段階 4）

効果（`Effect`）の「効果解決時の動作」は、インタラクションと引数の決め方の列（`Act` の列）。解決するときは、
`Act` を1つずつ、そのときの盤面で引数を決めて `Op` の列に直し（`Act.ops`）、実行する（`resolveActs`）。

引数の決め方：
- 範囲（`Selector`）：そのときのフィールドの、範囲に合うカードすべて（対象を選ぶ範囲なら、選んだ対象だけ）
- 発動した人・相手：`Who`
- 発動した人が選ぶもの（召喚するカードとマス・捨てるカード）：解決するときに `Op` として受け取る（`picks`）。
  受け取った `Op` が決まりに合うか（手札のその種類のカードか、置けるマスか）は `actsOK` が確かめる

対象を取る効果は、発動するときに対象が要る（`Effect.targetOK`）。対象を取らない効果は、範囲に合うカードが
なくても発動できる（空打ち）。

どの効果の解決も、インタラクションの列なので、カードの流れを守る（`resolveActs_flows`）。
-/

namespace CardGen.Next

/-- 効果を出したもの：持ち主（発動した人）、効果を持つカードの位置とマス、選んだ対象の位置 -/
structure Src where
  p : PlayerId
  self : Option (PlayerId × Nat) := none
  cell : Option Cell := none
  target : Option (PlayerId × Nat) := none
deriving Repr, DecidableEq

/-! ## 範囲の意味 -/

/-- 範囲を判定するときに見る、フィールドのカード1枚の情報（効果の持ち主から見たもの） -/
structure View where
  kind : String
  type : String
  values : List EnumValue
  /-- 効果の持ち主がコントロールしているか -/
  mine : Bool
  faceUp : Bool
  /-- 効果を持つカード自身か -/
  isSelf : Bool
  adjacent : Bool
  sameColumn : Bool
  /-- 選んだ対象か -/
  isTarget : Bool
  /-- 「フィールド上」のゾーンにあるか -/
  onField : Bool
deriving Repr, DecidableEq

/-- `q` のフィールドのカード `sl` の、盤面のマス目の位置（`false` のプレイヤーのマスは点対称の位置） -/
def Rules.cellOf (r : Rules) (q : PlayerId) (sl : Slot) : Option Cell :=
  match r.zones[sl.zone]? with
  | some z => (z.cells[sl.cell]?).map fun c => if q then c else c.flip
  | none => none

def Cell.adjacentOpt : Option Cell → Option Cell → Bool
  | some a, some b => a.adjacent b
  | _, _ => false

def Cell.sameColumnOpt : Option Cell → Option Cell → Bool
  | some a, some b => a.col == b.col
  | _, _ => false

/-- `q` のフィールドの `i` 番目のカード `sl` を、効果を出したもの `src` から見た情報 -/
def Slot.view (r : Rules) (q : PlayerId) (i : Nat) (sl : Slot) (src : Src) : View :=
  let c := r.cellOf q sl
  { kind := (r.kindOf? sl.card).getD "", type := sl.card.type, values := sl.card.values, mine := q == src.p,
    faceUp := sl.faceUp, isSelf := src.self == some (q, i), adjacent := Cell.adjacentOpt src.cell c,
    sameColumn := Cell.sameColumnOpt src.cell c, isTarget := src.target == some (q, i),
    onField := r.onFieldZone sl.zone }

def Side.matches : Side → Bool → Bool
  | .self, mine => mine
  | .opp, mine => !mine
  | .both, _ => true

def Near.matches : Near → View → Bool
  | .any, _ => true
  | .adjacent, v => v.adjacent
  | .sameColumn, v => v.sameColumn

def Selector.matches (s : Selector) (v : View) : Bool :=
  (s.kinds.isEmpty || s.kinds.contains v.kind) && (s.types.isEmpty || s.types.contains v.type) &&
  s.values.all v.values.contains && s.side.matches v.mine && (!s.faceUpOnly || v.faceUp) &&
  !(s.excludeSelf && v.isSelf) && s.near.matches v && (!s.target || v.isTarget) && s.onField == v.onField

/-- `q` のフィールドの、範囲に合うカードの位置 -/
def State.hits (r : Rules) (g : State) (sel : Selector) (src : Src) (q : PlayerId) : List Nat :=
  ((g q).field.zipIdx.filter fun x => sel.matches (x.1.view r q x.2 src)).map (·.2)

def Who.player (src : Src) : Who → PlayerId
  | .self => src.p
  | .opp => !src.p

/-! ## インタラクションの列に直す -/

/-- 範囲で引数が決まるインタラクションを、両方のプレイヤーについて作る -/
def rangeOps (r : Rules) (g : State) (sel : Selector) (src : Src) (f : PlayerId → List Nat → Op) : List Op :=
  [src.p, !src.p].map fun q => f q (g.hits r sel src q)

/-- `Act` を、盤面 `g` で引数を決めて `Op` の列に直す。発動した人が選ぶものは `picks` の先頭から取る
（`Op` の列と、残りの `picks` を返す） -/
def Act.ops (r : Rules) (g : State) (src : Src) (picks : List Op) : Act → List Op × List Op
  | .toGrave sel => (rangeOps r g sel src .toGrave, picks)
  | .toHand sel => (rangeOps r g sel src .toHand, picks)
  | .draw who n => (List.replicate n (.draw (who.player src)), picks)
  | .addPlayer who id n => ([.addPlayer (who.player src) id n], picks)
  | .damageCards sel n => (rangeOps r g sel src fun q ks => .damageCards q ks n, picks)
  | .addBonus sel id n => (rangeOps r g sel src fun q ks => .addBonus q ks id n, picks)
  | .setTapped sel b => (rangeOps r g sel src fun q ks => .setTapped q ks b, picks)
  | .summon _ | .discard =>
    match picks with
    | o :: rest => ([o], rest)
    | [] => ([], [])

/-- 発動した人が選んだもの `o` が、`Act` の決まりに合うか（盤面 `g` で） -/
def Act.pickOK (r : Rules) (g : State) (src : Src) (o : Op) : Act → Bool
  | .summon ks =>
    match o with
    | .summon p c .. => p == src.p && (ks.isEmpty || ((r.kindOf? c).map ks.contains).getD false) && o.ok r g
    | _ => false
  | .discard =>
    match o with
    | .discard p _ => p == src.p && o.ok r g
    | _ => false
  | _ => true

/-- 発動した人が選ぶものを取る `Act` か -/
def Act.picks : Act → Bool
  | .summon _ | .discard => true
  | _ => false

/-- `Act` の列を、盤面 `g` から順に解決したあとの盤面 -/
def resolveActs (r : Rules) (src : Src) : List Act → List Op → State → State
  | [], _, g => g
  | a :: as, picks, g =>
    let (os, rest) := a.ops r g src picks
    resolveActs r src as rest (Op.applyAll os g)

/-- 発動した人が選んだものが、どれも決まりに合い、過不足がない -/
def actsOK (r : Rules) (src : Src) : List Act → List Op → State → Bool
  | [], picks, _ => picks.isEmpty
  | a :: as, picks, g =>
    let (os, rest) := a.ops r g src picks
    (!a.picks || match picks with
      | o :: _ => a.pickOK r g src o
      | [] => false) &&
    actsOK r src as rest (Op.applyAll os g)

/-- 対象を選ぶ範囲 -/
def Act.targetSel? : Act → Option Selector
  | .toGrave s | .toHand s | .damageCards s _ | .setTapped s _ | .addBonus s .. => if s.target then some s else none
  | _ => none

/-- 対象を取る効果なら、選んだ対象が範囲に合う（対象を取らない効果は、いつでもよい） -/
def targetOK (r : Rules) (g : State) (src : Src) (acts : List Act) : Bool :=
  match acts.findSome? Act.targetSel? with
  | none => true
  | some s =>
    match src.target with
    | none => false
    | some (q, i) =>
      match (g q).field[i]? with
      | some sl => s.matches (sl.view r q i src)
      | none => false

/-! ## 証明 -/

theorem Act.ops_flows (r : Rules) (g : State) (src : Src) (picks : List Op) (a : Act) :
    Flows g (Op.applyAll (a.ops r g src picks).1 g) := Op.applyAll_flows _ _

/-- どの効果の解決も、カードの流れを守る（カードを作らず消さない・墓地は減らない・デッキは上から減るだけ） -/
theorem resolveActs_flows (r : Rules) (src : Src) (acts : List Act) (picks : List Op) (g : State) :
    Flows g (resolveActs r src acts picks g) := by
  induction acts generalizing picks g with
  | nil => exact Flows.refl g
  | cons a as ih =>
    simp only [resolveActs]
    exact (a.ops_flows r g src picks).trans (ih _ _)

/-- 対象を取る効果は、対象を選ばなければ発動できない -/
theorem targetOK_none {r : Rules} {g : State} {src : Src} {acts : List Act} {s : Selector}
    (hs : acts.findSome? Act.targetSel? = some s) (ht : src.target = none) : targetOK r g src acts = false := by
  simp [targetOK, hs, ht]

/-! ## 出来事（段階 5c）

インタラクションを実行すると、出来事が起きる。誘発する効果と、発動条件のある効果は、出来事を見る。
-/

/-- 起きた出来事 -/
inductive Ev
  /-- `q` のカードが召喚された（置かれたあとのカード） -/
  | summoned (q : PlayerId) (sl : Slot)
  /-- `q` の「フィールド上」のカードが墓地へ送られた（送られる前のカード） -/
  | sentToGrave (q : PlayerId) (sl : Slot)
  /-- `q` のユニットが攻撃を宣言した -/
  | attackDeclared (q : PlayerId) (sl : Slot)
  /-- `q` のターンの、シーケンス `seq` が始まった -/
  | sequenceStart (q : PlayerId) (seq : String)
deriving Repr, DecidableEq

/-- インタラクション `o` を盤面 `g` で実行したときに起きる出来事 -/
def Op.events (r : Rules) (g : State) : Op → List Ev
  | .summon q c i j up =>
    if c ∈ (g q).hand then [.summoned q { zone := i, cell := j, card := c, faceUp := up }] else []
  | .toGrave q ks =>
    ((pickIdx ks (g q).field).filter (r.onFieldZone ·.zone)).map (.sentToGrave q)
  | _ => []

/-- インタラクションを順に実行し、起きた出来事を集める -/
def Op.applyAllEv (r : Rules) : List Op → State → State × List Ev
  | [], g => (g, [])
  | o :: os, g =>
    let x := Op.applyAllEv r os (o.apply g)
    (x.1, o.events r g ++ x.2)

theorem Op.applyAllEv_fst (r : Rules) (os : List Op) (g : State) :
    (Op.applyAllEv r os g).1 = Op.applyAll os g := by
  induction os generalizing g with
  | nil => rfl
  | cons o os ih => simp only [applyAllEv, applyAll, List.foldl_cons] at ih ⊢; exact ih _

/-- `resolveActs` と同じ解決をし、起きた出来事を集める -/
def resolveActsEv (r : Rules) (src : Src) : List Act → List Op → State → State × List Ev
  | [], _, g => (g, [])
  | a :: as, picks, g =>
    let (os, rest) := a.ops r g src picks
    let x := Op.applyAllEv r os g
    let y := resolveActsEv r src as rest x.1
    (y.1, x.2 ++ y.2)

theorem resolveActsEv_fst (r : Rules) (src : Src) (acts : List Act) (picks : List Op) (g : State) :
    (resolveActsEv r src acts picks g).1 = resolveActs r src acts picks g := by
  induction acts generalizing picks g with
  | nil => rfl
  | cons a as ih => simp only [resolveActsEv, resolveActs, Op.applyAllEv_fst, ih]

end CardGen.Next
