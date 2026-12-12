import CardGen.Next.Effect

/-!
# 版 12：戦闘の結果（段階 5b）

攻撃の結果を、インタラクション（`Op`）の列で表す。そのため、戦闘もカードの流れを守る（`Op.applyAll_flows`）。

- 攻撃力・守備力は、ユニットの型の攻撃力・守備力の役割のパラメータの値に、一時的な補正を足したもの
  （常在効果の加算は、`effState` で一時的な補正に足してから読む。`Continuous.lean`）
- ダメージは、ライフの役割のプレイヤーのパラメータから引く（ライフの役割がなければ、プレイヤーへのダメージはない）
- 遊戯王式（`duelOps`）：今の版の `State.duel` と同じ
- MTG 式（`blockOps`）：攻撃するユニット1枚ごとに戦闘する。ブロックしたユニットには、攻撃力のダメージを順に割り振る
  （前のユニットに破壊できるだけ与えてから次へ。最後のユニットには残りすべて）。ブロックしたユニットは、攻撃力の合計の
  ダメージを攻撃したユニットに与える。そのあと状態の確認（`sweepOps`）で、守備力以上のダメージを受けたユニットを
  墓地へ送る
-/

namespace CardGen.Next

/-- ライフの役割のプレイヤーのパラメータ -/
def Rules.lifeParam? (r : Rules) : Option String := (r.playerParams.find? (·.role == .life)).map (·.name.id)

/-- フィールドのカードの、役割のパラメータの今の値（元の値＋一時的な補正） -/
def Rules.value (r : Rules) (sl : Slot) (role : ParamRole) : Int :=
  match (r.typeOf? sl.card).bind (·.paramOf? role) with
  | some p => (sl.card.param? p.name.id).getD 0 + ((sl.bonus.find? (·.param == p.name.id)).map (·.value)).getD 0
  | none => 0

def Rules.atkOf (r : Rules) (sl : Slot) : Int := r.value sl .attack
def Rules.defOf (r : Rules) (sl : Slot) : Int := r.value sl .defense

/-- 「フィールド上」のゾーンにあるユニットか -/
def Rules.isUnit (r : Rules) (sl : Slot) : Bool := r.onFieldZone sl.zone && r.kindOf? sl.card == some Builtin.unit

/-- プレイヤー `p` に `n` のダメージ（`n` が正のときだけ） -/
def lifeOps (r : Rules) (p : PlayerId) (n : Int) : List Op :=
  match r.lifeParam? with
  | some id => if 0 < n then [.addPlayer p id (-n)] else []
  | none => []

/-- 遊戯王式の戦闘：`p` のフィールドの `k` 番目のユニット `sl` が、相手のフィールドの `j` 番目のユニット `tl`
（`none` なら直接）を攻撃した結果 -/
def duelOps (r : Rules) (p : PlayerId) (k : Nat) (sl : Slot) : Option (Nat × Slot) → List Op
  | none => lifeOps r (!p) (r.atkOf sl)
  | some (j, tl) =>
    let a := r.atkOf sl
    if tl.faceUp then
      let t := r.atkOf tl
      if t < a then .toGrave (!p) [j] :: lifeOps r (!p) (a - t)
      else if a < t then .toGrave p [k] :: lifeOps r p (t - a)
      else if a ≤ 0 then []
      else [.toGrave p [k], .toGrave (!p) [j]]
    else
      let d := r.defOf tl
      if d < a then [.toGrave (!p) [j]]
      else if a < d then lifeOps r p (d - a)
      else []

/-- ブロックしたユニット `bs`（位置とカード）に、攻撃力 `rem` のダメージを順に割り振る -/
def assignDamage (r : Rules) : Int → List (Nat × Slot) → List (Nat × Nat)
  | _, [] => []
  | rem, [(j, _)] => [(j, rem.toNat)]
  | rem, (j, tl) :: rest =>
    let x := max 0 (min rem (r.defOf tl - tl.damage))
    (j, x.toNat) :: assignDamage r (rem - x) rest

/-- MTG 式の戦闘：`p` のフィールドの `k` 番目のユニット `sl` が攻撃し、相手のユニット `bs` がブロックした結果
（状態の確認の前） -/
def blockOps (r : Rules) (p : PlayerId) (k : Nat) (sl : Slot) (bs : List (Nat × Slot)) : List Op :=
  if bs.isEmpty then lifeOps r (!p) (r.atkOf sl)
  else
    let back := (bs.map fun x => max 0 (r.atkOf x.2)).sum
    .damageCards p [k] back.toNat :: (assignDamage r (r.atkOf sl) bs).map fun x => .damageCards (!p) [x.1] x.2

/-- 状態の確認：ダメージを受けていて、守備力がそのダメージ以下のユニットを墓地へ送る -/
def sweepOps (r : Rules) (g : State) : List Op :=
  [true, false].map fun q =>
    .toGrave q (((g q).field.zipIdx.filter fun x =>
      r.isUnit x.1 && decide (0 < x.1.damage) && decide (r.defOf x.1 ≤ x.1.damage)).map (·.2))

/-- 状態の確認をした盤面 -/
def sweep (r : Rules) (g : State) : State := Op.applyAll (sweepOps r g) g

theorem sweep_flows (r : Rules) (g : State) : Flows g (sweep r g) := Op.applyAll_flows _ _

end CardGen.Next
