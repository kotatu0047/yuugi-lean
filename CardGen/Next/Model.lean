import CardGen.Next.IR

/-!
# 版 12：盤面とインタラクション（段階 3）

インタラクション（`ルール設計メモ.md`）を、引数がすべて決まった形 `Op` で表し、実行したときの盤面の変化
`Op.run` を定める。引数を誰がどう決めるか（効果の範囲・プレイヤーの選択）と、いつ実行できるか（基本アクションの
発生条件・効果の発動条件）は、段階 4・5 で決め、そこで対戦の動きの関係（`Step`）を作る。

どのインタラクションも、1人のプレイヤーの状態だけを変える（2人に及ぶ効果は、プレイヤーごとの `Op` の列にする）。
攻撃の結果も、墓地へ送る・ライフを減らす などの `Op` の列で表す（段階 5）。そのため、カードの流れの性質
（`CardGen/Next/Flow.lean`）は、`Op` ごとに1回証明すれば、どこから実行しても成り立つ。

| `Op` | インタラクション | 今の版で対応するもの |
|---|---|---|
| `draw` | ドロー：デッキの一番上を手札へ | `Step.draw`・`Action.draw` |
| `summon` | 召喚：手札のカードをゾーンのマスへ | `Step.place` |
| `toGrave` | 墓地へ送る：フィールドのカードを墓地へ（破壊・打ち消し・状態の確認） | `Action.destroy`・`counter`、`State.sweep` |
| `toHand` | 手札に戻す：フィールドのカードを手札へ | `Action.bounce` |
| `discard` | 捨てる：手札のカードを墓地へ | `Step.discard` |
| `addPlayer` | プレイヤーのパラメータに足す（ダメージ・回復・マナを得る） | `Action.damage`・`heal`、マナ |
| `damageCards` | カードへのダメージ | `Action.strike` |
| `addBonus` | 一時的な補正：カードのパラメータに、ターンの終わりまで足す | `Action.pump` |
| `setTapped` | タップする・起こす | タップ |
| `clearTemp` | ダメージと一時的な補正を消す（ターンの終わり） | `State.mend` |
-/

namespace CardGen.Next
open Lean

/-! ## 盤面 -/

/-- フィールドのゾーン（デッキ・墓地以外）に置かれたカード -/
structure Slot where
  /-- `Rules.zones` の何番目のゾーンか -/
  zone : Nat
  /-- ゾーンの何番目のマスか -/
  cell : Nat
  card : Card
  faceUp : Bool
  tapped : Bool := false
  /-- 受けているダメージ（ターンの終わりに 0 に戻る） -/
  damage : Nat := 0
  /-- 一時的な補正（パラメータの物理名ごとの値。ターンの終わりに消える） -/
  bonus : List ParamValue := []
deriving Repr, DecidableEq

/-- 1人分の状態 -/
structure PState where
  deck : List Card
  hand : List Card
  grave : List Card
  field : List Slot
  /-- プレイヤーのパラメータの値（例：ライフ・マナ） -/
  params : List ParamValue
deriving Repr, DecidableEq

/-- プレイヤー（`true` と `false` の2人） -/
abbrev PlayerId := Bool

/-- 対戦の状態：2人分の状態（`g q` で `q` の状態を読む）。

関数 `PlayerId → PState` にしないのは、実行のため：盤面を返す関数をコンパイラが引数 `q` まで取る形にするので、
盤面を読むたびにそれまでの更新をやり直し、手の数に対して指数的に遅くなる -/
structure State where
  /-- `true` のプレイヤーの状態 -/
  t : PState
  /-- `false` のプレイヤーの状態 -/
  f : PState
deriving Repr, DecidableEq

/-- `q` の状態 -/
@[coe] def State.get (g : State) : PlayerId → PState
  | true => g.t
  | false => g.f

instance : CoeFun State (fun _ => PlayerId → PState) := ⟨State.get⟩

/-- 2人分の状態から盤面を作る（`true` のプレイヤーが `a`） -/
def State.of (a b : PState) : State := ⟨a, b⟩

/-- プレイヤーごとの状態から盤面を作る -/
def State.mk' (h : PlayerId → PState) : State := ⟨h true, h false⟩

@[simp] theorem State.of_true (a b : PState) : State.of a b true = a := rfl
@[simp] theorem State.of_false (a b : PState) : State.of a b false = b := rfl
@[simp] theorem State.mk'_get (h : PlayerId → PState) (q : PlayerId) : State.mk' h q = h q := by cases q <;> rfl

/-- どちらのプレイヤーの状態も同じなら、同じ盤面 -/
theorem State.ext' {g g' : State} (h : ∀ q, g q = g' q) : g = g' := by
  cases g; cases g'
  have h1 := h true; have h2 := h false
  simp only [State.get] at h1 h2
  subst h1; subst h2; rfl

/-- `p` の状態を `s` にする -/
def State.set (g : State) (p : PlayerId) (s : PState) : State :=
  if p then State.of s (g false) else State.of (g true) s

@[simp] theorem State.set_same (g : State) (p s) : g.set p s p = s := by cases p <;> rfl
@[simp] theorem State.set_other (g : State) {p q : PlayerId} (s) (h : q ≠ p) : g.set p s q = g q := by
  cases p <;> cases q <;> first | rfl | exact absurd rfl h

/-- 1人分のカードすべて（デッキ・手札・墓地・フィールドの順） -/
def PState.cards (s : PState) : List Card := s.deck ++ s.hand ++ s.grave ++ s.field.map (·.card)

/-! ## 位置の一覧で選ぶ -/

/-- `l` のうち、位置が `ks` に入るもの -/
def pickIdx (ks : List Nat) (l : List α) : List α := (l.zipIdx.filter fun x => ks.contains x.2).map (·.1)

/-- `l` のうち、位置が `ks` に入らないもの -/
def keepIdx (ks : List Nat) (l : List α) : List α := (l.zipIdx.filter fun x => !ks.contains x.2).map (·.1)

/-- `l` のうち、位置が `ks` に入るものを `f` で変える -/
def updIdx (ks : List Nat) (f : α → α) (l : List α) : List α :=
  l.zipIdx.map fun x => if ks.contains x.2 then f x.1 else x.1

/-- パラメータの値の一覧の、物理名 `id` の値に `n` を足す（なければ `n` で加える） -/
def addValue (id : String) (n : Int) (l : List ParamValue) : List ParamValue :=
  if l.any (·.param == id) then l.map fun v => if v.param == id then { v with value := v.value + n } else v
  else l ++ [⟨id, n⟩]

/-! ## インタラクション -/

/-- 引数がすべて決まったインタラクション -/
inductive Op
  /-- `p` がデッキの一番上を引き、手札の最後に加える（デッキが空なら何も起きない） -/
  | draw (p : PlayerId)
  /-- `p` が手札のカード `c` を、`zone` 番目のゾーンの `cell` 番目のマスに置く（`up`：表側表示か） -/
  | summon (p : PlayerId) (c : Card) (zone cell : Nat) (up : Bool)
  /-- `p` のフィールドの、位置が `ks` に入るカードを墓地へ送る -/
  | toGrave (p : PlayerId) (ks : List Nat)
  /-- `p` のフィールドの、位置が `ks` に入るカードを手札に戻す -/
  | toHand (p : PlayerId) (ks : List Nat)
  /-- `p` が手札のカード `c` を墓地へ捨てる -/
  | discard (p : PlayerId) (c : Card)
  /-- `p` のパラメータ `param` に `n` を足す（ダメージなら負の値） -/
  | addPlayer (p : PlayerId) (param : String) (n : Int)
  /-- `p` のフィールドの、位置が `ks` に入るカードに `n` のダメージを与える -/
  | damageCards (p : PlayerId) (ks : List Nat) (n : Nat)
  /-- `p` のフィールドの、位置が `ks` に入るカードのパラメータ `param` に、ターンの終わりまで `n` を足す -/
  | addBonus (p : PlayerId) (ks : List Nat) (param : String) (n : Int)
  /-- `p` のフィールドの、位置が `ks` に入るカードをタップする（`b`）・起こす（`!b`） -/
  | setTapped (p : PlayerId) (ks : List Nat) (b : Bool)
  /-- `p` のフィールドのカードの、ダメージと一時的な補正を消す -/
  | clearTemp (p : PlayerId)
deriving Repr, DecidableEq

/-- インタラクションが変えるプレイヤー -/
def Op.player : Op → PlayerId
  | .draw p | .summon p .. | .toGrave p _ | .toHand p _ | .discard p _ | .addPlayer p .. | .damageCards p .. |
    .addBonus p .. | .setTapped p .. | .clearTemp p => p

/-- インタラクションを実行したあとの、そのプレイヤーの状態 -/
def Op.run : Op → PState → PState
  | .draw _, s => match s.deck with
    | [] => s
    | c :: d => { s with deck := d, hand := s.hand ++ [c] }
  | .summon _ c i j up, s =>
    if c ∈ s.hand then { s with hand := s.hand.erase c, field := s.field ++ [{ zone := i, cell := j, card := c, faceUp := up }] }
    else s
  | .toGrave _ ks, s =>
    { s with field := keepIdx ks s.field, grave := s.grave ++ (pickIdx ks s.field).map (·.card) }
  | .toHand _ ks, s =>
    { s with field := keepIdx ks s.field, hand := s.hand ++ (pickIdx ks s.field).map (·.card) }
  | .discard _ c, s =>
    if c ∈ s.hand then { s with hand := s.hand.erase c, grave := s.grave ++ [c] } else s
  | .addPlayer _ id n, s => { s with params := addValue id n s.params }
  | .damageCards _ ks n, s =>
    { s with field := updIdx ks (fun sl => { sl with damage := sl.damage + n }) s.field }
  | .addBonus _ ks id n, s =>
    { s with field := updIdx ks (fun sl => { sl with bonus := addValue id n sl.bonus }) s.field }
  | .setTapped _ ks b, s =>
    { s with field := updIdx ks (fun sl => { sl with tapped := b }) s.field }
  | .clearTemp _, s =>
    { s with field := s.field.map fun sl => { sl with damage := 0, bonus := [] } }

/-- インタラクションを実行したあとの盤面 -/
def Op.apply (o : Op) (g : State) : State := g.set o.player (o.run (g o.player))

/-- インタラクションを順に実行したあとの盤面 -/
def Op.applyAll (os : List Op) (g : State) : State := os.foldl (fun g o => o.apply g) g

/-! ## 盤面の上でできるか

ルールに照らして、そのインタラクションが盤面の上でできるか（いつ実行できるかは段階 4・5）。
-/

/-- カードのカードの種類 -/
def Rules.kindOf? (r : Rules) (c : Card) : Option String := (r.typeOf? c).map (·.kind)

/-- `i` 番目のゾーンが「フィールド上」に数えるゾーンか -/
def Rules.onFieldZone (r : Rules) (i : Nat) : Bool :=
  match r.zones[i]? with
  | some z => z.role == .plain && z.onField
  | none => false

/-- 盤面の上でできるか：召喚は、手札のカードを、そのカードの種類を置ける普通のゾーンの、範囲内のマスに置く
（1枚までのゾーンなら空いているマス）。捨てるのは手札のカード。位置の一覧は、フィールドの範囲内 -/
def Op.ok (r : Rules) (g : State) : Op → Bool
  | .draw p => !(g p).deck.isEmpty
  | .summon p c i j _ =>
    (g p).hand.contains c &&
    match r.zones[i]?, r.kindOf? c with
    | some z, some k => z.role == .plain && z.admits.contains k && decide (j < z.count) &&
        (z.capacity != .one || (g p).field.all fun sl => !(sl.zone == i && sl.cell == j))
    | _, _ => false
  | .discard p c => (g p).hand.contains c
  | .toGrave p ks | .toHand p ks | .damageCards p ks _ | .addBonus p ks .. | .setTapped p ks _ =>
    ks.all (· < (g p).field.length)
  | .addPlayer p id _ => r.playerParams.any (·.name.id == id) && (g p).params.any (·.param == id)
  | .clearTemp _ => true

/-! ## 対戦の始め -/

/-- 対戦の始めの、1人分の状態：デッキ `deck`、手札なし、プレイヤーのパラメータは初期値 -/
def Rules.startState (r : Rules) (deck : List Card) : PState :=
  { deck, hand := [], grave := [], field := [], params := r.playerParams.map fun p => ⟨p.name.id, p.init⟩ }

end CardGen.Next
