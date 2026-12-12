import CardGen.Negation
import CardGen.Next.Combat
import CardGen.Next.WellFormed

/-!
# 版 12：常在効果（段階 6）

常在効果は盤面に何も書き込まず、値が必要になるたびに盤面から計算する。
働くのは、表側表示でフィールドにあり、無効になっていないカードの常在効果だけ。

## 無効の計算

フィールドのカードどうしの「`y` が `x` の効果を無効にする」関係は、今の版の `CardGen.System` で表す
（`negation_settles` と同じ、対戦のモデルによらない判定）。計算は、全部のカードの有効・無効を
「有効なカードに無効にされていれば無効」でいっせいに置き直すことを、カードの枚数の回だけくり返す（`System.settle`）。

**定理**（`System.settle_stable`）：関係に順位付けがあれば、計算した結果は安定で、安定な状態はそれだけ。

**定理**（`fieldNeg_ranked`）：カードの段階の順位付け（`negRankOK`。形式の検査 `negCheck` が確かめる）があり、
フィールドのカードがどれもそのカードの集まりにあれば、フィールドの関係にも順位付けがある。

## 修正

- パラメータの加算：戦闘で読む値（攻撃力・守備力）に足す（`effState`）。加算だけなので、足す順番によらない
- 禁止：基本アクションの発生条件と、効果の発動条件に「禁止されていないこと」を加える（`Turn.lean`）
-/

namespace CardGen.Next

open CardGen (System)

/-! ## 判定の計算 -/

/-- 有効・無効をリストで持つ（関数で持つと、読むたびに計算し直して遅くなる）。範囲の外は有効 -/
def readSt (l : List Bool) (x : Nat) : Bool := l.getD x true

/-- 全部のカードの有効・無効を、いっせいに置き直す -/
def _root_.CardGen.System.round (S : System) (l : List Bool) : List Bool :=
  (List.range S.n).map fun x => !S.negated (readSt l) x

def _root_.CardGen.System.iter (S : System) : Nat → List Bool
  | 0 => List.replicate S.n true
  | k + 1 => S.round (S.iter k)

/-- 判定の結果（`true` が有効） -/
def _root_.CardGen.System.settle (S : System) : List Bool := S.iter S.n

theorem readSt_round (S : System) (l : List Bool) {x : Nat} (hx : x < S.n) :
    readSt (S.round l) x = !S.negated (readSt l) x := by
  simp [readSt, System.round, List.getD_eq_getElem?_getD, List.getElem?_range hx]

/-- `x` が無効にされているかは、`x` を無効にしうるカードの有効・無効だけで決まる -/
theorem negated_congr_rel {S : System} {f g : Nat → Bool} {x : Nat}
    (h : ∀ y < S.n, S.rel y x = true → f y = g y) : S.negated f x = S.negated g x := by
  unfold System.negated
  apply System.any_congr_mem
  intro y hy
  have hy' := List.mem_range.1 hy
  cases hrel : S.rel y x
  · rfl
  · simp [h y hy' hrel]

/-- `x` より順位の小さいカードの枚数 -/
def below (S : System) (rank : Nat → Nat) (x : Nat) : Nat :=
  ((List.range S.n).filter fun y => decide (rank y < rank x)).length

theorem below_lt {S : System} {rank : Nat → Nat} (hr : S.Ranked rank) {y x : Nat} (hy : y < S.n) (hx : x < S.n)
    (hrel : S.rel y x = true) : below S rank y < below S rank x := by
  have hyx := hr y hy x hx hrel
  refine System.length_filter_lt_of_imp _ _ _ ?_ y (List.mem_range.2 hy) ?_ ?_
  · intro a _ ha; simp only [decide_eq_true_eq] at ha ⊢; omega
  · simpa using hyx
  · simp

theorem below_lt_n {S : System} (rank : Nat → Nat) {x : Nat} (hx : x < S.n) : below S rank x < S.n := by
  have := System.length_filter_lt_of_imp (List.range S.n) (fun _ => true) (fun y => decide (rank y < rank x))
    (fun _ _ _ => rfl) x (List.mem_range.2 hx) rfl (by simp)
  have h1 : (List.range S.n).filter (fun _ => true) = List.range S.n := List.filter_eq_self.2 (fun _ _ => rfl)
  rw [h1, List.length_range] at this
  exact this

/-- **定理**：関係に順位付けがあれば、計算した結果は安定で、安定な状態はそれだけ -/
theorem _root_.CardGen.System.settle_stable {S : System} {rank : Nat → Nat} (hr : S.Ranked rank) :
    S.Stable (readSt S.settle) ∧ ∀ f, S.Stable f → ∀ x < S.n, f x = readSt S.settle x := by
  obtain ⟨g, hg⟩ := System.exists_stable hr
  have key : ∀ k, ∀ x < S.n, below S rank x < k → readSt (S.iter k) x = g x := by
    intro k
    induction k with
    | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro x hx hk
      simp only [System.iter]
      rw [readSt_round S _ hx, (System.stable_iff_eq g x).1 (hg x hx)]
      congr 1
      exact negated_congr_rel fun y hy hrel => ih y hy (by have := below_lt hr hy hx hrel; omega)
  have heq : ∀ x < S.n, readSt S.settle x = g x := fun x hx => key S.n x hx (below_lt_n rank hx)
  have hst : S.Stable (readSt S.settle) := by
    intro x hx
    rw [System.stable_iff_eq, heq x hx, (System.stable_iff_eq g x).1 (hg x hx)]
    congr 1
    exact negated_congr_rel fun y hy _ => (heq y hy).symm
  exact ⟨hst, fun f hf x hx => System.stable_unique hr hf hst x hx⟩

/-! ## フィールドのカード -/

/-- フィールドのカード1枚（コントロールするプレイヤー・位置・カード） -/
structure FieldCard where
  q : PlayerId
  i : Nat
  sl : Slot
deriving Repr, DecidableEq

/-- フィールドのカードすべて（`true` のプレイヤーのものから） -/
def fieldCards (g : State) : List FieldCard :=
  [true, false].flatMap fun q => (g q).field.zipIdx.map fun x => ⟨q, x.2, x.1⟩

/-- このカードが効果を出すときの、効果を出したもの -/
def FieldCard.src (r : Rules) (x : FieldCard) : Src := { p := x.q, self := some (x.q, x.i), cell := r.cellOf x.q x.sl }

/-- カード `x` を、カード `y` の効果から見た情報 -/
def FieldCard.viewBy (r : Rules) (x y : FieldCard) : View := x.sl.view r x.q x.i (y.src r)

/-- `y` が `x` の効果を無効にする（`y` が表側表示で、無効化の範囲に `x` が合う） -/
def FieldCard.negates (r : Rules) (y x : FieldCard) : Bool :=
  y.sl.faceUp && y.sl.card.mods.any fun m => match m.negSel? with
    | some s => s.matches (x.viewBy r y)
    | none => false

/-- フィールドのカードの無効の関係 -/
def negSystem (r : Rules) (fs : List FieldCard) : System :=
  ⟨fs.length, fun y x => match fs[y]?, fs[x]? with
    | some a, some b => a.negates r b
    | _, _ => false⟩

theorem Selector.mayMatch_of_matches {r : Rules} {s : Selector} {x : FieldCard} {src : Src}
    (h : s.matches (x.sl.view r x.q x.i src) = true) : s.mayMatch r x.sl.card = true := by
  simp only [Selector.matches, Slot.view, Bool.and_eq_true] at h
  simp only [Selector.mayMatch, Bool.and_eq_true, Rules.kindOf?] at h ⊢
  exact ⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩

theorem FieldCard.mayNegate_of_negates {r : Rules} {y x : FieldCard} (h : y.negates r x = true) :
    mayNegate r y.sl.card x.sl.card = true := by
  simp only [negates, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨-, m, hm, hs⟩ := h
  simp only [mayNegate, List.any_eq_true]
  refine ⟨m, hm, ?_⟩
  split at hs
  · rename_i s hsel
    simp only [hsel]
    exact Selector.mayMatch_of_matches hs
  · simp at hs

/-- **定理**：カードの段階の順位付けがあり、フィールドのカードがどれもそのカードの集まりにあれば、
フィールドの無効の関係にも順位付けがある -/
theorem fieldNeg_ranked {r : Rules} {cards : List Card} {rank : Card → Nat} (hok : negRankOK r cards rank = true)
    {fs : List FieldCard} (hin : ∀ x ∈ fs, x.sl.card ∈ cards) :
    (negSystem r fs).Ranked fun i => (fs[i]?.map fun x => rank x.sl.card).getD 0 := by
  intro y hy x hx hrel
  simp only [negSystem] at hy hx hrel ⊢
  have hy' : fs[y]? = some fs[y] := List.getElem?_eq_getElem hy
  have hx' : fs[x]? = some fs[x] := List.getElem?_eq_getElem hx
  rw [hy', hx'] at hrel ⊢
  simp only [Option.map_some, Option.getD_some]
  have hm := FieldCard.mayNegate_of_negates hrel
  simp only [negRankOK, List.all_eq_true] at hok
  have := hok _ (hin _ (List.getElem_mem hy)) _ (hin _ (List.getElem_mem hx))
  simp only [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  exact this

/-- 盤面 `g` で、フィールドのカードが無効になっていないか（`fieldCards g` の順） -/
def negStatus (r : Rules) (g : State) : List Bool := (negSystem r (fieldCards g)).settle

/-- 盤面 `g` で、効果が働くフィールドのカード（無効になっていないもの） -/
def activeCards (r : Rules) (g : State) : List FieldCard :=
  ((fieldCards g).zip (negStatus r g)).filterMap fun x => if x.2 then some x.1 else none

/-- `q` のフィールドの `i` 番目のカードが無効になっている -/
def State.negatedAt (r : Rules) (g : State) (q : PlayerId) (i : Nat) : Bool :=
  !((fieldCards g).zip (negStatus r g)).any fun x => x.1.q == q && x.1.i == i && x.2

/-- 無効の判定を盤面に結びつけた形：形式の検査を通ったゲームで、フィールドのカードがどれもゲームのカードなら、
計算した判定は安定で、安定な判定はそれだけ -/
theorem negStatus_unique {g : Game} (wf : g.WellFormed) {s : State}
    (hin : ∀ x ∈ fieldCards s, x.sl.card ∈ g.cards) :
    (negSystem g.rules (fieldCards s)).Stable (readSt (negStatus g.rules s)) ∧
      ∀ f, (negSystem g.rules (fieldCards s)).Stable f →
        ∀ x < (fieldCards s).length, f x = readSt (negStatus g.rules s) x :=
  System.settle_stable (fieldNeg_ranked (Game.wf_negRank wf) hin)

/-! ## 修正 -/

/-- 働いている常在効果の修正と、そのカード -/
def activeMods (r : Rules) (g : State) : List (FieldCard × Mod) :=
  (activeCards r g).flatMap fun y => if y.sl.faceUp then y.sl.card.mods.map (y, ·) else []

/-- 常在効果の加算を、カードの一時的な補正に足した盤面（戦闘で値を読むためだけに使う。カードの並びは変えない） -/
def effState (r : Rules) (g : State) : State :=
  let ms := activeMods r g
  State.mk' fun q => { g q with field := (g q).field.zipIdx.map fun x =>
    let me : FieldCard := ⟨q, x.2, x.1⟩
    { x.1 with bonus := x.1.bonus ++ ms.filterMap fun
      | (y, .addParam sel id n) => if sel.matches (me.viewBy r y) then some ⟨id, n⟩ else none
      | _ => none } }

theorem effState_field_length (r : Rules) (g : State) (q : PlayerId) :
    (effState r g q).field.length = (g q).field.length := by
  cases q <;> simp [effState, State.mk', State.get]

/-- `p` は基本アクション `id` を禁止されている -/
def State.forbidsAction (r : Rules) (g : State) (p : PlayerId) (id : String) : Bool :=
  (activeMods r g).any fun
    | (y, .forbidAction who id') => who.player (y.src r) == p && id' == id
    | _ => false

/-- `p` は、自分の `k` 番目のカード `sl` の効果の発動を禁止されている -/
def State.forbidsActivate (r : Rules) (g : State) (p : PlayerId) (k : Nat) (sl : Slot) : Bool :=
  (activeMods r g).any fun
    | (y, .forbidActivate who sel) => who.player (y.src r) == p && sel.matches ((⟨p, k, sl⟩ : FieldCard).viewBy r y)
    | _ => false

end CardGen.Next
