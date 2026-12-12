import CardGen.Next.Model

/-!
# 版 12：インタラクションとカードの流れ

どのインタラクション（`Op`）も、カードの流れを守る：

- `Op.run_cards_perm`：カードを作らず、消さない（1人分のカードすべては、並べ替えを除いて変わらない）
- `Op.run_grave_prefix`：墓地は後ろに足されるだけ（墓地から取り出さない）
- `Op.run_deck_suffix`：デッキは上から減るだけ（デッキに戻さない・足さない）

インタラクションの列（`Op.applyAll`）についても同じことが言える（`Op.applyAll_*`）。段階 4・5 で作る対戦の動きは、
どれもインタラクションの列なので、今の版の `cards_perm`・`grave_prefix`・`deck_suffix` に当たる性質は、ここから出る。

インタラクションを足すときは、この3つを守るかどうかを決める。守らないもの（墓地から回収・トークンの生成）を
足すと、ここの証明が通らなくなる。
-/

namespace CardGen.Next

/-! ## 位置の一覧で選ぶことと並べ替え -/

theorem pick_keep_perm (ks : List Nat) (l : List α) : (pickIdx ks l ++ keepIdx ks l).Perm l := by
  unfold pickIdx keepIdx
  rw [← List.map_append]
  have := (List.filter_append_perm (fun x : α × Nat => ks.contains x.2) l.zipIdx).map Prod.fst
  rwa [List.zipIdx_map_fst] at this

theorem map_pick_keep_perm (ks : List Nat) (l : List α) (f : α → β) :
    ((pickIdx ks l).map f ++ (keepIdx ks l).map f).Perm (l.map f) := by
  rw [← List.map_append]
  exact (pick_keep_perm ks l).map f

theorem map_updIdx (ks : List Nat) (f : α → α) (l : List α) (g : α → β) (h : ∀ a, g (f a) = g a) :
    (updIdx ks f l).map g = l.map g := by
  unfold updIdx
  rw [List.map_map]
  have : (g ∘ fun x : α × Nat => if ks.contains x.2 then f x.1 else x.1) = g ∘ Prod.fst := by
    funext x
    simp only [Function.comp]
    split <;> simp [h]
  rw [this, ← List.map_map, List.zipIdx_map_fst]

/-! ## 1つのインタラクション -/

/-- 手札から1枚を別の場所へ移しても、カードの数え方は変わらない -/
theorem count_erase_add {c a : Card} {l : List Card} (hc : c ∈ l) :
    (l.erase c).count a + (if c = a then 1 else 0) = l.count a := by
  have hpos := List.count_pos_iff.2 hc
  rw [List.count_erase]
  by_cases h : c = a
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
    omega
  · simp [h]

theorem Op.run_cards_perm (o : Op) (s : PState) : (o.run s).cards.Perm s.cards := by
  cases o
  case draw p =>
    simp only [run]
    split
    · exact .refl _
    · rename_i c d hd
      rw [List.perm_iff_count]
      intro a
      simp only [PState.cards, hd, List.count_append, List.count_cons, List.count_nil]
      omega
  case summon p c i j up =>
    simp only [run]
    split
    · rename_i hc
      rw [List.perm_iff_count]
      intro a
      have := count_erase_add (a := a) hc
      simp only [PState.cards, List.count_append, List.map_append, List.map_cons, List.map_nil,
        List.count_cons, List.count_nil, beq_iff_eq] at this ⊢
      by_cases h : c = a <;> simp only [h, ↓reduceIte] at this ⊢ <;> omega
    · exact .refl _
  case discard p c =>
    simp only [run]
    split
    · rename_i hc
      rw [List.perm_iff_count]
      intro a
      have := count_erase_add (a := a) hc
      simp only [PState.cards, List.count_append, List.count_cons, List.count_nil, beq_iff_eq] at this ⊢
      by_cases h : c = a <;> simp only [h, ↓reduceIte] at this ⊢ <;> omega
    · exact .refl _
  case toGrave p ks =>
    rw [List.perm_iff_count]
    intro a
    have := (map_pick_keep_perm ks s.field (·.card)).count_eq a
    simp only [run, PState.cards, List.count_append] at this ⊢
    omega
  case toHand p ks =>
    rw [List.perm_iff_count]
    intro a
    have := (map_pick_keep_perm ks s.field (·.card)).count_eq a
    simp only [run, PState.cards, List.count_append] at this ⊢
    omega
  case addPlayer => exact .refl _
  case damageCards p ks n =>
    simp only [run, PState.cards]
    rw [map_updIdx ks (fun sl : Slot => { sl with damage := sl.damage + n }) s.field (·.card) (fun _ => rfl)]
  case addBonus p ks id n =>
    simp only [run, PState.cards]
    rw [map_updIdx ks (fun sl : Slot => { sl with bonus := addValue id n sl.bonus }) s.field (·.card) (fun _ => rfl)]
  case setTapped p ks b =>
    simp only [run, PState.cards]
    rw [map_updIdx ks (fun sl : Slot => { sl with tapped := b }) s.field (·.card) (fun _ => rfl)]
  case clearTemp =>
    simp only [run, PState.cards, List.map_map]
    exact .refl _

theorem Op.run_grave_prefix (o : Op) (s : PState) : s.grave <+: (o.run s).grave := by
  cases o
  case toGrave => exact List.prefix_append _ _
  case discard p c =>
    simp only [run]
    split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  all_goals simp only [run]; (try split) <;> exact List.prefix_refl _

theorem Op.run_deck_suffix (o : Op) (s : PState) : (o.run s).deck <:+ s.deck := by
  cases o
  case draw p =>
    simp only [run]
    split
    · exact List.suffix_refl _
    · rename_i c d hd
      rw [hd]
      exact List.suffix_cons _ _
  all_goals simp only [run]; (try split) <;> exact List.suffix_refl _

/-! ## 盤面と、インタラクションの列 -/

/-- インタラクションを実行しても、どのプレイヤーについても、変わるのは自分の状態をそのインタラクションで変えた分だけ -/
theorem Op.apply_at (o : Op) (g : State) (q : PlayerId) :
    o.apply g q = g q ∨ o.apply g q = o.run (g q) := by
  unfold apply
  by_cases h : q = o.player
  · subst h
    exact .inr (by simp)
  · exact .inl (State.set_other _ _ h)

/-- カードの流れの3つの性質をまとめたもの：`g` から `g'` で、どのプレイヤーについても守られる -/
def Flows (g g' : State) : Prop :=
  ∀ q, (g' q).cards.Perm (g q).cards ∧ (g q).grave <+: (g' q).grave ∧ (g' q).deck <:+ (g q).deck

theorem Flows.refl (g : State) : Flows g g := fun _ => ⟨.refl _, List.prefix_refl _, List.suffix_refl _⟩

theorem Flows.trans {g g' g'' : State} (h₁ : Flows g g') (h₂ : Flows g' g'') : Flows g g'' := fun q =>
  ⟨(h₂ q).1.trans (h₁ q).1, (h₁ q).2.1.trans (h₂ q).2.1, (h₂ q).2.2.trans (h₁ q).2.2⟩

theorem Op.apply_flows (o : Op) (g : State) : Flows g (o.apply g) := fun q => by
  rcases o.apply_at g q with h | h <;> rw [h]
  · exact ⟨.refl _, List.prefix_refl _, List.suffix_refl _⟩
  · exact ⟨o.run_cards_perm _, o.run_grave_prefix _, o.run_deck_suffix _⟩

theorem Op.applyAll_flows (os : List Op) (g : State) : Flows g (Op.applyAll os g) := by
  induction os generalizing g with
  | nil => exact Flows.refl g
  | cons o os ih => exact (o.apply_flows g).trans (ih (o.apply g))

end CardGen.Next
