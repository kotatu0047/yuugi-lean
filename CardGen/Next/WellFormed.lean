import CardGen.Next.IR

/-!
# 版 12：形式の検査の意味

`Game.check`（`CardGen/Next/IR.lean`）が空なら、`ルール設計メモ.md` の決まりを満たすことを示す。

- `Rules.wf_basic`：デッキは 10 枚以上、必ずある集合と要素がある、物理名は重ならない、ライフの役割は多くても1つ
- `Rules.wf_names`：集合と要素の名前は空でない
- `Rules.wf_type`：オブジェクトの型のカードの種類は集合「カードの種類」の要素。ユニットの型は攻撃力と守備力の役割の
  パラメータをちょうど1つずつ持ち、ほかの型はどちらも持たない
- `Game.wf_card`：カードには型があり、型の集合とパラメータの値を、型に書いた順に持つ。集合の値はその集合の要素
- `Game.roleValue_isSome`：ユニットのカードには、攻撃力と守備力の値がある（戦闘はこれを使う）
- `Rules.wf_roles`：デッキと墓地の役割のゾーンは、ちょうど1つずつある
-/

namespace CardGen.Next

theorem nodupCheck_eq_nil {what : String} {l : List String} (h : nodupCheck what l = []) : l.Nodup := by
  unfold nodupCheck at h
  split at h
  · assumption
  · simp at h

theorem requiredCheck_eq_nil {r : Rules} {ev : String × String} (h : requiredCheck r ev = []) :
    r.Has ev.1 ev.2 := by
  unfold requiredCheck at h
  split at h
  · exact (r.hasB_iff _ _).1 (by assumption)
  · split at h <;> simp at h

theorem Name.check_eq_nil {what : String} {n : Name} (h : n.check what = []) : n.id ≠ "" ∧ n.label ≠ "" := by
  simp only [Name.check, List.append_eq_nil_iff] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro hid
    simp [hid] at h1
  · intro hl
    simp [hl] at h2

/-- `Rules.check` を部分に分ける -/
theorem Rules.check_parts {r : Rules} (h : r.WellFormed) :
    (if Builtin.minDeckSize ≤ r.deckSize then [] else
      [s!"ルール：デッキの枚数（{r.deckSize}枚）は {Builtin.minDeckSize} 枚以上にしてください"]) = [] ∧
    (∀ e ∈ r.enums, e.check = []) ∧
    nodupCheck "ルール：集合の物理名" (r.enums.map (·.name.id)) = [] ∧
    (∀ ev ∈ Builtin.required, requiredCheck r ev = []) ∧
    (∀ t ∈ r.types, t.check r = []) ∧
    nodupCheck "ルール：オブジェクトの型の物理名" (r.types.map (·.name.id)) = [] ∧
    (∀ p ∈ r.playerParams, p.name.check "プレイヤーのパラメータ" = []) ∧
    nodupCheck "ルール：プレイヤーのパラメータの物理名" (r.playerParams.map (·.name.id)) = [] ∧
    (if (r.playerParams.filter (·.role == .life)).length ≤ 1 then [] else
      ["ルール：ライフの役割のプレイヤーのパラメータは、多くても1つです"]) = [] ∧
    (∀ z ∈ r.zones, z.check r = []) ∧
    nodupCheck "ルール：ゾーンの物理名" (r.zones.map (·.name.id)) = [] ∧
    r.roleCheck = [] ∧ r.cellsCheck = [] ∧ r.turnCheck = [] := by
  simpa only [WellFormed, check, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, and_assoc] using h

theorem Rules.wf_basic {r : Rules} (h : r.WellFormed) :
    Builtin.minDeckSize ≤ r.deckSize ∧
    (∀ ev ∈ Builtin.required, r.Has ev.1 ev.2) ∧
    (r.enums.map (·.name.id)).Nodup ∧
    (∀ e ∈ r.enums, (e.values.map (·.id)).Nodup) ∧
    (r.types.map (·.name.id)).Nodup ∧
    (r.playerParams.map (·.name.id)).Nodup ∧
    (r.playerParams.filter (·.role == .life)).length ≤ 1 := by
  obtain ⟨hd, he, hn, hr, -, hT, -, hP, hL, -⟩ := r.check_parts h
  refine ⟨?_, fun ev hev => requiredCheck_eq_nil (hr ev hev), nodupCheck_eq_nil hn, fun e he' => ?_,
    nodupCheck_eq_nil hT, nodupCheck_eq_nil hP, ?_⟩
  · split at hd
    · assumption
    · simp at hd
  · have := he e he'
    simp only [Enum.check, List.append_eq_nil_iff] at this
    exact nodupCheck_eq_nil this.2
  · split at hL
    · assumption
    · simp at hL

theorem Rules.wf_names {r : Rules} (h : r.WellFormed) :
    ∀ e ∈ r.enums, e.name.id ≠ "" ∧ e.name.label ≠ "" ∧ ∀ v ∈ e.values, v.id ≠ "" ∧ v.label ≠ "" := by
  obtain ⟨-, he, -⟩ := r.check_parts h
  intro e he'
  have := he e he'
  simp only [Enum.check, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at this
  obtain ⟨⟨hname, hvals⟩, -⟩ := this
  exact ⟨(Name.check_eq_nil hname).1, (Name.check_eq_nil hname).2, fun v hv => Name.check_eq_nil (hvals v hv)⟩

theorem Rules.wf_type {r : Rules} (h : r.WellFormed) {t : ObjectType} (ht : t ∈ r.types) :
    r.Has Builtin.cardKind t.kind ∧ (t.params.map (·.name.id)).Nodup ∧
    (t.kind = Builtin.unit → t.roleCount .attack = 1 ∧ t.roleCount .defense = 1) ∧
    (t.kind ≠ Builtin.unit → t.roleCount .attack = 0 ∧ t.roleCount .defense = 0) := by
  obtain ⟨-, -, -, -, hT, -⟩ := r.check_parts h
  have := hT t ht
  simp only [ObjectType.check, List.append_eq_nil_iff] at this
  obtain ⟨⟨⟨⟨⟨⟨-, hk⟩, -⟩, -⟩, -⟩, hp⟩, hu⟩ := this
  refine ⟨?_, nodupCheck_eq_nil hp, fun hk' => ?_, fun hk' => ?_⟩
  · split at hk
    · exact (r.hasB_iff _ _).1 (by assumption)
    · simp at hk
  · have hb : (t.kind == Builtin.unit) = true := by simp [hk']
    simp only [hb, ↓reduceIte] at hu
    simp only [List.append_eq_nil_iff] at hu
    obtain ⟨ha, hd⟩ := hu
    constructor
    · split at ha
      · assumption
      · simp at ha
    · split at hd
      · assumption
      · simp at hd
  · have hb : (t.kind == Builtin.unit) = false := by simpa using hk'
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hu
    split at hu
    · omega
    · simp at hu

/-- デッキと墓地の役割のゾーンは、ちょうど1つずつある -/
theorem Rules.wf_roles {r : Rules} (h : r.WellFormed) :
    (r.zones.filter (·.role == .deck)).length = 1 ∧ (r.zones.filter (·.role == .grave)).length = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := r.check_parts h
  simp only [Rules.roleCheck, List.append_eq_nil_iff] at hr
  obtain ⟨hd, hg⟩ := hr
  constructor
  · split at hd
    · assumption
    · simp at hd
  · split at hg
    · assumption
    · simp at hg

/-- 同じ物理名の基本アクションは、同じ定義 -/
theorem Rules.wf_actions {r : Rules} (h : r.WellFormed) :
    ∀ a ∈ r.allActions, ∀ b ∈ r.allActions, a.name.id = b.name.id → a = b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := r.check_parts h
  simp only [Rules.turnCheck, List.append_eq_nil_iff] at ht
  obtain ⟨-, hc⟩ := ht
  split at hc
  · rename_i hall
    intro a ha b hb hab
    have := List.all_eq_true.1 (List.all_eq_true.1 hall a ha) b hb
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    exact this.resolve_left (fun hne => hne hab)
  · simp at hc

theorem Game.check_parts {g : Game} (h : g.WellFormed) :
    g.rules.WellFormed ∧ (g.cards.map (·.name.id)).Nodup ∧ (∀ c ∈ g.cards, c.check g.rules = []) ∧
      negRankOK g.rules g.cards (negRank g.rules g.cards) = true := by
  simp only [WellFormed, check, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨-, hr⟩, hn⟩, hc⟩, hneg⟩ := h
  refine ⟨hr, nodupCheck_eq_nil hn, hc, ?_⟩
  unfold negCheck at hneg
  split at hneg
  · assumption
  · simp at hneg

/-- 形式の検査を通ったゲームでは、カードの無効の関係に順位付けがある -/
theorem Game.wf_negRank {g : Game} (h : g.WellFormed) : negRankOK g.rules g.cards (negRank g.rules g.cards) = true :=
  (g.check_parts h).2.2.2

theorem Game.wf_card {g : Game} (h : g.WellFormed) {c : Card} (hc : c ∈ g.cards) :
    ∃ t, g.rules.typeOf? c = some t ∧ t ∈ g.rules.types ∧ c.name.id ≠ "" ∧
      c.values.map (·.enum) = t.enums ∧ (∀ v ∈ c.values, g.rules.Has v.enum v.value) ∧
      c.params.map (·.param) = t.params.map (·.name.id) := by
  have := (g.check_parts h).2.2.1 c hc
  simp only [Card.check, List.append_eq_nil_iff] at this
  obtain ⟨hname, hrest⟩ := this
  cases ht : g.rules.typeOf? c with
  | none => simp [ht] at hrest
  | some t =>
    simp only [ht, List.append_eq_nil_iff] at hrest
    obtain ⟨⟨⟨hv, hvv⟩, hp⟩, -⟩ := hrest
    refine ⟨t, rfl, List.mem_of_find?_eq_some ht, (Name.check_eq_nil hname).1, ?_, ?_, ?_⟩
    · split at hv
      · simpa using (by assumption : (c.values.map (·.enum) == t.enums) = true)
      · simp at hv
    · intro v hv'
      apply (g.rules.hasB_iff _ _).1
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true'] at hvv
      have := hvv v hv'
      simpa using this
    · split at hp
      · simpa using (by assumption : (c.params.map (·.param) == t.params.map (·.name.id)) = true)
      · simp at hp

/-- 役割のパラメータが1つあれば、`paramOf?` はそれを見つける -/
theorem ObjectType.paramOf?_isSome {t : ObjectType} {role : ParamRole} (h : t.roleCount role = 1) :
    ∃ p, t.paramOf? role = some p ∧ p ∈ t.params := by
  unfold roleCount at h
  have : ∃ p ∈ t.params, (p.role == role) = true := by
    cases hf : t.params.filter (·.role == role) with
    | nil => simp [hf] at h
    | cons p _ =>
      have hp : p ∈ t.params.filter (·.role == role) := by simp [hf]
      exact ⟨p, (List.mem_filter.1 hp).1, (List.mem_filter.1 hp).2⟩
  obtain ⟨p, hp, hr⟩ := this
  cases hq : t.paramOf? role with
  | none =>
    simp only [paramOf?, List.find?_eq_none] at hq
    exact absurd hr (by simpa using hq p hp)
  | some q => exact ⟨q, rfl, List.mem_of_find?_eq_some hq⟩

/-- 型のパラメータの物理名なら、カードにその値がある -/
theorem Card.param?_isSome {c : Card} {t : ObjectType} (h : c.params.map (·.param) = t.params.map (·.name.id))
    {p : ParamDef} (hp : p ∈ t.params) : (c.param? p.name.id).isSome := by
  have : p.name.id ∈ c.params.map (·.param) := h ▸ List.mem_map_of_mem hp
  obtain ⟨v, hv, hid⟩ := List.mem_map.1 this
  simp only [param?, Option.isSome_map]
  exact List.find?_isSome.2 ⟨v, hv, by simp [hid]⟩

/-- ユニットのカードには、攻撃力と守備力の値がある -/
theorem Game.roleValue_isSome {g : Game} (h : g.WellFormed) {c : Card} (hc : c ∈ g.cards) {t : ObjectType}
    (ht : g.rules.typeOf? c = some t) (hu : t.kind = Builtin.unit) {role : ParamRole}
    (hr : role = .attack ∨ role = .defense) : (g.rules.roleValue? c role).isSome := by
  obtain ⟨t', ht', htm, -, -, -, hp⟩ := g.wf_card h hc
  rw [ht] at ht'
  cases ht'
  have hcount : t.roleCount role = 1 := by
    have := (Rules.wf_type (g.check_parts h).1 htm).2.2.1 hu
    rcases hr with rfl | rfl
    · exact this.1
    · exact this.2
  obtain ⟨q, hq, hqm⟩ := ObjectType.paramOf?_isSome hcount
  have := Card.param?_isSome hp hqm
  simp only [Rules.roleValue?, ht, hq, Option.bind_eq_bind, Option.bind_some]
  simpa using this

end CardGen.Next
