import CardGen.Next.Effect
import CardGen.Next.WellFormed

/-!
# 版 12：ターンのある対戦（段階 5a）

`ルール設計メモ.md` の「ターンの定義」のうち、シーケンスと基本アクションと優先権の部分。攻撃は段階 5b、
効果の発動・スタック・誘発の待ちは段階 5c で足す。

- 1ターンは、ルールの `turn`（シーケンスの並び `Phase` の列）を先頭から順に進む
- シーケンスに入ると、その始めの基本アクション（ドロー）を行う（発生条件を満たすものだけ。例：先攻の最初のターンは引かない）
- ターンプレイヤーは、優先権を持つとき、今のシーケンスの任意の基本アクションを行える（発生条件と回数の上限の範囲で）。
  回数は、基本アクションの物理名ごとに、ターンかシーケンスで数える
- 次のシーケンスへ進む（`advance`）のはターンプレイヤーで、優先権を持ち、今のシーケンスの終わりの基本アクション
  （手札の上限）を満たしているときだけ。最後のシーケンスを終えると、ダメージと一時的な補正を消し、相手のターンになる
- 優先権：動いた本人が持ち続ける。パスすると相手に移る。両者が続けてパスしたら（スタックも攻撃もないので）何も起きず、
  優先権はターンプレイヤーに戻る

証明：
- `TReachable.flows`：対戦のどの盤面も、カードの流れを守る。ここから、カードはデッキの並べ替え（`TReachable.cards_perm`）、
  デッキは開始時のデッキの後ろの部分（`TReachable.deck_suffix`）、が出る
- `TReachable.uses_le`：どの基本アクションも、決めた回数を超えて実行されない（今の版の `summons_le`・`placed_le` に当たる）
-/

namespace CardGen.Next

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
deriving Repr, DecidableEq

/-- ターンのある対戦の状態 -/
structure Match where
  g : State
  turn : TurnInfo

/-- 対戦の手 -/
inductive Move
  /-- ターンプレイヤーが、今のシーケンスの `i` 番目の任意の基本アクションを行う（選ぶものがあれば `o`） -/
  | basic (i : Nat) (o : Option Op)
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

/-- 基本アクションを、プレイヤー `p` が盤面 `g` で、選んだもの `o` で行うときの `Op` の列（できなければ `none`） -/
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

/-- 1つの手を指したあとの対戦（指せない手なら `none`） -/
def Match.step? (r : Rules) (m : Match) : Move → Option Match
  | .basic i o =>
    match r.turn[m.turn.phase]? with
    | none => none
    | some ph =>
      match ph.actions[i]? with
      | none => none
      | some a =>
        if m.turn.prio == m.turn.tp && a.cond.holds m.turn && Limit.allows m.turn a.name.id a.limit then
          match a.kind.ops? r m.g m.turn.tp o with
          | some os =>
            let t : TurnInfo :=
              { m.turn with turnUses := a.name.id :: m.turn.turnUses, seqUses := a.name.id :: m.turn.seqUses,
                            passed := false }
            some { g := Op.applyAll os m.g, turn := t }
          | none => none
        else none
  | .fulfill i o =>
    match r.turn[m.turn.phase]? with
    | none => none
    | some ph =>
      match ph.atEnd[i]? with
      | none => none
      | some a =>
        if m.turn.prio == m.turn.tp then
          match a.kind.ops? r m.g m.turn.tp (some o) with
          | some os => some { g := Op.applyAll os m.g, turn := { m.turn with passed := false } }
          | none => none
        else none
  | .pass =>
    if m.turn.passed then some { m with turn := { m.turn with prio := m.turn.tp, passed := false } }
    else some { m with turn := { m.turn with prio := !m.turn.prio, passed := true } }
  | .advance =>
    match r.turn[m.turn.phase]? with
    | none => none
    | some ph =>
      if m.turn.prio == m.turn.tp && ph.atEnd.all (·.kind.done m.g m.turn.tp) then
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

theorem Match.enter_g (r : Rules) (m : Match) (g : State) :
    ∃ os, (Match.enter r { m with g }).g = Op.applyAll os g := by
  unfold enter
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], rfl⟩

theorem Match.step?_flows {r : Rules} {m m' : Match} {mv : Move} (h : m.step? r mv = some m') : Flows m.g m'.g := by
  cases mv with
  | basic i o =>
    simp only [step?] at h
    split at h; · simp at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h; exact Op.applyAll_flows _ _
      · simp at h
    · simp at h
  | fulfill i o =>
    simp only [step?] at h
    split at h; · simp at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h; exact Op.applyAll_flows _ _
      · simp at h
    · simp at h
  | pass =>
    simp only [step?] at h
    split at h <;> (cases h; exact Flows.refl _)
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

/-! ## 基本アクションの回数 -/

theorem Rules.mem_allActions {r : Rules} {ph : Phase} (hph : ph ∈ r.turn) {a : BasicAction} (ha : a ∈ ph.actions) :
    a ∈ r.allActions := by
  simp only [allActions, List.mem_flatMap, List.mem_append]
  exact ⟨ph, hph, .inl (.inr ha)⟩

theorem Match.enter_turn (r : Rules) (m : Match) : (Match.enter r m).turn = m.turn := by
  unfold enter
  split <;> rfl

/-- 回数の上限を守っている -/
def UsesOK (r : Rules) (t : TurnInfo) : Prop :=
  ∀ a ∈ r.allActions, ∀ n,
    (a.limit = some ⟨n, .turn⟩ → t.turnUses.count a.name.id ≤ n) ∧
    (a.limit = some ⟨n, .sequence⟩ → t.seqUses.count a.name.id ≤ n)

theorem usesOK_empty (r : Rules) (t : TurnInfo) (h1 : t.turnUses = []) (h2 : t.seqUses = []) : UsesOK r t := by
  intro a _ n
  simp [h1, h2]

theorem Match.step?_usesOK {r : Rules} (wf : r.WellFormed) {m m' : Match} {mv : Move}
    (h : m.step? r mv = some m') (hu : UsesOK r m.turn) : UsesOK r m'.turn := by
  cases mv with
  | basic i o =>
    simp only [step?] at h
    split at h; · simp at h
    rename_i ph hph
    split at h; · simp at h
    rename_i a ha
    split at h
    · rename_i hc
      split at h
      · cases h
        have hph' : ph ∈ r.turn := List.mem_of_getElem? hph
        have ha' : a ∈ r.allActions := Rules.mem_allActions hph' (List.mem_of_getElem? ha)
        simp only [Bool.and_eq_true] at hc
        obtain ⟨-, hlim⟩ := hc
        intro b hb n
        by_cases hid : b.name.id = a.name.id
        · have hab : b = a := Rules.wf_actions wf b hb a ha' hid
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
      · simp at h
    · simp at h
  | fulfill i o =>
    simp only [step?] at h
    split at h; · simp at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h; exact hu
      · simp at h
    · simp at h
  | pass =>
    simp only [step?] at h
    split at h <;> (cases h; exact hu)
  | advance =>
    simp only [step?] at h
    split at h; · simp at h
    split at h
    · split at h
      · cases h
        rw [Match.enter_turn]
        intro a ha n
        exact ⟨(hu a ha n).1, fun _ => by simp⟩
      · cases h
        rw [Match.enter_turn]
        exact usesOK_empty r _ rfl rfl
    · simp at h

/-- どの基本アクションも、決めた回数を超えて実行されない（ターンで数えるものも、シーケンスで数えるものも） -/
theorem TReachable.uses_le {r : Rules} (wf : r.WellFormed) {decks : PlayerId → List Card} {first : PlayerId}
    {m : Match} (h : TReachable r decks first m) : UsesOK r m.turn := by
  induction h with
  | start =>
    simp only [Match.start, Match.enter_turn]
    exact usesOK_empty r _ rfl rfl
  | step _ hs ih => exact Match.step?_usesOK wf hs ih

end CardGen.Next
