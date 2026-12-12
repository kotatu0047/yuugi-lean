import Lean.Data.Json

/-!
# 版 12：名前の層と必須の集合（段階 1）

`ルール設計メモ.md` の体系を、今の版（`CardGen/IR.lean` の版 11）と並べて作る（`実装計画.md`）。
このファイルは、その最初の段階：

- 名前は、物理名（中間表現と証明で使う、変わらない名前）と表示名（UI とカードに出す名前）を持つ
- ユーザーは任意の集合（C# の enum）を何個でも作れる。集合も要素も名前を持つ
- 必ずある集合と要素：「カードの種類」（要素「ユニット」）と「シーケンス」（要素「ドロー・メイン・バトル・エンド」）。
  ユーザーは表示名を変えられる（例：ユニットを「モンスター」「クリーチャー」と表示する）が、物理名は変えられない
- デッキの枚数 N は 10 以上

形式の検査 `Rules.check` は、問題をすべて日本語で返す。空なら、上の決まりを満たす（`Rules.check_eq_nil`）。
-/

namespace CardGen.Next
open Lean

/-- 物理名と表示名。表示名の既定値は物理名（エディタが入れる） -/
structure Name where
  /-- 物理名 -/
  id : String
  /-- 表示名 -/
  label : String
deriving Repr, DecidableEq, FromJson, ToJson

/-- 表示名を物理名と同じにした名前 -/
def Name.ofId (id : String) : Name := ⟨id, id⟩

/-- ユーザーが作る集合（C# の enum）。要素から直和型ができる -/
structure Enum where
  name : Name
  values : List Name
deriving Repr, DecidableEq, FromJson, ToJson

/-! ## 必ずある集合と要素（物理名） -/

namespace Builtin
/-- 集合「カードの種類」 -/
def cardKind : String := "card-kind"
/-- カードの種類の要素「ユニット」（遊戯王のモンスター、MTG のクリーチャー） -/
def unit : String := "unit"
/-- 集合「シーケンス」（遊戯王のフェイズ） -/
def sequence : String := "sequence"
def draw : String := "draw"
def main : String := "main"
def battle : String := "battle"
def «end» : String := "end"

/-- 必ずある（集合, 要素）の組 -/
def required : List (String × String) :=
  [(cardKind, unit), (sequence, draw), (sequence, main), (sequence, battle), (sequence, «end»)]

/-- デッキの枚数の下限 -/
def minDeckSize : Nat := 10
end Builtin

/-- ゲームのルール（段階 1 の分だけ。段階が進むと増える） -/
structure Rules where
  /-- ユーザーが作る集合（必ずある集合も含む） -/
  enums : List Enum
  /-- 1人あたりのデッキの枚数 N -/
  deckSize : Nat
deriving Repr, DecidableEq, FromJson, ToJson

/-- ルールに、物理名 `e` の集合があり、その要素に物理名 `v` がある -/
def Rules.Has (r : Rules) (e v : String) : Prop :=
  ∃ x ∈ r.enums, x.name.id = e ∧ ∃ y ∈ x.values, y.id = v

def Rules.hasB (r : Rules) (e v : String) : Bool :=
  r.enums.any fun x => x.name.id == e && x.values.any (·.id == v)

theorem Rules.hasB_iff (r : Rules) (e v : String) : r.hasB e v = true ↔ r.Has e v := by
  simp [hasB, Has]

/-! ## 形式の検査 -/

/-- リストの重複した要素 -/
def dups [BEq α] (l : List α) : List α :=
  (l.filter fun a => l.count a > 1).eraseDups

/-- 重複がなければ空、あれば重複した要素を並べた1つの問題 -/
def nodupCheck (what : String) (l : List String) : List String :=
  if l.Nodup then [] else [s!"{what}が重複しています：{"・".intercalate (dups l)}"]

/-- 名前の検査：物理名と表示名が空でない -/
def Name.check (what : String) (n : Name) : List String :=
  (if n.id.isEmpty then [s!"{what}の物理名が空です"] else []) ++
  (if n.label.isEmpty then [s!"{what}「{n.id}」の表示名が空です"] else [])

/-- 集合の検査：名前と、要素の名前。要素の物理名は重ならない -/
def Enum.check (e : Enum) : List String :=
  e.name.check "集合" ++
  e.values.flatMap (·.check s!"集合「{e.name.id}」の要素") ++
  nodupCheck s!"集合「{e.name.id}」の要素の物理名" (e.values.map (·.id))

/-- 必ずある要素の検査 -/
def requiredCheck (r : Rules) (ev : String × String) : List String :=
  if r.hasB ev.1 ev.2 then []
  else if r.enums.any (·.name.id == ev.1) then [s!"ルール：集合「{ev.1}」に必ずある要素「{ev.2}」がありません"]
  else [s!"ルール：必ずある集合「{ev.1}」がありません（要素「{ev.2}」が必要です）"]

def Rules.check (r : Rules) : List String :=
  (if Builtin.minDeckSize ≤ r.deckSize then [] else
    [s!"ルール：デッキの枚数（{r.deckSize}枚）は {Builtin.minDeckSize} 枚以上にしてください"]) ++
  r.enums.flatMap Enum.check ++
  nodupCheck "ルール：集合の物理名" (r.enums.map (·.name.id)) ++
  Builtin.required.flatMap (requiredCheck r)

/-- 形式の検査を通ったルール -/
def Rules.WellFormed (r : Rules) : Prop := r.check = []

instance (r : Rules) : Decidable r.WellFormed := inferInstanceAs (Decidable (_ = _))

/-! ## 検査の意味 -/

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

/-- 形式の検査を通ったルールは、メモの決まりを満たす：デッキは 10 枚以上、必ずある集合と要素がある、
集合の物理名は重ならない、集合ごとに要素の物理名は重ならない、名前は空でない -/
theorem Rules.check_eq_nil {r : Rules} (h : r.WellFormed) :
    Builtin.minDeckSize ≤ r.deckSize ∧
    (∀ ev ∈ Builtin.required, r.Has ev.1 ev.2) ∧
    (r.enums.map (·.name.id)).Nodup ∧
    (∀ e ∈ r.enums, (e.values.map (·.id)).Nodup) ∧
    (∀ e ∈ r.enums, e.name.id ≠ "" ∧ e.name.label ≠ "" ∧ ∀ v ∈ e.values, v.id ≠ "" ∧ v.label ≠ "") := by
  simp only [WellFormed, check, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨⟨hd, he⟩, hn⟩, hr⟩ := h
  refine ⟨?_, fun ev hev => requiredCheck_eq_nil (hr ev hev), nodupCheck_eq_nil hn,
    fun e he' => ?_, fun e he' => ?_⟩
  · split at hd
    · assumption
    · simp at hd
  · simp only [Enum.check, List.append_eq_nil_iff] at he
    exact nodupCheck_eq_nil (he e he').2
  · simp only [Enum.check, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at he
    obtain ⟨⟨hname, hvals⟩, -⟩ := he e he'
    have nm : ∀ {what : String} {n : Name}, n.check what = [] → n.id ≠ "" ∧ n.label ≠ "" := by
      intro what n hc
      simp only [Name.check, List.append_eq_nil_iff] at hc
      obtain ⟨h1, h2⟩ := hc
      constructor
      · intro hid
        simp [hid] at h1
      · intro hl
        simp [hl] at h2
    exact ⟨(nm hname).1, (nm hname).2, fun v hv => nm (hvals v hv)⟩

/-! ## 見本と検査のテスト -/

/-- 必ずある集合だけを持つ、遊戯王風の表示名のルール -/
def sampleRules : Rules :=
  { enums := [
      { name := ⟨Builtin.cardKind, "カードの種類"⟩,
        values := [⟨Builtin.unit, "モンスター"⟩, ⟨"spell", "魔法"⟩, ⟨"trap", "罠"⟩] },
      { name := ⟨Builtin.sequence, "フェイズ"⟩,
        values := [⟨Builtin.draw, "ドローフェイズ"⟩, ⟨"standby", "スタンバイフェイズ"⟩, ⟨Builtin.main, "メインフェイズ"⟩,
          ⟨Builtin.battle, "バトルフェイズ"⟩, ⟨Builtin.«end», "エンドフェイズ"⟩] },
      { name := ⟨"attribute", "属性"⟩, values := [⟨"dark", "闇属性"⟩, ⟨"light", "光属性"⟩] }],
    deckSize := 40 }

#guard sampleRules.check = []
#guard match (fromJson? (toJson sampleRules) : Except String Rules) with
  | .ok r => r == sampleRules
  | .error _ => false
-- デッキが少ない
#guard ({ sampleRules with deckSize := 9 }).check ==
  ["ルール：デッキの枚数（9枚）は 10 枚以上にしてください"]
-- ユニットがない
#guard ({ sampleRules with enums := sampleRules.enums.map fun (e : Enum) =>
    { e with values := e.values.filter (·.id != Builtin.unit) } }).check ==
  ["ルール：集合「card-kind」に必ずある要素「unit」がありません"]
-- シーケンスの集合がない
#guard (({ sampleRules with enums := sampleRules.enums.filter (·.name.id != Builtin.sequence) }).check).length == 4
-- 要素の物理名の重複と、空の表示名
#guard ({ sampleRules with enums := sampleRules.enums ++ [({ name := ⟨"race", ""⟩, values := [.ofId "a", .ofId "a"] } : Enum)] }).check ==
  ["集合「race」の表示名が空です", "集合「race」の要素の物理名が重複しています：a"]

end CardGen.Next
