import CardGen.Next.WellFormed

/-!
# 版 12：見本と検査のテスト

遊戯王風のルール（段階 2 までの分）と、形式の検査のテスト。
-/

namespace CardGen.Next.Sample
open CardGen.Next Lean

def rules : Rules :=
  { enums := [
      { name := ⟨Builtin.cardKind, "カードの種類"⟩,
        values := [⟨Builtin.unit, "モンスター"⟩, ⟨"spell", "魔法"⟩, ⟨"trap", "罠"⟩] },
      { name := ⟨Builtin.sequence, "フェイズ"⟩,
        values := [⟨Builtin.draw, "ドローフェイズ"⟩, ⟨"standby", "スタンバイフェイズ"⟩, ⟨Builtin.main, "メインフェイズ"⟩,
          ⟨Builtin.battle, "バトルフェイズ"⟩, ⟨Builtin.«end», "エンドフェイズ"⟩] },
      { name := ⟨"attribute", "属性"⟩, values := [⟨"dark", "闇属性"⟩, ⟨"light", "光属性"⟩] },
      { name := ⟨"race", "種族"⟩, values := [⟨"warrior", "戦士族"⟩, ⟨"spellcaster", "魔法使い族"⟩] }],
    deckSize := 40,
    types := [
      { name := ⟨"monster-card", "モンスターカード"⟩, kind := Builtin.unit, enums := ["attribute", "race"],
        params := [{ name := ⟨"level", "レベル"⟩ }, { name := ⟨"attack-power", "攻撃力"⟩, role := .attack },
          { name := ⟨"defense-power", "守備力"⟩, role := .defense }] },
      { name := ⟨"magic-card", "魔法カード"⟩, kind := "spell" },
      { name := ⟨"trap-card", "罠カード"⟩, kind := "trap" }],
    playerParams := [{ name := ⟨"life", "ライフポイント"⟩, init := 8000, role := .life }] }

def darkMagician : Card :=
  { name := ⟨"dark-magician", "ブラック・マジシャン"⟩, type := "monster-card",
    values := [⟨"attribute", "dark"⟩, ⟨"race", "spellcaster"⟩],
    params := [⟨"level", 7⟩, ⟨"attack-power", 2500⟩, ⟨"defense-power", 2100⟩] }

def thunderbolt : Card := { name := ⟨"thunderbolt", "サンダーボルト"⟩, type := "magic-card" }

def game : Game := { version := currentVersion, rules, cards := [darkMagician, thunderbolt] }

#guard game.check = []
#guard match (fromJson? (toJson game) : Except String Game) with
  | .ok g => g == game
  | .error _ => false
#guard rules.roleValue? darkMagician .attack == some 2500
#guard rules.roleValue? darkMagician .defense == some 2100
#guard rules.roleValue? thunderbolt .attack == none

/-! ## ルールの検査 -/

-- デッキが少ない
#guard ({ rules with deckSize := 9 }).check == ["ルール：デッキの枚数（9枚）は 10 枚以上にしてください"]
-- ユニットがない（ユニットの型の種類も無効になる）
#guard ({ rules with enums := rules.enums.map fun (e : Enum) =>
    { e with values := e.values.filter (·.id != Builtin.unit) } }).check ==
  ["ルール：集合「card-kind」に必ずある要素「unit」がありません",
   "オブジェクトの型「monster-card」：カードの種類「unit」は集合「card-kind」にありません"]
-- シーケンスの集合がない
#guard ({ rules with enums := rules.enums.filter (·.name.id != Builtin.sequence) }).check.length == 4
-- 要素の物理名の重複と、空の表示名
#guard ({ rules with enums := rules.enums ++ [({ name := ⟨"x", ""⟩, values := [.ofId "a", .ofId "a"] } : Enum)] }).check ==
  ["集合「x」の表示名が空です", "集合「x」の要素の物理名が重複しています：a"]
-- ユニットの型に守備力がない
def noDefense : ObjectType :=
  { name := .ofId "m", kind := Builtin.unit, params := [{ name := .ofId "atk", role := .attack }] }
#guard ({ rules with types := [noDefense] }).check ==
  ["オブジェクトの型「m」：ユニットの型は、守備力の役割のパラメータをちょうど1つ持ちます"]
-- ユニットでない型が攻撃力を持つ・ない集合・カードの種類を集合として持つ
def badSpell : ObjectType :=
  { name := .ofId "s", kind := "spell", enums := ["card-kind", "nothing"],
    params := [{ name := .ofId "atk", role := .attack }] }
#guard ({ rules with types := [badSpell] }).check ==
  ["オブジェクトの型「s」：集合「card-kind」はルールにないか、カードの種類です",
   "オブジェクトの型「s」：集合「nothing」はルールにないか、カードの種類です",
   "オブジェクトの型「s」：攻撃力・守備力の役割のパラメータは、ユニットの型だけが持てます"]
-- ライフの役割が2つ
#guard ({ rules with playerParams := rules.playerParams ++ [({ name := .ofId "life2", init := 1, role := .life } : PlayerParam)] }).check ==
  ["ルール：ライフの役割のプレイヤーのパラメータは、多くても1つです"]

/-! ## カードの検査 -/

-- 型がない
#guard ({ game with cards := [({ thunderbolt with type := "nothing" } : Card)] }).check ==
  ["カード「thunderbolt」：オブジェクトの型「nothing」はルールにありません"]
-- パラメータの順番が違う・集合の値が要素でない
def badMagician : Card :=
  { darkMagician with
    values := [⟨"attribute", "fire"⟩, ⟨"race", "spellcaster"⟩],
    params := [⟨"attack-power", 2500⟩, ⟨"level", 7⟩, ⟨"defense-power", 2100⟩] }
#guard ({ game with cards := [badMagician] }).check ==
  ["カード「dark-magician」：「fire」は集合「attribute」の要素ではありません",
   "カード「dark-magician」：パラメータの値は、型「monster-card」のパラメータ（level・attack-power・defense-power）を順に持ちます"]
-- カードの物理名の重複
#guard ({ game with cards := [thunderbolt, thunderbolt] }).check ==
  ["カードの物理名が重複しています：thunderbolt"]
-- 版が違う
#guard ({ game with version := 11 }).check == ["中間表現の版 11 には対応していません（対応は 12）"]

end CardGen.Next.Sample
