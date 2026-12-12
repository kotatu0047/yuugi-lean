import CardGen.Next.WellFormed
import CardGen.Next.Effect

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
    playerParams := [{ name := ⟨"life", "ライフポイント"⟩, init := 8000, role := .life }],
    zones := [
      { name := ⟨"monster-zone", "モンスターゾーン"⟩, count := 5, capacity := .one, role := .plain, onField := true,
        admits := [Builtin.unit], cells := (List.range 5).map fun i => ⟨22 + i, 25⟩ },
      { name := ⟨"spell-trap-zone", "魔法＆罠ゾーン"⟩, count := 5, capacity := .one, role := .plain, onField := true,
        admits := ["spell", "trap"], cells := (List.range 5).map fun i => ⟨22 + i, 26⟩ },
      { name := ⟨"deck-zone", "デッキゾーン"⟩, count := 1, capacity := .many, role := .deck, onField := false,
        admits := [Builtin.unit, "spell", "trap"] },
      { name := ⟨"graveyard", "墓地"⟩, count := 1, capacity := .many, role := .grave, onField := false,
        admits := [Builtin.unit, "spell", "trap"] }] }

def darkMagician : Card :=
  { name := ⟨"dark-magician", "ブラック・マジシャン"⟩, type := "monster-card",
    values := [⟨"attribute", "dark"⟩, ⟨"race", "spellcaster"⟩],
    params := [⟨"level", 7⟩, ⟨"attack-power", 2500⟩, ⟨"defense-power", 2100⟩] }

/-- 相手のモンスターをすべて破壊する -/
def thunderbolt : Card :=
  { name := ⟨"thunderbolt", "サンダーボルト"⟩, type := "magic-card",
    effects := [.activated none [] [.toGrave { kinds := [Builtin.unit], side := .opp }]] }

/-- 手札を1枚捨てて、相手の表側表示のモンスターをすべて破壊する -/
def lightningVortex : Card :=
  { name := ⟨"lightning-vortex", "ライトニング・ボルテックス"⟩, type := "magic-card",
    effects := [.activated none [.discard] [.toGrave { kinds := [Builtin.unit], side := .opp, faceUpOnly := true }]] }

/-- 相手のモンスター1体を対象に、破壊する -/
def fissure : Card :=
  { name := ⟨"fissure", "地割れ"⟩, type := "magic-card",
    effects := [.activated none [] [.toGrave { kinds := [Builtin.unit], side := .opp, target := true }]] }

/-- 相手に 500 のダメージを与える -/
def hinotama : Card :=
  { name := ⟨"hinotama", "火あぶりの刑"⟩, type := "magic-card",
    effects := [.activated none [] [.addPlayer .opp "life" (-500)]] }

/-- 手札のモンスターを1体召喚する（追加の通常召喚を、その場で行う） -/
def extraSummon : Card :=
  { name := ⟨"extra-summon", "二重召喚もどき"⟩, type := "magic-card",
    effects := [.activated none [] [.summon [Builtin.unit]]] }

def game : Game :=
  { version := currentVersion, rules, cards := [darkMagician, thunderbolt, lightningVortex, fissure, hinotama, extraSummon] }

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
    { e with values := e.values.filter (·.id != Builtin.unit) } }).check.take 2 ==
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
-- 墓地のゾーンがない・マスが重なる
#guard ({ rules with zones := rules.zones.filter (·.role != ZoneRole.grave) }).check ==
  ["ルール：墓地の役割のゾーンがちょうど1つ必要です（0個あります）"]
-- 両方の側のマスが5つずつ重なる
#guard ({ rules with zones := rules.zones.map fun (z : Zone) => { z with cells := z.cells.map fun (c : Cell) => { c with row := 25 } } }).check.length == 10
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
-- 効果の検査：ない種類・ないパラメータ・コストで対象・対象が2つ
def badEffects : Card :=
  { name := .ofId "bad", type := "magic-card",
    effects := [.activated none [.toGrave { target := true }]
      [.toGrave { kinds := ["dragon"] }, .addPlayer .self "mana" 1, .toHand { target := true }, .toGrave { target := true }]] }
#guard ({ game with cards := [badEffects] }).check ==
  ["カード「bad」：範囲のカードの種類「dragon」はルールにありません",
   "カード「bad」：プレイヤーのパラメータ「mana」はルールにありません",
   "カード「bad」：コストでは対象を選べません",
   "カード「bad」：対象を選ぶ範囲は、1つの効果に1つまでです"]
-- 版が違う
#guard ({ game with version := 11 }).check == ["中間表現の版 11 には対応していません（対応は 12）"]

/-! ## インタラクション -/

/-- 対戦の始め：どちらのデッキも ブラック・マジシャン → サンダーボルト → ブラック・マジシャン -/
def g0 : State := fun _ => rules.startState [darkMagician, thunderbolt, darkMagician]

-- 2枚引いて、ブラック・マジシャンをモンスターゾーンの 2 番目のマスに表側表示で召喚する
def g1 : State := Op.applyAll [.draw true, .draw true, .summon true darkMagician 0 2 true] g0
#guard (g1 true).hand == [thunderbolt]
#guard (g1 true).deck == [darkMagician]
#guard (g1 true).field.map (·.card.name.id) == ["dark-magician"]
#guard (g1 false) == (g0 false)
-- 召喚できるのは、そのカードの種類を置けるゾーンの、空いているマスだけ
#guard (Op.summon true darkMagician 0 2 true).ok rules g0 == false   -- 手札にない
#guard (Op.summon true thunderbolt 0 3 true).ok rules g1 == false    -- 魔法はモンスターゾーンに置けない
#guard (Op.summon true thunderbolt 1 3 true).ok rules g1 == true
#guard (Op.summon true thunderbolt 1 5 true).ok rules g1 == false    -- マスの外
-- 相手にライフ 2500 のダメージ、そのあとカードを墓地へ送る
def g2 : State := Op.applyAll [.addPlayer false "life" (-2500), .toGrave true [0]] g1
#guard (g2 false).params == [⟨"life", 5500⟩]
#guard (g2 true).field == [] && (g2 true).grave == [darkMagician]
-- 一時的な補正とタップ、ターンの終わりに補正とダメージが消える
def g3 : State := Op.applyAll [.addBonus true [0] "attack-power" 500, .damageCards true [0] 100,
  .setTapped true [0] true] g1
#guard (g3 true).field.map (·.bonus) == [[⟨"attack-power", 500⟩]]
#guard (g3 true).field.map (fun sl => (sl.damage, sl.tapped)) == [(100, true)]
#guard ((Op.clearTemp true).apply g3 true).field.map (fun sl => (sl.damage, sl.bonus, sl.tapped)) == [(0, [], true)]

/-! ## 効果の解決 -/

/-- `false` のプレイヤーの盤面に、表側表示と裏側表示のブラック・マジシャンがいる -/
def gOpp : State :=
  Op.applyAll [.draw false, .draw false, .draw false, .summon false darkMagician 0 0 true,
    .summon false darkMagician 0 1 false] g0

def acts (c : Card) : List Act :=
  match c.effects with
  | .activated _ _ as :: _ => as
  | _ => []

def costs (c : Card) : List Act :=
  match c.effects with
  | .activated _ cs _ :: _ => cs
  | _ => []

-- サンダーボルト：相手のモンスターがすべて墓地へ
#guard (resolveActs rules { p := true } (acts thunderbolt) [] gOpp false).field == []
#guard (resolveActs rules { p := true } (acts thunderbolt) [] gOpp false).grave == [darkMagician, darkMagician]
-- ライトニング・ボルテックス：表側表示のものだけ。コストは手札を1枚捨てる（選んだものが手札になければ発動できない）
#guard (resolveActs rules { p := true } (acts lightningVortex) [] gOpp false).field.map (·.faceUp) == [false]
#guard actsOK rules { p := true } (costs lightningVortex) [.discard true thunderbolt] (Op.applyAll [.draw true, .draw true] gOpp) == true
#guard actsOK rules { p := true } (costs lightningVortex) [.discard true fissure] (Op.applyAll [.draw true, .draw true] gOpp) == false
#guard actsOK rules { p := true } (costs lightningVortex) [] gOpp == false
-- 地割れ：対象を選ばなければ発動できない。選んだ1体だけを破壊する
#guard targetOK rules gOpp { p := true } (acts fissure) == false
#guard targetOK rules gOpp { p := true, target := some (false, 1) } (acts fissure) == true
#guard targetOK rules gOpp { p := true, target := some (true, 0) } (acts fissure) == false
#guard (resolveActs rules { p := true, target := some (false, 1) } (acts fissure) [] gOpp false).field.map (·.faceUp) == [true]
-- 火あぶりの刑：相手のライフが 500 減る
#guard (resolveActs rules { p := true } (acts hinotama) [] gOpp false).params == [⟨"life", 7500⟩]
-- 召喚する効果：手札のモンスターを選んで召喚する。魔法は選べない
def gHand : State := Op.applyAll [.draw true, .draw true] g0
#guard actsOK rules { p := true } (acts extraSummon) [.summon true darkMagician 0 0 true] gHand == true
#guard actsOK rules { p := true } (acts extraSummon) [.summon true thunderbolt 1 0 true] gHand == false
#guard (resolveActs rules { p := true } (acts extraSummon) [.summon true darkMagician 0 0 true] gHand true).field.length == 1

end CardGen.Next.Sample
