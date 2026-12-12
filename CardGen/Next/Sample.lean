import CardGen.Next.WellFormed
import CardGen.Next.Turn

/-!
# 版 12：見本と検査のテスト

遊戯王風のルール（段階 2 までの分）と、形式の検査のテスト。
-/

namespace CardGen.Next.Sample
open CardGen.Next Lean

/-- ドローフェイズに1枚引く（先攻の最初のターンは引かない） -/
def drawOne : BasicAction := { name := ⟨"draw", "ドロー"⟩, kind := .draw 1, cond := .notFirstTurn }
/-- 通常召喚：1ターンに1回（メイン1とメイン2を合わせて） -/
def normalSummon : BasicAction :=
  { name := ⟨"normal-summon", "通常召喚"⟩, kind := .summon [Builtin.unit], limit := some ⟨1, .turn⟩ }
/-- 魔法・罠カードを置く（回数の制限なし） -/
def setSpell : BasicAction := { name := ⟨"set-spell", "魔法・罠を置く"⟩, kind := .summon ["spell", "trap"] }
/-- バトルフェイズの攻撃（先攻の最初のターンはできない） -/
def attackAction : BasicAction := { name := ⟨"attack", "攻撃"⟩, kind := .attack, cond := .notFirstTurn }
/-- エンドフェイズの手札の上限 -/
def handLimit : BasicAction := { name := ⟨"hand-limit", "手札の上限"⟩, kind := .discardTo 6 }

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
      { name := ⟨"magic-card", "魔法カード"⟩, kind := "spell", consumed := true },
      { name := ⟨"trap-card", "罠カード"⟩, kind := "trap", anytime := true, consumed := true }],
    playerParams := [{ name := ⟨"life", "ライフポイント"⟩, init := 8000, role := .life }],
    zones := [
      { name := ⟨"monster-zone", "モンスターゾーン"⟩, count := 5, capacity := .one, role := .plain, onField := true,
        admits := [Builtin.unit], cells := (List.range 5).map fun i => ⟨22 + i, 25⟩ },
      { name := ⟨"spell-trap-zone", "魔法＆罠ゾーン"⟩, count := 5, capacity := .one, role := .plain, onField := true,
        admits := ["spell", "trap"], cells := (List.range 5).map fun i => ⟨22 + i, 26⟩ },
      { name := ⟨"deck-zone", "デッキゾーン"⟩, count := 1, capacity := .many, role := .deck, onField := false,
        admits := [Builtin.unit, "spell", "trap"] },
      { name := ⟨"graveyard", "墓地"⟩, count := 1, capacity := .many, role := .grave, onField := false,
        admits := [Builtin.unit, "spell", "trap"] }],
    handSize := 5,
    turn := [
      { seq := Builtin.draw, atStart := [drawOne] },
      { seq := "standby" },
      { seq := Builtin.main, actions := [normalSummon, setSpell] },
      { seq := Builtin.battle, actions := [attackAction] },
      { seq := Builtin.main, actions := [normalSummon, setSpell] },
      { seq := Builtin.«end», atEnd := [handLimit] }] }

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

/-- 相手のモンスターが攻撃を宣言したとき、相手のモンスターをすべて破壊する -/
def mirrorForce : Card :=
  { name := ⟨"mirror-force", "聖なるバリア －ミラーフォース－もどき"⟩, type := "trap-card",
    effects := [.activated (some (.attackDeclared { kinds := [Builtin.unit], side := .opp })) []
      [.toGrave { kinds := [Builtin.unit], side := .opp }]] }

/-- 自分のモンスターが召喚されたとき、1枚引く -/
def drawer : Card :=
  { name := ⟨"drawer", "召喚の使い"⟩, type := "monster-card",
    values := [⟨"attribute", "light"⟩, ⟨"race", "warrior"⟩],
    params := [⟨"level", 3⟩, ⟨"attack-power", 1000⟩, ⟨"defense-power", 1000⟩],
    effects := [.triggered (.summoned { kinds := [Builtin.unit], side := .self }) false [] [.draw .self 1]] }

def game : Game :=
  { version := currentVersion, rules,
    cards := [darkMagician, thunderbolt, lightningVortex, fissure, hinotama, extraSummon, mirrorForce, drawer] }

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
#guard ({ rules with enums := rules.enums.filter (·.name.id != Builtin.sequence), turn := [] }).check.length == 5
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
def g0 : State := State.mk' fun _ => rules.startState [darkMagician, thunderbolt, darkMagician]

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

/-! ## ターンのある対戦 -/

-- 同じ物理名の基本アクションが違う定義なら誤り
def summonTwice : BasicAction := { normalSummon with limit := some ⟨2, .turn⟩ }
#guard ({ rules with turn := rules.turn ++ [({ seq := Builtin.main, actions := [summonTwice] } : Phase)] }).check ==
  ["ルール：同じ物理名の基本アクションは、同じ定義にしてください"]
-- 終わりに必ず行う基本アクションに、ドローは置けない
#guard ({ rules with turn := [({ seq := Builtin.«end», atEnd := [drawOne] } : Phase)] }).check ==
  ["シーケンス「end」：終わりに必ず行う基本アクションは、手札の上限まで捨てるだけです"]

/-- デッキ：ブラック・マジシャン2枚とサンダーボルト1枚を4回くり返した12枚 -/
def deck12 : List Card := (List.replicate 4 [darkMagician, darkMagician, thunderbolt]).flatten
def m0 : Match := Match.start rules (fun _ => deck12) true

-- 先攻の最初のターンは引かない：手札5枚
#guard (m0.g true).hand.length == 5 && (m0.g false).hand.length == 5
-- メインまで進み、通常召喚を1回。2回目はできない
def toMain (m : Match) : Option Match := (m.step? rules .advance).bind (·.step? rules .advance)
def m1 : Option Match := (toMain m0).bind (·.step? rules (.basic 0 (some (.summon true darkMagician 0 0 true))))
#guard (m1.map fun m => (m.g true).field.length) == some 1
#guard ((m1.bind (·.step? rules (.basic 0 (some (.summon true darkMagician 0 1 true))))).isNone)
-- 魔法・罠を置くのは何回でも
#guard ((m1.bind (·.step? rules (.basic 1 (some (.summon true thunderbolt 1 0 false))))).map fun m => (m.g true).field.length) == some 2
-- メイン2でも、通常召喚はターンで数えるのでできない
def m2 : Option Match := m1.bind fun m => (m.step? rules .advance).bind (·.step? rules .advance)
#guard (m2.map (·.turn.phase)) == some 4
#guard ((m2.bind (·.step? rules (.basic 0 (some (.summon true darkMagician 0 1 true))))).isNone)
-- ターンを終えると、相手のターン。相手は最初のシーケンス（ドロー）で1枚引く
def m3 : Option Match := m2.bind fun m => (m.step? rules .advance)
#guard (m3.map (·.turn.phase)) == some 5
def m4 : Option Match := m3.bind fun m => (m.step? rules .advance)
#guard (m4.map fun m => (m.turn.tp, m.turn.count, m.turn.phase, (m.g false).hand.length)) == some (false, 2, 0, 6)
-- 優先権を持たないプレイヤーは進められない。両者がパスすると、ターンプレイヤーに戻る
#guard ((m4.bind (·.step? rules .pass)).bind (·.step? rules .advance)).isNone
#guard ((m4.bind (·.step? rules .pass)).bind (·.step? rules .pass)).map (·.turn.prio) == some false

/-! ## 攻撃 -/

/-- 手を順に指す（指せなければ `none`） -/
def play (rs : Rules) (m : Match) (mvs : List Move) : Option Match :=
  mvs.foldl (fun om mv => om.bind (·.step? rs mv)) (some m)

-- 先攻はブラック・マジシャンを召喚してターンを終える。後攻も召喚して、バトルで攻撃する
def toBattle : List Move := [.advance, .advance, .basic 0 (some (.summon true darkMagician 0 0 true)), .advance,
  .advance, .advance, .advance,  -- 先攻のバトル・メイン2・エンドを抜けて、後攻のドロー
  .advance, .advance, .basic 0 (some (.summon false darkMagician 0 0 true)), .advance]
def mb : Option Match := play rules m0 toBattle
#guard (mb.map fun m => (m.turn.tp, m.turn.phase)) == some (false, 3)
-- 先攻の最初のターンは攻撃できない
#guard (play rules m0 [.advance, .advance, .basic 0 (some (.summon true darkMagician 0 0 true)), .advance,
  .attack 0 0 none]).isNone
-- 相手にユニットがいるので直接攻撃はできない
#guard (mb.bind (·.step? rules (.attack 0 0 none))).isNone
-- 攻撃力が同じなので、両方とも墓地へ
def mAtk : Option Match := (mb.bind fun m => play rules m [.attack 0 0 (some 0), .pass, .pass])
#guard (mAtk.map fun m => ((m.g true).field.length, (m.g false).field.length, (m.g true).grave.length)) == some (0, 0, 1)
-- 同じユニットでもう一度は攻撃できない（ユニットももういない）。攻撃の途中は進めない
#guard ((mb.bind fun m => play rules m [.attack 0 0 (some 0), .advance])).isNone
-- 攻撃の宣言の前に相手がパスしても、ターンプレイヤーに優先権が戻る（攻撃は起きない）
#guard ((mb.bind fun m => play rules m [.pass, .pass])).map (·.turn.prio) == some false

/-! ## MTG 式の戦闘 -/

def mtgRules : Rules := { rules with combat := .block }
def mbM : Option Match := play mtgRules (Match.start mtgRules (fun _ => deck12) true) toBattle
-- ブロックしなければ、攻撃力のダメージ
#guard (mbM.bind fun m => play mtgRules m [.attack 0 0 none, .pass, .pass, .block []]).map (fun m => (m.g true).params)
  == some [⟨"life", 5500⟩]
-- ブロックの前に、攻撃されたプレイヤー以外は動けない（ブロックするところではパスできない）
#guard (mbM.bind fun m => play mtgRules m [.attack 0 0 none, .pass, .pass, .pass]).isNone
-- 攻撃力 2500 と守備力 2100：ブロックしたユニットも攻撃したユニットも破壊される
#guard (mbM.bind fun m => play mtgRules m [.attack 0 0 none, .pass, .pass, .block [0]]).map
  (fun m => ((m.g true).field.length, (m.g false).field.length, (m.g true).params)) == some (0, 0, [⟨"life", 8000⟩])

/-! ## 効果の発動・スタック・誘発の待ち -/

def deckC : List Card := [darkMagician, mirrorForce, drawer, hinotama, darkMagician] ++ deck12
def mc : Match := Match.start rules (fun _ => deckC) true
/-- 先攻のメインフェイズ -/
def mainMoves : List Move := [.advance, .advance]

-- 火あぶりの刑を置いて発動する。スタックがある間は進めない。両者がパスすると解決し、墓地へ送られる
def mSpell : Option Match := play rules mc (mainMoves ++ [.basic 1 (some (.summon true hinotama 1 0 true)), .activate true 0 0 none [] []])
#guard (mSpell.map (·.turn.stack.length)) == some 1
#guard (mSpell.bind (·.step? rules .advance)).isNone
#guard (mSpell.bind fun m => play rules m [.pass, .pass]).map
  (fun m => ((m.g false).params, (m.g true).field.length, (m.g true).grave.length, m.turn.stack.length))
  == some ([⟨"life", 7500⟩], 0, 1, 0)
-- 相手は、魔法カードを自分のターンでないときに発動できない（いつでも発動できるのは罠カード）
#guard (play rules mc (mainMoves ++ [.basic 1 (some (.summon true hinotama 1 0 true)), .pass,
  .activate true 0 0 none [] []])).isNone

-- 召喚の使いを召喚すると誘発し、待ちに入る。待ちの解決までほかの手は指せない。「〜できる」効果ではないので、行わないは選べない
def mTrig : Option Match := play rules mc (mainMoves ++ [.basic 0 (some (.summon true drawer 0 0 true))])
#guard (mTrig.map (·.turn.pending.length)) == some 1
#guard (mTrig.bind (·.step? rules .advance)).isNone
#guard (mTrig.bind (·.step? rules (.trigger 0 true none []))).isNone
#guard (mTrig.bind (·.step? rules (.trigger 0 false none []))).map (fun m => ((m.g true).hand.length, m.turn.pending.length))
  == some (5, 0)

-- 後攻がミラーフォースを置き、先攻のブラック・マジシャンの直接攻撃に、発動する
def toMirror : List Move := mainMoves ++ [.basic 0 (some (.summon true darkMagician 0 0 true)), .advance, .advance, .advance,
  .advance,  -- 後攻のターン
  .advance, .advance, .basic 1 (some (.summon false mirrorForce 1 0 false)), .advance, .advance, .advance, .advance,
  .advance, .advance, .advance,  -- 先攻のバトルフェイズ
  .attack 0 0 none, .pass]
def mMirror : Option Match := play rules mc toMirror
#guard (mMirror.map fun m => (m.turn.tp, m.turn.prio, m.turn.attack.isSome)) == some (true, false, true)
-- 攻撃の途中でなければ発動できない（発動条件）。攻撃の途中なら、相手のターンでも発動できる
#guard (play rules mc (toMirror.take 14 ++ [.advance, .pass, .activate false 0 0 none [] []])).isNone
#guard (mMirror.bind fun m => play rules m [.activate false 0 0 none [] [], .pass, .pass, .pass, .pass]).map
  (fun m => ((m.g true).field.length, (m.g false).params, (m.g false).field.length, (m.g false).grave.length,
    m.turn.attack.isNone)) == some (0, [⟨"life", 8000⟩], 0, 1, true)

/-! ## 常在効果 -/

/-- 自分のモンスターの攻撃力 +500 -/
def commander : Card :=
  { name := ⟨"commander", "指揮官もどき"⟩, type := "monster-card",
    values := [⟨"attribute", "light"⟩, ⟨"race", "warrior"⟩],
    params := [⟨"level", 3⟩, ⟨"attack-power", 1000⟩, ⟨"defense-power", 1000⟩],
    effects := [.continuous (.addParam { kinds := [Builtin.unit], side := .self } "attack-power" 500)] }

/-- 相手の魔法カードの効果を無効にする -/
def silencer : Card :=
  { name := ⟨"silencer", "魔封じもどき"⟩, type := "monster-card",
    values := [⟨"attribute", "dark"⟩, ⟨"race", "spellcaster"⟩],
    params := [⟨"level", 4⟩, ⟨"attack-power", 1500⟩, ⟨"defense-power", 1000⟩],
    effects := [.continuous (.negate { types := ["magic-card"], side := .opp })] }

/-- 相手は攻撃できない -/
def gatekeeper : Card :=
  { name := ⟨"gatekeeper", "門番もどき"⟩, type := "monster-card",
    values := [⟨"attribute", "light"⟩, ⟨"race", "warrior"⟩],
    params := [⟨"level", 4⟩, ⟨"attack-power", 0⟩, ⟨"defense-power", 2000⟩],
    effects := [.continuous (.forbidAction .opp "attack")] }

/-- 相手は魔法カードを発動できない -/
def lock : Card :=
  { name := ⟨"lock", "封印もどき"⟩, type := "trap-card",
    effects := [.continuous (.forbidActivate .opp { types := ["magic-card"] })] }

def game6 : Game := { game with cards := game.cards ++ [commander, silencer, gatekeeper, lock] }
#guard game6.check = []

-- 無効の関係に循環があるゲームは、形式の検査で止める（全部封じが2枚あると、互いに無効にしあう）
def silencerAll : Card :=
  { silencer with name := ⟨"silencer-all", "全部封じ"⟩, effects := [.continuous (.negate { kinds := [Builtin.unit], side := .opp })] }
#guard ({ game with cards := [silencerAll] }).check == ["無効の関係に循環があります（silencer-all）"]
-- 魔法カードしか無効にしないモンスターは、モンスターどうしで循環しない
#guard (negCheck rules [silencer, commander, thunderbolt]).isEmpty

def ps (field : List Slot) : PState := { deck := [], hand := [], grave := [], field, params := [⟨"life", 8000⟩] }
def up (zone : Nat) (c : Card) : Slot := { zone, cell := 0, card := c, faceUp := true }

-- 加算：指揮官もどきとブラック・マジシャン（自分自身にも働く）。相手のモンスターには働かない
def gBoost : State := State.of (ps [up 0 commander, up 0 darkMagician]) (ps [up 0 darkMagician])
#guard ((effState rules gBoost true).field.map rules.atkOf) == [1500, 3000]
#guard ((effState rules gBoost false).field.map rules.atkOf) == [2500]
-- 戦闘も加算した値で行う：攻撃力 3000 のブラック・マジシャンが、相手の 2500 を破壊して 500 のダメージ
def mBoost : Match := { g := gBoost, turn := { tp := true, prio := true, count := 3, phase := 3 } }
#guard (play rules mBoost [.attack 0 1 (some 0), .pass, .pass]).map
  (fun m => ((m.g true).field.length, (m.g false).field.length, (m.g false).params)) == some (2, 0, [⟨"life", 7500⟩])

-- 無効化：魔封じもどきがいると、相手の伏せた火あぶりの刑は無効で、発動できない
def gNeg : State := State.of (ps [up 0 silencer]) (ps [{ zone := 1, cell := 0, card := hinotama, faceUp := false }])
#guard negStatus rules gNeg == [true, false]
#guard gNeg.negatedAt rules false 0
def mNeg (g : State) : Match := { g, turn := { tp := false, prio := false, count := 2, phase := 2 } }
#guard ((mNeg gNeg).step? rules (.activate false 0 0 none [] [])).isNone
#guard ((mNeg (State.of (ps []) (gNeg false))).step? rules (.activate false 0 0 none [] [])).isSome
-- 無効化したカードが無効にされると、無効化は働かない（全部封じは、魔封じもどきを無効にする）
def gNeg2 : State := State.of (ps [up 0 silencer]) (ps [up 0 silencerAll, { zone := 1, cell := 0, card := hinotama, faceUp := false }])
#guard negStatus rules gNeg2 == [false, true, true]

-- 禁止：門番もどきがいると、相手は攻撃できない
def mGate (c : Card) : Match :=
  { g := State.of (ps [up 0 darkMagician]) (ps [up 0 c]), turn := { tp := true, prio := true, count := 3, phase := 3 } }
#guard ((mGate gatekeeper).step? rules (.attack 0 0 (some 0))).isNone
#guard ((mGate commander).step? rules (.attack 0 0 (some 0))).isSome
-- 禁止：封印もどきが表側表示なら、相手は魔法カードを発動できない
#guard ((mNeg (State.of (ps [up 1 lock]) (gNeg false))).step? rules (.activate false 0 0 none [] [])).isNone
#guard ((mNeg (State.of (ps [{ up 1 lock with faceUp := false }]) (gNeg false))).step? rules
  (.activate false 0 0 none [] [])).isSome

end CardGen.Next.Sample
