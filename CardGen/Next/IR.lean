import Lean.Data.Json

/-!
# 版 12 の中間表現

`ルール設計メモ.md` の体系を、今の版（`CardGen/IR.lean` の版 11）と並べて作る（`実装計画.md`）。
段階ごとに定義を足していく。今あるのは段階 1・2 の分：

**段階 1：名前の層と必須の集合**
- 名前は、物理名（中間表現と証明で使う、変わらない名前）と表示名（UI とカードに出す名前）を持つ
- ユーザーは任意の集合（C# の enum）を何個でも作れる。集合も要素も名前を持つ
- 必ずある集合と要素：「カードの種類」（要素「ユニット」）と「シーケンス」（要素「ドロー・メイン・バトル・エンド」）。
  ユーザーは表示名を変えられる（例：ユニットを「モンスター」「クリーチャー」と表示する）が、物理名は変えられない
- デッキの枚数 N は 10 以上

**段階 2：オブジェクトの型とパラメータ、ゾーン**
- オブジェクトの型は、カードの種類（1つ）・カードの種類以外の集合・整数のパラメータを持つ（効果は段階 4）
- ユニットの型は、「攻撃力」「守備力」の役割のパラメータをちょうど1つずつ持つ（物理名・表示名は自由）
- プレイヤーも整数のパラメータを持てる（例：ライフ・マナ）。「ライフ」の役割のパラメータは多くても1つ
- カード（当面、オブジェクトはカードだけ）は、型の集合の値と、型のパラメータの値を、型に書いた順に持つ
- ゾーンとマス目は今の版と同じ（置けるものはカードの種類で書く）。デッキと墓地の役割のゾーンは、ちょうど1つずつある

**段階 4：効果**
- 効果＝発動条件・コスト・効果解決時の動作（インタラクションと引数の決め方の列 `Act`）
- 範囲（`Selector`）は、カードの種類・オブジェクトの型・集合の値・陣営・表側表示・自分自身・マスの関係で選ぶ。
  対象を選ぶ範囲は、1つの効果に1つまで。コストでは対象を選べない

形式の検査 `Game.check` は、問題をすべて日本語で返す。空なら上の決まりを満たす（`CardGen/Next/WellFormed.lean`）。
-/

namespace CardGen.Next
open Lean

/-- 版 12 -/
def currentVersion : Nat := 12

/-! ## 名前と集合 -/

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

/-! ## オブジェクトの型とパラメータ -/

/-- オブジェクトのパラメータの役割。対戦の決まりが使うパラメータを示す -/
inductive ParamRole
  | plain    -- 役割なし
  | attack   -- 攻撃力（ユニットの型だけ）
  | defense  -- 守備力（ユニットの型だけ）
deriving Repr, DecidableEq, FromJson, ToJson

/-- オブジェクトのパラメータの定義（値は整数） -/
structure ParamDef where
  name : Name
  role : ParamRole := .plain
deriving Repr, DecidableEq, FromJson, ToJson

/-- オブジェクトの型（例：magic-card：魔法カード） -/
structure ObjectType where
  name : Name
  /-- カードの種類（集合「カードの種類」の要素の物理名） -/
  kind : String
  /-- カードの種類以外に持つ集合（物理名。例：属性・種族） -/
  enums : List String := []
  params : List ParamDef := []
  /-- いつでも発動できる（速攻魔法・罠・MTG のインスタント）：相手のターンでも、スタックの上や攻撃の途中でも発動できる -/
  anytime : Bool := false
  /-- 発動する効果を解決したら、そのカードを墓地へ送る（通常魔法など） -/
  consumed : Bool := false
deriving Repr, DecidableEq, FromJson, ToJson

/-- プレイヤーのパラメータの役割 -/
inductive PlayerRole
  | plain  -- 役割なし（例：マナ）
  | life   -- ライフ（0 になったら対戦が終わる）
deriving Repr, DecidableEq, FromJson, ToJson

/-- プレイヤーのパラメータの定義（値は整数） -/
structure PlayerParam where
  name : Name
  /-- 対戦の始めの値 -/
  init : Int
  role : PlayerRole := .plain
deriving Repr, DecidableEq, FromJson, ToJson

/-- カードが持つ、集合の値 -/
structure EnumValue where
  /-- 集合の物理名 -/
  enum : String
  /-- 要素の物理名 -/
  value : String
deriving Repr, DecidableEq, FromJson, ToJson

/-- カードが持つ、パラメータの値 -/
structure ParamValue where
  /-- パラメータの物理名 -/
  param : String
  value : Int
deriving Repr, DecidableEq, FromJson, ToJson

/-! ## 効果（段階 4）

効果は、インタラクションと「引数の決め方」の列。範囲で決まる引数は `Selector`、発動した人が選ぶ引数
（召喚するカードとマス・捨てるカード）は、解決するときに受け取る（`CardGen/Next/Effect.lean`）。
-/

/-- 効果の持ち主から見た陣営 -/
inductive Side
  | self  -- 効果の持ち主がコントロールするカード
  | opp   -- 相手がコントロールするカード
  | both
deriving Repr, DecidableEq, FromJson, ToJson

/-- 効果を持つカードのマスとの関係 -/
inductive Near
  | any         -- 条件なし
  | adjacent    -- 隣のマス
  | sameColumn  -- 同じ縦列（相手の側も含む）
deriving Repr, DecidableEq, FromJson, ToJson

/-- 範囲の指定。フィールドのカードのうち、すべての条件に合うものを選ぶ -/
structure Selector where
  /-- カードの種類（このどれか。空なら条件なし） -/
  kinds : List String := []
  /-- オブジェクトの型（このどれか。空なら条件なし） -/
  types : List String := []
  /-- 集合の値（このすべてを持つ。例：属性が闇） -/
  values : List EnumValue := []
  side : Side := .both
  /-- 表側表示のカードだけを選ぶか -/
  faceUpOnly : Bool := false
  /-- 効果を持つカード自身を除くか -/
  excludeSelf : Bool := false
  /-- 効果を持つカードのマスとの関係 -/
  near : Near := .any
  /-- 対象を1つ選ぶ（発動するときに範囲に合うカードを1枚選び、解決するときはそのカードだけに行う） -/
  target : Bool := false
  /-- 「フィールド上」のゾーンのカードを選ぶか（偽なら、スタックの呪文など「フィールド上」でないゾーンのカード） -/
  onField : Bool := true
deriving Repr, DecidableEq, FromJson, ToJson

/-- 効果の持ち主から見たプレイヤー -/
inductive Who
  | self
  | opp
deriving Repr, DecidableEq, FromJson, ToJson

/-- 効果の中の、インタラクション1つと、その引数の決め方 -/
inductive Act
  /-- 範囲に合うカードを墓地へ送る（破壊。`onField` が偽の範囲なら打ち消し） -/
  | toGrave (sel : Selector)
  /-- 範囲に合うカードを手札に戻す -/
  | toHand (sel : Selector)
  /-- `who` がデッキから `n` 枚引く -/
  | draw (who : Who) (n : Nat)
  /-- `who` のパラメータ `param` に `n` を足す（ダメージ・回復・マナを得る） -/
  | addPlayer (who : Who) (param : String) (n : Int)
  /-- 範囲に合うカードに `n` のダメージを与える -/
  | damageCards (sel : Selector) (n : Nat)
  /-- 範囲に合うカードのパラメータ `param` に、ターンの終わりまで `n` を足す -/
  | addBonus (sel : Selector) (param : String) (n : Int)
  /-- 範囲に合うカードをタップする（`b`）・起こす（`!b`） -/
  | setTapped (sel : Selector) (b : Bool)
  /-- 発動した人が、手札の、この種類（空ならどれでも）のカードを1枚選び、マスを選んで召喚する -/
  | summon (kinds : List String)
  /-- 発動した人が、手札のカードを1枚選んで捨てる（コストに使う） -/
  | discard
deriving Repr, DecidableEq, FromJson, ToJson

/-- 誘発の条件（どれも、効果を持つカードの持ち主から見る） -/
inductive Event
  /-- 範囲に合うカードが召喚されたとき（召喚されたカードの側から見る） -/
  | summoned (sel : Selector)
  /-- 範囲に合う「フィールド上」のカードが墓地へ送られたとき（送られる前の位置で見る） -/
  | sentToGrave (sel : Selector)
  /-- 持ち主のターンの、シーケンス `seq`（物理名）の始め -/
  | sequenceStart (seq : String)
  /-- 範囲に合うユニットが攻撃を宣言したとき（攻撃するユニットの側から見る） -/
  | attackDeclared (sel : Selector)
deriving Repr, DecidableEq, FromJson, ToJson

/-- 常在効果の修正（段階 6）。どれも、効果を持つカードの持ち主から見る -/
inductive Mod
  /-- 範囲のカードのパラメータ `param` に `n` を足す（例：自分のユニットの攻撃力 +500） -/
  | addParam (sel : Selector) (param : String) (n : Int)
  /-- 範囲のカードの効果を無効にする -/
  | negate (sel : Selector)
  /-- `who` は、基本アクション `action`（物理名）を行えない（例：相手は攻撃できない） -/
  | forbidAction (who : Who) (action : String)
  /-- `who` は、範囲のカードの効果を発動できない（例：相手は魔法カードを発動できない） -/
  | forbidActivate (who : Who) (sel : Selector)
deriving Repr, DecidableEq, FromJson, ToJson

/-- カードの効果。発動条件・コスト・効果解決時の動作（インタラクションと引数の決め方の列）を持つ -/
inductive Effect
  /-- 発動する効果。`when` があれば、その出来事が起きているときにだけ発動できる（今は攻撃の宣言だけ。
  攻撃の途中で、攻撃するユニットが範囲に合うとき） -/
  | activated (when : Option Event) (cost : List Act) (acts : List Act)
  /-- 誘発する効果。`optional` なら持ち主は行わないことも選べる（「〜できる」） -/
  | triggered (on : Event) (optional : Bool) (cost : List Act) (acts : List Act)
  /-- 常在効果：表側表示でフィールドにあり、無効になっていない間、修正 `mod` が働き続ける -/
  | continuous (mod : Mod)
deriving Repr, DecidableEq, FromJson, ToJson

/-- カード（オブジェクトの型を満たすオブジェクト） -/
structure Card where
  name : Name
  /-- オブジェクトの型の物理名 -/
  type : String
  /-- 型の `enums` の値（型に書いた順） -/
  values : List EnumValue := []
  /-- 型の `params` の値（型に書いた順） -/
  params : List ParamValue := []
  effects : List Effect := []
deriving Repr, DecidableEq, FromJson, ToJson

/-! ## ゾーンとマス目（今の版と同じ。置けるものはカードの種類で書く） -/

/-- 盤面全体の縦と横のマスの数（2人分） -/
def gridSize : Nat := 49

/-- 盤面のマス目の位置（列, 行）。どちらも `gridSize` 未満 -/
structure Cell where
  col : Nat
  row : Nat
deriving Repr, DecidableEq, FromJson, ToJson

/-- 盤面の中心について点対称の位置（相手のマス） -/
def Cell.flip (c : Cell) : Cell := ⟨gridSize - 1 - c.col, gridSize - 1 - c.row⟩

/-- 隣り合う：列か行のどちらかが同じで、もう一方が1つ違う -/
def Cell.adjacent (a b : Cell) : Bool :=
  (a.col == b.col && (a.row + 1 == b.row || b.row + 1 == a.row)) ||
  (a.row == b.row && (a.col + 1 == b.col || b.col + 1 == a.col))

/-- マスの容量 -/
inductive Capacity
  | one   -- 1枚まで（モンスターカードゾーン、魔法罠ゾーン）
  | many  -- 何枚でも（デッキ、墓地）
deriving Repr, DecidableEq, FromJson, ToJson

/-- ゾーンの役割。ゲームの手順が使うゾーンを示す（デッキと墓地のゾーンは、ちょうど1つずつある） -/
inductive ZoneRole
  | deck   -- ゲーム開始時にデッキを置き、ドローするゾーン
  | grave  -- 破壊されたカードが送られるゾーン
  | plain  -- それ以外
deriving Repr, DecidableEq, FromJson, ToJson

/-- ゾーンの定義（1人分） -/
structure Zone where
  name : Name
  /-- 1人あたりのマスの数 -/
  count : Nat
  capacity : Capacity
  role : ZoneRole
  /-- 「フィールド上」に数えるか（デッキ・墓地は数えない） -/
  onField : Bool
  /-- 置けるカードの種類（集合「カードの種類」の要素の物理名） -/
  admits : List String
  /-- マスの位置（`true` のプレイヤーの側。`count` 個）。空ならマス目の上にないゾーン -/
  cells : List Cell := []
deriving Repr, DecidableEq, FromJson, ToJson

/-! ## シーケンスと基本アクション（段階 5） -/

/-- 基本アクションのインタラクションと引数の決め方 -/
inductive BasicKind
  /-- 手札の、この種類（空ならどれでも）のカードを1枚選び、マスを選んで召喚する。`cost` が `some (cp, pp)` なら、
  カードのパラメータ `cp` の値を、プレイヤーのパラメータ `pp` から払う（MTG のマナ・コスト） -/
  | summon (kinds : List String) (cost : Option (String × String) := none)
  /-- デッキから `n` 枚引く -/
  | draw (n : Nat)
  /-- 手札が `limit` 枚を超えていれば、手札を1枚選んで捨てる -/
  | discardTo (limit : Nat)
  /-- フィールドの、この種類のタップしていない表側表示のカードを1枚タップして、プレイヤーのパラメータ `param` に
  `n` を足す（土地のマナ） -/
  | tapFor (kinds : List String) (param : String) (n : Int)
  /-- フィールドの表側表示のユニットで攻撃する（1枚につき1ターンに1回。段階 5b） -/
  | attack
deriving Repr, DecidableEq, FromJson, ToJson

/-- 回数の数え方 -/
inductive Per
  | turn      -- ターンで数える（同じシーケンスが2回あっても合わせて数える）
  | sequence  -- そのシーケンスで数える（シーケンスに入るたびに数え直す）
deriving Repr, DecidableEq, FromJson, ToJson

/-- 回数の上限 -/
structure Limit where
  count : Nat
  per : Per
deriving Repr, DecidableEq, FromJson, ToJson

/-- ターンについての発生条件 -/
inductive TurnCond
  | always
  /-- 先攻の最初のターンではない -/
  | notFirstTurn
deriving Repr, DecidableEq, FromJson, ToJson

/-- 基本アクション＝インタラクション＋発生条件。同じ物理名の基本アクションは、同じ定義でなければならない
（メイン1とメイン2に同じ「通常召喚」を置けば、回数はその物理名で合わせて数える） -/
structure BasicAction where
  name : Name
  kind : BasicKind
  limit : Option Limit := none
  cond : TurnCond := .always
deriving Repr, DecidableEq, FromJson, ToJson

/-- ターンの流れの1つの区切り：シーケンスと、その中の基本アクション -/
structure Phase where
  /-- シーケンスの物理名（集合「シーケンス」の要素） -/
  seq : String
  /-- シーケンスの始めに必ず行う基本アクション（ドローだけ） -/
  atStart : List BasicAction := []
  /-- ターンプレイヤーが任意に行える基本アクション -/
  actions : List BasicAction := []
  /-- シーケンスを終える前に満たさなければならない基本アクション（手札の上限まで捨てるだけ） -/
  atEnd : List BasicAction := []
deriving Repr, DecidableEq, FromJson, ToJson

/-- 戦闘のやり方 -/
inductive CombatStyle
  /-- 遊戯王式：攻撃する側が攻撃するユニットを選ぶ（相手にユニットがなければ直接攻撃）。攻撃力どうし、または
  攻撃力と守備力（裏側表示）を比べる -/
  | duel
  /-- MTG 式：攻撃されたプレイヤーが、ブロックするユニットを選ぶ。互いに攻撃力のダメージを与え、守備力以上の
  ダメージを受けたユニットは破壊される。ブロックされなければ、攻撃力のダメージを相手に与える -/
  | block
deriving Repr, DecidableEq, FromJson, ToJson

/-! ## ルールと全体 -/

/-- ゲームのルール（段階が進むと増える） -/
structure Rules where
  /-- ユーザーが作る集合（必ずある集合も含む） -/
  enums : List Enum
  /-- 1人あたりのデッキの枚数 N -/
  deckSize : Nat
  /-- オブジェクトの型 -/
  types : List ObjectType := []
  /-- プレイヤーのパラメータ -/
  playerParams : List PlayerParam := []
  /-- ゾーン（1人分） -/
  zones : List Zone := []
  /-- 初期手札の枚数 -/
  handSize : Nat := 0
  /-- 1ターンの流れ（シーケンスの並び。同じシーケンスを2回以上置ける） -/
  turn : List Phase := []
  /-- 戦闘のやり方 -/
  combat : CombatStyle := .duel
  /-- 攻撃するとタップする（タップしているユニットは攻撃できない。MTG 式のブロックもタップしていないユニットだけ） -/
  attackTaps : Bool := false
deriving Repr, DecidableEq, FromJson, ToJson

/-- 中間表現の全体 -/
structure Game where
  version : Nat
  rules : Rules
  cards : List Card
deriving Repr, DecidableEq, FromJson, ToJson

/-! ## 引く関数 -/

/-- ルールに、物理名 `e` の集合があり、その要素に物理名 `v` がある -/
def Rules.Has (r : Rules) (e v : String) : Prop :=
  ∃ x ∈ r.enums, x.name.id = e ∧ ∃ y ∈ x.values, y.id = v

def Rules.hasB (r : Rules) (e v : String) : Bool :=
  r.enums.any fun x => x.name.id == e && x.values.any (·.id == v)

theorem Rules.hasB_iff (r : Rules) (e v : String) : r.hasB e v = true ↔ r.Has e v := by
  simp [hasB, Has]

/-- 物理名 `id` のオブジェクトの型 -/
def Rules.type? (r : Rules) (id : String) : Option ObjectType := r.types.find? (·.name.id == id)

/-- カードの型 -/
def Rules.typeOf? (r : Rules) (c : Card) : Option ObjectType := r.type? c.type

/-- カードのパラメータの値 -/
def Card.param? (c : Card) (id : String) : Option Int := (c.params.find? (·.param == id)).map (·.value)

/-- 型の、役割 `role` のパラメータ -/
def ObjectType.paramOf? (t : ObjectType) (role : ParamRole) : Option ParamDef := t.params.find? (·.role == role)

/-- カードの、役割 `role` のパラメータの値（例：攻撃力） -/
def Rules.roleValue? (r : Rules) (c : Card) (role : ParamRole) : Option Int := do
  let t ← r.typeOf? c
  let p ← t.paramOf? role
  c.param? p.name.id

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

/-- 役割 `role` のパラメータの数 -/
def ObjectType.roleCount (t : ObjectType) (role : ParamRole) : Nat := (t.params.filter (·.role == role)).length

/-- オブジェクトの型の検査 -/
def ObjectType.check (r : Rules) (t : ObjectType) : List String :=
  let w := s!"オブジェクトの型「{t.name.id}」"
  t.name.check "オブジェクトの型" ++
  (if r.hasB Builtin.cardKind t.kind then [] else [s!"{w}：カードの種類「{t.kind}」は集合「{Builtin.cardKind}」にありません"]) ++
  (t.enums.filter fun e => e == Builtin.cardKind || !r.enums.any (·.name.id == e)).map
    (s!"{w}：集合「{·}」はルールにないか、カードの種類です") ++
  nodupCheck s!"{w}の集合" t.enums ++
  t.params.flatMap (·.name.check s!"{w}のパラメータ") ++
  nodupCheck s!"{w}のパラメータの物理名" (t.params.map (·.name.id)) ++
  (if t.kind == Builtin.unit then
    (if t.roleCount .attack = 1 then [] else [s!"{w}：ユニットの型は、攻撃力の役割のパラメータをちょうど1つ持ちます"]) ++
    (if t.roleCount .defense = 1 then [] else [s!"{w}：ユニットの型は、守備力の役割のパラメータをちょうど1つ持ちます"])
  else
    (if t.roleCount .attack + t.roleCount .defense = 0 then [] else
      [s!"{w}：攻撃力・守備力の役割のパラメータは、ユニットの型だけが持てます"]))

/-- 集合「カードの種類」の要素の物理名 -/
def Rules.kinds (r : Rules) : List String :=
  ((r.enums.find? (·.name.id == Builtin.cardKind)).map fun e => e.values.map (·.id)).getD []

/-- ゾーンの検査 -/
def Zone.check (r : Rules) (z : Zone) : List String :=
  let w := s!"ゾーン「{z.name.id}」"
  z.name.check "ゾーン" ++
  (if z.count = 0 then [s!"{w}：マスの数が0です"] else []) ++
  (if z.admits.isEmpty then [s!"{w}：置けるカードの種類が空です"] else []) ++
  (z.admits.filter (!r.kinds.contains ·)).map (s!"{w}：カードの種類「{·}」はルールにありません") ++
  (if z.role != .plain && z.capacity != .many then
    [s!"{w}：デッキや墓地の役割のゾーンは「何枚でも」にしてください"] else []) ++
  (if z.role != .plain && z.count != 1 then
    [s!"{w}：デッキや墓地の役割のゾーンはマスを1つにしてください"] else []) ++
  (if z.role != .plain && z.onField then
    [s!"{w}：デッキや墓地の役割のゾーンは「フィールド上」に数えないでください"] else []) ++
  (if z.role != .plain && r.kinds.any (!z.admits.contains ·) then
    [s!"{w}：デッキや墓地の役割のゾーンには、すべての種類のカードを置けるようにしてください"] else []) ++
  (if z.role != .plain && !z.cells.isEmpty then
    [s!"{w}：デッキや墓地の役割のゾーンにはマスの位置を付けないでください"] else []) ++
  (if !z.cells.isEmpty && z.cells.length != z.count then
    [s!"{w}：マスの位置の数（{z.cells.length}）がマスの数（{z.count}）と違います"] else []) ++
  (z.cells.filter (fun c => !(c.col < gridSize && c.row < gridSize))).map
    (fun c => s!"{w}：マス（{c.col}, {c.row}）が盤面（{gridSize}×{gridSize}）の外です")

/-- 2人分のマスの位置すべて（盤面の外のマスは除く。それは `Zone.check` が誤りにする） -/
def Rules.allCells (r : Rules) : List Cell :=
  let mine := (r.zones.flatMap (·.cells)).filter fun c => c.col < gridSize && c.row < gridSize
  mine ++ mine.map Cell.flip

/-- デッキと墓地の役割のゾーンが、ちょうど1つずつある -/
def Rules.roleCheck (r : Rules) : List String :=
  (if (r.zones.filter (·.role == .deck)).length = 1 then [] else
    [s!"ルール：デッキの役割のゾーンがちょうど1つ必要です（{(r.zones.filter (·.role == .deck)).length}個あります）"]) ++
  (if (r.zones.filter (·.role == .grave)).length = 1 then [] else
    [s!"ルール：墓地の役割のゾーンがちょうど1つ必要です（{(r.zones.filter (·.role == .grave)).length}個あります）"])

/-- マスが重ならない（相手の側のマスも含む） -/
def Rules.cellsCheck (r : Rules) : List String :=
  (dups r.allCells).map fun c => s!"ルール：マス（{c.col}, {c.row}）が重なっています（相手の側のマスも含む）"

/-- オブジェクトの型のパラメータの物理名すべて -/
def Rules.cardParams (r : Rules) : List String := r.types.flatMap fun t => t.params.map (·.name.id)

/-- ターンの流れにある、すべての基本アクション -/
def Rules.allActions (r : Rules) : List BasicAction := r.turn.flatMap fun ph => ph.atStart ++ ph.actions ++ ph.atEnd

def BasicAction.check (r : Rules) (w : String) (a : BasicAction) : List String :=
  let w := s!"{w}の基本アクション「{a.name.id}」"
  a.name.check "基本アクション" ++
  match a.kind with
  | .summon ks cost => (ks.filter (!r.kinds.contains ·)).map (s!"{w}：カードの種類「{·}」はルールにありません") ++
    (match cost with
      | some (cp, pp) =>
        (if r.cardParams.contains cp then [] else [s!"{w}：パラメータ「{cp}」はどのオブジェクトの型にもありません"]) ++
        (if r.playerParams.any (·.name.id == pp) then [] else [s!"{w}：プレイヤーのパラメータ「{pp}」はルールにありません"])
      | none => [])
  | .tapFor ks pp _ => (ks.filter (!r.kinds.contains ·)).map (s!"{w}：カードの種類「{·}」はルールにありません") ++
    (if r.playerParams.any (·.name.id == pp) then [] else [s!"{w}：プレイヤーのパラメータ「{pp}」はルールにありません"])
  | .draw _ | .discardTo _ | .attack => []

/-- 必ず行う基本アクションの種類の決まり：始めはドローだけ、終わりは手札の上限まで捨てるだけ -/
def BasicKind.isDraw : BasicKind → Bool
  | .draw _ => true
  | _ => false

def BasicKind.isDiscard : BasicKind → Bool
  | .discardTo _ => true
  | _ => false

def Rules.turnCheck (r : Rules) : List String :=
  (if r.turn.isEmpty then ["ルール：ターンの流れが空です"] else []) ++
  (if r.handSize ≤ r.deckSize then [] else [s!"ルール：初期手札（{r.handSize}枚）がデッキの枚数より多いです"]) ++
  r.turn.flatMap (fun ph =>
    let w := s!"シーケンス「{ph.seq}」"
    (if r.hasB Builtin.sequence ph.seq then [] else [s!"{w}はルールにありません"]) ++
    (ph.atStart ++ ph.actions ++ ph.atEnd).flatMap (·.check r w) ++
    (if ph.atStart.all (·.kind.isDraw) then [] else [s!"{w}：始めに必ず行う基本アクションは、ドローだけです"]) ++
    (if ph.atEnd.all (·.kind.isDiscard) then [] else [s!"{w}：終わりに必ず行う基本アクションは、手札の上限まで捨てるだけです"])) ++
  (if r.allActions.all (fun a => r.allActions.all fun b => a.name.id != b.name.id || a == b) then [] else
    ["ルール：同じ物理名の基本アクションは、同じ定義にしてください"])

def Rules.check (r : Rules) : List String :=
  (if Builtin.minDeckSize ≤ r.deckSize then [] else
    [s!"ルール：デッキの枚数（{r.deckSize}枚）は {Builtin.minDeckSize} 枚以上にしてください"]) ++
  r.enums.flatMap Enum.check ++
  nodupCheck "ルール：集合の物理名" (r.enums.map (·.name.id)) ++
  Builtin.required.flatMap (requiredCheck r) ++
  r.types.flatMap (·.check r) ++
  nodupCheck "ルール：オブジェクトの型の物理名" (r.types.map (·.name.id)) ++
  r.playerParams.flatMap (·.name.check "プレイヤーのパラメータ") ++
  nodupCheck "ルール：プレイヤーのパラメータの物理名" (r.playerParams.map (·.name.id)) ++
  (if (r.playerParams.filter (·.role == .life)).length ≤ 1 then [] else
    ["ルール：ライフの役割のプレイヤーのパラメータは、多くても1つです"]) ++
  r.zones.flatMap (·.check r) ++
  nodupCheck "ルール：ゾーンの物理名" (r.zones.map (·.name.id)) ++
  r.roleCheck ++
  r.cellsCheck ++
  r.turnCheck

def Selector.check (r : Rules) (w : String) (s : Selector) : List String :=
  (s.kinds.filter (!r.kinds.contains ·)).map (s!"{w}：範囲のカードの種類「{·}」はルールにありません") ++
  (s.types.filter fun t => !r.types.any (·.name.id == t)).map (s!"{w}：範囲のオブジェクトの型「{·}」はルールにありません") ++
  (s.values.filter fun v => !r.hasB v.enum v.value).map (fun v => s!"{w}：範囲の「{v.value}」は集合「{v.enum}」の要素ではありません")

def Act.check (r : Rules) (w : String) : Act → List String
  | .toGrave s | .toHand s | .damageCards s _ | .setTapped s _ => s.check r w
  | .addBonus s id _ => s.check r w ++
    (if r.cardParams.contains id then [] else [s!"{w}：パラメータ「{id}」はどのオブジェクトの型にもありません"])
  | .addPlayer _ id _ =>
    if r.playerParams.any (·.name.id == id) then [] else [s!"{w}：プレイヤーのパラメータ「{id}」はルールにありません"]
  | .summon ks => (ks.filter (!r.kinds.contains ·)).map (s!"{w}：召喚するカードの種類「{·}」はルールにありません")
  | .draw .. | .discard => []

def Event.check (r : Rules) (w : String) : Event → List String
  | .summoned s | .sentToGrave s | .attackDeclared s => s.check r w
  | .sequenceStart q =>
    if r.hasB Builtin.sequence q then [] else [s!"{w}：シーケンス「{q}」はルールにありません"]

/-- 対象を選ぶ範囲を持つか -/
def Act.targets : Act → Bool
  | .toGrave s | .toHand s | .damageCards s _ | .setTapped s _ | .addBonus s .. => s.target
  | _ => false

def Effect.check (r : Rules) (w : String) : Effect → List String
  | .activated e cost acts =>
    (match e with
      | some (.attackDeclared s) => s.check r w
      | some _ => [s!"{w}：発動する効果の発動条件にできるのは、攻撃の宣言だけです"]
      | none => []) ++ (cost ++ acts).flatMap (·.check r w) ++
    (if (cost.filter Act.targets).isEmpty then [] else [s!"{w}：コストでは対象を選べません"]) ++
    (if (acts.filter Act.targets).length ≤ 1 then [] else [s!"{w}：対象を選ぶ範囲は、1つの効果に1つまでです"])
  | .triggered e _ cost acts =>
    e.check r w ++ (cost ++ acts).flatMap (·.check r w) ++
    (if (cost.filter Act.targets).isEmpty then [] else [s!"{w}：コストでは対象を選べません"]) ++
    (if (acts.filter Act.targets).length ≤ 1 then [] else [s!"{w}：対象を選ぶ範囲は、1つの効果に1つまでです"])
  | .continuous m =>
    let noTarget (sel : Selector) := if sel.target then [s!"{w}：常在効果では対象を選べません"] else []
    match m with
    | .addParam sel id _ => sel.check r w ++ noTarget sel ++
      (if r.cardParams.contains id then [] else [s!"{w}：パラメータ「{id}」はどのオブジェクトの型にもありません"])
    | .negate sel | .forbidActivate _ sel => sel.check r w ++ noTarget sel
    | .forbidAction _ id =>
      if r.allActions.any (·.name.id == id) then [] else [s!"{w}：基本アクション「{id}」はルールにありません"]

/-- カードの検査：型があり、型の集合とパラメータの値を、型に書いた順に持つ -/
def Card.check (r : Rules) (c : Card) : List String :=
  let w := s!"カード「{c.name.id}」"
  c.name.check "カード" ++
  match r.typeOf? c with
  | none => [s!"{w}：オブジェクトの型「{c.type}」はルールにありません"]
  | some t =>
    (if c.values.map (·.enum) == t.enums then [] else
      [s!"{w}：集合の値は、型「{t.name.id}」の集合（{"・".intercalate t.enums}）を順に持ちます"]) ++
    (c.values.filter fun v => !r.hasB v.enum v.value).map
      (fun v => s!"{w}：「{v.value}」は集合「{v.enum}」の要素ではありません") ++
    (if c.params.map (·.param) == t.params.map (·.name.id) then [] else
      [s!"{w}：パラメータの値は、型「{t.name.id}」のパラメータ（{"・".intercalate (t.params.map (·.name.id))}）を順に持ちます"]) ++
    c.effects.flatMap (·.check r w)

/-! ## 無効の関係の循環（段階 6） -/

/-- カードの常在効果の修正 -/
def Card.mods (c : Card) : List Mod := c.effects.filterMap fun
  | .continuous m => some m
  | _ => none

def Mod.negSel? : Mod → Option Selector
  | .negate s => some s
  | _ => none

/-- 範囲が、カードの種類・型・集合の値だけを見て、カード `c` に合いうるか（陣営や表示形式などは見ない） -/
def Selector.mayMatch (r : Rules) (s : Selector) (c : Card) : Bool :=
  (s.kinds.isEmpty || s.kinds.contains (((r.typeOf? c).map (·.kind)).getD "")) &&
    (s.types.isEmpty || s.types.contains c.type) && s.values.all c.values.contains

/-- カード `c` が、カード `d` の効果を無効にしうる -/
def mayNegate (r : Rules) (c d : Card) : Bool :=
  c.mods.any fun m => match m.negSel? with
    | some s => s.mayMatch r d
    | none => false

/-- 順位付け：`c` が `d` を無効にしうるなら、`c` の順位は `d` より小さい -/
def negRankOK (r : Rules) (cards : List Card) (rank : Card → Nat) : Bool :=
  cards.all fun c => cards.all fun d => !mayNegate r c d || decide (rank c < rank d)

/-- 無効にしうる関係の深さ（`k` 段まで） -/
def negDepth (r : Rules) (cards : List Card) : Nat → List Nat
  | 0 => cards.map fun _ => 0
  | k + 1 =>
    let d := negDepth r cards k
    cards.map fun c => (cards.zip d).foldl (fun acc x => if mayNegate r x.1 c then max acc (x.2 + 1) else acc) 0

/-- 深さから作る順位 -/
def negRankFn (cards : List Card) (d : List Nat) (c : Card) : Nat :=
  (((cards.zip d).find? (·.1 == c)).map (·.2)).getD 0

/-- カードの集まりの順位（関係に循環がなければ、`negRankOK` を満たす） -/
def negRank (r : Rules) (cards : List Card) : Card → Nat :=
  negRankFn cards (negDepth r cards (cards.length + 1))

/-- 順位付けに合わない関係を持つカード -/
def negBad (r : Rules) (cards : List Card) : List Card :=
  let rank := negRank r cards
  cards.filter fun c => cards.any fun d => mayNegate r c d && !decide (rank c < rank d)

/-- 無効の関係に循環がないことの検査 -/
def negCheck (r : Rules) (cards : List Card) : List String :=
  if negRankOK r cards (negRank r cards) then [] else
    [s!"無効の関係に循環があります（{"・".intercalate (negBad r cards |>.map (·.name.id))}）"]

def Game.check (g : Game) : List String :=
  (if g.version = currentVersion then [] else
    [s!"中間表現の版 {g.version} には対応していません（対応は {currentVersion}）"]) ++
  g.rules.check ++
  nodupCheck "カードの物理名" (g.cards.map (·.name.id)) ++
  g.cards.flatMap (·.check g.rules) ++
  negCheck g.rules g.cards

/-- 形式の検査を通ったルール -/
def Rules.WellFormed (r : Rules) : Prop := r.check = []

instance (r : Rules) : Decidable r.WellFormed := inferInstanceAs (Decidable (_ = _))

/-- 中間表現として意味が通る -/
def Game.WellFormed (g : Game) : Prop := g.check = []

instance (g : Game) : Decidable g.WellFormed := inferInstanceAs (Decidable (_ = _))

/-- JSON を読み、形式の検査をする -/
def Game.parse (s : String) : Except String Game := do
  let g : Game ← fromJson? (← Json.parse s)
  match g.check with
  | [] => pure g
  | es => throw ("\n".intercalate es)

end CardGen.Next
