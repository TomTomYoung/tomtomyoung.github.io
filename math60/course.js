const mathCourse = {
 "L": [
  {
   "i": 1,
   "e": "E01",
   "c": "C01",
   "j": 1,
   "offset": 0,
   "t": "赤いあめが合計7個なら、点数も決まる？",
   "ask": "星と月の箱にあめが6個ずつ。赤は計7個、青は計5個。星に赤を4個入れれば、残りはどうなる？",
   "example": "星を上の行、月を下の行、赤を左の列、青を右の列にして表を作る。箱ごとにも色ごとにも数えると、同じ12個を二度数えてしまう。",
   "q": "星5個、月4個。赤は計6個、青は計3個。星の青が1個なら月の赤は？",
   "a": "星の赤は5−1＝4個。月の赤は6−4＝2個。青から先に数えても同じになる。",
   "old": [
    21,
    3
   ],
   "ref": "intro",
   "head": "行と列の合計だけでは、中の数は決まらない",
   "df": "行を星・月、列を赤・青の順にした表を考えます。各行・各列の合計を周辺和といいます。星の赤を x 個と置きます。",
   "proof": "星は6個なので青は 6−x。赤は計7個なので月の赤は 7−x。月の残りは 6−(7−x)＝x−1 です。最後の青の合計は (6−x)＋(x−1)＝5 となり、新たな条件を与えません。4マスがすべて非負の整数なら x は1から6。例えば x＝4 と3は、同じ合計を持つ別の表です。",
   "ex": "星8個、月5個、赤10個、青3個です。星の赤の候補をすべて求めましょう。",
   "answer": "月に赤を最大5個しか置けないので x≧5。星の容量から x≦8。残りは順に 8−x、10−x、x−5 でどれも非負です。5、6、7、8の4通りです。",
   "tex": "\\begin{pmatrix}x&6-x\\\\7-x&x-1\\end{pmatrix}\\quad 1\\le x\\le 6",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mtable><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mi>x</mi></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mn>6</mn><mo>−</mo><mi>x</mi></mtd></mtr><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mn>7</mn><mo>−</mo><mi>x</mi></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mi>x</mi><mo>−</mo><mn>1</mn></mtd></mtr></mtable><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mspace width=\"1.0em\"></mspace><mn>1</mn><mo>≤</mo><mi>x</mi><mo>≤</mo><mn>6</mn></mrow><annotation encoding=\"application/x-tex\">\\begin{pmatrix}x&amp;6-x\\\\7-x&amp;x-1\\end{pmatrix}\\quad 1\\le x\\le 6</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    100.0,
    200.0,
    240.0,
    320.0,
    360.0,
    460.0,
    530.0,
    580.0
   ],
   "sc": [
    [
     0,
     100,
     ""
    ],
    [
     100,
     200,
     ""
    ],
    [
     200,
     240,
     ""
    ],
    [
     240,
     360,
     ""
    ],
    [
     360,
     460,
     ""
    ],
    [
     460,
     530,
     ""
    ],
    [
     530,
     600,
     ""
    ]
   ],
   "kind": "準備",
   "why": "アルちゃんです。論文を開いたら、いきなりこの式。右下の小さな「1」と「2」、消したら何が困るんでしょう？　星の箱の赤は1個2点、月の箱の赤は1個1点、青はどちらも0点。赤が全部で7個とわかれば、点数もわかるかな。",
   "back": "x₁ と x₂ を星と月の赤の個数、y₁ と y₂ をそれぞれの点数にします。赤が4個と3個なら 4×2＋3×1＝11点。3個と4個なら10点。同じ7個でも答えが変わります。小さな数字は、どの個数にどの点数を掛けるかを教えてくれます。",
   "quote": "xy",
   "videoTitle": "星の箱に、赤は何個？"
  },
  {
   "i": 2,
   "e": "E02",
   "c": "C01",
   "j": 1,
   "offset": 600,
   "t": "注文の個数は、書く順番でどう変わる？",
   "ask": "赤4個、青1個を「4、1」とだけ書いたら、相手に伝わる？",
   "example": "赤、青の順と決めた注文票を作る。(4,1) と (1,4) のあめを並べ、同じ合計5でも色が逆になるのを見る。",
   "q": "(4,1) を2箱、(1,3) を1箱合わせると？",
   "a": "(8,2) に (1,3) を足して (9,5)。合計は14個。",
   "old": [
    21,
    3
   ],
   "ref": "intro",
   "head": "数の順序まで記録する",
   "df": "順序対では、対応する成分がすべて等しいときに限り、二つが等しくなります。赤・青の順を固定して、個数の組を実数ベクトルとして扱います。",
   "proof": "同じ色だけを集計するため、赤は sr＋tu、青は sb＋tv です。合計を返す写像 f(r,b)＝r＋b は (4,1) と (1,4) をともに5へ送ります。合計からは順序を復元できません。個数の範囲では s,t に非負整数を使い、ベクトル空間では負の数も許します。",
   "ex": "合計が7の注文どうしを引き算すると、どんな組になりますか。",
   "answer": "一方を (a,7−a)、もう一方を (b,7−b) と書くと、差は (a−b,b−a)。成分の和が0の (u,−u) です。個数なら u は−7から7の整数です。",
   "tex": "s(r,b)+t(u,v)\\\\=(sr+tu,sb+tv)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>s</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>r</mi><mo>,</mo><mi>b</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mi>t</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>u</mi><mo>,</mo><mi>v</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">s(r,b)+t(u,v)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>s</mi><mi>r</mi><mo>+</mo><mi>t</mi><mi>u</mi><mo>,</mo><mi>s</mi><mi>b</mi><mo>+</mo><mi>t</mi><mi>v</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">=(sr+tu,sb+tv)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    230.0,
    280.0,
    350.0,
    370.0,
    450.0,
    490.0,
    530.0,
    590.0
   ],
   "sc": [
    [
     0,
     60,
     "逆の色が届いた！"
    ],
    [
     60,
     120,
     "注文票の約束"
    ],
    [
     120,
     180,
     "同じ5個でも違う注文"
    ],
    [
     180,
     230,
     "ゼロを書く意味"
    ],
    [
     230,
     280,
     "間違えたのに正解？"
    ],
    [
     280,
     350,
     "注文を一つだけ変える"
    ],
    [
     350,
     370,
     "小さな挑戦"
    ],
    [
     370,
     450,
     "同じ箱をいくつも買う"
    ],
    [
     450,
     490,
     "ベクトルという名前"
    ],
    [
     490,
     530,
     "自分で解く時間"
    ],
    [
     530,
     590,
     "答え合わせ"
    ],
    [
     590,
     600,
     "次の地図へ"
    ]
   ],
   "kind": "準備",
   "why": "右下の数字をたよりに掛ける相手を探すんですね。では、書く順番を片方だけ逆にしたら？",
   "back": "赤を1番、青を2番と決めます。1個あたり2点、5点なら (4,1) は13点、(1,4) は22点です。両方の順を一緒に替えれば、足す順が変わるだけです。",
   "quote": "xy",
   "videoTitle": "二つの数で注文しよう"
  },
  {
   "i": 3,
   "e": "E03",
   "c": "C01",
   "j": 1,
   "offset": 1200,
   "t": "右と上への移動を、一本の矢印で表す",
   "ask": "右に4歩、上に1歩。最初の一歩を上にしたら、着く場所も変わる？",
   "example": "方眼の上で2通りの道を歩き、出発点と到着点だけを矢印で結ぶ。左へ1歩を横の変化−1と書く。",
   "q": "(4,1) の後に (−2,3) だけ動くと？",
   "a": "横は4−2＝2、縦は1＋3＝4。出発点から見て (2,4)。",
   "old": [
    22
   ],
   "ref": "intro",
   "head": "移動を足すと途中の点が消える",
   "df": "点 P から点 Q への変位は、終点の座標から始点の座標を引いたベクトルです。移動した道の長さは別に記録します。",
   "proof": "右に4、上に1なら (4,0)＋(0,1)＝(4,1)。逆順でも成分の和が同じです。一般に途中の Q は一度足され、一度引かれます。始点と終点を同じだけ動かしても、差は変わりません。",
   "ex": "原点から (3,2)、次に (−3,−2) だけ進みます。軸に平行な最短の道を各回歩くと、変位と道のりはどうなりますか。",
   "answer": "変位は (0,0)。各回は横3、縦2を歩くので道のりの合計は10です。",
   "tex": "(Q-P)+(R-Q)=R-P",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Q</mi><mo>−</mo><mi>P</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>R</mi><mo>−</mo><mi>Q</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>R</mi><mo>−</mo><mi>P</mi></mrow><annotation encoding=\"application/x-tex\">(Q-P)+(R-Q)=R-P</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    170.0,
    240.0,
    290.0,
    360.0,
    400.0,
    480.0,
    500.0,
    530.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "注文票が宝の地図に"
    ],
    [
     60,
     120,
     "どっちが先でもいい？"
    ],
    [
     120,
     170,
     "途中で曲がってみよう"
    ],
    [
     170,
     240,
     "道を消すと何が残る？"
    ],
    [
     240,
     290,
     "出発点をずらす"
    ],
    [
     290,
     360,
     "左と下はマイナス"
    ],
    [
     360,
     400,
     "帰りの矢印"
    ],
    [
     400,
     480,
     "矢印をつなぐ"
    ],
    [
     480,
     500,
     "寄り道の4歩"
    ],
    [
     500,
     530,
     "宝探しに挑戦"
    ],
    [
     530,
     580,
     "答え合わせ"
    ],
    [
     580,
     600,
     "宝箱の中身"
    ]
   ],
   "kind": "準備",
   "why": "「それぞれの点で別々の線形写像を使う」。まず、写す前の数をどうやって足すのでしょう。二つの数を一度に足す方法から調べます。",
   "back": "右へ行く量と上へ行く量を別々に足せば、寄り道を一つの移動にまとめられます。線形写像が保つ「足し算」は、この成分ごとの足し算です。",
   "quote": "map",
   "videoTitle": "数の組を矢印にする"
  },
  {
   "i": 4,
   "e": "E04",
   "c": "C01",
   "j": 1,
   "offset": 1800,
   "t": "斜めの二方向だけで、まっすぐ右へ進める？",
   "ask": "右上に1ずつ動くボタンと、右下に1ずつ動くボタン。右へまっすぐ行ける？",
   "example": "二つを1回ずつ押す。上下は消えて右へ2進む。押す量は半分にもでき、負の数なら逆向きに動くと決める。",
   "q": "右3、上2に行くには、それぞれどれだけ押す？",
   "a": "右上を2.5、右下を0.5。和が3、差が2。押す量を整数に限ると届かない。",
   "old": [
    22
   ],
   "ref": "intro",
   "head": "斜めの二方向から座標を復元する",
   "df": "右上 (1,1) と右下 (1,−1) を、それぞれ u、v 倍して足します。係数を変えて作る和を線形結合といいます。",
   "proof": "二式を足すと 2u、引くと 2v だけが残ります。代入して戻せるので任意の実数座標に解が一つあります。(3,2) なら (u,v)＝(2.5,0.5)。整数回だけなら x と y の偶奇が一致する必要があり、逆に偶奇が同じなら両方とも整数です。",
   "ex": "ボタンを押せる量を非負の実数に限ると、届く範囲はどこですか。",
   "answer": "x＋y≧0 かつ x−y≧0 と同値なので x≧｜y｜。境界上では少なくとも一方のボタンを使いません。",
   "tex": "x=u+v,\\quad y=u-v\\\\u=\\frac{x+y}{2},\\quad v=\\frac{x-y}{2}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>x</mi><mo>=</mo><mi>u</mi><mo>+</mo><mi>v</mi><mo>,</mo><mspace width=\"1.0em\"></mspace><mi>y</mi><mo>=</mo><mi>u</mi><mo>−</mo><mi>v</mi></mrow><annotation encoding=\"application/x-tex\">x=u+v,\\quad y=u-v</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>u</mi><mo>=</mo><mfrac><mrow><mi>x</mi><mo>+</mo><mi>y</mi></mrow><mn>2</mn></mfrac><mo>,</mo><mspace width=\"1.0em\"></mspace><mi>v</mi><mo>=</mo><mfrac><mrow><mi>x</mi><mo>−</mo><mi>y</mi></mrow><mn>2</mn></mfrac></mrow><annotation encoding=\"application/x-tex\">u=\\frac{x+y}{2},\\quad v=\\frac{x-y}{2}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    160.0,
    240.0,
    280.0,
    350.0,
    400.0,
    430.0,
    480.0,
    510.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "斜めのボタンで歩く"
    ],
    [
     60,
     120,
     "星を通り過ぎた"
    ],
    [
     120,
     160,
     "最後まで押すと届く？"
    ],
    [
     160,
     240,
     "半分ずつ押してみよう"
    ],
    [
     240,
     280,
     "同じ高さのまま右に3"
    ],
    [
     280,
     350,
     "マイナスは逆向き"
    ],
    [
     350,
     400,
     "右に4、上に2"
    ],
    [
     400,
     430,
     "一つ移すと、二つ上がる"
    ],
    [
     430,
     480,
     "高さを先に決める"
    ],
    [
     480,
     510,
     "最後の問題は右に3、上に2"
    ],
    [
     510,
     580,
     "答え合わせ"
    ],
    [
     580,
     600,
     "二つの数の組を見分けよう"
    ]
   ],
   "kind": "準備",
   "why": "「線形」と書いてあるのに、まっすぐ右へ進むボタンがありません。斜めの二つだけでどこまで行けるでしょう？",
   "back": "二つのボタンを u、v 回分使うと (u＋v,u−v)。実数倍を許すと、逆に行き先から u、v を一通りに求められます。これが基底を取り替えても位置を表せる理由です。",
   "quote": "map",
   "videoTitle": "斜めのボタンで歩く"
  },
  {
   "i": 5,
   "e": "E05",
   "c": "C01",
   "j": 1,
   "offset": 2400,
   "t": "ボタンを押した結果を、行列の列に書く",
   "ask": "ボタンを増やすたび、操作の手順を全部覚えないといけない？",
   "example": "1回押したときの変化を縦に書く。右上は (1,1)、右下は (1,−1)。2本を横に並べた長方形の数表が行列。",
   "q": "緑は (1,1)、紫は (1,−1) だけ動くボタンです。緑を3回、紫を1回押すとどこに着きますか。",
   "a": "横は3＋1、縦は3−1。答えは (4,2)。逆に半分ずつ押すと (1,0)。",
   "old": [
    23,
    22
   ],
   "ref": "intro",
   "head": "列を読めば線形写像が決まる",
   "df": "線形写像 F は、和とスカラー倍を保つ写像です。第1列は F(1,0)、第2列は F(0,1) を表します。",
   "proof": "入力を u(1,0)＋v(0,1) に分解します。線形性から出力は uF(1,0)＋vF(0,1)。これが列に係数を掛けて足す規則です。例えば (3,1) は (4,2) に移ります。さらに G を作用させると各列にも G が作用するので、合成の行列は GF です。",
   "ex": "F を2回続けて使うとどうなりますか。",
   "answer": "F(u＋v,u−v)＝(2u,2v) です。したがって逆写像は F の出力を半分にする写像です。",
   "tex": "F=\\begin{pmatrix}1&1\\\\1&-1\\end{pmatrix}\\\\F\\binom{u}{v}=\\binom{u+v}{u-v}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>F</mi><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mtable><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mn>1</mn></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mn>1</mn></mtd></mtr><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mn>1</mn></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mi>−</mi><mn>1</mn></mtd></mtr></mtable><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">F=\\begin{pmatrix}1&amp;1\\\\1&amp;-1\\end{pmatrix}</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>F</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mfrac linethickness=\"0\"><mi>u</mi><mi>v</mi></mfrac><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mfrac linethickness=\"0\"><mrow><mi>u</mi><mo>+</mo><mi>v</mi></mrow><mrow><mi>u</mi><mo>−</mo><mi>v</mi></mrow></mfrac><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">F\\binom{u}{v}=\\binom{u+v}{u-v}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    90.0,
    170.0,
    200.0,
    280.0,
    300.0,
    340.0,
    420.0,
    450.0,
    480.0,
    510.0,
    560.0
   ],
   "sc": [
    [
     0,
     90,
     "動かし方を表にしまう"
    ],
    [
     90,
     170,
     "行と列の区別"
    ],
    [
     170,
     200,
     "押す量を別の紙に書く"
    ],
    [
     200,
     280,
     "列を何倍かして足す"
    ],
    [
     280,
     300,
     "動かし方、押す量、動いた量"
    ],
    [
     300,
     340,
     "使わないボタンは0"
    ],
    [
     340,
     420,
     "二人で交代して押す"
    ],
    [
     420,
     450,
     "押す量を2倍にする"
    ],
    [
     450,
     480,
     "線形写像（せんけいしゃぞう）"
    ],
    [
     480,
     510,
     "最後のテスト"
    ],
    [
     510,
     560,
     "答え合わせ"
    ],
    [
     560,
     600,
     "半分ずつ押す"
    ]
   ],
   "kind": "準備",
   "why": "「点ごとに線形写像を一つ」。入力が無限にあるのに、全部の行き先をどうやって紙に書くんでしょう？",
   "back": "単位の入力を一つずつ送って、その結果を列にします。何倍して足したかを出力側でも再現できるので、列だけで全入力の行き先が決まります。",
   "quote": "map",
   "videoTitle": "動かし方を表にしまう"
  },
  {
   "i": 6,
   "e": "E06",
   "c": "C01",
   "j": 1,
   "offset": 3000,
   "t": "ボタンが三つでも、自由に選べる数が二つなのはなぜ？",
   "ask": "三つの窓に数が出る。ボタンは (1,0,1)、(0,1,1)、(1,1,2)。三つ目は必要？",
   "example": "最初の二つを同時に押し、三つ目の結果と重ねる。実数倍を許しても最初の二つだけで全部の動きを作れる。",
   "q": "ボタンは (1,0,1)、(0,1,1)、(1,1,2) の3個です。右の窓だけ1にして、左と中央を0にできますか。",
   "a": "できない。左と中央が0なら、その和の右も0。次は動きの表を、番号が一致するかどうかの表に替える。",
   "old": [
    24,
    22
   ],
   "ref": "intro",
   "head": "ボタンの個数と独立な方向の数を分ける",
   "df": "列の線形結合でできる空間の次元を階数といいます。列が一次独立とは、和を0にする係数がすべて0に限られることです。",
   "proof": "αa＋βb＝0 の第1、第2成分を読めば α＝β＝0。c は既にある2列の和なので方向を増やしません。出力は常に (x,y,x＋y) で、逆に任意のこの形を xa＋yb で作れます。",
   "ex": "入力 (u,v,w) が出力0になる条件を全部求めましょう。",
   "answer": "出力は (u＋w,v＋w,u＋v＋2w)。最初の二つが0なら最後も0です。従って入力は (−w,−w,w) の全体で、これを核と呼びます。",
   "tex": "a=(1,0,1),\\quad b=(0,1,1)\\\\c=a+b,\\quad \\operatorname{rank}[a\\ b\\ c]=2",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>a</mi><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>,</mo><mn>0</mn><mo>,</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>,</mo><mspace width=\"1.0em\"></mspace><mi>b</mi><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>0</mn><mo>,</mo><mn>1</mn><mo>,</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">a=(1,0,1),\\quad b=(0,1,1)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>c</mi><mo>=</mo><mi>a</mi><mo>+</mo><mi>b</mi><mo>,</mo><mspace width=\"1.0em\"></mspace><mo>rank</mo><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><mi>a</mi><mspace width=\"0.222em\"></mspace><mi>b</mi><mspace width=\"0.222em\"></mspace><mi>c</mi><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow><mo>=</mo><mn>2</mn></mrow><annotation encoding=\"application/x-tex\">c=a+b,\\quad \\operatorname{rank}[a\\ b\\ c]=2</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    40.0,
    100.0,
    140.0,
    190.0,
    240.0,
    300.0,
    360.0,
    440.0,
    500.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     40,
     "三つの窓を好きな数にできる？"
    ],
    [
     40,
     100,
     "ボタンを一つずつ試す"
    ],
    [
     100,
     140,
     "3行3列の行列"
    ],
    [
     140,
     190,
     "赤を使わずに赤の動きを作る"
    ],
    [
     190,
     240,
     "0以外から始める"
    ],
    [
     240,
     300,
     "何倍しても成り立つ？"
    ],
    [
     300,
     360,
     "緑だけでは足りない"
    ],
    [
     360,
     440,
     "右の窓の決まり"
    ],
    [
     440,
     500,
     "行列の階数（ランク）"
    ],
    [
     500,
     540,
     "右だけを1にできる？"
    ],
    [
     540,
     580,
     "同じ数を作る二通りの押し方"
    ],
    [
     580,
     600,
     "第1巻のまとめ"
    ]
   ],
   "kind": "準備",
   "why": "論文の「小さいか等しい」は、数の大小でしょうか。ボタンを三つ持っている人が、三つの窓を自由に動かせるか調べます。",
   "back": "X≦Y は各点で線形写像を使って Y から X を作れるという約束です。三つ目の列が前二つの和なら、新しい方向は増えません。出力先の数と、実際に届く方向の数を分けて考えます。",
   "quote": "le",
   "videoTitle": "ボタンが3個でも自由は二つ"
  },
  {
   "i": 7,
   "e": "E07",
   "c": "C02",
   "j": 2,
   "offset": 0,
   "t": "二人の番号がそろうマスにだけ1を置く",
   "ask": "左と右に1、2、3の札。二人が同じ番号のときだけ1点にする。",
   "example": "左の番号を行、右の番号を列とし、9マスに0か1を書く。左上から右下への3マスだけが1になる。",
   "q": "番号が4種類なら、1は何個で階数はいくつ？",
   "a": "1は4個。独立な列が4本あるので階数は4。",
   "old": [
    25,
    26,
    1
   ],
   "ref": "diag",
   "head": "一致判定の表は単位行列になる",
   "df": "d 種類のうち i と j が等しいときに1、それ以外に0を返す数をクロネッカーのデルタといいます。eᵢ は i 番目だけが1の列です。",
   "proof": "各項が一つの対角マスだけを埋めます。列の線形結合が0なら、i 行目を読むだけで第 i 列の係数が0と分かります。よって d 列すべてが独立です。d＝3 なら9マス中3マスが1です。",
   "ex": "3種類の札で、右だけ番号1と3を交換したら階数は下がりますか。",
   "answer": "列の並びが e₃,e₂,e₁ に変わるだけです。逆順に戻せるので階数は3です。",
   "tex": "I_d=(\\delta_{ij})=\\sum_{i=1}^d e_i e_i^{\\mathsf T}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>I</mi><mi>d</mi></msub><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>δ</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>i</mi><mo>=</mo><mn>1</mn></mrow><mi>d</mi></msubsup><msub><mi>e</mi><mi>i</mi></msub><msubsup><mi>e</mi><mi>i</mi><mi>𝖳</mi></msubsup></mrow><annotation encoding=\"application/x-tex\">I_d=(\\delta_{ij})=\\sum_{i=1}^d e_i e_i^{\\mathsf T}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    210.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "2人の番号がそろう表"
    ],
    [
     60,
     120,
     "左の札は行、右の札は列"
    ],
    [
     120,
     210,
     "九つの組を埋める"
    ],
    [
     210,
     240,
     "斜めに並ぶ三つの1"
    ],
    [
     240,
     300,
     "単位行列の働き"
    ],
    [
     300,
     360,
     "2列目を作れる？"
    ],
    [
     360,
     420,
     "ゼロの場所に注目"
    ],
    [
     420,
     480,
     "1の数が同じでも階数は違う"
    ],
    [
     480,
     540,
     "札を4種類に増やそう"
    ],
    [
     540,
     580,
     "4本を選べる理由"
    ],
    [
     580,
     600,
     "3人になったら？"
    ]
   ],
   "kind": "定義",
   "why": "どうして x₁y₂ は書いていないの？　掛ける相手を全部並べて、論文の式が残した組にだけ印を付けましょう。",
   "back": "2人の番号が同じマスだけ1、ほかは0。2種類のとき、この表の1に対応する積を足すと、引用した二つの項になります。3種類に増やしても規則は同じです。",
   "quote": "xy",
   "videoTitle": "2人の番号がそろう表"
  },
  {
   "i": 8,
   "e": "E08",
   "c": "C02",
   "j": 2,
   "offset": 600,
   "t": "三人の番号がそろう表を、紙を重ねて作る",
   "ask": "3人がそれぞれ1か2を持つ。全員の札が同じなのは何通り？",
   "example": "3人目が1の紙と2の紙を作る。各紙に最初の2人の番号を割り当て、(1,1,1) と (2,2,2) にだけ印を付ける。",
   "q": "3人とも3種類から選ぶと、全部で何マス？　1は何個？",
   "a": "3×3×3＝27マス。全員一致する3マスだけが1。",
   "old": [
    27,
    5,
    26,
    4
   ],
   "ref": "diag",
   "head": "三つの添字で一致を表す",
   "df": "三つの空間の基底を決めたとき、3階テンソルは係数の立体配列で表せます。ここで D₃(d) は3人が d 種類の同じ番号を共有する対角テンソルです。",
   "proof": "各項は (i,i,i) だけが1なので d³ マス中 d 個が1です。d＝2 なら (1,1,1) と (2,2,2) が残ります。3人の点数列 x,y,z で重み付けして足すと Σᵢ xᵢyᵢzᵢ。三つの番号を別々に選ぶ項は入りません。",
   "ex": "d＝2、x＝(1,2)、y＝(3,4)、z＝(5,6) の点数は？",
   "answer": "一致する番号だけを足すと 1×3×5＋2×4×6＝63 です。",
   "tex": "D_3(d)=\\sum_{i=1}^d e_i\\otimes e_i\\otimes e_i",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>D</mi><mn>3</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>i</mi><mo>=</mo><mn>1</mn></mrow><mi>d</mi></msubsup><msub><mi>e</mi><mi>i</mi></msub><mo>⊗</mo><msub><mi>e</mi><mi>i</mi></msub><mo>⊗</mo><msub><mi>e</mi><mi>i</mi></msub></mrow><annotation encoding=\"application/x-tex\">D_3(d)=\\sum_{i=1}^d e_i\\otimes e_i\\otimes e_i</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "もう1人増えたら、紙を重ねる"
    ],
    [
     60,
     120,
     "同じマスに二つの点数？"
    ],
    [
     120,
     180,
     "3人目の札で紙を選ぶ"
    ],
    [
     180,
     240,
     "3人目が1の紙"
    ],
    [
     240,
     300,
     "3人目が2の紙"
    ],
    [
     300,
     360,
     "8通りを数える"
    ],
    [
     360,
     420,
     "三つの番号で場所を探す"
    ],
    [
     420,
     480,
     "3階のテンソル"
    ],
    [
     480,
     540,
     "札が3種類なら？"
    ],
    [
     540,
     580,
     "27マスの中の三つの1"
    ],
    [
     580,
     600,
     "次は真ん中の人が札を比べる"
    ]
   ],
   "kind": "定義",
   "why": "今度は真ん中に w が入っています。三人目を加えると、掛け算は全部でいくつ、そのうち式に残るのはいくつでしょう？",
   "back": "全部で 2×2×2＝8 通り。添字が (1,1,1) と (2,2,2) の2通りだけを残したのがこの式です。紙を2枚重ねると、w の番号でどちらの紙を見るかが決まります。",
   "quote": "xwy",
   "videoTitle": "もう1人増えたら、紙を重ねる"
  },
  {
   "i": 9,
   "e": "E09",
   "c": "C02",
   "j": 2,
   "offset": 1200,
   "t": "真ん中の人が札を比べて、三人の番号をそろえる",
   "ask": "AとBが1枚の番号を共有し、BとCは別の番号を共有する。AとCの間に線はない。",
   "example": "Bだけが2枚を見る。組 (1,1)、(1,2)、(2,1)、(2,2) のうち、一致した組は番号を一つ出し、違った組は項をゼロにする。",
   "q": "AとB、BとCが番号を共有し、B が二つの番号を比較します。3種類の札から D₃(3) を作るには9組のうちどれを残しますか。",
   "a": "(1,1)、(2,2)、(3,3)。両端も同じ番号なので D₃(3) になる。",
   "old": [
    28,
    25
   ],
   "ref": "local",
   "head": "中央の比較を線形写像として書く",
   "df": "各人が自分の空間だけに線形写像を作用させる操作を制限と呼びます。中央のBには二つの番号があるので、組 (i,j) が一つの基底を指定します。",
   "proof": "B の写像を基底で定め、一般の入力には線形に延長します。i≠j の項は0になり、i＝j の項が一度ずつ残ります。両端の写像を恒等写像にすると出力は D₃(d)。独立なくじが必ずそろうという確率の主張は含みません。",
   "ex": "d＝2 で B が異なる番号だけを残して i を出力したら、C は何をすれば一致しますか。",
   "answer": "残るのは (1,1,2) と (2,2,1) です。C が基底1と2を交換すると (1,1,1) と (2,2,2) に移ります。",
   "tex": "T=\\sum_{i,j=1}^d e_i\\otimes e_{(i,j)}\\otimes e_j\\\\F_B(e_{(i,j)})=\\delta_{ij}e_i",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>T</mi><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>i</mi><mo>,</mo><mi>j</mi><mo>=</mo><mn>1</mn></mrow><mi>d</mi></msubsup><msub><mi>e</mi><mi>i</mi></msub><mo>⊗</mo><msub><mi>e</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>i</mi><mo>,</mo><mi>j</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></msub><mo>⊗</mo><msub><mi>e</mi><mi>j</mi></msub></mrow><annotation encoding=\"application/x-tex\">T=\\sum_{i,j=1}^d e_i\\otimes e_{(i,j)}\\otimes e_j</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>F</mi><mi>B</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>e</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>i</mi><mo>,</mo><mi>j</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msub><mi>δ</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><msub><mi>e</mi><mi>i</mi></msub></mrow><annotation encoding=\"application/x-tex\">F_B(e_{(i,j)})=\\delta_{ij}e_i</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "真ん中の人が札を比べる"
    ],
    [
     60,
     120,
     "左の札を先に読む"
    ],
    [
     120,
     180,
     "同じ番号を一つ出す"
    ],
    [
     180,
     240,
     "違う組はどうする？"
    ],
    [
     240,
     300,
     "四組を表にまとめる"
    ],
    [
     300,
     360,
     "手元の計算と制限"
    ],
    [
     360,
     420,
     "くじとの違い"
    ],
    [
     420,
     480,
     "番号を三種類に増やす"
    ],
    [
     480,
     540,
     "九組から残すのは？"
    ],
    [
     540,
     580,
     "三人がそろう表"
    ],
    [
     580,
     600,
     "次は表を開いてみよう"
    ]
   ],
   "kind": "定義",
   "why": "三人全員に同じ番号を渡したいのに、辺でつながっているのは二人ずつ。真ん中の人の操作だけで X を作れるでしょうか？",
   "back": "Y を二本の辺、X を全員一致の表とします。中央で二つの番号が違う項を0にし、同じ項を一つの番号に写すとちょうど X が残ります。これで X≦Y の具体例ができました。",
   "quote": "le",
   "videoTitle": "真ん中の人が札を比べる"
  },
  {
   "i": 10,
   "e": "E10",
   "c": "C02",
   "j": 2,
   "offset": 1800,
   "t": "三人の表を一人と二人に分けて、階数を調べる",
   "ask": "立体の紙の束に、行列の階数は使える？",
   "example": "Aを行、BとCの組を列にして D₃(2) を2行4列に開く。列の順を (1,1)、(1,2)、(2,1)、(2,2) と決める。",
   "q": "D₃(3) を1人対2人に開くと、表の大きさと階数は？",
   "a": "3行9列。番号が一致する3列が単位行列なので階数は3。",
   "old": [
    30,
    27
   ],
   "ref": "cut",
   "head": "一人対二人に開いたときの階数を読む",
   "df": "A の番号を行、B と C の番号の組を列に並べ直すのが平坦化です。行列の階数を取る前にどの分け方を使ったかを明示します。",
   "proof": "列 (j,j) は eⱼ、j≠k の列は0です。従って d 行 d² 列の中に単位行列が現れます。どの人を一人側にしても対称です。これは平坦化の階数についての計算です。",
   "ex": "d＝2 で列を (1,1),(1,2),(2,1),(2,2) の順に書きましょう。",
   "answer": "上の行は (1,0,0,0)、下の行は (0,0,0,1)。中央の2列を落とせば単位行列です。",
   "tex": "M_{i,(j,k)}=\\delta_{ij}\\delta_{ik},\\quad \\operatorname{rank}M=d",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>M</mi><mrow><mi>i</mi><mo>,</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>j</mi><mo>,</mo><mi>k</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow></msub><mo>=</mo><msub><mi>δ</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><msub><mi>δ</mi><mrow><mi>i</mi><mi>k</mi></mrow></msub><mo>,</mo><mspace width=\"1.0em\"></mspace><mo>rank</mo><mi>M</mi><mo>=</mo><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">M_{i,(j,k)}=\\delta_{ij}\\delta_{ik},\\quad \\operatorname{rank}M=d</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "立体の表を開いて読む"
    ],
    [
     60,
     120,
     "BとCで列に名前をつける"
    ],
    [
     120,
     180,
     "四本の列を運ぶ"
    ],
    [
     180,
     240,
     "マスの引っ越しクイズ"
    ],
    [
     240,
     300,
     "表を開く平坦化"
    ],
    [
     300,
     360,
     "両端の列と階数"
    ],
    [
     360,
     420,
     "一人の役を交代する"
    ],
    [
     420,
     480,
     "札が三種類なら？"
    ],
    [
     480,
     540,
     "九本の列を調べる"
    ],
    [
     540,
     580,
     "三本の列が独立な理由"
    ],
    [
     580,
     600,
     "次は八つの箱"
    ]
   ],
   "kind": "導出",
   "why": "大きな Σ の下に j は一つだけ。三人分の札があるのに、一人だけ別室に移すと表には何本の独立な列が残るでしょう？",
   "back": "一つの j を全員が共有します。一人の番号を行、残り二人の組を列にすると、(j,j) の列だけが残り、その中に単位行列が現れます。したがって階数は d です。",
   "quote": "diag",
   "videoTitle": "立体の表を開いて読む"
  },
  {
   "i": 11,
   "e": "E11",
   "c": "C03",
   "j": 3,
   "offset": 0,
   "t": "番号の種類数をビット単位の費用に直す",
   "ask": "2択を何回すれば、8個の箱から1個を指定できる？",
   "example": "半分ずつ絞ると8、4、2、1。2の何乗かを読むのが底2の対数。4種類と2種類の組は8種類なので、費用は2＋1になる。",
   "q": "2種類の線3本と、4種類の線2本。費用はどちらが大きい？",
   "a": "前者は3、後者は4。線の本数だけで費用は決まらない。",
   "old": [
    29,
    14
   ],
   "ref": "weight",
   "head": "選択肢の積を費用の和に変換する",
   "df": "長さ ℓ の辺に r 種類の番号を置く費用を ℓ log₂ r と定めます。ここから第16講までは一辺1の正三角形で、AB、BC、CA の種類数を r,s,t とします。",
   "proof": "独立な番号の全組は rst 通りです。2 の指数を足すと元の数の積になるため、対数に直すと費用が加算されます。2種類の辺3本は3、4種類の辺2本は4。使わない辺には1種類を置きます。",
   "ex": "単位長の辺で5種類を共有するとき、費用と、二択で必ず識別するための最少質問数は？",
   "answer": "費用は log₂5。二択2回は4通り、3回は8通りなので、最悪時の最少質問数は3です。",
   "tex": "C=\\log_2 r+\\log_2 s+\\log_2 t\\\\=\\log_2(rst)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>C</mi><mo>=</mo><msub><mo>log</mo><mn>2</mn></msub><mi>r</mi><mo>+</mo><msub><mo>log</mo><mn>2</mn></msub><mi>s</mi><mo>+</mo><msub><mo>log</mo><mn>2</mn></msub><mi>t</mi></mrow><annotation encoding=\"application/x-tex\">C=\\log_2 r+\\log_2 s+\\log_2 t</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>=</mo><msub><mo>log</mo><mn>2</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>r</mi><mi>s</mi><mi>t</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">=\\log_2(rst)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "番号の種類を費用に直す"
    ],
    [
     60,
     120,
     "八つから一つに絞る"
    ],
    [
     120,
     180,
     "二回では足りない理由"
    ],
    [
     180,
     240,
     "逆にたどると二倍ずつ"
    ],
    [
     240,
     300,
     "底が二の対数"
    ],
    [
     300,
     360,
     "番号を共有する線の費用"
    ],
    [
     360,
     420,
     "四種類と二種類を組にする"
    ],
    [
     420,
     480,
     "三種類の費用と質問の回数"
    ],
    [
     480,
     540,
     "三本と二本、どちらが高い？"
    ],
    [
     540,
     580,
     "線ごとに費用を足す"
    ],
    [
     580,
     600,
     "次は三角形に並ぼう"
    ]
   ],
   "kind": "定義",
   "why": "距離1の二人で d 種類を共有する費用に、なぜ log が付いているんでしょう。箱を二つに分ける質問から数えます。",
   "back": "8種類なら二択を3回。独立な番号を組み合わせると種類数は掛け算ですが、log₂ を取ると費用は足し算になります。種類数が2のべきでなければ、この費用には端数も出ます。",
   "quote": "log",
   "videoTitle": "番号の種類を費用に直す"
  },
  {
   "i": 12,
   "e": "E12",
   "c": "C03",
   "j": 3,
   "offset": 600,
   "t": "三角形を分けたとき、どの辺の番号を数える？",
   "ask": "正三角形の辺AB、BC、CAにそれぞれ r、s、t 種類の札を用意。Aには何組見える？",
   "example": "Aが見るのはABとCAなので rt 組。Bは rs 組、Cは st 組。線を使わない辺の種類数は1とする。",
   "q": "単位正三角形の辺 AB、BC、CA の種類数が順に2、3、2です。一組の材料から全員に5種類をそろえられますか。",
   "a": "Aの側が4組しかないので無理。ほかの2人に6組ずつあっても補えない。",
   "old": [
    30,
    24
   ],
   "ref": "cut",
   "head": "切断を通る番号の積が上限を与える",
   "df": "A と BC の間を切ると、A に入る番号は AB と CA の組です。平坦化した行列 M は、各人の線形写像 F を通すと左右から行列を掛けた形になります。",
   "proof": "右からの積は元の列の線形結合を作り、左からの積は列空間を写すため、どちらも次元を増やせません。目標の階数は d、元の行数は rt。B と C でも同様に d≦rs、d≦st です。",
   "ex": "r＝3、s＝2、t＝4 で d＝7 を作れるでしょうか。",
   "answer": "A は12組、B は6組、C は8組です。B の平坦化が7に届かないので、1組の材料からの正確な制限では作れません。",
   "tex": "M'=F_A M(F_B\\otimes F_C)^{\\mathsf T}\\\\d\\le\\operatorname{rank}M\\le rt",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>M</mi><mi>′</mi><mo>=</mo><msub><mi>F</mi><mi>A</mi></msub><mi>M</mi><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>F</mi><mi>B</mi></msub><mo>⊗</mo><msub><mi>F</mi><mi>C</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>𝖳</mi></msup></mrow><annotation encoding=\"application/x-tex\">M&#39;=F_A M(F_B\\otimes F_C)^{\\mathsf T}</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>d</mi><mo>≤</mo><mo>rank</mo><mi>M</mi><mo>≤</mo><mi>r</mi><mi>t</mi></mrow><annotation encoding=\"application/x-tex\">d\\le\\operatorname{rank}M\\le rt</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "1人だけ別室へ"
    ],
    [
     60,
     120,
     "Aに見える組を並べる"
    ],
    [
     120,
     180,
     "BとCの席へ移る"
    ],
    [
     180,
     240,
     "使わない辺は一種類"
    ],
    [
     240,
     300,
     "そろえたい表の階数"
    ],
    [
     300,
     360,
     "列を増やすと階数も増える？"
    ],
    [
     360,
     420,
     "Aの側から見た限界"
    ],
    [
     420,
     480,
     "三人それぞれに必要な条件"
    ],
    [
     480,
     540,
     "五種類をそろえられる？"
    ],
    [
     540,
     580,
     "四組では足りない理由"
    ],
    [
     580,
     600,
     "次は三つの条件をまとめる"
    ]
   ],
   "kind": "導出",
   "why": "積の記号の下に条件が二つ。三角形を二部屋に分けたとき、どの辺の種類数を掛けるのでしょう？",
   "back": "両方の部屋に届く番号だけです。A を一人にすると AB と CA がまたがり、BC は内側に残ります。引用の r は積全体を指し、この講の辺の記号なら rt に当たります。",
   "quote": "cut",
   "videoTitle": "1人だけ別室へ"
  },
  {
   "i": 13,
   "e": "E13",
   "c": "C03",
   "j": 3,
   "offset": 1200,
   "t": "三人の条件を合わせると、なぜ費用は1ビットあたり1.5以上？",
   "ask": "1人ずつ調べて得た三つの条件を、まとめて費用にできる？",
   "example": "rt、rs、st をかけると、各文字が2回現れる。したがって (rst)² ≥ d³。絵ではどの辺も両端で1回ずつ数えられる。",
   "q": "単位正三角形で全員が4種類を共有するとき、三つの切断から得られる費用の下限は？",
   "a": "1.5×2＝3。費用3で作れるかを、続く3講で調べる。",
   "old": [
    30,
    29
   ],
   "ref": "cut",
   "head": "三つの必要条件を同じ材料に課す",
   "df": "一組の辺の積から誤差ゼロで D₃(d) を作るとき、同じ r,s,t が三つの不等式を同時に満たします。",
   "proof": "各辺は二つの端で数えられるため左辺は平方です。正の数の両辺に単調増加な log₂ を取り、2で割ります。d＝4 なら C≧3。これは必要条件で、等号を与える写像はまだありません。",
   "ex": "d＝2 のとき、整数の種類数を考慮して最小費用を決めましょう。",
   "answer": "1種類の辺が2本あると、その交点に1組しか来ません。従って少なくとも2本が2種類以上で費用は2以上。2種類の辺2本と第9講の比較で達成します。",
   "tex": "(rt)(rs)(st)=(rst)^2\\ge d^3\\\\C\\ge\\frac32\\log_2 d",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>r</mi><mi>t</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>r</mi><mi>s</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>s</mi><mi>t</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>r</mi><mi>s</mi><mi>t</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>2</mn></msup><mo>≥</mo><msup><mi>d</mi><mn>3</mn></msup></mrow><annotation encoding=\"application/x-tex\">(rt)(rs)(st)=(rst)^2\\ge d^3</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>C</mi><mo>≥</mo><mfrac><mn>3</mn><mn>2</mn></mfrac><msub><mo>log</mo><mn>2</mn></msub><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">C\\ge\\frac32\\log_2 d</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "三つの境界を一緒に使う"
    ],
    [
     60,
     120,
     "三人のメモに数を入れる"
    ],
    [
     120,
     180,
     "三色の札を二箱に分ける"
    ],
    [
     180,
     240,
     "文字で表す三つの条件"
    ],
    [
     240,
     300,
     "かけても大小が逆にならない理由"
    ],
    [
     300,
     360,
     "種類の積を費用の和に直す"
    ],
    [
     360,
     420,
     "三本の費用を二度数える"
    ],
    [
     420,
     480,
     "目標の棒を半分ずつ取る"
    ],
    [
     480,
     540,
     "四種類なら下限はいくつ？"
    ],
    [
     540,
     580,
     "費用が二と三の場合を比べる"
    ],
    [
     580,
     600,
     "ぴったり三で作れる？"
    ]
   ],
   "kind": "導出",
   "why": "この 3 と 2 はどこから来たんでしょう。まず誤差ゼロで一組の材料だけを使い、三人を順に別室に移してみます。",
   "back": "三つの条件を掛けると、目標の種類数は3回、各辺の種類数は2回現れます。目標が 2ⁿ 種類なら費用は 3n/2 以上。論文の小さな補正項 o(n) を含む場合は第49〜53講で調べます。",
   "quote": "tri",
   "videoTitle": "三つの境界を一緒に使う"
  },
  {
   "i": 14,
   "e": "E14",
   "c": "C03",
   "j": 3,
   "offset": 1800,
   "t": "2ビットを費用3で作るなら、なぜ各点の操作は元に戻せる？",
   "ask": "4種類を費用3で作れたと仮定する。どの辺に何種類を配れる？",
   "example": "rst＝8 なので三つの積をかけると64。各積は4以上だから全部4。r＝s＝t＝2 に決まる。",
   "q": "4枚の札のうち2枚を同じ出力にしても、あとで区別できる？",
   "a": "区別できない。4方向を残すには4本の出力列が独立でなければならない。",
   "old": [
    30,
    24
   ],
   "ref": "extra",
   "head": "費用が下限に等しいと各写像が可逆になる",
   "df": "d＝4 かつ C＝3 を仮定します。可逆とは、後から逆写像を掛けて全入力を復元できることです。",
   "proof": "rst＝8 なので三つの積を掛けた値は64。各積は4以上だから、一つでも4を超せば矛盾します。正の数なので等式を割り合えば r＝s＝t。各人は4次元から4次元に写します。どこかの写像の階数が3以下なら第12講の積の出力もその切断で3以下です。従って全写像が可逆です。",
   "ex": "d＝9 で第13講の等号を仮定すると種類数と各写像の階数はいくつですか。",
   "answer": "同じ議論で各積が9。各辺は3種類、各人の写像は階数9です。等号で作れることは、この計算からは従いません。",
   "tex": "rt=rs=st=4\\Rightarrow r=s=t=2",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>r</mi><mi>t</mi><mo>=</mo><mi>r</mi><mi>s</mi><mo>=</mo><mi>s</mi><mi>t</mi><mo>=</mo><mn>4</mn><mo>⇒</mo><mi>r</mi><mo>=</mo><mi>s</mi><mo>=</mo><mi>t</mi><mo>=</mo><mn>2</mn></mrow><annotation encoding=\"application/x-tex\">rt=rs=st=4\\Rightarrow r=s=t=2</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "ぴったり3なら、元へ戻せる"
    ],
    [
     60,
     120,
     "費用3から三色の積を求める"
    ],
    [
     120,
     180,
     "三人の積が64に決まる"
    ],
    [
     180,
     240,
     "共通の色で割って比べる"
    ],
    [
     240,
     300,
     "二種類ずつで四組の手札"
    ],
    [
     300,
     360,
     "四枚の札を四段の列にする"
    ],
    [
     360,
     420,
     "階数を落とせない理由"
    ],
    [
     420,
     480,
     "混ぜた数を元へ戻す"
    ],
    [
     480,
     540,
     "同じ列になった二枚を見分けられる？"
    ],
    [
     540,
     580,
     "出力が全部違えば十分？"
    ],
    [
     580,
     600,
     "費用3なら何が必要か"
    ]
   ],
   "kind": "教材の証明",
   "why": "n を2にして、先頭の 3n/2 だけを見ると3。ちょうど3で作れると仮定したら、各辺にどれだけの余裕が残りますか？",
   "back": "一組で正確に作る場合、費用3なら三つの切断条件は全て等号です。各辺は2種類、各点の入力も出力も4次元。ここで一方向でも消すと目標に届きません。これから、この仮定を検査します。",
   "quote": "tri",
   "videoTitle": "ぴったり3なら、元へ戻せる"
  },
  {
   "i": 15,
   "e": "E15",
   "c": "C03",
   "j": 3,
   "offset": 2400,
   "t": "一人の札を採点すると、なぜ残った表の階数は偶数？",
   "ask": "Aの四つの手札を、それぞれ好きな点数に替えると、BとCの表に何が残る？",
   "example": "Aの札 (i,k) に点数 aᵢₖ を付け、Aの番号について足す。BとCに共通の j が違うところは0。同じ j ごとに並べる。",
   "q": "点数を一つだけ1、ほかは0にすると、残る表の階数は？",
   "a": "M の階数が1。コピーが2枚で階数2。どんな点数でも0、2、4のどれかになる。",
   "old": [
    30,
    23
   ],
   "ref": "extra",
   "head": "一人分を数に替えると同じ行列が二つ残る",
   "df": "辺 AB、BC、CA の番号を i,j,k とし、いずれも1か2とします。A の基底 (i,k) に点数 aᵢₖ を与える線形写像を線形汎関数といいます。",
   "proof": "A を採点すると B の (i,j) と C の (j,k) に aᵢₖ が残ります。両者の j が異なる場所は0。行も列も j 別に並べると同じ M が対角に2枚現れます。別々の座標にある列空間の次元は足せるので可能な階数は0、2、4です。",
   "ex": "4通りの点数を全部1にした場合と、i＝k だけ1にした場合の階数を比べましょう。",
   "answer": "全て1の M は2列が同じ非零列なので階数1、N は2。後者の M は単位行列なので階数2、N は4です。",
   "tex": "M=(a_{ik}),\\quad N=\\begin{pmatrix}M&0\\\\0&M\\end{pmatrix}\\\\\\operatorname{rank}N=2\\operatorname{rank}M",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>M</mi><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>a</mi><mrow><mi>i</mi><mi>k</mi></mrow></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>,</mo><mspace width=\"1.0em\"></mspace><mi>N</mi><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mtable><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mi>M</mi></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mn>0</mn></mtd></mtr><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mn>0</mn></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mi>M</mi></mtd></mtr></mtable><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">M=(a_{ik}),\\quad N=\\begin{pmatrix}M&amp;0\\\\0&amp;M\\end{pmatrix}</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>rank</mo><mi>N</mi><mo>=</mo><mn>2</mn><mo>rank</mo><mi>M</mi></mrow><annotation encoding=\"application/x-tex\">\\operatorname{rank}N=2\\operatorname{rank}M</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "1人目の札を点数に替える"
    ],
    [
     60,
     120,
     "緑の行と青の列で点数を読む"
    ],
    [
     120,
     180,
     "紫の番号で札を並べる"
    ],
    [
     180,
     240,
     "一マスの点数を計算する"
    ],
    [
     240,
     300,
     "右下にもう一枚現れる理由"
    ],
    [
     300,
     360,
     "紫が違うマスはゼロ"
    ],
    [
     360,
     420,
     "全部を一点にして調べる"
    ],
    [
     420,
     480,
     "独立な列を左右から選ぶ"
    ],
    [
     480,
     540,
     "一枚だけ一点なら？"
    ],
    [
     540,
     580,
     "二つの1を探す"
    ],
    [
     580,
     600,
     "奇数が出ない理由"
    ]
   ],
   "kind": "教材の証明",
   "why": "i、j、k が二度ずつ出ています。一人の手札を点数に替えても、残りの二人が共有する番号はどこに残るでしょう？",
   "back": "一人分を採点しても、ほかの二人に共通する添字が残ります。その添字ごとに同じ表が現れます。この講では採点する人の添字を i、k と呼び、残る j が2種類なので階数は必ず偶数です。",
   "quote": "abc",
   "videoTitle": "1人目の札を点数に替える"
  },
  {
   "i": 16,
   "e": "E16",
   "c": "C03",
   "j": 3,
   "offset": 3000,
   "t": "三人の2ビットを費用3で作れないと証明する",
   "ask": "目標の D₃(4) に同じ実験をする。最初の札だけ1点なら？",
   "example": "残る表には1が一つだけ。階数は1。元の三角形からは絶対に出ない奇数が現れた。",
   "q": "どの辺も種類数を2の累乗に限ると、最小費用は？",
   "a": "費用は整数なので4以上。4種類の線2本と中央の比較で4を達成。この整数条件を外したとき、この論証だけで最小値4とは言えない。",
   "old": [
    30,
    28
   ],
   "ref": "extra",
   "head": "二ビットを費用3で作ると奇数と偶数が衝突する",
   "df": "一組の辺の積から D₃(4) を正確に作る問題です。A の採点を変えたときに、B と C の行列にどの階数が現れるかを比べます。",
   "proof": "費用3なら第14講により全写像が可逆です。出力のAで第1成分だけを採る操作は、入力のAで写像と採点を合成する操作に戻せます。B と C の可逆な左右乗算は階数を保存します。右辺は階数1ですが、第15講で入力から得る階数はすべて偶数。矛盾です。¶種類数が2のべきなら費用は整数で4以上。4種類の辺2本で作れるので最小4。任意の正整数を許す場合、この論証が与えるのは 3＜最小費用≦4 です。",
   "ex": "d＝9 の場合も等号を排除できますか。",
   "answer": "はい。第14講の練習から各辺は3種類で写像は可逆。第15講で j が3通りになり、残る階数は3の倍数です。対角テンソルの階数1の採点とは一致しません。",
   "tex": "D_3(4)\\xrightarrow{\\ e_1^{\\mathsf T}\\otimes I\\otimes I\\ }\\operatorname{diag}(1,0,0,0)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>D</mi><mn>3</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>4</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mover><mo>→</mo><mrow><mspace width=\"0.222em\"></mspace><msubsup><mi>e</mi><mn>1</mn><mi>𝖳</mi></msubsup><mo>⊗</mo><mi>I</mi><mo>⊗</mo><mi>I</mi><mspace width=\"0.222em\"></mspace></mrow></mover><mo>diag</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>,</mo><mn>0</mn><mo>,</mo><mn>0</mn><mo>,</mo><mn>0</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">D_3(4)\\xrightarrow{\\ e_1^{\\mathsf T}\\otimes I\\otimes I\\ }\\operatorname{diag}(1,0,0,0)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "作れないことを証明する"
    ],
    [
     60,
     120,
     "三角形で出る階数"
    ],
    [
     120,
     180,
     "目標の表を四枚に分ける"
    ],
    [
     180,
     240,
     "一番の札だけ一点にする"
    ],
    [
     240,
     300,
     "階数1と三人の計算"
    ],
    [
     300,
     360,
     "Aの計算を採点に含める"
    ],
    [
     360,
     420,
     "BとCの計算で階数が変わらない理由"
    ],
    [
     420,
     480,
     "費用3で作れると仮定すると"
    ],
    [
     480,
     540,
     "二の累乗に限ると最小はいくつ？"
    ],
    [
     540,
     580,
     "同じ番号だけを残す"
    ],
    [
     580,
     600,
     "整数の条件を外したら？"
    ]
   ],
   "kind": "教材の証明",
   "why": "d＝4 のこの表を三辺の2種類ずつで作れるでしょうか。前の講で見つけた「必ず偶数」を、目標の表にも試しましょう。",
   "back": "全員一致の表では一つの番号だけ採点すれば階数1が出ます。費用3の材料からは偶数しか出ません。これで2ビットの等号は崩れます。大きな n で平均がどうなるかは第60講に戻ってきます。",
   "quote": "goal",
   "videoTitle": "作れないことを証明する"
  },
  {
   "i": 17,
   "e": "E17",
   "c": "C04",
   "j": 4,
   "offset": 0,
   "t": "表の写し間違いを、個数と大きさのどちらで測る？",
   "ask": "1マスだけ3ずれた答案と、3マスで1ずつずれた答案。どちらが惜しい？",
   "example": "最大のずれは3対1。絶対値の合計は3対3。二乗して足すと9対3。採点規則で結果が変わる。",
   "q": "ずれが2、−2、1なら、二乗の合計は？",
   "a": "4＋4＋1＝9。ずれ自体の合計1とは違う。",
   "old": [
    31,
    11
   ],
   "ref": "norm",
   "head": "誤差を比べる前に採点法を決める",
   "df": "誤差 e は目標から出力を引いた差です。最大絶対値、絶対値の和、二乗和は、大きなずれ一つをどれだけ重く扱うかが違います。",
   "proof": "全項が非負なので、一つでも非零なら和は正です。(3,0,0) と (1,1,1) の絶対値の和はともに3。二乗和は9と3です。差を符号付きのまま足すと (1,−1) さえ0になるので一致判定には使えません。",
   "ex": "最大のずれは小さいのに二乗和が大きくなる、3マスの整数例を作りましょう。",
   "answer": "(2,2,2) と (3,0,0) を比べます。最大は2＜3、二乗和は12＞9です。",
   "tex": "E(e)=\\sum_i e_i^2\\\\E(e)=0\\iff e=0",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>E</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>e</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msub><mo>∑</mo><mi>i</mi></msub><msubsup><mi>e</mi><mi>i</mi><mn>2</mn></msubsup></mrow><annotation encoding=\"application/x-tex\">E(e)=\\sum_i e_i^2</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>E</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>e</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mn>0</mn><mo>⇔</mo><mi>e</mi><mo>=</mo><mn>0</mn></mrow><annotation encoding=\"application/x-tex\">E(e)=0\\iff e=0</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "ずれをどう採点する？"
    ],
    [
     60,
     120,
     "答えからお手本を引く"
    ],
    [
     120,
     180,
     "一番大きなずれを比べる"
    ],
    [
     180,
     240,
     "ずれの大きさを全部足す"
    ],
    [
     240,
     300,
     "正方形にして二乗する"
    ],
    [
     300,
     360,
     "三つの採点を見比べる"
    ],
    [
     360,
     420,
     "多すぎと少なすぎ"
    ],
    [
     420,
     480,
     "誤差の予算を決める"
    ],
    [
     480,
     540,
     "練習　ずれが2、−2、1なら？"
    ],
    [
     540,
     580,
     "三つの正方形を数える"
    ],
    [
     580,
     600,
     "次は矢印の長さへ"
    ]
   ],
   "kind": "準備",
   "why": "この小さな F は、どんな採点法を指定しているんでしょう。間違えた場所の数と、間違えた大きさのどちらを見るのかな。",
   "back": "F が付いた長さは各マスのずれを二乗して足し、平方根を取ります。1か所で3なら3、3か所で1なら √3。間違いの数だけを数えたときと順位が逆です。",
   "quote": "eps",
   "videoTitle": "ずれをどう採点する？"
  },
  {
   "i": 18,
   "e": "E18",
   "c": "C04",
   "j": 4,
   "offset": 600,
   "t": "直角な二方向から矢印の長さを求める",
   "ask": "横3、縦4の矢印の長さを定規なしで知りたい。",
   "example": "直角三角形を4枚並べ、外側の正方形から三角形を取り除く。残った正方形の面積が3²＋4²になる。",
   "q": "横6、縦8なら、長さはいくつ？",
   "a": "二乗は36＋64＝100。長さは10。",
   "old": [
    31,
    32
   ],
   "ref": "norm",
   "head": "直角に分けた成分の二乗を足す",
   "df": "辺 a,b が直角に交わる三角形で、残りの辺の長さを c とします。平面ベクトルのユークリッド長はこの斜辺の長さです。",
   "proof": "一辺 a＋b の正方形の四隅に、同じ直角三角形を回しながら置きます。中央の四辺はすべて c。隣り合う鋭角の和は90度なので中央も正方形です。面積を引けば式が得られます。a＝3、b＝4 なら c＝5 です。",
   "ex": "長さ5と12の矢印を直角につないだときと、同じ向きにつないだときの長さは？",
   "answer": "直角なら √(25＋144)＝13。同じ向きなら17。直交が二乗の加法性に必要です。",
   "tex": "c^2=(a+b)^2-4\\frac{ab}{2}=a^2+b^2",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mi>c</mi><mn>2</mn></msup><mo>=</mo><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>a</mi><mo>+</mo><mi>b</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>2</mn></msup><mo>−</mo><mn>4</mn><mfrac><mrow><mi>a</mi><mi>b</mi></mrow><mn>2</mn></mfrac><mo>=</mo><msup><mi>a</mi><mn>2</mn></msup><mo>+</mo><msup><mi>b</mi><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">c^2=(a+b)^2-4\\frac{ab}{2}=a^2+b^2</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "矢印の長さを測る"
    ],
    [
     60,
     120,
     "矢印を三角形の辺にする"
    ],
    [
     120,
     180,
     "四枚を四隅に置く"
    ],
    [
     180,
     240,
     "真ん中は本当に正方形？"
    ],
    [
     240,
     300,
     "外側から三角形を引く"
    ],
    [
     300,
     360,
     "面積25から長さを探す"
    ],
    [
     360,
     420,
     "同じ四枚を並べ替える"
    ],
    [
     420,
     480,
     "直角なら二乗を足せる"
    ],
    [
     480,
     540,
     "練習　横6、縦8なら？"
    ],
    [
     540,
     580,
     "面積100の正方形"
    ],
    [
     580,
     600,
     "次は二枚の表の距離"
    ]
   ],
   "kind": "準備",
   "why": "縦棒の中に表が丸ごと入っています。まず数が二つだけなら、どうやって一つの長さにできるでしょう？",
   "back": "直交する成分の二乗を足すので、3 と 4 なら √(9＋16)＝5。表の各マスも別々の直角な方向として扱うのが、次の講の F の意味です。",
   "quote": "eps",
   "videoTitle": "矢印の長さを測る"
  },
  {
   "i": 19,
   "e": "E19",
   "c": "C04",
   "j": 4,
   "offset": 1200,
   "t": "二つの表のずれを一つの長さにする",
   "ask": "同じ大きさの2枚の表は、どれだけ離れている？",
   "example": "重ねた表の各マスを引き算し、差を一列に並べる。差が (1,−2,0,2) なら二乗和は9、長さは3。",
   "q": "対角線にだけ1が並ぶ100行100列の表の長さは？",
   "a": "1が100個なので二乗和は100。長さは10。",
   "old": [
    31
   ],
   "ref": "norm",
   "head": "表の全成分を一つの長さにする",
   "df": "行列 A のフロベニウスノルムは成分の絶対値の二乗和の平方根です。表どうしの距離には差のノルムを使います。",
   "proof": "右端の Aeⱼ は第 j 列です。各列の二乗和をまとめれば全成分を一度ずつ数えます。差が (1,−2,0,2) なら二乗和9で距離3。単位行列 Iₙ には1が n 個なので長さは √n です。",
   "ex": "二枚の表の全成分どうしの積を並べてできるテンソル積の長さはどうなりますか。",
   "answer": "二乗和は Σᵢⱼ｜aᵢbⱼ｜²＝(Σᵢ｜aᵢ｜²)(Σⱼ｜bⱼ｜²)。平方根を取れば二つの長さの積です。添字は各表の全マスを走ります。",
   "tex": "\\lVert A\\rVert_F^2=\\sum_{i,j}\\lvert a_{ij}\\rvert^2\\\\=\\sum_j\\lVert A e_j\\rVert^2",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>A</mi><msubsup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi><mn>2</mn></msubsup><mo>=</mo><msub><mo>∑</mo><mrow><mi>i</mi><mo>,</mo><mi>j</mi></mrow></msub><mo stretchy=\"false\" form=\"prefix\">|</mo><msub><mi>a</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><msup><mo stretchy=\"false\" form=\"postfix\">|</mo><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">\\lVert A\\rVert_F^2=\\sum_{i,j}\\lvert a_{ij}\\rvert^2</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>=</mo><msub><mo>∑</mo><mi>j</mi></msub><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>A</mi><msub><mi>e</mi><mi>j</mi></msub><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">=\\sum_j\\lVert A e_j\\rVert^2</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "表の中の距離"
    ],
    [
     60,
     120,
     "同じ場所の数を引く"
    ],
    [
     120,
     180,
     "四つの差を一列に並べる"
    ],
    [
     180,
     240,
     "正方形のタイルを集める"
    ],
    [
     240,
     300,
     "二乗の合計から距離を求める"
    ],
    [
     300,
     360,
     "列ごとに計算しても同じ？"
    ],
    [
     360,
     420,
     "表の長さとフロベニウスノルム"
    ],
    [
     420,
     480,
     "引く順番を逆にする"
    ],
    [
     480,
     540,
     "練習　100行100列の表"
    ],
    [
     540,
     580,
     "対角線の1を数える"
    ],
    [
     580,
     600,
     "長さと向きの違い"
    ]
   ],
   "kind": "準備",
   "why": "左にも右にも同じ F があります。ずれ E を測るのに、なぜ元の表 Y の長さまで必要なんでしょう？",
   "back": "右側が誤差の予算です。Y がゼロでなければ両辺をその長さで割り、元の大きさに対して何割ずれたかを比べられます。全体を同じ倍率で拡大しても割合は変わりません。",
   "quote": "eps",
   "videoTitle": "表の中の距離"
  },
  {
   "i": 20,
   "e": "E20",
   "c": "C04",
   "j": 4,
   "offset": 1800,
   "t": "一本の直線で矢印を表すなら、どの点が一番近い？",
   "ask": "東向きと北向きの矢印を、東西の線だけで表せる？",
   "example": "東向きはそのまま写せる。北向きの先から東西の線に垂線を下ろす。足が最短距離を与えることを直角三角形で見る。",
   "q": "点 (2,3) に最も近い横軸上の点と二乗誤差は？",
   "a": "(2,0) で誤差の二乗は9。横にずらすほど余計な分が増える。",
   "old": [
    32
   ],
   "ref": "proj",
   "head": "垂線の足が最も近い理由",
   "df": "長さ1の列 u が張る直線に、点 x から下ろした垂線の足を直交射影といいます。内積 u・x は対応する実成分の積の和です。",
   "proof": "左辺を展開すると ‖x‖²−2t(u・x)＋t²。平方完成により、最後の二乗が0のときだけ最小です。従って足は (u・x)u です。北向き (0,1) を横軸に写すと原点になり、二乗誤差は1です。",
   "ex": "点 (4,0) を直線 y＝x に写してください。",
   "answer": "u＝(1,1)/√2 なので足は (2,2)。二乗誤差は 2²＋(−2)²＝8 です。",
   "tex": "\\lVert x-tu\\rVert^2=\\lVert x\\rVert^2-(u\\cdot x)^2\\\\{}+(t-u\\cdot x)^2",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>x</mi><mo>−</mo><mi>t</mi><mi>u</mi><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup><mo>=</mo><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>x</mi><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup><mo>−</mo><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>u</mi><mo>⋅</mo><mi>x</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">\\lVert x-tu\\rVert^2=\\lVert x\\rVert^2-(u\\cdot x)^2</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow></mrow><mo>+</mo><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>t</mi><mo>−</mo><mi>u</mi><mo>⋅</mo><mi>x</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">{}+(t-u\\cdot x)^2</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "同じ方向しか出せない機械"
    ],
    [
     60,
     120,
     "東の星を写す"
    ],
    [
     120,
     180,
     "北の星に近づこう"
    ],
    [
     180,
     240,
     "糸の長さを比べる"
    ],
    [
     240,
     300,
     "直角三角形で計算する"
    ],
    [
     300,
     360,
     "目盛りの間も調べよう"
    ],
    [
     360,
     420,
     "垂線の足と直交射影"
    ],
    [
     420,
     480,
     "二本の矢印の二乗誤差"
    ],
    [
     480,
     540,
     "練習　右に2、上に3の星"
    ],
    [
     540,
     580,
     "答え合わせと確かめ算"
    ],
    [
     580,
     600,
     "レールを傾けたら？"
    ]
   ],
   "kind": "別証明",
   "why": "単位行列から誤差を引くと B。B の列を全部同じ直線に乗せるなら、どこに置くと誤差が最も小さいでしょう？",
   "back": "単位行列の列は座標軸の向きです。一つずつ直線に垂線を下ろした先に置けば、その列の誤差が最小になります。どこへ動かしても最後の二乗の分だけ損をします。",
   "quote": "bb",
   "videoTitle": "同じ方向しか出せない機械"
  },
  {
   "i": 21,
   "e": "E21",
   "c": "C04",
   "j": 4,
   "offset": 2400,
   "t": "直線を傾ければ、東と北のずれを一緒に減らせる？",
   "ask": "東と北を、ちょうど間の斜めの線に写すと両方の誤差を小さくできそう。",
   "example": "長さ1の2本を45度の線に写すと、それぞれ二乗誤差は1/2。角度を動かし、一方が減ると他方が増える様子を見る。",
   "q": "傾きに関係なく、2本分の二乗誤差を0.9にできる？",
   "a": "できない。最短の点を選んでさえ合計1で、ほかの選び方はそれ以上。",
   "old": [
    32
   ],
   "ref": "proj",
   "head": "線を回しても二方向の損失の合計は一定",
   "df": "東と北の単位ベクトルを同じ直線に写します。直線の単位方向を u＝(a,b) とすると a²＋b²＝1 です。",
   "proof": "東と北の内積はそれぞれ a と b。第20講より最小二乗誤差は 1−a² と 1−b² です。45度では各 1/2、横軸では0と1。足から別の点に動かすと、さらに二乗分だけ増えます。",
   "ex": "二つの誤差のうち大きい方だけを最小化すると、二乗誤差をどこまで下げられますか。",
   "answer": "合計が1以上なら大きい方は少なくとも 1/2。45度の直線への射影で両方 1/2 となり達成します。",
   "tex": "(1-a^2)+(1-b^2)=1",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>−</mo><msup><mi>a</mi><mn>2</mn></msup><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>−</mo><msup><mi>b</mi><mn>2</mn></msup><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mn>1</mn></mrow><annotation encoding=\"application/x-tex\">(1-a^2)+(1-b^2)=1</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "斜めの線なら得をする？"
    ],
    [
     60,
     120,
     "二つの星を同じ点に写す"
    ],
    [
     120,
     180,
     "半マスずつのずれを二乗する"
    ],
    [
     180,
     240,
     "レールを回して比べる"
    ],
    [
     240,
     300,
     "レールに長さ1の目盛りをつける"
    ],
    [
     300,
     360,
     "紙ごと回して影を読む"
    ],
    [
     360,
     420,
     "影の二乗と誤差の二乗"
    ],
    [
     420,
     480,
     "どの傾きでも合計が同じ理由"
    ],
    [
     480,
     540,
     "練習　合計を0.9にできる？"
    ],
    [
     540,
     580,
     "いちばん小さい合計"
    ],
    [
     580,
     600,
     "千方向への入り口"
    ]
   ],
   "kind": "別証明",
   "why": "誤差を二乗して合計するなら、両方に少しずつ我慢してもらえば合計を小さくできるでしょうか？",
   "back": "斜め45度にすると東と北の二乗誤差は各 1/2。横向きなら0と1。合計はどの角度でも1です。二つの方向を一本にまとめると、この1が予算から必ず消えます。",
   "quote": "eps2",
   "videoTitle": "斜めの線なら得をする？"
  },
  {
   "i": 22,
   "e": "E22",
   "c": "C04",
   "j": 4,
   "offset": 3000,
   "t": "1000方向のうち一本を失うと、誤差はどれだけ増える？",
   "ask": "紙に描けない1000方向を、どうやって調べる？",
   "example": "1000マスのうち一つだけ1の列を、1の場所を変えて1000本用意する。機械の出力が張る空間に、直交する長さ1の目盛りを r 本取る。",
   "q": "1000次の単位行列を階数987の行列で近似すると、二乗誤差は最低いくつですか。",
   "a": "1000−987＝13。目盛りをそろえるときは前の方向の影を引き、残りの長さを1に直す。",
   "old": [
    32,
    24
   ],
   "ref": "proj",
   "head": "階数を一つ失うごとに二乗誤差が1以上増える",
   "df": "実 n 次正方行列 X の列空間を W、階数を r とします。W の直交規格化された基底を u₁,…,uᵣ、W への射影を P とします。",
   "proof": "独立な列から、既に取った方向への影を引いて長さ1に直せば、この基底ができます。影の二乗和は、各 uₖ の成分の二乗和1を r 回足したもの。eⱼ−Peⱼ は W に垂直なので、Xeⱼ を選んだ誤差は影を選んだとき以上です。全列で足すと n−r。最初の r 軸への射影で等号です。",
   "ex": "I₁₀ を階数6以下で近似するとき、長さとしての最小誤差は？",
   "answer": "二乗で10−6＝4以上。対角の最後の4個を消せば達するため、長さは2です。",
   "tex": "\\sum_{j=1}^n\\lVert Pe_j\\rVert^2\\\\=\\sum_{k=1}^r\\sum_{j=1}^n(u_k\\cdot e_j)^2=r\\\\\\lVert I_n-X\\rVert_F^2\\ge n-r",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msubsup><mo>∑</mo><mrow><mi>j</mi><mo>=</mo><mn>1</mn></mrow><mi>n</mi></msubsup><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>P</mi><msub><mi>e</mi><mi>j</mi></msub><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">\\sum_{j=1}^n\\lVert Pe_j\\rVert^2</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>k</mi><mo>=</mo><mn>1</mn></mrow><mi>r</mi></msubsup><msubsup><mo>∑</mo><mrow><mi>j</mi><mo>=</mo><mn>1</mn></mrow><mi>n</mi></msubsup><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>u</mi><mi>k</mi></msub><mo>⋅</mo><msub><mi>e</mi><mi>j</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>2</mn></msup><mo>=</mo><mi>r</mi></mrow><annotation encoding=\"application/x-tex\">=\\sum_{k=1}^r\\sum_{j=1}^n(u_k\\cdot e_j)^2=r</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">∥</mo><msub><mi>I</mi><mi>n</mi></msub><mo>−</mo><mi>X</mi><msubsup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi><mn>2</mn></msubsup><mo>≥</mo><mi>n</mi><mo>−</mo><mi>r</mi></mrow><annotation encoding=\"application/x-tex\">\\lVert I_n-X\\rVert_F^2\\ge n-r</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "1000方向でも数え方は同じ"
    ],
    [
     60,
     120,
     "1の位置で千方向を表す"
    ],
    [
     120,
     180,
     "機械の階数とは？"
    ],
    [
     180,
     240,
     "重なる分を引いて目盛りを作る"
    ],
    [
     240,
     300,
     "一つの目盛りに映る四つの影"
    ],
    [
     300,
     360,
     "二つ目の目盛りとマイナスの影"
    ],
    [
     360,
     420,
     "表を縦と横から数える"
    ],
    [
     420,
     480,
     "千本分の二乗誤差"
    ],
    [
     480,
     540,
     "練習　階数987の機械"
    ],
    [
     540,
     580,
     "13を実現する機械"
    ],
    [
     580,
     600,
     "次は誤差を1割までに"
    ]
   ],
   "kind": "別証明",
   "why": "s は残せた方向の数。どうして r から減らせる本数に限度があるんでしょう。失った方向を先に数えます。",
   "back": "B が0に送る方向では誤差が元の単位ベクトルそのものになります。互いに直角な r−s 本を選ぶと二乗誤差は少なくとも r−s。それが ε²r 以下なので、引用の下限が出ます。",
   "quote": "low",
   "videoTitle": "1000方向でも数え方は同じ"
  },
  {
   "i": 23,
   "e": "E23",
   "c": "C04",
   "j": 4,
   "offset": 3600,
   "t": "誤差を1割まで許すと、1000方向のうち何本必要？",
   "ask": "長さを元の1割までしか間違えられないとき、1000本のうち何本必要？",
   "example": "元の長さの二乗は1000。許す長さを0.1倍にすると二乗は0.01倍なので、予算は10。",
   "q": "100次の単位行列で相対誤差を0.1以下に保つとき、最低何本の独立な列が必要ですか。",
   "a": "二乗予算は1。99本が必要で、最後の1本だけ消せば実現できる。",
   "old": [
    32,
    35,
    11
   ],
   "ref": "proj",
   "head": "相対誤差を二乗して階数の条件に変える",
   "df": "相対誤差 ε は差の長さを目標の長さで割った値です。ここでは大きな倍数の誤差を含めず、0≦ε＜1 とします。",
   "proof": "第22講から n−r≦ε²n。階数は整数なので右の式のように切り上げます。逆にその本数だけ対角の1を残せば条件を満たします。n＝1000、ε＝0.1 では二乗予算10、最小階数990です。",
   "ex": "n＝101 で ε＝0.1 のとき、対角の1をいくつ消せますか。",
   "answer": "二乗予算は1.01です。1個なら収まり、2個は超えます。最小階数は100です。",
   "tex": "\\lVert I_n-X\\rVert_F\\le\\epsilon\\sqrt n\\\\r_{\\min}=\\lceil n(1-\\epsilon^2)\\rceil",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">∥</mo><msub><mi>I</mi><mi>n</mi></msub><mo>−</mo><mi>X</mi><msub><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi></msub><mo>≤</mo><mi>ϵ</mi><msqrt><mi>n</mi></msqrt></mrow><annotation encoding=\"application/x-tex\">\\lVert I_n-X\\rVert_F\\le\\epsilon\\sqrt n</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>r</mi><mo>min</mo></msub><mo>=</mo><mo stretchy=\"false\" form=\"prefix\">⌈</mo><mi>n</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>−</mo><msup><mi>ϵ</mi><mn>2</mn></msup><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"false\" form=\"postfix\">⌉</mo></mrow><annotation encoding=\"application/x-tex\">r_{\\min}=\\lceil n(1-\\epsilon^2)\\rceil</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    520.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "1割のずれで残る方向"
    ],
    [
     60,
     120,
     "帯と正方形"
    ],
    [
     120,
     180,
     "1割を二乗する"
    ],
    [
     180,
     240,
     "千本まとめて測る"
    ],
    [
     240,
     300,
     "二乗の予算は10"
    ],
    [
     300,
     360,
     "消すと1、通すと0"
    ],
    [
     360,
     420,
     "斜めの影と階数"
    ],
    [
     420,
     480,
     "989と990の境目"
    ],
    [
     480,
     520,
     "990方向で作ってみる"
    ],
    [
     520,
     580,
     "練習　100本なら？"
    ],
    [
     580,
     600,
     "まとめと次の問い"
    ]
   ],
   "kind": "別証明",
   "why": "誤差を1割にしたら、減らせる本数も1割？　右辺の ε の肩を見て、1000本で確かめます。",
   "back": "ε＝0.1 なら ε²＝0.01。減らせるのは10本です。ここで保証した990本は近似行列全体の階数についての値です。次から、別のずれを許しても Z だけで何本必要かを調べます。",
   "quote": "low",
   "videoTitle": "1割のずれで残る方向"
  },
  {
   "i": 24,
   "e": "E24",
   "c": "C04",
   "j": 4,
   "offset": 4200,
   "t": "大きな倍数のずれと小さな誤差を同時に許す",
   "ask": "256歩で一周する輪なら、1歩と257歩は同じ位置。こんな大きなずれも別に許したら？",
   "example": "目標を I、残したい表を Z、大きい刻みのずれを G、細かなずれを L とし、I＝Z＋G＋L と書く。Gの各マスは2⁹⁹の整数倍、Zの各マスは0.5刻み。",
   "q": "X＝Z＋G とします。G の刻み条件を使わずに、階数 X と階数 Z が等しいと断言できますか。",
   "a": "一般にはできない。1マスの例でも、1から1を引けば0になる。ここからは刻みの条件を使う。",
   "old": [
    33,
    35,
    7
   ],
   "ref": "two",
   "head": "大きさと割り切れ方を別々に課す",
   "df": "第32講までの条件を固定します。I は1000次の単位行列、Z は半整数刻み、G は大きな整数倍、L は二乗予算10以下の誤差です。最小化するのは実数上の Z の階数です。",
   "proof": "X＝Z＋G＝I−L には第23講を適用でき、階数は990以上です。ただし行列の引き算で階数は下がり得ます。一般例では X＝G＝[1] なら Z＝[0]。この例は G の刻み条件を満たさず、本問への反例にはなりません。",
   "ex": "G に任意の整数を許したら、最小階数はどうなりますか。",
   "answer": "G＝I、Z＝L＝0 と取れます。階数は非負なので最小0です。大きな刻みは本質的です。",
   "tex": "I=Z+G+L,\\quad \\lVert L\\rVert_F^2\\le10\\\\2Z_{ij}\\in\\mathbb Z,\\quad G_{ij}\\in2^{99}\\mathbb Z",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>I</mi><mo>=</mo><mi>Z</mi><mo>+</mo><mi>G</mi><mo>+</mo><mi>L</mi><mo>,</mo><mspace width=\"1.0em\"></mspace><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>L</mi><msubsup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi><mn>2</mn></msubsup><mo>≤</mo><mn>10</mn></mrow><annotation encoding=\"application/x-tex\">I=Z+G+L,\\quad \\lVert L\\rVert_F^2\\le10</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mn>2</mn><msub><mi>Z</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><mo>∈</mo><mi>ℤ</mi><mo>,</mo><mspace width=\"1.0em\"></mspace><msub><mi>G</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><mo>∈</mo><msup><mn>2</mn><mn>99</mn></msup><mi>ℤ</mi></mrow><annotation encoding=\"application/x-tex\">2Z_{ij}\\in\\mathbb Z,\\quad G_{ij}\\in2^{99}\\mathbb Z</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    400.0,
    450.0,
    510.0,
    570.0
   ],
   "sc": [
    [
     0,
     60,
     "もう一つ、ずれを許す"
    ],
    [
     60,
     120,
     "1歩と257歩"
    ],
    [
     120,
     180,
     "一周と半歩"
    ],
    [
     180,
     240,
     "目標の表と0.5刻み"
    ],
    [
     240,
     300,
     "大きなずれと細かなずれ"
    ],
    [
     300,
     360,
     "8歩の輪で足し算"
    ],
    [
     360,
     400,
     "細かなずれの二乗"
    ],
    [
     400,
     450,
     "ZとGをXにまとめる"
    ],
    [
     450,
     510,
     "Xの階数を調べる"
    ],
    [
     510,
     570,
     "練習　引く前と同じ？"
    ],
    [
     570,
     600,
     "答えと刻みの条件"
    ]
   ],
   "kind": "特殊化",
   "why": "ずれをどうして G と E の二つに分けたんでしょう。ものすごく大きくても、見えなくなるずれがあります。",
   "back": "G は決めた数の倍数、E は長さの小さいずれです。256の倍数なら余りを変えませんが、長さはいくらでも大きくなります。以後、この講義では小さいずれを L とも書きます。",
   "quote": "ge",
   "videoTitle": "もう一つ、ずれを許す"
  },
  {
   "i": 25,
   "e": "E25",
   "c": "C05",
   "j": 5,
   "offset": 0,
   "t": "二本の矢印が同じ直線に乗るかを面積で調べる",
   "ask": "2本の矢印が同じ直線に乗っているか、数だけで見抜ける？",
   "example": "横と縦の成分が (a,c)、(b,d) の2本で囲む形を長方形から切り出し、向き付きの面積 ad−bc を確かめる。",
   "q": "(2,1) と (4,2) は独立？",
   "a": "2×2−4×1＝0。2本目は1本目の2倍で、独立ではない。",
   "old": [
    34,
    22
   ],
   "ref": "minor",
   "head": "行列式のゼロと従属を結び付ける",
   "df": "平面の列 (a,c)、(b,d) が作る向き付き面積は、列の入れ替えで符号が反転し、各列について線形です。標準の2軸の順の面積を1とします。",
   "proof": "両列を標準の2軸に分けて展開すると、同じ軸どうしの項は0、順向きが ad、逆向きが −bc です。a≠0 で ad＝bc なら第2列は第1列の b/a 倍。a＝0 なら第1列が0か、b＝0 で2本とも縦向き。逆に従属なら面積は0です。",
   "ex": "列 (2,3) と (−1,4) の向き付き面積と、順序を逆にした面積は？",
   "answer": "2×4−(−1)×3＝11、逆順は−11。絶対値は変わりません。",
   "tex": "\\det\\begin{pmatrix}a&b\\\\c&d\\end{pmatrix}=ad-bc",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>det</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mtable><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mi>a</mi></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mi>b</mi></mtd></mtr><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mi>c</mi></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mi>d</mi></mtd></mtr></mtable><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>a</mi><mi>d</mi><mo>−</mo><mi>b</mi><mi>c</mi></mrow><annotation encoding=\"application/x-tex\">\\det\\begin{pmatrix}a&amp;b\\\\c&amp;d\\end{pmatrix}=ad-bc</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    400.0,
    450.0,
    500.0,
    520.0,
    590.0
   ],
   "sc": [
    [
     0,
     60,
     "平行四辺形の面積で判定する"
    ],
    [
     60,
     120,
     "矢印をすべらせる"
    ],
    [
     120,
     180,
     "長方形から切り取る"
    ],
    [
     180,
     240,
     "二つの角も引く"
    ],
    [
     240,
     300,
     "斜めの積を引き算する"
    ],
    [
     300,
     360,
     "四つの部屋に分ける"
    ],
    [
     360,
     400,
     "ad−bc が残る理由"
    ],
    [
     400,
     450,
     "行列式の符号"
    ],
    [
     450,
     500,
     "面積がゼロになるとき"
    ],
    [
     500,
     520,
     "立体と大きな表"
    ],
    [
     520,
     590,
     "練習　同じ直線に乗る？"
    ],
    [
     590,
     600,
     "次は表を切り出す"
    ]
   ],
   "kind": "準備",
   "why": "「ゼロでない小行列式」を探せ、とあります。どうしてゼロかどうかにこだわるのか、まず2本の矢印で調べます。",
   "back": "2本が同じ直線上にあると面積が0になります。面積が0でなければどちらももう一方から作れません。行列式の非零性が独立の証拠になる最初の例です。",
   "quote": "minor",
   "videoTitle": "平行四辺形の面積で判定する"
  },
  {
   "i": 26,
   "e": "E26",
   "c": "C05",
   "j": 5,
   "offset": 600,
   "t": "独立な列の証拠を、正方形の表に切り出す",
   "ask": "3行4列の表でも、行と列を選んで面積を測れる？",
   "example": "まず独立な列を2本選び、その中から独立な2行を探す。1行目を何倍かしても2行目を作れないところに印を付ける。",
   "q": "階数が990以上だと分かりました。この情報から必ず取れる非零小行列式の最大の次数は？",
   "a": "990次。残りの行と列を捨てても、選んだ990本の独立性は証拠として残る。",
   "old": [
    34,
    24
   ],
   "ref": "minor",
   "head": "独立な列の証拠を正方形に切り出す",
   "df": "いくつかの行と同数の列を選んだ正方行列の行列式を小行列式と呼びます。階数が r 以上であることは、r 次の非零小行列式が存在することと同値です。",
   "proof": "独立な r 列を集めます。その行が r 次元全体を張らなければ、全行と直交する非零の係数ベクトルがあり、選んだ列に一次関係が生じます。従って元の行から独立な r 行が取れます。逆に小行列が可逆なら、元の列にある関係は行を抜いても残るので自明なものだけです。",
   "ex": "行が (1,2,0)、(2,4,0)、(0,1,1) の行列の階数は？",
   "answer": "第2行が第1行の2倍なので高々2。第1・3行と第1・3列の小行列が単位行列なので少なくとも2です。",
   "tex": "\\operatorname{rank}A\\ge r\\iff\\exists\\, I,J:\\\\\\#I=\\#J=r,\\quad\\det A[I,J]\\ne0",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>rank</mo><mi>A</mi><mo>≥</mo><mi>r</mi><mo>⇔</mo><mo>∃</mo><mspace width=\"0.167em\"></mspace><mi>I</mi><mo>,</mo><mi>J</mi><mo>:</mo></mrow><annotation encoding=\"application/x-tex\">\\operatorname{rank}A\\ge r\\iff\\exists\\, I,J:</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>#</mi><mi>I</mi><mo>=</mo><mi>#</mi><mi>J</mi><mo>=</mo><mi>r</mi><mo>,</mo><mspace width=\"1.0em\"></mspace><mo>det</mo><mi>A</mi><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><mi>I</mi><mo>,</mo><mi>J</mi><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow><mo>≠</mo><mn>0</mn></mrow><annotation encoding=\"application/x-tex\">\\#I=\\#J=r,\\quad\\det A[I,J]\\ne0</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    460.0,
    510.0,
    550.0,
    590.0
   ],
   "sc": [
    [
     0,
     60,
     "大きな表から正方形を抜く"
    ],
    [
     60,
     120,
     "行と列の交わり"
    ],
    [
     120,
     180,
     "二倍の列で試す"
    ],
    [
     180,
     240,
     "独立な二列を探す"
    ],
    [
     240,
     300,
     "上の二行と上下の二行"
    ],
    [
     300,
     360,
     "面積が2の小行列"
    ],
    [
     360,
     420,
     "引き算で階段を作る"
    ],
    [
     420,
     460,
     "先頭の丸と行の番号"
    ],
    [
     460,
     510,
     "独立な列が r 本なら"
    ],
    [
     510,
     550,
     "練習　階数が990以上なら？"
    ],
    [
     550,
     590,
     "990次の小行列式"
    ],
    [
     590,
     600,
     "次は広さの限界へ"
    ]
   ],
   "kind": "準備",
   "why": "「小行列式」を取るとき、表のどこを残せば独立な列を見失わずに済むでしょう？",
   "back": "独立な列を選んだら、同じ本数の独立な行をその中から選べます。そこでできた正方形の行列式が0でなければ、元の表にもその本数の独立な列があるとわかります。",
   "quote": "minor",
   "videoTitle": "大きな表から正方形を抜く"
  },
  {
   "i": 27,
   "e": "E27",
   "c": "C05",
   "j": 5,
   "offset": 1200,
   "t": "列の長さから行列式の上限を求める",
   "ask": "同じ長さの棒2本で作る平行四辺形は、どんな角度でいちばん広い？",
   "example": "棒を倒すと高さだけが短くなる。箱でも底面積に垂直な高さをかける。直角のときに長さをすべて使える。",
   "q": "3本の長さがどれも4以下なら、行列式の絶対値の上限は？",
   "a": "4³＝64。もし128の整数倍という条件も付けば、0しかない。",
   "old": [
    34,
    32
   ],
   "ref": "minor",
   "head": "各列の長さから行列式を上から押さえる",
   "df": "アダマールの不等式は、実正方行列の列ベクトル v₁,…,vₛ に対し、体積の上限を与えます。",
   "proof": "従属なら左は0。独立なら各列から先行列の張る空間への射影を引きます。先行列の倍を引いても行列式は変わりません。残る直交列の長さはそれぞれ元以下です。直交列の行列 Q では QᵀQ が対角なので (det Q)² は長さの二乗の積。平方根を取れば結論です。",
   "ex": "長さが3、4、5以下の3列なら絶対値60を実現できますか。",
   "answer": "はい。座標軸に沿う対角行列 diag(3,4,5) なら積60です。不等式からこれ以上にはなりません。",
   "tex": "\\lvert\\det[v_1\\ \\cdots\\ v_s]\\rvert\\le\\prod_{j=1}^s\\lVert v_j\\rVert",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">|</mo><mo>det</mo><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><msub><mi>v</mi><mn>1</mn></msub><mspace width=\"0.222em\"></mspace><mi>⋯</mi><mspace width=\"0.222em\"></mspace><msub><mi>v</mi><mi>s</mi></msub><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow><mo stretchy=\"false\" form=\"postfix\">|</mo><mo>≤</mo><msubsup><mo>∏</mo><mrow><mi>j</mi><mo>=</mo><mn>1</mn></mrow><mi>s</mi></msubsup><mo stretchy=\"false\" form=\"prefix\">∥</mo><msub><mi>v</mi><mi>j</mi></msub><mo stretchy=\"false\" form=\"postfix\">∥</mo></mrow><annotation encoding=\"application/x-tex\">\\lvert\\det[v_1\\ \\cdots\\ v_s]\\rvert\\le\\prod_{j=1}^s\\lVert v_j\\rVert</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    510.0,
    550.0,
    590.0
   ],
   "sc": [
    [
     0,
     60,
     "体積はどこまで大きくなる？"
    ],
    [
     60,
     120,
     "糸で高さを測る"
    ],
    [
     120,
     180,
     "三角形のお引っこし"
    ],
    [
     180,
     240,
     "直角を通りすぎると？"
    ],
    [
     240,
     300,
     "棒の先が描く半円"
    ],
    [
     300,
     360,
     "正方形から立方体へ"
    ],
    [
     360,
     420,
     "柱の長さと箱の高さ"
    ],
    [
     420,
     480,
     "底も傾けたら？"
    ],
    [
     480,
     510,
     "行列式と体積"
    ],
    [
     510,
     550,
     "練習　長さは四以下"
    ],
    [
     550,
     590,
     "128の整数倍なら？"
    ],
    [
     590,
     600,
     "次は数直線で考えよう"
    ]
   ],
   "kind": "準備",
   "why": "右辺には角度が一つも出てきません。列の長さしか知らなくても、行列式を上から押さえられるのでしょうか？",
   "back": "底辺に垂直な分だけが高さになります。同じ考えで列の長さの積が上限になります。引用のさらに具体的な式には、原稿で誤差の予算も使われています。",
   "quote": "hi",
   "videoTitle": "体積はどこまで大きくなる？"
  },
  {
   "i": 28,
   "e": "E28",
   "c": "C05",
   "j": 5,
   "offset": 1800,
   "t": "ゼロでない倍数はどれだけ小さくなれる？",
   "ask": "0以外の整数が16の倍数で、しかも絶対値が10以下。そんな数はある？",
   "example": "数直線に16刻みの点を打つ。長さ10の範囲に入るのは0のみ。次に表の一つの列を2倍すると面積も2倍になることを見る。",
   "q": "2本の列がどちらも8の倍数列なら、行列式は必ず何の倍数？",
   "a": "8×8＝64の倍数。0も含む。",
   "old": [
    34,
    7,
    12
   ],
   "ref": "div",
   "head": "列ごとの倍数をまとめて取り出す",
   "df": "整数正方行列のある列が h の倍数列とは、その全成分を h で割っても整数であることです。行列式は各列に関して線形です。",
   "proof": "行列式を置換ごとの符号付き積に展開すると、すべての項が各列からちょうど1個ずつ成分を選びます。そのため共通因子が取り出せます。残りは整数。例えば16の倍数で絶対値10以下の行列式なら、0以外の候補はありません。",
   "ex": "3列が順に4、8、16の倍数で、行列式の絶対値が500以下なら？",
   "answer": "4×8×16＝512の倍数なので0です。従って3列は従属です。",
   "tex": "\\det[h_1v_1\\ \\cdots\\ h_sv_s]\\\\=\\Big(\\prod_j h_j\\Big)\\det[v_1\\ \\cdots\\ v_s]",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>det</mo><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><msub><mi>h</mi><mn>1</mn></msub><msub><mi>v</mi><mn>1</mn></msub><mspace width=\"0.222em\"></mspace><mi>⋯</mi><mspace width=\"0.222em\"></mspace><msub><mi>h</mi><mi>s</mi></msub><msub><mi>v</mi><mi>s</mi></msub><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\det[h_1v_1\\ \\cdots\\ h_sv_s]</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>=</mo><mo minsize=\"1.8\" maxsize=\"1.8\" stretchy=\"false\" form=\"prefix\">(</mo><msub><mo>∏</mo><mi>j</mi></msub><msub><mi>h</mi><mi>j</mi></msub><mo minsize=\"1.8\" maxsize=\"1.8\" stretchy=\"false\" form=\"postfix\">)</mo><mo>det</mo><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><msub><mi>v</mi><mn>1</mn></msub><mspace width=\"0.222em\"></mspace><mi>⋯</mi><mspace width=\"0.222em\"></mspace><msub><mi>v</mi><mi>s</mi></msub><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow></mrow><annotation encoding=\"application/x-tex\">=\\Big(\\prod_j h_j\\Big)\\det[v_1\\ \\cdots\\ v_s]</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    250.0,
    300.0,
    360.0,
    390.0,
    450.0,
    510.0,
    560.0
   ],
   "sc": [
    [
     0,
     60,
     "一周より小さい整数"
    ],
    [
     60,
     120,
     "十マスまでの切符"
    ],
    [
     120,
     180,
     "星と十六の倍数"
    ],
    [
     180,
     240,
     "絶対値と緑の帯"
    ],
    [
     240,
     250,
     "一周より短いのが大事"
    ],
    [
     250,
     300,
     "矢印を表に書く"
    ],
    [
     300,
     360,
     "青だけを二倍に"
    ],
    [
     360,
     390,
     "二を一回だけくくる理由"
    ],
    [
     390,
     450,
     "十六を二列からくくる"
    ],
    [
     450,
     510,
     "三列の表と一般の規則"
    ],
    [
     510,
     560,
     "練習　八の倍数の列が二本"
    ],
    [
     560,
     600,
     "倍数と絶対値で絞る"
    ]
   ],
   "kind": "導出",
   "why": "今度は不等号が反対向きです。大きな2のべきが、なぜ行列式の下限になるのでしょう？",
   "back": "列から共通の倍数を取り出せます。残りが整数で、行列式が0でなければ、絶対値は取り出した倍数以上です。原稿の指数では粗い刻みを q、分母の分を b で数えています。",
   "quote": "lo",
   "videoTitle": "一周より小さい整数"
  },
  {
   "i": 29,
   "e": "E29",
   "c": "C05",
   "j": 5,
   "offset": 2400,
   "t": "誤差の大きい列を除いても、なぜ980本は独立に選べる？",
   "ask": "誤差が大きい列を取り除くと、どれだけの方向が残る？",
   "example": "Lの列の長さが1を超える列は、多く見積もっても10本。Xの階数は990以上なので、残りの階数は980以上。",
   "q": "X の非零小行列式を与える980次の行列 B を選びます。det(2B) が0になることはありますか。",
   "a": "だめ。独立な980本を選び、各列を2倍しただけなので0にならない。",
   "old": [
    35,
    34
   ],
   "ref": "bound",
   "head": "980次の非零小行列を用意する",
   "df": "第24講の条件で X＝I−L。L の列の長さが1を超える列を、X から取り除きます。残した部分から取る980次の正方行列を B とします。",
   "proof": "除く列は1本で予算を1より多く使うので厳密には9本以下。ここでは緩めて10本以下で十分です。列を1本消して減る階数は高々1。残りの階数は980以上で、第26講より非零の小行列式を選べます。列の長さは 1＋1 以下で、行を絞っても増えません。2倍すると整数列で長さ4以下。第27講を使います。",
   "ex": "なぜ B を2倍しても非零性を保てますか。",
   "answer": "980列の各々から2を取り出すと det(2B)＝2⁹⁸⁰ det B。掛ける数も元の値も非零です。",
   "tex": "\\operatorname{rank}X\\ge990\\\\0<\\lvert\\det(2B)\\rvert\\le4^{980}=2^{1960}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>rank</mo><mi>X</mi><mo>≥</mo><mn>990</mn></mrow><annotation encoding=\"application/x-tex\">\\operatorname{rank}X\\ge990</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mn>0</mn><mo>&lt;</mo><mo stretchy=\"false\" form=\"prefix\">|</mo><mo>det</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>2</mn><mi>B</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"false\" form=\"postfix\">|</mo><mo>≤</mo><msup><mn>4</mn><mn>980</mn></msup><mo>=</mo><msup><mn>2</mn><mn>1960</mn></msup></mrow><annotation encoding=\"application/x-tex\">0&lt;\\lvert\\det(2B)\\rvert\\le4^{980}=2^{1960}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    530.0,
    560.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "まず980本を選ぶ"
    ],
    [
     60,
     120,
     "目標とずれの表"
    ],
    [
     120,
     180,
     "独立な列に札を付ける"
    ],
    [
     180,
     240,
     "赤い印は何枚？"
    ],
    [
     240,
     300,
     "残った列も独立"
    ],
    [
     300,
     360,
     "逆向きの矢印と近道"
    ],
    [
     360,
     420,
     "行列式がゼロにならない行を選ぶ"
    ],
    [
     420,
     480,
     "半分刻みから整数へ"
    ],
    [
     480,
     530,
     "四を九百八十個かける"
    ],
    [
     530,
     560,
     "練習　この整数はゼロでもいい？"
    ],
    [
     560,
     580,
     "列を二倍してもゼロにならない"
    ],
    [
     580,
     600,
     "三つの手がかり"
    ]
   ],
   "kind": "教材の証明",
   "why": "小さな上限をつくるには、どの列を選んだらよいでしょう。論文の考え方を、長すぎる列を捨てる方法で試します。",
   "back": "980次まで絞り、全列を2倍した整数表を作りました。列の長さが4以下なので上限は 2¹⁹⁶⁰。これは講義で選んだ表の上限です。原稿の D にも同じく非零であることが必要です。",
   "quote": "hi",
   "videoTitle": "まず980本を選ぶ"
  },
  {
   "i": 30,
   "e": "E30",
   "c": "C05",
   "j": 5,
   "offset": 3000,
   "t": "行列式の倍数から、独立な列が961本以上と示す",
   "ask": "Zの階数が960以下だと仮定したら、前の整数は何の倍数になる？",
   "example": "2Bの各列を2Zと2Gの和に分けて展開。2Z由来が961本以上の項は従属で0。残った項には2G由来の列が最低20本ある。",
   "q": "「階数が960以下なら矛盾」から分かるのは、最小値そのものですか、下限だけですか。",
   "a": "階数961以上という下限。ちょうど961で実現するとは言っていない。",
   "old": [
    35,
    34
   ],
   "ref": "bound",
   "head": "大きさと倍数の矛盾から961以上を得る",
   "df": "第29講と同じ行・列を抜いた Z,G を Z₀,G₀ とします。B＝Z₀＋G₀。ここでは Z の階数を960以下と仮定して矛盾を導きます。",
   "proof": "2B を列ごとに 2Z₀ か 2G₀ に分けて行列式を展開します。2Z₀ を961本以上選ぶとその列だけで従属です。残る項には 2G₀ が少なくとも20列あり、各列から 2¹⁰⁰ が抜けます。他の列も整数です。総和は 2²⁰⁰⁰ の倍数。第29講の非零性と上限に反するので、階数は961以上です。",
   "ex": "同じ計算で階数961も排除できますか。",
   "answer": "この評価だけではできません。保証されるのは19列で指数1900。上限の指数1960を超えません。次は誤差のある列だけを調べます。",
   "tex": "2^{100(980-960)}\\mid\\det(2B)\\\\2^{2000}>2^{1960}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mn>2</mn><mrow><mn>100</mn><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>980</mn><mo>−</mo><mn>960</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow></msup><mo>∣</mo><mo>det</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>2</mn><mi>B</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">2^{100(980-960)}\\mid\\det(2B)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mn>2</mn><mn>2000</mn></msup><mo>&gt;</mo><msup><mn>2</mn><mn>1960</mn></msup></mrow><annotation encoding=\"application/x-tex\">2^{2000}&gt;2^{1960}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    30.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    350.0,
    420.0,
    480.0,
    520.0,
    560.0
   ],
   "sc": [
    [
     0,
     30,
     "961本は必ずいる"
    ],
    [
     30,
     60,
     "ディーの居場所"
    ],
    [
     60,
     120,
     "階数を仮定する"
    ],
    [
     120,
     180,
     "二色の小さな表"
    ],
    [
     180,
     240,
     "列ごとに選ぶ"
    ],
    [
     240,
     300,
     "四つの行列式"
    ],
    [
     300,
     350,
     "赤から四を取り出す"
    ],
    [
     350,
     420,
     "九百八十本に戻る"
    ],
    [
     420,
     480,
     "赤は最低何本？"
    ],
    [
     480,
     520,
     "二は全部で何個？"
    ],
    [
     520,
     560,
     "星まで届かない"
    ],
    [
     560,
     600,
     "最小値かな？　下限かな？"
    ]
   ],
   "kind": "教材の証明",
   "why": "Z の独立な列が少なすぎると、右の指数が大きくなります。前の講の上限とぶつかるのは何本のときでしょう？",
   "back": "講義の整数表で960本以下を仮定すると、少なくとも20列からそれぞれ 2¹⁰⁰ が抜けます。非零なのに上限を超えます。ここで言えた961は下限です。ぴったり作れるかはまだわかりません。",
   "quote": "lo",
   "videoTitle": "961本は必ずいる"
  },
  {
   "i": 31,
   "e": "E31",
   "c": "C05",
   "j": 5,
   "offset": 3600,
   "t": "半整数刻みなら、なぜ誤差は40マスまで？",
   "ask": "全列を2倍する必要が本当にあった？",
   "example": "IとGは整数、Zは0.5刻み。Lも0.5刻みだから、0でないマスは二乗予算を最低0.25ずつ使う。",
   "q": "I＝Z＋G＋L で、I と G は整数行列です。L が全て0の列で Z の成分が整数になるのはなぜですか。",
   "a": "その列では Z＝I−G。整数どうしの差だから。40マスが同じ列に集まれば2倍するのは1列だけ。",
   "old": [
    35,
    33
   ],
   "ref": "sharp",
   "head": "半整数刻みなら誤差があるのは最大40マス",
   "df": "第24講から 2L＝2I−2Z−2G は整数行列です。L の非零成分を含む列に印を付けます。",
   "proof": "非零の絶対値は最低 1/2。印のある列も高々40本です。X の階数は990以上なので990次の非零小行列 X₀ を取り、Z から同じ場所 Z₀ を取ります。印のある列だけ2倍する対角行列を D とすれば、U＝X₀D、V＝Z₀D はともに整数。無印の列では X＝I、Z＝I−G だからです。",
   "ex": "刻みを 1/4 に変え、予算10を保つと、非零成分数の同じ方法による上限は？",
   "answer": "1個で最低 1/16 を使うので160個です。40本を使う次の評価はそのまま移せません。",
   "tex": "\\#\\{(i,j):L_{ij}\\ne0\\}\\le\\frac{10}{(1/2)^2}=40",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>#</mi><mo stretchy=\"false\" form=\"prefix\">{</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>i</mi><mo>,</mo><mi>j</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>:</mo><msub><mi>L</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><mo>≠</mo><mn>0</mn><mo stretchy=\"false\" form=\"postfix\">}</mo><mo>≤</mo><mfrac><mn>10</mn><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mi>/</mi><mn>2</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>2</mn></msup></mfrac><mo>=</mo><mn>40</mn></mrow><annotation encoding=\"application/x-tex\">\\#\\{(i,j):L_{ij}\\ne0\\}\\le\\frac{10}{(1/2)^2}=40</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    530.0,
    550.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "誤差を40マスに閉じ込める"
    ],
    [
     60,
     120,
     "全部を二倍する？"
    ],
    [
     120,
     180,
     "半歩の目盛り"
    ],
    [
     180,
     240,
     "二乗の予算"
    ],
    [
     240,
     300,
     "一枚の最低料金"
    ],
    [
     300,
     360,
     "四十枚の券"
    ],
    [
     360,
     420,
     "マスから列へ"
    ],
    [
     420,
     480,
     "九百九十本を選ぶ"
    ],
    [
     480,
     530,
     "右の列を丸ごと二倍"
    ],
    [
     530,
     550,
     "そのままにできる列"
    ],
    [
     550,
     580,
     "最後の問題　札がない列"
    ],
    [
     580,
     600,
     "二つの整数の表"
    ]
   ],
   "kind": "教材の証明",
   "why": "この刻みを b＝1 に固定してみます。小さなずれを100万マスに少しずつ分けることはできるでしょうか？",
   "back": "一番小さい非零のずれでも 1/2。二乗予算10なら40マスまでです。分母を消すために2倍する列も40本で済みます。この条件が次の講の改善に効きます。",
   "quote": "half",
   "videoTitle": "誤差を40マスに閉じ込める"
  },
  {
   "i": 32,
   "e": "E32",
   "c": "C05",
   "j": 5,
   "offset": 4200,
   "t": "1000次の単位行列の近似に、独立な列が最低990本必要な理由",
   "ask": "選んだXとZに同じ列の2倍操作をした整数表を U、V とする。行列式は同じ余りになる？",
   "example": "成分の差はすべて2⁹⁹の倍数。変更列の誤差の長さを0で40本まで補う。二乗和が10以下なので長さの和は√(40×10)＝20以下。",
   "q": "I₁₀₀₀＝Z＋G＋L で、2Z は整数、G は 2⁹⁹ の倍数、L の二乗和は10以下です。階数990の Z を実際に作ってください。",
   "a": "対角の先頭990個だけを1にした Z と G＝0 を取る。Lは残り10個の1だけ。予算を使い切り、下限と一致する。",
   "old": [
    35,
    34,
    7
   ],
   "ref": "sharp",
   "head": "下限990と、990で作れる例をそろえる",
   "df": "第31講の U と V は成分ごとに 2⁹⁹ を法として合同です。行列式は整数係数の多項式なので、積と和を取っても合同が保たれます。",
   "proof": "印のある元の誤差列の長さを tⱼ とし、40個になるまで0を補います。Σtⱼ²≦10 かつ (tⱼ−1/2)²≧0 より Σtⱼ≦10＋40/4＝20。無印の列の長さは1以下、印のある列は 2(1＋tⱼ) 以下です。補った分は因子2なので積を減らしません。¶40因子の平均は 2＋2×20/40＝3 以下。相加相乗平均と第27講より行列式の絶対値は 3⁴⁰ 以下です。積が平均の40乗以下になるのは、和を固定した非負の40数の積が最大になるとき、異なる2数があればその2数を平均で置き換えて積を増やせるからです。最大は閉じた有界な範囲で存在し、全てを等しくすれば正です。det U は非零で法より小さいので det V も非零。D は可逆だから Z の階数は990以上です。¶逆に Z＝diag(I₉₉₀,0₁₀)、G＝0、L＝I−Z で誤差の二乗和は10。すべての条件を満たすので最小値は990です。",
   "ex": "G の刻みを 2⁸⁰ に変えても結論は保たれますか。",
   "answer": "はい。3⁴⁰＜4⁴⁰＝2⁸⁰ なので厳密な不等号が残ります。達成例でも G＝0 が使えます。",
   "tex": "0<\\lvert\\det U\\rvert\\le3^{40}<2^{80}<2^{99}\\\\\\det V\\equiv\\det U\\pmod{2^{99}}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mn>0</mn><mo>&lt;</mo><mo stretchy=\"false\" form=\"prefix\">|</mo><mo>det</mo><mi>U</mi><mo stretchy=\"false\" form=\"postfix\">|</mo><mo>≤</mo><msup><mn>3</mn><mn>40</mn></msup><mo>&lt;</mo><msup><mn>2</mn><mn>80</mn></msup><mo>&lt;</mo><msup><mn>2</mn><mn>99</mn></msup></mrow><annotation encoding=\"application/x-tex\">0&lt;\\lvert\\det U\\rvert\\le3^{40}&lt;2^{80}&lt;2^{99}</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>det</mo><mi>V</mi><mo>≡</mo><mo>det</mo><mi>U</mi><mrow><mspace width=\"0.222em\"></mspace><mo stretchy=\"false\" form=\"prefix\">(</mo><mo>mod</mo><mspace width=\"0.222em\"></mspace><msup><mn>2</mn><mn>99</mn></msup><mo stretchy=\"false\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\det V\\equiv\\det U\\pmod{2^{99}}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    340.0,
    380.0,
    400.0,
    460.0,
    510.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "990本が最小だと決める"
    ],
    [
     60,
     120,
     "二つの整数の表"
    ],
    [
     120,
     180,
     "四歩で一周"
    ],
    [
     180,
     240,
     "行列式の余り"
    ],
    [
     240,
     300,
     "箱の体積と列の長さ"
    ],
    [
     300,
     340,
     "四十個の箱"
    ],
    [
     340,
     380,
     "半分からの差を二乗する"
    ],
    [
     380,
     400,
     "長さの合計と平均"
    ],
    [
     400,
     460,
     "長方形の面積と積の上限"
    ],
    [
     460,
     510,
     "一周に届かない"
    ],
    [
     510,
     540,
     "最後の問題　実際に作れる？"
    ],
    [
     540,
     580,
     "千本から十個を移す"
    ],
    [
     580,
     600,
     "二つの証拠がそろった"
    ]
   ],
   "kind": "教材の証明",
   "why": "G の各マスが 2 の大きなべきの倍数なら、行列式の余りも守られますか？　ここで961から先へ進みます。",
   "back": "同じ列を2倍した U と V は法 2⁹⁹ で一致し、行列式も一致します。det U は非零で絶対値が法より小さいので det V も非零。990本の実例も作れます。990はこの講の設定に限った最小値です。",
   "quote": "grid",
   "videoTitle": "990本が最小だと決める"
  },
  {
   "i": 33,
   "e": "E33",
   "c": "C06",
   "j": 6,
   "offset": 0,
   "t": "三つの切断で条件を満たすのは、同じ材料？",
   "ask": "ABだけ、BCだけ、CAだけにひもがある3枚の図を用意。Aを別室に移すとどのひもが部屋をまたぐ？",
   "example": "AならABとCA。BならABとBC。CならBCとCA。どの人を選んでも、条件に合う図は見つかる。",
   "q": "三つの境界に別々の項が役立つとき、第13講と同じように条件をかけてよい？",
   "a": "同じ項についての三つの条件だと確かめるまでは、かけられない。",
   "old": [
    36,
    18,
    30
   ],
   "ref": "sum",
   "head": "切断ごとに別の項を選んでいないか",
   "df": "切断 c と材料の項 j について、R(c,j) を「第 j 項の辺が切断 c を横切る」と読みます。存在を表す記号 ∃ の位置が鍵です。",
   "proof": "AB だけ、BC だけ、CA だけの3枚を考えます。誰を一人にしても、その人に触れる2枚では辺が横切ります。一方、1枚を先に決めると、辺に触れない人を一人にしたとき失敗します。第13講のように同じ材料に課した三条件を掛ける根拠が失われます。",
   "ex": "AB と BC の2枚だけでも同じ反例になりますか。",
   "answer": "なります。A には AB、C には BC、B には両方が使えますが、1枚で3人をカバーできません。",
   "tex": "\\forall c\\ \\exists j\\ R(c,j)\\quad\\not\\Rightarrow\\quad\\exists j\\ \\forall c\\ R(c,j)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>∀</mo><mi>c</mi><mspace width=\"0.222em\"></mspace><mo>∃</mo><mi>j</mi><mspace width=\"0.222em\"></mspace><mi>R</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>c</mi><mo>,</mo><mi>j</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mspace width=\"1.0em\"></mspace><mo>⇏</mo><mspace width=\"1.0em\"></mspace><mo>∃</mo><mi>j</mi><mspace width=\"0.222em\"></mspace><mo>∀</mo><mi>c</mi><mspace width=\"0.222em\"></mspace><mi>R</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>c</mi><mo>,</mo><mi>j</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\forall c\\ \\exists j\\ R(c,j)\\quad\\not\\Rightarrow\\quad\\exists j\\ \\forall c\\ R(c,j)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    220.0,
    270.0,
    300.0,
    360.0,
    400.0,
    460.0,
    480.0,
    520.0,
    570.0
   ],
   "sc": [
    [
     0,
     60,
     "三つの図に同じ線はある？"
    ],
    [
     60,
     120,
     "ひもが境界をまたぐと勝ち"
    ],
    [
     120,
     180,
     "Aだけを右に移す"
    ],
    [
     180,
     220,
     "Bだけを右に移す"
    ],
    [
     220,
     270,
     "Cだけを右に移す"
    ],
    [
     270,
     300,
     "人を先に決めて、横に読む"
    ],
    [
     300,
     360,
     "カードを先に決めて、縦に読む"
    ],
    [
     360,
     400,
     "一本のひもで足りない理由"
    ],
    [
     400,
     460,
     "二本のひもで四枚目を作る"
    ],
    [
     460,
     480,
     "カードと式の項"
    ],
    [
     480,
     520,
     "最後の問題　三つの条件をかけていい？"
    ],
    [
     520,
     570,
     "同じ三角形で確かめる"
    ],
    [
     570,
     600,
     "人が先か、カードが先か"
    ]
   ],
   "kind": "導出",
   "why": "論文は、足し合わせる材料のうち少なくとも一組にこの費用が要ると言います。三方向で別々の組が勝つだけでは困るのはなぜでしょう？",
   "back": "「どの切断にも勝者がいる」だけでは「どの切断でも勝つ一組がある」とは言えません。同じ材料の費用を下から押さえるには、切断ごとの勝者を取り違えない方法が要ります。",
   "quote": "tri",
   "videoTitle": "三つの図に同じ線はある？"
  },
  {
   "i": 34,
   "e": "E34",
   "c": "C06",
   "j": 6,
   "offset": 600,
   "t": "表を重ねて足す和と、別々に残す直和を比べる",
   "ask": "1と−1を重ねたら消える。両方の記録を残しておく方法は？",
   "example": "左上に1、右下に−1、残りに0を書く。別々の区画に置いた表を直和と呼ぶ。重ねた和の階数は0、直和は2。",
   "q": "1と1の場合、1マスで足すと階数はいくつ？　直和なら？",
   "a": "1マスの2は階数1。別々に置いた二つの1は階数2。",
   "old": [
    37
   ],
   "ref": "direct",
   "head": "普通の和は直和への制限で作れる",
   "df": "直和では各人の空間を別々の区画に分け、項ごとに自分の区画だけを使います。普通の和は同じ大きさの配列の同じ場所に足します。",
   "proof": "各人の空間で (u,v) を u＋v に写します。直和の第1項はそのまま共通の空間へ、第2項も同じ場所へ移るので、線形性により出力は和です。例の直和の階数は2、通常の和は0。ゼロへのどの線形写像でも失った情報は戻りません。",
   "ex": "2次の単位行列を2枚用意したとき、直和と普通の和の階数は？",
   "answer": "直和は I₄ で階数4、和は 2I₂ で階数2です。実数または複素数上で考えています。",
   "tex": "[1]\\oplus[-1]=\\begin{pmatrix}1&0\\\\0&-1\\end{pmatrix}\\\\[1]+[-1]=[0]",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow><mo>⊕</mo><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><mi>−</mi><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mtable><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mn>1</mn></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mn>0</mn></mtd></mtr><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mn>0</mn></mtd><mtd columnalign=\"center\" style=\"text-align: center\"><mi>−</mi><mn>1</mn></mtd></mtr></mtable><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">[1]\\oplus[-1]=\\begin{pmatrix}1&amp;0\\\\0&amp;-1\\end{pmatrix}</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow><mo>+</mo><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><mi>−</mi><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow><mo>=</mo><mrow><mo stretchy=\"true\" form=\"prefix\">[</mo><mn>0</mn><mo stretchy=\"true\" form=\"postfix\">]</mo></mrow></mrow><annotation encoding=\"application/x-tex\">[1]+[-1]=[0]</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    200.0,
    250.0,
    300.0,
    360.0,
    380.0,
    420.0,
    480.0,
    520.0,
    570.0
   ],
   "sc": [
    [
     0,
     60,
     "同じマスに置く？　別の紙に置く？"
    ],
    [
     60,
     120,
     "二つの試合が同じゼロ点"
    ],
    [
     120,
     180,
     "色の目印で四マスを埋める"
    ],
    [
     180,
     200,
     "二枚を別々に残す直和"
    ],
    [
     200,
     250,
     "ボタンで表を読む"
    ],
    [
     250,
     300,
     "独立な動きと階数"
    ],
    [
     300,
     360,
     "行の係と列の係"
    ],
    [
     360,
     380,
     "列から先にまとめる"
    ],
    [
     380,
     420,
     "合計から元の記録を当てられる？"
    ],
    [
     420,
     480,
     "二つの一を横に並べる"
    ],
    [
     480,
     520,
     "最後の問題　星に二回当てたら？"
    ],
    [
     520,
     570,
     "二歩と二種類の違い"
    ],
    [
     570,
     600,
     "二つの試合を振り返る"
    ]
   ],
   "kind": "定義",
   "why": "いつもの ＋ に丸が付いています。論文はどうして、わざわざ違う足し算を用意したのでしょう？",
   "back": "⊕ なら二つを別の区画に入れるので、1 と −1 が両方残ります。あとで各区画を共通の場所に写すと普通の和になります。和を作る前の材料を調べられるのが利点です。",
   "quote": "plus",
   "videoTitle": "同じマスに置く？　別の紙に置く？"
  },
  {
   "i": 35,
   "e": "E35",
   "c": "C06",
   "j": 6,
   "offset": 1200,
   "t": "独立な二つの番号を組にすると何通り？",
   "ask": "赤い番号が2種類、青い番号が3種類。一緒に使うと何種類？",
   "example": "同時に持つ札を順序対で書き、2行3列の6マスに並べる。隣に別の売り場を作ってどちらかだけ選ぶ場合は5種類。",
   "q": "4種類を2回、別々に選ぶと？　どちらの回かを示して一方だけ選ぶと？",
   "a": "同時に持つなら16種類、回を区別した直和なら8種類。",
   "old": [
    28,
    37,
    12
   ],
   "ref": "product",
   "head": "独立な二つの番号を一つの組として読む",
   "df": "テンソル積は両方の表の成分を一つずつ取り、積を新しい成分にする操作です。各人が持つ二つの番号を順序対にまとめます。",
   "proof": "添字 i が r 通り、j が s 通りあります。積に現れる項は、全員が同じ (i,j) を持つものが一度ずつです。番号を (i−1)s＋j に取り直せば1から rs までがそろいます。r＝2、s＝3 なら積は6種類。直和ならどちらか一方を選び5種類です。",
   "ex": "2種類を3回独立に共有する場合と、3回のうち1回だけを選ぶ直和では？",
   "answer": "積は 2³＝8種類。直和はどの回かとその回の番号で 3×2＝6種類です。",
   "tex": "D_3(r)\\otimes D_3(s)\\cong D_3(rs)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>D</mi><mn>3</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>r</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>⊗</mo><msub><mi>D</mi><mn>3</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>s</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>≅</mo><msub><mi>D</mi><mn>3</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>r</mi><mi>s</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">D_3(r)\\otimes D_3(s)\\cong D_3(rs)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    80.0,
    100.0,
    120.0,
    190.0,
    250.0,
    300.0,
    350.0,
    400.0,
    440.0,
    480.0,
    520.0,
    550.0,
    580.0
   ],
   "sc": [
    [
     0,
     80,
     "独立な札を一緒に使う"
    ],
    [
     80,
     100,
     "写真は何枚いる？"
    ],
    [
     100,
     120,
     "赤、青の順で書く順序対"
    ],
    [
     120,
     190,
     "二行三列の台紙を作る"
    ],
    [
     190,
     250,
     "六枚で足りる理由"
    ],
    [
     250,
     300,
     "一品だけ選ぶ売り場"
    ],
    [
     300,
     350,
     "テンソル積と三人の注文"
    ],
    [
     350,
     400,
     "赤と青の検査結果をかける"
    ],
    [
     400,
     440,
     "同じ人の札を組にする"
    ],
    [
     440,
     480,
     "二つの調べ方が一致する理由"
    ],
    [
     480,
     520,
     "最後の問題　四種類のスタンプ"
    ],
    [
     520,
     550,
     "二回とも押す場合"
    ],
    [
     550,
     580,
     "片方だけ押す場合"
    ],
    [
     580,
     600,
     "何を残すかで決まる"
    ]
   ],
   "kind": "定義",
   "why": "X の肩の n に、見慣れない丸い掛け算が付いています。二つを一緒に使うとき、番号まで掛け算するのでしょうか？",
   "back": "組 (赤の番号,青の番号) を一つの新しい番号として扱います。2種類と3種類なら6種類。同じ表を n 組独立に使うことを、原稿では Xⁿ と短く書きます。",
   "quote": "pow",
   "videoTitle": "独立な札を一緒に使う"
  },
  {
   "i": 36,
   "e": "E36",
   "c": "C06",
   "j": 6,
   "offset": 1800,
   "t": "番号を共有する人の広がりを半周長で測る",
   "ask": "一辺1の正三角形。2人の間だけに輪ゴムをかけたときと、3人を囲んだときの長さは？",
   "example": "線分の往復は2、三角形の周りは3。周りの半分を広がりとし、1点なら0、2点なら距離、3点ならここでは1.5とする。",
   "q": "一辺1の正三角形で、8種類を2人で共有するときと3人で共有するときの重みは？",
   "a": "3と4.5。3人目を加えたときの差は1.5。",
   "old": [
    29,
    38,
    41,
    42,
    43,
    44
   ],
   "ref": "weight",
   "head": "共有する人の配置から重みを決める",
   "df": "点の集合 I を含む最小の凸集合を凸包といいます。その周長の半分が Δ(I)。1点では0、線分では往復の半分なので長さです。",
   "proof": "単位正三角形なら、2人の Δ は1、3人の Δ は3/2。8種類は3ビットなので重みはそれぞれ3と4.5です。2人から3人に増やした差は寄り道の増分 (1＋1−1) の半分に3を掛けた1.5です。これは目標につける値で、有限回の最小費用とは区別します。",
   "ex": "辺が3、4、5の三角形で、長さ5の辺の2人から3人へ4種類の共有を広げると、重みはどれだけ増えますか。",
   "answer": "半周長は6。2ビットなので (6−5)×2＝2 増えます。",
   "tex": "w(D_I(d))=\\Delta(I)\\log_2d",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>D</mi><mi>I</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>I</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><msub><mo>log</mo><mn>2</mn></msub><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">w(D_I(d))=\\Delta(I)\\log_2d</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    230.0,
    250.0,
    290.0,
    320.0,
    360.0,
    410.0,
    450.0,
    480.0,
    510.0,
    530.0,
    570.0
   ],
   "sc": [
    [
     0,
     60,
     "輪ゴムで広がりを測る"
    ],
    [
     60,
     120,
     "一辺が一の正三角形"
    ],
    [
     120,
     180,
     "行きと帰りを指でたどる"
    ],
    [
     180,
     230,
     "そらを通る道に替える"
    ],
    [
     230,
     250,
     "長くなったのはどこ？"
    ],
    [
     250,
     290,
     "往復の半分は二人の距離"
    ],
    [
     290,
     320,
     "三本の棒を半分ずつに分ける"
    ],
    [
     320,
     360,
     "一点と一直線の場合"
    ],
    [
     360,
     410,
     "ランプで合図を作る"
    ],
    [
     410,
     450,
     "広がりにビット数をかける"
    ],
    [
     450,
     480,
     "目標の重みと実際の費用"
    ],
    [
     480,
     510,
     "最後の問題　八種類の合図"
    ],
    [
     510,
     530,
     "ランプ三つで八種類"
    ],
    [
     530,
     570,
     "二人と三人の重み"
    ],
    [
     570,
     600,
     "差を二通りで確かめる"
    ]
   ],
   "kind": "定義",
   "why": "同じ番号を配るのに、誰が持つかで値段が変わります。三角形のような記号 Δ は、何を測っているのでしょう？",
   "back": "番号を持つ点を囲む凸包の周の半分です。線分はその長さ、一辺1の正三角形は 3/2。番号ごとにこの係数を情報量に掛け、独立な番号の分を足します。",
   "quote": "weight",
   "videoTitle": "輪ゴムで広がりを測る"
  },
  {
   "i": 37,
   "e": "E37",
   "c": "C06",
   "j": 6,
   "offset": 2400,
   "t": "情報の値段は、どんなときに足し算になる？",
   "ask": "形の違う表を比較したい。どんな操作をしたときに、値札がどう動いてほしい？",
   "example": "値を φ と書く。手元の変換で作れたものは元より高くならず、直和では足し算、テンソル積ではかけ算。ゼロは0で、何も共有しない非零の単純な表は1。",
   "q": "φ が2と8なら直和と積の φ はいくつ？",
   "a": "直和は10、積は16。対数を先に取って直和を足すと、別の値になる。",
   "old": [
    38,
    37
   ],
   "ref": "phi",
   "head": "足せる量が対数を取る前か後かを見分ける",
   "df": "配置 S を固定し Δ＝Δ(S)＞0 とします。非負の評価 φ は、制限で増えず、ゼロで0、非零の単純テンソルで1とします。単純テンソルとは各人のベクトル一つずつの積で表せるものです。直和と積には次の規則を要求します。",
   "proof": "H＝Δ log₂φ と置き、ゼロでは H＝−∞ とします。非零の積では対数法則から H が加法的です。直和では φ を足した後に対数を取ります。φ が2と8なら直和10、積16で、H はそれぞれ Δ log₂10 と 4Δ。普通の和には同じ等式を課していません。",
   "ex": "φ がどちらも4、Δ＝1.5 のとき、直和と積の H は？",
   "answer": "直和は 1.5 log₂8＝4.5、積は 1.5 log₂16＝6 です。",
   "tex": "\\varphi(U\\oplus V)=\\varphi(U)+\\varphi(V)\\\\\\varphi(U\\otimes V)=\\varphi(U)\\varphi(V)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo>⊕</mo><mi>V</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>V</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\varphi(U\\oplus V)=\\varphi(U)+\\varphi(V)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo>⊗</mo><mi>V</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>V</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\varphi(U\\otimes V)=\\varphi(U)\\varphi(V)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    160.0,
    180.0,
    240.0,
    300.0,
    350.0,
    370.0,
    410.0,
    440.0,
    470.0,
    520.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "値札の規則を決める"
    ],
    [
     60,
     120,
     "手元で作れる表の値札"
    ],
    [
     120,
     160,
     "ゼロの表と決まった一組"
    ],
    [
     160,
     180,
     "元に戻せるとき"
    ],
    [
     180,
     240,
     "一号店の直和"
    ],
    [
     240,
     300,
     "二号店のテンソル積"
    ],
    [
     300,
     350,
     "二倍を何回くり返した？"
    ],
    [
     350,
     370,
     "一とゼロを読み分ける"
    ],
    [
     370,
     410,
     "広がりと代金"
    ],
    [
     410,
     440,
     "積で代金が足せる理由"
    ],
    [
     440,
     470,
     "広がりが一点五のとき"
    ],
    [
     470,
     520,
     "直和で先に足すのはどっち？"
    ],
    [
     520,
     540,
     "最後の問題　二と八"
    ],
    [
     540,
     580,
     "十と十六を見比べる"
    ],
    [
     580,
     600,
     "値札の規則と次の問い"
    ]
   ],
   "kind": "定義",
   "why": "値札らしい文字が二つもあります。直和で足し算するのは、log の中と外のどちらでしょう？",
   "back": "別々の区画に置いた直和で足せるのは φ の方です。独立に組み合わせた積では φ が掛け算になるので、log を取った H は足し算になります。",
   "quote": "phi",
   "videoTitle": "値札の規則を決める"
  },
  {
   "i": 38,
   "e": "E38",
   "c": "C06",
   "j": 6,
   "offset": 3000,
   "t": "同じ8種類の番号でも、二人と三人でなぜ評価が変わる？",
   "ask": "正三角形の3人のうち2人だけが8種類を共有する。全員が共有するときと同じ値札になる？",
   "example": "全体の Δ は1.5。2人だけなら H＝3 なので φ＝4。3人全員なら H＝4.5 なので φ＝8。使わない人に1種類だけの札を持たせても H は変わらない。",
   "q": "1種類だけの札を1本余分に付けると、その札の重みはいくつ増える？",
   "a": "log₂ 1＝0 なので増分は0。存在定理を使う箇所に、この先も印を付ける。",
   "old": [
    38,
    29,
    13
   ],
   "ref": "exist",
   "head": "共有者が2人のときも全体の配置で φ を読む",
   "df": "原稿から使う存在定理は、複素数上で平面の有限配置を通じて整合する評価の族があり、共有番号の H が下式になるというものです。共有者以外には1次元の自明な因子を置きます。",
   "proof": "第1式と族の存在を原稿から借ります。第2式は H＝Δ(S) log₂φ へ代入して両辺を Δ(S)＞0 で割り、2の指数に戻した結果です。単位正三角形で共有者が2人なら 8 の 2/3 乗で4。3人なら8です。自明な因子を付けても H は変わりません。",
   "ex": "単位正三角形の2人だけが27種類を共有するとき、3人の空間での φ は？",
   "answer": "27 の 2/3 乗で9です。実際に 1.5 log₂9＝log₂27 となります。",
   "tex": "H(D_I(d))=\\Delta(I)\\log_2d\\\\\\varphi_S(D_I(d))=d^{\\Delta(I)/\\Delta(S)}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>H</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>D</mi><mi>I</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>I</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><msub><mo>log</mo><mn>2</mn></msub><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">H(D_I(d))=\\Delta(I)\\log_2d</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>φ</mi><mi>S</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>D</mi><mi>I</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msup><mi>d</mi><mrow><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>I</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>/</mi><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>S</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow></msup></mrow><annotation encoding=\"application/x-tex\">\\varphi_S(D_I(d))=d^{\\Delta(I)/\\Delta(S)}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    100.0,
    120.0,
    180.0,
    240.0,
    280.0,
    300.0,
    360.0,
    410.0,
    430.0,
    460.0,
    480.0,
    510.0,
    540.0,
    570.0
   ],
   "sc": [
    [
     0,
     60,
     "そんな値札は本当にある？"
    ],
    [
     60,
     100,
     "同時に守れない二つの注文"
    ],
    [
     100,
     120,
     "すべての表に値札を付けたい"
    ],
    [
     120,
     180,
     "存在定理を借りる"
    ],
    [
     180,
     240,
     "全体の輪と二人の輪"
    ],
    [
     240,
     280,
     "ランプ三つで八通り"
    ],
    [
     280,
     300,
     "二人が見る合図の重み"
    ],
    [
     300,
     360,
     "代金から値札へ戻る"
    ],
    [
     360,
     410,
     "三人で同じ光を見る"
    ],
    [
     410,
     430,
     "二つの値札を比べる"
    ],
    [
     430,
     460,
     "どの輪で割った？"
    ],
    [
     460,
     480,
     "そらの星の札"
    ],
    [
     480,
     510,
     "最後の問題　一種類の札"
    ],
    [
     510,
     540,
     "八通りの光と星を組にする"
    ],
    [
     540,
     570,
     "二人と三人で検算"
    ],
    [
     570,
     600,
     "定理と計算を分ける"
    ]
   ],
   "kind": "引用定理",
   "why": "参加しない人を一人付け足しただけで、肩の指数が変わるのはなぜ？　8種類の札で確かめましょう。",
   "back": "変わらないのは H。正三角形の二人だけが共有すると、指数は 1÷1.5＝2/3 なので φ は4。全員が共有すれば指数は1で8です。両方に使える評価の存在は論文の定理を使います。",
   "quote": "lift",
   "videoTitle": "そんな値札は本当にある？"
  },
  {
   "i": 39,
   "e": "E39",
   "c": "C06",
   "j": 6,
   "offset": 3600,
   "t": "情報の評価に最大値がなくても、上限を取れる？",
   "ask": "0.9、0.99、0.999と9を増やす数に、いちばん大きいものはある？",
   "example": "どの数にも9をもう一つ付けられる。それでも全部を上から押さえる数で最小のものは1。これを上限という。",
   "q": "どの H で測っても12以下なら、上限 P について何が言える？",
   "a": "P も12以下。ぴったり12の値を出す H があるとは限らない。",
   "old": [
    38,
    39
   ],
   "ref": "sup",
   "head": "全ての評価に共通する上限を取る",
   "df": "上限とは全ての値以上の数のうち最小のものです。原稿で許される全ての評価の族について、同じ配置と同じテンソル T で H を計算します。",
   "proof": "例えば 1−10⁻ᵏ を正整数 k で動かすと、1は上界で、1より小さい数は十分大きい k で追い越されます。従って上限は1ですが最大値はありません。一方、共有番号の積 Y では第38講と積の規則により全ての H が同じ重みを与えます。族が空でないので上限もその重みです。",
   "ex": "ある H で H(T)＝7、全ての H で H(T)≦9 なら何が言えますか。",
   "answer": "7≦𝒫(T)≦9 です。9にいくらでも近づけることまでは与えられていないので、上限9とは断定できません。",
   "tex": "\\mathcal P(T)=\\sup_H H(T)\\\\\\mathcal P(Y)=w(Y)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>T</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msub><mo>sup</mo><mi>H</mi></msub><mi>H</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>T</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\mathcal P(T)=\\sup_H H(T)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\mathcal P(Y)=w(Y)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    170.0,
    190.0,
    240.0,
    280.0,
    310.0,
    330.0,
    360.0,
    400.0,
    420.0,
    450.0,
    490.0,
    520.0,
    550.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "いちばん厳しい値段"
    ],
    [
     60,
     120,
     "一枚の板で小数を比べる"
    ],
    [
     120,
     170,
     "残った白い所をまた十等分"
    ],
    [
     170,
     190,
     "いちばん大きいカードはある？"
    ],
    [
     190,
     240,
     "棒とふたの遊び"
    ],
    [
     240,
     280,
     "ふたを一より下げる"
    ],
    [
     280,
     310,
     "どんなすき間よりも小さく"
    ],
    [
     310,
     330,
     "上限という名前"
    ],
    [
     330,
     360,
     "二と五と七ならどうなる？"
    ],
    [
     360,
     400,
     "同じ表をいろいろな付け方で測る"
    ],
    [
     400,
     420,
     "代金の上限をピーと書く"
    ],
    [
     420,
     450,
     "キャンプ場の二つの合図"
    ],
    [
     450,
     490,
     "共有札の積の代金と上限"
    ],
    [
     490,
     520,
     "最後の問題　十二以下から分かること"
    ],
    [
     520,
     550,
     "七点五で確かめる"
    ],
    [
     550,
     580,
     "十一を足したカード"
    ],
    [
     580,
     600,
     "最大値と上限のおさらい"
    ]
   ],
   "kind": "定義",
   "why": "「一つずつ上限を取る」とは、いつでも一番高い値を付ける人が見つかるということでしょうか？",
   "back": "対象を一つ固定し、許された全ての H の値を上から押さえる最小の数を取ります。それが 𝒫 です。実際にその値を付ける H が見つからなくても、共通の上限は使えます。",
   "quote": "sup",
   "videoTitle": "いちばん厳しい値段"
  },
  {
   "i": 40,
   "e": "E40",
   "c": "C06",
   "j": 6,
   "offset": 4200,
   "t": "材料を足した表から、最大費用の下限を求める",
   "ask": "何組もの表を重ねたものだけが手元にある。材料の中でいちばん高い組の費用を推理できる？",
   "example": "m 組の直和から和を作る。各組の費用が高くても C なら、元の値 φ は1組あたり 2^(C/Δ) 以下。直和の値はその m 倍以下。",
   "q": "8組、Δ＝1.5、P が16以上。最も高い組はいくら以上？",
   "a": "上乗せは1.5×3＝4.5。したがって C は11.5以上。",
   "old": [
    39,
    37,
    38
   ],
   "ref": "sum",
   "head": "和の評価から一番高い材料を押さえる",
   "df": "m≧1 組の辺の積を別々に制限して T₁,…,Tₘ を得ます。Z はその普通の和、C は元の m 組の費用の最大値です。配置の半周長 Δ は正とします。",
   "proof": "第34講から和は直和の制限です。φ の単調性と直和の加法性が最初の不等式。各材料の重みは C 以下なので、第38講から各 φ は 2 の C/Δ 乗以下です。対数を取り Δ を掛けます。どの族にも同じ右辺が使えるので上限を取れます。Z＝0 でも成立します。",
   "ex": "Δ＝1.5、m＝4 で全ての組の費用が7以下なら、𝒫(Z)＝11 は可能ですか。",
   "answer": "上限は 7＋1.5×2＝10。11には届きません。11を実現するには少なくとも1組の費用が8以上必要です。",
   "tex": "\\varphi(Z)\\le\\sum_{j=1}^{m}\\varphi(T_j)\\le m\\,2^{C/\\Delta}\\\\\\mathcal P(Z)\\le C+\\Delta\\log_2m",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>≤</mo><msubsup><mo>∑</mo><mrow><mi>j</mi><mo>=</mo><mn>1</mn></mrow><mi>m</mi></msubsup><mi>φ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>T</mi><mi>j</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>≤</mo><mi>m</mi><mspace width=\"0.167em\"></mspace><msup><mn>2</mn><mrow><mi>C</mi><mi>/</mi><mi>Δ</mi></mrow></msup></mrow><annotation encoding=\"application/x-tex\">\\varphi(Z)\\le\\sum_{j=1}^{m}\\varphi(T_j)\\le m\\,2^{C/\\Delta}</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>≤</mo><mi>C</mi><mo>+</mo><mi>Δ</mi><msub><mo>log</mo><mn>2</mn></msub><mi>m</mi></mrow><annotation encoding=\"application/x-tex\">\\mathcal P(Z)\\le C+\\Delta\\log_2m</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    80.0,
    120.0,
    180.0,
    220.0,
    240.0,
    280.0,
    300.0,
    350.0,
    360.0,
    390.0,
    420.0,
    450.0,
    480.0,
    510.0,
    540.0,
    580.0
   ],
   "sc": [
    [
     0,
     60,
     "合計から高い一つを探す"
    ],
    [
     60,
     80,
     "分け方が違っても言えること"
    ],
    [
     80,
     120,
     "見えるのは和の表だけ"
    ],
    [
     120,
     180,
     "直和から和を作る"
    ],
    [
     180,
     220,
     "足すのは値札と代金のどっち？"
    ],
    [
     220,
     240,
     "広がりが一のとき"
    ],
    [
     240,
     280,
     "三組の値札を押さえる"
    ],
    [
     280,
     300,
     "組の数をエムと書く"
    ],
    [
     300,
     350,
     "一組の費用から値札へ"
    ],
    [
     350,
     360,
     "和の値札を押さえる"
    ],
    [
     360,
     390,
     "二倍の回数を足す"
    ],
    [
     390,
     420,
     "和の代金と上限"
    ],
    [
     420,
     450,
     "上乗せ分を引く"
    ],
    [
     450,
     480,
     "二組で練習"
    ],
    [
     480,
     510,
     "最後の問題　八組なら？"
    ],
    [
     510,
     540,
     "上乗せ分を計算する"
    ],
    [
     540,
     580,
     "十一点五以上の意味"
    ],
    [
     580,
     600,
     "袋と表を見比べる"
    ]
   ],
   "kind": "導出",
   "why": "材料が m 組あると、この分だけ上乗せが許されます。なぜ m 倍する代わりに log m が出てくるのでしょう？",
   "back": "直和の φ は最大の φ の m 倍以下。普通の和へ写すと値は増えません。log を取ると掛けた m が足し算に変わり、最後に Δ(S) を掛けた分が引用の項です。",
   "quote": "sum",
   "videoTitle": "合計から高い一つを探す"
  },
  {
   "i": 41,
   "e": "E41",
   "c": "C07",
   "j": 7,
   "offset": 0,
   "t": "三方向の階数の相乗平均で情報を測れる？",
   "ask": "3方向の階数が8、8、1。いつもの平均だと17/3。かけ算が得意な別の平均を作れない？",
   "example": "3数をかけると64。体積64の立方体の一辺は4。この一辺が三つの数の相乗平均になる。",
   "q": "(2,4,8) の相乗平均は？",
   "a": "積が64なので4。同じ相乗平均から元の3数は一通りには決まらない。",
   "old": [
    45,
    38,
    13
   ],
   "ref": "candidate",
   "head": "三つの階数の相乗平均を候補にする",
   "df": "A、B、C を一人側にした平坦化の階数を、人名の添字を付けて区別します。相乗平均は三つの値の積の非負の立方根です。",
   "proof": "積は順序を入れ替えても同じなので、人の名前に依存しません。AB だけが8種類を共有すると階数は (8,8,1)。その積は64なので ψ＝4。全員一致の (8,8,8) なら8です。ここまでは第38講の計算に合います。",
   "ex": "2人だけが d 種類を共有する場合、常に第38講の φ と一致しますか。",
   "answer": "この正三角形の例では (d×d×1) の立方根が d の 2/3 乗になり一致します。一般の表でも一致するかは別に調べます。",
   "tex": "\\psi(T)=(r_A r_B r_C)^{1/3}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>ψ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>T</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>r</mi><mi>A</mi></msub><msub><mi>r</mi><mi>B</mi></msub><msub><mi>r</mi><mi>C</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mn>1</mn><mi>/</mi><mn>3</mn></mrow></msup></mrow><annotation encoding=\"application/x-tex\">\\psi(T)=(r_A r_B r_C)^{1/3}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    20.0,
    50.0,
    90.0,
    120.0,
    150.0,
    190.0,
    240.0,
    290.0,
    330.0,
    360.0,
    380.0,
    400.0,
    430.0,
    480.0,
    520.0,
    540.0,
    560.0
   ],
   "sc": [
    [
     0,
     20,
     "三つのものさしを一つにする"
    ],
    [
     20,
     50,
     "三人の番号を表にする"
    ],
    [
     50,
     90,
     "三方向の階数"
    ],
    [
     90,
     120,
     "いつもの平均"
    ],
    [
     120,
     150,
     "板の体積を数える"
    ],
    [
     150,
     190,
     "十字に切って四枚に"
    ],
    [
     190,
     240,
     "四段の立方体を作る"
    ],
    [
     240,
     290,
     "二つの平均を比べる"
    ],
    [
     290,
     330,
     "三乗と立方根"
    ],
    [
     330,
     360,
     "同じ体積になる辺は何通り？"
    ],
    [
     360,
     380,
     "体積が十の立方体"
    ],
    [
     380,
     400,
     "値札の候補を作る"
    ],
    [
     400,
     430,
     "順番を替えても同じ理由"
    ],
    [
     430,
     480,
     "三つの長さを二倍にする"
    ],
    [
     480,
     520,
     "最後の問題　二、四、八"
    ],
    [
     520,
     540,
     "体積から一辺へ"
    ],
    [
     540,
     560,
     "塔を二つに切って確かめる"
    ],
    [
     560,
     600,
     "元の形は分かる？"
    ]
   ],
   "kind": "教材の反例",
   "why": "共有する人数によって値札が変わるなら、三方向の階数から自分で作れないかな。まず、この式に合う候補を探します。",
   "back": "三つの階数の積の立方根なら (8,8,1) で4、(8,8,8) で8。Δ(S) log₂ をかけると、どちらも引用の H に一致します。二例の一致だけでは、ほかの表にも使えるとは言えません。",
   "quote": "H",
   "videoTitle": "三つのものさしを一つにする"
  },
  {
   "i": 42,
   "e": "E42",
   "c": "C07",
   "j": 7,
   "offset": 600,
   "t": "二つの表を組み合わせると、なぜ階数は掛け算になる？",
   "ask": "値札の候補は、どの規則まで守れるだろう？",
   "example": "各方向に開いてから手元の変換をかけても、階数は増えない。二つの表を組にしたときは、独立な列をペアにする。",
   "q": "ψ が4の表と2の表を、独立に同時に使うと？",
   "a": "積の ψ は8。次は直和でも規則を守れるか試す。",
   "old": [
    45,
    24,
    30
   ],
   "ref": "candidate",
   "head": "平坦化の階数が積で掛け算になる理由",
   "df": "三つの階数の積の立方根を ψ とします。行列のクロネッカー積は、第1行列の各成分を、その成分倍した第2行列で置き換えます。テンソル積を同じ切断で開くと、行と列の並べ替えを除いてこの形です。",
   "proof": "可逆な行・列操作で各行列を、階数個の対角の1と残りの0に直します。操作の積も、各逆操作の積で戻せます。1の位置どうしの組だけが独立な列を与えるので階数は積です。三方向で掛け合わせて立方根を取れば第2式。制限による単調性も第12講から従います。",
   "ex": "階数の組が (2,2,1) と (1,3,3) のとき積の階数の組と ψ は？",
   "answer": "各位置で掛けると (2,6,3)。その積36の立方根が ψ です。",
   "tex": "\\operatorname{rank}(M\\otimes N)=\\operatorname{rank}M\\operatorname{rank}N\\\\\\psi(T\\otimes U)=\\psi(T)\\psi(U)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>rank</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>M</mi><mo>⊗</mo><mi>N</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mo>rank</mo><mi>M</mi><mo>rank</mo><mi>N</mi></mrow><annotation encoding=\"application/x-tex\">\\operatorname{rank}(M\\otimes N)=\\operatorname{rank}M\\operatorname{rank}N</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>ψ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>T</mi><mo>⊗</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>ψ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>T</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>ψ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\psi(T\\otimes U)=\\psi(T)\\psi(U)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    50.0,
    90.0,
    120.0,
    180.0,
    220.0,
    240.0,
    270.0,
    310.0,
    350.0,
    370.0,
    390.0,
    420.0,
    450.0,
    480.0,
    510.0,
    540.0,
    570.0
   ],
   "sc": [
    [
     0,
     50,
     "候補のよいところを探す"
    ],
    [
     50,
     90,
     "表でもかけ算になる？"
    ],
    [
     90,
     120,
     "値札の二つの規則"
    ],
    [
     120,
     180,
     "独立な列を数える"
    ],
    [
     180,
     220,
     "列を写す、行を足す"
    ],
    [
     220,
     240,
     "材料が増えない理由"
    ],
    [
     240,
     270,
     "三方向で確かめる"
    ],
    [
     270,
     310,
     "行も列も組にする"
    ],
    [
     310,
     350,
     "戻せる操作で整える"
    ],
    [
     350,
     370,
     "斜めに一を並べる"
    ],
    [
     370,
     390,
     "組の表では束を動かす"
    ],
    [
     390,
     420,
     "階数が二と三の表"
    ],
    [
     420,
     450,
     "六本の独立を確かめる"
    ],
    [
     450,
     480,
     "三方向の積を並べ直す"
    ],
    [
     480,
     510,
     "最後の問題　四と二なら？"
    ],
    [
     510,
     540,
     "六つの数を組にする"
    ],
    [
     540,
     570,
     "三乗で答えを確かめる"
    ],
    [
     570,
     600,
     "二つの規則と次の検査"
    ]
   ],
   "kind": "教材の反例",
   "why": "「テンソル積では掛け算になる」。前の講で考えた値札は、この試験を通るでしょうか？",
   "back": "同じ方向に表を開くと、積の独立な方向は二つの独立な方向の組で数えられます。各階数が掛け算になるので、その相乗平均も掛け算になります。",
   "quote": "mult",
   "videoTitle": "候補のよいところを探す"
  },
  {
   "i": 43,
   "e": "E43",
   "c": "C07",
   "j": 7,
   "offset": 1200,
   "t": "階数の相乗平均が直和で足し算にならない例",
   "ask": "ABが8種類を共有する表と、BCが8種類を共有する表。どちらも値札は4。直和の値は8になる？",
   "example": "階数の組は (8,8,1) と (1,8,8)。直和で位置ごとに足すと (9,16,9)。積は1296になる。",
   "q": "積の規則を満たすだけで、相乗平均の候補 ψ を第40講の和の評価に使えますか。",
   "a": "使えない。その証明には直和で値札を足せるという規則が必要だった。",
   "old": [
    45,
    37
   ],
   "ref": "candidate",
   "head": "直和で相乗平均が壊れる反例を作る",
   "df": "AB だけで8種類を共有する表 U と、BC だけで8種類を共有する表 V を取ります。直和を開くと、未使用の零列を除いてブロック対角行列です。",
   "proof": "階数は (8,8,1) と (1,8,8)。直和では別の区画にある独立列の本数が足され、(9,16,9) になります。各項の ψ は4ですが、直和の ψ は8を超えます。第40講の証明には直和の加法性が必要です。ここで棄却できるのは ψ という一つの候補です。",
   "ex": "8種類を2種類にしても同じ失敗が起きますか。",
   "answer": "直和の階数は (3,4,3) で立方は36。一方、二つの値の和の立方は 2³×4＝32。やはり一致しません。",
   "tex": "\\psi(U\\oplus V)^3=9\\cdot16\\cdot9=1296\\\\(\\psi(U)+\\psi(V))^3=8^3=512",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>ψ</mi><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo>⊕</mo><mi>V</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>3</mn></msup><mo>=</mo><mn>9</mn><mo>⋅</mo><mn>16</mn><mo>⋅</mo><mn>9</mn><mo>=</mo><mn>1296</mn></mrow><annotation encoding=\"application/x-tex\">\\psi(U\\oplus V)^3=9\\cdot16\\cdot9=1296</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>ψ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mi>ψ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>V</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>3</mn></msup><mo>=</mo><msup><mn>8</mn><mn>3</mn></msup><mo>=</mo><mn>512</mn></mrow><annotation encoding=\"application/x-tex\">(\\psi(U)+\\psi(V))^3=8^3=512</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    30.0,
    60.0,
    120.0,
    160.0,
    190.0,
    210.0,
    240.0,
    290.0,
    310.0,
    350.0,
    380.0,
    410.0,
    440.0,
    470.0,
    490.0,
    520.0,
    550.0
   ],
   "sc": [
    [
     0,
     30,
     "一つの失敗で候補が消える"
    ],
    [
     30,
     60,
     "直和の約束"
    ],
    [
     60,
     120,
     "赤の表を開く"
    ],
    [
     120,
     160,
     "青の表を開く"
    ],
    [
     160,
     190,
     "色の混ざった札"
    ],
    [
     190,
     210,
     "直和を左右に分ける"
    ],
    [
     210,
     240,
     "二番までの小さな例"
    ],
    [
     240,
     290,
     "三方向の階数を足す"
    ],
    [
     290,
     310,
     "二通りの計算"
    ],
    [
     310,
     350,
     "九と九を先にかける"
    ],
    [
     350,
     380,
     "立方根を求めずに比べる"
    ],
    [
     380,
     410,
     "八の三乗と比べる"
    ],
    [
     410,
     440,
     "立方体で大小を確かめる"
    ],
    [
     440,
     470,
     "赤を二枚並べた場合"
    ],
    [
     470,
     490,
     "反例と最後の問題"
    ],
    [
     490,
     520,
     "証明の二つの橋"
    ],
    [
     520,
     550,
     "上限を小さくできる？"
    ],
    [
     550,
     600,
     "答えと三つの規則"
    ]
   ],
   "kind": "教材の反例",
   "why": "「直和では足し算になる」。掛け算に合格した値札なら、こちらも合格するでしょうか？",
   "back": "相乗平均の候補は、別々なら4と4。直和を計算すると三乗が1296で、8の三乗の512と違います。直和の加法性を満たさないので、第40講の議論には使えません。",
   "quote": "add",
   "videoTitle": "一つの失敗で候補が消える"
  },
  {
   "i": 44,
   "e": "E44",
   "c": "C07",
   "j": 7,
   "offset": 1800,
   "t": "三方向の階数が同じでも、中身が違う表を作る",
   "ask": "階数を使う別の式ならうまくいく？　まず同じ階数を持つ別の表を探す。",
   "example": "3人のうち1人だけ番号1、残りの2人は同じ j を持つ。j を2から d まで替えて作った表を U と呼ぶ。d＝3 で6か所に印を付ける。",
   "q": "d＝3 で、U と全員一致の表の1の個数まで同じ？",
   "a": "U は6個、全員一致は3個。階数の組だけが (3,3,3) で同じ。",
   "old": [
    45,
    30
   ],
   "ref": "counter",
   "head": "三方向の階数が全て等しい別の表を作る",
   "df": "d≧2 とし、eᵢⱼₖ は (i,j,k) だけに1を置く表です。1人だけが1を持ち、残る2人が同じ j≧2 を持つ全ての項を集めます。",
   "proof": "A を行にすると、第1行の非零列は (j,j)。第 j 行は (1,j) と (j,1)。各行には他の行が使わない列があるので、一次関係の係数をその列で読むと0です。対称性から三方向とも階数 d。D₃(d) と同じです。d＝3 では U₃ の1は6個です。",
   "ex": "d＝2 の二つの表で、1の個数と階数の組を比べてください。",
   "answer": "U₂ の1は (1,2,2)、(2,1,2)、(2,2,1) の3個。対角表は2個。階数は両方とも (2,2,2) です。",
   "tex": "U_d=\\sum_{j=2}^d(e_{1jj}+e_{j1j}+e_{jj1})",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>U</mi><mi>d</mi></msub><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>j</mi><mo>=</mo><mn>2</mn></mrow><mi>d</mi></msubsup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>e</mi><mrow><mn>1</mn><mi>j</mi><mi>j</mi></mrow></msub><mo>+</mo><msub><mi>e</mi><mrow><mi>j</mi><mn>1</mn><mi>j</mi></mrow></msub><mo>+</mo><msub><mi>e</mi><mrow><mi>j</mi><mi>j</mi><mn>1</mn></mrow></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">U_d=\\sum_{j=2}^d(e_{1jj}+e_{j1j}+e_{jj1})</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    40.0,
    80.0,
    120.0,
    160.0,
    200.0,
    240.0,
    280.0,
    320.0,
    360.0,
    400.0,
    440.0,
    480.0,
    520.0,
    560.0
   ],
   "sc": [
    [
     0,
     40,
     "同じ影を持つ二つの表"
    ],
    [
     40,
     80,
     "番号と印"
    ],
    [
     80,
     120,
     "全員一致の決まり"
    ],
    [
     120,
     160,
     "印を置く"
    ],
    [
     160,
     200,
     "三方向の階数"
    ],
    [
     200,
     240,
     "Ｕの決まり"
    ],
    [
     240,
     280,
     "一番を交換する"
    ],
    [
     280,
     320,
     "Ｕを表に開く"
    ],
    [
     320,
     360,
     "印の重なり"
    ],
    [
     360,
     400,
     "三列を選ぶ"
    ],
    [
     400,
     440,
     "ベルを行にする"
    ],
    [
     440,
     480,
     "四番を追加する"
    ],
    [
     480,
     520,
     "番号が何種類でも"
    ],
    [
     520,
     560,
     "最後の問題"
    ],
    [
     560,
     600,
     "影から分かること"
    ]
   ],
   "kind": "原稿の反例",
   "why": "3か所のどこか一つに必ず 1 が入ります。全員が同じ番号の表とは形が違うのに、三方向から見分けられるでしょうか？",
   "back": "j は2から始まります。各行は空でなく、異なる行が同じ列で重なることもありません。どこで開いても d 行が独立です。全員一致の表も階数は同じ d です。",
   "quote": "U",
   "videoTitle": "同じ影を持つ二つの表"
  },
  {
   "i": 45,
   "e": "E45",
   "c": "C07",
   "j": 7,
   "offset": 2400,
   "t": "三方向の階数が全て64でも、なぜ情報の評価が違う？",
   "ask": "前の二つの表を d＝64 にする。三つの階数はどちらも64。重みまで同じだろうか？",
   "example": "全員一致なら1.5×6＝9。U は1人を固定し、ほかの2人で63種類を共有する項を3組足したもの。",
   "q": "3方向の階数を全部知っていれば P を必ず当てられる？",
   "a": "同じ入力 (64,64,64) に対して必要な答えが異なるので、一つの式では当てられない。",
   "old": [
    45,
    39,
    38
   ],
   "ref": "counter",
   "head": "同じ三つの階数から違う評価が出る",
   "df": "単位正三角形に第44講の U と対角表を置きます。U は固定役をA、B、Cの順に変えた、d−1 種類の辺3項の普通の和です。",
   "proof": "各項は1人に固定ベクトルを添える制限で作れます。第40講で m＝3、Δ＝1.5、C＝log₂(d−1) と置きます。d＝64 なら 63＜64、3＜4 より右辺は 6＋3＝9 より小さく、対角表は9です。U の正確な評価を決めずに差が証明できます。",
   "ex": "d＝32 でも上の不等式だけで区別できますか。",
   "answer": "はい。log₂31＜5 で、3³＝27＜32 から 1.5 log₂3＜2.5。和は7.5未満、対角表は7.5です。",
   "tex": "\\mathcal P(U_d)\\le\\log_2(d-1)+\\tfrac32\\log_2 3\\\\\\mathcal P(D_3(d))=\\tfrac32\\log_2 d",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>U</mi><mi>d</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>≤</mo><msub><mo>log</mo><mn>2</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo>−</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mfrac displaystyle=\"false\"><mn>3</mn><mn>2</mn></mfrac><msub><mo>log</mo><mn>2</mn></msub><mn>3</mn></mrow><annotation encoding=\"application/x-tex\">\\mathcal P(U_d)\\le\\log_2(d-1)+\\tfrac32\\log_2 3</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>D</mi><mn>3</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mfrac displaystyle=\"false\"><mn>3</mn><mn>2</mn></mfrac><msub><mo>log</mo><mn>2</mn></msub><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">\\mathcal P(D_3(d))=\\tfrac32\\log_2 d</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    40.0,
    80.0,
    120.0,
    160.0,
    200.0,
    240.0,
    280.0,
    320.0,
    360.0,
    400.0,
    440.0,
    480.0,
    520.0,
    560.0
   ],
   "sc": [
    [
     0,
     40,
     "64種類で値段が離れる"
    ],
    [
     40,
     80,
     "二枚の階数"
    ],
    [
     80,
     120,
     "三人の広がり"
    ],
    [
     120,
     160,
     "二倍を数える"
    ],
    [
     160,
     200,
     "全員一致の値段"
    ],
    [
     200,
     240,
     "ペアは何種類？"
    ],
    [
     240,
     280,
     "一番の人で分ける"
    ],
    [
     280,
     320,
     "一枚の費用"
    ],
    [
     320,
     360,
     "和を押さえる式"
    ],
    [
     360,
     400,
     "上乗せとふた"
    ],
    [
     400,
     440,
     "六十三と六十四"
    ],
    [
     440,
     480,
     "三と四"
    ],
    [
     480,
     520,
     "九に届かない理由"
    ],
    [
     520,
     560,
     "最後の問題"
    ],
    [
     560,
     600,
     "同じ入力と違う答え"
    ]
   ],
   "kind": "原稿の反例",
   "why": "上には「以下」、下には「等しい」。U の値がぴったりわからないのに、Y との違いを断言できるでしょうか？",
   "back": "d＝64 なら上の右辺は9未満。対角表 Y では 𝒫(Y)＝w(Y)＝9 です。二つの値が重なる余地がありません。三つの階数だけではこの差は読めません。",
   "quote": "diff",
   "videoTitle": "64種類で値段が離れる"
  },
  {
   "i": 46,
   "e": "E46",
   "c": "C07",
   "j": 7,
   "offset": 3000,
   "t": "三つの階数だけから、情報の評価を復元できる？",
   "ask": "星と月の箱の不思議を思い出そう。何が同じで、何が違った？",
   "example": "あめでは箱と色の合計、今度は三つの階数。どちらも記録が同じで、知りたい答えが違う例を二つ並べる。",
   "q": "第43講と第45講のどちらが、三つの階数だけでは足りないと示した？",
   "a": "第45講。第43講で消えた候補は相乗平均。ここで退けたのは P の完全な再現であり、階数による下限は引き続き使える。",
   "old": [
    45,
    21,
    17
   ],
   "ref": "counter",
   "head": "記録だけで答えを復元できる条件を証明する",
   "df": "記録を R(T)、求めたい値を P(T) とします。記録の取り得る範囲で関数 f が存在し P＝f∘R となる条件を考えます。",
   "proof": "必要性は同じ入力に同じ関数を適用すれば明らかです。十分性は、記録 r を与えるどの表の P を採っても同じなので、その共通値を f(r) と定めれば従います。第45講では記録が (64,64,64) の二例で条件が破れました。第1講の周辺和も同じ仕組みです。",
   "ex": "三つの階数から評価を完全に復元できないなら、第13講の下限も無効ですか。",
   "answer": "いいえ。第13講は必要条件だけを使います。同じ記録の複数の表に共通する下限は、各表の正確な値を復元できなくても成り立ちます。",
   "tex": "R(T)=R(U)\\\\\\Rightarrow P(T)=P(U)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>R</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>T</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>R</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">R(T)=R(U)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>⇒</mo><mi>P</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>T</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>P</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\Rightarrow P(T)=P(U)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    40.0,
    80.0,
    120.0,
    160.0,
    200.0,
    240.0,
    280.0,
    320.0,
    360.0,
    400.0,
    440.0,
    480.0,
    520.0,
    560.0
   ],
   "sc": [
    [
     0,
     40,
     "なくした情報は戻らない"
    ],
    [
     40,
     80,
     "一つ目の入れ方"
    ],
    [
     80,
     120,
     "あめを交換する"
    ],
    [
     120,
     160,
     "同じ合計で違う答え"
    ],
    [
     160,
     200,
     "メモだけを読む機械"
    ],
    [
     200,
     240,
     "手がかりを足す"
    ],
    [
     240,
     280,
     "分かる範囲と階数"
    ],
    [
     280,
     320,
     "相乗平均の検査"
    ],
    [
     320,
     360,
     "一つの式とすべての式"
    ],
    [
     360,
     400,
     "印の数と値段"
    ],
    [
     400,
     440,
     "64種類の二枚"
    ],
    [
     440,
     480,
     "あめと表の共通点"
    ],
    [
     480,
     520,
     "新しい式を試す"
    ],
    [
     520,
     560,
     "最後の問題"
    ],
    [
     560,
     600,
     "下限と第６巻の結論"
    ]
   ],
   "kind": "原稿の反例",
   "why": "同じ三つの記録から違う答えが出ました。そもそも、記録が十分だと言えるのはどんなときでしょう？",
   "back": "同じ記録を持つものを一箱に集めたとき、箱の中で求めたい答えが一つに決まることです。引用の U と Y は同じ箱で答えが違います。最初のあめの問題と同じ落とし穴です。",
   "quote": "diff",
   "videoTitle": "なくした情報は戻らない"
  },
  {
   "i": 47,
   "e": "E47",
   "c": "C08",
   "j": 8,
   "offset": 0,
   "t": "まとめて作ると、1回あたりの費用はどう変わる？",
   "ask": "準備に10円、1枚3円の印刷。1枚だけのときと100枚のときを比べよう。",
   "example": "平均の値段は3＋10/n 円。枚数 n を増やし、3.1、3.01 と3に近づく例を数直線に置く。",
   "q": "準備費10円、1枚3円です。1枚あたりの平均費用と3円の差を0.1円未満にする最少の枚数は？",
   "a": "100枚で差がちょうど0.1。101枚ならそれより小さく、以後も小さい。",
   "old": [
    15,
    40
   ],
   "ref": "limit",
   "head": "平均費用の極限を任意の幅で確かめる",
   "df": "数列 aₙ が A に収束するとは、どんな正の幅 ε に対しても、ある整数 N 以降の全ての n で差の絶対値が ε 未満になることです。",
   "proof": "n≧N なら n＞10/ε。従って 0＜aₙ−3＝10/n＜ε です。幅を先に決め、それに合わせて N を選びます。ε＝0.1 なら N＝101。有限枚で平均が3円になる必要はありません。",
   "ex": "平均が3.025円未満になる最初の枚数は？",
   "answer": "10/n＜0.025 すなわち n＞400。400枚は境界に等しいので、最少は401枚です。",
   "tex": "a_n=\\frac{10+3n}{n}=3+\\frac{10}{n}\\\\N=\\lfloor10/\\epsilon\\rfloor+1",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>a</mi><mi>n</mi></msub><mo>=</mo><mfrac><mrow><mn>10</mn><mo>+</mo><mn>3</mn><mi>n</mi></mrow><mi>n</mi></mfrac><mo>=</mo><mn>3</mn><mo>+</mo><mfrac><mn>10</mn><mi>n</mi></mfrac></mrow><annotation encoding=\"application/x-tex\">a_n=\\frac{10+3n}{n}=3+\\frac{10}{n}</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>N</mi><mo>=</mo><mo stretchy=\"false\" form=\"prefix\">⌊</mo><mn>10</mn><mi>/</mi><mi>ϵ</mi><mo stretchy=\"false\" form=\"postfix\">⌋</mo><mo>+</mo><mn>1</mn></mrow><annotation encoding=\"application/x-tex\">N=\\lfloor10/\\epsilon\\rfloor+1</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "印刷屋さん"
    ],
    [
     60,
     120,
     "合計と平均"
    ],
    [
     120,
     180,
     "準備代を分ける"
    ],
    [
     180,
     240,
     "枚数と式"
    ],
    [
     240,
     300,
     "数直線"
    ],
    [
     300,
     360,
     "拡大して見る"
    ],
    [
     360,
     420,
     "幅を決める"
    ],
    [
     420,
     480,
     "極限の約束"
    ],
    [
     480,
     540,
     "最後の問題"
    ],
    [
     540,
     600,
     "答え合わせ"
    ]
   ],
   "kind": "準備",
   "why": "小さな o が付いているのは、少しくらい安くてもよいという意味？　何と比べて「小さい」のでしょう。",
   "back": "o(n) は n で割ると0に近づく量です。最初に一度だけかかる10円もその例です。差額そのものが0に近づく必要はありません。",
   "quote": "wire",
   "videoTitle": "何回もまとめると安くなる？"
  },
  {
   "i": 48,
   "e": "E48",
   "c": "C08",
   "j": 8,
   "offset": 600,
   "t": "三人分の札を束ねた表で、全マスと一致の数を比べる",
   "ask": "1回に0か1の札を3人でそろえる。2回まとめると、1人の持つ記録は何種類？",
   "example": "00、01、10、11の4通り。3人の組は4³＝64マス。3人全員の記録が同じ4マスだけに1を置く。",
   "q": "単位正三角形で1ビットを3人が共有します。3回分の全マス数、1の個数、重みを求めてください。",
   "a": "512マス、8個、4.5。長さを出すときは8の平方根を取る。",
   "old": [
    40,
    28,
    31
   ],
   "ref": "power",
   "head": "全マスの個数と1の個数を分ける",
   "df": "1回の目標 Y＝D₃(2) を n 回独立に使います。各人の n 桁の記録を一つの番号と読みます。",
   "proof": "1人に 2ⁿ 種類あるので全マスはその3乗です。3人の記録が全部一致する 2ⁿ マスだけが1で、長さはその個数の平方根です。重みは半周長1.5に n ビットを掛けます。n＝2 なら64マス、1が4個、長さ2、重み3です。",
   "ex": "n＝4 で全マス数の対数と、長さの対数を比べましょう。",
   "answer": "全マスは8⁴なので log₂ は12、長さは4なので log₂ は2。第51講の定理に入る個数の対数は12の方です。",
   "tex": "Y_n=Y^{\\otimes n}\\cong D_3(2^n),\\quad D_{Y_n}=8^n\\\\\\lVert Y_n\\rVert_F=2^{n/2},\\quad w(Y_n)=3n/2",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>Y</mi><mi>n</mi></msub><mo>=</mo><msup><mi>Y</mi><mrow><mi>⊗</mi><mi>n</mi></mrow></msup><mo>≅</mo><msub><mi>D</mi><mn>3</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msup><mn>2</mn><mi>n</mi></msup><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>,</mo><mspace width=\"1.0em\"></mspace><msub><mi>D</mi><msub><mi>Y</mi><mi>n</mi></msub></msub><mo>=</mo><msup><mn>8</mn><mi>n</mi></msup></mrow><annotation encoding=\"application/x-tex\">Y_n=Y^{\\otimes n}\\cong D_3(2^n),\\quad D_{Y_n}=8^n</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">∥</mo><msub><mi>Y</mi><mi>n</mi></msub><msub><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi></msub><mo>=</mo><msup><mn>2</mn><mrow><mi>n</mi><mi>/</mi><mn>2</mn></mrow></msup><mo>,</mo><mspace width=\"1.0em\"></mspace><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>Y</mi><mi>n</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mn>3</mn><mi>n</mi><mi>/</mi><mn>2</mn></mrow><annotation encoding=\"application/x-tex\">\\lVert Y_n\\rVert_F=2^{n/2},\\quad w(Y_n)=3n/2</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "札のゲーム"
    ],
    [
     60,
     120,
     "1人の記録"
    ],
    [
     120,
     180,
     "3人の組"
    ],
    [
     180,
     240,
     "4枚の表"
    ],
    [
     240,
     300,
     "一致の条件"
    ],
    [
     300,
     360,
     "n回の規則"
    ],
    [
     360,
     420,
     "表の長さ"
    ],
    [
     420,
     480,
     "目標の重み"
    ],
    [
     480,
     540,
     "3回に挑戦"
    ],
    [
     540,
     600,
     "答え合わせ"
    ]
   ],
   "kind": "特殊化",
   "why": "肩に n が二つ見えます。右側で n 回掛ける D は、表の中の1の個数でしょうか、それともマス全部でしょうか？",
   "back": "D は0も含む全マス数。三人が二択なら8ⁿ マスで、一致して1になるのは 2ⁿ 個です。定理の対数には前者、相対誤差を測る基準の長さには後者の平方根を使います。",
   "quote": "entry",
   "videoTitle": "n 回分の札を束ねる"
  },
  {
   "i": 49,
   "e": "E49",
   "c": "C08",
   "j": 8,
   "offset": 1200,
   "t": "ずれの長さと割り切れ方を、別々に測る",
   "ask": "1に256を足すと、256歩の輪では同じ位置。0.01を足したずれも同じ扱いでよい？",
   "example": "Yₙ＝Zₙ＋Gₙ＋Lₙ と書く。Z の刻みは2の負の b 乗、G は2の q 乗の整数倍。L は全マスで測る小さいずれ。b は0以上、q は1以上の整数。",
   "q": "b＝1、q＝n、ρ＝1/n のとき、b/q と相対誤差 ρ はともに0へ近づきますか。",
   "a": "どちらも1/n なので満たす。b と q を両方 n にすると比が1のままで満たさない。",
   "old": [
    40,
    33,
    11
   ],
   "ref": "err",
   "head": "二種類の誤差を一つの大きさに混ぜない",
   "df": "Yₙ＝Zₙ＋Gₙ＋Lₙ と分けます。整数 bₙ≧0、qₙ≧1 を選び、Zₙ の各成分は 1/2 の bₙ 乗の整数倍、Gₙ は 2 の qₙ 乗の整数倍とします。",
   "proof": "Gₙ では割り切れ方だけを指定し、Lₙ では相対的な長さを測ります。例えば bₙ＝1、qₙ＝n、ρₙ＝1/n なら両方の比が0に近づきます。qₙ が大きいだけでは足りません。bₙ＝qₙ＝n なら比が1です。",
   "ex": "bₙ＝0、qₙ＝1、‖Lₙ‖ が常に1のとき、二条件は成立しますか。",
   "answer": "比は0、相対誤差は 2 の −n/2 乗なので両方成立します。条件は qₙ 自体の発散を要求していません。",
   "tex": "2^{b_n}(Z_n)_{ijk},\\ 2^{-q_n}(G_n)_{ijk}\\in\\mathbb Z\\\\\\frac{b_n}{q_n}\\to0,\\quad\\rho_n=\\frac{\\lVert L_n\\rVert_F}{2^{n/2}}\\to0",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mn>2</mn><msub><mi>b</mi><mi>n</mi></msub></msup><msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>Z</mi><mi>n</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mi>i</mi><mi>j</mi><mi>k</mi></mrow></msub><mo>,</mo><mspace width=\"0.222em\"></mspace><msup><mn>2</mn><mrow><mi>−</mi><msub><mi>q</mi><mi>n</mi></msub></mrow></msup><msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>G</mi><mi>n</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mi>i</mi><mi>j</mi><mi>k</mi></mrow></msub><mo>∈</mo><mi>ℤ</mi></mrow><annotation encoding=\"application/x-tex\">2^{b_n}(Z_n)_{ijk},\\ 2^{-q_n}(G_n)_{ijk}\\in\\mathbb Z</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mfrac><msub><mi>b</mi><mi>n</mi></msub><msub><mi>q</mi><mi>n</mi></msub></mfrac><mo>→</mo><mn>0</mn><mo>,</mo><mspace width=\"1.0em\"></mspace><msub><mi>ρ</mi><mi>n</mi></msub><mo>=</mo><mfrac><mrow><mo stretchy=\"false\" form=\"prefix\">∥</mo><msub><mi>L</mi><mi>n</mi></msub><msub><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi></msub></mrow><msup><mn>2</mn><mrow><mi>n</mi><mi>/</mi><mn>2</mn></mrow></msup></mfrac><mo>→</mo><mn>0</mn></mrow><annotation encoding=\"application/x-tex\">\\frac{b_n}{q_n}\\to0,\\quad\\rho_n=\\frac{\\lVert L_n\\rVert_F}{2^{n/2}}\\to0</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "輪の上の競走"
    ],
    [
     60,
     120,
     "一周と小さなずれ"
    ],
    [
     120,
     180,
     "二つの直し方"
    ],
    [
     180,
     240,
     "目盛りの細かさ"
    ],
    [
     240,
     300,
     "一つのマスで実験"
    ],
    [
     300,
     360,
     "表全体のずれ"
    ],
    [
     360,
     420,
     "相対誤差"
    ],
    [
     420,
     480,
     "二つの条件"
    ],
    [
     480,
     540,
     "判定に挑戦"
    ],
    [
     540,
     600,
     "答え合わせ"
    ]
   ],
   "kind": "仮定",
   "why": "目標を三つに分けた式。G と L を足して「ずれ」と呼んでしまうと、どんな情報が消えるでしょう？",
   "back": "G は大きな数で割り切れること、L は目標に比べて小さいことを使います。Z の分母に許す指数 bₙ と G の指数 qₙ の比にも条件が要ります。三つを区別して初めて次の評価が使えます。",
   "quote": "error",
   "videoTitle": "二つのずれを別々に測る"
  },
  {
   "i": 50,
   "e": "E50",
   "c": "C08",
   "j": 8,
   "offset": 1800,
   "t": "材料の組数を増やすと、費用の上乗せはどうなる？",
   "ask": "辺を組み合わせた材料を何組か足して Z を作る。何組までなら上乗せを無視できる？",
   "example": "n 回分の材料が m 組なら、最大費用 C に加わる評価は高くても1.5 log₂ m。1回あたりはさらに n で割る。",
   "q": "最初は1組で10回ごとに組数を倍にします。n が10の倍数のとき、1回あたりの上乗せの上限は？",
   "a": "m＝2^(n/10) とすれば0.15。回数を増やしてもこの上限は消えない。",
   "old": [
    39,
    40,
    15
   ],
   "ref": "sum",
   "head": "項数が増える速さを1回あたりで比べる",
   "df": "Zₙ を mₙ≧1 個の制限の和とします。最大費用への上乗せを1回あたりで無視できる条件は、組数の対数が n に比べて小さいことです。",
   "proof": "mₙ＝n² の場合、2ᵏ≦n＜2ᵏ⁺¹ と挟むと、比は 2(k＋1)/2ᵏ 未満。この上界は k≧1 で次の値との比が高々3/4 なので0に近づきます。mₙ＝2ⁿ なら比は1で、第40講の上乗せの上限は1回あたり1.5のままです。",
   "ex": "mₙ＝2 の ⌊√n⌋ 乗なら条件を満たしますか。",
   "answer": "比は ⌊√n⌋/n≦1/√n で0に収束します。組数自体が増え続けても条件を満たせます。",
   "tex": "m_n=2^{o(n)}\\iff\\frac{\\log_2m_n}{n}\\to0",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>m</mi><mi>n</mi></msub><mo>=</mo><msup><mn>2</mn><mrow><mi>o</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>n</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow></msup><mo>⇔</mo><mfrac><mrow><msub><mo>log</mo><mn>2</mn></msub><msub><mi>m</mi><mi>n</mi></msub></mrow><mi>n</mi></mfrac><mo>→</mo><mn>0</mn></mrow><annotation encoding=\"application/x-tex\">m_n=2^{o(n)}\\iff\\frac{\\log_2m_n}{n}\\to0</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "同じ16組"
    ],
    [
     60,
     120,
     "最大費用と評価"
    ],
    [
     120,
     180,
     "倍にする回数"
    ],
    [
     180,
     240,
     "1回分に直す"
    ],
    [
     240,
     300,
     "正方形の並べ方"
    ],
    [
     300,
     360,
     "途中の回数"
    ],
    [
     360,
     420,
     "上限が縮む理由"
    ],
    [
     420,
     480,
     "毎回二倍なら"
    ],
    [
     480,
     540,
     "最後の問題"
    ],
    [
     540,
     600,
     "答え合わせ"
    ]
   ],
   "kind": "導出",
   "why": "2 の肩に小さな o があります。材料を足す回数は、増えてもよいのでしょうか？",
   "back": "組数 mₙ の log₂ を n で割って0に近づけばよいのです。例えば n² 組なら通りますが、2 の 0.01n 乗を切り上げた組数では比が 0.01 に近づくので通りません。",
   "quote": "count",
   "videoTitle": "まとめる組が多すぎると？"
  },
  {
   "i": 51,
   "e": "E51",
   "c": "C08",
   "j": 8,
   "offset": 2400,
   "t": "論文の誤差の不等式を正三角形に当てはめる",
   "ask": "多少ずれても、Z の評価 P が目標の重みから大きく落ちないと、どうやって保証する？",
   "example": "誤差をまとめて η＝log₂(1＋3ρ)＋b/(b＋q) と置く。前の条件なら η は0に近づく。",
   "q": "1−η で両辺を割っても、不等号の向きが変わらないのはなぜ？",
   "a": "η＜1 なので割る数は正。η＝1 ではこの割り算はできない。",
   "old": [
    40,
    38
   ],
   "ref": "theorem",
   "head": "原稿の二誤差評価に三角形の数値を代入する",
   "df": "第48・49講の条件で η＝log₂(1＋3ρₙ)＋bₙ/(bₙ＋qₙ) と置きます。以下は η＜1 のときに原稿の定理から借りる不等式です。Pₙ は 𝒫(Zₙ) を表します。",
   "proof": "原稿の一般式の左辺は (1−η)(𝒫(Yₙ)−𝒫(Zₙ))。右辺は η×配置の直径×log₂(全マス数)＋Δ×log₂3 です。直径1、半周長3/2、全マス数8ⁿ、𝒫(Yₙ)＝3n/2 を代入します。¶ここからは計算です。1−η＞0 で割り、Pₙ を移項すると Pₙ≧3n/2−(3nη＋1.5 log₂3)/(1−η)。η＝1 のときは割れません。",
   "ex": "ρₙ＝0、bₙ＝1、qₙ＝3 の場合、Pₙ の下限を整理してください。",
   "answer": "η＝1/4。引く量は (3n/4＋1.5 log₂3)×4/3＝n＋2 log₂3 なので、下限は n/2−2 log₂3 です。",
   "tex": "(1-\\eta)(3n/2-P_n)\\\\\\le3n\\eta+\\tfrac32\\log_2 3",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>−</mo><mi>η</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>3</mn><mi>n</mi><mi>/</mi><mn>2</mn><mo>−</mo><msub><mi>P</mi><mi>n</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">(1-\\eta)(3n/2-P_n)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>≤</mo><mn>3</mn><mi>n</mi><mi>η</mi><mo>+</mo><mfrac displaystyle=\"false\"><mn>3</mn><mn>2</mn></mfrac><msub><mo>log</mo><mn>2</mn></msub><mn>3</mn></mrow><annotation encoding=\"application/x-tex\">\\le3n\\eta+\\tfrac32\\log_2 3</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "二本の棒"
    ],
    [
     60,
     120,
     "差の向き"
    ],
    [
     120,
     180,
     "輪と刻み"
    ],
    [
     180,
     240,
     "細かなずれ"
    ],
    [
     240,
     300,
     "イータの定義"
    ],
    [
     300,
     360,
     "原稿の仮定"
    ],
    [
     360,
     420,
     "差の上限"
    ],
    [
     420,
     480,
     "評価の下限"
    ],
    [
     480,
     540,
     "最後の問題"
    ],
    [
     540,
     600,
     "答え合わせ"
    ]
   ],
   "kind": "引用定理",
   "why": "長い式です。正三角形で三人が二択をそろえる問題に絞ったら、どの文字を数に替えられるでしょう？",
   "back": "直径は1、半周長は1.5、全マス数の log₂ は 3n。α＋β を η とまとめれば、評価が落ちる幅を計算できます。出発点の不等式は原稿の定理で、ここではその代入と変形を行いました。",
   "quote": "bound",
   "videoTitle": "どこから研究原稿を使う？"
  },
  {
   "i": 52,
   "e": "E52",
   "c": "C08",
   "j": 8,
   "offset": 3000,
   "t": "誤差と組数の影響を、1ビットあたりの費用に直す",
   "ask": "さっきの不等式を、1回あたりの最大費用の下限に直そう。",
   "example": "借りた式から P を下から押さえ、第40講の P ≤ C＋1.5 log₂ m とつなぐ。n で割り、C/n ≥ 1.5−(3η＋1.5 log₂ 3/n)/(1−η)−1.5 log₂ m/n を得る。",
   "q": "1.5 から引く三つの誤差項が合計0.006以下なら、1回あたりの最大費用はいくら以上ですか。",
   "a": "1.5−0.006＝1.494以上。これは実際の請求額を一つに決める式ではない。",
   "old": [
    40,
    39,
    15
   ],
   "ref": "cor",
   "head": "評価の下限を最大費用の下限に移す",
   "df": "Cₙ は Zₙ を作る各組の費用のうち最大のものです。第40講から Pₙ≦Cₙ＋1.5 log₂mₙ。第51講で置いた η と組数 mₙ を用いて、1回あたりの下限を求めます。",
   "proof": "Pₙ の下限から上乗せを引き、正の n で割ります。bₙ/(bₙ＋qₙ)≦bₙ/qₙ と対数の連続性から η→0。十分先で η＜1/2 となるため、引く量の合計は 6η＋3 log₂3/n＋1.5 log₂mₙ/n 以下。最初の2項は第49講と n→∞、最後の項は第50講の条件で0に近づきます。",
   "ex": "三つの上限が順に0.003、0.002、0.004なら 1.49 を超えると言えますか。",
   "answer": "合計は0.009。下限は1.491なので厳密に1.49を超えます。",
   "tex": "\\frac{C_n}{n}\\ge\\frac32-\\frac{3\\eta+\\frac{3}{2n}\\log_2 3}{1-\\eta}-\\frac{3\\log_2m_n}{2n}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mfrac><msub><mi>C</mi><mi>n</mi></msub><mi>n</mi></mfrac><mo>≥</mo><mfrac><mn>3</mn><mn>2</mn></mfrac><mo>−</mo><mfrac><mrow><mn>3</mn><mi>η</mi><mo>+</mo><mfrac><mn>3</mn><mrow><mn>2</mn><mi>n</mi></mrow></mfrac><msub><mo>log</mo><mn>2</mn></msub><mn>3</mn></mrow><mrow><mn>1</mn><mo>−</mo><mi>η</mi></mrow></mfrac><mo>−</mo><mfrac><mrow><mn>3</mn><msub><mo>log</mo><mn>2</mn></msub><msub><mi>m</mi><mi>n</mi></msub></mrow><mrow><mn>2</mn><mi>n</mi></mrow></mfrac></mrow><annotation encoding=\"application/x-tex\">\\frac{C_n}{n}\\ge\\frac32-\\frac{3\\eta+\\frac{3}{2n}\\log_2 3}{1-\\eta}-\\frac{3\\log_2m_n}{2n}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "箱の中身"
    ],
    [
     60,
     120,
     "最大費用"
    ],
    [
     120,
     180,
     "二つの見積もり"
    ],
    [
     180,
     240,
     "評価をはさむ"
    ],
    [
     240,
     300,
     "1回分に直す"
    ],
    [
     300,
     360,
     "三色に分ける"
    ],
    [
     360,
     420,
     "二倍で押さえる"
    ],
    [
     420,
     480,
     "ゼロに近づく条件"
    ],
    [
     480,
     540,
     "千分の六"
    ],
    [
     540,
     600,
     "下限の意味"
    ]
   ],
   "kind": "系と導出",
   "why": "下から押さえられたのは 𝒫。知りたいのは材料に払う費用です。この二つをどうつなげるのでしょう？",
   "back": "第40講の上限から、最大費用は 𝒫 から組数分の上乗せを引いた値以上です。これを n で割ります。組数の条件により上乗せも1回あたりでは消えます。",
   "quote": "lim",
   "videoTitle": "消えていく三つの費用"
  },
  {
   "i": 53,
   "e": "E53",
   "c": "C08",
   "j": 8,
   "offset": 3600,
   "t": "三人で1ビットを共有する費用を1.49以下に抑え続けられない理由",
   "ask": "最初だけ安いことと、ずっと安く作れることは同じ？",
   "example": "数直線に1.49と1.5を置く。差0.01より狭い幅を選ぶと、十分先では費用が1.49を超え続ける。",
   "q": "1回あたりの費用が常に2の列でも、下極限1.5以上という条件を満たしますか。",
   "a": "満たす。だから次の7講では、誤差ゼロの作り方を具体的に示して上からも近づける。",
   "old": [
    40,
    15
   ],
   "ref": "cor",
   "head": "1.49以下が無限に続く可能性を排除する",
   "df": "第49講の二条件と第50講の組数条件を満たす近似の列を考えます。数列の下極限とは、各位置以降の値の下限を取り、その下限の列の上限を取ったものです。",
   "proof": "第52講で1.5から引く量は0へ収束します。任意の δ＞0 を先に選ぶと、ある N 以降では常に Cₙ/n＞1.5−δ です。δ＝0.01 とすれば、その先で1.49以下となる回はありません。この証明は原稿の評価に依存し、費用が実際に1.5へ収束する構成はまだ与えません。",
   "ex": "偶数回は1.5、奇数回は2という数列は、下極限の条件を満たしますか。",
   "answer": "どこから先を取っても下限は1.5なので満たします。偶数と奇数の部分列の極限が違うので、数列全体は収束しません。",
   "tex": "\\liminf_{n\\to\\infty}\\frac{C_n}{n}\\ge\\frac32",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mo>liminf</mo><mrow><mi>n</mi><mo>→</mo><mi>∞</mi></mrow></msub><mfrac><msub><mi>C</mi><mi>n</mi></msub><mi>n</mi></mfrac><mo>≥</mo><mfrac><mn>3</mn><mn>2</mn></mfrac></mrow><annotation encoding=\"application/x-tex\">\\liminf_{n\\to\\infty}\\frac{C_n}{n}\\ge\\frac32</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "二つの看板"
    ],
    [
     60,
     120,
     "1回あたりの費用"
    ],
    [
     120,
     180,
     "三つの条件"
    ],
    [
     180,
     240,
     "すき間を測る"
    ],
    [
     240,
     300,
     "六目盛り戻る"
    ],
    [
     300,
     360,
     "三色の旗"
    ],
    [
     360,
     420,
     "特売は続く？"
    ],
    [
     420,
     480,
     "下極限とは"
    ],
    [
     480,
     540,
     "2円でもいい？"
    ],
    [
     540,
     600,
     "作り方への問い"
    ]
   ],
   "kind": "系と導出",
   "why": "1.50 と 1.49 の差はたった 0.01。小さな o に隠れて、いつまでも1.49で作れるかもしれない？",
   "back": "1回あたりの補正が 0.005 未満になるところまで進めば、最大費用を n で割った値は 1.495 より大きくなります。1.49 以下が無限に続くことはありません。初めの数回の費用はこの結論だけでは決まりません。",
   "quote": "tri",
   "videoTitle": "1.49では続かない"
  },
  {
   "i": 54,
   "e": "E54",
   "c": "C09",
   "j": 9,
   "offset": 0,
   "t": "二列ずつ調べると、名簿にない三つ組が通る？",
   "ask": "3人が (x,y)、(y,z)、(x,z) だけを見て、同じ名簿から自分の番号の組を探す。全員が見つけたら同じ行？",
   "example": "訂正後の名簿は (0,0,0)、(−2,0,2)、(0,1,2)。札 (0,0,2) を配ると、アキは1行目、ベルは2行目、チカは3行目を選びます。",
   "q": "アキ、ベル、チカが札 (0,0,2) を持ちます。チカが見つけた (0,2) は、どの位置の番号ですか。",
   "a": "1番目と3番目。真ん中が見えないので別の行でも通ってしまう。",
   "old": [
    40,
    28
   ],
   "ref": "behr",
   "head": "二つずつ合っても三つ組が存在しない",
   "df": "名簿 R の各行を (x,y,z) と書きます。アキは (x,y)、ベルは (y,z)、チカは (x,z) が載っているかだけを調べます。π は指定した2列を取り出す写像です。全員の検査を通る三つ組の集合を J(R) とします。",
   "proof": "各行は必ず全員の検査を通るので R は J(R) に含まれます。逆の包含は一般には成立しません。試す札は (0,0,2)。元の2行目 (0,2,4) の中央と右は (2,4) で、ベルは不合格です。¶動画の05:00で2行目を (−2,0,2) に直します。名簿の1行目は (0,0,0)、3行目は (0,1,2)。アキは1行目、ベルは2行目、チカは3行目を通りますが、(0,0,2) はどの行でもありません。これが余計な組です。",
   "ex": "訂正後の名簿で、(0,1,0) が混ざる可能性を調べましょう。",
   "answer": "アキの (0,1) は3行目、チカの (0,0) は1行目。ベルの (1,0) がないので通りません。二人の合格だけでは足りません。",
   "tex": "(x,y,z)\\in J(R)\\iff\\\\(x,y)\\in\\pi_{12}R,\\quad(y,z)\\in\\pi_{23}R,\\\\(x,z)\\in\\pi_{13}R",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>x</mi><mo>,</mo><mi>y</mi><mo>,</mo><mi>z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>∈</mo><mi>J</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>R</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>⇔</mo></mrow><annotation encoding=\"application/x-tex\">(x,y,z)\\in J(R)\\iff</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>x</mi><mo>,</mo><mi>y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>∈</mo><msub><mi>π</mi><mn>12</mn></msub><mi>R</mi><mo>,</mo><mspace width=\"1.0em\"></mspace><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>y</mi><mo>,</mo><mi>z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>∈</mo><msub><mi>π</mi><mn>23</mn></msub><mi>R</mi><mo>,</mo></mrow><annotation encoding=\"application/x-tex\">(x,y)\\in\\pi_{12}R,\\quad(y,z)\\in\\pi_{23}R,</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>x</mi><mo>,</mo><mi>z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>∈</mo><msub><mi>π</mi><mn>13</mn></msub><mi>R</mi></mrow><annotation encoding=\"application/x-tex\">(x,z)\\in\\pi_{13}R</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "名簿のゲーム"
    ],
    [
     60,
     120,
     "三人の窓"
    ],
    [
     120,
     180,
     "名簿を作る"
    ],
    [
     180,
     240,
     "一枚だけ替える"
    ],
    [
     240,
     300,
     "ベルの点検"
    ],
    [
     300,
     360,
     "二行目を直す"
    ],
    [
     360,
     420,
     "三人の答え"
    ],
    [
     420,
     480,
     "見えない場所"
    ],
    [
     480,
     540,
     "最後の問題"
    ],
    [
     540,
     600,
     "行の選び方"
    ]
   ],
   "kind": "構成の展開",
   "why": "論文には、三本の辺からこれだけの大きさの対角表を抜き出せるとあります。まず、名簿にない組をどうやって追い出すのでしょう？",
   "back": "二人分ずつ照合するだけでは、別々の行が混ざります。対角表にするには、その余計な組も消す必要があります。ここから第60講まで、原稿が先行研究に触れた箇所を、実際の名簿でたどります。",
   "quote": "size",
   "videoTitle": "別の行が混ざる瞬間"
  },
  {
   "i": 55,
   "e": "E55",
   "c": "C09",
   "j": 9,
   "offset": 600,
   "t": "名簿の行が混ざると、なぜ歩幅が等差数列になる？",
   "ask": "名簿の行を (a,a＋d,a＋2d) に限ってみる。混ざる原因は何だろう？",
   "example": "3人が読んだ間隔を d₁、d₂、d₃ とすると、y−x＝d₁、z−y＝d₂、z−x＝2d₃。最初の二つを足す。",
   "q": "D＝{0,1,2} と {0,1,3} のうち、非自明な3項等差数列を含まないのはどちらですか。",
   "a": "D＝{0,1,3} です。もう一方では 0＋2＝2×1 となり、第54講の訂正後の例が混入を示します。",
   "old": [
    40,
    28
   ],
   "ref": "behr",
   "head": "混入すると三つの歩幅が等差数列になる",
   "df": "名簿の行を (a,a＋d,a＋2d) に限ります。D を歩幅の集合とし、d₁＋d₂＝2d₃ なら全て等しいとき、D は非自明な3項等差数列を含まないといいます。",
   "proof": "左の差二つを足すと y が消えます。等差数列を含まないなら歩幅は同じ d。始点も x＝y−d で一致するので、別の行は混ざりません。第54講の訂正例で使った歩幅は順に0、2、1で、0＋2＝2×1 です。",
   "ex": "D＝{1,3,5} から、負の始点を使わずに混ざる例を一つ作れますか。",
   "answer": "全ての始点0〜4を許せば、札 (4,5,10) は (4,5,6)、(0,5,10)、(4,7,10) を順に使って通ります。札自体の差は1と5なので名簿にありません。",
   "tex": "d_1=y-x,\\quad d_2=z-y\\\\2d_3=z-x\\ \\Rightarrow\\ d_1+d_2=2d_3",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>d</mi><mn>1</mn></msub><mo>=</mo><mi>y</mi><mo>−</mo><mi>x</mi><mo>,</mo><mspace width=\"1.0em\"></mspace><msub><mi>d</mi><mn>2</mn></msub><mo>=</mo><mi>z</mi><mo>−</mo><mi>y</mi></mrow><annotation encoding=\"application/x-tex\">d_1=y-x,\\quad d_2=z-y</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mn>2</mn><msub><mi>d</mi><mn>3</mn></msub><mo>=</mo><mi>z</mi><mo>−</mo><mi>x</mi><mspace width=\"0.222em\"></mspace><mo>⇒</mo><mspace width=\"0.222em\"></mspace><msub><mi>d</mi><mn>1</mn></msub><mo>+</mo><msub><mi>d</mi><mn>2</mn></msub><mo>=</mo><mn>2</mn><msub><mi>d</mi><mn>3</mn></msub></mrow><annotation encoding=\"application/x-tex\">2d_3=z-x\\ \\Rightarrow\\ d_1+d_2=2d_3</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "一つだけ消す"
    ],
    [
     60,
     120,
     "同じ幅で二回"
    ],
    [
     120,
     180,
     "三人の窓"
    ],
    [
     180,
     240,
     "前回の名簿"
    ],
    [
     240,
     300,
     "もう一つの例"
    ],
    [
     300,
     360,
     "二本のテープ"
    ],
    [
     360,
     420,
     "真ん中の歩幅"
    ],
    [
     420,
     480,
     "混ざらない理由"
    ],
    [
     480,
     540,
     "最後の問題"
    ],
    [
     540,
     600,
     "同じ行へ"
    ]
   ],
   "kind": "構成の展開",
   "why": "「等差数列を含まない集合」。番号の一致を調べていたのに、なぜ急に等差数列が出てくるのでしょう？",
   "back": "三辺が別々の行を使えてしまうと、歩幅に d₁＋d₂＝2d₃ という関係ができます。等間隔の異なる三つを禁止すると三つの歩幅がそろい、混入を防げます。",
   "quote": "behrend",
   "videoTitle": "等間隔の3数を避ける"
  },
  {
   "i": 56,
   "e": "E56",
   "c": "C09",
   "j": 9,
   "offset": 1200,
   "t": "三人が手元の二つの番号から、同じ行を選ぶ",
   "ask": "始点を0〜3、間隔を0、1、3にする。何行の名簿ができる？",
   "example": "4×3＝12行。例えば (2,5,8) は、(2,5) なら差3、(5,8) なら5−3、(2,8) なら差の半分で、全員が (2,3) を出せる。",
   "q": "m＝4、D＝{0,1,3} です。出力の12種類のうち8種類だけ必要なら、各人は何をしますか。",
   "a": "全員が同じ8行だけ残し、ほかをゼロにする。番号を振り直せば3回分の一致表になる。",
   "old": [
    40,
    28
   ],
   "ref": "behr",
   "head": "手元の二つの番号から同じ行を取り出す",
   "df": "m は正整数。始点 a は0以上 m 未満、歩幅 d は同じ範囲の等差数列を含まない集合 D から選びます。三人に届く二つの番号から、次の式で始点と歩幅を復元します。",
   "proof": "x はアキとチカ、y はアキとベル、z はベルとチカが共有します。式の出力を (a,d) と読み、条件外や非整数なら零ベクトル、条件内なら対応する基底へ写します。これは各基底で定めた線形写像です。最大の番号は 3m−3 なので各辺3m種類で足ります。¶第55講より生き残った三人は同じ行を選び、各 (a,d) から元の三つ組も一意です。係数1の 対角表 D₃(m × Dの要素数) が得られます。m＝4、D＝{0,1,3} なら12行です。",
   "ex": "同じ m と D で札 (1,4,7) が返す行番号は？",
   "answer": "アキは (1,4−1)、ベルは (8−7,7−4)、チカは (1,(7−1)/2)。全員 (1,3) です。",
   "tex": "(x,y)\\mapsto(x,y-x)\\\\(y,z)\\mapsto(2y-z,z-y)\\\\(x,z)\\mapsto(x,(z-x)/2)",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>x</mi><mo>,</mo><mi>y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>↦</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>x</mi><mo>,</mo><mi>y</mi><mo>−</mo><mi>x</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">(x,y)\\mapsto(x,y-x)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>y</mi><mo>,</mo><mi>z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>↦</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>2</mn><mi>y</mi><mo>−</mo><mi>z</mi><mo>,</mo><mi>z</mi><mo>−</mo><mi>y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">(y,z)\\mapsto(2y-z,z-y)</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>x</mi><mo>,</mo><mi>z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>↦</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>x</mi><mo>,</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>z</mi><mo>−</mo><mi>x</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>/</mi><mn>2</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">(x,z)\\mapsto(x,(z-x)/2)</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "数の探偵"
    ],
    [
     60,
     120,
     "名簿は何行？"
    ],
    [
     120,
     180,
     "十二行を作る"
    ],
    [
     180,
     240,
     "アキの印"
    ],
    [
     240,
     300,
     "ベルとチカの印"
    ],
    [
     300,
     360,
     "右の札を替える"
    ],
    [
     360,
     420,
     "同じマスになる理由"
    ],
    [
     420,
     480,
     "札の種類と行の数"
    ],
    [
     480,
     540,
     "八行だけ残す"
    ],
    [
     540,
     600,
     "三回分の一致表"
    ]
   ],
   "kind": "構成の展開",
   "why": "対角表を取り出すのに、三人は名簿全体を見比べられません。手元の二つの番号だけで、同じ行を指せるでしょうか？",
   "back": "どの二列からも始点と歩幅を一意に求められます。載っていない組は0に写します。混入も防げていれば、名簿の行数がそのまま取り出せる対角表の大きさです。",
   "quote": "size",
   "videoTitle": "3人が同じ行を選ぶ"
  },
  {
   "i": 57,
   "e": "E57",
   "c": "C09",
   "j": 9,
   "offset": 1800,
   "t": "歩幅の足し算で桁上がりを防ぐ",
   "ask": "使える間隔 D をたくさん作りたい。まず足し算で桁が混ざらないようにできる？",
   "example": "8進法で各桁を0、1、2、3に限る。33と23を8進法のまま足すと56。どの桁も6を超えない。",
   "q": "10進法で二つの数の和と2倍の両方で桁上がりを避けるには、各桁に許す数字を0から最大いくつまでにしますか。",
   "a": "4までなら4＋4＝8で安全。5を許すと5＋5で桁上がりが起こる。",
   "old": [
    40,
    12
   ],
   "ref": "behr",
   "head": "桁上がりを防いで座標ごとの式に戻す",
   "df": "整数 k≧2 と桁数 t≧1 を選び、底を 2k とします。各桁 vⱼ に0から k−1 だけを許し、先頭の0も数えます。",
   "proof": "二つの数の和も一つの数の2倍も各桁は最大 2k−2。桁上がりがないので、整数の等式 d(u)＋d(v)＝2d(w) は、表記の一意性から全ての座標で uⱼ＋vⱼ＝2wⱼ を意味します。8進法では 33＋23＝56 です。",
   "ex": "10進法で5を許すと、整数の等式が桁別に成り立たない例を作れますか。",
   "answer": "00＋10＝2×05。整数では10ですが、一の位だけでは 0＋0≠2×5。右の桁上がりが原因です。",
   "tex": "d(v)=\\sum_{j=0}^{t-1}v_j(2k)^j\\\\2(k-1)<2k",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>d</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>v</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>j</mi><mo>=</mo><mn>0</mn></mrow><mrow><mi>t</mi><mo>−</mo><mn>1</mn></mrow></msubsup><msub><mi>v</mi><mi>j</mi></msub><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>2</mn><mi>k</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>j</mi></msup></mrow><annotation encoding=\"application/x-tex\">d(v)=\\sum_{j=0}^{t-1}v_j(2k)^j</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mn>2</mn><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>k</mi><mo>−</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>&lt;</mo><mn>2</mn><mi>k</mi></mrow><annotation encoding=\"application/x-tex\">2(k-1)&lt;2k</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "八個で一箱"
    ],
    [
     60,
     120,
     "繰り上がりの仕組み"
    ],
    [
     120,
     180,
     "八進法の読み方"
    ],
    [
     180,
     240,
     "箱のまま足す"
    ],
    [
     240,
     300,
     "最大でも六"
    ],
    [
     300,
     360,
     "四を許すと？"
    ],
    [
     360,
     420,
     "歩幅を桁ごとに比べる"
    ],
    [
     420,
     480,
     "小さい方の半分"
    ],
    [
     480,
     540,
     "十進法の問題"
    ],
    [
     540,
     600,
     "十六個の候補"
    ]
   ],
   "kind": "構成の展開",
   "why": "「等差数列を含まない集合」を作るため、整数を桁ごとの点に置き換えます。足したときに隣の桁が変わったらどうしますか？",
   "back": "底を 2k にして数字を k−1 以下に限れば、二つ足しても桁上がりしません。整数の等差関係を、一桁ずつの等差関係に直せます。",
   "quote": "behrend",
   "videoTitle": "桁上がりを封じる"
  },
  {
   "i": 58,
   "e": "E58",
   "c": "C09",
   "j": 9,
   "offset": 2400,
   "t": "球面上の点で、等差数列を避ける",
   "ask": "8進法の13と31を、点 (1,3) と (3,1) に替えてみよう。真ん中の点も同じ円に乗る？",
   "example": "二つの点はどちらも原点からの距離の二乗が10。中点 (2,2) は8。円の内側に入る。桁を増やすと円が高次元の球面になる。",
   "q": "球面上に異なる3点が等間隔で一直線に並べる？",
   "a": "並べない。桁上がりもないため、整数に戻しても等差数列を作らない。",
   "old": [
    40,
    32
   ],
   "ref": "behr",
   "head": "同じ球面の異なる二点の中点は内側にある",
   "df": "桁ベクトルの二乗和が一定のものだけを選びます。原点からの距離が一定の点の集合が球面です。三つの桁ベクトルで u＋v＝2w とします。",
   "proof": "‖u＋v‖² と ‖u−v‖² を展開して足すと内積が消えます。u＋v＝2w を入れると上の式です。三つの二乗和が同じなら右辺は0なので u＝v＝w。例えば (1,3) と (3,1) は二乗和10ですが、中点 (2,2) は8です。第57講を合わせると整数でも非自明な等差数列ができません。",
   "ex": "8進数の 13 と 31 の中点を8進数で書き、同じ集合に残るか確かめましょう。",
   "answer": "和は8進数の44で、中点は22です。二乗和が8なので二乗和10の集合から外れます。",
   "tex": "\\lVert u-v\\rVert^2\\\\=2\\lVert u\\rVert^2+2\\lVert v\\rVert^2-4\\lVert w\\rVert^2",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>u</mi><mo>−</mo><mi>v</mi><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">\\lVert u-v\\rVert^2</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo>=</mo><mn>2</mn><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>u</mi><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup><mo>+</mo><mn>2</mn><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>v</mi><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup><mo>−</mo><mn>4</mn><mo stretchy=\"false\" form=\"prefix\">∥</mo><mi>w</mi><msup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mn>2</mn></msup></mrow><annotation encoding=\"application/x-tex\">=2\\lVert u\\rVert^2+2\\lVert v\\rVert^2-4\\lVert w\\rVert^2</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "歩幅を点に"
    ],
    [
     60,
     120,
     "数の真ん中"
    ],
    [
     120,
     180,
     "二乗を数える"
    ],
    [
     180,
     240,
     "円の内側へ"
    ],
    [
     240,
     300,
     "直線と円"
    ],
    [
     300,
     360,
     "三桁なら球面"
    ],
    [
     360,
     420,
     "真ん中の式"
    ],
    [
     420,
     480,
     "全部の桁を足す"
    ],
    [
     480,
     540,
     "最後の問題"
    ],
    [
     540,
     600,
     "整数に戻す"
    ]
   ],
   "kind": "構成の展開",
   "why": "桁を座標にして、同じ円の上にある点だけを選びます。それだけで、どうして等間隔の三つを避けられるのでしょう？",
   "back": "違う二点を結ぶ線分の中点は必ず球の内側に入ります。三点とも同じ球面にいて、中点の関係を満たすなら、全部同じ点でなければなりません。",
   "quote": "behrend",
   "videoTitle": "数を球面に並べる"
  },
  {
   "i": 59,
   "e": "E59",
   "c": "C09",
   "j": 9,
   "offset": 3000,
   "t": "使える歩幅が最も多い球面を見つける",
   "ask": "使える数が少なすぎると節約にならない。どうすればたくさん残る球面を見つけられる？",
   "example": "各桁が0〜3の2桁なら16通り。二乗和ごとに仕分ける。別に、10個の玉を3箱に入れるとどこかに4個以上入ることを試す。",
   "q": "k＝2、t＝3 なら候補は8個です。いくつの箱に分け、鳩の巣原理だけで最低いくつ保証できますか。",
   "a": "二乗和は0〜3の4箱。少なくとも2個。実際には二乗和1の箱に3個ある。",
   "old": [
    40
   ],
   "ref": "behr",
   "head": "候補の多い球面を鳩の巣原理で確保する",
   "df": "t 桁それぞれ k 通りなので候補は kᵗ 個。二乗和は0から t(k−1)² までの整数です。最多の箱の桁列を整数に戻した集合を D とします。",
   "proof": "全ての箱が平均より少なければ、合計が元の候補数に届きません。空の箱も含めた個数で割るので、全ての二乗和が実現する必要はありません。k＝2、t＝3 なら8個を4箱へ。実際の個数は1、3、3、1で、保証される2個を上回ります。",
   "ex": "k＝3、t＝2 で二乗和5の箱の数と、その整数を求めてください。",
   "answer": "桁は (1,2) と (2,1) の2個。底は6なので整数は8と13です。全9候補を9箱で割った保証は1個です。",
   "tex": "\\#D\\ge\\left\\lceil\\frac{k^t}{t(k-1)^2+1}\\right\\rceil",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>#</mi><mi>D</mi><mo>≥</mo><mrow><mo stretchy=\"true\" form=\"prefix\">⌈</mo><mfrac><msup><mi>k</mi><mi>t</mi></msup><mrow><mi>t</mi><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>k</mi><mo>−</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mn>2</mn></msup><mo>+</mo><mn>1</mn></mrow></mfrac><mo stretchy=\"true\" form=\"postfix\">⌉</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\#D\\ge\\left\\lceil\\frac{k^t}{t(k-1)^2+1}\\right\\rceil</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "歩幅をたくさん残す"
    ],
    [
     60,
     120,
     "十六枚のカード"
    ],
    [
     120,
     180,
     "得点ごとの箱"
    ],
    [
     180,
     240,
     "十個の玉を配る"
    ],
    [
     240,
     300,
     "必ず入る個数"
    ],
    [
     300,
     360,
     "桁と選び方"
    ],
    [
     360,
     420,
     "箱の数の公式"
    ],
    [
     420,
     480,
     "最後の問題"
    ],
    [
     480,
     540,
     "八枚を仕分ける"
    ],
    [
     540,
     600,
     "名簿の行を増やす"
    ]
   ],
   "kind": "構成の展開",
   "why": "肩の 2 にどこまで近づけるかが勝負です。球面を一枚に絞っても、歩幅の候補は十分に残るでしょうか？",
   "back": "二乗和の値ごとに分ければ、一番大きな箱には少なくとも平均個数が入ります。歩幅の個数に始点の個数を掛けたものが名簿の行数です。次で桁数を選び、どのくらい残るかを費用に直します。",
   "quote": "size",
   "videoTitle": "いちばん混んだ球面を選ぶ"
  },
  {
   "i": 60,
   "e": "E60",
   "c": "C09",
   "j": 9,
   "offset": 3600,
   "t": "三人で共有する費用を、誤差ゼロで1ビットあたり1.5に近づける",
   "ask": "何回分を頼まれても、名簿に十分な行を用意し、1回あたりの費用を1.5に近づけたい。",
   "example": "k＝2ᵗ、m＝(2k)ᵗ と選ぶと log₂ m＝t²＋t。前講の下限から名簿の行数の対数は 2t²−t−log₂ t 以上、よって 2t²−2t 以上。",
   "q": "平均費用の極限が1.5であることと、2回分で費用3が不可能なことは矛盾しますか。",
   "a": "矛盾しない。回数を増やしたときの平均の極限なので、各回数でぴったり達成する必要はない。この作り方自体には第51講の研究原稿の仮定を使っていない。",
   "old": [
    40,
    30,
    15
   ],
   "ref": "behr",
   "head": "全ての回数に対して作り、平均費用を両側から挟む",
   "df": "Aₙ を、一組の辺の積から誤差ゼロで D₃(2ⁿ) を作る最小費用とします。第13講で Aₙ≧3n/2。上からは第56〜59講を使い、k＝2ᵗ、m＝(2k)ᵗ と選びます。",
   "proof": "log₂ m＝t²＋t。箱数は t(k−1)²＋1≦tk² なので第59講から log₂( Dの要素数 )≧t²−2t−log₂t。足すと log₂(m × Dの要素数)≧2t²−t−log₂t≧2t(t−1)。最後は t≦2ᵗ から従います。¶選んだ t なら 2t(t−1)≧2(t−1)²≧n。従って任意の正整数 n に対し、全員が同じ 2ⁿ 行を残して番号を振り直せます。1辺3m種類なので構成費用は 3 log₂(3m)。例えば n＝10 なら t＝4 で、行数の対数は少なくとも24です。¶√(n/2)＋1≦t＜√(n/2)＋2 だから t/√n→1/√2、t²/n→1/2、t/n→0。両端の極限は3/2で一致します。一組・誤差ゼロのこの証明は第51講の評価を使いません。",
   "ex": "各辺の種類数を2のべきに切り上げても、極限は変わりませんか。",
   "answer": "未使用の番号を含む入力を0に写します。各辺の追加費用は ⌈log₂(3m)⌉−log₂(3m)＜1。合計の追加は3未満なので n で割ると0に収束します。",
   "tex": "t=\\lceil\\sqrt{n/2}\\rceil+1\\\\\\frac32\\le\\frac{A_n}{n}\\le\\frac{3(t^2+t+\\log_2 3)}{n}",
   "math": [
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>t</mi><mo>=</mo><mo stretchy=\"false\" form=\"prefix\">⌈</mo><msqrt><mrow><mi>n</mi><mi>/</mi><mn>2</mn></mrow></msqrt><mo stretchy=\"false\" form=\"postfix\">⌉</mo><mo>+</mo><mn>1</mn></mrow><annotation encoding=\"application/x-tex\">t=\\lceil\\sqrt{n/2}\\rceil+1</annotation></semantics></math>",
    "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mfrac><mn>3</mn><mn>2</mn></mfrac><mo>≤</mo><mfrac><msub><mi>A</mi><mi>n</mi></msub><mi>n</mi></mfrac><mo>≤</mo><mfrac><mrow><mn>3</mn><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msup><mi>t</mi><mn>2</mn></msup><mo>+</mo><mi>t</mi><mo>+</mo><msub><mo>log</mo><mn>2</mn></msub><mn>3</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><mi>n</mi></mfrac></mrow><annotation encoding=\"application/x-tex\">\\frac32\\le\\frac{A_n}{n}\\le\\frac{3(t^2+t+\\log_2 3)}{n}</annotation></semantics></math>"
   ],
   "ch": [
    0.0,
    60.0,
    120.0,
    180.0,
    240.0,
    300.0,
    360.0,
    420.0,
    480.0,
    540.0
   ],
   "sc": [
    [
     0,
     60,
     "三人のゴール"
    ],
    [
     60,
     120,
     "下からの限界"
    ],
    [
     120,
     180,
     "名簿を作る"
    ],
    [
     180,
     240,
     "二倍の回数"
    ],
    [
     240,
     300,
     "箱で失う分"
    ],
    [
     300,
     360,
     "十回分に挑戦"
    ],
    [
     360,
     420,
     "何回でも足りる理由"
    ],
    [
     420,
     480,
     "費用を割り算する"
    ],
    [
     480,
     540,
     "上と下ではさむ"
    ],
    [
     540,
     600,
     "最後の答え"
    ]
   ],
   "kind": "構成の展開",
   "why": "左に 2、右に三辺の長さ。どうして最後に 3÷2 が出てくるんでしょう？　論文の n は各辺の種類数です。ここでは作りたいビット数を n として、必要な辺を逆算します。",
   "back": "一辺1なら右の長さの和は3。原稿では共通の log n を除いて極限を取り、δ の上限 3/2 を得ます。講義では名簿を具体的に作り、一組で正確に作る平均費用も 3/2 に近づくと示しました。第16講の2ビットで等号が無理だったこととも両立します。",
   "quote": "last",
   "videoTitle": "1.5に両側から近づく"
  }
 ],
 "V": [
  {
   "title": "第1巻　数の表と矢印の世界",
   "start": 1,
   "end": 6,
   "length": 60,
   "c": "C01"
  },
  {
   "title": "第2巻　3人の札とテンソル",
   "start": 7,
   "end": 10,
   "length": 40,
   "c": "C02"
  },
  {
   "title": "第3巻　「作れない」を証明する",
   "start": 11,
   "end": 16,
   "length": 60,
   "c": "C03"
  },
  {
   "title": "第4巻・前編　1000本の矢印と誤差の予算",
   "start": 17,
   "end": 24,
   "length": 80,
   "c": "C04"
  },
  {
   "title": "第4巻・後編　961本から最小の990本へ",
   "start": 25,
   "end": 32,
   "length": 80,
   "c": "C05"
  },
  {
   "title": "第5巻　情報に値段をつける",
   "start": 33,
   "end": 40,
   "length": 80,
   "c": "C06"
  },
  {
   "title": "第6巻　同じに見えるのに違うもの",
   "start": 41,
   "end": 46,
   "length": 60,
   "c": "C07"
  },
  {
   "title": "第7巻・前編　なぜ1.49では続かないのか",
   "start": 47,
   "end": 53,
   "length": 70,
   "c": "C08"
  },
  {
   "title": "第7巻・後編　高次元の球面と究極の節約",
   "start": 54,
   "end": 60,
   "length": 70,
   "c": "C09"
  }
 ],
 "O": [
  {
   "t": "同じ四つの数で、答えが二つ？",
   "pt": "あめは22個。45個と数えたとき、何が増えたのか",
   "vt": "袋のあめは全部で何個？",
   "start": "00:00",
   "no": 1,
   "vol": 1,
   "desc": "赤い袋には赤い袋の個数だけを掛けます。算術的テンソル幾何学では、番号が合うマスだけに1を置いた表で、このルールを表します。",
   "main": [],
   "sub": [
    7
   ],
   "base": "/math50/#l1",
   "focus": "あめの個数と添字"
  },
  {
   "t": "45個で正解になるのは、どんな問題？",
   "pt": "分配法則で２つの余分な長方形を取り出す",
   "vt": "長方形を切って分配法則を作ろう",
   "start": "02:11",
   "no": 2,
   "vol": 1,
   "desc": "45個という答えは、赤と青を取り違えた組まで足すと出てきます。分配法則でその内訳を確かめるには、この講の証明を開いてください。",
   "main": [],
   "sub": [],
   "base": "/math50/#l2",
   "focus": "分配法則と余分な組"
  },
  {
   "t": "「4」とだけ書いてあったら",
   "pt": "添字を付け替えても、いつ和が変わらないか",
   "vt": "文字の右下の小さな数字「添字」",
   "start": "04:22",
   "no": 3,
   "vol": 1,
   "desc": "色の名を外したとき、何を手がかりに数の意味を区別できるでしょう。星と月の箱の例で、並べる順番の役割を確かめます。",
   "main": [],
   "sub": [
    1,
    2
   ],
   "base": "/math50/#l3",
   "focus": "成分の順序"
  },
  {
   "t": "百色あっても、足し方は一行で書ける",
   "pt": "Σの範囲と、独立に選べる番号の数",
   "vt": "Σ（シグマ）の読み方",
   "start": "06:33",
   "no": 4,
   "vol": 1,
   "desc": "100色の袋を数えるときも、同じ番号を使い回します。三人が一つの番号を共有する式で、同じ書き方を試します。",
   "main": [],
   "sub": [
    8
   ],
   "base": "/math50/#l4",
   "focus": "和の記号 Σ"
  },
  {
   "t": "論文の式に、文字が一つ増えたわけ",
   "pt": "日数をもう１つの変数にする",
   "vt": "袋の数と中身に「日数」を加える",
   "start": "08:44",
   "no": 5,
   "vol": 1,
   "desc": "日数を掛けると、同じ番号の付いた文字が三つになります。三人の札の例では、どの三つ組に1を置くかを調べます。",
   "main": [],
   "sub": [
    8
   ],
   "base": "/math50/#l5",
   "focus": "三つの量の積"
  },
  {
   "t": "余った2個を、だれが受け取る？",
   "pt": "割り算の商と余りを一意に決める",
   "vt": "22個のあめを4人で分けよう",
   "start": "10:55",
   "no": 6,
   "vol": 2,
   "desc": "「商と余りが一通りに決まるのはなぜか」を知りたいときは、この講の証明で二つの答えがあると仮定する箇所を読みます。",
   "main": [],
   "sub": [],
   "base": "/math50/v2/#l6",
   "focus": "商と余り"
  },
  {
   "t": "合計が15も違うのに、同じ答え？",
   "pt": "合同式で、かけた数を消せる条件",
   "vt": "7個と2個の共通点",
   "start": "13:06",
   "no": 7,
   "vol": 2,
   "desc": "足しても掛けても余りの関係が保たれる性質を、行列式の計算にも使います。逆元については「AIと数学の難問」のこの講で扱います。",
   "main": [],
   "sub": [
    24,
    28,
    32
   ],
   "base": "/math50/v2/#l7",
   "focus": "合同式と逆元"
  },
  {
   "t": "ぴったり敷ける、いちばん大きなタイル",
   "pt": "タイルの一辺とユークリッドの互除法",
   "vt": "床に並べられる一番大きなタイル",
   "start": "15:17",
   "no": 8,
   "vol": 2,
   "desc": "長方形をぴったり埋めるタイルから、最大公約数と互除法を学びます。第8講の証明で、余りを取っても答えが変わらない理由を確認できます。",
   "main": [],
   "sub": [],
   "base": "/math50/v2/#l8",
   "focus": "最大公約数"
  },
  {
   "t": "二つをかけたら、急に割れた",
   "pt": "素数が積を割るとき、少なくとも一方を割る",
   "vt": "積が割り切れたら、元の数も割り切れる？",
   "start": "17:28",
   "no": 9,
   "vol": 2,
   "desc": "素数が積を割り切るとき、どちらかの因数を割り切ることを第9講で証明します。",
   "main": [],
   "sub": [],
   "base": "/math50/v2/#l9",
   "focus": "素数と積の関係"
  },
  {
   "t": "72の中には、何が何枚？",
   "pt": "素因数分解は必ず終わり、順序以外は決まる",
   "vt": "72を二通りに素因数分解する",
   "start": "19:39",
   "no": 10,
   "vol": 2,
   "desc": "72を違う順で分けても素数の顔ぶれが変わらない理由は、第10講の素因数分解の証明で確かめられます。",
   "main": [],
   "sub": [],
   "base": "/math50/v2/#l10",
   "focus": "素因数分解"
  },
  {
   "t": "半分にしたのに、増えたものは？",
   "pt": "「何分のいくつ」の基準が変わるとき",
   "vt": "半分を二回続けると？",
   "start": "21:50",
   "no": 11,
   "vol": 3,
   "desc": "割合の基準をどこに取るかが共通の問いです。表の誤差を測るときは、元の表の長さを基準にします。",
   "main": [],
   "sub": [
    17,
    23,
    49
   ],
   "base": "/math50/v3/#l11",
   "focus": "割合の基準"
  },
  {
   "t": "「3回と2回」と「3回を2組」",
   "pt": "指数の足し算と、０乗の意味",
   "vt": "全部の紙を半分に切ると何枚？",
   "start": "24:01",
   "no": 12,
   "vol": 3,
   "desc": "指数を足す場面と掛ける場面を、行列式の倍数、独立な番号の組、桁数の三つの例で比べます。",
   "main": [],
   "sub": [
    28,
    35,
    57
   ],
   "base": "/math50/v3/#l12",
   "focus": "指数法則"
  },
  {
   "t": "2回押して2倍になるボタン",
   "pt": "小数で近似せずに分数乗を比べる",
   "vt": "二回で9倍にするには？",
   "start": "26:12",
   "no": 13,
   "vol": 3,
   "desc": "何乗すると元の数に戻るかを考えると、8の3分の2乗や三つの数の相乗平均を読み解けます。",
   "main": [],
   "sub": [
    38,
    41
   ],
   "base": "/math50/v3/#l13",
   "focus": "分数乗"
  },
  {
   "t": "8個の引き出しを3回で探す",
   "pt": "２択の回数と対数が一致しない場合",
   "vt": "引き出しの星を探そう",
   "start": "28:23",
   "no": 14,
   "vol": 3,
   "desc": "8個の引き出しを二択3回で探す考えを、二人が共有する番号の種類数から費用を求める計算に使います。",
   "main": [],
   "sub": [
    11
   ],
   "base": "/math50/v3/#l14",
   "focus": "二択と対数"
  },
  {
   "t": "一度しか払わない10円はどこへ行く？",
   "pt": "「いずれ必ず」を式で書く",
   "vt": "印刷は一枚いくら？",
   "start": "30:34",
   "no": 15,
   "vol": 3,
   "desc": "印刷の準備代を枚数で割ったときと同じように、一度に多くの番号をそろえると1回あたりの費用がどう変わるかを調べます。",
   "main": [
    47
   ],
   "sub": [
    50,
    52,
    53,
    60
   ],
   "base": "/math50/v3/#l15",
   "focus": "平均費用の極限"
  },
  {
   "t": "足したら、素数の札が消えた",
   "pt": "ABC予想の対象と、重複を消す積",
   "vt": "1＋8＝9に、どんな素数が隠れている？",
   "start": "32:45",
   "no": 16,
   "vol": 4,
   "desc": "同じ素数を一度だけ掛けると何がわかるかを、ABC予想の式で確かめる講です。",
   "main": [],
   "sub": [],
   "base": "/math50/v4/#l16",
   "focus": "ABC予想と根基"
  },
  {
   "t": "一つの例で、どこまで言える？",
   "pt": "一つの例は、どの主張を否定したのか",
   "vt": "1＋4374＝4375で試す",
   "start": "34:56",
   "no": 17,
   "vol": 4,
   "desc": "一つの反例で何を否定できるかを、三つの階数から答えを決められるかという問題で試します。",
   "main": [],
   "sub": [
    46
   ],
   "base": "/math50/v4/#l17",
   "focus": "反例の読み方"
  },
  {
   "t": "机の数を聞く前に、倉庫を決められる？",
   "pt": "定数を選べることと、例外が有限であること",
   "vt": "机をしまう倉庫をいつ選ぶ？",
   "start": "37:07",
   "no": 18,
   "vol": 4,
   "desc": "「どのときも使える一つの数」と「そのつど選べる数」。三角形を切り分ける場合にも、選ぶ順番が結論を変えます。",
   "main": [],
   "sub": [
    33
   ],
   "base": "/math50/v4/#l18",
   "focus": "ABC予想の定数と例外"
  },
  {
   "t": "指数の1に、なぜ少し足すの？",
   "pt": "指数１ではどんな固定倍率も破れる",
   "vt": "指数をちょうど1にしたら？",
   "start": "39:18",
   "no": 19,
   "vol": 4,
   "desc": "ABC予想の指数をちょうど1にすると、どんな例が困るのかを第19講の証明で追えます。",
   "main": [],
   "sub": [],
   "base": "/math50/v4/#l19",
   "focus": "ABC予想の指数"
  },
  {
   "t": "桁を書き切れない数も、使える",
   "pt": "研究原稿の明示的な上界から何が従うか",
   "vt": "OpenAIの研究原稿に登場する式",
   "start": "41:29",
   "no": 20,
   "vol": 4,
   "desc": "ABC予想でどの大きさの数まで調べればよいのか、原稿に書かれた上限の読み方を扱います。",
   "main": [],
   "sub": [],
   "base": "/math50/v4/#l20",
   "focus": "ABC予想の上限"
  },
  {
   "t": "昨日は同じ500円だったのに",
   "pt": "レシートから買い物を復元できるか",
   "vt": "同じ500円。何を買った？",
   "start": "43:40",
   "no": 21,
   "vol": 5,
   "desc": "レシートが同額でも中身は違うかもしれません。同じ合計のあめ、同じ階数の表にも、同じ問いを立てられます。",
   "main": [
    1,
    2
   ],
   "sub": [
    46
   ],
   "base": "/math50/v5/#l21",
   "focus": "合計からの復元"
  },
  {
   "t": "斜めにしか進めなくても、真横に行ける？",
   "pt": "行き方が存在することと、ただ一つに決まること",
   "vt": "右に3、上に2。方眼紙の上を動こう",
   "start": "45:51",
   "no": 22,
   "vol": 5,
   "desc": "斜めの二方向から元の移動を復元します。ボタンを押す回数にどんな数を許すかで、行ける場所が変わります。",
   "main": [
    3,
    4
   ],
   "sub": [
    5,
    6,
    25
   ],
   "base": "/math50/v5/#l22",
   "focus": "基底と座標"
  },
  {
   "t": "袋を開けずに、点数がわかる",
   "pt": "変換を続けると、なぜ行列の積になるのか",
   "vt": "袋をあめとシールに換える機械",
   "start": "48:02",
   "no": 23,
   "vol": 5,
   "desc": "入力ごとの点数を列にすると、操作を続けて行った結果も求められます。一人分の札を点数に替える計算へ進みます。",
   "main": [
    5
   ],
   "sub": [
    15
   ],
   "base": "/math50/v5/#l23",
   "focus": "行列の積"
  },
  {
   "t": "ボタンは三つ。自由に決められる数は？",
   "pt": "３つの窓のうち、自由なのは２つ",
   "vt": "三つのボタンと三つの窓",
   "start": "50:13",
   "no": 24,
   "vol": 5,
   "desc": "ボタンの数と独立に動かせる方向の数を比べます。この違いが、三人で番号をそろえるのに必要な材料の下限を与えます。",
   "main": [
    6
   ],
   "sub": [
    12,
    14,
    22,
    26,
    42
   ],
   "base": "/math50/v5/#l24",
   "focus": "行列の階数"
  },
  {
   "t": "番号が合うときだけ1を置く",
   "pt": "２人で共有する札の最小種類数が階数になる理由",
   "vt": "二人に同じ番号を渡す",
   "start": "52:24",
   "no": 25,
   "vol": 5,
   "desc": "同じ番号だけを選ぶ単位行列が出発点です。任意の行列を階数に応じて分解する証明は「AIと数学の難問」第25講にあります。",
   "main": [
    7
   ],
   "sub": [
    9
   ],
   "base": "/math50/v5/#l25",
   "focus": "単位行列と階数分解"
  },
  {
   "t": "2倍にしたら、どうして4倍？",
   "pt": "なぜ両方を２倍にすると４倍になるのか",
   "vt": "三人に同じ番号を渡せる？",
   "start": "54:35",
   "no": 26,
   "vol": 6,
   "desc": "番号の合う項だけを残す仕組みを、二人と三人の表で比べます。片方ずつ入力を固定する「双線形性」は第26講で確かめられます。",
   "main": [],
   "sub": [
    7,
    8
   ],
   "base": "/math50/v6/#l26",
   "focus": "双線形性"
  },
  {
   "t": "三つ目の番号を、どこに書こう",
   "pt": "３次元の表と三重線形形式を往復する",
   "vt": "二日間と三日間で何個配る？",
   "start": "56:46",
   "no": 27,
   "vol": 6,
   "desc": "三人の札を立体の表に記録し、次に一人分を行、残り二人分を列に並べ直して階数を調べます。",
   "main": [
    8
   ],
   "sub": [
    10
   ],
   "base": "/math50/v6/#l27",
   "focus": "テンソルと三重線形形式"
  },
  {
   "t": "全員に配る札がなくても、そろえられる？",
   "pt": "両隣とだけ共有して、３人の番号をそろえる",
   "vt": "隣どうしを二本の線でつなぐ",
   "start": "58:57",
   "no": 28,
   "vol": 6,
   "desc": "二本の辺から三人の一致を作ります。まず中央の人だけが番号を比べる例を試し、最後に三人がそれぞれ名簿を調べる例に進めます。",
   "main": [
    9,
    35
   ],
   "sub": [
    16,
    48,
    54,
    55,
    56
   ],
   "base": "/math50/v6/#l28",
   "focus": "二人ずつの番号共有"
  },
  {
   "t": "番号を何種類、どれだけ離れた場所で使う？",
   "pt": "線に払う費用と３人で共有する番号の重み",
   "vt": "輪ゴムで測る三人の距離",
   "start": "1:01:08",
   "no": 29,
   "vol": 6,
   "desc": "何種類の番号を使うかと、誰がその番号を共有するかを分けます。対数で種類数を、半周長で配置の広がりを測ります。",
   "main": [
    11,
    36
   ],
   "sub": [
    13,
    38
   ],
   "base": "/math50/v6/#l29",
   "focus": "番号の共有費用"
  },
  {
   "t": "一人ずつ別の部屋に移す",
   "pt": "３つの切断から分かる限界と、あと一歩",
   "vt": "一人と二人に分けて行列にする",
   "start": "1:03:19",
   "no": 30,
   "vol": 6,
   "desc": "三人を一人ずつ別室に移すと、2ビット分に必要な費用は3以上です。ちょうど3で作れるかを、表の階数が偶数になる性質から決着させます。",
   "main": [
    10,
    12,
    13,
    14,
    15,
    16
   ],
   "sub": [
    33,
    42,
    44,
    60
   ],
   "base": "/math50/v6/#l30",
   "focus": "三角形の切断と階数"
  },
  {
   "t": "どちらの写し間違いが大きい？",
   "pt": "100マスの誤差に３通りの点数を付ける",
   "vt": "百マスの答え、どちらが正確？",
   "start": "1:05:30",
   "no": 31,
   "vol": 7,
   "desc": "マスごとのずれを二乗して足すところから、表全体の距離と誤差の予算を定めます。",
   "main": [
    17,
    18,
    19
   ],
   "sub": [
    48
   ],
   "base": "/math50/v7/#l31",
   "focus": "フロベニウスノルム"
  },
  {
   "t": "斜めに一本残せば、二つとも救える？",
   "pt": "階数を１つ失うと二乗誤差が最低１増える",
   "vt": "二本の列を矢印で描く",
   "start": "1:07:41",
   "no": 32,
   "vol": 7,
   "desc": "一本の斜めの線で二方向を残せるかを調べます。次に、同じ考えを1000方向に広げて失う本数を数えます。",
   "main": [
    20,
    21,
    22,
    23
   ],
   "sub": [
    18,
    27,
    58
   ],
   "base": "/math50/v7/#l32",
   "focus": "直交射影と近似"
  },
  {
   "t": "とても大きいのに、見えないずれ",
   "pt": "大きな整数倍のずれと、小さなずれを別々に置く",
   "vt": "１と257が両方正解？",
   "start": "1:09:52",
   "no": 33,
   "vol": 7,
   "desc": "余りを変えない大きなずれと、長さが小さいずれを区別します。行列の例を試した後で、多くの表を束ねた場合の条件を読みます。",
   "main": [
    24
   ],
   "sub": [
    31,
    49
   ],
   "base": "/math50/v7/#l33",
   "focus": "二種類の誤差"
  },
  {
   "t": "小さくて、大きな倍数にもなる数は？",
   "pt": "ゼロでない小行列式を選び、その大きさを抑える",
   "vt": "64以内に128の倍数を探す",
   "start": "1:12:03",
   "no": 34,
   "vol": 7,
   "desc": "行列式を上から押さえる長さの条件と、下から押さえる倍数の条件を組み合わせます。",
   "main": [
    25,
    26,
    27,
    28
   ],
   "sub": [
    29,
    30,
    32
   ],
   "base": "/math50/v7/#l34",
   "focus": "行列式と倍数"
  },
  {
   "t": "「少なくとも961本」なら、961本で作れる？",
   "pt": "「少なくとも961本」を詰めると、最小値は990本",
   "vt": "二種類のずれを同時に許す",
   "start": "1:14:14",
   "no": 35,
   "vol": 7,
   "desc": "「少なくとも961本」と「990本が最小」の間を埋めます。半整数刻みなら、誤差のあるマスが40個以下になることが決め手です。",
   "main": [
    29,
    30,
    31,
    32
   ],
   "sub": [
    23,
    24
   ],
   "base": "/math50/v7/#l35",
   "focus": "単位行列の近似と最小階数"
  },
  {
   "t": "三回とも勝ったのは、同じ人？",
   "pt": "どの切断でも高い階数があれば十分か",
   "vt": "三人で同じ番号を持つには？",
   "start": "1:16:25",
   "no": 36,
   "vol": 8,
   "desc": "三方向のそれぞれに勝者がいても、同じ一人が三回勝つとは限りません。この違いを三本の線で確かめます。",
   "main": [
    33
   ],
   "sub": [],
   "base": "/math50/v8/#l36",
   "focus": "切断ごとの必要条件"
  },
  {
   "t": "1と−1をしまったら、中身は消える？",
   "pt": "普通の和を直和から作る",
   "vt": "１とマイナス１をどう並べる？",
   "start": "1:18:36",
   "no": 37,
   "vol": 8,
   "desc": "別々の場所に記録を残す直和と、同じマスに重ねる和を区別します。さらに二つの番号を組にする積と比べます。",
   "main": [
    34
   ],
   "sub": [
    35,
    37,
    40,
    43
   ],
   "base": "/math50/v8/#l37",
   "focus": "和と直和"
  },
  {
   "t": "同じ8通り。二人と三人で、お代はいくら？",
   "pt": "代金を返す関数に何を要求するか",
   "vt": "ひもの代金を決める",
   "start": "1:20:47",
   "no": 38,
   "vol": 8,
   "desc": "同じ8種類でも共有者が二人か三人かで評価がどう変わるかを、論文から使う定理と、そこから導く計算に分けて読みます。",
   "main": [
    37,
    38,
    39
   ],
   "sub": [
    36,
    40,
    41,
    45,
    51
   ],
   "base": "/math50/v8/#l38",
   "focus": "共有情報の評価"
  },
  {
   "t": "足す数を増やせば、どこまでも安くなる？",
   "pt": "足した項のうち、一番高い項をどう見つけるか",
   "vt": "八つのうち一番高い組を探す",
   "start": "1:22:58",
   "no": 39,
   "vol": 8,
   "desc": "多くの材料を足したとき、最大費用のほかにどれだけ上乗せされるのかを調べ、それを回数で割って比べます。",
   "main": [
    40,
    50
   ],
   "sub": [
    39,
    45,
    52
   ],
   "base": "/math50/v8/#l39",
   "focus": "材料の最大費用"
  },
  {
   "t": "たった0.01の差を、どうやって見分ける？",
   "pt": "1.49では足りない。では1.5には近づけるか",
   "vt": "1.49で作り続けられる？",
   "start": "1:25:09",
   "no": 40,
   "vol": 8,
   "desc": "第53講で1.49以下が続かない理由を確かめ、第54〜60講で誤差を出さずに平均費用を1.5に近づける名簿を作ります。",
   "main": [
    48,
    49,
    51,
    52,
    53,
    54,
    55,
    56,
    57,
    58,
    59,
    60
   ],
   "sub": [
    47,
    50
   ],
   "base": "/math50/v8/#l40",
   "focus": "1ビットあたりの費用"
  },
  {
   "t": "二人で測っても、三人の広がりは決まらない",
   "pt": "２点間の距離だけで、３点の広がりは決まるか",
   "vt": "３本のくいの広がりは？",
   "start": "1:27:20",
   "no": 41,
   "vol": 9,
   "desc": "三人の広がりを一つの数で測る方法を比べます。平面で使う半周長の計算に進めます。",
   "main": [],
   "sub": [
    36
   ],
   "base": "/math50/v9/#l41",
   "focus": "三人の広がり"
  },
  {
   "t": "中継の人を消すと、何が壊れる？",
   "pt": "影の幅なら、中継しても短くならない",
   "vt": "影の両端を探す",
   "start": "1:29:31",
   "no": 42,
   "vol": 9,
   "desc": "中継点を通ると影の長さはどう変わるかを考えます。番号を共有する費用に半周長が現れる理由につながります。",
   "main": [],
   "sub": [
    36
   ],
   "base": "/math50/v9/#l42",
   "focus": "中継点と影の幅"
  },
  {
   "t": "一周すると、影はちょうど一往復？",
   "pt": "凸包を一周したとき、影の道のりはなぜ幅の２倍か",
   "vt": "影は何往復する？",
   "start": "1:31:42",
   "no": 43,
   "vol": 9,
   "desc": "輪郭を一周する影の移動距離を調べます。これを使って、番号の共有で使う半周長の意味を考えます。",
   "main": [],
   "sub": [
    36
   ],
   "base": "/math50/v9/#l43",
   "focus": "凸包と影"
  },
  {
   "t": "どの方向を向いた棒にも公平なものさし",
   "pt": "影を全方向で平均し、半周長を復元する",
   "vt": "棒を回すと困ること",
   "start": "1:33:53",
   "no": 44,
   "vol": 9,
   "desc": "全方向で影の幅を平均すると、半周長と結び付く理由を第44講で導きます。三人の共有費用では、その半周長を使います。",
   "main": [],
   "sub": [
    36
   ],
   "base": "/math50/v9/#l44",
   "focus": "半周長の復元"
  },
  {
   "t": "一見うまくいく式を、一度壊してみよう",
   "pt": "３つの階数の幾何平均はどの規則を破るか",
   "vt": "論文のものさしを自分で作る",
   "start": "1:36:04",
   "no": 45,
   "vol": 9,
   "desc": "三つの階数の相乗平均が失敗する例から進み、三つの階数だけを使うどんな式でも答えを復元できないことを示します。",
   "main": [
    41,
    42,
    43,
    44,
    45,
    46
   ],
   "sub": [],
   "base": "/math50/v9/#l45",
   "focus": "階数の相乗平均"
  },
  {
   "t": "果汁が0杯のとき、割合はどこへ行く？",
   "pt": "分数と無限遠点を一つの集合に入れる",
   "vt": "水と果汁、どちらが濃い？",
   "start": "1:38:15",
   "no": 46,
   "vol": 10,
   "desc": "この講の「射影直線」は分数を扱うためのものです。算術的テンソル幾何学で矢印を直線に下ろす「直交射影」とは意味が違います。",
   "main": [],
   "sub": [],
   "base": "/math50/v10/#l46",
   "focus": "射影直線"
  },
  {
   "t": "3＋125＝128を、三つの目印で読む",
   "pt": "どの素数で３つの目印のどれかに当たるか",
   "vt": "３＋125＝128を一つの点に",
   "start": "1:40:26",
   "no": 47,
   "vol": 10,
   "desc": "3＋125＝128を、素数と射影直線の三つの目印に結び付ける講です。",
   "main": [],
   "sub": [],
   "base": "/math50/v10/#l47",
   "focus": "素数と三つの目印"
  },
  {
   "t": "同じくらいの分数なのに、高さが違う？",
   "pt": "高さの不等式を ABC の形に直す",
   "vt": "半分に近い二つの分数",
   "start": "1:42:37",
   "no": 48,
   "vol": 10,
   "desc": "分数の大きさを測る「高さ」からABC予想の式へ進みます。第48講の証明で途中式をたどれます。",
   "main": [],
   "sub": [],
   "base": "/math50/v10/#l48",
   "focus": "高さとABC予想"
  },
  {
   "t": "等式が合っていても、反例になるとは限らない",
   "pt": "ビール予想で「候補が有限」と「反例なし」の間に何があるか",
   "vt": "３の３乗と６の３乗の和",
   "start": "1:44:48",
   "no": 49,
   "vol": 10,
   "desc": "ビール予想の反例の候補を有限個に絞ることと、全てを排除することの違いを調べます。",
   "main": [],
   "sub": [],
   "base": "/math50/v10/#l49",
   "focus": "ビール予想"
  },
  {
   "t": "「証明できた」の主語と範囲を読む",
   "pt": "Leanの空欄はどのファイルにあるのか",
   "vt": "AIの証明に空欄？",
   "start": "1:46:59",
   "no": 50,
   "vol": 10,
   "desc": "ビール予想の問題文とLeanの証明を照らし合わせます。第三者の検査記録がどの主張についてのものかを確かめるには、第50講の出典を開いてください。",
   "main": [],
   "sub": [],
   "base": "/math50/v10/#l50",
   "focus": "Leanによるビール予想の検証"
  }
 ],
 "R": {
  "intro": [
   [
    "168-173"
   ],
   "準備",
   "各点での線形写像を読むための準備です。あめの個数やボタンの例は教材での具体化です。"
  ],
  "diag": [
   [
    "175-192"
   ],
   "定義",
   "共有する添字と対角テンソルの定義。2人の場合は単位行列です。"
  ],
  "local": [
   [
    "591-607"
   ],
   "定義",
   "各点に作用する線形写像と共通番号の定義。中央での比較は教材の構成です。"
  ],
  "cut": [
   [
    "434-455"
   ],
   "導出",
   "平坦化の階数は切断を横切る番号の種類数の積です。正三角形への適用を展開しました。"
  ],
  "weight": [
   [
    "157-161",
    "175-193"
   ],
   "定義",
   "平面の凸包の半周長、共有する番号の重みと辺の費用です。"
  ],
  "extra": [
   [
    "434-455",
    "593-599"
   ],
   "教材の証明",
   "原稿の切断階数と制限を使います。費用3を排除する採点の証明は「AIと数学の難問」第30講の数学補足によります。"
  ],
  "norm": [
   [
    "195-204"
   ],
   "準備",
   "成分を並べたユークリッド長の定義に対応します。"
  ],
  "proj": [
   [
    "478-489"
   ],
   "別証明",
   "原稿は核の正規直交基底で評価します。教材では列空間への射影から同じ評価を証明します。"
  ],
  "two": [
   [
    "457-475"
   ],
   "特殊化",
   "階数の二誤差定理で r＝1000、b＝1、q＝99、ε＝0.1 とした設定です。原稿の E をここでは L と書きます。"
  ],
  "minor": [
   [
    "491-510"
   ],
   "準備",
   "非零小行列式を取り、上から評価する箇所です。教材では列の長さによる評価を準備します。"
  ],
  "div": [
   [
    "491-503"
   ],
   "導出",
   "行列式の多重線形性と倍数条件。教材では行と列を入れ替えて読みます。"
  ],
  "bound": [
   [
    "491-518"
   ],
   "教材の証明",
   "小行列式を両側から挟む考え方を使います。980列を選ぶ数値計算は教材のものです。"
  ],
  "sharp": [
   [
    "457-475",
    "491-518"
   ],
   "教材の証明",
   "半整数刻みから40マスに絞る強化は「AIと数学の難問」第35講の補足です。原稿の一般式と最小990の証明を区別します。"
  ],
  "sum": [
   [
    "289-301"
   ],
   "導出",
   "各項の直和を共通の出力へ制限して、組数による上乗せを評価します。"
  ],
  "direct": [
   [
    "593-602",
    "294-300"
   ],
   "定義",
   "直和では各点で区画を分けます。直和から普通の和への制限も参照してください。"
  ],
  "product": [
   [
    "593-607"
   ],
   "定義",
   "積の因子を点ごとにまとめる約束と共有番号の定義です。"
  ],
  "phi": [
   [
    "234-249",
    "609-616"
   ],
   "定義",
   "スペクトル点の規則と、配置を使って対数を取った H の関係です。"
  ],
  "exist": [
   [
    "234-249"
   ],
   "引用定理",
   "平面全体で整合する族の存在を使用します。ここで証明するのは、与えられた規則からの値の計算です。"
  ],
  "sup": [
   [
    "250-255"
   ],
   "定義",
   "平面の全ての整合する族について点ごとの上限を取ります。共有番号の積では全て同じ値になります。"
  ],
  "candidate": [
   [
    "240-244",
    "609-616"
   ],
   "教材の反例",
   "原稿が要求する規則を、「AIと数学の難問」第45講の相乗平均の候補で試します。原稿がこの候補を採用しているわけではありません。"
  ],
  "counter": [
   [
    "303-334"
   ],
   "原稿の反例",
   "全ての切断階数が一致する2表と評価の差。d＝64 での比較は教材の具体例です。"
  ],
  "limit": [
   [
    "279-293"
   ],
   "準備",
   "1回あたりの評価へ移る極限の準備です。印刷代は教材の例です。"
  ],
  "power": [
   [
    "175-188",
    "279-293"
   ],
   "特殊化",
   "1ビットの対角表を n 回使う例に、重みと全成分数の式を適用します。"
  ],
  "err": [
   [
    "253-268",
    "279-288"
   ],
   "仮定",
   "固定した共有番号の積の反復、成分の二つの刻み、相対ノルムの条件です。"
  ],
  "theorem": [
   [
    "234-268"
   ],
   "引用定理",
   "平面の二誤差評価を原稿から借ります。ここでは単位正三角形に代入した後の不等式を導きます。"
  ],
  "cor": [
   [
    "279-307"
   ],
   "系と導出",
   "1回あたりの下限についての系です。第51講で借りた評価と、組数による上乗せを組み合わせます。"
  ],
  "behr": [
   [
    "887-907",
    "7957-7961"
   ],
   "構成の展開",
   "原稿は3本の辺から対角表を取り出す構成を先行研究に帰しています。名簿と球面による具体化は「AIと数学の難問」第40講の数学補足に沿っています。"
  ]
 },
 "src": "https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex",
 "quotes": {
  "xy": [
   "134",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>x</mi><mn>1</mn></msub><msub><mi>y</mi><mn>1</mn></msub><mo>+</mo><msub><mi>x</mi><mn>2</mn></msub><msub><mi>y</mi><mn>2</mn></msub></mrow><annotation encoding=\"application/x-tex\">x_1y_1+x_2y_2</annotation></semantics></math>"
  ],
  "map": [
   "169-170",
   "<span lang=\"en\">a separate linear map at each point</span>"
  ],
  "le": [
   "594-596",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>X</mi><mo>≤</mo><mi>Y</mi></mrow><annotation encoding=\"application/x-tex\">X\\le Y</annotation></semantics></math>"
  ],
  "xwy": [
   "135",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>x</mi><mn>1</mn></msub><msub><mi>w</mi><mn>1</mn></msub><msub><mi>y</mi><mn>1</mn></msub><mo>+</mo><msub><mi>x</mi><mn>2</mn></msub><msub><mi>w</mi><mn>2</mn></msub><msub><mi>y</mi><mn>2</mn></msub></mrow><annotation encoding=\"application/x-tex\">x_1w_1y_1+x_2w_2y_2</annotation></semantics></math>"
  ],
  "diag": [
   "177-179",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>D</mi><mi>I</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>j</mi><mo>=</mo><mn>1</mn></mrow><mi>d</mi></msubsup><msub><mo>⨂</mo><mrow><mi>x</mi><mo>∈</mo><mi>I</mi></mrow></msub><msub><mi>e</mi><mi>j</mi></msub></mrow><annotation encoding=\"application/x-tex\">D_I(d)=\\sum_{j=1}^d\\bigotimes_{x\\in I} e_j</annotation></semantics></math>"
  ],
  "log": [
   "190-192",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>D</mi><mi>I</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mo>log</mo><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">w(D_I(d))=\\log d</annotation></semantics></math>"
  ],
  "cut": [
   "440-443",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>r</mi><mo>=</mo><msub><mo>∏</mo><mtable><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mrow><mi>ν</mi><mo>:</mo><mspace width=\"0.222em\"></mspace><msub><mi>I</mi><mi>ν</mi></msub><mo>∩</mo><msub><mi>S</mi><mn>1</mn></msub><mo>≠</mo><mi>⌀</mi><mo>,</mo></mrow></mtd></mtr><mtr><mtd columnalign=\"center\" style=\"text-align: center\"><mrow><msub><mi>I</mi><mi>ν</mi></msub><mo>∩</mo><msub><mi>S</mi><mn>2</mn></msub><mo>≠</mo><mi>⌀</mi></mrow></mtd></mtr></mtable></msub><msub><mi>d</mi><mi>ν</mi></msub></mrow><annotation encoding=\"application/x-tex\">r=\\prod_{\\substack{\\nu:\\ I_\\nu\\cap S_1\\ne\\varnothing,\\\\ I_\\nu\\cap S_2\\ne\\varnothing}}d_\\nu</annotation></semantics></math>"
  ],
  "tri": [
   "303-305",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mn>3</mn><mi>n</mi><mi>/</mi><mn>2</mn><mo>−</mo><mi>o</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>n</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">3n/2-o(n)</annotation></semantics></math>"
  ],
  "abc": [
   "206-208",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mo>∑</mo><mrow><mi>i</mi><mo>,</mo><mi>j</mi><mo>,</mo><mi>k</mi></mrow></msub><msub><mi>a</mi><mrow><mi>i</mi><mi>j</mi></mrow></msub><msub><mi>b</mi><mrow><mi>j</mi><mi>k</mi></mrow></msub><msub><mi>c</mi><mrow><mi>k</mi><mi>i</mi></mrow></msub></mrow><annotation encoding=\"application/x-tex\">\\sum_{i,j,k}a_{ij}b_{jk}c_{ki}</annotation></semantics></math>"
  ],
  "goal": [
   "312",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>Y</mi><mo>=</mo><msub><mi>D</mi><mrow><mo stretchy=\"false\" form=\"prefix\">{</mo><mi>x</mi><mo>,</mo><mi>w</mi><mo>,</mo><mi>y</mi><mo stretchy=\"false\" form=\"postfix\">}</mo></mrow></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">Y=D_{\\{x,w,y\\}}(d)</annotation></semantics></math>"
  ],
  "eps": [
   "461-463",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>E</mi><msub><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi></msub><mo>≤</mo><mi>ϵ</mi><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>Y</mi><msub><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi></msub></mrow><annotation encoding=\"application/x-tex\">\\|E\\|_F\\le\\epsilon\\|Y\\|_F</annotation></semantics></math>"
  ],
  "bb": [
   "485-486",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>B</mi><mo>=</mo><msub><mi>Z</mi><mn>0</mn></msub><mo>+</mo><msub><mi>G</mi><mn>0</mn></msub><mo>=</mo><msub><mi>I</mi><mi>r</mi></msub><mo>−</mo><msub><mi>E</mi><mn>0</mn></msub></mrow><annotation encoding=\"application/x-tex\">B=Z_0+G_0=I_r-E_0</annotation></semantics></math>"
  ],
  "eps2": [
   "485",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"postfix\">∥</mo><msub><mi>E</mi><mn>0</mn></msub><msubsup><mo stretchy=\"false\" form=\"postfix\">∥</mo><mi>F</mi><mn>2</mn></msubsup><mo>≤</mo><msup><mi>ϵ</mi><mn>2</mn></msup><mi>r</mi></mrow><annotation encoding=\"application/x-tex\">\\|E_0\\|_F^2\\le\\epsilon^2r</annotation></semantics></math>"
  ],
  "low": [
   "486-489",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>s</mi><mo>≥</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>−</mo><msup><mi>ϵ</mi><mn>2</mn></msup><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>r</mi><mo>&gt;</mo><mn>0</mn></mrow><annotation encoding=\"application/x-tex\">s\\ge(1-\\epsilon^2)r&gt;0</annotation></semantics></math>"
  ],
  "ge": [
   "461-463",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>Y</mi><mo>=</mo><mi>Z</mi><mo>+</mo><mi>G</mi><mo>+</mo><mi>E</mi></mrow><annotation encoding=\"application/x-tex\">Y=Z+G+E</annotation></semantics></math>"
  ],
  "minor": [
   "493",
   "<span lang=\"en\">a nonzero minor</span>"
  ],
  "hi": [
   "510",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">|</mo><mi>D</mi><mo stretchy=\"false\" form=\"postfix\">|</mo><mo>≤</mo><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>+</mo><mi>ϵ</mi><msqrt><mrow><mi>r</mi><mi>/</mi><mi>s</mi></mrow></msqrt><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>s</mi></msup></mrow><annotation encoding=\"application/x-tex\">\\lvert D\\rvert\\le(1+\\epsilon\\sqrt{r/s})^s</annotation></semantics></math>"
  ],
  "lo": [
   "502",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mo stretchy=\"false\" form=\"prefix\">|</mo><mi>D</mi><mo stretchy=\"false\" form=\"postfix\">|</mo><mo>≥</mo><msup><mn>2</mn><mrow><mi>q</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>s</mi><mo>−</mo><mi>R</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>−</mo><mi>b</mi><mi>R</mi></mrow></msup></mrow><annotation encoding=\"application/x-tex\">\\lvert D\\rvert\\ge 2^{q(s-R)-bR}</annotation></semantics></math>"
  ],
  "half": [
   "265-267",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mn>2</mn><mrow><mi>−</mi><mi>b</mi></mrow></msup><mi>ℤ</mi></mrow><annotation encoding=\"application/x-tex\">2^{-b}\\mathbb Z</annotation></semantics></math>"
  ],
  "grid": [
   "461-462",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>G</mi><mo>∈</mo><msup><mn>2</mn><mi>q</mi></msup><mi>ℤ</mi></mrow><annotation encoding=\"application/x-tex\">G\\in 2^q\\mathbb Z</annotation></semantics></math>"
  ],
  "plus": [
   "597-598",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>X</mi><mo>⊕</mo><mi>Y</mi></mrow><annotation encoding=\"application/x-tex\">X\\oplus Y</annotation></semantics></math>"
  ],
  "pow": [
   "599",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mi>X</mi><mi>n</mi></msup><mo>=</mo><msup><mi>X</mi><mrow><mi>⊗</mi><mi>n</mi></mrow></msup></mrow><annotation encoding=\"application/x-tex\">X^n=X^{\\otimes n}</annotation></semantics></math>"
  ],
  "weight": [
   "182-183",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msub><mo>∑</mo><mi>ν</mi></msub><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>I</mi><mi>ν</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>log</mo><msub><mi>d</mi><mi>ν</mi></msub></mrow><annotation encoding=\"application/x-tex\">w(Y)=\\sum_\\nu\\Delta(I_\\nu)\\log d_\\nu</annotation></semantics></math>"
  ],
  "phi": [
   "240",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>S</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>log</mo><msub><mi>φ</mi><mi>S</mi></msub></mrow><annotation encoding=\"application/x-tex\">\\Delta(S)\\log\\varphi_S</annotation></semantics></math>"
  ],
  "lift": [
   "247-248",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>φ</mi><mi>S</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>V</mi><mo>⊗</mo><msub><mn>𝟏</mn><mrow><mi>S</mi><mo>\\</mo><mi>I</mi></mrow></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><msub><mi>φ</mi><mi>I</mi></msub><msup><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>V</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>I</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>/</mi><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>S</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow></msup></mrow><annotation encoding=\"application/x-tex\">\\varphi_S(V\\otimes{\\mathbf 1}_{S\\setminus I})=\\varphi_I(V)^{\\Delta(I)/\\Delta(S)}</annotation></semantics></math>"
  ],
  "sup": [
   "250-251",
   "<span lang=\"en\">pointwise supremum</span>"
  ],
  "sum": [
   "294-299",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>S</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>log</mo><mi>m</mi></mrow><annotation encoding=\"application/x-tex\">\\Delta(S)\\log m</annotation></semantics></math>"
  ],
  "H": [
   "238",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>H</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>D</mi><mi>I</mi></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>I</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>log</mo><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">H(D_I(d))=\\Delta(I)\\log d</annotation></semantics></math>"
  ],
  "mult": [
   "242",
   "<span lang=\"en\">multiplicative under tensor products</span>"
  ],
  "add": [
   "243",
   "<span lang=\"en\">additive on direct sums</span>"
  ],
  "U": [
   "314-316",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>U</mi><mo>=</mo><msubsup><mo>∑</mo><mrow><mi>j</mi><mo>=</mo><mn>2</mn></mrow><mi>d</mi></msubsup><mo minsize=\"1.2\" maxsize=\"1.2\" stretchy=\"false\" form=\"prefix\">(</mo><msub><mi>e</mi><mn>1</mn></msub><mo>⊗</mo><msub><mi>e</mi><mi>j</mi></msub><mo>⊗</mo><msub><mi>e</mi><mi>j</mi></msub></mrow><annotation encoding=\"application/x-tex\">U=\\sum_{j=2}^d\\big(e_1\\otimes e_j\\otimes e_j</annotation></semantics></math><math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow></mrow><mo>+</mo><msub><mi>e</mi><mi>j</mi></msub><mo>⊗</mo><msub><mi>e</mi><mn>1</mn></msub><mo>⊗</mo><msub><mi>e</mi><mi>j</mi></msub><mo>+</mo><msub><mi>e</mi><mi>j</mi></msub><mo>⊗</mo><msub><mi>e</mi><mi>j</mi></msub><mo>⊗</mo><msub><mi>e</mi><mn>1</mn></msub><mo minsize=\"1.2\" maxsize=\"1.2\" stretchy=\"false\" form=\"postfix\">)</mo></mrow><annotation encoding=\"application/x-tex\">{}+e_j\\otimes e_1\\otimes e_j+e_j\\otimes e_j\\otimes e_1\\big)</annotation></semantics></math>"
  ],
  "diff": [
   "327-328",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>U</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>≤</mo><msub><mo>log</mo><mn>2</mn></msub><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>d</mi><mo>−</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mfrac><mn>3</mn><mn>2</mn></mfrac><msub><mo>log</mo><mn>2</mn></msub><mn>3</mn></mrow><annotation encoding=\"application/x-tex\">\\mathcal P(U)\\le\\log_2(d-1)+\\frac32\\log_2 3</annotation></semantics></math><math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>=</mo><mfrac><mn>3</mn><mn>2</mn></mfrac><msub><mo>log</mo><mn>2</mn></msub><mi>d</mi></mrow><annotation encoding=\"application/x-tex\">w(Y)=\\frac32\\log_2 d</annotation></semantics></math>"
  ],
  "wire": [
   "285-287",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mi>n</mi><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>−</mo><mi>o</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>n</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">nw(Y)-o(n)</annotation></semantics></math>"
  ],
  "entry": [
   "290",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mi>D</mi><msup><mi>Y</mi><mrow><mi>⊗</mi><mi>n</mi></mrow></msup></msub><mo>=</mo><msubsup><mi>D</mi><mi>Y</mi><mi>n</mi></msubsup></mrow><annotation encoding=\"application/x-tex\">D_{Y^{\\otimes n}}=D_Y^n</annotation></semantics></math>"
  ],
  "error": [
   "197",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msup><mi>Y</mi><mrow><mi>⊗</mi><mi>n</mi></mrow></msup><mo>=</mo><msub><mi>Z</mi><mi>n</mi></msub><mo>+</mo><msub><mi>G</mi><mi>n</mi></msub><mo>+</mo><msub><mi>L</mi><mi>n</mi></msub></mrow><annotation encoding=\"application/x-tex\">Y^{\\otimes n}=Z_n+G_n+L_n</annotation></semantics></math>"
  ],
  "count": [
   "198",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><msup><mn>2</mn><mrow><mi>o</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>n</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow></msup><annotation encoding=\"application/x-tex\">2^{o(n)}</annotation></semantics></math>"
  ],
  "bound": [
   "261-263",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo>−</mo><mi>α</mi><mo>−</mo><mi>β</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>−</mo><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Z</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">(1-\\alpha-\\beta)(\\mathcal P(Y)-\\mathcal P(Z))</annotation></semantics></math><math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow></mrow><mo>≤</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>α</mi><mo>+</mo><mi>β</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>diam</mo><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>S</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>log</mo><msub><mi>D</mi><mi>Y</mi></msub></mrow><annotation encoding=\"application/x-tex\">{}\\le(\\alpha+\\beta)\\operatorname{diam}(S)\\log D_Y</annotation></semantics></math><math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow></mrow><mo>+</mo><mi>Δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>S</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>log</mo><mn>3</mn></mrow><annotation encoding=\"application/x-tex\">{}+\\Delta(S)\\log 3</annotation></semantics></math>"
  ],
  "lim": [
   "284",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><msub><mo>liminf</mo><mi>n</mi></msub><mi>𝒫</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><msub><mi>Z</mi><mi>n</mi></msub><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>/</mi><mi>n</mi><mo>≥</mo><mi>w</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>Y</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">\\liminf_n\\mathcal P(Z_n)/n\\ge w(Y)</annotation></semantics></math>"
  ],
  "size": [
   "894-896",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><msup><mi>n</mi><mrow><mn>2</mn><mo>−</mo><mi>o</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow></msup><annotation encoding=\"application/x-tex\">n^{2-o(1)}</annotation></semantics></math>"
  ],
  "behrend": [
   "896",
   "<span lang=\"en\">Behrend&#x27;s progression-free sets</span>"
  ],
  "last": [
   "899-900",
   "<math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>2</mn><mo>−</mo><mi>o</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mn>1</mn><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mi>δ</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mo stretchy=\"false\" form=\"prefix\">{</mo><mi>a</mi><mo>,</mo><mi>b</mi><mo>,</mo><mi>c</mi><mo stretchy=\"false\" form=\"postfix\">}</mo><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>log</mo><mi>n</mi></mrow><annotation encoding=\"application/x-tex\">(2-o(1))\\delta(\\{a,b,c\\})\\log n</annotation></semantics></math><math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow></mrow><mo>≤</mo><mo minsize=\"1.2\" maxsize=\"1.2\" stretchy=\"false\" form=\"prefix\">(</mo><mi>d</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>a</mi><mo>,</mo><mi>b</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo>+</mo><mi>d</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>b</mi><mo>,</mo><mi>c</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow></mrow><annotation encoding=\"application/x-tex\">{}\\le\\big(d(a,b)+d(b,c)</annotation></semantics></math><math display=\"block\" xmlns=\"http://www.w3.org/1998/Math/MathML\"><semantics><mrow><mrow></mrow><mo>+</mo><mi>d</mi><mrow><mo stretchy=\"true\" form=\"prefix\">(</mo><mi>c</mi><mo>,</mo><mi>a</mi><mo stretchy=\"true\" form=\"postfix\">)</mo></mrow><mo minsize=\"1.2\" maxsize=\"1.2\" stretchy=\"false\" form=\"postfix\">)</mo><mo>log</mo><mi>n</mi></mrow><annotation encoding=\"application/x-tex\">{}+d(c,a)\\big)\\log n</annotation></semantics></math>"
  ]
 }
}
