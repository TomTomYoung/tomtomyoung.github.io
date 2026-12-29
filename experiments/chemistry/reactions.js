'use strict';
const SOURCES={
 "os": [
  "OpenStax",
  "反応式の書き方と係数",
  "https://openstax.org/books/chemistry-2e/pages/4-1-writing-and-balancing-chemical-equations"
 ],
 "general": [
  "OpenStax",
  "反応の分類とイオン反応式",
  "https://openstax.org/books/chemistry-2e/pages/4-2-classifying-chemical-reactions"
 ],
 "formula": [
  "OpenStax",
  "組成式と分子式",
  "https://openstax.org/books/chemistry-atoms-first-2e/pages/2-4-chemical-formulas"
 ],
 "mass": [
  "OpenStax",
  "式量とモル",
  "https://openstax.org/books/chemistry/pages/3-1-formula-mass-and-the-mole-concept"
 ],
 "cell": [
  "OpenStax",
  "ダニエル電池と半反応",
  "https://openstax.org/books/chemistry-2e/pages/17-2-galvanic-cells"
 ],
 "equil": [
  "OpenStax",
  "ルシャトリエの原理",
  "https://openstax.org/books/chemistry-2e/pages/13-3-shifting-equilibria-le-chateliers-principle"
 ],
 "water": [
  "OpenStax",
  "酸・塩基と水の自己解離",
  "https://openstax.org/books/chemistry-atoms-first-2e/pages/14-1-bronsted-lowry-acids-and-bases"
 ],
 "rock": [
  "USGS",
  "鍾乳洞と水滴",
  "https://www.usgs.gov/media/images/water-droplet-cave"
 ],
 "lime": [
  "RSC",
  "石灰石の循環",
  "https://edu.rsc.org/resources/limestone-chemistry/487.article"
 ],
 "heat": [
  "ACS",
  "酢酸と炭酸水素ナトリウム",
  "https://www.acs.org/content/dam/acsorg/msc/downloads/chapter-6/lesson-2/ch6-l2-activity-sheet-answers.pdf#page=1"
 ],
 "ps": [
  "OpenStax",
  "光合成の全体像",
  "https://openstax.org/books/biology-2e/pages/8-1-overview-of-photosynthesis"
 ],
 "resp": [
  "Pearson",
  "細胞呼吸とエネルギー",
  "https://www.pearsonhighered.com/content/dam/one-dot-com/one-dot-com/us/en/higher-ed/en/custom-product/taylor-campbell-biology-concepts-and-connections-9e/pdf/taylor9e-chapter6.pdf#page=4"
 ],
 "salt": [
  "OpenStax",
  "溶解と水和",
  "https://openstax.org/books/chemistry/pages/11-1-the-dissolution-process"
 ],
 "iron": [
  "OpenStax",
  "腐食と酸化皮膜",
  "https://openstax.org/books/chemistry-atoms-first/pages/16-6-corrosion"
 ],
 "oxy": [
  "OpenStax",
  "水の電気分解",
  "https://openstax.org/books/chemistry/pages/17-7-electrolysis"
 ],
 "fuel": [
  "OpenStax",
  "水素燃料電池",
  "https://openstax.org/books/chemistry-atoms-first-2e/pages/16-5-batteries-and-fuel-cells"
 ],
 "sugar": [
  "Chemistry LibreTexts",
  "ショ糖の加水分解",
  "https://chem.libretexts.org/Workbench/LCDS_Organic_Chemistry_OER_Textbook_-_Todd_Trout/25%3A_Biomolecules-_Carbohydrates/25.09%3A_Disaccharides"
 ],
 "dis": [
  "OpenStax",
  "沈殿・溶解平衡",
  "https://openstax.org/books/chemistry-2e/pages/15-1-precipitation-and-dissolution"
 ],
 "atmos": [
  "NASA",
  "成層圏のオゾン",
  "https://science.nasa.gov/wp-content/uploads/2024/09/final-20qs-2022-full-document-26april2023-digital-version.pdf#page=9"
 ],
 "buffer": [
  "OpenStax",
  "緩衝液",
  "https://openstax.org/books/chemistry-2e/pages/14-6-buffers"
 ],
 "oxide": [
  "RSC",
  "酸化マグネシウム",
  "https://edu.rsc.org/balanced-chemical-equations/the-change-in-mass-when-magnesium-burns/718.article"
 ],
 "bal": [
  "MIT",
  "行列と化学反応式",
  "https://math.mit.edu/~dunkel/Teach/18.03/2018_CourseNotes.pdf#page=74"
 ],
 "hydr": [
  "Maricopa",
  "結晶水の表し方",
  "https://open.maricopa.edu/chm130mcc/chapter/3-5-naming-ionic-compounds/"
 ],
 "soap": [
  "Chemistry LibreTexts",
  "エステル化",
  "https://chem.libretexts.org/Courses/Fresno_City_College/Introductory_Organic_and_Biological_Chemistry_for_FCC/06%3A_Carboxylic_Acids_and_Esters/6.07%3A_Preparation_of_Esters"
 ],
 "le": [
  "OpenStax",
  "化学平衡の計算",
  "https://openstax.org/books/chemistry/pages/13-4-equilibrium-calculations"
 ],
 "weight": [
  "CIAAW",
  "簡略標準原子量 2024",
  "https://www.ciaaw.org/abridged-atomic-weights.htm"
 ],
 "nist": [
  "NIST",
  "中性原子の電子配置（1〜92番）",
  "https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-8"
 ],
 "iup": [
  "IUPAC",
  "周期表と族番号",
  "https://iupac.org/what-we-do/periodic-table-of-elements/"
 ]
};

const NAMES={
 H:'水素原子',H2:'水素',O:'酸素原子',O2:'酸素',O3:'オゾン',N2:'窒素',NH3:'アンモニア',C:'炭素',CO:'一酸化炭素',CH4:'メタン',C2H6:'エタン',C3H8:'プロパン',
 CO2:'二酸化炭素', H2O:'水', H2O2:'過酸化水素',C6H12O6:'グルコースなど',C12H22O11:'ショ糖など',CH3COOH:'酢酸',C2H5OH:'エタノール',CH3COOC2H5:'酢酸エチル',CH3COONa:'酢酸ナトリウム',
 NaCl:'塩化ナトリウム',NaOH:'水酸化ナトリウム',HCl:'塩化水素',CaO:'酸化カルシウム','Ca(OH)2':'水酸化カルシウム',CaCO3:'炭酸カルシウム',NaHCO3:'炭酸水素ナトリウム',Na2CO3:'炭酸ナトリウム',
 Fe2O3:'酸化鉄(III)',Fe3O4:'四酸化三鉄',Al2O3:'酸化アルミニウム',MgO:'酸化マグネシウム',CuO:'酸化銅(II)',AgCl:'塩化銀',CuSO4:'硫酸銅(II)','CuSO4·5H2O':'硫酸銅(II)五水和物',
 'Fe2(SO4)3':'硫酸鉄(III)','Mg(OH)2':'水酸化マグネシウム','Al2(SO4)3':'硫酸アルミニウム','(NH4)2SO4':'硫酸アンモニウム','Ca3(PO4)2':'リン酸カルシウム','H2CO3':'炭酸',
 'H^+':'水素イオン','H3O^+':'オキソニウムイオン','OH^-':'水酸化物イオン','Cl^-':'塩化物イオン','Na^+':'ナトリウムイオン','NH4^+':'アンモニウムイオン','Ca^2+':'カルシウムイオン',
 'Zn^2+':'亜鉛イオン','Cu^2+':'銅(II)イオン','Fe^2+':'鉄(II)イオン','Fe^3+':'鉄(III)イオン','Ag^+':'銀イオン','SO4^2-':'硫酸イオン','HCO3^-':'炭酸水素イオン','CO3^2-':'炭酸イオン','CH3COO^-':'酢酸イオン','e^-':'電子',
 'SiO2':'二酸化ケイ素','C2H6O':'エタノールなど','CH3OCH3':'ジメチルエーテル','CH3CH2OH':'エタノール','CH3COOCH2CH3':'酢酸エチル'
};
// 物質の順序、左右、可逆性のみを登録。正しい係数は式の解析から決める。
const FAMILIES=['酸化と燃焼','水とイオン','石灰と鉱物','電池と電気','生命と大気','平衡と合成'];
const REACTIONS=[];
function define(id,title,line,why,read,ref,lab=''){
 let [a,b]=line.split(/[=~]/);
 REACTIONS.push({id,title,cat:Math.floor(REACTIONS.length/6),left:a.split(' '),right:b.split(' '),rev:line.includes('~'),why,read,ref,lab})
}
define('water','水の生成','H2 O2=H2O','水素分子と酸素分子が組み替わり、水分子になります。反応の前後で、酸素原子は必ず同じ数です。','右辺の水を2個にすると酸素はそろいます。水素は4個必要になるので、左辺の水素分子も2個にします。添字を変えると別の物質になります。','os');
define('methane','メタンの完全燃焼','CH4 O2=CO2 H2O','天然ガスの主成分メタンを例に、炭素が二酸化炭素に、水素が水になる理想的な完全燃焼を考えます。','炭素、水素、酸素の順で数えます。右辺では水にも酸素が入っています。不完全燃焼では生成物が変わり、この式は使えません。','os general');
define('ethane','エタンの完全燃焼','C2H6 O2=CO2 H2O','炭素が2個、水素が6個ある分子です。水素を水に振り分けると、水の係数が奇数になります。','エタンを1と置くと必要な酸素分子は7/2。係数をすべて2倍すると、整数だけで同じ比を表せます。「解き方」で分数のまま追えます。','os');
define('magnesium','マグネシウムの酸化','Mg O2=MgO','金属が酸素と結びついて酸化物になります。固体だけに注目すると、結びついた酸素の質量だけ増えます。','左の酸素分子は酸素原子2個、右の酸化マグネシウムは式単位あたり1個です。酸素以外との反応を省いたモデルです。','oxide general');
define('aluminium','アルミニウムの酸化皮膜','Al O2=Al2O3','アルミニウム表面の緻密な酸化皮膜は、内側の金属と外界を隔て、腐食の進行を抑えます。','酸素原子を2と3の最小公倍数でそろえます。皮膜を酸化アルミニウムで代表した式で、膜の厚さや速さは表せません。','iron');
define('rust','鉄と赤さびのモデル','Fe O2=Fe2O3','鉄が酸化されると鉄(III)を含む物質ができます。身近なさびには水も関わり、さまざまな酸化物や水酸化物が混ざります。','ここでは生成物を酸化鉄(III)だけとした総括式です。実際のさびの組成や水中の反応経路を一意に表す式ではありません。','iron');
define('salt','食塩の溶解','NaCl=Na^+ Cl^-','結晶中のイオンが水分子に囲まれ、水の中へ広がります。食塩が消えたように見えても、ナトリウムと塩素は残ります。','左右の総電荷は0です。水は溶媒なので省きました。溶解する向きだけを示しており、溶ける量には限度があります。','salt','m01');
define('neutral','中和の正味イオン反応','H3O^+ OH^-=H2O','酸性の水溶液にあるオキソニウムイオンから水酸化物イオンへ、水素イオンが移ります。','水素原子は左に3個と1個。右には水分子が2個必要です。変化しない対イオンを省いています。','water general','h01');
define('auto','水の自己解離','H2O~H3O^+ OH^-','純水でも、ごく一部の水分子の間で水素イオンが移動します。一方は酸に、もう一方は塩基として働きます。','左右の矢印は両方向の変化を表します。平衡で等しいのは正逆の反応速度です。分子とイオンの個数が等しくなるわけではありません。','water');
define('vinegar','酢酸の電離','CH3COOH H2O~CH3COO^- H3O^+','酢酸は水に水素イオンを渡し、酢酸イオンになります。水溶液中には電離しない酢酸も残ります。','酢酸の式に水素は4個ありますが、ここで移るのはカルボキシ基の1個です。電離する割合は平衡定数と濃度に依存します。','water buffer','h11');
define('base','アンモニアの塩基性','NH3 H2O~NH4^+ OH^-','アンモニアが水から水素イオンを受け取り、アンモニウムイオンになります。残った水酸化物イオンが塩基性に関わります。','アンモニア自身には酸素がありません。水酸化物イオンの酸素は水に由来します。','water');
define('bubbles','酢酸と重曹の泡','CH3COOH NaHCO3=CH3COONa CO2 H2O','酸と炭酸水素塩の反応で二酸化炭素が生じます。泡は液体から気体が抜けていく様子です。','これは途中の変化をまとめた式です。気体が逃げた液体だけを量ると軽くなっても、逃げた気体を含めた全体で質量は保存されます。','heat');
define('calcine','石灰石の分解','CaCO3=CaO CO2','炭酸カルシウムが酸化カルシウムと二酸化炭素に分かれる、エネルギーを必要とする変化です。','固体に残る酸素が1個、気体へ移る酸素が2個です。ここでは分解する向きを示しています。','lime','h04');
define('slake','酸化カルシウムの水和','CaO H2O=Ca(OH)2','酸化カルシウムが水と反応し、水酸化カルシウムへ変化します。石灰の循環の一段階です。','右辺の括弧の外の2は、OだけでなくHにも掛かります。Caは括弧の外なので1個のままです。','lime');
define('cloud','石灰水の白濁','Ca(OH)2 CO2=CaCO3 H2O','石灰水に二酸化炭素が取り込まれると、小さな炭酸カルシウムの固体ができ、光が散乱して白く見えます。','白濁する段階を表した式です。二酸化炭素の取り込みがさらに進むと「石灰岩と地下水」の反応も関係します。','lime');
define('cave','石灰岩と地下水','CaCO3 CO2 H2O~Ca^2+ HCO3^-','二酸化炭素を含む水に石灰岩が溶けると、カルシウムイオンと炭酸水素イオンが生じます。二酸化炭素が抜けると逆方向に進み、鍾乳石が育ちます。','炭酸水素イオン2個の負電荷でカルシウムイオンの正電荷を打ち消します。複数の平衡をまとめた式です。','rock dis','h12');
define('calcite','方解石の溶解平衡','CaCO3~Ca^2+ CO3^2-','方解石の表面で固体が溶ける変化と、イオンが結晶へ戻る変化が起きます。','純固体の活量を1とした溶解度積は両イオンの活量の積です。炭酸イオンの割合はpHで変わります。','dis','h12');
define('silver','塩化銀の沈殿','Ag^+ Cl^-~AgCl','銀イオンと塩化物イオンから、水に溶けにくい塩化銀が生じます。白い沈殿ができる向きを右に示しました。','イオンがあれば必ず沈殿するわけではありません。イオンの活量の積と溶解度積の大小が、変化の方向の目安になります。','dis general');
define('electrolysis','水の電気分解','H2O=H2 O2','電気エネルギーを受けて水が水素と酸素に分かれます。二つの電極での電子の受け渡しをまとめた式です。','両方を同じ温度・圧力の理想気体とみなせば、発生する体積の比も係数比と同じ2対1です。','oxy','h06');
define('zinc','亜鉛極の酸化','Zn=Zn^2+ e^-','ダニエル電池の負極で亜鉛が電子を放出し、亜鉛イオンとなって溶液に移ります。','電子には原子がありません。亜鉛の数だけが一致しても電荷が違うと未完成です。電子1個の電荷は素電荷を単位にすると−1です。','cell');
define('copper','銅イオンの還元','Cu^2+ e^-=Cu','ダニエル電池の正極で銅(II)イオンが電子を受け取り、金属銅になります。','左のプラス2の電荷を電子で打ち消します。この半反応を亜鉛極の半反応に足すと電子が両側から消えます。','cell');
define('daniell','ダニエル電池','Zn Cu^2+=Zn^2+ Cu','亜鉛が手放した電子を銅(II)イオンが受け取ります。二つの変化を離れた電極で起こすと、外部回路を電子が移動します。','両辺の総電荷はどちらもプラス2です。反応に直接関与しないイオンと、やり取りされる電子を省きました。','cell');
define('fuel','水素燃料電池','H2 O2=H2O','燃料電池は水ができる反応に伴う電子の移動を利用して、化学エネルギーの一部を電気として取り出します。','「水の生成」と同じ総括式になります。総括式だけから発電の仕組みや効率を決められない例です。','fuel');
define('ferrous','鉄イオンの酸化','Fe^2+=Fe^3+ e^-','鉄(II)イオンが電子を1個手放すと、鉄(III)イオンになります。原子核の陽子数は変わりません。','酸素原子が登場しなくても、電子を失う側は酸化です。半反応式なので、実際には電子を受け取る相手が必要です。','general cell');
define('photosynthesis','光合成の総括式','CO2 H2O=C6H12O6 O2','植物は光のエネルギーを使い、二酸化炭素を炭水化物に取り込みます。ここでは糖をグルコースで代表させています。','炭素6個をそろえるところから始めます。放出される酸素の由来は水です。原子の由来や途中の反応は総括式だけでは区別できません。','ps');
define('respiration','細胞呼吸の総括式','C6H12O6 O2=CO2 H2O','酸素を用いる細胞呼吸では、グルコースの酸化に伴うエネルギーの一部をATPの合成に利用します。','光合成の総括式を逆にした形ですが、経由する物質や酵素は異なります。ATPなどの収支はこの式から省いています。','resp ps');
define('sucrose','ショ糖の加水分解','C12H22O11 H2O=C6H12O6','ショ糖の結合が水の関与で切れ、グルコースとフルクトースが1分子ずつ生じます。','二つの糖は同じ分子式を持つ異性体です。右辺の係数2は分子式を共通にして合算したものです。同一の糖が2分子できるという意味ではありません。','sugar','u02');
define('ozone','成層圏のオゾン生成','O2=O3','紫外線によって酸素分子が分かれ、酸素原子が別の酸素分子と結びつくとオゾンが生じます。','生成部分だけをまとめた総括式です。実際は衝突相手へのエネルギー移動やオゾンが分解する過程もあります。','atmos');
define('co2','水に溶けた二酸化炭素','CO2 H2O~H2CO3','水に溶けた二酸化炭素の一部は水と反応して炭酸になります。その後の電離が酸性に関わります。','この式の二酸化炭素は溶存状態です。気相から水への溶解と、炭酸がイオンに分かれる過程は別の平衡です。','buffer rock','u04');
define('carbonic','炭酸の第一電離','H2CO3 H2O~HCO3^- H3O^+','炭酸が水へ水素イオンを一つ渡し、炭酸水素イオンになります。これは二段階の電離の最初の段階です。','水中では二酸化炭素と炭酸を合算して扱う場合があります。定数を使うときはどちらの定義か確認します。','buffer water','u08');
define('haber','ハーバー・ボッシュ法','N2 H2~NH3','窒素をアンモニアへ変え、窒素肥料などの原料を供給する工業化学を代表する反応です。','平衡では正逆の速度が等しくなります。反応前後で気体の分子数は変わっても、窒素と水素の原子数は変わりません。','equil');
define('ester','エステル化と加水分解','CH3COOH C2H5OH~CH3COOC2H5 H2O','酢酸とエタノールから酢酸エチルと水が生じる変化です。逆向きはエステルの加水分解です。','分子式だけではつながり方が見えないため、ここでは一部を縮合構造式で示します。係数が1ずつでも平衡組成が同じとは限りません。','soap');
define('bicarbonate','炭酸水素イオンの電離','HCO3^- H2O~CO3^2- H3O^+','炭酸水素イオンが水素イオンをさらに渡す段階です。生成物の炭酸イオンはカルシウムイオンと結晶を作ることがあります。','電荷は左辺が−1、右辺も−2と＋1で合計−1です。炭酸水素イオンは相手によっては水素イオンを受け取ることもできます。','water buffer','u08');
define('buffer','酢酸緩衝液の働き','CH3COOH OH^-=CH3COO^- H2O','酢酸と酢酸イオンの混合系で水酸化物イオンが増えると、酢酸がそれを消費してpH変化を抑えます。','弱酸が消費される向きの正味イオン反応です。緩衝作用には限界があり、係数だけで最終pHは求まりません。','buffer','h01');
define('carbonate','炭酸イオンの加水分解','CO3^2- H2O~HCO3^- OH^-','炭酸イオンは水から水素イオンを受け取れます。水酸化物イオンが生じるため、炭酸塩の水溶液が塩基性になる理由を説明できます。','水素は左で水に2個、右で異なるイオンに1個ずつです。原子数と電荷の両方を確認します。','water','u08');
define('acetate','酢酸イオンの加水分解','CH3COO^- H2O~CH3COOH OH^-','酢酸イオンが水から水素イオンを受け取ります。酢酸を強塩基で滴定した当量点が塩基性になる理由です。','当量点は酸と塩基の当量が一致する点です。中性になるかどうかには、残ったイオンと水との反応も関係します。','water buffer','h01');
if(typeof module!=='undefined')module.exports={NAMES,REACTIONS,SOURCES,FAMILIES};
