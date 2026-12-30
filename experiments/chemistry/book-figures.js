'use strict';
// Illustrations use the laboratory's SVG primitives and its exact models.
function fmt(v,n=2){return String(+v.toFixed(n))}
const BookFig=(()=>{
 const figures={
  jr08:['分子を拡大する','分子の種類','',1,4,1,3,'丸は原子を表します。色は種類の区別用です。大きさや原子間距離は実際の縮尺と異なります。'],
  jr09:['水分子を何個と数える？','右辺の水の係数','',1,3,1,1,'反応式の係数を調整する練習です。分子内の原子数を示す小さな数字は固定です。'],
  jr11:['電子の行き先を追う','電子を渡す亜鉛原子','個',1,4,1,1,'亜鉛の酸化だけを取り出した図です。電池全体では、別の電極で同数の電子が受け取られます。'],
  jr12:['過不足を数える','OH⁻ の数','個',0,8,1,2,'H₃O⁺ と OH⁻ が一対ずつ水になる様子です。ほかのイオンと水の自己電離を省いた個数の模型です。'],
  hs01:['電子殻の埋まり方','原子番号','',1,18,1,11,'基底状態の中性原子の電子を内側から殻ごとに数えます。円は分類の目印で、電子の軌道ではありません。'],
  hs02:['結合の極性と分子の形','分子の種類','',1,2,1,1,'矢印は結合で電子が偏る向き。分子の対称性によって、偏りを足した結果が異なります。'],
  hs09:['反応経路の山を比べる','経路','',0,1,1,0,'発熱反応の模式図です。縦はエネルギー、横は反応の進み具合です。山の高さの差に注目しましょう。'],
  hs12:['ポリエチレンの繰り返し','繰り返し数 n','',1,5,1,3,'主鎖の一部分を拡大しました。端の結合は鎖の続きです。末端基は数えず、繰り返し単位だけを集計します。'],
  uni01:['光子のエネルギー','真空波長 λ','nm',400,700,5,550,'E = hc/λ。h = 6.62607015 × 10⁻³⁴ J s、c = 299792458 m/s。波形の横幅は一定で、振幅は任意です。'],
  uni04:['氷と水の安定性','温度','°C',-5,5,.5,0,'約1気圧での融解を考えます。融点 Tₘ ≈ 273.15 K 付近で ΔH ≈ 6010 J/mol と ΔS ≈ ΔH/Tₘ を一定とした近似です。']
 };
 const H='#3182cb',O='#d65254',C='#34476a',Z='#7360c2';
 const atom=(x,y,l,r=33,c=({H,O,C})[l]||Z)=>circle(x,y,r,c)+tex(x,y+9,l,r<26?22:27,'#fff',700);
 const pair=(n,t,dim=48)=>loop(n,j=>group('translate('+(310+(j-(n-1)/2)*dim)+' 0)',t));
 const tri=(x,y,k=1)=>group('translate('+x+' '+y+') scale('+k+')',line(-53,41,0,0,gray,9)+line(0,0,53,41,gray,9)+atom(0,0,'O')+atom(-53,41,'H',24)+atom(53,41,'H',24));
 const dioxide=()=>line(-95,-7,95,-7,gray,6)+line(-95,7,95,7,gray,6)+atom(-95,0,'O')+atom(0,0,'C')+atom(95,0,'O');
 const pointer=(x,y,t)=>group('translate('+x+' '+y+') rotate('+t+')',path('M0 -4H57V-12L77 0 57 12V4H0Z',aqua));
 function custom(key,n){
  let g='',ans='',label=n+' '+figures[key][2];
  switch(key){
  case 'jr08':{
   label=['H₂','O₂','H₂O','CO₂'][n-1];
   const l=n===1?'H':'O';
   const body=n<=2?line(-35,0,35,0,gray,12)+atom(-35,0,l)+atom(35,0,l):n===3?tri(0,-17):dioxide();
   g=heading('分子 1 個　'+label)+group('translate(310 200) scale(1.85)',body)+sub(['水素 2 個','酸素 2 個','水素 2 個 ＋ 酸素 1 個','炭素 1 個 ＋ 酸素 2 個'][n-1]);
   ans=n<3?'1 種の元素・原子 2 個':'2 種の元素・原子 3 個';break}
  case 'jr09':{
   g=heading('2H₂ ＋ O₂ → '+(n===1?'':n)+'H₂O')+line(307,100,307,307,gray,2)+loop(2,j=>atom(83+j*130,137,'H',24)+atom(134+j*130,137,'H',24))+atom(131,235,'O')+atom(199,235,'O');
   g+=loop(n,j=>tri(460+(n===1?0:j===2?0:j*130-65),n===1?193:j===2?250:134,.78));
   g+=tx(156,346,'H 4個　O 2個')+tx(460,346,'H '+n*2+'個　O '+n+'個');ans=n===2?'両辺で原子数が一致':n===1?'右辺で H が2個、O が1個不足':'右辺に H が2個、O が1個多い';break}
  case 'jr11':{
   g=heading('Zn → Zn²⁺ ＋ 2e⁻')+pair(n,atom(0,132,'Zn',39),126)+pair(n,atom(0,280,'Zn²⁺',46,H)+atom(-29,203,'−',21,gold)+atom(29,203,'−',21,gold),126)+sub('電荷の合計　(＋'+2*n+') ＋ (−'+2*n+') ＝ 0');
   ans='放出する電子は '+n*2+' 個';break}
  case 'jr12':{
   g=heading('H₃O⁺ ＋ OH⁻ → 2H₂O')+tx(110,152,'H₃O⁺',O)+tx(110,234,'OH⁻',H)+loop(4,j=>circle(192+51*j,145,19,O))+loop(n,j=>circle(192+51*j,227,19,H))+loop(Math.min(n,4),j=>line(192+51*j,165,192+51*j,207,aqua,6))+tx(310,330,'できる水　'+Math.min(4,n)*2+' 個',aqua,29);
   ans=n===4?'過不足なし':(n>4?'OH⁻':'H₃O⁺')+' が '+Math.abs(n-4)+' 個余る';break}
  case 'hs01':{
   const [symbol,name,,,,shells]=ATOMS[n-1];
   g=atom(310,209,symbol,37)+shells.map((k,j)=>{
    let r=61+36*j;
    return `<circle cx="310" cy="209" r="${r}" fill="none" stroke="#a4bedc" stroke-width="2"/>`+loop(k,i=>circle(310+r*Math.cos(i*2*Math.PI/k-j*.4),209+r*Math.sin(i*2*Math.PI/k-j*.4),11,[H,aqua,gold][j]));
   }).join('')+sub(name+'　電子 '+n+' 個');
   ans='電子配置　'+shells.join(' ・ ');break}
  case 'hs02':{
   label=n===1?'H₂O':'CO₂';
   g=heading(n===1?'折れ線形　約 104.5°':'直線形　180°')+(n===1?tri(310,149,2.12)+pointer(168,192,-38)+pointer(452,192,218):group('translate(310 215) scale(1.7)',dioxide())+pointer(270,116,180)+pointer(350,116,0))+sub(n===1?'上下方向の偏りが残る':'左右の偏りが打ち消し合う');
   ans=n===1?'水は極性分子':'二酸化炭素は無極性分子';break}
  case 'hs09':{
   label=n?'触媒あり':'触媒なし';
   const curve=(y,c,w)=>path('M100 234 C215 234 213 '+y+' 300 '+y+' S405 305 522 305','none',c,w);
   g=path('M71 52V352H576','none',gray,3)+tx(164,206,'反応物')+tx(473,278,'生成物')+curve(n?75:157,'#c3d0e1',4)+curve(n?157:75,n?aqua:H,9)+line(270,234,338,234,gray)+line(300,234,300,n?157:75,gold,4)+tx(398,161,'障壁',gold)+sub('生成物と反応物の差は同じ');ans=n?'低い障壁を通る別の経路':'触媒がない経路';break}
  case 'hs12':{
   g=heading('—[ CH₂ — CH₂ ]ₙ—')+line(310-55*n-19,209,310+55*n+19,209,gray,6)+pair(n,atom(-27,209,'C',21)+atom(27,209,'C',21)+tx(0,266,'H × 4',H,20)+path('M-47 156H47','none',aqua,5),110)+sub('緑の線 1 本で 1 単位');
   ans='炭素 '+2*n+' 個、水素 '+4*n+' 個';break}
  case 'uni01':{
   const en=6.62607015e-34*299792458/(n*1e-9);
   g=heading('一定の長さ　2000 nm')+line(46,199,574,199,gray)+path(Array.from({length:529},(_,i)=>(i?'L':'M')+(46+i)+' '+(199-92*Math.sin(i/528*2000/n*2*Math.PI))).join(''),'none',violet,5)+sub('振動数　'+fmt(299792458/n/1e3,1)+' THz');
   ans='1 光子あたり '+fmt(en*1e19,3)+' × 10⁻¹⁹ J';break}
  case 'uni04':{
   const v=-6010*n/273.15;
   g=heading('融解の ΔG（J/mol）')+line(86,200,534,200)+line(310,83,310,319)+line(95,100,525,300,violet,5)+tx(107,248,'−5 °C')+tx(507,169,'5 °C')+tx(254,99,'+110')+tx(254,310,'−110')+circle(310+43*n,200+20*n,13,gold)+sub(n===0?'両相が平衡':n>0?'液体の方が安定':'固体の方が安定');
   ans='ΔG ≈ '+fmt(v,1)+' J/mol';break}
  default:throw Error(key)
  }
  return {html:`<svg viewBox="0 0 620 420" role="img" aria-label="${figures[key][0]}">${g}</svg>`,ans,label}
 }
 function preview(code,n){
  if(figures[code])return custom(code,n);
  const i=Lab.definitions.findIndex(d=>d.code===code),d=Lab.definitions[i],x=Lab.initial(i);
  x[0]=n;
  const r=d.calc(...x),draw=drawExperiment(i,x,r,false,true);
  return {html:draw.html,tag:draw.tag,ans:d.names[0]+'　'+fmt(r[0],d.digits[0])+' '+d.units[0],label:n+' '+d.params[0][1],url:'index.html#'+code+'/'+x.join(',')};
 }
 function spec(code){
  if(figures[code])return figures[code];
  const d=Lab.definitions.find(d=>d.code===code);
  return [d.name,...d.params[0].slice(0,6),d.sample+'。'+d.params.slice(1).map(([name,u,,,,value])=>name+' '+value+' '+u+' で固定。').join('')];
 }
 return {spec,preview,figures};
})();
