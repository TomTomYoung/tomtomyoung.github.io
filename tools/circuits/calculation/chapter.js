'use strict';
const byId=id=>document.getElementById(id);
const sig=(n,d=6)=>String(+n.toPrecision(d)).replace(/^-/,'−');
const lesson=id=>circuits.find(c=>c.id===id);
const query=new URLSearchParams(location.search);
const source=lesson(query.get('lesson'));
const variant=/^[012]$/.test(query.get('v'))?Number(query.get('v')):1;
const selected=id=>source?.id===id ? variant : 1;
if (source) {
  document.querySelectorAll('.return').forEach(a=>{
    a.href='../#'+source.id+'/'+variant;
    a.title=source.title+'　'+source.cases[variant].label;
  });
}

const links=Array.from(byId('sections').querySelectorAll('a'));
const jump=byId('jump');
jump.add(new Option('計算の仕組み','#article'));
for(const a of links)jump.add(new Option(a.innerText.replace(/^(\d+)/,'$1　'),a.hash));
jump.onchange=()=>{location.hash=jump.value;};
function mark() {
  const active=links.filter(a=>byId(a.hash.slice(1)).getBoundingClientRect().top<=125).at(-1);
  for (const a of links) {
    if(a===active)a.setAttribute('aria-current','location');
    else a.removeAttribute('aria-current');
  }
  jump.value=active?.hash||'#article';
}
addEventListener('scroll',mark,{passive:true});
addEventListener('pageshow',mark);
function choices(id,initial,draw) {
  const buttons=Array.from(byId(id).querySelectorAll('button'));
  function choose(i) {
    buttons.forEach((btn,k)=>btn.setAttribute('aria-pressed',String(k===i)));
    draw(i);
  }
  buttons.forEach((btn,k)=>btn.onclick=()=>choose(k));
  choose(initial);
  return choose;
}

// Keep the load and branch names identical to the gallery. Voltages in V,
// current in mA and conductances in mS make the displayed equations compact.
let calculation;
function divide(index) {
  const item=lesson('divider'), r=parseFloat(item.cases[index].label);
  const current=5/(10+r), out=current*r, power=5*current;
  byId('drawing').innerHTML=schematic(item,index,'R2','電源から R1 を通って OUT に至り、R2 を通って GND に戻る回路。',6);
  byId('voltage').textContent=sig(out)+' V';
  byId('current').textContent='回路の電流　'+sig(1000*current)+' µA';
  byId('arithmetic').textContent='5 V × '+r+' / (10 + '+r+') '+(index===0?'≈':'=')+' '+sig(out)+' V';
  byId('open-divider').href='/AltSpice/?lesson=divider&v='+index;
  byId('deck').textContent=item.cases[index].netlist.split('\n').slice(1,-1).join('\n');
  byId('power').textContent='R2 が '+r+' kΩ のとき、I(V1) は −'+sig(current*1000)+' µA。電源の供給電力は '+sig(power)+' mW です。消費電力は R1 が '+sig(current*current*10)+' mW、R2 が '+sig(current*out)+' mW で、合計は供給電力と一致します。';
  calculation=eliminate(r);
  showStep(0);
}

function eliminate(r) {
  const g1=1/10, g2=1/r;
  const rows=[[g1,-g1,1,0],[-g1,g1+g2,0,0],[1,0,0,5]], labels=['IN','OUT','V1'];
  const stages=[];
  function save(text,changed) {
    stages.push({rows:rows.map(row=>row.slice()),labels:labels.slice(),text,changed});
  }
  save('左の3列は未知数に掛かる係数で、太線の右は等号の右辺です。2行2列目は 1/10 + 1/'+r+' ≈ '+sig(g1+g2)+' mS です。',[[1,1]]);
  for(let k=0;k<2;k++){
    let pivot=k;
    for(let i=k+1;i<3;i++)if(Math.abs(rows[i][k])>Math.abs(rows[pivot][k]))pivot=i;
    if(k!==pivot) {
      [rows[k],rows[pivot]]=[rows[pivot],rows[k]];
      [labels[k],labels[pivot]]=[labels[pivot],labels[k]];
      save('1列目で絶対値が最大の係数は 1。電源の式を先頭に移し、1行目と3行目の右辺も交換します。',[[0,0],[0,3],[2,0],[2,3]]);
    }
    for(let i=k+1;i<3;i++){
      const m=rows[i][k]/rows[k][k];
      for(let j=k;j<4;j++)rows[i][j]-=m*rows[k][j];
    }
    if(k===0)save('2行目に1行目の 0.1 倍を足し、3行目から1行目の 0.1 倍を引きます。下の2行から V(IN) が消えます。',[[1,0],[2,0],[1,3],[2,3]]);
    else save('3行目に2行目の '+sig(g1/(g1+g2))+' 倍を足すと、V(OUT) も消えます。3行目は I(V1) = '+sig(rows[2][3])+' mA だけになります。',[[2,1],[2,3]]);
  }
  const x=[];
  for(let i=2;i>=0;i--){
    let rhs=rows[i][3];
    for(let j=i+1;j<3;j++)rhs-=rows[i][j]*x[j];
    x[i]=rhs/rows[i][i];
  }
  save('下から順に I(V1) = '+sig(x[2])+' mA、V(OUT) ≈ 0.5 ÷ '+sig(rows[1][1])+' ≈ '+sig(x[1])+' V、V(IN) = '+sig(x[0])+' V。手計算の出力と一致します。',[[2,2],[1,1],[0,0]]);
  return {r,stages};
}
let step=0;
function drawStep(i) {
  step=i;
  const {rows,labels,text,changed}=calculation.stages[i];
  byId('matrix-caption').textContent='R1 = 10 kΩ　R2 = '+calculation.r+' kΩ　｜　'+(i+1)+' / 5';
  byId('rows').innerHTML=rows.map((row,n)=>'<tr><th scope="row">'+labels[n]+'</th>'+
    row.map((v,j)=>'<td'+(changed.some(([r,c])=>r===n&&c===j)?' class="changed"':'')+'>'+sig(v,5)+'</td>').join('')+'</tr>').join('');
  byId('describe').textContent=text;
  byId('before').disabled=i===0;
  byId('after').textContent=['行を交換する →','1列目を消去 →','2列目を消去 →','後退代入へ →','最初に戻る'][i];
}
const showStep=choices('steps-math',0,i=>{if(calculation)drawStep(i);});
byId('before').onclick=()=>showStep(Math.max(0,step-1));
byId('after').onclick=()=>showStep((step+1)%5);
choices('resistors',selected('divider'),divide);

// Plot a single input period or 1 ms of the step response. Normalized
// horizontal positions allow coarse time grids to keep their true vertices.
function plot(id,labels,range,ticks,reference,samples,desc) {
  const x=t=>40+t*350, y=v=>154-131*(v-range[0])/(range[1]-range[0]);
  const points=arr=>arr.map((v,i)=>x(i/(arr.length-1)).toFixed(2)+','+y(v).toFixed(2)).join(' ');
  const line=(a,b,c,d)=>'<line x1="'+a+'" y1="'+b+'" x2="'+c+'" y2="'+d+'"/>';
  const text=(a,b,s,anchor='middle')=>'<text x="'+a+'" y="'+b+'" text-anchor="'+anchor+'">'+s+'</text>';
  let grid='';
  for(const v of ticks)grid+=line(x(0),y(v),x(1),y(v))+text(31,y(v)+4,sig(v),'end');
  for(let j=0;j<5;j++)grid+=line(x(j/4),23,x(j/4),154)+text(x(j/4),173,labels[j+2]);
  const markers=samples.length<=11?samples.map((v,i)=>'<circle cx="'+x(i/(samples.length-1))+'" cy="'+y(v)+'" r="3"/>').join(''):'';
  byId(id).innerHTML='<div class="keys"><span>'+labels[0]+'</span><span>'+labels[1]+'</span></div>'+
    '<svg class="plot" role="img" aria-label="'+desc+'" viewBox="0 0 428 181">'+grid+
    text(40,14,'電圧 (V)','start')+text(390,14,labels[7],'end')+
    '<polyline class="base" points="'+points(reference)+'"/><polyline points="'+points(samples)+'"/>'+markers+'</svg>';
}
const sample=fn=>Array.from({length:201},(_,i)=>fn(i/200));
choices('frequency',0,i=>{
  const tau=1000*100e-9, f=[1000,1/(2*Math.PI*tau),10000][i];
  const a=2*Math.PI*f*tau, gain=1/Math.hypot(1,a), phase=-Math.atan(a);
  const reading=sig(f,5)+' Hz　振幅 '+sig(gain,4)+' V　位相 '+sig(phase*180/Math.PI,4)+'°';
  plot('waves',['入力','出力','0','¼','½','¾','1','入力の周期数'],[-1,1],[-1,0,1],
    sample(t=>Math.sin(2*Math.PI*t)),sample(t=>gain*Math.sin(2*Math.PI*t+phase)),reading);
  byId('ac-reading').textContent=reading;
});
choices('interval',1,i=>{
  const h=[500,100,10][i], tau=1000;
  const volts=[0];
  for(let j=0;j<1000/h;j++)volts.push((tau*volts.at(-1)+5*h)/(tau+h));
  const exact=5*(1-Math.exp(-1)), reading='1 ms 後　厳密解 '+sig(exact,5)+' V　後退オイラー '+sig(volts.at(-1),5)+' V';
  plot('charge-plot',['厳密解','後退オイラー法','0','0.25','0.5','0.75','1','時間 (ms)'],[0,3.5],[0,1,2,3],
    sample(t=>5*(1-Math.exp(-t))),volts,reading);
  byId('rc-reading').replaceChildren(...reading.split('　').map(text=>{
    const span=document.createElement('span');
    span.textContent=text;
    return span;
  }));
  byId('rc-first').textContent='最初の '+h+' µs で '+sig(volts[1],5)+' V。'+(volts.length-1)+' 回進めると 1 ms です。厳密解との差は約 '+sig(1000*(exact-volts.at(-1)),4)+' mV です。';
});

// Specialize the damped Newton iteration to a single LED and its series
// resistor. The full solver builds the same linearization for every diode.
function newton(r) {
  const Is=1e-18, thermal=2*8.617333262145e-5*300.15;
  let u=0;
  const history=[];
  for(let k=1;k<=100;k++) {
    const ir=(5-u)/r, id=Is*Math.expm1(u/thermal);
    const g=Is*Math.exp(u/thermal)/thermal;
    const delta=(ir-id)/(g+1/r);
    const next=u+Math.min(0.1,delta);
    history.push({u,ir,id,delta,next});
    if(Math.abs(delta)<1e-10)return history;
    u=next;
  }
  throw Error('LED の計算が収束しませんでした。');
}
const slider=byId('iteration');
let historyLED;
function showTrial(pass) {
  slider.value=pass;
  const k=Number(slider.value), row=historyLED[k-1];
  byId('pass').textContent=k+' / '+historyLED.length;
  byId('guessed').textContent=sig(row.u,7)+' V';
  byId('ri').textContent=sig(row.ir*1000,6)+' mA';
  byId('di').textContent=(row.id>0&&row.id<1e-8?row.id.toExponential(2)+' A':sig(row.id*1000,6)+' mA');
  byId('next-trial').textContent=k===historyLED.length?'電流が一致し、電圧の修正量が基準未満になりました。':
    (row.delta>0.1?'上昇を 0.1 V に制限。':'接線で修正。')+'次の仮の電圧は '+sig(row.next,7)+' V です。';
  byId('one').disabled=byId('last').disabled=k===historyLED.length;
  byId('reset').disabled=k===1;
}
slider.oninput=()=>showTrial(slider.value);
byId('reset').onclick=()=>showTrial(1);
byId('one').onclick=()=>showTrial(Number(slider.value)+1);
byId('last').onclick=()=>showTrial(historyLED.length);
choices('led-r',selected('led'),i=>{
  historyLED=newton(parseFloat(lesson('led').cases[i].label));
  slider.max=historyLED.length;
  showTrial(20);
});
mark();
