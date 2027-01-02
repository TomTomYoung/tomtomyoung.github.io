'use strict';
const el=id=>document.getElementById(id);
const panels=[...document.querySelectorAll('details')];
function focusExperiment(){
 const key=location.hash.slice(1);
 if(!key)return;
 if(/^exp[0-9]+$/.test(key)&&el(key)){el(key).open=true;el(key).scrollIntoView()}
 else if(!el(key)&&/^[a-z0-9_-]+$/i.test(key))location.replace('archive.html#'+key);
}
addEventListener('hashchange',focusExperiment);focusExperiment();
el('openall').onclick=()=>panels.forEach(p=>p.open=true);
el('closeall').onclick=()=>panels.forEach(p=>p.open=false);
function stats(rows){return '<div class="results">'+rows.map(([k,v])=>'<div class="stat">'+k+'<b>'+v+'</b></div>').join('')+'</div>'}
function start(data){
 const code={heat:['熱分解','#241f2a'],icefull:['氷あり','#58b9ff'],gold:['候補','#ffd570'],subl:['昇華に近い','#fff'],liquid:['水分の多い層','#fff'],other:['その他','#fff']};
 const layers=data.layers,bar=el('cut');
 bar.innerHTML=layers.map(r=>'<i style="background:'+code[r[0]][1]+'"></i>').join('')+'<span></span>';
 const display=()=>{
  let n=+el('pos').value;let [kind,k,s,m,w,T]=layers[n-1];
  bar.lastElementChild.style.left=((n-.5)*100/layers.length)+'%';
  el('local').innerHTML=stats([['第'+n+'層',code[kind][0]+(s?' ★':'')],['この層の質量',m.toFixed(2)+' mg'],['水分',w.toFixed(2)+' %'],['最高温度',T.toFixed(1)+' ℃']])
 };
 el('pos').oninput=display;
 document.querySelectorAll('[data-pos]').forEach(b=>b.onclick=()=>{el('pos').value=b.dataset.pos;display()});
 bar.onclick=e=>{const r=bar.getBoundingClientRect();el('pos').value=1+Math.floor((e.clientX-r.left)/r.width*288);display()};
 function limits(){
  const n=layers.reduce((a,r)=>a+(r[1]&&r[5]<=+el('cap').value&&+el('pore').value===80?r[3]:0),0);
  el('limit').textContent='残る候補　'+n.toFixed(2)+' mg';
 }
 el('pore').onchange=el('cap').onchange=limits;limits();display();
 const white=()=>{
  const [n,w,m,a]=data.water[el('wpos').value-17];
  el('whiteout').innerHTML='<strong>第'+n+'層　水分 '+w.toFixed(2)+'％</strong>水を含む質量 '+m.toFixed(3)+' mg　／　熟成の積算 '+a.toFixed(2)+' 秒'
 };el('wpos').oninput=white;white();
 const fields={
 size:['大きさ',{10:'一口　0.30 g',100:'一丁　300 g'}],prep:['仕込み',{raw:'生',frozen:'凍結直後',aged:'20日熟成済み'}],
 sun:['日照時間 / 周期',{ '90-90':'90 / 90 分','90-60':'60 / 90 分','93-57':'57 / 93 分','98-78':'78 / 98 分'}],
 spin:['太陽に対する向き',{'-1':'両面平均',0:'正対',120:'2分に1回転',1200:'20分に1回転'}],
 stage:['帰す時点',{p80:'水分80％',p70:'水分70％',p50:'水分50％',p20:'水分20％',p72:'水分7.2％',end:'氷消失',d24:'氷消失から24時間'}],
 angle:['落とし方',{0:'初速ゼロ',5:'高速・斜め5度',90:'高速・垂直90度'}],rot:['落下時の回転',{0:'回さない',10:'10秒に1回転'}]
 };
 function form(){
  const f=el('group').value==='fall';
  el('inputs').innerHTML=(f?['size','prep','angle','rot']:['size','sun','spin','stage','angle','rot']).map(k=>'<label>'+fields[k][0]+'<select id="'+k+'">'+Object.entries(fields[k][1]).map(([i,v])=>'<option value="'+i+'">'+v+'</option>').join('')+'</select></label>').join('');
  el('angle').value=5;if(f)el('prep').value='aged';else el('spin').value='-1';
  document.querySelectorAll('#inputs select').forEach(s=>s.onchange=calc);calc();
 }
 function calc(){
  const z=el('group').value,rows=data[z];
  const [r]=rows.filter(([mm,prep,c,l,s,t,a,w])=>mm==el('size').value&&a==el('angle').value&&w==el('rot').value&&(z==='fall'?prep===el('prep').value:c+'-'+l===el('sun').value&&s==el('spin').value&&t===el('stage').value));
  if(!r){el('reading').textContent='該当する記録がありません。';return}
  const gram=x=>x===0?'0 g':x<1?(x*1000).toFixed(2)+' mg':x.toFixed(3)+' g';
  el('reading').innerHTML=stats([['地面直前の総量',gram(r[8])],['全体の水分',r[9].toFixed(2)+'％'],['うち氷',gram(r[10])],['うち候補',gram(r[11])]])+'候補のうち水分6.7〜7.7％の部分 ★　'+gram(r[12]);
 }
 el('group').onchange=form;form();
}
fetch('experiments16.json').then(r=>{if(!r.ok)throw Error(r.status);return r.json()}).then(start).catch(e=>{el('local').textContent='断面の読み込みに失敗しました。ページを再読み込みしてください。';console.error(e)});
