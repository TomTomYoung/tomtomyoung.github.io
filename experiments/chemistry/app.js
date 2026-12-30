
'use strict';
const $=id=>document.getElementById(id);
const all=Lab.definitions, values=all.map((_,j)=>Lab.initial(j)), detailStates=all.map(()=>false), reveal=all.map(()=>false);
let id=0,d=all[id],x=values[id],r=[],playing=false,anim,graphKey='',curve,taskTimer=0;
const key='denno-chem-v2-records';
let entries=[],canSave=true;
const valid=e=>e&&Number.isInteger(e.i)&&all[e.i]&&Array.isArray(e.x)&&e.x.length===all[e.i].params.length&&e.x.every((v,k)=>Lab.quantize(all[e.i].params[k],v)===v);
try{entries=JSON.parse(localStorage.getItem(key)||'[]').filter(valid)}catch{canSave=false}
function persist(){
 try{localStorage.setItem(key,JSON.stringify(entries));canSave=true}catch{canSave=false}
 $('count').textContent=entries.length;
}
function toast(s){
 clearTimeout(taskTimer);$('toast').textContent=s;$('toast').classList.add('show');
 taskTimer=setTimeout(()=>$('toast').classList.remove('show'),2100);
}
function fmt(v,n=2){return (+v.toFixed(n)).toString()}
const precision=p=>(String(p[4]).split('.')[1]||'').length;
const inputValue=(p,v)=>v.toFixed(precision(p));
function now(){return all[id].calc(...x)}
function docTitle(){document.title=d.name+' ｜ 電脳実験室'}
function recordState(){
 const saved=entries.some(e=>e.i===id&&x.every((v,k)=>e.x[k]===v));
 $('record').disabled=saved;
 $('record').innerHTML=saved?icon('done')+'記録済み':icon('plusnote')+'ノートに記録';
}
function field([label,unit,lo,hi,step,def,ic],j){
 return `<div class="field"><div class="fieldline"><label for="n${j}" class="${ic}">${icon(ic,18)}${label}</label><div class="num"><input type="number" id="n${j}" inputmode="decimal" min="${lo}" max="${hi}" step="${step}" aria-label="${label} ${unit}">${unit}</div></div>
 <input type="range" id="s${j}" aria-label="${label} ${unit}" min="${lo}" max="${hi}" step="${step}"><div class="bounds"><span>${lo}</span><span>${hi}</span></div></div>`;
}
function updateGraph(){
 const g=d.plot, box=$('chart'), w=box.clientWidth,h=box.clientHeight;
 if(!w||!h)return;
 const [label,unit,xmin,xmax]=d.params[0], dx=xmax-xmin;
 const k=[id,...x.slice(1),w,h].join('-');
 if(k!==graphKey){
  graphKey=k;
  let xx=loopArray(401,j=>xmin+j*dx/400);
  if(id===2)xx=xx.concat(loopArray(199,j=>99.01+j*.01)).sort((a,b)=>a-b);
  const data=xx.map(a=>d.calc(a,...x.slice(1)));
  const peak=Math.max(...g.series.flatMap(s=>data.map(y=>y[s[2]])));
  const ymin=g.min||0,inc=peak>100?20:peak>10?4:peak>2?1:peak>.5?.2:.04;
  const ymax=g.max||Math.max(inc,Math.ceil(peak/inc)*inc);
  const x1=(g.min||ymax<1)?51:40,x2=w-23,y1=27,y2=h-44;
  const X=v=>x1+(v-xmin)/dx*(x2-x1),Y=v=>y2-(y2-y1)*(v-ymin)/(ymax-ymin),ny=g.ny||4;
  let base=tex(1,13,g.y,13,'#506885',550,'start');
  base+=loop(ny+1,j=>{
   const b=ymin+j*(ymax-ymin)/ny,y=Y(b);
   return `<path d="M${x1} ${y}H${x2}" stroke="#dce6f2" ${j?'stroke-dasharray="4 4"':''}/>`+tex(x1-9,y+4,fmt(b,3),12.8,'#5d728e',480,'end')
  });
  base+=loop(g.ticks+1,j=>{
   const b=xmin+j*dx/g.ticks,pos=X(b);
   return `<path d="M${pos} ${y1}V${y2}" stroke="#e1e9f3" ${j?'stroke-dasharray="4 4"':''}/>`+tex(pos,y2+18,fmt(b,3),12.8,'#5d728e',480)
  })+tex((x1+x2)/2,h-4,label+(unit?'（'+unit+'）':''),13,'#506885');
  g.series.forEach(([,col,m],j)=>{
   const line=xx.map((v,n)=>(n?'L':'M')+X(v).toFixed(2)+' '+Y(data[n][m]).toFixed(2)).join(' ');
   if(g.series.length===1)base+=`<defs>${grad('area',[[0,col,.16],[100,col,.015]],true)}</defs><path d="${line}V${y2}H${x1}Z" fill="url(#area)"/>`;
   base+=`<path d="${line}" fill="none" stroke="${col}" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round" ${j===1?'stroke-dasharray="7 4"':j===2?'stroke-dasharray="2 5"':''}/>`;
  });
  curve={base,X,Y,x1,x2,y1,y2,xmin,dx}
 }
 const {base,X,Y,x1,x2,y1,y2}=curve,cx=X(x[0]),cy=Y(r[0]),color=g.series.find(s=>s[2]===0)[1];
 let mark=`<path d="M${cx} ${cy}V${y2}" stroke="${color}" stroke-dasharray="4 4" stroke-width="1.5"/>`;
 const past=entries.filter(e=>e.i===id&&x.slice(1).every((v,j)=>e.x[j+1]===v)&&e.x[0]!==x[0]);
 for(const e of past)mark+=`<circle cx="${X(e.x[0])}" cy="${Y(d.calc(...e.x)[0])}" r="4" fill="white" stroke="${color}" stroke-width="2"/>`;
 for(const s of g.series){
   const y=Y(r[s[2]]);
   mark+=circle(cx,y,7,'white')+circle(cx,y,5.2,s[1])
 }
 const caption=(id===3?'β ':id===5?'B ':id===31?'HCO₃⁻ ':id===1?'結晶 ':'')+fmt(r[0],d.digits[0])+(d.units[0].length<=3?d.units[0]:''),wid=caption.length*8.6+19+(id===1?12:0);
 const ty=cy<y1+26?cy+24:cy-24,tx=Math.max(2,Math.min(w-wid-1,cx+wid+12>x2?cx-wid-10:cx+10));
 mark+=rect(tx,ty-13,wid,25,6,color)+tex(tx+wid/2,ty+5,caption,14,'white',600);
 box.innerHTML=`<svg viewBox="0 0 ${w} ${h}" aria-label="${label} ${x[0]} ${unit}、${d.names[0]} ${caption}" role="img">${base}${mark}</svg>`;
 $('chartFoot').innerHTML=icon('cursor',15)+'グラフで'+label+'を変更'+(past.length?'　○ 記録した値':'');
}
function draw(){
 const s=drawExperiment(id,x,r,detailStates[id],$('stage').clientWidth<505);
 $('scene').innerHTML=s.html;$('stageTag').textContent=s.tag;
 $('normal').setAttribute('aria-pressed',!detailStates[id]);$('detail').setAttribute('aria-pressed',detailStates[id]);
}
function update(){
 r=now();
 $('readout').classList.toggle('wide',d.names[0].length>8||d.units[0].length>3);
 d.params.forEach((p,j)=>{
   const n=$('n'+j),s=$('s'+j);if(document.activeElement!==n)n.value=inputValue(p,x[j]);
   s.value=x[j];s.style.setProperty('--pct',100*(x[j]-p[2])/(p[3]-p[2])+'%');
 });
 d.actions.forEach(([label,a],j)=>{
   const b=$('act'+j);b.disabled=(d.add&&x[0]+a>d.params[0][3])||(a==='step'&&x[0]>199.9);
   if(a==='play')b.innerHTML=playing?icon('pause',16)+'停止':icon('play',16)+'再生'
 });
 $('readout').innerHTML=d.names.map((name,j)=>`<div class="${j?'subval':'bigLabel'}">${name}${j?`<b>${r[j].toFixed(d.digits[j])} ${d.units[j]}</b>`:`<strong>${r[j].toFixed(d.digits[j])}<small>${d.units[j]}</small></strong>`}</div>`).join('');
 draw();updateGraph();recordState();
}
function pause(){
 cancelAnimationFrame(anim);
 if(playing){playing=false;$('act0').innerHTML=icon('play',16)+'再生'}
}
function run(){
 if(playing){pause();return}
 const end=d.params[0][3]; if(x[0]>=end)x[0]=0;
 playing=true;
 const start=performance.now(),t=x[0];update();
 function frame(ms){
  const val=Math.min(end,t+(ms-start)/1000);
  const next=Lab.quantize(d.params[0],val);
  if(next!==x[0]){x[0]=next;update()}
  if(next>=end)pause();
  if(playing)anim=requestAnimationFrame(frame);
 }
 anim=requestAnimationFrame(frame)
}
function change(j,v){
 pause();x[j]=Lab.quantize(d.params[j],v);update()
}
function study(){
 $('study').innerHTML=`<h2>${icon('bulb',21)}考えてみよう</h2><p>${d.task}</p>${reveal[id]?`<p class="answer">${d.answer}</p>`:''}<div class="studyfoot"><button class="button" id="try">${reveal[id]?'答えを再現':'問題の条件にする'}</button><button id="answer">${reveal[id]?'答えを隠す':'答えを見る'}</button></div>`;
 $('try').onclick=()=>{setValues(reveal[id]?d.target:(d.start||Lab.initial(id)));seeControls()};
 $('answer').onclick=()=>{reveal[id]=!reveal[id];study();$('answer').focus({preventScroll:true});$('study').scrollIntoView({block:'nearest'})}
}
function setValues(v){
 pause();values[id]=v.slice();x=values[id];update()
}
function seeControls(){if($('controls').getBoundingClientRect().top<0)$('controls').scrollIntoView({block:'center'})}
function select(i,scroll=false){
 pause();id=i;d=all[i];x=values[i];docTitle();
 const chapter=lessonFor[d.code];
 $('lesson').href='books.html#'+chapter;
 $('lesson').textContent=d.grade+'の教科書　第'+Number(chapter.slice(-2))+'章';
 drawNav(d.grade);
 if(scroll&&location.hash!=='#'+d.code)history.replaceState(null,'','#'+d.code);
 $('sample').textContent=d.sample;
 $('title').textContent=d.name;$('grade').textContent=d.grade;$('question').textContent=d.q;
 $('controls').style.setProperty('--accent',d.color);
 $('switch').hidden=![0,1,3,5].includes(i);
 $('normal').textContent=i===3||i===5?'粒子':'外観';
 $('detail').textContent=i===3||i===5?'割合':'粒子';
 $('sliders').innerHTML=d.params.map(field).join('');
 d.params.forEach((p,j)=>{
   const n=$('n'+j),s=$('s'+j);
   s.oninput=()=>change(j,+s.value);
   n.onfocus=()=>{pause();n.select()};
   n.onkeydown=e=>{if(e.key==='Enter')n.blur();if(e.key==='Escape'){n.value=inputValue(p,x[j]);n.blur()}};
   n.oninput=()=>{if(n.validity.valid&&n.value!=='')change(j,+n.value)};
   n.onblur=()=>{if(n.value!=='')change(j,n.valueAsNumber);n.value=inputValue(p,x[j])};
 });
 $('actions').innerHTML=d.actions.map(([name,a],j)=>`<button id="act${j}" ${d.add?'aria-label="水を'+a+' g加える"':''}>${name}</button>`).join('');
 d.actions.forEach(([,v],j)=>$('act'+j).onclick=()=>{
  if(v==='play')run();
  else change(0,v==='peak'?Lab.peakTime(x[1],x[2]):v==='step'?x[0]+.1:d.add?x[0]+v:v)
 });
 $('chartHeading').innerHTML=icon('plot',20)+d.plot.title;
 $('legend').innerHTML=d.plot.series.filter(()=>d.plot.series.length>1).map(([v,c])=>`<span><i style="background:${c}"></i>${v}</span>`).join('');
 study();update();
 if(scroll)window.scrollTo({top:0});
}


function modal(title,html,wide=false){
 pause();
 $('dialog').classList.toggle('notes',wide);
 $('modalTitle').innerHTML=title;$('body').innerHTML=html;
 if(!$('dialog').open)$('dialog').showModal();
 $('dialog').scrollTop=0
}
function theory(){
 modal(icon('book')+d.name+'の原理',`<div class="methodTag">${d.sample}</div><h3>${d.method}</h3><div class="formula">${d.expr}</div><h3>計算の手順</h3><p>${d.how}</p><h3>今の条件で計算すると</h3><div class="formula">${id===0?'':worked(id,x,r)+'<hr>'}${d.work(x,r)}</div><h3>モデルの前提と限界</h3><p>${d.limit}</p><h3>参考資料</h3><div class="ref">${refLinks(d.ref)}</div>`)
}
function notes(restorePos=0){
 const html=entries.length?`<div class="noteline"><strong>${entries.length} 件の記録</strong><button id="csv" class="button">${icon('save',16)}CSVを保存</button></div><div class="entries">${entries.map(({i,x:v},j)=>{
   const spec=all[i],out=spec.calc(...v);
   return `<div class="entry"><div><b>${spec.name}</b><em>${spec.names[0]} ${out[0].toFixed(spec.digits[0])} ${spec.units[0]}</em>
   <small>${spec.params.map(([name,unit],k)=>name+' '+v[k]+' '+unit).join(' ／ ')}</small><small>${spec.names.slice(1).map((name,k)=>name+' '+out[k+1].toFixed(spec.digits[k+1])+' '+spec.units[k+1]).join(' ／ ')}</small></div>
   <button data-restore="${j}" class="button">条件を再現</button><button class="iconBtn" aria-label="${spec.name}の記録を削除" data-erase="${j}">${icon('trash',18)}</button></div>`
 }).join('')}</div>`:`<h3>まだ記録がありません</h3><p>実験条件を決めて「ノートに記録」を押すと、ここで結果を比べたり、条件を再現したりできます。</p>`;
 modal(icon('note')+'実験ノート',`<p class="ref">${canSave?'記録はこのブラウザに保存されます。ブラウザのデータを消すと記録も消えます。':'ブラウザに保存できないため、記録はこのページを閉じるまで有効です。'}記録は計算値です。実物の測定値ではありません。</p>`+html,true);
 $('dialog').scrollTop=restorePos;
 if($('csv'))$('csv').onclick=csv;
 document.querySelectorAll('[data-restore]').forEach(b=>b.onclick=()=>{
  const e=entries[+b.dataset.restore];values[e.i]=e.x.slice();$('dialog').close();select(e.i,true);toast('記録した条件に戻しました')
 });
 document.querySelectorAll('[data-erase]').forEach(b=>b.onclick=()=>{
   const j=+b.dataset.erase,old=b.closest('.entry');
   old.querySelector('[data-restore]').remove();b.outerHTML=`<button class="button" data-confirm>削除する</button><button data-cancel>やめる</button>`;
   old.querySelector('[data-confirm]').onclick=()=>{entries.splice(j,1);persist();recordState();updateGraph();notes($('dialog').scrollTop)};
   old.querySelector('[data-cancel]').onclick=()=>notes($('dialog').scrollTop)
 })
}
function csv(){
 const rows=[['記録番号','区分','実験名',...['条件1','条件2','条件3','結果1','結果2','結果3'].flatMap(n=>[n,'値','単位'])]];
 entries.forEach(({i,x:v},j)=>{
  const s=all[i],v2=s.calc(...v),line=[entries.length-j,'仮想実験',s.name];
  for(let n=0;n<3;n++)line.push(...(s.params[n]?[s.params[n][0],v[n],s.params[n][1]]:['','','']));
  for(let n=0;n<3;n++)line.push(...(s.names[n]?[s.names[n],+v2[n].toFixed(8),s.units[n]]:['','','']));
  rows.push(line)
 });
 const data=rows.map(row=>row.map(v=>'"'+String(v).replaceAll('"','""')+'"').join(',')).join('\r\n');
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob(['\uFEFF',data],{type:'text/csv;charset=utf-8'}));a.download='DennoLab.csv';a.click();
 setTimeout(()=>URL.revokeObjectURL(a.href),5000)
}

function safety(){
 modal(icon('shield')+'安全・コンプライアンス方針',`<h3>このページは化学の計算教材です</h3>
 <p>中学・高校・大学の教科書は自主制作の学習用副教材です。検定教科書や資格認定教材ではありません。実験36題と反応図鑑36件の物質と条件は固定されています。元素周期表は用途と反応の概要を示します。化学式エディタでは、一つの式から原子数・式量・電荷を計算できます。入力した式の実在性や安定性を判定したり、任意の試薬の混合・反応予測や実験装置への接続を行ったりする機能はありません。</p>
 <h3>画面の条件を実物で再現しないでください</h3>
 <p>調製・合成・加熱・廃棄の手順、装置の運転条件は提供しません。危険性、飲食の可否、保護具、法令適合の判定には使えません。実物を扱う場合は、所属先の安全管理者や教員の指示、適用される法令、施設の規程、安全データシート（SDS）を確認してください。</p><p class="ref"><a target="_blank" rel="noopener noreferrer" href="https://www.mext.go.jp/content/20230626-mxt_kyoikujinzai02-000033064_05.pdf#page=134">文部科学省『中学校学習指導要領解説 理科編』観察・実験の安全への配慮</a></p>
 <h3>実在する物質と学習用の仮定</h3>
 <p>物質名は実在のものです。「原理と計算式」に参照資料、計算方法、簡略化した条件を示します。画面上の結果はシミュレーション値です。速度係数や捕集率などの仮定、図の配色や粒子数を実測値とみなすことはできません。法令適合や安全性の認証を示すものではありません。</p>
 <h3>記録とプライバシー</h3>
 <p>計算はこの端末内で行います。教科書の読了マークと文字サイズ、実験ノートの条件をブラウザのローカルストレージに保存し、アプリから外部へ送信しません。読了マークは各章で解除でき、実験ノートの記録も削除できます。CSVはご自身で管理してください。配信元やリンク先のアクセス記録は各サービスの方針に従います。</p>
 <h3>出典と表現</h3><p>数値の参照先は実験別に掲載しています。図は教材用に描いた模式図で、資料提供元による監修や推奨を意味しません。</p>`)
}
function help(){
 closeMenu();
 modal(icon('help')+'使い方',`<h3>まず水を100 g足す</h3><p>中学の「水溶液の濃度」を選び、リセットして「水 +100 g」を押すと、食塩は10 gのまま全体が200 gになります。はかりと濃度を比べてみましょう。</p>
 <h3>条件を変える</h3><p>スライダーのほか、数値入力やグラフの横位置でも条件を変えられます。範囲外の入力は上下限に、端数は設定刻みに合わせます。「リセット」は今の実験だけを初期値に戻します。</p>
 <h3>比べて確かめる</h3><p>「ノートに記録」で条件と結果を保存できます。横軸以外の条件が同じ記録をグラフに白丸で表示します。再生は表示上の時間を進めます。換算時間は実時間を表しません。</p>
 <h3>図の読み方</h3><p>食塩水の粒子は水が青、食塩が紫で各点が1 g分、再結晶は溶けたショ糖1点が約5 g分です。分子運動や衝突の再現ではありません。数値は条件欄で、根拠や限界は「原理と計算式」で確認できます。中学・高校・大学は学習難度の目安です。</p>`)
}
const levels=['中学','高校','大学'];
const tint=j=>all[j].art??((Number(all[j].code.slice(1))-1)%6);
function drawNav(grade){
 $('levels').innerHTML=levels.map((g,k)=>`<button data-level="${k}" aria-pressed="${g===grade}">${g}</button>`).join('');
 $('levels').querySelectorAll('button').forEach(b=>b.onclick=()=>drawNav(levels[+b.dataset.level]));
 const indices=all.map((a,i)=>i).filter(i=>all[i].grade===grade);
 $('nav').innerHTML=indices.map(i=>`<button data-id="${i}" aria-current="${i===id}">${mini(tint(i),all[i].color)}${all[i].name}</button>`).join('');
 $('nav').querySelectorAll('button').forEach(b=>b.onclick=()=>{closeMenu();select(+b.dataset.id,true)});
 const current=$('nav').querySelector('[aria-current=true]');
 if(current)$('nav').scrollTop=Math.max(0,current.offsetTop-$('nav').clientHeight+current.offsetHeight);
}
function showList(){
 closeMenu();
 modal(icon('grid')+'全36題から選ぶ',`<div class="directory">${levels.map(g=>`<section><h3>${g}　12題</h3>${all.map((o,i)=>o.grade===g?`<button data-i="${i}"><b>${o.name}</b><span>${o.sample}</span></button>`:'').join('')}</section>`).join('')}</div>`,true);
 $('body').querySelectorAll('[data-i]').forEach(b=>b.onclick=()=>{$('dialog').close();select(+b.dataset.i,true)})
}
function refLinks(s){
 return s.split(' ').map(k=>{const [title,url]=sources[k];return `<a rel="noopener noreferrer" target="_blank" href="${url.replaceAll('&','&amp;')}">${title}</a>`}).join('<br>')
}
function startFromLink(){
 const [code,params]=location.hash.slice(1).split('/');
 const i=all.findIndex(o=>o.code===code);
 if(i>=0&&params&&/^[0-9.,-]{1,65}$/.test(params)){
  const next=params.split(',').map(n=>n===''?NaN:Number(n));
  if(valid({i,x:next}))values[i]=next;
 }
 select(Math.max(0,i),false);
 if(code==='policy')safety();
 if(code==='list')showList()
}

function closeMenu(){$('rail').classList.remove('open');$('mask').hidden=true}
function expand(){
 const big=$('stage').classList.toggle('big');
 $('expand').innerHTML=icon(big?'shrink':'expand');
 $('expand').setAttribute('aria-label',big?'元の大きさに戻す':'観察図を拡大');
 for(const el of [document.querySelector('header'),$('rail'),document.querySelector('.heading'),$('controls'),document.querySelector('.chartPanel'),$('study')])el.inert=big;
 draw()
}
document.querySelectorAll('[data-ico]').forEach(el=>el.insertAdjacentHTML('afterbegin',icon(el.dataset.ico,el.id==='reset'?16:19)));
$('safety').setAttribute('aria-label','安全・コンプライアンス方針');
$('terms').onclick=safety;$('allList').onclick=showList;
$('normal').onclick=()=>{detailStates[id]=false;draw()};
$('detail').onclick=()=>{detailStates[id]=true;draw()};
$('menu').onclick=()=>{$('rail').classList.add('open');$('mask').hidden=false;$('closemenu').focus()};
$('closemenu').onclick=$('mask').onclick=closeMenu;
$('expand').onclick=expand;
$('reset').onclick=()=>{setValues(Lab.initial(id));toast('実験条件を初期値に戻しました')};
$('theory').onclick=theory;$('safety').onclick=safety;$('help').onclick=help;
$('notebook').onclick=()=>notes();
$('record').onclick=()=>{
 pause();entries.unshift({i:id,x:x.slice()});persist();recordState();updateGraph();
 toast(canSave?'実験ノートに記録しました':'このページ内に一時記録しました')
};
$('count').textContent=entries.length;
$('close').onclick=()=>$('dialog').close();
$('dialog').onclick=e=>{
 if(e.target===$('dialog')){const p=e.target.getBoundingClientRect();if(e.clientX<p.left||e.clientX>p.right||e.clientY<p.top||e.clientY>p.bottom)$('dialog').close()}};
document.addEventListener('keydown',e=>{
 if(e.key==='Escape'&&!$('dialog').open){
  if($('stage').classList.contains('big'))expand();else closeMenu();
 }
});
document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()});
function seek(ev){
 const {x1,x2,xmin,dx}=curve;
 change(0,xmin+(ev.clientX-$('chart').getBoundingClientRect().left-x1)/(x2-x1)*dx)
}
$('chart').onpointerdown=e=>{if(e.button===0&&e.pointerType!=='touch'){$('chart').setPointerCapture(e.pointerId);seek(e)}};
$('chart').onpointermove=e=>{if($('chart').hasPointerCapture(e.pointerId)&&e.pointerType!=='touch')seek(e)};
$('chart').onclick=e=>{if(e.pointerType==='touch'||e.pointerType===undefined)seek(e)};
startFromLink();
window.addEventListener("hashchange",startFromLink);
new ResizeObserver(updateGraph).observe($('chart'));
new ResizeObserver(draw).observe($('stage'));
window.addEventListener('resize',()=>{if(window.innerWidth>1020)closeMenu()});

