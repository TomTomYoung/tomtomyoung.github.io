'use strict';
const els=Chem.elements,small=matchMedia('(max-width:760px)');
let selected=Object.hasOwn(Chem.by,hash())?Chem.by[hash()]:Chem.by.Fe,mode=small.matches?'list':'grid',filter=-1;
const alias={Na:'ソーダ',Al:'アルミ',Si:'珪素 硅素 シリコン',B:'硼素',P:'燐',S:'いおう sulphur',Ag:'ぎん',Au:'きん',Cu:'どう',Fe:'てつ',Pt:'プラチナ',W:'wolfram',As:'砒素',Sn:'錫',Hg:'すいぎん',Cs:'cesium',F:'弗素',I:'沃素',H:'すいそ',N:'ちっそ',O:'さんそ',C:'たんそ',Pb:'なまり'};
const where=e=>`第${e.p}周期　${e.g?e.g+'族':family[e.cat]}`;
const square=e=>`<button class="atom g${e.cat}" type="button" data-z="${e.z}" aria-label="${e.z} ${e.s} ${e.name}" title="${e.name}　${where(e)}" style="--y:${e.row+1};--x:${e.col+1}"><small>${e.z}</small><strong>${e.s}</strong><span>${e.name}</span></button>`;
const grid=Array.from({length:18},(_,i)=>`<span class="col" style="grid-column:${i+2};grid-row:1">${i+1}</span>`).join('')+Array.from({length:7},(_,i)=>`<span class="col" style="grid-column:1;grid-row:${i+2}">${i+1}</span>`).join('')+`<span class="fkey" style="grid-row:7">57–71</span><span class="fkey" style="grid-row:8">89–103</span><span class="fbar" style="grid-row:9">ランタノイド</span><span class="fbar" style="grid-row:10">アクチノイド</span><div id="peek"></div>`;
main.innerHTML=`<div class="headline"><div><h1>元素周期表</h1><span class="count">118 元素</span><p>元素を選ぶと、身近な用途や反応相手、関連する化学式を調べられます。</p></div><div class="row">${searchBox('元素を検索','名前・記号・番号・用途')}<div class="switch"><button id="gridMode">周期表</button><button id="listMode">一覧</button></div></div></div>
<div class="periodLayout"><section class="card atlas"><div id="legend" class="row"><button class="filter" data-cat="-1">すべて</button>${family.map((label,i)=>`<button class="filter g${i}" data-cat="${i}"><i></i>${label}</button>`).join('')}</div>
<div id="notice" hidden><span id="matches" role="status"></span><button class="plain" id="clear">絞り込みを解除</button></div>
<div id="scroller"><div id="table" aria-label="元素を選ぶ"></div></div>
<div class="between subtle underneath"><span id="axis">上の数字は族、左は周期。マスの左上が原子番号です。</span><a href="#guide" id="read">周期表の読み方</a></div></section>
<section id="info" class="card" aria-label="選択中の元素"></section></div>
<section class="card explain" id="guide"><h2>周期表の読み方</h2>
${reading('なぜこの順番に並ぶ？','<p>原子番号は原子核にある陽子の数です。水素は1、ヘリウムは2。陽子が1個違うと別の元素です。同じ元素でも中性子の数が違うものを同位体といいます。</p><p>横の列を周期、縦の列を族と呼びます。下の2列は、第6・第7周期の一部を切り出したものです。ランタノイドとアクチノイドの各15元素はここでは個別の族番号を割り当てません。</p>')}
${reading('同じ族で性質が似るのはなぜ？','<p>化学反応には外側の電子が深く関わります。例えばリチウムとナトリウムは、どちらも最外殻に電子が1個あり、電子を1個失って＋1のイオンになりやすい元素です。水素は同じ1族でもアルカリ金属には含めません。</p><p>色は学習用の分類です。17族・18族は位置に基づく分類で、最も重い元素まで同じ強さで反応するという意味ではありません。3〜12族の表示では下の2列を分け、半金属と一部の金属を一色にまとめています。</p>')}
${reading('原子量と電子の図をどう読む？','<p>原子量は炭素12の原子1個の質量の1/12を基準とした相対値です。ここではCIAAWの簡略標準原子量を使います。標準値がない元素では質量数を代入しません。</p><p>原子番号1〜92ではNISTの中性原子の基底状態の配置を電子殻ごとに合計しています。点は電子の個数、円は殻を区別する目印で、軌道や実際の位置ではありません。93以降はこの資料の収録外です。</p>'+refs('iup weight nist'))}
${reading('単体と化合物で何が違う？','<p>単体は1種類の元素からなる物質、化合物は複数の元素が化学的に結び付いた物質です。金属のナトリウムと、食塩の結晶に含まれるナトリウムイオンでは性質が大きく異なります。物質の安全性を元素名から推測できません。</p><p>「反応と性質」は代表例を選んだ概要です。温度、圧力、表面、濃度、化学種で反応は変わります。実物を扱う方法や物質の適合性の資料には使えません。</p>')}
</section>`;
const table=$('table'),q=$('query'),info=$('info');
const searchData=els.map(e=>{const [,,a,b,f,n]=PROFILES[e.z-1];return tag([e.name,e.en,e.s,f,n,family[e.cat],alias[e.s]||'',a,b].join('|'))});
function shell(e){
 if(!e.shells)return `<div class="bigSym">${e.s}</div>`;
 const rings=e.shells.map((n,i)=>{
  let r=22+45*(i+1)/e.shells.length;
  return `<circle r="${r}" stroke="currentColor" stroke-opacity=".4" fill="none"/>`+Array.from({length:n},(_,j)=>{
   let a=2*Math.PI*j/n+i*.56-.73;
   return `<circle cx="${(r*Math.cos(a)).toFixed(2)}" cy="${(r*Math.sin(a)).toFixed(2)}" r="${n>22?2.7:3.5}" fill="currentColor"/>`
  }).join('')
 }).join('');
 return `<svg viewBox="-74 -74 148 148" role="img" aria-label="電子殻ごとの個数　${e.shells.join('、')}">${rings}<circle r="23" fill="currentColor"/><text fill="white" y="7" text-anchor="middle" font-weight="700" font-size="21">${e.s}</text></svg>`
}
function detail(){
 const e=selected,[,en,use,reaction,f,title,links]=PROFILES[e.z-1];
 const rel=RX.filter(r=>r.model.keys.includes(e.s)).sort((a,b)=>Number(b.formulas.includes(f))-Number(a.formulas.includes(f)));
 document.title=e.name+'（'+e.s+'）｜ 元素周期表';
 info.innerHTML=`<div class="profile g${e.cat}"><div><small>原子番号 ${e.z}</small><h2>${e.name}</h2><span>${en}</span><p>${where(e)}</p></div>${shell(e)}</div>
 <div class="facts"><div><small>標準原子量</small><strong>${e.m||'標準値なし'}</strong></div><div><small>電子殻別の個数</small><strong>${e.shells?e.shells.join(' · '):'資料の収録外'}</strong></div></div>
 <h3>何に使う？</h3><p>${esc(use)}</p><h3>何とどう反応する？</h3><p>${esc(reaction)}</p>
 <a class="example" href="formula.html#${encodeURIComponent(f)}"><b>${pretty(f)}</b><span>${esc(title)}<small>化学式を開く</small></span></a>
 ${rel.length?`<h3>関連する反応</h3><div class="row">${rel.slice(0,3).map(toRx).join('')}${rel.length>3?`<a class="plain" href="reactions.html?element=${e.s}">全${rel.length}件</a>`:''}</div>`:''}
 ${reading('この元素の出典と数値',`<p>${e.m?'簡略標準原子量は '+e.m+' ± '+e.err+' です。':'標準原子量が定義されていないため、式量を計算しません。'}</p><div class="links">${ext('https://periodic-table.rsc.org/element/'+e.z+'/'+en.toLowerCase(),'英国王立化学会 · '+en)}${links.map(([t,u])=>ext(u,t)).join('')}</div>`+refs(e.shells?'weight nist':'weight'))}
 <button id="backGrid" class="plain">元素の選択に戻る</button>`;
 $('backGrid').onclick=()=>{table.querySelector('[aria-pressed=true]')?.focus({preventScroll:true});$('legend').scrollIntoView({block:'start'})};
 for(const a of table.querySelectorAll('button.atom'))a.setAttribute('aria-pressed',+a.dataset.z===e.z);
 peek(e)
}
function peek(e){
 if(mode!=='grid')return;
 $('peek').innerHTML=`<div class="g${e.cat}"><strong>${e.s}</strong><div><b>${e.name}</b>　<span>${e.en}</span><br><small>原子番号 ${e.z}　 ·　 原子量 ${e.m||'標準値なし'}</small></div></div>`
}
function pick(e,scroll=false){
 selected=e;history.replaceState(null,'','#'+e.s);detail();
 if(scroll&&matchMedia('(max-width:1040px)').matches){info.scrollIntoView({block:'start'});info.setAttribute('tabindex','-1');info.focus({preventScroll:true})}
}
function update(select=false){
 const query=Chem.normalize(q.value),key=tag(query),num=/^\d+$/.test(key),exact=els.find(e=>e.s===query||tag(e.name)===key||e.en===key)||(!/^[A-Z]{2,}$/.test(query)&&els.find(e=>tag(e.s)===key));
 const hits=els.filter(e=>(filter===-1||filter===e.cat)&&(!key||(num?e.z===Number(key):exact?exact===e:searchData[e.z-1].includes(key))));
 $('notice').hidden=!key&&filter===-1;
 $('matches').textContent=hits.length?hits.length+' 元素が一致':'一致する元素がありません';
 for(const a of $('legend').querySelectorAll('button'))a.setAttribute('aria-pressed',+a.dataset.cat===filter);
 let match=new Set(hits);
 if(select&&hits.length)selected=hits[0];
 if(select&&hits.length)history.replaceState(null,'','#'+selected.s);
 table.className=mode;
 $('gridMode').setAttribute('aria-pressed',mode==='grid');$('listMode').setAttribute('aria-pressed',mode==='list');
 $('axis').textContent=mode==='grid'?'上の数字は族、左は周期。マスの左上が原子番号です。':'原子番号順です。選ぶと用途と反応が開きます。';
 table.innerHTML=mode==='grid'?grid+els.map(square).join(''):hits.map(square).join('');
 if(mode==='grid')for(const b of table.querySelectorAll('button'))b.disabled=!match.has(els[b.dataset.z-1]);
 if(!hits.length){info.innerHTML='<p>条件を変えるか、絞り込みを解除してください。</p>';return}
 detail();
 if(select&&mode==='list')$('scroller').scrollTop=0;
 if(!select&&mode==='list'&&(hash()||!small.matches)){let b=table.querySelector('[aria-pressed=true]');if(b)$('scroller').scrollTop=b.offsetTop-16}
}
table.onclick=e=>{let b=e.target.closest('button');if(b&&!b.disabled)pick(els[b.dataset.z-1],true)};
table.onmouseover=table.onfocusin=e=>{let b=e.target.closest('button');if(b&&!b.disabled)peek(els[b.dataset.z-1])};
table.onmouseleave=()=>peek(selected);
$('legend').onclick=e=>{let b=e.target.closest('button');if(b){filter=filter===+b.dataset.cat?-1:+b.dataset.cat;update(true)}};
$('clear').onclick=()=>{q.value='';filter=-1;update()};
q.oninput=()=>update(true);q.onkeydown=e=>{if(e.key==='Enter'&&table.querySelector('button:not(:disabled)'))pick(selected,true)};
$('gridMode').onclick=()=>{mode='grid';update()};$('listMode').onclick=()=>{mode='list';update()};
$('read').onclick=e=>{e.preventDefault();$('guide').querySelector('details').open=true;$('guide').scrollIntoView()};
window.onhashchange=()=>{if(Object.hasOwn(Chem.by,hash())){q.value='';filter=-1;selected=Chem.by[hash()];update()}};
update();if(small.matches)q.placeholder='名前・記号・用途';if(hash()==='guide')$('read').click();else if(hash()&&small.matches)pick(selected,true);
