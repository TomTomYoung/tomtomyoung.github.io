'use strict';
const param=new URLSearchParams(location.search).get('element');
let element=Object.hasOwn(Chem.by,param)?param:'',group=-1;
let active=RX.find(r=>r.id===hash())||RX.find(r=>!element||r.model.keys.includes(element))||RX[0],coef=[],practice=false;
const flat=(r,live=false)=>r.formulas.map((s,j)=>(!j?'':j===r.left.length?(r.rev?' ⇌ ':' → '):' ＋ ')+pretty(s,live?coef[j]:r.model.solution[j])).join('');
const letter=j=>'abcdefghi'[j];
main.innerHTML=`<div class="headline"><div><h1>化学反応図鑑</h1><span class="count">36 反応</span><p>式の前の数を変えて、反応の前後で原子数と電荷がそろうか確かめよう。</p></div><div class="row">${searchBox('反応を検索','反応名・物質・化学式')}<button class="button" id="how">反応式の読み方</button></div></div>
<div class="row" id="categories">${['すべて',...FAMILIES].map((n,j)=>`<button class="pill" data-group="${j-1}">${n}</button>`).join('')}</div>
<div class="rxLayout"><section class="card library"><div class="between"><b id="totalRx" aria-live="polite"></b><button class="plain" id="clear">条件を解除</button></div><div id="choices"></div></section><article id="reaction" class="card"></article></div>
<section id="guide" class="card explain"><h2>反応式を読む原則</h2>
${reading('左辺・矢印・右辺の意味',`<p>ふつうは左に反応物、右に生成物を書きます。「＋」で異なる物質を並べ、右上の＋と−はイオンの電荷に使います。→ は書いた向きの変化、⇌ は両向きに進む変化です。</p><p>物質名の後ろの (s) は固体、(l) は液体、(g) は気体、(aq) は水溶液中を表します。この図鑑は原子の数に注目するため状態記号を省き、関係する状態を解説に示します。</p>`)}
${reading('なぜ係数をそろえる？',`<p>化学反応では原子の組み合わせが変わっても、各元素の原子数と総電荷は保存されます。反応式の前の数字は粒子数や物質量の比です。質量の比を読むには、それぞれのモル質量が必要です。</p><p>2H₂ ＋ O₂ → 2H₂O は、分子数の比が 2 対 1 対 2 です。係数を全部2倍しても比は同じ。ふつう最小の正整数比で書き、1を省略します。イオン反応式の電荷は左右が等しければ、合計が0でない場合もあります。</p>`)}
${reading('式が合えば必ず反応する？',`<p>原子と電荷が保存されることは必要条件の一つです。実際の進みやすさには自由エネルギーや濃度、速さには反応経路や活性化エネルギーなどが関わります。触媒は平衡へ到達する速さを変えますが、平衡定数を変えません。</p><p>総括式では途中の物質が消えることがあります。反応式の係数をそのまま反応速度式の指数にできるのは、個々の素反応など限られた場合です。</p><div class="row"><a class="pill" href="index.html#h02">動的平衡の実験</a><a class="pill" href="index.html#u02">逐次反応の実験</a></div>`)}
${reading('係数を自動でそろえる方法',`<p>各物質の係数を未知数とします。元素ごとに、左辺の原子数から右辺の原子数を引いて0と置きます。電荷も同じ方法で1本の式にします。これらを行列 A と係数ベクトル x で書くと Ax = 0 です。</p>
<p>ガウス・ジョルダン消去法で行列を簡約し、自由に選べる係数を1とします。残りを分数のまま求め、分母の最小公倍数を掛け、全体を最大公約数で割ります。この図鑑では係数比が一つに決まる式を選んでいます。物質の種類を予測する機能はありません。</p>${refs('bal os general equil')}`)}
</section>`;
const choices=$('choices'),view=$('reaction'),q=$('query'),narrow=()=>matchMedia('(max-width:860px)').matches;
const mathRow=row=>row.map((v,i)=>!v?'':(v<0?' − ':' ＋ ')+(Math.abs(v)===1?'':Math.abs(v))+letter(i)).join('').replace(/^ ＋ /,'').trim();
function matrixBox(r){
 const {matrix,A,f,keys,solution,common,scale,free}=r.model;
 const draw=M=>`<div class="matrix"><table><thead><tr><th></th>${r.formulas.map((s,j)=>`<th>${letter(j)}<br>${pretty(s)}</th>`).join('')}</tr></thead><tbody>${M.map((row,i)=>`<tr><th>${M===matrix?keys[i]:'行'+(i+1)}</th>${row.map(v=>`<td>${v}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`;
 return `<h3>保存則を方程式にする</h3><p>左から順に係数を ${r.formulas.map((_,i)=>letter(i)).join('、')} とします。右辺を左に移し、元素ごとの個数の差を0と置きます。</p>
 <div class="math">${matrix.map((row,i)=>keys[i]+'　 '+mathRow(row)+' = 0').join('<br>')}</div>
 <p>各列は物質、各行は保存する量です。左辺はそのまま、右辺は符号を反転した値が入ります。</p>${draw(matrix)}
 <h3>行を整理する</h3><p>行を入れ替え、ある行を0以外の数で割り、他の行からその倍数を引いて、各行の先頭の1がある列のほかの成分を0にします。全て0の行は新しい条件を加えません。</p>${draw(A)}
 <p>自由に選べる <b>${letter(free)} = 1</b> と置いて読み取ります。</p><span class="math">${f.map((v,i)=>letter(i)+' = '+v).join('　')}</span>
 <p>分母の最小公倍数 ${common} を掛け、整数の最大公約数 ${scale} で割ります。最小整数比は <b>${solution.join(' ∶ ')}</b> です。</p><div class="math">${flat(r)}</div>${refs('bal os')}`
}
function lesson(r){
 if(!['water','magnesium','methane','neutral','daniell'].includes(r.id))return '';
 return reading('個数の実験　どちらが先に足りなくなる？',`<p>左の粒子を何組分そろえられるでしょうか。ここでは最小整数比の1組を単位とし、端数の組は数えません。</p>
 <div class="row supplies">${r.left.map((s,j)=>`<label>${pretty(s)}　<output id="qty${j}"></output> 個<input type="range" aria-label="${s} の個数" min="0" max="24" id="feed${j}" value="${[7,4][j]}"></label>`).join('')}</div><div id="packs" aria-live="polite"></div><p>個数を係数で割り、小数点以下を切り捨てた商の最小値を取ります。化学量論の「限界反応物」を整数で考えるモデルです。分子の衝突や実際の収率を示すものではありません。</p>`)
}
function packChange(){
 if(!$('feed0'))return;
 let [a,b]=active.model.solution, m=+$('feed0').value,n=+$('feed1').value,units=Math.min(Math.floor(m/a),Math.floor(n/b));
 $('qty0').value=m;$('qty1').value=n;
 $('packs').innerHTML=`<span class="math">min(⌊${m} / ${a}⌋, ⌊${n} / ${b}⌋) ＝ ${units} 組</span><p>余りは ${pretty(active.left[0])} が ${m-units*a} 個、${pretty(active.left[1])} が ${n-units*b} 個。右辺は ${active.right.map((s,i)=>pretty(s)+' が '+active.model.solution[2+i]*units+' 個').join('、')}です。</p>`
}
function renderRx(){
 let r=active;
 practice=false;coef=r.model.solution.slice();
 document.title=r.title+' ｜ 化学反応図鑑';
 let tags=[...new Set(r.model.keys.filter(s=>s!=='電荷'))].map(s=>toEl(s)).join('');
 const matter=(s,j)=>`<div class="matter"><a href="formula.html#${encodeURIComponent(s)}" title="化学式を開く">${pretty(s)}<small>${r.id==='sucrose'&&j===2?'単糖の合計':named(s)}</small></a>${deltas(j,s+' の係数')}</div>`;
 const side=(formulas,i)=>`<div class="side">${formulas.map((s,j)=>matter(s,j+i)).join('<strong>＋</strong>')}</div>`;
 view.innerHTML=`<div class="between"><h2>${r.title}</h2><span class="subtle">${FAMILIES[r.cat]} · ${r.rev?'可逆反応':'順方向の式'}</span></div>
 <div class="equation" id="equation">${side(r.left,0)}<b class="arrow">${r.rev?'⇌':'→'}</b>${side(r.right,r.left.length)}</div>
 <div class="row eqTools"><button id="solve" class="button primary">自動でそろえる</button><button class="button" id="ones">全係数を1に</button><button class="button" id="try">練習する</button><button class="plain" id="showSteps">解き方</button></div>
 <div id="verdict" role="status"></div><div id="check"></div>
 <div class="reading"><h3>何が起きる？</h3><p>${r.why}</p><h3>式の読みどころ</h3><p>${r.read}</p></div>
 <div id="matrixBox">${reading('連立方程式から係数を求める',matrixBox(r))}</div>
 ${lesson(r)}<h3 class="rule">元素や物質を調べる</h3><div class="row" style="margin-top:8px">${tags}${r.lab?`<a class="button" href="index.html#${r.lab}">関連する実験</a>`:''}</div>
 <p class="subtle" style="margin-top:8px">式の各物質を選ぶと化学式エディタが開きます。</p>
 ${reading('参考資料',refs(r.ref))}<button class="plain" id="back">反応の一覧に戻る</button>`;
 $('equation').onclick=e=>{const b=e.target.closest('button');if(b&&!b.disabled){coef[+b.dataset.idx]+=Number(b.dataset.d);evaluate()}};
 $('solve').onclick=()=>{coef=r.model.solution.slice();practice=false;evaluate();highlight()};
 $('ones').onclick=()=>{coef.fill(1);practice=true;evaluate();highlight()};
 $('try').onclick=()=>{coef.fill(1);if(r.model.solution.every(a=>a===1))coef[0]=2;practice=true;evaluate();highlight()};
 $('showSteps').onclick=()=>{let d=$('matrixBox').querySelector('details');d.open=true;d.scrollIntoView({block:'start'})};
 $('back').onclick=()=>{choices.querySelector('[aria-pressed=true]')?.focus({preventScroll:true});$('categories').scrollIntoView({block:'start'})};
 if($('feed0')){$('feed0').oninput=$('feed1').oninput=packChange;packChange()}
 evaluate();highlight()
}
function evaluate(){
 const r=active,{keys,items,solution}=r.model,l=r.left.length;
 coef.forEach((n,j)=>setDelta(view,j,n,24));
 const sums=keys.map(k=>{let tally=[0,0];items.forEach((obj,i)=>{tally[Number(i>=l)]+=coef[i]*(k==='電荷'?obj.charge:obj.unit[k]||0)});return tally});
 const different=sums.findIndex(([a,b])=>a!==b),ok=different===-1,best=coef.every((x,j)=>x===solution[j]);
 let s=best?'原子数と電荷が一致 · 最小整数比':ok?'保存則は成立 · 全係数を '+coef[0]/solution[0]+' で割れます':keys[different]+(keys[different]==='電荷'?'の総和':' の原子数')+'が左右で違います';
 $('verdict').className=ok?'pass':'warn';
 $('verdict').innerHTML=`<div>${flat(r,true)}</div><strong>${s}</strong>`;
 $('check').innerHTML=`<div class="tallies">${sums.map(([a,b],i)=>`<div class="${a===b?'alright':'wrong'}"><b>${keys[i]}</b> <span>${a} ${a===b?'＝':'≠'} ${b}</span></div>`).join('')}</div><p class="subtle">左辺と右辺の合計を比較。${keys.includes('電荷')?'電荷は素電荷を単位にしています。':'どの物質も電気的に中性です。'}</p>`;
}
function highlight(){
 for(const btn of choices.querySelectorAll('button')){
  const r=RX.find(r=>r.id===btn.dataset.id),sel=r===active;
  btn.setAttribute('aria-pressed',sel);btn.querySelector('span').innerHTML=sel&&practice?'係数を合わせてみよう':flat(r)
 }
}
function choose(r,scroll=true){
 active=r;history.replaceState(null,'','#'+r.id);renderRx();
 if(scroll&&(narrow()||view.getBoundingClientRect().top<0)){view.scrollIntoView({block:'start'});view.setAttribute('tabindex','-1');view.focus({preventScroll:true})}
}
function filter(selectFirst=false){
 const text=tag(Chem.normalize(q.value));
 const hits=RX.filter(r=>(group===-1||r.cat===group)&&(!element||r.model.keys.includes(element))&&(!text||r.search.includes(text)));
 $('totalRx').textContent=(element?Chem.by[element].name+' を含む ':'')+hits.length+' 件の反応';
 $('clear').hidden=!text&&!element&&group===-1;
 for(const b of $('categories').querySelectorAll('button'))b.setAttribute('aria-pressed',+b.dataset.group===group);
 choices.innerHTML=hits.map(r=>`<button data-id="${r.id}"><strong>${r.title}</strong><span></span></button>`).join('');
 view.hidden=!hits.length;
 if(!hits.length){choices.innerHTML='<p class="subtle">該当する反応はありません。条件を解除して一覧に戻れます。</p>';return}
 if(selectFirst||!hits.includes(active))choose(hits[0],false);else renderRx();
 let b=choices.querySelector('[aria-pressed=true]');if(b){choices.scrollTop=Math.max(0,b.offsetTop-8);choices.scrollLeft=Math.max(0,b.offsetLeft-4)}
}
function drop(){element='';history.replaceState(null,'',location.pathname+location.hash)}
$('categories').onclick=e=>{let b=e.target.closest('button');if(b){drop();group=+b.dataset.group;q.value='';filter(true)}};
q.oninput=()=>{drop();group=-1;filter(true)};
q.onkeydown=e=>{if(e.key==='Enter'&&!view.hidden)choose(active)};
$('clear').onclick=()=>{q.value='';group=-1;drop();filter()};
choices.onclick=e=>{const b=e.target.closest('button');if(b)choose(RX.find(r=>r.id===b.dataset.id))};
$('how').onclick=()=>{let d=$('guide').querySelector('details');d.open=true;$('guide').scrollIntoView()};
window.onhashchange=()=>{const r=RX.find(r=>r.id===hash());if(r){active=r;group=-1;q.value='';element='';filter();if(narrow())view.scrollIntoView()}};
if(narrow())q.placeholder='反応名・式から探す';filter();if(hash()&&narrow())view.scrollIntoView();
