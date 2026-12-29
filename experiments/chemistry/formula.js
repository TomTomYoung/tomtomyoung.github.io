'use strict';
const samples=['H2O','2H2O','H2O2','CO2','NaCl','Ca(OH)2','Fe2(SO4)3','CuSO4·5H2O','SO4^2-','NH4^+','C6H12O6'];
main.innerHTML=`<div class="headline"><div><h1>化学式エディタ</h1><p>左の係数と右下の添字を変えて、原子の個数と式量を比べよう。</p></div><a class="button" href="reactions.html">反応式の係数合わせ</a></div>
<div class="editorLayout"><section class="card entry">
<label for="entry"><b>化学式を入力</b></label><div class="typeRow"><input id="entry" aria-describedby="format" placeholder="例　Ca(OH)2" maxlength="120" spellcheck="false" autocorrect="off" autocomplete="off" autocapitalize="off"><button class="plain" id="reset">初期値</button></div>
<div class="row" id="samples">${samples.map(f=>`<button data-f="${f}" class="pill" title="${named(ion(Chem.parse(f)))}">${pretty(f)}</button>`).join('')}</div>
<p id="format" class="subtle">半角で H2O、イオンは Fe^3+、結晶水は CuSO4·5H2O。下付き数字も読めます。</p>
<div id="error" role="alert" hidden class="error"></div>
<div id="valid"><div class="model" id="model"></div><div id="steps" class="row"></div><div id="tip"></div></div>
</section><section class="card result" id="result" aria-live="polite"></section></div>
<section class="card explain" id="basics"><h2>式の読み方と計算の原理</h2>
${reading('元素記号・分子式・組成式は何を表す？',`<p>元素記号の最初は大文字、2文字目は小文字です。CO は炭素 C と酸素 O からなる一酸化炭素、Co はコバルト。大文字を変えるだけで読み方が変わります。</p>
<p>水の分子式 H₂O は1分子の中身を示します。一方、固体の食塩では陽イオンと陰イオンが結晶全体に並びます。組成式 NaCl はナトリウムと塩素の個数比 1 対 1 を示します。ここではどちらも「式1単位」と呼びます。</p>
<p>単体でも、酸素分子 O₂ とオゾン O₃ のように原子の組み合わせが違えば性質は変わります。</p><div class="row">${['CO','Co','O2','O3'].map(f=>toFormula(f,named(f))).join('')}</div>`)}
${reading('係数と添字で何が変わる？',`<p>2H₂O は水が2単位。先頭の2がすべての原子に掛かります。H₂O₂ は過酸化水素1分子です。Oの右下の2は、1分子に入る酸素原子の数を表します。</p><p>係数は式の量を変え、添字は式自体を変えます。反応式で数を合わせるときは係数だけを動かします。係数1と添字1はふつう省きます。</p><div class="row">${['2H2O','H2O2'].map(f=>toFormula(f)).join('')}</div>`)}
${reading('括弧・中点・イオンの電荷はどこまで掛かる？',`<p>Ca(OH)₂ は括弧の中の O と H が2個ずつで、Ca は1個です。CuSO₄·5H₂O では中点の後の5は水だけに掛かり、酸素は4＋5＝9個。中点には半角のピリオドも使えます。小数は扱いません。</p><p>SO₄²⁻ の右上はイオン全体の電荷です。SO4^2- と入力します。NH4+ の4は水素の添字なので、電荷は＋1。複数単位の電荷は係数倍になります。</p>`)}
${reading('式量、モル質量、質量百分率はどう違う？',`<p>式量は、式1単位に含まれる各元素の原子量を個数分だけ足した相対値です。分子の場合は分子量と呼びます。物質量1 molに含まれる粒子の数は、正確に 6.02214076 × 10²³ 個です。</p><span class="math">式量 ＝ Σ (個数 × 原子量)　　質量 m ＝ 物質量 n × モル質量 M</span><p>通常の化学の精度では、モル質量を g/mol で表した数値を式量と同じとみなせます。各元素の寄与を式量で割ると質量分率になります。イオンの電子の質量差や同位体組成の違いは省略しています。</p><p>数えた個数の最大公約数で割ると、元素の最簡整数比になります。C₆H₁₂O₆ なら CH₂O。最簡比だけから分子の大きさは決まりません。</p>`)}
${reading('同じ分子式なら同じ物質？',`<p>エタノール CH₃CH₂OH とジメチルエーテル CH₃OCH₃ は、どちらも分子式が C₂H₆O です。原子のつながりが違う異性体であり、式量が同じでも性質は異なります。式だけでは、物質の実在、結合の形、安定性、反応の進み方は決まりません。</p><div class="row">${['CH3CH2OH','CH3OCH3'].map(f=>toFormula(f,named(f))).join('')}</div>`)}
${reading('計算アルゴリズムと出典',`<p>先頭の係数と末尾の電荷を分け、元素記号と添字を左から読みます。括弧に入ると内側を同じ方法で集計し、閉じ括弧の後の数倍にして外側へ戻します。これを再帰下降構文解析といいます。中点で区切った部分を足した後、最後に先頭の係数を掛けます。</p><p>式量の計算にはCIAAWの簡略標準原子量の中心値を用い、表示は丸めます。不確かさの伝播は計算しません。標準値のない元素が入るときは式量の表示を止めます。係数・添字は1〜999、括弧は8段までです。</p>${refs('formula hydr mass weight os')}`)}
</section>`;
const box=$('entry'),palette={H:'#c3deff',O:'#ef6765',C:'#454f66',N:'#4977ea',S:'#eab637',Cl:'#46b382',Na:'#9866ce',Fe:'#c36a45',Cu:'#168f97',Ca:'#a277cc',P:'#e6802b',Mg:'#3196b8'};
const pigment=s=>palette[s]||'#5390cb';
const modelData={
 H2O:[[['H',-44,20],['O',0,-13],['H',44,20]],[[0,1],[1,2]]],
 H2O2:[[['H',-65,20],['O',-23,-12],['O',23,12],['H',65,-20]],[[0,1],[1,2],[2,3]]],
 O2:[[['O',-25,0],['O',25,0]],[[0,1]]],O3:[[['O',-49,15],['O',0,-15],['O',49,15]],[[0,1],[1,2]]],
 H2:[[['H',-21,0],['H',21,0]],[[0,1]]],N2:[[['N',-25,0],['N',25,0]],[[0,1]]],
 CO2:[[['O',-52,0],['C',0,0],['O',52,0]],[[0,1],[1,2]]],
 CH4:[[['H',-40,-34],['H',43,-30],['H',-42,33],['H',39,34],['C',0,0]],[[0,4],[1,4],[2,4],[3,4]]],
 NH3:[[['H',0,-43],['H',-43,25],['H',43,25],['N',0,0]],[[0,3],[1,3],[2,3]]]
};
function spheres(v){
 const unit=Object.entries(v.unit),spec=!v.charge&&modelData[v.body];
 if(v.electron)return '<div class="beads">e⁻</div>';
 if(!spec)return `<div class="beads">${unit.map(([s,n])=>`<span><b style="--el:${pigment(s)}">${s}</b> × ${n}</span>`).join('')}</div>`;
 const [pts,bonds]=spec,amount=Math.min(v.k,3),W=amount===1?330:amount*187;
 const body=bonds.map(([a,b])=>`<line stroke="#a4bad4" stroke-width="9" x1="${pts[a][1]}" y1="${pts[a][2]}" x2="${pts[b][1]}" y2="${pts[b][2]}"/>`).join('')+pts.map(([s,x,y])=>`<circle cx="${x}" cy="${y}" r="${s==='H'?18:26}" fill="url(#orb${s})" stroke-opacity=".35" stroke="#244674"/><text x="${x}" y="${y+6}" fill="${s==='H'?'#2c5385':'white'}" font-weight="bold" text-anchor="middle" font-family="Arial" font-size="17">${s}</text>`).join('');
 return `<svg viewBox="0 0 ${W} 133" role="img" aria-label="分子の模式図"><defs>${unit.map(([s])=>`<radialGradient id="orb${s}" cx=".32" cy=".25" r=".78"><stop stop-color="${s==='H'?'white':pigment(s)}"/><stop offset=".65" stop-color="${pigment(s)}"/><stop offset="1" stop-color="${s==='H'?'#93b6e1':s==='O'?'#c53b46':s==='N'?'#2855bb':'#212f4d'}"/></radialGradient>`).join('')}</defs>${Array.from({length:amount},(_,j)=>`<g transform="translate(${W*(j+.5)/amount} 65)">${body}</g>`).join('')}</svg>`
}
let current;
function render(keep=false){
 let v;
 try{ v=Chem.parse(box.value) }
 catch(e){
  current=null;$('valid').hidden=true;$('error').hidden=false;$('error').textContent=e.message;
  $('result').innerHTML='<h2>原子数と式量</h2><p class="subtle">式を読み取れると、ここに原子の内訳が表示されます。</p>';
  box.setAttribute('aria-invalid','true');return
 }
 current=v;$('valid').hidden=false;$('error').hidden=true;box.removeAttribute('aria-invalid');
 const {body,unit,counts,charge:ch,k,total,mass,parts}=v;
 const spec=!ch&&modelData[body],which=ion(v),name=named(which);
 $('model').innerHTML=`<div class="showFormula">${pretty(v)}</div><strong>${esc(name||'入力した式')}</strong>${spheres(v)}<small>${v.electron?'電荷 −1 の粒子':spec?('分子の模式図'+(k>3?'（先頭の3単位のみ）':'')+' · 結合の種類は省略'):'式1単位の内訳 · 原子の並び方は示しません'}</small>`;
 const easy=/^(?:[A-Z][a-z]?\d*)+$/.test(body)&&!ch&&parts[0].terms.length<=5;
 const controls=v.electron?[]:[['係数',k],...(easy?parts[0].terms.map(t=>[t.text+' の添字',t.repeat]):[])];
 if(!keep)$('steps').innerHTML=controls.map(([title],j)=>`<div><small>${title}</small>${deltas(j,title)}</div>`).join('');
 controls.forEach(([,n],j)=>setDelta($('steps'),j,n,999));
 let tip=v.electron?'電子は原子を含みません。':k!==1?'先頭の '+k+' は式全体の倍率です。式1単位の質量は変わりません。':body==='H2O'?'係数を2にすると水が2分子、Oの添字を2にすると過酸化水素です。':body==='H2O2'?'水と比べて酸素が1個多く、物質の性質も変わります。':!name?'原子の個数を集計しました。この組成の物質が実在するかは判定できません。':'同じ組成の異性体がある場合、物質名は代表例です。';
 $('tip').textContent=tip;
 let breakdown=Object.entries(unit).map(([s,n])=>{
  const atom=Chem.by[s],pct=mass!==null?100*n*Number(atom.m)/mass:null;
  return `<div class="elemLine"><a href="elements.html#${s}"><span class="ball" style="--el:${pigment(s)}">${s}</span>${atom.name}</a><b>${fmt(counts[s])} 個</b><div>${pct===null?'—':pct.toFixed(2)+' %'}<div class="track"><i style="background:${pigment(s)};width:${pct||0}%"></i></div></div></div>`
 }).join('');
 const rel=RX.filter(r=>r.formulas.includes(which));
 function expansion(symbol){
  let terms=[];
  for(const part of parts)for(const t of part.terms){
   let n=t.atom[symbol];if(!n)continue;
   let u=[n,t.repeat,part.mult].filter(val=>val!==1);if(!u.length)u.push(1);
   terms.push(u.join(' × '))
  }
  const value=terms.join(' ＋ ');
  return symbol+' は '+(k===1&&terms.length===1&&value===String(counts[symbol])?'':(k===1?value:'('+value+') × '+k)+' ＝ ')+fmt(counts[symbol])+' 個'
 }
 let details=parts.map(p=>`<p><b>${pretty(p.formula)}</b> ${p.mult!==1?'× '+p.mult:''}　${p.terms.map(t=>t.text.match(/^\[|^\(/)?pretty(t.text)+' の中を '+t.repeat+' 倍':t.text+' が '+t.repeat+' 個').join('、')}</p>`).join('');
 $('result').innerHTML=`<h2>原子数と式量</h2><div class="readouts"><div><small>原子の合計</small><b>${fmt(total)}<small> 個</small></b></div><div><small>式量（1単位）</small><b>${mass===null?'算出対象外':fmt(mass)}</b></div><div><small>総電荷（e）</small><b>${ch>0?'+':''}${ch*k}</b></div></div>
 ${v.electron?'<p>電子には元素の内訳はありません。</p>':`<div class="elemLine cap"><span>元素</span><span>全体の個数</span><span>質量百分率</span></div>${breakdown}
 <div class="rule workings"><h3>どう数えた？</h3>${details}<p>${Object.keys(unit).map(expansion).join('<br>')}。</p>
 ${ch?`<p>電荷は1単位につき ${ch>0?'+':''}${ch}。全体で ${ch} × ${k} ＝ ${ch*k} です。</p>`:`<p>最も簡単な原子数の比で表すと <b>${pretty(v.reduced)}</b> です。</p>`}
 ${mass===null?'<p>簡略標準原子量がない元素を含むため、式量・質量百分率は求めません。</p>':`<span class="math">${Object.entries(unit).map(([s,n])=>Chem.by[s].m+' × '+n).join(' ＋ ')} ＝ <b>${fmt(mass)}</b></span><p>1 mol あたり約 ${fmt(mass)} g です。${ch?'電子の質量の増減は省略しています。':''}</p>`}</div>`}
 ${rel.length?`<h3 class="rule">この式が出てくる反応</h3><div class="row related">${rel.map(toRx).join('')}</div>`:''}`;
}
$('steps').onclick=e=>{
 let b=e.target.closest('button');if(!b||!current)return;
 let i=+b.dataset.idx,v=current,k=v.k,d=+b.dataset.d,formula=v.body;
 if(!i)k+=d;
 else formula=v.parts[0].terms.map((t,j)=>{let n=t.repeat+(i===j+1?d:0);return t.text+(n===1?'':n)}).join('');
 box.value=(k===1?'':k)+formula+(v.charge?'^'+charge(v.charge).replace('−','-'):'');
 render(true)
};
function loadFormula(f){box.value=f;render()}
$('samples').onclick=e=>{const f=e.target.closest('button')?.dataset.f;if(f)loadFormula(f)};
$('reset').onclick=()=>loadFormula('H2O');
box.oninput=()=>render();
window.onhashchange=()=>loadFormula(hash()||'H2O');window.onhashchange();
