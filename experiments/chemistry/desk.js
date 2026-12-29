'use strict';
const $=x=>document.getElementById(x),main=$('main');
const esc=t=>String(t).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const ext=(u,t)=>'<a target="_blank" rel="noopener noreferrer" href="'+esc(u)+'">'+esc(t)+'</a>';
const refs=s=>'<div class="links">'+s.split(' ').map(key=>{let [author,t,u]=SOURCES[key];return ext(u,author+' · '+t)}).join('')+'</div>';
const hash=()=>{try{return decodeURIComponent(location.hash.slice(1))}catch{return ''}};
const searchBox=(label,placeholder)=>'<label class="search"><svg width="19" height="19" viewBox="0 0 24 24" stroke="currentColor" stroke-width="2" fill="none" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="m15 15 6 6"/></svg><input id="query" type="search" autocomplete="off" autocapitalize="off" aria-label="'+label+'" placeholder="'+placeholder+'"></label>';
const reading=(title,body)=>'<details><summary>'+title+'</summary>'+body+'</details>';
const fmt=(x,d=5)=>Number(x.toFixed(d)).toLocaleString('ja-JP',{maximumFractionDigits:d});
const charge=(n)=>!n?'':(Math.abs(n)===1?'':String(Math.abs(n)))+(n>0?'+':'−');
const ion=(obj)=>obj.body+(obj.charge?'^'+charge(obj.charge).replace('−','-'):'');
function pretty(formula,coefficient){
 const f=typeof formula==='string'?Chem.parse(formula):formula;
 let k=coefficient??f.k;
 let parts=esc(f.body).split('·').map((v,j)=>{
  let lead=j?v.match(/^[0-9]*/)[0]:'';
  return lead+v.slice(lead.length).replace(/[0-9]+/g,n=>'<sub>'+n+'</sub>')
 });
 return '<span class="chem">'+(k===1?'':'<b class="coef">'+k+'</b>')+parts.join('·')+(f.charge?'<sup>'+charge(f.charge)+'</sup>':'')+'</span>'
}
const named=f=>NAMES[f]||Chem.by[f]?.name||PROFILES.find(row=>row[4]===f)?.[5]||'';
function toFormula(s,t){return '<a class="pill" href="formula.html#'+encodeURIComponent(s)+'">'+pretty(s)+(t?' '+esc(t):'')+'</a>'}
function toEl(s,more=''){return '<a class="pill" href="elements.html#'+s+'">'+s+' '+Chem.by[s].name+more+'</a>'}
function toRx(r){return '<a class="pill" href="reactions.html#'+r.id+'">'+r.title+'</a>'}
function tag(f){return f.toLowerCase().replace(/[\s^]/g,'').replace(/[ァ-ヶ]/g,c=>String.fromCharCode(c.charCodeAt(0)-96))}
const RX=REACTIONS.map(r=>{const formulas=r.left.concat(r.right),model=Chem.balance(r.left,r.right);return {...r,formulas,model,search:tag([r.title,FAMILIES[r.cat],...formulas,...formulas.map(named),...model.keys.filter(s=>s!=='電荷').map(s=>Chem.by[s].name),r.why,r.read].join('|'))}});
const family=['アルカリ金属','2族元素','3〜12族の金属','その他の金属・半金属','その他の非金属','ハロゲン','貴ガス','ランタノイド','アクチノイド'];
const guideLink='<a href="index.html#policy">安全方針</a>';
function deltas(id,title){return '<div class="step"><button type="button" aria-label="'+title+'を減らす" data-idx="'+id+'" data-d="-1">−</button><output id="val'+id+'"></output><button type="button" aria-label="'+title+'を増やす" data-idx="'+id+'" data-d="1">＋</button></div>'}
function setDelta(root,i,num,limit){$('val'+i).textContent=num;root.querySelector('[data-idx="'+i+'"][data-d="-1"]').disabled=num<=1;root.querySelector('[data-idx="'+i+'"][data-d="1"]').disabled=num>=limit}
