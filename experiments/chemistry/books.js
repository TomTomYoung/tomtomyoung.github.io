'use strict';
(()=>{
 const $=id=>document.getElementById(id);
 const e=t=>String(t).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
 const volumes=[
  ['jr','中学','身近な物質と変化','物質の性質を観察し、粒子で説明する',JR],
  ['hs','高校','構造と化学反応','原子の構造から反応の量と平衡を考える',HS],
  ['uni','大学','一般化学入門','エネルギー・平衡・速度を数式で読む',UNI]
 ];
 const pad=n=>String(n).padStart(2,'0');
 const chapters=volumes.flatMap(([v,stage,book,desc,arr])=>arr.map((c,i)=>({...c,v,stage,book,key:v+pad(i+1),n:i+1,figs:c.links.filter(t=>!t.includes(':'))})));
 for(const c of chapters)if(BookFig.figures[c.key])c.figs.unshift(c.key);
 const marks=new Set(),storageKey='chem-read-1',sizeKey='chem-text-1';
 let current,whole=false,persistent=true;
 const normalize=q=>q.normalize('NFKC').toLowerCase().replace(/\s/g,'');
 const searchable=chapters.map(c=>normalize([c.stage,c.book,c.title,c.lead,...c.terms,c.law,c.note,...c.sections.flat(),...c.example,c.pitfall,...c.questions.flatMap(q=>q[0])].join(' ')));
 try{
  const done=JSON.parse(localStorage.getItem(storageKey)||'[]');
  for(const c of chapters)if(Array.isArray(done)&&done.includes(c.key))marks.add(c.key);
  document.body.classList.toggle('larger',localStorage.getItem(sizeKey)==='1');
 }catch{persistent=false}
 const onSize=()=>$('size').setAttribute('aria-pressed',String(document.body.classList.contains('larger')));
 onSize();
 $('size').onclick=()=>{
  const l=document.body.classList.toggle('larger');onSize();
  try{localStorage.setItem(sizeKey,l?'1':'0')}catch{persistent=false;showStatus()}
 };
 function cover(v){
  const shape=v==='jr'?'<path d="M32 22h16m-12 1v13L23 59q-3 6 5 6h24q7 0 4-6L44 36V23M29 48q5-3 11 0t11 0"/><circle cx="43" cy="56" r="2"/><circle cx="29" cy="32" r="2"/>':
   v==='hs'?'<path d="M40 20l17 10v20L40 60 23 50V30zM40 25l12 7m0 15-12 7M28 34v12m12 14v9"/><circle cx="40" cy="40" r="5"/>' :
   '<ellipse cx="40" cy="43" rx="24" ry="9" transform="rotate(-48 40 43)"/><ellipse cx="40" cy="43" rx="24" ry="9" transform="rotate(48 40 43)"/><ellipse cx="40" cy="43" rx="26" ry="10"/><circle cx="40" cy="43" r="3" fill="white"/>';
  return `<svg class="cover" width="55" height="66" viewBox="0 0 72 88" aria-hidden="true"><rect x="3" y="5" width="64" height="82" rx="5" fill="var(--dark)"/><rect x="8" y="7" width="58" height="77" fill="white" rx="3"/><rect x="3" width="65" height="80" rx="5" fill="var(--vol)"/><path d="M10 0V80" stroke="#16184b" stroke-opacity=".25" stroke-width="3"/><path d="M13 1V79" stroke="white" opacity=".3"/><path d="M17 0L68 63V0Z" fill="white" opacity=".1"/><g fill="none" stroke="white" stroke-width="2.5" stroke-linejoin="round" stroke-linecap="round">${shape}</g></svg>`
 }
 function menu(){
  const {stage,key,v,n}=current,list=chapters.filter(c=>c.v===v);
  const count=list.filter(c=>marks.has(c.key)).length;
  $('volumes').innerHTML=volumes.map(([id,level,title,desc])=>`<a data-vol="${id}" href="#${id}01" ${id===v?'aria-current="true"':''}>${cover(id)}<span><b>${level}</b><strong>${title}</strong><small>${desc}</small></span></a>`).join('');
  const link=c=>`<a href="#${c.key}" ${c.key===key?'aria-current="page"':''}><span>${pad(c.n)}</span><b>${e(c.title)}</b>${marks.has(c.key)?'<i aria-label="読了">✓</i>':''}</a>`;
  $('toc').innerHTML=`<div class="tocTop"><strong>${stage}の目次</strong><small>読了　${count} / 12</small></div>
   <progress value="${count}" max="12" aria-label="${stage}の読了数"></progress>
   <select aria-label="${stage}の目次" id="pick">${list.map(c=>`<option value="${c.key}" ${n===c.n?'selected':''}>${pad(c.n)}　${e(c.title)}${marks.has(c.key)?' ✓':''}</option>`).join('')}</select><nav id="chapters" aria-label="${stage}全12章">${list.map(link).join('')}</nav>`;
  $('pick').onchange=()=>location.hash=$('pick').value;
 }
 function related(t){
  const [prefix,k]=t.split(':'),hash='#'+encodeURIComponent(k);
  if(prefix==='el')return ['elements.html'+hash,'周期表',ATOMS.find(a=>a[0]===k)[1]+' '+k];
  if(prefix==='r')return ['reactions.html'+hash,'反応図鑑',REACTIONS.find(a=>a.id===k).title];
  if(prefix==='f')return ['formula.html'+hash,'化学式',k];
  return ['index.html#'+t,'実験室',Lab.definitions.find(d=>d.code===t).name]
 }
 function card(t){
  const [url,label,name]=related(t);
  return `<a class="resource" href="${e(url)}"><small>${label}</small>${e(name)} <span aria-hidden="true">→</span></a>`
 }
 function figure(c){
  const arr=c.figs.length?c.figs:[c.key];
  return `<figure class="interactive"><div class="figtop"><strong>図を動かす</strong>${arr.length===1?`<b>${e(BookFig.spec(arr[0])[0])}</b>`:`<select id="chooseFig" aria-label="図を切り替える">${arr.map(t=>`<option value="${t}">${e(BookFig.spec(t)[0])}</option>`).join('')}</select>`}</div><div id="live"></div></figure>`
 }
 function activate(key){
  const [title,label,unit,min,max,step,start,hint]=BookFig.spec(key);
  $('live').innerHTML=`<div id="diagram"></div><label for="sweep">${e(label)}<output id="val" for="sweep"></output></label><input type="range" id="sweep" min="${min}" max="${max}" step="${step}" value="${start}"><div id="readout" role="status"></div><figcaption>${e(hint)}<span id="tag"></span></figcaption>${BookFig.figures[key]?'':'<a class="openLab" id="openLab">この条件で実験する →</a>'}`;
  function change(){
   const r=BookFig.preview(key,+$('sweep').value);
   $('diagram').innerHTML=r.html;$('val').textContent=r.label;$('sweep').setAttribute('aria-valuetext',r.label);
   $('readout').textContent=r.ans;$('tag').textContent=r.tag||'';
   if(r.url)$('openLab').href=r.url
  }
  $('sweep').oninput=change;change()
 }
 function still(c){
  const key=c.figs[0]||c.key,[title,label,,,,,start,hint]=BookFig.spec(key),r=BookFig.preview(key,start);
  return `<figure class="still">${r.html}<figcaption><b>${e(title)}</b>　${e(label)}　${e(r.label)}<br>${e(r.ans)}<br>${e(hint)}${e(r.tag||'')}</figcaption></figure>`
 }
 const citations=c=>{
  const extra=({uni04:['ウィスコンシン大学オークレア校 配布資料・水の融解熱（表 1.2）','https://www.chem.uwec.edu/Chem406_F06/Pages/lecture_notes/lect03/Atkins-Ch1.pdf#page=26'],uni01:['OpenStax Chemistry 2e 6.1　電磁波と光子','https://openstax.org/books/chemistry-2e/pages/6-1-electromagnetic-energy'],hs09:['OpenStax Chemistry 2e 12.5　衝突理論','https://openstax.org/books/chemistry-2e/pages/12-5-collision-theory']})[c.key];
  return extra&&!c.sources.some(a=>a[1]===extra[1])?[...c.sources,extra]:c.sources
 };
 function practice(c,print){
  return c.questions.map(([question,choices,right,why],j)=>`<div class="task"><h4>問${j+1}　${e(question)}</h4><div class="choices">${choices.map((a,k)=>print?`<div>${'ABC'[k]}　${e(a)}</div>`:`<button data-q="${j}" data-opt="${k}"><b>${'ABC'[k]}</b>${e(a)}</button>`).join('')}</div>${print?'':`<div id="feedback${j}" role="status" class="feedback"></div>`}</div>`).join('')
 }
 function article(c,print=false){
  const [problem,...steps]=c.example;
  return `<div class="introline"><b>${c.stage}　${c.book}　/　第 ${pad(c.n)} 章</b>${print?'':'<div><button data-to="example">例題</button><button data-to="quiz">練習問題</button><button data-to="related">関連教材</button></div>'}</div>
  <h2 tabindex="-1">${e(c.title)}</h2><p class="lead">${e(c.lead)}</p>
  <div class="terms">${c.terms.map(t=>`<span>${e(t)}</span>`).join('')}</div>
  <div class="textbody">${print?still(c):figure(c)}
  ${c.sections.map(([title,p],j)=>`<section><h3><b>${j+1}</b>${e(title)}</h3><p>${e(p)}</p></section>`).join('')}</div>
  <section class="rule"><h3>式を読む</h3><strong>${e(c.law)}</strong><p>${e(c.note)}</p></section>
  <section class="worked" ${print?'':'id="example"'}><h3>例題</h3><p><b>${e(problem)}</b></p>
   ${steps.map((s,i)=>`<div><h4>${['考え方','解き方','確かめ'][i]}</h4><p>${e(s)}</p></div>`).join('')}
  ${!print&&c.checks?'<nav class="verifyExample" aria-label="例題と同じ条件で調べる">'+c.checks.map(([lab,...x],i)=>`<a class="resource" href="index.html#${lab}/${x.join(',')}">例題の${c.checks.length>1?(i?'変化後':'変化前'):'条件'}を実験室で確かめる →</a>`).join('')+'</nav>':''}
  </section>
  <section class="warning"><h3>間違えやすいところ</h3><p>${e(c.pitfall)}</p></section>
  <section class="exercises" ${print?'':'id="quiz"'}><h3>練習問題</h3>${practice(c,print)}</section>
  ${print?`<section class="answers"><h3>解答と解説</h3>${c.questions.map(([,,ans,why],j)=>`<p><b>問${j+1}　${'ABC'[ans]}</b>　${e(why)}</p>`).join('')}</section>`:''}
  <section class="materials" ${print?'':'id="related"'}><h3>関連教材</h3><div>${c.links.map(card).join('')}</div></section>
  <section class="citations"><h3>参考資料</h3>${citations(c).map(([who,url])=>`<a href="${e(url)}" target="_blank" rel="noopener noreferrer">${e(who)} ↗</a>`).join('')}</section>`
 }
 const neighbor=(c,l)=>c?`<a href="#${c.key}"><small>${l}　${c.stage} 第${c.n}章</small>${e(c.title)}</a>`:'<span></span>';
 function showStatus(){
  const done=marks.has(current.key);
  $('finish').setAttribute('aria-pressed',done);
  $('finish').textContent=done?'✓ 読了済み　解除する':'この章を読了にする';
  $('state').textContent=persistent?'読了マークはこのブラウザに保存されます。':'保存が無効のため、読了マークはこのページを開いている間だけ有効です。'
 }
 function show(move=false){
  const index=Math.max(0,chapters.findIndex(c=>c.key===location.hash.slice(1)));
  current=chapters[index];document.body.dataset.vol=current.v;
  document.title=current.title+' ｜ '+current.stage+'・化学の教科書 ｜ 電脳実験室';
  menu();
  $('chapter').innerHTML=article(current)+`<div class="completion"><button id="finish"></button><small id="state"></small></div><nav class="neighbors" aria-label="章を移動">${neighbor(chapters[index-1],'← 前へ')}${neighbor(chapters[index+1],'次へ →')}</nav><button id="backTop">目次へ戻る ↑</button>`;
  if($('chooseFig'))$('chooseFig').onchange=()=>activate($('chooseFig').value);
  activate(current.figs[0]||current.key);showStatus();
  $('finish').onclick=()=>{
   if(marks.has(current.key))marks.delete(current.key);else marks.add(current.key);
   try{localStorage.setItem(storageKey,JSON.stringify([...marks]))}catch{persistent=false}
   menu();showStatus()
  };
  $('backTop').onclick=()=>{window.scrollTo(0,0);$('find').focus({preventScroll:true})};
  if(move){window.scrollTo(0,0);$('chapter').querySelector('h2').focus({preventScroll:true})}
 }
 $('chapter').addEventListener('click',ev=>{
  const b=ev.target.closest('button');if(!b)return;
  if(b.dataset.to){
   const node=$(b.dataset.to);
   node.tabIndex=-1;node.scrollIntoView({block:'start'});node.focus({preventScroll:true});return
  }
  if(!b.hasAttribute('data-q'))return;
  const j=+b.dataset.q,choice=+b.dataset.opt,[,options,answer,explain]=current.questions[j];
  const ok=choice===answer;
  b.parentElement.querySelectorAll('button').forEach((a,i)=>{a.className=i===answer?'correct':i===choice?'wrong':'';a.setAttribute('aria-pressed',i===choice)});
  $('feedback'+j).innerHTML=`<strong>${ok?'正解です。':'正解は '+('ABC'[answer])+'「'+e(options[answer])+'」です。'}</strong>${e(explain)} <button data-clear="${j}">もう一度</button>`;
 });
 $('chapter').addEventListener('click',ev=>{
  const retry=ev.target.closest('[data-clear]');if(!retry)return;
  const q=retry.dataset.clear,opts=$('chapter').querySelectorAll('[data-q="'+q+'"]');
  for(const a of opts){a.className='';a.removeAttribute('aria-pressed')}
  $('feedback'+q).replaceChildren();opts[0].focus()
 });
 function search(){
  const tokens=$('query').value.trim().split(/\s+/).map(normalize);
  const results=chapters.filter((c,i)=>tokens.every(tok=>searchable[i].includes(tok)));
  $('matches').textContent=results.length?results.length+' 章':'一致する章がありません。別の言葉を試してください。';
  $('found').innerHTML=results.map(c=>`<a data-vol="${c.v}" href="#${c.key}"><small>${c.stage}　第${c.n}章</small><strong>${e(c.title)}</strong><small>${e(c.terms.join(' ・ '))}</small></a>`).join('');$('found').scrollTop=0
 }
 $('find').onclick=()=>{search();$('lookup').showModal();$('query').focus();$('query').select()};
 $('query').oninput=search;
 $('found').onclick=ev=>{const a=ev.target.closest('a');if(a){$('lookup').close();if(a.hash==='#'+current.key)window.scrollTo(0,0)}};
 document.querySelectorAll('.closeDialog').forEach(b=>b.onclick=()=>b.closest('dialog').close());
 $('print').onclick=()=>{$('printing').showModal()};
 function prepare(){
  const selected=whole?chapters.filter(c=>c.v===current.v):[current];
  $('paper').innerHTML=selected.map(c=>`<article data-vol="${c.v}">${article(c,true)}<p class="printnote">電脳実験室　化学の教科書　／　自主制作の副教材。実物の実験手順・安全判定には使えません。</p></article>`).join('');
  $('paper').querySelectorAll('figure').forEach((fig,i)=>{fig.innerHTML=fig.innerHTML.replace(/id="([^"]+)"/g,'id="p'+i+'-$1"').replace(/url\(#/g,'url(#p'+i+'-')});
 }
 function print(all){
  whole=all;$('printing').close();prepare();window.print()
 }
 $('onePrint').onclick=()=>print(false);$('allPrint').onclick=()=>print(true);
 window.onbeforeprint=()=>{if(!$('paper').childElementCount)prepare()};
 window.onafterprint=()=>{whole=false;$('paper').replaceChildren()};
 window.addEventListener('hashchange',()=>show(true));
 show()
})();
