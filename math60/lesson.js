'use strict'
const {L,V,O,R,src,quotes}=mathCourse
const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)]
const z=n=>String(n).padStart(2,'0'),clock=n=>(n>=3600?Math.floor(n/3600)+':':'')+z(Math.floor(n/60)%60)+':'+z(Math.floor(n%60))
const esc=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const ext=(url,t,css='')=>`<a class="${css}" href="${esc(url)}" target="_blank" rel="noopener noreferrer">${esc(t)} ↗</a>`
const link=(hash,t,css='btn')=>`<a href="#${hash}" class="${css}">${esc(t)}</a>`
const oldBase='/math50/'
const proof=n=>oldBase+'proofs/#l'+n
const oldLink=o=>`<div class="flex">${ext(o.base,label(o.no)+'の講義','btn')}${ext(proof(o.no),label(o.no)+'の数学補足','btn')}${ext(oldBase+'print/#v'+o.vol,'第'+o.vol+'巻の問題','btn')}${ext(oldBase+'print/#a'+o.vol,'第'+o.vol+'巻の解答','btn')}</div>`
const label=i=>'第'+i+'講'
const vols=v=>v.title.split('　')[0]
const jump=i=>`<a class="jump" href="#l${i}"><b>第${z(i)}講</b><span>${esc(L[i-1].t)}<br><small>${esc(L[i-1].head)}</small></span></a>`
const sub=(h,t)=>`<details><summary>${h}</summary><div class="inside">${t}</div></details>`
const picks=[16,32,38,45,53,54,60]
const key=n=>n.normalize('NFKC').toLowerCase().replace(/\s/g,'')
const index=L.map(d=>key([d.t,d.videoTitle,d.why,d.back,d.head,d.df,d.proof,d.ex,d.ask,d.q,d.a,d.example,d.tex,d.e,d.c,d.sc.flat().join(' ')].join(' ')))
let mode='',n=1,old=false,fileurl='',recent=1,ro=30,focusSec=0
function fitMath(){
 for(let e of $$('.eq')){
  if(e.clientWidth<1)continue
  e.style.fontSize=''
  let w=e.clientWidth-18
  let wide=Math.max(...[...e.querySelectorAll('math')].map(m=>m.getBoundingClientRect().width))
  if(wide>w)e.style.fontSize=Math.max(14,Math.floor(parseFloat(getComputedStyle(e).fontSize)*(w-4)/wide))+'px'
 }
}
function init(){
 window.addEventListener('resize',fitMath);document.addEventListener('toggle',fitMath,true);document.fonts.ready.then(fitMath)
 $('#search').oninput=drawMenu;$('#volume').onchange=()=>{$('#search').value='';drawMenu()}
 $('#search').onkeydown=e=>{if(!e.isComposing&&e.key==='Enter')$('.entry')?.click()}
 $('#print').onclick=()=>window.print()
 $('#toggle').onclick=()=>openMenu(true);$('#close').onclick=()=>openMenu(false)
 document.addEventListener('keydown',e=>{if(e.key==='Escape'&&document.body.classList.contains('browse'))openMenu(false)})
 document.addEventListener('click',e=>{const a=e.target.closest('a');if(a?.hash&&a.origin===location.origin&&a.pathname===location.pathname&&a.hash===location.hash){e.preventDefault();openMenu(false);window.scrollTo(0,0)}})
 window.addEventListener('hashchange',render);render()
}
function openMenu(show){
 document.body.classList.toggle('browse',show);$('#toggle').setAttribute('aria-expanded',show)
 if(show){$('#search').focus({preventScroll:true});moveMenu()}else if($('#close')===document.activeElement)$('#toggle').focus()
}
function setupMenu(prev){
 if(old!==prev||!$('#volume').options.length){
  $('#search').value=''
  $('#scope').textContent=old?'AIと数学の難問 全50講':'算術的テンソル幾何学 全60講'
  $('#volume').innerHTML='<option value="">全巻の目次</option>'+(old?`<option value="m">主題の対応あり（21講）</option><option value="r">関連のみ（16講）</option><option value="x">別の主題（13講）</option>`:'<option value="p">証明の要所と第54講の訂正</option>')+(old?Array.from({length:10},(_,i)=>`<option value="${i+1}">AIと数学の難問 第${i+1}巻</option>`):V.map((v,i)=>`<option value="${i+1}">${v.title}</option>`)).join('')
 }
 drawMenu()
 if(!$('.entry.on')&&n){$('#volume').value='';$('#search').value='';drawMenu()}
 moveMenu()
}
function moveMenu(){
 let a=$('.entry.on'),b=$('#menu')
 if(a&&b.clientHeight){let r=a.getBoundingClientRect(),q=b.getBoundingClientRect();if(r.bottom>q.bottom-20||r.top<q.top)b.scrollTop+=r.top-q.top-b.clientHeight*.32}
}
function drawMenu(){
 let word=key($('#search').value),vol=$('#volume').value,arr=old?O:L,out='',last=0
 let num=word.match(/^(?:第|新|旧)?(\d{1,2})講?$/)
 arr.forEach((d,i)=>{
  let j=old?d.vol:d.j,typ=old?(d.main.length?'m':d.sub.length?'r':'x'):(picks.includes(i+1)?'p':'')
  if(vol&&vol!=j&&vol!=typ)return
  if(word&&(num?+num[1]!==i+1:!(old?key([d.t,d.focus,d.vt,d.pt,d.desc].join(' ')):index[i]).includes(word)))return
  if(j!==last){out+=`<b>${old?'AIと数学の難問 第'+j+'巻':V[j-1].title}</b>`;last=j}
  let hash=old?'o':(['q','v'].includes(mode)?mode:'l')
  out+=`<a href="#${hash}${i+1}" class="entry${n===i+1?' on':''}" ${n===i+1?'aria-current="true"':''}><em>${z(i+1)}</em><span>${old?esc(d.focus)+'　':''}${esc(d.t)}</span></a>`
 })
 $('#menu').innerHTML=out||'<p>該当する講がありません。</p><button id="reset">全巻を表示</button>'
 if($('#reset'))$('#reset').onclick=()=>{$('#volume').value='';$('#search').value='';drawMenu()}
}
function render(){
 $('#page').onclick=null;if(fileurl)URL.revokeObjectURL(fileurl);fileurl=''
 openMenu(false)
 const prev=old,hash=location.hash.slice(1),m=hash.match(/^([lqvo])(\d+)$/)
 mode=hash==='sources'||hash==='shelf'?hash:m?m[1]:'l'
 old=mode==='o';n=m?Number(m[2]):mode==='l'?1:0
 if(m&&(n<1||n>(old?50:60))){n=1;mode='l';old=false}
 if(old)ro=n;else if(n)recent=n
 $('#series').href='#l'+recent;$('#reverse').href='#o'+(n&&!old?L[n-1].old[0]:ro)
 for(let k of ['series','reverse','sources','catalog'])$('#'+k).classList.toggle('on',k===(old?'reverse':mode==='sources'?'sources':mode==='shelf'?'catalog':'series'))
 setupMenu(prev)
 let d=L[n-1],o=O[n-1],v=d?V[d.j-1]:null
 $('#crumb').textContent=old?'二つの講座の対応':n?v.title:mode==='shelf'?'全7巻・60講':'算術的テンソル幾何学の出典'
 $('#page').innerHTML=old?reverse(o):n?lesson(d,v):mode==='shelf'?shelf():sources()
 document.title=(old?'AIと数学の難問から算術的テンソル幾何学へ':mode==='shelf'?'全60講':'算術的テンソル幾何学')+'｜'+(n?label(n)+' ':'')+($('h1')?.textContent||'数学補足')+'｜アルちゃんの数学教室'
 if($('#experiment'))demo(n)
 if(mode==='v')media(d)
 fitMath();window.scrollTo(0,0)
}

function episode(v){return v.title.replace('　','「')+'」'}
const aim=[
 '論文の添字は、誰と誰の番号が同じかを指定します。まず二つの箱で、合計だけを記録すると何がわからなくなるかを確かめます。',
 '二人ずつしか番号を共有できないとき、どうすれば三人の番号が一致する表を作れるでしょう。三人分の表を一枚ずつ開いて調べます。',
 '三人で2ビット分の番号をそろえます。二人を結ぶ三本の辺に1ビットずつ用意すれば、十分でしょうか。',
 '三人の一致を表す表に少しのずれを許すと、材料を減らせるでしょうか。まず、単位行列を少ない列で近似する実験から始めます。',
 '長さの小さいずれと、大きな数の倍数のずれを同時に許します。それでも1000本のうち990本が必要だと、どう証明するのでしょう。',
 '三人の一致を作る材料を何組も足せるとき、少なくとも一組に必要な費用を、どんな測り方で見抜けるでしょう。',
 '一人ずつ別室に移して独立な方向を数えます。三人とも同じ数を報告した二つの表に、違う費用がつくことはあるでしょうか。',
 '正三角形の三人にたくさんのビットを共有させます。二種類の誤差を許しても、なぜ材料の最大費用を1ビットあたり1.49以下に抑え続けられないのでしょう。',
 '三人に同じ番号を持たせる仕組みを誤差ゼロで作り、1ビットあたりの費用を1.5に近づけます。使うのは、どの二列を見ても一行に決まる名簿です。'
]
function overview(){
 return `<div class="purpose"><b>二人ずつで共有する番号から、三人の一致をどう作る？</b><p>正三角形の頂点に一人ずつ座ります。三本の辺で、両端の二人だけが同じ番号を使えます。これを材料に、三人の番号が全部同じときだけ1、それ以外は0になる表を作りましょう。</p><p>材料の量を番号の種類数から計算すると、なぜ費用は1ビットあたり1.5に近づくのでしょう。${link('l53','1.49では足りない理由','')}と、${link('l60','1.5に近づける作り方','')}を順に確かめます。</p><p class="sub">${ext('/math50/v6/#l26','「AIと数学の難問」第6巻')}で登場する、OpenAIの論文『算術的テンソル幾何学』を読むための全60講です。</p></div>`
}
function lesson(d,v){
 let extra=[38,51].includes(n)
 return `<div class="titleNum">算術的テンソル幾何学　<span>じっくり編・${label(n)} / 60</span></div><h1>${d.t}</h1>${n===1&&mode==='l'?'<p class="start-aim">二人ずつで共有する番号から、三人の一致をどう作る？　OpenAIの論文に出てくる「同じ番号」の意味を、あめの得点から考えます。</p>':''}
 <div class="tabs">${[['l','解説と証明'],['q','問題と解答'],['v','動画の場面と時刻']].map(([k,t])=>link(k+n,t,mode===k?'on':'')).join('')}</div>
 ${mode==='q'?questions(d):mode==='v'?watch(d,v):`${paper(d)}
 <p style="margin-top:11px">${esc(d.ask)}</p>${n===54?correction():''}<div id="experiment"></div>
 <h2>定義と条件</h2><div class="flex"><span class="chip ${extra?'note':''}">${d.kind}</span><span class="lead">${d.head}</span></div>
 <p>${esc(d.df)}</p><div class="eq">${d.math.join('')}</div>
 <h2>${extra?'論文の定理から導くこと':'式の導出と証明'}</h2>${d.proof.split('¶').map(p=>'<p>'+esc(p)+'</p>').join('')}
 ${paper(d,true)}${n===1?overview():''}
 ${sub('講義の例をもう一度読む',esc(d.example))}
 ${ref(d)}<div class="flex">${link('q'+n,'第'+n+'講の2問を解く','btn primary')}${link('v'+n,'第'+n+'講の動画で場面を探す')}${link('shelf','算術的テンソル幾何学の目次')}</div>`}
 ${connection(d)}${pager(n,mode,60)}`
}
function pager(i,k,count){
 return `<div class="next">${i>1?link(k+(i-1),'← '+label(i-1)):'<span></span>'}${i<count?link(k+(i+1),label(i+1)+' →','btn primary'):link('shelf','算術的テンソル幾何学の目次へ')}</div>`
}
function ref(d){
 let [lines,k,s]=R[d.ref]
 return `<div class="ref"><b>原稿との対応　${k}</b><p>${s}</p><p>OpenAI, <i>Arithmetic tensor geometry</i>（原稿日付 2026年12月9日）</p><div class="flex">${lines.map(a=>ext(src+'#L'+a.replace('-','-L'),'原稿 '+a.replace('-','〜')+'行')).join('')}${link('sources','出典一覧','')}</div></div>`
}
function correction(){return '<div class="call"><strong>第54講の開始5分後に、名簿の2行目を訂正</strong><p>ベルが比べるのは中央と右です。動画の訂正を反映して、2行目を (0, 2, 4) から (−2, 0, 2) に替えています。</p></div>'}
function connection(d){
 let o=O[d.old[0]-1]
 return `<div class="related"><b>AIと数学の難問　${label(o.no)}　${esc(o.focus)}<br>${esc(o.t)}</b><p>${esc(o.desc)}</p><div class="flex" style="margin-top:10px">${link('o'+o.no,'二つの講座を見比べる')}${ext(o.base,'講義')}${ext(proof(o.no),'数学補足')}</div>${d.old.length>1?'<div class="flex" style="margin-top:10px">「AIと数学の難問」の関連講義 '+d.old.slice(1).map(i=>link('o'+i,label(i)+' '+O[i-1].focus,'')).join('')+'</div>':''}</div>`
}
function questions(d){
 return `<div class="box"><b>この講の設定</b><p>${esc(d.df)}</p>${d.i===54?correction():''}
 ${sub('例と記号を確認する',esc(d.example)+'<div class="eq">'+d.math.join('')+'</div>')}</div>
 ${[d.q,d.ex].map((q,i)=>`<section class="exercise"><h2>${i?'問2　条件を変えて考える':'問1　講義の確認'}</h2><p>${esc(q)}</p>${sub('問'+(i+1)+' の解答を見る',esc(i?d.answer:d.a))}</section>`).join('')}
 <p class="sub">解答を開くと印刷にも入ります。閉じて印刷すると問題だけを配れます。</p><div class="next">${link('l'+n,'解説と証明に戻る')}${link('v'+n,'動画の場面と時刻を見る')}</div>`
}
function reverse(o){
 return `<div class="label">AIと数学の難問　第${o.vol}巻　${label(n)} / 50</div><h1>${esc(o.t)}</h1>
 <p>「AIと数学の難問」は、ABC予想・算術的テンソル幾何学・ビール予想の論文とLeanの検証記録を読む講座です。ここでは${label(n)}の内容を「算術的テンソル幾何学」のどこで学べるかを案内します。</p>
 <div class="box"><b>「AIと数学の難問」${label(n)}　${esc(o.focus)}</b><p>${esc(o.desc)}</p>${oldLink(o)}</div>
 ${o.main.length?'<h2>算術的テンソル幾何学で同じ問いを掘り下げる</h2>'+o.main.map(jump).join(''):''}
 ${o.sub.length?'<h2>算術的テンソル幾何学で使う関連知識</h2>'+o.sub.map(jump).join(''):''}
 ${!o.main.length&&!o.sub.length?'<p>「算術的テンソル幾何学」には、この主題を扱う講がありません。上の「講義」か「数学補足」を開くと、該当する説明を読めます。</p>':''}
 <h2>「AIと数学の難問」で同じ場面を探す</h2><p>全50講を通した動画（1時間49分10秒）では ${o.start} から「${esc(o.vt)}」が始まります。</p><p>数学補足の見出しは「${esc(o.pt)}」です。</p>
 <div class="flex">${ext(oldBase,'AIと数学の難問 第1巻')}${link('shelf','算術的テンソル幾何学の目次','')}</div>
 ${sub('二つの講座の対応の調べ方','「AIと数学の難問」の講義・数学補足・動画の字幕を読み、同じ問いを扱う21講、関連する考え方を使う16講、ほかの主題を扱う13講に分けました。講の番号は講座ごとに異なります。')}${pager(n,'o',50)}`
}
function shelf(){
 return `<div class="label">アルちゃんの数学教室　／　じっくり編・全60講</div><h1>算術的テンソル幾何学の目次</h1>${overview()}
 <p>1講10分、全7巻です。第4巻と第7巻は前後編に分かれています。巻名の下で、各講の解説、問題、動画の該当場面を選べます。</p>
 ${V.map((v,j)=>`<h2>${v.title}</h2><p>${aim[j]}</p><div class="sub">${label(v.start)}〜${label(v.end)}を収めた動画　${v.length}分</div>
 <div class="flex">${link('l'+v.start,label(v.start)+'「'+L[v.start-1].t+'」から読む')}</div>
 ${sub(episode(v)+'の各講と動画の開始時刻',L.filter(d=>d.c===v.c).map(d=>`<div class="sc">${clock(d.offset)}　${link('l'+d.i,label(d.i)+'　'+d.t,'')}<div class="flex">${link('q'+d.i,'問題と解答','')}${link('v'+d.i,'動画の場面と時刻','')}</div></div>`).join(''))}`).join('')}`
}
function sources(){
 return `<div class="label">アルちゃんの数学教室　2027年1月1日</div><h1>出典と照合範囲</h1>
 <div class="flex">${link('shelf','算術的テンソル幾何学 全60講')}${link('o30','AIと数学の難問から探す')}</div>
 <h2>証明の要所から読む</h2>
 ${[[30,16,'2ビットを費用3で作れるか'],[35,32,'なぜ961を超えて990が必要か'],[38,38,'同じ8種類の値札が4と8に分かれる理由'],[45,45,'三つの階数だけで評価を復元できるか'],[40,53,'1.49ではなぜ続かないのか'],[40,60,'誤差ゼロで平均費用を1.5に近づける方法']].map(([o,i,t])=>`<div class="sc">${link('o'+o,'AIと数学の難問 第'+o+'講','')} → ${link('l'+i,'算術的テンソル幾何学 第'+i+'講　'+t,'')}</div>`).join('')}
 <h2>何を原稿から借りたか</h2><p>${ext(src,'OpenAI, Arithmetic tensor geometry')}（原稿日付 2026年12月9日、固定版 d8a83e9）。各講にソースの行番号を付けました。第38講の存在定理と第51講の二誤差評価は研究原稿の結果を前提にしています。原稿全体の証明の独立検証は行っていません。冒頭の引用は式または短い原文の抜粋です。改行と字形を画面に合わせました。問い、数値例、読み直しの解説は教材用に書いたものです。</p>
 <p>第32講の最小値990は特定の格子条件での計算です。第60講は第13講の下限と第54〜59講の構成から導きます。球面を用いた着想の原典は ${ext('https://doi.org/10.1073/pnas.32.12.331','F. A. Behrend（1946）')}。具体的な名簿と数値は ${ext(proof(40),'「AIと数学の難問」第40講の数学補足')} に沿って展開しました。</p>
 <h2>二つの講座と動画の時刻</h2>
 <p>「算術的テンソル幾何学」は全60講、各10分です。各講の動画と、複数の講を順に収録した巻ごとの動画9本で、字幕7,200区間の本文と時刻が一致することを照合しました。各講の「動画の場面と時刻」では、どちらの動画でも同じ場面を探せます。動画全編の目視・聴取は行っていません。</p>
 <p>「AIと数学の難問」は、OpenAIの三つの論文とLeanの検証記録を読む全50講の講座です。${ext(oldBase,'講義')}、${ext(oldBase+'proofs/','証明と出典')}、${ext(oldBase+'print/','問題と解答')}、全50講の動画（1時間49分10秒）の字幕と原稿を参照しました。各講の時刻はこの動画の先頭から数えます。</p>
 <div class="call"><strong>算術的テンソル幾何学 第54講の訂正</strong><p>三人で照合する名簿の2行目に、訂正前の例が残っていました。第54講の動画と字幕で確認した訂正を${link('l54','第54講の検算','')}に反映しました。</p></div>
 <h2>表記の約束</h2><p>対数は底2です。階数は各講で指定した行列の階数です。第24〜32講の行列は実数上、第38講以降のスペクトル評価は複素数上で考えます。第50講の m は項数、第56講以降の m は始点の種類数です。</p>`
}

function paper(d,again=false){
 const [lines,excerpt]=quotes[d.quote]
 const url=src+'#L'+lines.replace('-','-L')
 return again
  ? '<section class="return"><h2>論文を読み直す</h2><div class="eq">'+excerpt+'</div><p>'+esc(d.back)+'</p></section>'
  : '<figure class="paperStart"><figcaption><b>論文を開こう</b> OpenAI, <cite lang="en">Arithmetic tensor geometry</cite>　'+ext(url,'原稿 '+lines.replace('-','〜')+'行')+'</figcaption><blockquote class="eq" cite="'+url+'">'+excerpt+'</blockquote><p>'+esc(d.why)+'</p></figure>'+(d.i===1?'<p class="bridge">赤の個数と点数を、同じ箱の番号で組にします。この「同じ番号だけを選ぶ」というルールを、'+link('l8','第8講で三人の番号に広げます','')+'。</p>':sub(vols(V[d.j-1])+'の問いと、この講の位置づけ',aim[d.j-1]+'<br>この講の要点　'+esc(d.head)))
}

function watch(d,v){
 let i=d.i
 return `<div class="movie"><b>算術的テンソル幾何学　${episode(v)}</b>
 <p>${label(v.start)}から${label(v.end)}までを収録した${v.length}分の動画で、${label(i)}「${d.videoTitle}」は <strong>${clock(d.offset)} 〜 ${clock(d.offset+600)}</strong> です。</p>
 <p class="sub">このページには場面ごとの時刻と解説を掲載しています。動画の配信はありません。お手元に動画があれば、下でファイルを選んで再生できます。</p></div>
 ${i===54?correction():''}
 <div class="box"><h3>手元の講義動画を再生する</h3>
 <p class="sub">${label(i)}だけの動画（10分）<br><code>Alchan-Math60-${d.e}.mp4</code></p>
 <p class="sub">${episode(v)}の動画（${v.length}分）<br><code>Alchan-Math60-${d.c}.mp4</code></p>
 <input id="file" type="file" accept="video/mp4" aria-label="算術的テンソル幾何学の${label(i)}または${episode(v)}の動画を選ぶ">
 <div id="state" class="sub" role="status">ファイルはブラウザ内だけで開きます。先に下の場面を選ぶこともできます。</div>
 <video id="player" controls playsinline hidden></video></div>
 <h2>${label(i)}「${d.t}」の場面</h2><p class="sub">ボタンはこの講が始まってからの時間です。横には${vols(v)}の動画の先頭からの時間を示しています。</p>
 ${d.sc.map(([a,b,t,m],k)=>`<div class="sc"><button data-time="${a}">${clock(a)}</button> <b>${esc(t||['メモを読む','表を埋める','二重に数える','交換する','可能な個数','決め手を探す','別の箱で練習'][k])}</b>　<small>${vols(v)}の動画では ${clock(a+d.offset)}</small>${m?'<p>'+esc(m)+'</p>':''}</div>`).join('')}
 <h2>${label(i)}のチャプター</h2><p class="sub">収録動画のチャプターは講義ノートの場面と区切りが異なることがあります。</p>
 <div class="flex">${d.ch.map(t=>`<button data-time="${t}">${clock(t)}</button>`).join('')}</div>
 <p>${link('shelf','算術的テンソル幾何学の全巻と開始時刻','')}</p>`
}
function media(d){
 let offset=0,chosen='',pos=0,ready=false,player=$('#player'),state=$('#state')
 function status(){
  if(ready){player.pause();player.currentTime=offset+pos;state.textContent=chosen+'　再生位置 '+clock(offset+pos)+'　／　'+label(d.i)+'の開始から '+clock(pos)+'　再生ボタンで開始します。'}
  else state.textContent=label(d.i)+'の開始から '+clock(pos)+' を選択中。'+episode(V[d.j-1])+'の動画では '+clock(d.offset+pos)+' です。'
 }
 function load(url,k){
  chosen=k===d.c?episode(V[d.j-1]):label(d.i)+'「'+d.t+'」';offset=k===d.c?d.offset:0;ready=false;player.hidden=false
  state.textContent='動画を読み込んでいます。'
  player.onloadedmetadata=()=>{
   if(Math.abs(player.duration-(k===d.c?V[d.j-1].length*60:600))>1){player.hidden=true;state.textContent='動画の長さが一致しません。この講の10分動画か、指定された巻の動画を選んでください。';return}
   ready=true;status()
  }
  player.onerror=()=>{ready=false;state.textContent='動画を開けません。ファイル形式とアクセス権を確認してください。'}
  player.src=url
 }
 $('#file').onchange=e=>{
  const f=e.target.files[0];if(!f)return
  const k=f.name.match(/(?:^|[-_ ])([CE]\d\d)\.mp4$/i)?.[1].toUpperCase()
  if(fileurl)URL.revokeObjectURL(fileurl)
  if(![d.e,d.c].includes(k)){ready=false;player.pause();player.hidden=true;state.textContent='この講に対応する '+d.e+'.mp4 または '+d.c+'.mp4 を選択してください。';return}
  fileurl=URL.createObjectURL(f);load(fileurl,k)
 }
 $('#page').onclick=e=>{
  const b=e.target.closest('button[data-time]');if(!b)return;pos=+b.dataset.time;status()
  if(ready)player.scrollIntoView({block:'center'})
  else state.scrollIntoView({block:'center'})
 }

}
function demo(i){
 const root=$('#experiment')
 const show=(title,main)=>root.innerHTML=`<div class="work"><h3>${title}</h3>${main}</div>`
 function range(title,p,min,max,val,calc,step=1){
  show(title,`<label for="slide" id="sliderTitle">${p}</label><input aria-labelledby="sliderTitle" type="range" id="slide" min="${min}" max="${max}" step="${step}" value="${val}"><div id="live" aria-live="polite"></div>`)
  const redraw=()=>{$('#live').innerHTML=calc(+$('#slide').value)}
  $('#slide').oninput=redraw;redraw()
 }
 function pair(title,a,b,calc){
  show(title,`<div class="flex"><button id="t0" class="pick">${a}</button><button id="t1" class="pick">${b}</button></div><div id="live" aria-live="polite"></div>`)
  const go=x=>{[0,1].forEach(y=>$('#t'+y).setAttribute('aria-pressed',y===x));$('#live').innerHTML=calc(x)}
  $('#t0').onclick=()=>go(0);$('#t1').onclick=()=>go(1);go(1)
 }
 if(i===1||i===46)range('合計を変えずに、あめを入れ替える','星の箱の赤を1〜6個の間で動かします。',1,6,4,x=>{
  let row=(t,r)=>`<div class="crow"><strong>${t}</strong><div class="candy" aria-hidden="true">${'<i class="red"></i>'.repeat(r)+'<i class="blue"></i>'.repeat(6-r)}</div><span>赤 ${r} ・ 青 ${6-r}</span></div>`
  return row('星',x)+row('月',7-x)+`<output>星も月も6個。赤は ${x}＋${7-x}＝7 個、青は ${6-x}＋${x-1}＝5 個。</output><output>星の赤は2点、月の赤は1点。<br> ${x} × 2 ＋ ${7-x} × 1 ＝ <strong>${x+7} 点</strong></output>`
 })
 if(i===4||i===5)range('係数を動かす','合計は3。右上を押す量を0.5ずつ変えます。',0,3,2.5,a=>`右上 ${a}　右下 ${3-a}<output>到着点 (${a+3-a}, ${2*a-3})</output>`,.5)
 if(i===7||i===8||i===10||i===48)range('一致するマスを数える','番号の種類数 d を変えます。',1,10,i===48?4:3,x=>`d＝${x}<output>2人の表は ${x*x} マス、3人の表は ${x**3} マス。どちらも一致は ${x} マスです。</output>`)
 if(i===13||i===14||i===16)range('一組の辺に必要な費用','共有するビット数 n を変えます。',1,12,2,x=>`目標は ${x} ビット、${2**x} 種類。<output>切断からの下限 ${1.5*x}　／　2本の辺を使う構成 ${2*x}</output><small>間にある費用が可能かどうかは別の証明が必要です。</small>`)
 if(i===20||i===21)range('射影する直線を回す','横軸からの角度を変えます。点線が失う長さです。',0,90,45,x=>{
  let a=Math.cos(x*Math.PI/180),b=Math.sin(x*Math.PI/180),u=(r)=>`${45+135*a*r},${155-135*b*r}`
  return `<svg width="250" viewBox="0 0 250 192" aria-label="東と北の射影"><path d="M45 20V155H180" stroke="#91a5b0" stroke-width="2" fill="none"/><path d="M${u(-.15)}L${u(1.12)}" stroke="#087f73" stroke-width="3"/><path d="M45 20L${u(b)} M180 155L${u(a)}" stroke="#b95016" stroke-width="2.5" stroke-dasharray="5 3"/><text x="13" y="25">北</text><text x="190" y="167">東</text></svg><output>${x}°　東 ${Number((b*b).toFixed(3))} ＋ 北 ${Number((a*a).toFixed(3))} ＝ 1</output>`
 })
 if(i===22||i===23||i===32)range('対角の1を何個残すか','1000本のうち先頭の r 本を残し、G＝0 とします。',980,1000,990,r=>`階数 ${r}　／　二乗誤差 ${1000-r}<output>${1000-r<=10?'予算10に収まります。':'予算10を超えます。'}　相対誤差 ${(Math.sqrt((1000-r)/1000)*100).toFixed(2)}%</output>`)
 if(i===36||i===38)range('同じ番号を2人と3人で共有する','単位正三角形で共有するビット数を変えます。',0,9,3,k=>`番号 ${2**k} 種類<output>2人　H＝${k}、φ ≈ ${+(2**(2*k/3)).toFixed(3)}<br>3人　H＝${1.5*k}、φ＝${2**k}</output>`)
 if(i===40||i===50)range('組数による上乗せを確かめる','組数を2のべきで変えます。',0,12,3,k=>`組数 ${2**k}、Δ＝1.5、評価が16以上なら<output>費用が ${Math.max(0,16-1.5*k)} 以上の組が少なくとも一つ必要です。</output><small>費用が非負であることも使っています。</small>`)
 if(i===45)range('上限だけで差が分かるか','番号の種類数 d を変えます。',2,100,64,d=>{
  let a=1.5*Math.log2(d),b=Math.log2(d-1)+1.5*Math.log2(3)
  return `d＝${d}　対角表 ${a.toFixed(4)}　／　U の上限 ${b.toFixed(4)}<output>${b<a?'上限が対角表を下回り、区別できます。':'この上限だけでは区別できません。'}</output>`
 })
 if(i===54)pair('札 (0, 0, 2) は全員を通るか','訂正前','05:00 訂正後',b=>{
  const rows=[[0,0,0],b?[-2,0,2]:[0,2,4],[0,1,2]],s=[0,0,2]
  let ids=[[0,1],[1,2],[0,2]].map(([p,q])=>rows.findIndex(r=>r[p]===s[p]&&r[q]===s[q])+1)
  return `<div class="roster"><span>名簿</span><span>左 x</span><span>中央 y</span><span>右 z</span>${rows.map((r,j)=>`<span>${j+1}行目</span>`+r.map((x,k)=>`<b class="${j===1&&k>0?'hot':''}">${x}</b>`).join('')).join('')}</div><span>アキ (0,0) → ${ids[0]}行目　ベル (0,2) → ${ids[1]?ids[1]+'行目':'該当なし'}　チカ (0,2) → ${ids[2]}行目</span><output>${ids.every(Boolean)?'3人とも合格。でも (0,0,2) は名簿にありません。':'ベルが不合格です。2行目の中央と右は (2,4) です。'}</output>`
 })
 if(i===55||i===56)pair('12³＝1,728通りを全て調べる','D＝{0,1,2}','D＝{0,1,3}',b=>{
  let pairs=[new Set(),new Set(),new Set()],real=new Set(),extra=[],ok=0
  for(let a=0;a<4;a++)for(let d of [0,1,b?3:2]){
   let x=a,y=a+d,z=a+2*d;real.add([x,y,z].join(','));[x*12+y,y*12+z,x*12+z].forEach((p,k)=>pairs[k].add(p))
  }
  for(let x=0;x<12;x++)for(let y=0;y<12;y++)for(let z=0;z<12;z++)if(pairs[0].has(x*12+y)&&pairs[1].has(y*12+z)&&pairs[2].has(x*12+z)){
   let key=[x,y,z].join(',');if(real.has(key))ok++;else extra.push(key)
  }
  return `<output>正しい組 ${ok}　／　余計な組 ${extra.length}</output>${extra.length?'混入した組　'+extra.map(x=>'('+x+')').join('、'):'全員が同じ行を選びました。'}`
 })
 if(i===59)range('最も多い二乗和を探す','桁数は2。各桁の選択肢 k を変えます。',2,9,4,k=>{
  const bins=Array.from({length:2*(k-1)**2+1},()=>[])
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)bins[a*a+b*b].push(a*2*k+b)
  let m=Math.max(...bins.map(x=>x.length)),h=bins.findIndex(x=>x.length===m)
  return `k＝${k}、${k*k}候補、${bins.length}箱。最低保証 ${Math.ceil(k*k/bins.length)} 個。<output>最多 ${m} 個　／　二乗和 ${h} の例では D＝{${bins[h].join(', ')}}</output>`
 })
 if(i===60)range('平均費用を両側から比べる','回数 n を10のべきで変えます。',0,8,3,k=>{
  let a=10**k,t=Math.ceil(Math.sqrt(a/2))+1
  return `n＝${a.toLocaleString('ja-JP')} 回　／　t＝${t.toLocaleString('ja-JP')} 桁<output>1.5 ≦ 最小平均費用 ≦ ${((Math.ceil(3*(t*t+t+Math.log2(3))/a*1e6))/1e6).toFixed(6)}</output><small>右端はこの構成による上界を小数第6位で切り上げた値です。</small>`
 })
}

init()
