'use strict'
const get=id=>RECORDS.find(d=>d.id===id),$=id=>document.getElementById(id)
const labs=['','腕と裏蓋の隙間','斜めに見るときの視差','小秒針と輪列','風防ガードのたわみ','水圧と裏蓋','自動巻きの回転錘','音叉の共振','水晶の分周','デジタル表示の電力','光発電と蓄電','電波による時刻補正','動きの検出']
const topics=['全テーマ','形と装着','保護と耐久','競技・航空','動力と精度','表示と通信']
const pairs=[
 ['seiko','citizen','日本の二つの出発点','1924年、服部時計店は「セイコー」銘の腕時計を発売し、尚工舎は最初の懐中時計を完成させました。その後の水晶、光発電、標準電波、GPSを同じ年表でたどります。'],
 ['ap','omega','一つの時計を作った二社','1892年のミニッツリピーターは、オーデマ ピゲが機械を作り、ルイ・ブラン兄弟の会社が受け取った共同製作の記録です。「オメガ」の名が生まれる2年前でした。'],
 ['rolex','jaeger','1931年、ケースの内と外','ロレックスは内側の重りに、ルクルトのレベルソは外側のケースに回転を使いました。一方は手首の動きで動力を蓄え、もう一方はガラスを裏に回して守ります。'],
 ['hamilton','bulova','電池で何を動かしたか','ハミルトンはテンプの振動を電磁力で支え、ブローバは音叉を振動させました。動力を電気に切り替えることと、時計が数える振動を替えることを区別して読めます。'],
 ['ap','patek','鋼のスポーツウォッチ','1972年のロイヤル オークと1976年のノーチラス。ケースの輪郭とブレスレットのつながりに注目すると、両社が外装に凝らした工夫を比べられます。'],
 ['breguet','patek','記録と現物でたどる腕輪','ブレゲの王妃の時計には注文や修理の記録が残り、パテック フィリップの伯爵夫人の時計には現物が残ります。形や材料の手がかりが異なります。'],
 ['casio','swatch','1983年の二つの腕時計','初代G-SHOCKは落下の衝撃から内部を守る構造、初代スウォッチは組み立てを自動化できる部品構成に取り組みました。'],
 ['vacheron','cartier','腕を返すか、文字盤を傾けるか','操縦しながら時刻を見るためのサントスと、文字盤を傾けたアメリカン 1921。どちらも腕と目の位置関係を設計に取り入れています。'],
 ['longines','breitling','計測を続ける操作','ブライトリングはゼロ戻しを別のボタンに分け、ロンジンはゼロに戻す操作と次の計測の開始をまとめました。前者は一時停止、後者は連続した区間計測に役立ちます。'],
 ['omega','swatch','月面からムーンスウォッチへ','スピードマスターの意匠は、月面での使用から半世紀以上を経て、二つのブランド名を載せたムーンスウォッチへ受け継がれました。']
]
const all=RECORDS.flatMap(d=>d.events.map(e=>({...e,d}))).sort((a,b)=>a.year-b.year)
const cache=new Map(),art=id=>{if(!cache.has(id))cache.set(id,dial(id));return cache.get(id)}
const option=(v,t,s)=>'<option value="'+v+'" '+(s?'selected':'')+'>'+t+'</option>'
const options=(id,omit)=>RECORDS.filter(d=>d.id!==omit).map(d=>option(d.id,d.name,id===d.id)).join('')
const ref=e=>'<span class="refs">'+e.refs.map(code=>{let r=SOURCES[code];return '<a href="'+r.url+'" target="_blank" rel="noopener noreferrer">'+r.label+' ↗</a>'}).join('')+'</span>'
const flag=(d)=>d.region+'　/　'+d.events[0].year+'年　'+d.events[0].kind
const ink=d=>'<span class="en">'+d.en+'</span><strong>'+d.name+'</strong>'
const pairLink=([a,b,t])=>'<a href="#compare/'+a+'/'+b+'"><b>'+t+' →</b><small>'+get(a).name+' × '+get(b).name+'</small></a>'
const compareURL=(a,b)=>'#compare/'+a+'/'+b
let filters={text:'',region:'',topic:'0'},yFilter={period:'0',term:''}
function index(){
 $('content').innerHTML='<section class="picks">'+[0,1,2].map(i=>pairLink(pairs[i])).join('')+'</section>'+
 '<div class="selectors"><input id="find" type="search" aria-label="ブランド・製品・年代を検索" placeholder="例　オメガ、G-SHOCK、1969"><select id="region" aria-label="始まりの国">'+option('','すべての国')+['日本','スイス','フランス','米国','英国'].map(k=>option(k,k,filters.region===k)).join('')+'</select><select id="topic" aria-label="テーマ">'+topics.map((t,i)=>option(i,t,+filters.topic===i)).join('')+'</select><button id="clear">解除</button><output id="count" aria-live="polite"></output></div><section id="library" aria-label="ブランド一覧"></section>'
 $('find').value=filters.text
 for(let [key,id] of [['text','find'],['region','region'],['topic','topic']])$(id).oninput=()=>{filters[key]=$(id).value;update()}
 $('clear').onclick=()=>{filters={text:'',region:'',topic:'0'};index()}
 update()
 function update(){
  let list=RECORDS.filter(d=>(!filters.region||filters.region===d.region)&&(+filters.topic===0||d.topic.includes(filters.topic))&&matching([d.en,d.name,d.title,d.body,...d.events.flatMap(e=>[e.year,e.head,e.details])],filters.text))
  $('count').textContent=list.length+' / 20'
  $('library').innerHTML=list.map(d=>'<a class="card" href="#'+d.id+'"><div class="pic">'+art(d.id)+'</div><div class="info"><span class="eyebrow">'+flag(d)+'</span><h2>'+d.name+'</h2><span class="en">'+d.en+'</span><p>'+d.title+'　→</p></div></a>').join('')||'<p class="empty">条件に合うブランドがありません。検索語を短くするか、条件を解除してください。</p>'
 }
}
function matching(arr,v){
 let norm=s=>s.normalize('NFKC').toLowerCase().replace(/[・\s＝‐−ー-]/gu,'').replace(/[ぁ-ゖ]/g,c=>String.fromCharCode(c.charCodeAt(0)+96))
 return norm(arr.join(' ')).includes(norm(v))
}
function timeline(d){
 const ps=pairs.find(p=>p.slice(0,2).includes(d.id)),other=ps?ps[0]===d.id?ps[1]:ps[0]:d.id==='grand-seiko'?'seiko':d.id==='iwc'?'breitling':d.id==='tag'?'longines':'casio'
 const next=RECORDS[(RECORDS.indexOf(d)+1)%RECORDS.length]
 $('content').innerHTML='<div class="selectors compact"><a href="#index">← 一覧</a><select id="choose" aria-label="ブランドを変更">'+options(d.id)+'</select><a class="compare" href="'+compareURL(d.id,other)+'">'+get(other).name+'と比較 →</a></div>'+
 '<div class="biography"><section class="cover"><div class="heroArt">'+art(d.id)+'</div><div class="eyebrow">'+flag(d)+'</div><h2>'+d.name+'</h2><div class="en">'+d.en+'</div><h3>'+d.title+'</h3><p>'+d.body+'</p><p><a style="font-weight:bold;text-decoration:underline" href="mechanisms/#'+d.id+'">代表モデルの機構を見る →</a></p><div class="study"><small>関連する仕組みを試す</small>'+d.ch.map(i=>'<a href="../#w'+String(i).padStart(2,'0')+'">'+labs[i]+' →</a>').join('')+'</div></section><div class="events">'+d.events.map(e=>'<section class="event" id="at'+e.year+'"><div><b class="year">'+e.year+'</b><span class="label">'+e.kind+'</span></div><div><h3>'+e.head+'</h3><p>'+e.details+'</p>'+ref(e)+'</div></section>').join('')+'</div></div><a class="next" href="#'+next.id+'">次のブランド　'+next.name+' →</a>'
 $('choose').onchange=()=>location.hash=$('choose').value
}
function compare(a,b){
 const pair=pairs.find(v=>v.slice(0,2).includes(a.id)&&v.slice(0,2).includes(b.id))
 let rs=all.filter(e=>e.d===a||e.d===b),years=[...new Set(rs.map(e=>e.year))]
 const select=(d,i,o)=>'<div class="choice"><div class="mini">'+art(d.id)+'</div><div><select aria-label="比較ブランド'+i+'" id="pick'+i+'">'+options(d.id,o.id)+'</select><a href="#'+d.id+'">'+flag(d)+'　詳細 →</a></div></div>'
 const cell=(d,year)=>{let e=rs.find(e=>e.year===year&&d===e.d);return e?'<div class="match"><span class="label">'+e.kind+'</span><h3>'+e.head+'</h3><p>'+e.details+'</p>'+ref(e)+'</div>':'<div class="space" aria-hidden="true"></div>'}
 $('content').innerHTML='<div class="duo"><div class="duonav">'+select(a,1,b)+'<button id="swap" aria-label="左右を交換">⇄</button>'+select(b,2,a)+'</div>'+
 '<div class="note"><h2>'+(pair?pair[2]:a.name+'と'+b.name)+'</h2><p>'+(pair?pair[3]:'両ブランドの主な出来事を年ごとに並べました。中央の年を基準に、左右の製品や技術の変化を比べてください。')+'</p><small>出来事のある年を抜粋しています。空欄はその年の掲載項目がないことを示します。</small></div>'+
 years.map(t=>'<div class="duorow">'+cell(a,t)+'<div class="spine"><b>'+t+'</b></div>'+cell(b,t)+'</div>').join('')+'</div>'+
 '<h2 class="also">ほかの組み合わせ</h2><div class="picks">'+pairs.filter(p=>p!==pair).map(pairLink).join('')+'</div>'
 for(let i of [1,2])$('pick'+i).onchange=()=>location.hash=compareURL($('pick1').value,$('pick2').value)
 $('swap').onclick=()=>location.hash=compareURL(b.id,a.id)
}
function years(){
 let periods=[0,1755,1800,1850,1900,1920,1940,1960,1980,2000,2024]
 $('content').innerHTML='<div class="selectors"><input id="term" type="search" placeholder="例　自動巻き、月面、音叉" aria-label="年表の検索"><select aria-label="年代で絞り込む" id="period">'+periods.slice(0,-1).map((k,j)=>option(k,j?k+'〜'+(periods[j+1]-1)+'年':'全期間',k===+yFilter.period)).join('')+'</select><button id="reset">解除</button><output id="tot" aria-live="polite"></output></div><div id="line"></div>'
 function draw(){
  let start=+yFilter.period,end=start?periods[periods.indexOf(start)+1]:2024
  let show=all.filter(e=>e.year>=start&&e.year<end&&matching([e.d.name,e.d.en,e.head,e.kind,e.year,e.details],yFilter.term))
  $('tot').textContent=show.length+' / '+all.length
  $('line').innerHTML=show.map(e=>'<section class="yearrow"><span class="year">'+e.year+'</span><a href="#'+e.d.id+'/'+e.year+'">'+e.d.name+' →</a><div><h3><span class="label">'+e.kind+'</span>　'+e.head+'</h3><p>'+e.details+'</p>'+ref(e)+'</div></section>').join('')||'<p class="empty">該当する項目がありません。検索条件を変更してください。</p>'
 }
 $('term').value=yFilter.term;$('term').oninput=()=>{yFilter.term=$('term').value;draw()}
 $('period').onchange=()=>{yFilter.period=$('period').value;draw()}
 $('reset').onclick=()=>{yFilter={period:'0',term:''};years()};draw()
}
function route(initial=false){
 let [key,x,y]=location.hash.slice(1).split('/'),d=get(key),mode=key==='compare'?1:key==='years'?2:0
 document.querySelectorAll('.tabs a').forEach((a,i)=>{if(i===mode)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current')})
 let title='腕時計のブランド史'
 if(mode===1){let a=get(x)||get('seiko'),b=get(y)||get('citizen');if(a===b)b=get(a.id==='seiko'?'citizen':'seiko');compare(a,b);title=a.name+' × '+b.name+'｜'+title}
 else if(mode===2){years();title='総合年表｜'+title}
 else if(d){timeline(d);title=d.name+'｜'+title}
 else index()
 document.title=title+'｜AltSpice'
 if(!initial||location.hash)document.querySelector('.tabs').scrollIntoView({block:'start'})
 if(d&&/^\d{4}$/.test(x)&&$('at'+x)){$('at'+x).classList.add('selected');$('at'+x).scrollIntoView({block:'center'})}
}
addEventListener('hashchange',()=>route())
route(true)
