(()=>{
const jump=document.getElementById('jump')
const nav=[...document.querySelectorAll('.toc a')]
const chapters=nav.map(a=>document.querySelector(a.hash))
const check=()=>{
 let index=chapters.findLastIndex(x=>x.getBoundingClientRect().top<132)
 if(window.innerHeight+scrollY>=document.documentElement.scrollHeight-5)index=chapters.length-1
 nav.forEach((a,i)=>{if(i===index)a.setAttribute('aria-current','location');else a.removeAttribute('aria-current')})
 jump.selectedIndex=index+1
}
function reveal(){
 const id=location.hash.slice(1), a=document.getElementById(id)
 if(!a)return
 if(a.localName==='details')a.open=true
 a.scrollIntoView()
}
addEventListener('hashchange',reveal)
addEventListener('load',()=>{if(!performance.getEntriesByType('navigation').some(i=>i.type==='back_forward'))reveal();check()})
let tick=false
addEventListener('scroll',()=>{if(!tick){tick=true;requestAnimationFrame(()=>{check();tick=false})}},{passive:true})
jump.onchange=()=>{if(location.hash===jump.value)reveal();else location.hash=jump.value}
const lab=document.getElementById('witness-builder')
if(!lab)return
const get=id=>document.getElementById('wb-'+id)
function update(){
 const allowed=[...lab.querySelectorAll('input:checked')].map(i=>i.value).join('')
 const q=new URLSearchParams({k:get('kind').value,s:get('parity').value,ops:allowed,w:get('path').value})
 document.getElementById('handoff').href='/proof/builder.html?'+q
}
lab.addEventListener('change',update);update()
const args=new URLSearchParams(location.search)
for(const [id,param] of [["kind","k"],["parity","s"]]){if([...get(id).options].some(o=>o.value===args.get(param)))get(id).value=args.get(param)}
if(args.has("ops")&&/^[SDQFLP]{0,6}$/.test(args.get("ops")))for(const box of lab.querySelectorAll("input"))box.checked=args.get("ops").includes(box.value)
get("kind").dispatchEvent(new Event("change",{bubbles:true}))
if([...get("path").options].some(o=>o.value===args.get("w"))){get("path").value=args.get("w");get("path").dispatchEvent(new Event("change",{bubbles:true}))}
const pick=document.getElementById('tablekind')
const data=JSON.parse(document.getElementById('counts').textContent)
function rows(){
 const body=document.getElementById('matrixBody')
 body.replaceChildren()
 for(const v of data){
  const tr=body.insertRow()
  const th=document.createElement('th');th.scope='row';th.textContent=v[0];tr.append(th)
  v[pick.selectedIndex+1].forEach((count,i)=>{
   const a=document.createElement('a')
   const params=new URLSearchParams({k:pick.value,s:['','E','O'][i],ops:v[0]==='なし'?'':v[0]})
   a.href='/proof/builder.html?'+params
   a.textContent=count
   if(!count)a.className='zero'
   a.title=v[0]+' ／ '+pick.selectedOptions[0].textContent+' ／ '+['偶奇不問','偶数','奇数'][i]+'　'+(count?count+' 式':(i===1&&pick.value==='R'?'条件が矛盾':'未導出'))
   a.setAttribute('aria-label',a.title)
   tr.insertCell().append(a)
  })
 }
}
pick.onchange=rows;rows()
})()
;(()=>{
 const obs=new ResizeObserver(changes=>{
  for(const {target:el} of changes){
   const wide=el.scrollWidth>el.clientWidth+2
   el.classList.toggle('wide',wide)
   let tip=el.previousElementSibling
   if(!tip?.classList.contains('rollnote')){
    if(!wide)continue
    tip=document.createElement('div');tip.className='rollnote'
    tip.textContent='左右にスクロールできます　↔'
    el.before(tip)
   }
   tip.hidden=!wide
  }
 })
 for(const el of document.querySelectorAll('.roll:not(.matrix)'))obs.observe(el)
})()
