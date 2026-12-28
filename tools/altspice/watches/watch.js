(()=>{
'use strict'
const $=id=>document.getElementById(id),txt=(id,t)=>$(id).textContent=t,html=(id,t)=>$(id).innerHTML=t,idx=i=>String(i).padStart(2,'0'),dest=i=>'#w'+idx(i),T=THREE
let n,m,c,L,cad,rows,run,mode=0,open=false,playing=false,elapsed=0,frame=0
const canvas=$('view'),scene=new T.Scene(),cam=new T.OrthographicCamera(),assembly=new T.Group()
let renderer,soft,objs=[],drag,yaw=.79,pitch=-.41
scene.add(assembly,new T.HemisphereLight(0xfff9eb,0x8498b3,1.67))
for(let [x,y,z,i] of [[4,8,4,2.25],[-4,2,6,1.3],[0,-4,-3,1.9]]){let l=new T.DirectionalLight(0xfff6e6,i);l.position.set(x,y,z);scene.add(l)}
function build(){
 if(!renderer&&!soft)try{renderer=new T.WebGLRenderer({canvas,alpha:true,antialias:true,preserveDrawingBuffer:true});renderer.setPixelRatio(Math.min(devicePixelRatio,2))}
 catch{soft=canvas.getContext('2d')}
 if(!rows)rows=AltSolid.build(m.solid)
 if(!objs.length)for(let {p,g} of rows){
  let shape=m.shapes[p.id-1],mesh=new T.Mesh(g,new T.MeshStandardMaterial({color:shape.color,metalness:.24,roughness:.52,side:T.DoubleSide}));assembly.add(mesh);objs.push({shape,mesh})
 }
}
function draw(){
 if(mode!==1)return
 build()
 let w=canvas.clientWidth,h=canvas.clientHeight;if(!w||!h)return
 let s=+$('split').value/100,r=(open?26:38)+s*(open?6:12)
 cam.top=r*Math.max(1,h/w);cam.bottom=-cam.top;cam.right=cam.top*w/h;cam.left=-cam.right;cam.position.set(0,0,190);cam.near=1;cam.far=450;cam.updateProjectionMatrix();cam.updateMatrixWorld(true)
 assembly.rotation.set(pitch,yaw,0)
 for(let {shape,mesh} of objs){
  let g=shape.group
  mesh.visible=!open||['core','rotor','body','back'].includes(g)
  mesh.position.z=s*({strap:-6,trim:-6,body:-6,core:0,rotor:5,face:9,mark:10,back:-16,hand:15,guard:20})[g]
  mesh.rotation.z=g==='rotor'?-run.rows[frame][3]*Math.PI/180:0
 }
 if(renderer){renderer.setSize(w,h,false);renderer.render(scene,cam)}else software(w,h)
}
// Orthographic software rasterizer with a per-pixel depth buffer.
function software(W,H){
 const ctx=soft,cv=ctx.canvas,scale=Math.min(2,1200/Math.max(W,H))
 W=Math.round(W*scale);H=Math.round(H*scale)
 if(cv.width!==W||cv.height!==H){cv.width=W;cv.height=H}
 const pro=new T.Matrix4().multiplyMatrices(cam.projectionMatrix,cam.matrixWorldInverse)
 assembly.updateMatrixWorld(true)
 const out=ctx.createImageData(W,H),pixels=out.data,depth=new Float32Array(W*H).fill(Infinity)
 const A=new T.Vector3(),B=A.clone(),C=A.clone(),u=A.clone(),v=u.clone(),light=new T.Vector3(.45,.8,.7).normalize(),tint=new T.Color()
 function project(v){v.applyMatrix4(pro);v.x=(1+v.x)*W*.5;v.y=(1-v.y)*H*.5}
 for(let {mesh} of objs){
  if(!mesh.visible)continue
  const P=mesh.geometry.attributes.position.array,M=mesh.matrixWorld,clr=mesh.material.color
  for(let i=0;i<P.length;i+=9){
   A.fromArray(P,i).applyMatrix4(M);B.fromArray(P,i+3).applyMatrix4(M);C.fromArray(P,i+6).applyMatrix4(M)
   u.subVectors(B,A);v.subVectors(C,A);u.cross(v).normalize()
   if(u.z<=0)continue
   tint.copy(clr).multiplyScalar(.54+.79*Math.max(0,u.dot(light))).convertLinearToSRGB()
   project(A);project(B);project(C)
   let x0=Math.max(0,Math.ceil(Math.min(A.x,B.x,C.x))),x1=Math.min(W-1,Math.floor(Math.max(A.x,B.x,C.x))),
   y0=Math.max(0,Math.ceil(Math.min(A.y,B.y,C.y))),y1=Math.min(H-1,Math.floor(Math.max(A.y,B.y,C.y)))
   u.subVectors(B,A);v.subVectors(C,A)
   const det=u.x*v.y-u.y*v.x
   if(Math.abs(det)<1e-8)continue
   for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++){
    const b=((x-A.x)*v.y-(y-A.y)*v.x)/det,c=((y-A.y)*u.x-(x-A.x)*u.y)/det
    if(b < -1e-7 || c < -1e-7 || b+c>1.0000001)continue
    const z=A.z+b*u.z+c*v.z,ix=y*W+x
    if(z>=depth[ix])continue
    depth[ix]=z;pixels[ix*4]=tint.r*255;pixels[ix*4+1]=tint.g*255;pixels[ix*4+2]=tint.b*255;pixels[ix*4+3]=255
   }
  }
 }
 ctx.putImageData(out,0,0)
}

function download(data,ext,type='application/octet-stream'){
 const a=document.createElement('a'),u=URL.createObjectURL(new Blob([data],{type}));a.href=u;a.download=m.code+'.'+ext;document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(u),20000)
}
function showTab(i){
 mode=i
 document.querySelectorAll('#tabs button').forEach((b,j)=>b.setAttribute('aria-pressed',j===i))
 for(let [j,pair] of [['art','tools'],['view','space'],['cad','sheettools']].entries())for(let id of pair)$(id).hidden=i!==j
 if(i===0){html('art',art(m,open));txt('detail',open?'外観に戻す':'文字盤の下を見る')}
 if(i===1){txt('isolate',open?'外装を表示':'内部');draw()}
 if(i===2){let s=AltCAD.sheetSVG(cad,cad.items);s.setAttribute('aria-label',m.code+' 三面配置図');$('cad').replaceChildren(s)}
 enlarge(false)
}
function enlarge(on){
 document.querySelector('.viewer').classList.toggle('wide',on);txt('wide',on?'縮小する':'拡大する');document.body.style.overflow=on?'hidden':''
}
function plot(a,b){
 const {rows,mark,line,bands}=run,strip=n===12,rot=n===6
 const X=rows.map(r=>r[0]),Y=rows.map(r=>r[1]),x0=X[0],x1=strip?2:X.at(-1),y0=Math.min(0,...Y),y1=Math.max(0,...Y,line||0),span=(y1-y0)||1,ymin=y0-.065*span,ymax=y0+1.1*span
 const x=v=>+(60+393*(v-x0)/(x1-x0)).toFixed(2),y=v=>+(191-155*(v-ymin)/(ymax-ymin)).toFixed(2)
 const color='#006a63',cut=v=>+(v.toPrecision(3)),label=(u,v,t,anch='middle',c='#425a60')=>'<text x="'+u+'" y="'+v+'" text-anchor="'+anch+'" fill="'+c+'">'+t+'</text>'
 let s='<svg viewBox="0 0 474 '+(rot?347:248)+'" style="font-size:13px" role="img" aria-label="'+L[5]+'と'+L[6]+'の関係">'+label(14,18,L[6],'start')+label(260,240,L[5])
 if(strip)for(let [p,q] of bands)s+='<rect x="'+x(p)+'" y="36" width="'+(x(q)-x(p))+'" height="155" fill="#ecd9b2"/>'
 for(let j=0;j<=4;j++){
  let Y0=y(y0+span*j/4),X0=x(x0+(x1-x0)*j/4)
  s+='<path d="M60 '+Y0+'H453 M'+X0+' 36V191" stroke="#dee6e3"/>'+label(54,Y0+4,cut(y0+span*j/4),'end')+label(X0,214,cut(x0+(x1-x0)*j/4))
 }
 if(line!=null)s+='<path d="M60 '+y(line)+'H453" stroke="#aa6122" stroke-width="1.8" stroke-dasharray="5 4"/>'+label(451,18,n===9?'液晶 0.168 mAh':'隙間 0.5 mm','end','#93511a')
 if(strip)for(let r of rows)s+='<circle cx="'+x(r[0])+'" cy="'+y(r[1])+'" r="2.7" fill="'+color+'"/>'
 else s+='<polyline fill="none" stroke="'+color+'" stroke-width="2.4" points="'+rows.filter((r,i)=>i%Math.max(1,Math.floor(rows.length/750))===0||i===rows.length-1).map(([u,v])=>x(u)+','+y(v)).join(' ')+'"/>'
 if(mark!=null){let r=rows.reduce((r,t)=>Math.abs(t[0]-mark)<Math.abs(r[0]-mark)?t:r);s+='<circle cx="'+x(mark)+'" cy="'+y(r[1])+'" r="5" fill="#b55126" stroke="white"/>'}
 if(rot)s+='<circle id="dot" r="5" fill="#bd5923"/><g transform="translate(108 296)"><g id="case"><rect x="-43" y="-43" width="86" height="86" rx="17" stroke="#38556a" stroke-width="2" fill="#e8eeec"/><path d="M0 -43v10" stroke="#006a63" stroke-width="5"/><g id="rotor"><path d="M-39 0a39 39 0 0 0 78 0H18a18 18 0 0 1 -36 0Z M-2 0h4v21h-4Z" fill="#ba7c37"/></g><circle r="4" fill="#152f39"/></g></g>'+label(183,277,'回転錘の運動　／　正面','start')+'<text id="read" x="183" y="303" fill="'+color+'"></text><text id="work" x="183" y="326" fill="#815929"></text>'
 html('plot',s+'</svg>')
 if(rot)renderFrame=()=>{
  const r=run.rows[frame];$('case').setAttribute('transform','rotate('+(-r[2])+')');$('rotor').setAttribute('transform','rotate('+(-r[3])+')')
  $('dot').setAttribute('cx',x(r[0]));$('dot').setAttribute('cy',y(r[1]));txt('stamp',r[0].toFixed(3)+' s')
  txt('read','相対角　'+r[3].toFixed(1)+'°');txt('work','仕事　'+r[1].toFixed(2)+' µJ');$('frame').value=frame;draw()
 }
}
let renderFrame
function stop(){playing=false;txt('run','再生')}
function animate(t){if(!playing)return;frame=Math.min(5000,Math.max(0,Math.round(t-elapsed)));renderFrame();if(frame>=5000)stop();else requestAnimationFrame(animate)}
function calc(){
 stop();frame=0
 let [a,b]=[1,2].map(j=>{let val=+$('ctrl'+j).value;txt('value'+j,val+' '+L[j][1]);return val})
 run=solve(n,a,b);txt('outval',run.display);html('extra',run.facts.map(([k,v])=>'<div><span>'+k+'</span><b>'+v+'</b></div>').join(''));plot(a,b);$('animation').hidden=n!==6;if(n===6)renderFrame()
}
function reset(){
 html('controls',[1,2].map(j=>{let [name,unit,min,max,step,value]=L[j];return '<label for="ctrl'+j+'">'+name+'<output id="value'+j+'"></output></label><input type="range" id="ctrl'+j+'" min="'+min+'" max="'+max+'" step="'+step+'" value="'+value+'">'}).join(''))
 calc()
}
const links=["<b>関連ブランド</b><a href=\"brands/#breguet\">ブレゲ →</a><a href=\"brands/#patek\">パテック フィリップ →</a><a href=\"brands/#vacheron\">ヴァシュロン・コンスタンタン →</a>", "<b>関連ブランド</b><a href=\"brands/#cartier\">カルティエ →</a><a href=\"brands/#breitling\">ブライトリング →</a><a href=\"brands/#longines\">ロンジン →</a><a href=\"brands/#iwc\">IWCシャフハウゼン →</a><a href=\"brands/#omega\">オメガ →</a>", "<b>関連ブランド</b><a href=\"brands/#seiko\">セイコー →</a><a href=\"brands/#grand-seiko\">グランドセイコー →</a>", "<b>関連ブランド</b><a href=\"brands/#jaeger\">ジャガー・ルクルト →</a><a href=\"brands/#casio\">カシオ →</a>", "<b>関連ブランド</b><a href=\"brands/#rolex\">ロレックス →</a><a href=\"brands/#citizen\">シチズン →</a>", "<b>関連ブランド</b><a href=\"brands/#rolex\">ロレックス →</a><a href=\"brands/#tag\">タグ・ホイヤー →</a><a href=\"brands/#ap\">オーデマ ピゲ →</a><a href=\"brands/#swatch\">スウォッチ →</a>", "<b>関連ブランド</b><a href=\"brands/#hamilton\">ハミルトン →</a><a href=\"brands/#bulova\">ブローバ →</a>", "<b>関連ブランド</b><a href=\"brands/#seiko\">セイコー →</a><a href=\"brands/#grand-seiko\">グランドセイコー →</a><a href=\"brands/#swatch\">スウォッチ →</a>", "<b>関連ブランド</b><a href=\"brands/#hamilton\">ハミルトン →</a><a href=\"brands/#casio\">カシオ →</a><a href=\"brands/#seiko\">セイコー →</a>", "<b>関連ブランド</b><a href=\"brands/#citizen\">シチズン →</a><a href=\"brands/#seiko\">セイコー →</a>", "<b>関連ブランド</b><a href=\"brands/#citizen\">シチズン →</a><a href=\"brands/#seiko\">セイコー →</a>", "<b>関連ブランド</b><a href=\"brands/#apple\">Apple Watch →</a><a href=\"brands/#seiko\">セイコー →</a>"];
function change(scroll=false){
 const k=Number(location.hash.match(/^#w(\d{1,2})$/)?.[1]);n=k>=1&&k<=12?k:1
 for(const {mesh} of objs)mesh.material.dispose()
 for(let {g} of rows||[])g.dispose();objs=[];assembly.clear();rows=null
 m=design(n);c=WATCH[n-1];L=LAB[n-1];cad=sheet(m);open=false
 document.title=c.title+'｜腕時計の歴史';$('jump').value=n;$('prev').disabled=n===1;$('next').disabled=n===12
 document.querySelectorAll('#list a').forEach((a,i)=>{if(i===n-1)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current')})
 const values={chapter:'第 '+idx(n)+' 章',year:c.year,title:c.title,lead:c.lead,history:c.history,more:c.more,tag:m.code,part:c.part,dims:'教材モデル　'+m.w+' × '+m.h+' mm　／　'+m.shapes.length+' 部品',labtitle:L[0],outname:L[3],equation:L[7],assumptions:L[8],following:n===12?'第1章に戻る　↑':'次の章　'+WATCH[n].title+'　→'}
 for(let [k,v] of Object.entries(values))txt(k,v)
 $('following').href=dest(n%12+1)
 html('related',links[n-1]);html('sources',c.refs.map(([k,u])=>'<a target="_blank" rel="noopener noreferrer" href="'+u+'">'+k+' ↗</a>').join(''))
 reset();showTab(mode)
 if(scroll)document.querySelector('article').scrollIntoView({block:'start'})
}
html('list',WATCH.map((q,i)=>'<a href="'+dest(i+1)+'"><i>'+idx(i+1)+'</i><span><small>'+q.year+'</small>'+q.name+'</span></a>').join(''))
html('jump',WATCH.map((c,i)=>'<option value="'+(i+1)+'">'+idx(i+1)+'　'+c.year+'　'+c.name+'</option>').join(''))
$('jump').onchange=e=>location.hash=dest(+e.target.value);$('prev').onclick=()=>location.hash=dest(n-1);$('next').onclick=()=>location.hash=dest(n+1)
$('tabs').onclick=e=>{if(e.target.dataset.mode!==undefined)showTab(+e.target.dataset.mode)}
$('controls').oninput=calc;$('reset').onclick=reset
$('frame').oninput=()=>{stop();frame=+$('frame').value;renderFrame()}
$('run').onclick=()=>{if(playing)return stop();if(frame===5000)frame=0;elapsed=performance.now()-frame;playing=true;txt('run','停止');requestAnimationFrame(animate)}
$('home').onclick=()=>{yaw=.79;pitch=-.41;draw()}
$('detail').onclick=$('isolate').onclick=()=>{open=!open;showTab(mode)}
$('split').oninput=draw;$('wide').onclick=$('cad').onclick=()=>enlarge(!document.querySelector('.wide'))
$('svg').onclick=()=>download(new XMLSerializer().serializeToString($('cad').firstChild),'svg','image/svg+xml')
$('downloads').onclick=e=>{
 const ext=e.target.dataset.f;if(!ext)return
 if(ext==='csv'){
 const head=[...run.cols,...L.slice(1,3).map(z=>z[0]+' ('+z[1]+')')],a=$('ctrl1').value,b=$('ctrl2').value
 download('\ufeff'+[head,...run.rows.map(r=>[...r,a,b])].map(row=>row.join(',')).join('\r\n'),ext,'text/csv')
 }else if(ext==='dxf')download(AltCAD.writeDXF(cad,cad.items),ext)
 else if(ext==='glb')download(AltSolid.glb(rows||(rows=AltSolid.build(m.solid))),ext,'model/gltf-binary')
 else download(JSON.stringify(ext==='cad.json'?cad:m.solid),ext,'application/json')
}
canvas.onpointerdown=e=>{drag=[e.clientX,e.clientY,yaw,pitch];canvas.setPointerCapture(e.pointerId)}
canvas.onpointermove=e=>{if(!drag)return;yaw=drag[2]+(e.clientX-drag[0])*.013;pitch=drag[3]+(e.clientY-drag[1])*.013;draw()}
canvas.onlostpointercapture=()=>drag=null
canvas.onkeydown=e=>{if(!e.key.startsWith('Arrow'))return;e.preventDefault();yaw+=.12*((e.key==='ArrowRight')-(e.key==='ArrowLeft'));pitch+=.12*((e.key==='ArrowDown')-(e.key==='ArrowUp'));draw()}
addEventListener('hashchange',()=>change(true));addEventListener('resize',draw);addEventListener('keydown',e=>{if(e.key==='Escape')enlarge(false)})
new ResizeObserver(draw).observe(canvas)
change()
})()
