(()=>{
'use strict'
const $=id=>document.getElementById(id),txt=(id,v)=>$(id).textContent=v,sel=(n,a)=>a[n-3],fix=(v,d=3)=>v==null?'—':(+v).toFixed(d),short=x=>Number(x.toPrecision(5)).toString(),T=THREE
const buttons=(id,fn)=>$(id).querySelectorAll('button').forEach(fn)
const active=(id,key,value)=>buttons(id,b=>b.setAttribute('aria-pressed',String(b.dataset[key]===String(value))))
const canvas=$('view'),scene=new T.Scene(),cam=new T.OrthographicCamera(),assembly=new T.Group()
let renderer,soft
try{renderer=new T.WebGLRenderer({canvas,alpha:true,antialias:true,preserveDrawingBuffer:true});renderer.setPixelRatio(Math.min(devicePixelRatio,2))}
catch{soft=canvas.getContext('2d');if(!soft){let c=document.createElement('canvas');canvas.replaceWith(c);soft=c.getContext('2d')}}
scene.add(assembly,new T.HemisphereLight(0xfff9eb,0x8f9bb9,1.45))
for(let [a,b,c,i] of [[4,8,4,2.1],[-4,2,6,1.35],[0,-4,-3,1.9]]){let L=new T.DirectionalLight(0xfff6e6,i);L.position.set(a,b,c);scene.add(L)}
const marker=new T.Mesh(new T.SphereGeometry(1,18,12),new T.MeshBasicMaterial({color:0xffff96,depthTest:false}));marker.renderOrder=5
let n=3,item,m,pre,objs=[],run,kind,clock=0,view=0,yaw,pitch,zoom=1,play=false,frameStamp=0,drag,worker,sheet=0,selected=null
// Software projection for browsers with WebGL disabled. Render the same AltSpice triangles.
function software(W,H){
 const ctx=soft,cv=ctx.canvas
 if(cv.width!==W||cv.height!==H){cv.width=W;cv.height=H}
 const pro=new T.Matrix4().multiplyMatrices(cam.projectionMatrix,cam.matrixWorldInverse)
 assembly.updateMatrixWorld(true)
 const faces=[],A=new T.Vector3(),B=A.clone(),C=A.clone(),u=A.clone(),v=u.clone(),light=new T.Vector3(.45,.8,.7).normalize()
 for(let {mesh} of objs){
  if(!mesh.visible)continue
  const P=mesh.geometry.attributes.position.array,M=mesh.matrixWorld,clr=mesh.material.color
  for(let i=0;i<P.length;i+=9){
   A.fromArray(P,i).applyMatrix4(M);B.fromArray(P,i+3).applyMatrix4(M);C.fromArray(P,i+6).applyMatrix4(M)
   u.subVectors(B,A);v.subVectors(C,A);u.cross(v).normalize()
   if(u.dot(cam.position.clone().sub(A))<=0)continue
   const f=.51+.86*Math.max(0,u.dot(light))
   A.applyMatrix4(pro);B.applyMatrix4(pro);C.applyMatrix4(pro)
   if(Math.max(A.x,B.x,C.x)<-1||Math.min(A.x,B.x,C.x)>1||Math.max(A.y,B.y,C.y)<-1||Math.min(A.y,B.y,C.y)>1)continue
   faces.push([A.z+B.z+C.z,clr.clone().multiplyScalar(f).getStyle(),(1+A.x)*W/2,(1-A.y)*H/2,(1+B.x)*W/2,(1-B.y)*H/2,(1+C.x)*W/2,(1-C.y)*H/2])
  }
 }
 faces.sort((a,b)=>b[0]-a[0]);ctx.clearRect(0,0,W,H)
 for(let [,col,x,y,a,b,u,v]of faces){ctx.fillStyle=ctx.strokeStyle=col;ctx.lineWidth=.6;ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(a,b);ctx.lineTo(u,v);ctx.closePath();ctx.fill();ctx.stroke()}
 if(marker.visible){const p=marker.getWorldPosition(A).applyMatrix4(pro);ctx.fillStyle='#ffff85';ctx.beginPath();ctx.arc((1+p.x)*W/2,(1-p.y)*H/2,5,0,Math.PI*2);ctx.fill()}
}
// Isolate the selected two convex solids and project their world-space vertices along Y.
let shapes={}
function inset(c,e){
 const el=$('inset'),on=view===0&&$('model').clientWidth>=575
 el.hidden=!on
 if(!on)return
 const dpr=Math.min(devicePixelRatio,2),h=el.clientHeight,w=el.clientWidth
 if(el.width!==Math.round(w*dpr)||el.height!==Math.round(h*dpr)){el.width=w*dpr;el.height=h*dpr}
 const g=el.getContext('2d'),s=m.scale,z=run.summary.off
 const k=Math.min(w/(47*s),h/(45*s)),X=x=>w*.5+x*k,Z=x=>h*.51+(1*s-x)*k
 const tooth=e?.tooth||11,pawl=e?.pallet||27
 g.setTransform(dpr,0,0,dpr,0,0);g.clearRect(0,0,w,h)
 g.fillStyle='#b5d0d7';g.font='12px sans-serif';g.fillText('爪軸方向の投影　／　'+(pawl===27?'爪 A':'爪 B'),13,22)
 g.save();g.beginPath();g.rect(1,30,w-2,h-54);g.clip()
 function project(id,col){
  const o=shapes[id],a=id===tooth?c.b:c.q
  rotate(o,Math.cos(a),Math.sin(a),id===tooth?null:m.H,z)
  const p=o.vertices.map(q=>[X(q[0]),Z(q[2])]).sort((a,b)=>a[0]-b[0]||a[1]-b[1])
  function chain(pts){
   const out=[]
   for(let v of pts){while(out.length>=2){
    const a=out.at(-2),b=out.at(-1)
    if((b[0]-a[0])*(v[1]-a[1])-(b[1]-a[1])*(v[0]-a[0])>0)break
    out.pop()}out.push(v)}
   return out.slice(0,-1)
  }
  const hull2=[...chain(p),...chain(p.reverse())]
  g.beginPath();for(let [x,y]of hull2)g.lineTo(x,y);g.closePath()
  g.fillStyle=col+'92';g.fill();g.lineWidth=1.6;g.strokeStyle=col;g.stroke()
 }
 g.setLineDash([3,4]);g.strokeStyle='#6b8a93';g.beginPath();g.moveTo(0,Z(m.H+z));g.lineTo(w,Z(m.H+z));g.moveTo(X(0),0);g.lineTo(X(0),h);g.stroke();g.setLineDash([])
 project(tooth,'#ffc568');project(pawl,pawl===27?'#ff8558':'#3cdec4')
 g.fillStyle='#a5c0c8';g.beginPath();g.arc(X(0),Z(m.H+z),3,0,2*Pi);g.fill()
 if(e&&selected!=null){let px=X(e.p[0]),py=Z(e.p[2]);g.fillStyle='#ffff99';g.beginPath();g.arc(px,py,4.5,0,2*Pi);g.fill()}
 g.restore()
 g.fillStyle='#edc985';g.fillText('歯 '+(tooth-10)+(selected!=null?'　● 最大力の点':'　選択した組の投影'),13,h-10)
}

function assemble(){
 for(let {mesh}of objs){mesh.geometry.dispose();mesh.material.dispose()}
 assembly.clear();assembly.add(marker)
 pre=prepare(item.d,item.m);m=pre.m;shapes={};for(let row of pre.rows)if(m.teeth.includes(row.p.id)||m.pals.includes(row.p.id))shapes[row.p.id]=hull(row)
 objs=pre.rows.map(({p,g})=>{
  const lever=p.drive==='lever',origin=lever?[0,0,m.H]:p.drive==='input'?[m.driveX,0,0]:[0,0,0]
  const color=p.id===27?'#ff753c':p.id===28?'#30d1b3':p.id===26?'#cadde8':p.id===1?'#bb813e':m.teeth.includes(p.id)?'#f7bc5a':p.finish.color
  let mesh=new T.Mesh(g.clone().translate(...origin.map(x=>-x)),new T.MeshStandardMaterial({color,metalness:.31,roughness:.41,side:T.DoubleSide}))
  assembly.add(mesh)
  return {p,mesh,origin,lever}
 })
}
function pose(f,e,peak){
 const W=$('model').clientWidth,H=$('model').clientHeight,ar=W/H,s=m.scale,off=run.summary.off
 const sign=e?.side||1,mode=view,full=mode===3,close=mode===1
 for(let {p,mesh,origin,lever}of objs){
  let id=p.id
  mesh.visible=full||(mode===0?(id<=28||(n===3&&id<=33)):close?(id===1||m.teeth.includes(id)||id===(sign>0?27:28)):([4,70,71,72,73,74].includes(id)||n===5&&id>=75))
  mesh.position.set(...origin)
  if(lever){mesh.rotation.y=-f.q;mesh.position.z+=off}
  else if(p.drive==='gear')mesh.rotation.z=-f.b
  else if(p.drive==='input')mesh.rotation.z=f.a
  else if(p.drive==='drop'){if(n===3)mesh.position.y=-1000*f.y;else mesh.position.z=1000*f.y}
  else if(p.drive==='rope'){
   const length=1+1000*f.y/(n===3?65:64)
   if(n===3)mesh.scale.y=length;else{mesh.scale.z=length;mesh.position.z=32.4*(length-1)}
  }else if(p.drive==='hair'||id>=50&&id<=52)mesh.position.z=off
 }
 marker.visible=!!peak&&view!==2
 if(peak){marker.position.set(...e.p);marker.scale.setScalar(s*(close?.65:3))}
 const center=new T.Vector3(),rot=full&&n===4?Math.PI/2:0
 assembly.rotation.x=rot
 let span=0
 if(mode===0){span=s*(n===3?Math.max(333,410/ar):Math.max(n===5?452:285,250/ar));center.set(0,n===3?9:0,0)}
 if(mode===1){span=s*Math.max(49,72/ar);center.set(0,83*s*sign,1*s)}
 if(mode===2){span=s*Math.max(145,202/ar);center.set(m.driveX*.64,0,-63*s)}
 if(full){
  if(n===3){span=Math.max(380+f.y*1000,440/ar);center.set(0,-.5*f.y*1000,-20)}
  else if(n===4){span=Math.max(400,465/ar);center.set(0,5,118)}
  else{span=Math.max(29,30/ar);center.set(0,2,0)}
 }
 span/=zoom
 center.applyEuler(assembly.rotation)
 const a=close?pitch*sign:pitch,b=close?yaw*sign:yaw
 cam.position.set(Math.sin(b)*Math.cos(a),Math.sin(a),Math.cos(a)*Math.cos(b)).multiplyScalar(1500*s+550).add(center)
 cam.up.set(0,1,0);cam.lookAt(center);cam.left=-span*ar/2;cam.right=-cam.left;if(mode===0&&W>=575){cam.left+=span*ar*.155;cam.right+=span*ar*.155}cam.top=span/2;cam.bottom=-cam.top;cam.near=.1;cam.far=5000
 cam.updateProjectionMatrix();cam.updateMatrixWorld()
 if(renderer){if(renderer.domElement.clientWidth!==W||renderer.domElement.width!==Math.floor(W*renderer.getPixelRatio())||renderer.domElement.height!==Math.floor(H*renderer.getPixelRatio()))renderer.setSize(W,H,false);renderer.render(scene,cam)}else software(W,H)
}
function setView(v){
 view=v;zoom=1;[yaw,pitch]=[[.53,.33],[.25,1.38],[.08,.16],n===4?[.34,.2]:[.62,.34]][v]
 active('views','v',v)
 txt('sceneTitle',['冠歯と爪','接触部の拡大','36歯と18歯','機構全体'][v])
 if(run)draw()
}
function chart(){
 const c=$('plot'),w=c.clientWidth,h=c.clientHeight,dpr=Math.min(devicePixelRatio,2)
 if(c.width!==Math.round(w*dpr)||c.height!==Math.round(h*dpr)){c.width=Math.round(w*dpr);c.height=Math.round(h*dpr)}
 const ctx=c.getContext('2d');ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h)
 const end=run.summary.time||1,lim=Math.max(5,Math.ceil(Math.max(Math.abs(run.summary.lo),run.summary.hi)/5)*5)
 const x=t=>39+t/end*(w-56),y=a=>10+(h-35)*(.5-a/(2*lim))
 const line=(x1,y1,x2,y2,col,l=1)=>{ctx.strokeStyle=col;ctx.lineWidth=l;ctx.beginPath();ctx.moveTo(x1,y1);ctx.lineTo(x2,y2);ctx.stroke()}
 ctx.font='11px sans-serif';ctx.fillStyle='#486168';ctx.textAlign='right'
 for(let i of [-lim,0,lim]){line(39,y(i),w-17,y(i),i?'#e0e7e3':'#a7b9b9');ctx.fillText(i+'°',34,y(i)+4)}
 ctx.textAlign='center'
 for(let i=0;i<=4;i++){let t=end*i/4;ctx.fillText(+t.toFixed(3)+'s',x(t),h-5)}
 ctx.lineWidth=1.75;ctx.strokeStyle='#244d63';ctx.beginPath()
 for(let f of run.frames)ctx.lineTo(x(f.t),y(f.q/rad));ctx.stroke()
 for(let e of run.events){let col=e.side>0?'#b86116':'#068377'
  ctx.fillStyle=col;ctx.beginPath();ctx.arc(x(e.t),y(e.q/rad),run.events.length>85?1.8:3.45,0,2*Pi);ctx.fill()}
 line(x(clock),4,x(clock),h-21,'#ce5c35',1.6)
}
function draw(){
 if(!run)return
 const es=run.events,fs=run.frames,t=clock,s=run.summary
 let i=Math.min(fs.length-1,Math.max(0,Math.floor(t/(fs[1]?.t||1))))
 while(i<fs.length-1&&fs[i+1].t<=t)i++
 while(i>0&&fs[i].t>t)i--
 let f={...fs[i]},g=fs[Math.min(i+1,fs.length-1)]
 const c=(t-f.t)/(g.t-f.t||1)
 for(let k of ['q','a','b','y'])f[k]+=(g[k]-f[k])*c
 let j=es.findLastIndex(e=>e.t<=t+1e-10)
 if(selected!=null){j=selected;let e=es[j];Object.assign(f,{q:e.peakQ,a:e.peakA,b:e.peakB,y:e.peakY})}
 const e=es[j],peak=selected!=null
 pose(f,e,peak);inset(f,e);chart()
 txt('readout',e?(peak?'●  最大力の位置　':'直近の組　')+(j+1)+'組目　歯 '+(e.tooth-10)+'  →  爪 '+(e.side===1?'A':'B')+'　組内最大 '+short(e.maxN)+' N':'最初の接触前　／　歯と爪は離れています')
 txt('time',fix(t,4)+' / '+short(s.time)+' s')
 txt('live','冠歯車 '+fix(f.b/rad,2)+'°　　爪軸 '+fix(f.q/rad,2)+'°　　大歯車 '+fix(f.a/rad,2)+'°　　'+(n===5?'残り巻き角 '+fix(m.wind*s.drive-f.a,3)+' rad':'錘の落下 '+fix(1000*f.y,2)+' mm'))
 $('seek').value=s.time?Math.round(t/s.time*100000):0
 $('prev').disabled=!es.some(e=>e.peakTime<t-1e-9);$('next').disabled=!es.some(e=>e.peakTime>t+1e-9)
}
function pause(){play=false;txt('play','▶ 再生')}
function at(t,j=null){pause();clock=Math.max(0,Math.min(run.summary.time,t));selected=j;draw()}
function jump(j){if(j>=0&&j<run.events.length)at(run.events[j].peakTime,j)}
function tick(t){
 if(!play)return
 const dt=(t-frameStamp)/1000
 if(dt>=(renderer ? .016 : .046)){clock+=dt*Number($('speed').value);frameStamp=t;if(clock>=run.summary.time){clock=run.summary.time;pause()}draw()}
 if(play)requestAnimationFrame(tick)
}
$('play').onclick=()=>{if(play)return pause();if(clock>=run.summary.time)clock=0;selected=null;play=true;frameStamp=performance.now();txt('play','❚❚ 停止');requestAnimationFrame(tick)}
$('prev').onclick=()=>jump(run.events.findLastIndex(e=>e.peakTime<clock-1e-9))
$('next').onclick=()=>jump(run.events.findIndex(e=>e.peakTime>clock+1e-9))
$('start').onclick=()=>at(0)
$('seek').oninput=e=>at(run.summary.time*+e.target.value/100000)
$('plot').onclick=e=>at((e.offsetX-39)/($('plot').clientWidth-56)*run.summary.time)
const surface=$('model')
surface.onpointerdown=e=>{drag=[e.clientX,e.clientY,yaw,pitch];surface.setPointerCapture(e.pointerId)}
surface.onpointermove=e=>{if(drag){yaw=drag[2]-(e.clientX-drag[0])*.009;pitch=Math.max(-1.55,Math.min(1.55,drag[3]+(e.clientY-drag[1])*.009));draw()}}
surface.onlostpointercapture=()=>drag=null
surface.onwheel=e=>{e.preventDefault();zoom=Math.max(.5,Math.min(6,zoom*Math.exp(-e.deltaY*.001)));draw()}
buttons('views',b=>b.onclick=()=>setView(+b.dataset.v))
function table(head,a,k=-1){return '<table><thead><tr>'+head.map(t=>'<th>'+t+'</th>').join('')+'</tr></thead><tbody>'+a.map((r,i)=>'<tr'+(i===k?' class="selected"':'')+'>'+r.map(t=>'<td>'+t+'</td>').join('')+'</tr>').join('')+'</tbody></table>'}
function inspect(){
 const s=run.summary,h=item.test,ref=item.ref,unit=n===5?'µJ':'mJ',u=x=>fix(x*(n===5?1e6:1e3),5)
 const rows=[...['zero','weak','halfDrive','medium','high','base'].map(k=>h[k]),...item.bounds].sort((a,b)=>a.drive-b.drive)
 $('sweep').innerHTML=table(['駆動','判定','組数','周期 s'],rows.map(a=>[Math.round(a.drive*100)+'%',a.count&&a.state==='始動せず'?'受け渡し停止':a.state,a.count,fix(a.period,5)]),rows.findIndex(a=>a.drive===s.drive&&s.mu===.1&&!s.off&&s.time===a.time))
 txt('rangeInfo',sel(n,['30%では2組で止まりました。35%と40%は20秒では組数が足りず、72秒まで延長するとそれぞれ8組、15組の交互送りを確認しました。','60%では最初の爪で止まり、65%で交互送りを確認しました。爪軸を0.8 mm離すと最短でも0.414 mmの隙間があり、空転します。','70%では最初の爪で止まり、75%で交互送りを確認しました。'])+' 基準位置、μ = 0.10での離散試験です。')
 $('energy').innerHTML=table(['内訳',unit],[['駆動源の放出量 W',u(s.work)],['運動・位置・弾性の増分 ΔE',u(s.E)],['接触減衰とすべり',u(s.normal+s.sliding)],['輪列・軸・索・床の損失',u(s.mesh+s.bearing+s.rope+s.ground)],['残差 ΔE + 損失 − W',u(s.err)]])
 txt('balance','最大収支誤差 '+(s.work?fix(s.errRatio*100,5)+'%':'—')+'　／　刻み '+short(s.dt*1e6)+' µs')
 txt('extra',n===5?'ひげぜんまいの最大曲げ応力 '+fix(s.hairStressPa*1e-6,1)+' MPa、主ぜんまいの初期値 '+fix(s.mainStress0Pa*1e-6,1)+' MPa。純曲げを仮定した概算です。':'索の最大張力 '+fix(s.peakT,3)+' N。床までの行程 '+(s.floor?short(s.floor*1000)+' mm':'—')+'。')
 const imp=run.impact||[]
 $('impact').hidden=!imp.length
 if(imp.length){
  const length=160,Y=Array(length+1).fill(0)
  for(let row of imp){const j=Math.round((row.t-imp[0].t)/s.dt);if(j>length)break;Y[j]=row.forceN}
  const mx=Math.max(...Y,1e-12),path=Y.map((v,i)=>(i?'L':'M')+(58+403*i/length)+' '+(97-82*v/mx)).join(' ')
  $('spark').innerHTML='<svg aria-label="初回衝突からの力の推移" viewBox="0 0 480 125" style="display:block;width:100%;font:12px sans-serif;fill:#456169"><path d="M58 15H461 M58 56H461 M58 97H461" stroke="#d5ded9"/><path fill="none" stroke-width="2" stroke="#b56128" d="'+path+'"/><text x="52" y="19" text-anchor="end">'+Number(mx.toPrecision(3))+' N</text><text x="52" y="100" text-anchor="end">0</text><text x="58" y="116">0 ms</text><text x="461" y="116" text-anchor="end">'+short(s.dt*length*1000)+' ms</text></svg>'
  const a=item.sensitivity
  txt('sense','基準駆動で接触剛性を0.5倍から2倍に変えると、試験全体の最大力は '+short(a[0].peakN)+' 〜 '+short(a[2].peakN)+' N になります。比較時の刻みは '+short(a[1].dt*1e6)+' µs です。')
 }
 txt('precision',n===4?'短い行程の試験では約5秒で歯順が崩れました。その後の再接触回数は刻みに敏感です。停止時刻や最終姿勢は確定していません。':n===5?'主ぜんまいを27 rad巻いた試験を56秒まで続けると、約49秒で歯順が崩れます。':'行程を22 mmに制限した試験では、錘が着床した後に受け渡しが止まりました。')
 const inp=[ref.A,ref.B,[h.base,h.half,h.quarter]]
 $('converge').innerHTML=table(['版','試験 s','刻み µs','周期 s','半刻み s','¼ 刻み s','W '+unit,'ΔE '+unit,'損失 '+unit,'最大誤差 %'],inp.map(([a,b,c],i)=>[['原版 A','剛体 B','弾性接触 C'][i],short(a.time),short(a.dt*1e6),fix(a.period,7),fix(b.period,7),fix(c.period,7),u(a.work),u(a.E),u(a.loss),short(a.errRatio*100)]),2)
 txt('compareInfo','各版の基準条件を比較しています。原版は'+(n===3?'±50°で爪を強制的に切り替え、':'中央通過時に角速度を加え、')+'直近の半周期を2倍します。B・C版は静止から始め、3組目以降の平均受け渡し間隔を2倍します。試験時間や慣性も異なるため、差には複数の要因が含まれます。収支は各版の基準刻みで集計しました。')
 $('events').innerHTML=table(['組','開始 s','爪','歯','最大 N','力積 N·s'],run.events.map((e,i)=>[i+1,fix(e.t,6),e.side>0?'A':'B',e.tooth-10,short(e.maxN),short(e.impulse)]))
}
function controls(modified=false){
 const drive=+$('power').value
 txt('driveOut',(n===5?short(m.wind*drive/100)+' rad':short(m.mass*drive*10)+' g')+'　'+drive+'%')
 txt('muOut',fix($('mu').value,2));txt('gapOut',short(+$('gap').value*m.scale)+' mm')
 if(modified)txt('feedback','変更は未計算です。上の数値は直前の試験結果です。')
}
function apply(res,k){
 run=res;kind=k
 let s=res.summary,ok=s.state==='交互送り'
 active('cases','c',k)
 txt('runTitle',({base:'基準',weak:'弱い駆動',long:'延長試験',limit:n===5?'巻きほどけ':'短い行程',custom:'再計算'})[k]+'　'+short(s.time)+' 秒')
 txt('state',s.bad||(s.state==='始動せず'&&s.count>0?'受け渡し停止':s.state));$('state').className='badge'+(ok?'':' warn')
 txt('period',ok?fix(s.period,5):'—');txt('count',s.count+' 組');txt('force',fix(s.peakN,n===5?3:2)+' N')
 txt('comment',s.bad?'計算を打ち切りました。'+(s.bad==='過走'?'冠歯車が100 radを超えて空転しました。':'条件を基準に戻すか、駆動を弱めてください。'):s.firstWrong!=null?fix(s.firstWrong,4)+' 秒で歯順が崩れました。表示はその組の最大力の瞬間です。':ok?'静止から '+fix(s.angle,1)+'° 進み、両爪が交互に歯を受けました。'+(s.windowT?'直近3周期の平均は '+fix(s.windowT,5)+' 秒です。':''):s.state==='途中停止'?'錘が床に着いた後に減速し、終盤で両軸がほぼ静止しました。':s.count===0?'歯と爪に力が働いていません。':s.state==='継続未確認'?'この試験時間内では、交互送りの継続を確認できませんでした。':'最初の '+s.count+' 組で受け渡しが途絶えました。')
 $('power').value=s.drive*100;$('mu').value=s.mu;$('gap').value=s.off/m.scale;controls()
 txt('feedback',(k==='custom'?'計算完了。':'記録済みの解を表示中。')+' 再計算は '+m.duration+' 秒間'+(n===5?'。':'、行程 '+short(m.travel*1000)+' mm。'))
 txt('label','CLK-H0'+n+'C　／　'+m.name)
 inspect()
 if(run.events.length)jump(s.firstWrongIndex??0);else at(s.bad?s.time:0)
}
function stopJob(){
 if(worker)worker.terminate();worker=null
 for(let id of ['power','mu','gap'])$(id).disabled=false
 txt('calc','静止状態から再計算')
}
function select(k){
 stopJob();pause();apply(item.runs[k],k)
}
buttons('cases',b=>b.onclick=()=>select(b.dataset.c))
for(let id of ['power','mu','gap'])$(id).oninput=()=>controls(true)
$('calc').onclick=()=>{
 if(worker){stopJob();txt('feedback','計算を中止しました。前の試験を表示中です。');return}
 pause()
 const opt={drive:+$('power').value/100,mu:+$('mu').value,off:+$('gap').value*m.scale}
 const fail=()=>{stopJob();txt('feedback','計算を実行できません。ページを再読み込みしてからお試しください。')}
 try{
  worker=new Worker('worker.js')
  worker.onerror=fail
  worker.onmessage=e=>{if(e.data.result){stopJob();apply(e.data.result,'custom')}else txt('feedback','接触を計算中　'+Math.floor(e.data.x*100)+'%')}
  worker.postMessage({d:item.d,m:item.m,opt})
  for(let id of ['power','mu','gap'])$(id).disabled=true
  txt('calc','計算を中止');txt('feedback','接触を計算中　0%')
 }catch{fail()}
}
function drawing(i){sheet=i;active('sheets','sheet',i);let d=item.cad[i];$('sheet').replaceChildren(AltCAD.sheetSVG(d,d.items))}
buttons('sheets',b=>b.onclick=()=>drawing(+b.dataset.sheet))
const BOOK={}
let loading=0
async function chapter(i,push=false){
 const ticket=++loading
 pause();stopJob()
 const msg=$('loadMsg'),code='h0'+i
 msg.hidden=false
 msg.textContent='H0'+i+' の実験データを読み込んでいます…'
 $('experiment').hidden=true
 try{
  if(!BOOK[i]){
   const [data,more]=await Promise.all(['','-extended'].map(async part=>{
    const response=await fetch(code+part+'.json')
    if(!response.ok)throw Error('記録の読み込みに失敗しました')
    return response.json()
   }))
   Object.assign(data.runs,more)
   BOOK[i]=data
  }
  if(ticket!==loading)return
  if(push&&i!==fromURL())history.pushState(null,'','?clock='+i)
  for(const [id,page] of [['original','original.html'],['rigid',''],['fem','fem.html']])$(id).href='../'+code+'/'+page
  msg.hidden=true
  $('experiment').hidden=false
  show(i)
  document.title='CLK-H0'+i+'C｜'+m.name+'｜時計の歴史'
 }catch(error){
  if(ticket!==loading)return
  $('experiment').hidden=true
  msg.hidden=false
  msg.textContent='H0'+i+' の実験を開けませんでした。'
  const retry=document.createElement('button')
  retry.textContent='再試行'
  retry.onclick=()=>chapter(i,push)
  msg.append(retry)
  console.error(error)
 }
}
function fromURL(){
 const i=Number(new URLSearchParams(location.search).get('clock'))
 return [3,4,5].includes(i)?i:3
}
addEventListener('popstate',()=>{if(n!==fromURL()||!run)chapter(fromURL())})
function show(i){
 pause();stopJob();n=i;item=BOOK[n];run=null;active('chapters','n',n)
 txt('limit',n===5?'巻きほどけ':'短い行程');txt('driveName',n===5?'主ぜんまいの初期巻き角':'駆動錘の質量')
 assemble();setView(0);drawing(sheet);select('base')
}
buttons('chapters',b=>b.onclick=()=>chapter(+b.dataset.n,true))
function download(ext,data,type='application/json'){
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([type==='application/json'?JSON.stringify(data,null,2):data],{type}));a.download='CLK-H0'+n+'C'+ext;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
function csv(ext,arr,def){const keys=arr.length?Object.keys(arr[0]).filter(k=>!Array.isArray(arr[0][k])):def;download(ext,'\uFEFF'+[keys.join(','),...arr.map(e=>keys.map(k=>e[k]).join(','))].join('\r\n'),'text/csv')}
$('cad1').onclick=()=>download('-01.cad.json',item.cad[0]);$('cad2').onclick=()=>download('-02.cad.json',item.cad[1])
$('solid').onclick=()=>download('.3d.json',item.d);$('glb').onclick=()=>download('.glb',AltSolid.glb(pre.rows),'model/gltf-binary')
$('result').onclick=()=>download('-'+kind+'.json',{model:m,...run})
$('csv').onclick=()=>csv('-contacts.csv',run.events,['t','tooth','side','maxN','impulse'])
$('trace').onclick=()=>csv('-motion.csv',run.frames)
new ResizeObserver(()=>{if(!$('experiment').hidden)draw()}).observe(surface)
if(matchMedia('(pointer:coarse)').matches)txt('hint','指でドラッグして回転');chapter(fromURL())
})()
