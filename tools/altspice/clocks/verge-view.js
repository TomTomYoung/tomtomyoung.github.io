const $=id=>document.getElementById(id),T=THREE,C=$('view'),scene=new T.Scene(),root=new T.Group(),cam=new T.OrthographicCamera()
let renderer
try{renderer=new T.WebGLRenderer({canvas:C,alpha:true,antialias:true,preserveDrawingBuffer:true});renderer.setPixelRatio(Math.min(2,devicePixelRatio))}catch{$('fail').hidden=false}
scene.add(root,new T.HemisphereLight(0xffffff,0xe4d5c6,1.53))
for(let v of [[5,6,7,2],[-2,1,3,1.55],[2,3,-1,2]]){let l=new T.DirectionalLight(0xffffff,v[3]);l.position.set(...v.slice(0,3));scene.add(l)}
let run,objs=[],caseNo=0,mode=0,model,fr,playing=false,index=0,last,zoom=1,yaw=.47,pitch=.23,drag
const B=data.m,S=B.scale,marker=new T.Mesh(new T.SphereGeometry(.84*S,16,12),new T.MeshBasicMaterial({color:0xfff35b,depthTest:false}))
marker.renderOrder=11
root.rotation.x=B.n===3?0:Pi/2
function loadScene(i){
 pause()
 let c=data.results[i];caseNo=i;model=c.old?data.old:B
 for(let z of objs){z.obj.geometry.dispose();z.obj.material.dispose()}
 root.clear();root.add(marker)
 let rows=AltSolid.build(c.old?oldDesign:design)
 objs=rows.map(({p,g})=>{
  let gear=model.teeth.includes(p.id)||p.drive==='gear'
  let lever=['lever','mass0','mass1'].includes(p.drive)
  const group=new T.Group(),pivot=lever?[0,0,model.H]:[0,0,0]
  let obj=new T.Mesh(g.clone().translate(...pivot.map(v=>-v)),new T.MeshStandardMaterial({color:p.finish.color,metalness:.27,roughness:.38,side:T.DoubleSide}))
  group.add(obj);root.add(group)
  return {p,group,obj,lever,gear,base:p.drive==='spring'?obj.geometry.attributes.position.array.slice():null}
 })
 run=compute(rows,model,c.opt,1,true)
 let s=run.summary,ok=c.runs[0].ok
 $('caseout').textContent=(ok?'交互送り成立':'連続送り不成立')+'　／　'+s.t+' 秒で '+s.angle.toFixed(2)+'° 進行'
 $('caseout').style.color=ok?'#09655d':'#ac4524'
 $('params').textContent='μ '+(c.opt.mu??model.mu).toFixed(2)+'　駆動 '+Number(((c.opt.T??model.T)*(B.n===5?1e6:1e3)).toFixed(4))+(B.n===5?' μN·m':' mN·m')+'　軸移動 +'+(c.opt.off||0)+' mm'
 $('stats').textContent=(c.old?'同じ2歯に挟まれます。再衝突の数は刻みで変わります。':('接触の組合せ '+s.count+' 回　／　推定周期 '+(ok?s.period.toFixed(4)+' 秒':'測定不可')))+'　最大逆転 '+s.recoil.toFixed(2)+'°'
 $('scrub').max=run.frames.length-1
 document.querySelectorAll('#cases button').forEach((el,j)=>el.ariaPressed=i===j)
 focusView(mode);seek(run.events.length?atTime(run.events[Math.min(1,run.events.length-1)].t):0)
}
function atTime(t){
 let a=run.frames,l=0,r=a.length-1
 while(l<r){let k=(l+r)>>1;if(a[k].t<t)l=k+1;else r=k}
 return l
}
function focusView(m){
 mode=m;zoom=1;yaw=m?0:.53;pitch=m?(B.n===3?1.565:0):.31
 document.querySelectorAll('#modes button').forEach((el,i)=>el.ariaPressed=m===i)
 if(fr)render()
}
function render(){
 if(!renderer||!fr)return
 const f=fr,off=data.results[caseNo].opt.off||0,ratio=C.clientWidth/C.clientHeight
 const size=mode?Math.max(61,46*ratio):B.n===3?Math.max(620,490*ratio):B.n===4?Math.max(480,410*ratio):Math.max(35,30*ratio)
 const width=size*(mode?S:1)/zoom,tgt=(mode?new T.Vector3(0,mode===1?83:-83,3).multiplyScalar(S).applyEuler(root.rotation):new T.Vector3(0,B.n===4?-119:0,B.n===5?3:0))
 cam.left=-width/2;cam.right=width/2;cam.top=width/(2*ratio);cam.bottom=-cam.top;cam.near=.01;cam.far=5000
 cam.position.set(Math.sin(yaw)*Math.cos(pitch),Math.sin(pitch),Math.cos(yaw)*Math.cos(pitch)).multiplyScalar(1100).add(tgt)
 cam.lookAt(tgt);cam.updateProjectionMatrix()
 for(let {group:g,obj,p,lever,gear,base}of objs){
  g.visible=!mode||(model.teeth.includes(p.id)&&p.y!==undefined)||p.id===model.pals[mode-1]||p.id===26||p.id===1
  if(lever){g.rotation.y=-f.q;g.position.z=model.H+off}
  if(gear)g.rotation.z=-f.b
  if(p.drive==='drop')g.position.y=-21*f.b
  if(p.drive==='string')g.scale.y=1+21*f.b/40
  if(base){
   let a=obj.geometry.attributes.position
   for(let j=0;j<base.length;j+=3){let x=base[j],z=base[j+2]-model.H,t=f.q*Math.min(1,Math.max(0,(6.7-Math.hypot(x,z))/5.6));a.setXYZ(j/3,x*Math.cos(t)-z*Math.sin(t),base[j+1],model.H+z*Math.cos(t)+x*Math.sin(t)+off)}
   a.needsUpdate=true
  }
  obj.material.emissive.set(p.id===f.tooth?0x9f4300:p.id===f.pallet?0x7e3b11:0)
 }
 marker.visible=!!f.p&&(!mode||f.side===(mode===1?1:-1));if(f.p)marker.position.set(...f.p)
 renderer.render(scene,cam)
}
function seek(i){
 index=Math.max(0,Math.min(i,run.frames.length-1));fr=run.frames[index]
 let f=fr
 $('time').textContent=f.t.toFixed(5)+' s'
 $('phase').textContent=f.side?'冠歯 '+(f.tooth-10)+' × 爪 '+(f.side===1?'A':'B'):'接触なし'
 $('angle').textContent=(f.b/rad).toFixed(2)+'°'
 $('swing').textContent=(f.q/rad).toFixed(2)+'°'
 $('scrub').value=index
 render();plot()
}
function plot(){
 const el=$('plot'),w=el.clientWidth,h=el.clientHeight,c=el.getContext('2d')
 el.width=w*2;el.height=h*2;c.scale(2,2)
 const X=t=>10+(w-20)*t/model.duration,Y=x=>h/2-x*(h-38)/(2*Math.max(.1,run.summary.hi*rad,-run.summary.lo*rad))
 c.strokeStyle='#c9d7d6';c.beginPath();c.moveTo(10,h/2);c.lineTo(w-10,h/2);c.stroke()
 c.strokeStyle='#12736e';c.lineWidth=1.7;c.beginPath()
 for(let f of run.frames)c.lineTo(X(f.t),Y(f.q))
 c.stroke()
 for(let e of run.events){c.beginPath();c.arc(X(e.t),Y(e.q),3,0,2*Pi);c.fillStyle=e.side>0?'#ec6432':'#008681';c.fill()}
 c.strokeStyle='#b85934';c.beginPath();c.moveTo(X(fr.t),0);c.lineTo(X(fr.t),h-15);c.stroke()
 c.fillStyle='#51677c';c.fillText('0 s',7,h-1);c.fillText(model.duration+' s',w-40,h-1)
}
function pause(){playing=false;cancelAnimationFrame(last);$('play').textContent='▶ 再生'}
function play(){
 if(playing)return pause()
 if(index===run.frames.length-1)seek(0)
 playing=true;$('play').textContent='Ⅱ 停止'
 let t=performance.now(),t0=fr.t
 function loop(now){
  let time=t0+(now-t)*model.duration/18000
  seek(atTime(time));if(time<model.duration)last=requestAnimationFrame(loop);else pause()
 }
 last=requestAnimationFrame(loop)
}
function jump(dir){
 pause()
 let a=run.events.filter(e=>dir*(e.t-fr.t)>1e-8),e=dir>0?a[0]:a.at(-1)
 if(!e)e=dir>0?run.events[0]:run.events.at(-1)
 if(e){seek(atTime(e.t));focusView(e.side>0?1:2)}
}
$('cases').replaceChildren(...data.results.map(({label},i)=>{let b=document.createElement('button');b.textContent=label;b.onclick=()=>loadScene(i);return b}))
$('play').onclick=play;$('prev').onclick=()=>jump(-1);$('next').onclick=()=>jump(1)
$('scrub').oninput=e=>{pause();seek(+e.target.value)}
$('plot').onclick=e=>{pause();seek(atTime((e.offsetX-10)/($('plot').clientWidth-20)*model.duration))}
$('plus').onclick=()=>{zoom=Math.min(8,zoom*1.3);render()}
$('minus').onclick=()=>{zoom=Math.max(.45,zoom/1.3);render()}
C.onpointerdown=e=>{drag=[e.clientX,e.clientY];C.setPointerCapture(e.pointerId)}
C.onpointermove=e=>{if(!drag)return;yaw-=(e.clientX-drag[0])*.01;pitch=Math.max(-1.57,Math.min(1.57,pitch+(e.clientY-drag[1])*.01));drag=[e.clientX,e.clientY];render()}
C.onlostpointercapture=()=>drag=null
document.querySelectorAll('#modes button').forEach((b,i)=>b.onclick=()=>focusView(i))
function download(fn,lines){
 let a=document.createElement('a');a.download=fn;a.href=URL.createObjectURL(new Blob(['\ufeff'+lines.map(r=>r.join(',')).join('\n')],{type:'text/csv'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500)
}
$('csv').onclick=()=>download(B.id+'-'+caseNo+'.csv',[['s','wheel_rad','verge_rad','wheel_rad_s','verge_rad_s','tooth_ID','pallet_ID','drive_J','energy_J','loss_J'],...run.frames.map(f=>[f.t,f.b,f.q,f.w,f.v,f.tooth,f.pallet,f.work,f.E,f.loss])])
$('impact').onclick=()=>download(B.id+'-hits-'+caseNo+'.csv',[['s','tooth_ID','pallet_ID','x_mm','y_mm','z_mm','sum_normal_Ns','wheel_rad','verge_rad'],...run.events.map(e=>[e.t,e.tooth,e.pallet,...e.p,e.j,e.b,e.q])])
new ResizeObserver(()=>{if(renderer)renderer.setSize(C.clientWidth,C.clientHeight,false);if(fr){render();plot()}}).observe($('stage'))
loadScene(0)
