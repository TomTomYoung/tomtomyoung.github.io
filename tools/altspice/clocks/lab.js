'use strict'
const $=x=>document.getElementById(x), T=THREE, can=$('view'),ctx=$('plot').getContext('2d'),TAU=2*Math.PI
let series,params,cur=0,iter=0,running=false,stamp,style=[2,7].includes(meta.n)?'cut':'all',zoom=1,yaw=meta.ang[0],pitch=meta.ang[1],drag,channel=config.plot||0,focus=false
const rows=AltSolid.build(assembly),root=new T.Group(),scene=new T.Scene(),camera=new T.OrthographicCamera(-1,1,1,-1,.01,1200)
let renderer
try{renderer=new T.WebGLRenderer({canvas:can,antialias:true,alpha:true,preserveDrawingBuffer:true});renderer.setPixelRatio(Math.min(devicePixelRatio,2));renderer.localClippingEnabled=true}catch(e){$('fail').hidden=false;can.hidden=true}
scene.add(root,new T.HemisphereLight(0xffffff,0xecdfdd,1.58))

for(let [x,y,z,f]of [[-5,8,5,2.15],[.3,-.55,.55,.77],[1,1,-1,2.5]]){const l=new T.DirectionalLight(0xffffff,f);l.position.set(x,y,z);scene.add(l)}
const clipper=new T.Plane(new T.Vector3(0,0,-1),-.0001)
const meshes=rows.map(({p,g},i)=>{
 const mat=new T.MeshStandardMaterial({color:p.finish.color,roughness:.4,metalness:.23,side:T.DoubleSide})
 const group=new T.Group(),mesh=new T.Mesh(g.clone().translate(...p.pivot.map(t=>-t)),mat)
 group.add(mesh);root.add(group);return {group,mesh,mat,p,home:mesh.geometry.attributes.position.array.slice()}
})
const extras=typeof setup==='function'?setup():{}
function render(){
 if(!renderer)return
 const w=can.clientWidth,h=can.clientHeight,ratio=w/h
 if(!w||!h)return
 const [x,y,z,W,H]=focus?meta.close:meta.cam
 const span=Math.max(W,H*ratio)/zoom*(style==='parts'?1.28:1)
 camera.left=-span/2;camera.right=span/2;camera.top=span/ratio/2;camera.bottom=-camera.top
 let dist=meta.cam[3]*3.5;camera.far=dist*3;camera.near=.0001*dist;camera.updateProjectionMatrix()
 camera.position.set(x+dist*Math.sin(yaw)*Math.cos(pitch),y+dist*Math.sin(pitch),z+dist*Math.cos(yaw)*Math.cos(pitch));camera.lookAt(x,y,z)
 const f=series[cur],poses=pose(f,params)
 for(let i=0;i<meshes.length;i++){
  const {group,mesh,mat,p,home}=meshes[i], q=poses[p.drive]||{}
  group.position.set(...p.pivot);group.rotation.set(...(q.r||[0,0,0]));group.scale.set(...(q.s||[1,1,1]))
  if(q.d)group.position.add(new T.Vector3(...q.d))
  if(style==='parts'){
   group.position.x+=(p.x-x)*.24;group.position.y+=(p.y-y)*.22;group.position.z+=((p.tier??(i%4-1.5))*.08*H)
  }
  group.visible=(style!=='inside'||!p.shell)&&q.show!==false
  const section=style==='cut'&&p.shell
  if(!!mat.clippingPlanes!==section){mat.clippingPlanes=section?[clipper]:null;mat.needsUpdate=true}
  if(q.color)mat.color.set(q.color)
  if(q.warp)q.warp(mesh.geometry,home)
 }
 if(extras.update)extras.update(f,params)
 renderer.render(scene,camera)
}
function resize(){if(renderer)renderer.setSize(can.clientWidth,can.clientHeight,false);render();graph()}
function graph(){
 let c=ctx.canvas,w=c.clientWidth,h=c.clientHeight,dpr=Math.min(devicePixelRatio,2)
 c.width=w*dpr;c.height=h*dpr;ctx.scale(dpr,dpr)
 const a=series.map(f=>f.c[channel]),m=Math.max(...a,0),l=Math.min(...a,0),R=m-l||1,W=w-68,x=t=>50+t/config.duration*W,y=v=>h-23-(h-38)*(v-l)/R
 ctx.font='11px system-ui';ctx.textAlign='right'
 for(let n=0;n<=2;n++){let v=l+R*n/2;ctx.strokeStyle='#d6dfdc';ctx.beginPath();ctx.moveTo(50,y(v));ctx.lineTo(w-14,y(v));ctx.stroke();ctx.fillStyle='#526570';ctx.fillText((Math.abs(v)>=1e4?v.toExponential(1):Number(v.toPrecision(3)))+'',45,y(v)+4)}
 ctx.textAlign='center'
 for(let k=0;k<=4;k++)ctx.fillText(+(config.duration*k/4+(config.origin||0)).toFixed(3),x(config.duration*k/4),h-7)
 ctx.beginPath();series.forEach((f,i)=>ctx.lineTo(x(f.t),y(a[i])));ctx.lineWidth=2;ctx.strokeStyle='#007d76';ctx.stroke()
 let f=series[cur];ctx.beginPath();ctx.moveTo(x(f.t),10);ctx.lineTo(x(f.t),h-22);ctx.strokeStyle='#c85433';ctx.lineWidth=1;ctx.stroke()
 ctx.fillStyle='#c85433';ctx.beginPath();ctx.arc(x(f.t),y(a[cur]),4,0,TAU);ctx.fill()
}
function seek(t){
 cur=clip(Math.round((series.length-1)*t/config.duration),0,series.length-1)
 let f=series[cur]
 $('time').textContent=(f.t+(config.origin||0)).toFixed(config.unit==='h'?2:3)+' '+config.unit;$('scrub').value=f.t;$('phase').textContent=f.label
 f.c.forEach((v,i)=>$('v'+i).textContent=v.toFixed(config.metrics[i][2]))
 render();graph()
}
function pause(){running=false;cancelAnimationFrame(iter);$('play').textContent='▶ 再生'}
function step(t){
 if(!running)return
 if(!stamp)stamp=t
 const target=(t-stamp)/10400*config.duration
 seek(target);if(target>=config.duration)pause();else iter=requestAnimationFrame(step)
}
$('play').onclick=()=>{if(running)return pause();if(cur>=series.length-1)seek(0);running=true;stamp=performance.now()-series[cur].t/config.duration*10400;$('play').textContent='Ⅱ 停止';iter=requestAnimationFrame(step)}
function jump(t){pause();seek(t)}
$('scrub').max=config.duration;$('scrub').oninput=e=>jump(+e.target.value)
function button(where,name,fn){let b=document.createElement('button');b.textContent=name;b.onclick=fn;$(where).append(b);return b}
config.events.forEach(([t,n])=>button('marks',n,()=>jump(t)))
for(let [s,n] of [['all','組立'],['inside','機構のみ'],['parts','分解'],...([2,7].includes(meta.n)?[[ 'cut','断面']]:[])])button('modes',n,()=>{style=s;resetView()}).dataset.style=s
function resetView(){yaw=meta.ang[0];pitch=meta.ang[1];zoom=1;$('lens').textContent=focus?'全体を見る':'部分拡大';document.querySelectorAll('[data-style]').forEach(e=>e.ariaPressed=e.dataset.style===style);render()}
$('lens').onclick=()=>{focus=!focus;resetView()};$('plus').onclick=()=>{zoom=clip(zoom*1.3,.36,6);render()};$('minus').onclick=()=>{zoom=clip(zoom/1.3,.36,6);render()}
can.onpointerdown=e=>{drag=[e.clientX,e.clientY];can.setPointerCapture(e.pointerId)}
can.onpointermove=e=>{if(!drag)return;yaw-=(e.clientX-drag[0])*.011;pitch=clip(pitch+(e.clientY-drag[1])*.01,-1.52,1.52);drag=[e.clientX,e.clientY];render()}
can.onlostpointercapture=()=>drag=null
can.onwheel=e=>{e.preventDefault();zoom=clip(zoom*Math.exp(-e.deltaY*.001),.36,6);render()}
$('plot').onclick=e=>jump(clip((e.offsetX-50)/($('plot').clientWidth-68))*config.duration)
config.metrics.forEach(([n,u],i)=>{
 let b=button('values','',()=>{channel=i;showChannel();graph()});b.innerHTML='<span>'+n+'</span><b id="v'+i+'"></b> <small>'+u+'</small>'
})
function showChannel(){Array.from($('values').children).forEach((b,i)=>b.ariaPressed=i===channel);$('ylab').textContent=config.metrics[channel][0]+'  /  '+config.metrics[channel][1]}
config.controls.forEach(([n,u,min,max,s,v],i)=>{
 const label=document.createElement('label');label.innerHTML=n+'<output id="out'+i+'"></output><input type="range" min="'+min+'" max="'+max+'" step="'+s+'" value="'+v+'" id="arg'+i+'">'
 $('controls').append(label);$('arg'+i).oninput=()=>sim(config.controls.map((_,i)=>+$('arg'+i).value),series[cur].t)
})
function sim(p,t=config.select){
 params=p;series=solve(p)
 p.forEach((v,i)=>{$('arg'+i).value=v;$('out'+i).textContent=v+' '+config.controls[i][1]})
 Array.from($('cases').children).forEach((b,i)=>b.ariaPressed=p.join()===config.cases[i][1].join())
 $('result').textContent=report(series);jump(t)
}
config.cases.forEach(([n,p])=>button('cases',n,()=>sim(p)))
$('csv').onclick=()=>{
 const a=document.createElement('a'),u=URL.createObjectURL(new Blob(['\ufeff',csv(series)],{type:'text/csv;charset=utf-8'}))
 a.href=u;a.download=meta.id+'_'+params.join('_')+'.csv';a.click();setTimeout(()=>URL.revokeObjectURL(u),1400)
}
showChannel();sim(config.cases[0][1]);resetView();resize()
new ResizeObserver(resize).observe($('stage'))
$('glb').onclick=()=>{const link=document.createElement('a'),u=URL.createObjectURL(new Blob([AltSolid.glb(rows)],{type:'model/gltf-binary'}));link.href=u;link.download=meta.id+'.glb';link.click();setTimeout(()=>URL.revokeObjectURL(u),1000)}
$('explain').textContent=config.comparison
$('verify').textContent='基準条件　'+report(solve(config.cases[0][1]))+'。時間刻み '+config.dt+' '+config.unit+' と '+config.dt/2+' '+config.unit+' の計算結果は「比較結果 JSON」に収録。'

$('xlab').textContent=(config.origin?'地方視太陽時':'経過時間')+' / '+config.unit
$('verify').textContent=(config.checkNote||'')+' 基準条件　'+report(solve(config.cases[0][1]))+'。比較値と再計算結果は「比較結果 JSON」に収録。'
$('reading').textContent=meta.note
const chapterNames=['','日時計','水時計','棒テンプ','振り子時計','ひげぜんまい','クオーツ','原子時計']
for(const n of [meta.n-1,meta.n+1]){
 if(!chapterNames[n])continue
 const a=document.createElement('a')
 a.href='../h0'+n+'/index.html'
 a.textContent=(n<meta.n?'← ':'')+'H0'+n+'　'+chapterNames[n]+(n>meta.n?' →':'')
 document.querySelector('.entry')[n<meta.n?'prepend':'append'](a)
}
