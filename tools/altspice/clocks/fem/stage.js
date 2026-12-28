// Render the finest finite-element fields. Colors are per boundary tetrahedron, not interpolated.
'use strict';
const el=s=>document.getElementById(s);
const names={catch:'受け直後',inner:'内周側の滑り',center:'中立位置付近',high:'高荷重時',impact:'衝突の参考計算'};
const fmt=(v,d=4)=>Number(v.toPrecision(d)).toString();
let scene,cam,renderer,group,model,results,code='high',frameId=0,light,stressMin,stressMax;
let az=.24,elv=.16,diameter=3.8,down=null,target,points;
const views=['tooth','pallet'];
const rgb=['#1e477c','#1776a5','#11a5aa','#8aca88','#fee68a','#fc963e','#df442d','#9f163a'];
let palette;
const choices=()=>[...document.querySelectorAll('[data-case]')];
function showNumbers(){
 const list=results[code],v=list.at(-1),prev=list.at(-2),c=model.cases[code==='impact'?'catch':code];
 const ratio=(a,b)=>fmt(100*(a/b-1),3)+'%';
 const what=code==='impact'?'弾性圧縮の参考値':names[code]+'の定常運転荷重';
 el('label').textContent=what;
 el('facts').innerHTML=[['法線反力',fmt(v.F,5)+' N'],['歯の周辺応力',fmt(v.tooth.rms)+' MPa'],['爪の周辺応力',fmt(v.pallet.rms)+' MPa'],['接触節点',v.active+' 点']].map(([l,a])=>'<div><small>'+l+'</small><b>'+a+'</b></div>').join('');
 el('pose').textContent=code==='impact'?'受けの直前の法線接近速度 '+fmt(model.impact.closing)+' m/s、等価質量 '+fmt(model.impact.eff*1000)+' g。正面衝突のエネルギー '+fmt(model.impact.energyNmm)+' mJ をすべて弾性ひずみに移した参考状態です。':
  '直前に反対の爪が離れてから '+fmt(c.t,5)+' 秒。爪軸角 '+fmt(c.q*180/Math.PI)+'°、歯車角 '+fmt(c.b*180/Math.PI)+'°（対象歯の基準）。摩擦係数 '+model.mu.toFixed(2)+'。';
 el('dens').textContent='最細分割で '+(v.tooth.nodes+v.pallet.nodes).toLocaleString('ja')+' 節点、'+(v.tooth.elements+v.pallet.elements).toLocaleString('ja')+' 四面体。半径 '+fmt(1.5*model.scale)+' mm 内の要素を使います。';
 el('cases').innerHTML=list.map((s,i)=>'<tr><td>'+fmt(1000*s.h)+'</td><td>'+(s.tooth.elements+s.pallet.elements)+'</td><td>'+fmt(s.F,5)+'</td><td>'+s.active+'</td><td>'+fmt(s.tooth.rms)+'</td><td>'+fmt(s.pallet.rms)+'</td><td>'+fmt(s.pMax)+'</td></tr>').join('');
 el('msg').textContent='最後の細分化で、歯の周辺応力は '+ratio(v.tooth.rms,prev.tooth.rms)+'、爪は '+ratio(v.pallet.rms,prev.pallet.rms)+'、最大節点面圧は '+ratio(v.pMax,prev.pMax)+' 変化しました。';
 el('local').textContent='最細分割の最大節点面圧 '+fmt(v.pMax)+' MPa。要素の最大ミーゼス応力は歯 '+fmt(v.tooth.vm)+' MPa、爪 '+fmt(v.pallet.vm)+' MPa。対応する最大相当弾性ひずみは歯 '+fmt(v.tooth.eqStrain*100,3)+'%、爪 '+fmt(v.pallet.eqStrain*100,3)+'% です。';
 el('balance').textContent='法線方向の相対接近量 '+fmt(1000*v.delta)+' µm。接触節点での法線すきまの最大残差は '+v.compErr.toExponential(2)+' mm。支点反力と外力の不釣り合いは荷重比で '+Math.max(v.tooth.balance,v.pallet.balance).toExponential(2)+'。';
 el('loadRows').innerHTML=Object.entries(results).map(([name,rows])=>{
   let v=rows.at(-1);
   return '<tr><th>'+names[name]+'</th><td>'+fmt(v.F,5)+'</td><td>'+fmt(v.tooth.rms)+'</td><td>'+fmt(v.pallet.rms)+'</td><td>'+fmt(v.delta*1000)+'</td></tr>';
 }).join('');
}
function color(val){
 const v=Math.min(1,Math.max(0,(Math.log10(Math.max(1e-18,val))-stressMin)/(stressMax-stressMin)))*(rgb.length-1);
 const i=Math.min(rgb.length-2,Math.floor(v));
 return palette[i].clone().lerp(palette[i+1],v-i);
}
function parse(buf){
 let offset=0;
 const next=(Type,len=1)=>{let out=new Type(buf,offset,len);offset+=Type.BYTES_PER_ELEMENT*len;return out};
 const out=[];
 for(const key of views){
   const [n,m]=next(Uint32Array,2),nodes=next(Float32Array,3*n),idx=next(Uint16Array,3*m);
   if(offset%4)offset+=2;
   const values=next(Float32Array,m);
   out.push({key,nodes,idx,values});
 }
 const count=next(Uint32Array)[0],contact=next(Float32Array,count*5);
 if(offset!==buf.byteLength)throw Error('面データの形式が一致しません');
 return {out,contact};
}
function clearGroup(){
 for(const obj of group.children){obj.geometry.dispose();obj.material.dispose()}
 group.clear();
}
function assemble(data){
 clearGroup();
 const v=results[code].at(-1);
 stressMax=Math.ceil(Math.log10(Math.max(v.tooth.rms,v.pallet.rms)))+2;
 stressMin=stressMax-6;
 el('scale').innerHTML=Array.from({length:7},(_,i)=>'<span>10<sup>'+(stressMin+i)+'</sup></span>').join('');
 const box=new THREE.Box3();
 for(const {key,nodes,idx,values} of data.out){
   const pos=new Float32Array(idx.length*3),col=pos.slice();
   for(let i=0;i<idx.length;i++){
     const j=idx[i]*3;
     pos.set([nodes[j],nodes[j+2],-nodes[j+1]],3*i);
     if(i%3===0)color(values[i/3]).toArray(col,i*3);else col.set(col.subarray((i-1)*3,i*3),i*3);
   }
   const g=new THREE.BufferGeometry();
   g.setAttribute('position',new THREE.BufferAttribute(pos,3));g.setAttribute('color',new THREE.BufferAttribute(col,3));
   g.computeBoundingBox();box.union(g.boundingBox);
   const surface=new THREE.Mesh(g,new THREE.MeshBasicMaterial({vertexColors:true,side:THREE.DoubleSide,polygonOffset:true,polygonOffsetFactor:1,polygonOffsetUnits:1}));
   surface.name=key;surface.userData.values=values;group.add(surface);
   const edges=new THREE.LineSegments(new THREE.WireframeGeometry(g),new THREE.LineBasicMaterial({color:0xa9eaf4,transparent:true,opacity:.26}));
   edges.name=key+'wire';group.add(edges);
 }
 const dots=[],s=data.contact;
 for(let i=0;i<s.length;i+=5)dots.push(s[i],s[i+2],-s[i+1]);
 points=new THREE.Points(new THREE.BufferGeometry().setAttribute('position',new THREE.Float32BufferAttribute(dots,3)),new THREE.PointsMaterial({color:0xffffff,size:6,sizeAttenuation:false,depthTest:false}));
 points.renderOrder=10;points.name='points';group.add(points);
 group.userData.center=box.getCenter(new THREE.Vector3());group.userData.size=box.getSize(new THREE.Vector3()).length();
 el('nodal').innerHTML=Array.from({length:s.length/5},(_,i)=>'<tr>'+Array.from(s.slice(i*5,i*5+5)).map(a=>'<td>'+fmt(a,5)+'</td>').join('')+'</tr>').join('');
 place('focus');
}
function place(mode){
 az=(code==='inner'?0:Math.PI)+(mode==='full'?.36:.16);elv=mode==='full'?-.26:-.075;
 target=mode==='full'?group.userData.center:new THREE.Vector3();
 diameter=mode==='full'?group.userData.size:mode==='detail'?.24*model.scale:3.8*model.scale;
 draw();
}
function draw(){
 if(!renderer||!target)return;
 const stage=el('plot'),W=stage.clientWidth,H=stage.clientHeight;
 renderer.setSize(W,H,false);
 const unit=diameter/(2*Math.min(W,H));
 cam.left=-unit*W;cam.right=unit*W;cam.bottom=-unit*H;cam.top=unit*H;cam.updateProjectionMatrix();
 cam.position.set(Math.sin(az)*Math.cos(elv),Math.sin(elv),Math.cos(az)*Math.cos(elv)).multiplyScalar(75).add(target);
 cam.lookAt(target);
 for(let obj of group.children)obj.visible=obj===points?el('marks').checked:el(views.find(k=>obj.name.startsWith(k))).checked&&(!obj.name.endsWith('wire')||el('wire').checked);
 renderer.render(scene,cam);
}
function zoom(factor){
 diameter=Math.min(group.userData.size*2,Math.max(.02*model.scale,diameter*factor));draw();
}
function init(){
 const e=el('plot');
 palette=rgb.map(k=>new THREE.Color(k));
 scene=new THREE.Scene();group=new THREE.Group();scene.add(group);cam=new THREE.OrthographicCamera(-1,1,1,-1,.01,170);
 renderer=new THREE.WebGLRenderer({antialias:true,alpha:true});renderer.setPixelRatio(Math.min(2,devicePixelRatio));
 e.appendChild(renderer.domElement);
 e.onpointerdown=a=>{e.setPointerCapture(a.pointerId);down=[a.clientX,a.clientY,az,elv]};
 e.onpointermove=a=>{
  if(down){az=down[2]-(a.clientX-down[0])*.009;elv=Math.max(-1.55,Math.min(1.55,down[3]+(a.clientY-down[1])*.009));draw()}
 };
 e.onpointerup=a=>{
   if(down&&Math.hypot(a.clientX-down[0],a.clientY-down[1])<6){
    const r=e.getBoundingClientRect(),ray=new THREE.Raycaster();
    ray.setFromCamera({x:2*(a.clientX-r.left)/r.width-1,y:1-2*(a.clientY-r.top)/r.height},cam);
    const hit=ray.intersectObjects(group.children.filter(o=>o.visible&&o.isMesh))[0];
    el('pick').textContent=hit?(hit.object.name==='tooth'?'冠歯':'爪 A')+'　ミーゼス応力 '+fmt(hit.object.userData.values[hit.faceIndex],5)+' MPa':'表面を選ぶと要素の応力を表示します。';
   }
   down=null;
 };
 e.onpointercancel=()=>down=null;
 e.onwheel=a=>{a.preventDefault();zoom(Math.exp(a.deltaY*.001))};
 for(const k of [...views,'wire','marks'])el(k).onchange=draw;
 for(const k of ['full','focus','detail'])el(k).onclick=()=>place(k);
 el('less').onclick=()=>zoom(1.6);el('more').onclick=()=>zoom(1/1.6);
 new ResizeObserver(draw).observe(e);
}
async function change(which){
 const job=++frameId;
 code=which;
 for(const b of choices())b.setAttribute('aria-pressed',b.dataset.case===code);
 showNumbers();
 el('pick').textContent='読み込み中…';
 if(renderer){clearGroup();target=null;renderer.clear()}
 try{
  const res=await fetch('fem-'+code+'.bin');
  if(!res.ok)throw Error('データを取得できません');
  const data=parse(await res.arrayBuffer());
  if(job!==frameId)return;
  if(!renderer)init();
  assemble(data);el('pick').textContent='ドラッグで回転。表面を選ぶと要素の応力を表示します。';
 }catch(e){
   if(job===frameId)el('pick').textContent='立体を表示できません。下の表とCSVで数値を確認できます。'+e.message;
 }
}
(async()=>{
 [model,results]=await Promise.all(['loads.json','fem-results.json'].map(k=>fetch(k).then(r=>r.json())));
 for(let b of choices())b.onclick=()=>change(b.dataset.case);
 await change(code);
})().catch(e=>el('label').textContent='読み込み失敗　'+e.message);
