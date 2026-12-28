'use strict';
(function(){
const $=id=>document.getElementById(id), num=(x,n=2)=>(Math.abs(x)<.5*10**(-n)?0:x).toFixed(n);
const txt=(x,y,s,at='middle',color='#244951')=>'<text x="'+x+'" y="'+y+'" text-anchor="'+at+'" fill="'+color+'">'+s+'</text>';
const arrow=(a,b,x,y,c='#ad4319')=>'<path d="M'+a+' '+b+'L'+x+' '+y+'" stroke="'+c+'" stroke-width="3"/><path d="M-11 -6L1 0L-11 6Z" transform="translate('+x+' '+y+') rotate('+(Math.atan2(y-b,x-a)*180/Math.PI)+')" fill="'+c+'"/>';
const stat=(a,b)=>'<div>'+a+'<b>'+b+'</b></div>';
const row=a=>'<tr>'+a.map(c=>'<td>'+c+'</td>').join('')+'</tr>';
const mix=(c,d,t)=>'rgb('+c.map((x,i)=>Math.round(x+(d[i]-x)*Math.max(0,Math.min(1,t)))).join(',')+')';
function shade(a,mode){
 if(mode==='sx')return mix([246,241,218],a<0?[24,94,151]:[192,58,20],Math.abs(a)/12);
 let s=a/(mode==='vm'?12:38);
 return s<=.5?mix([222,244,238],[18,145,134],s*2):mix([18,145,134],[24,42,93],s*2-1)
}
const cache=new Map();
function unit(n){if(!cache.has(n))cache.set(n,FEM.plate(n,1));return cache.get(n)}
let selected=null,model,load=20,mode='sx';
function physical(i){
 const e=model.elements[i],stress=e.stress.map(z=>z*load);
 return {sx:stress[0],vm:e.vm*load,uy:-1000*load*e.ids.reduce((s,k)=>s+model.u[2*k+1],0)/3,stress}
}
function probe(i){
 const p=$('plot');p.querySelector('.picked')?.classList.remove('picked');
 selected=i;
 if(i==null){$('probe').textContent='図の三角形を選ぶと、応力と重心の変位が分かります。';return}
 p.querySelector('[data-el="'+i+'"]').classList.add('picked');
 const v=physical(i);
 $('probe').textContent='要素 '+(i+1)+'　軸方向 '+num(v.sx)+' MPa　相当応力 '+num(v.vm)+' MPa　重心の沈み '+num(v.uy)+' µm'
}
function beam(){
 load=+$('force').value;mode=$('quantity').value;
 const n=+$('mesh').value;
 if(model?.ny!==n)selected=null;
 model=unit(n);
 const {pts,u,elements,ny,nx}=model;
 const xy=pts.map(([x,y],i)=>[57+6.75*(x+250*u[2*i]*load),174-6.75*(y+250*u[2*i+1]*load)]);
 let s='';
 for(let j=0;j<12;j++)s+='<path d="M39 '+(51+j*11)+'l18 -12" stroke="#61828a" stroke-width="2"/>';
 s+='<path d="M56 37v140" stroke="#143f46" stroke-width="5"/>';
 for(let i=0;i<elements.length;i++){
  const a=physical(i);
  s+='<polygon data-el="'+i+'" points="'+elements[i].ids.map(j=>xy[j].map(t=>num(t,3)).join(',')).join(' ')+'" fill="'+shade(a[mode],mode)+'"/>'
 }
 s+='<path d="M57 39H597V174H57" fill="none" stroke="#254349" stroke-dasharray="6 5" stroke-width="1.6" pointer-events="none"/>';
 const tip=xy[nx*(ny+1)+ny/2];
 if(load>0)for(let j=0;j<3;j++){let y=tip[1]-68+j*46;s+=arrow(620,y,620,y+16+load*.48)}
 s+=txt(58,25,'固定','start')+txt(599,25,load+' N','end','#a33915')+txt(58,265,'変形 ×250','start')+txt(597,265,'右端中央 '+num(-model.tip*load*1000)+' µm ↓','end');
 $('plot').innerHTML=s;
 const axis=mode==='sx';
 $('min').textContent=axis?'圧縮 −12 MPa':'0';$('max').textContent=axis?'引張り +12 MPa':mode==='vm'?'12 MPa':'38 µm';
 $('ramp').className=axis?'signed':'positive';
 $('forceText').textContent=$('checkLoad').textContent=load+' N';
 $('tip').textContent=num(-model.tip*load*1000)+' µm';$('peak').textContent=num(model.maxVM*load)+' MPa';$('reaction').textContent=num(model.ry*load)+' N';
 probe(selected);
 let prev=0;
 $('cases').innerHTML=[2,4,8,16].map(v=>{
  const m=unit(v),d=-m.tip*load*1000;
  const out=row(['<button data-size="'+v+'" aria-pressed="'+(v===n)+'">'+m.elements.length.toLocaleString('en-US')+'</button>',m.u.length,num(d,3),prev?num((d-prev)/prev*100,1)+'%':'—',num(m.maxVM*load,3)]);
  prev=d;return out
 }).join('');
 $('audit').innerHTML='<b>'+elements.length+' 要素の検算</b>　反力 '+num(load*model.ry,3)+' N ／ 反力モーメント '+num(model.moment*load,1)+' N·mm<br>自由な成分の最大残差 '+(model.error*load).toExponential(2)+' N ／ ひずみエネルギー '+num(model.energy*load*load,5)+' N·mm'
}
$('plot').onclick=e=>{if(e.target.hasAttribute('data-el'))probe(+e.target.dataset.el)};
$('cases').onclick=e=>{let n=e.target.dataset.size;if(n){$('mesh').value=n;beam();$('cases').querySelector('[aria-pressed="true"]').focus({preventScroll:true})}};
$('force').oninput=()=>{$('force2').value=$('force').value;beam()};
$('force2').oninput=()=>{$('force').value=$('force2').value;beam()};
$('mesh').onchange=$('quantity').onchange=beam;
$('reset').onclick=()=>{$('force').value=$('force2').value=20;$('mesh').value=8;$('quantity').value='sx';selected=null;beam()};
function save(type,rows){
 let url=URL.createObjectURL(new Blob([rows.map(a=>a.join(',')).join('\n')+'\n'],{type:'text/csv'}));
 let a=document.createElement('a');a.download='FEM-'+model.elements.length+'-'+load+'N-'+type+'.csv';a.href=url;a.click();setTimeout(()=>URL.revokeObjectURL(url),2000)
}
$('nodes').onclick=()=>save('nodes',[['node','x_mm','y_mm','ux_mm','uy_mm','Fx_N','Fy_N','Rx_N','Ry_N'],...model.pts.map((pt,i)=>[i+1,...pt,...[model.u,model.f,model.r].flatMap(a=>[a[2*i]*load,a[2*i+1]*load])])]);
$('elements').onclick=()=>save('elements',[['element','node1','node2','node3','sigmaX_MPa','sigmaY_MPa','tauXY_MPa','Mises_MPa','down_um'],...model.elements.map((e,i)=>{const a=physical(i);return [i+1,...e.ids.map(j=>j+1),...a.stress,a.vm,a.uy]})]);
let stage=2;
function bars(){
 let area=+$('area').value,P=+$('pull').value;
 const {k1,k2,K,u,stress,reaction}=FEM.bars(area,P);
 $('areaVal').textContent=area+' mm²';$('pullVal').textContent=P+' N';
 let s='<path d="M70 21v99" stroke="#123d46" stroke-width="6"/><rect x="73" y="50" width="252" height="40" fill="#84c4bc"/><rect x="325" y="'+(70-area*2)+'" width="246" height="'+(4*area)+'" fill="#f6b581"/>';
 for(let [i,x] of [73,325,571].entries())s+='<circle cx="'+x+'" cy="70" r="5" fill="#102c39"/>'+txt(x,140,'節点 '+i);
 $('bars').innerHTML=s+(P?arrow(578,70,643,70):'')+txt(643,45,P+' N','end')+txt(194,23,'左　10 mm²')+txt(439,23,'右　'+area+' mm²');
 $('barStats').innerHTML=stat('節点1',num(u[1]*1000,2)+' µm')+stat('節点2',num(u[2]*1000,2)+' µm')+stat('左右の応力',num(stress[0],1)+' / '+num(stress[1],1)+' MPa');
 const m=[[[k1,-k1,0],[-k1,k1,0],[0,0,0]],[[0,0,0],[0,k2,-k2],[0,-k2,k2]],K][stage];
 $('matrix').innerHTML='<span class="matrix three">'+m.flat().map((v,i)=>'<span class="'+(i===4?'accent':'')+'">'+v.toLocaleString('en-US')+'</span>').join('')+'</span>';
 $('center').textContent='中央の成分　'+(stage===0?'左から '+k1:stage===1?'右から '+k2:k1+' + '+k2+' = '+(k1+k2))+' N/mm';
 $('solution').textContent=stage<2?'片側の寄与だけを表示しています。2本の棒を組み立てるには「足し合わせる」を選びます。':'2本の解　u₁ = '+num(u[1],5)+' mm、u₂ = '+num(u[2],5)+' mm。固定端反力は '+num(reaction,1)+' N。';
 for(let b of $('stages').children)b.setAttribute('aria-pressed',String(+b.dataset.stage===stage))
}
$('stages').onclick=e=>{if(e.target.hasAttribute('data-stage')){stage=+e.target.dataset.stage;bars()}};
$('area').oninput=$('pull').oninput=bars;
$('barReset').onclick=()=>{stage=2;$('area').value=5;$('pull').value=140;bars()};
const tri=$('triangleDemo');
function shape(x,y){
 x=Math.max(0,Math.min(x,6));y=Math.max(0,Math.min(y,4*(1-x/6)));
 let a=1-x/6-y/4,b=x/6,c=y/4,p=43+40*x,q=182-40*y;
 $('xp').value=x;$('yp').value=y;$('xval').textContent=num(x)+' mm';$('yval').textContent=num(y)+' mm';
 tri.innerHTML='<path d="M43 182H283L43 22Z" fill="#e7efed" stroke="#145555" stroke-width="2"/>'+[[283,182,43,22,'#ea9653'],[43,22,43,182,'#429f96'],[43,182,283,182,'#7da6d6']].map(([x0,y0,x1,y1,col])=>'<path d="M'+p+' '+q+'L'+x0+' '+y0+' '+x1+' '+y1+'Z" fill="'+col+'" stroke="#fff" stroke-width="1.5"/>').join('')+'<circle cx="'+p+'" cy="'+q+'" r="6" fill="#172c37" stroke="white" stroke-width="2"/>'+txt(43,207,'1')+txt(284,207,'2')+txt(25,29,'3');
 $('weight').textContent='N₁ = '+num(a,3)+'　N₂ = '+num(b,3)+'　N₃ = '+num(c,3)+'　｜　横変位 '+num(12*b+6*c,3)+' µm'
}
tri.onclick=e=>{const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(tri.getScreenCTM().inverse());shape((p.x-43)/40,(182-p.y)/40)};
$('xp').oninput=()=>shape(+$('xp').value,+$('yp').value);
$('yp').oninput=()=>shape(Math.min(+$('xp').value,6-1.5*+$('yp').value),+$('yp').value);
$('centroid').onclick=()=>shape(2,4/3);
function contact(){
 const f=+$('load').value,h=+$('gap').value,d=f<=h?f:(f+h)/2,p=[d,Math.max(0,d-h)],y=57+7*d,g=Math.max(0,h-d);
 $('loadVal').textContent=f+' N';$('gapVal').textContent=h+' µm';
 let s='<path d="M68 176H532" stroke="#193c4a" stroke-width="6"/><rect x="73" width="454" y="'+(y-19)+'" height="19" rx="3" fill="#233e4b"/>'+(f?arrow(300,10,300,y-20):'')+txt(323,25,f+' N','start');
 for(let j=0;j<2;j++){let x=165+j*270,z=y+(j?7*g:0);s+='<rect x="'+(x-41)+'" y="'+z+'" width="82" height="'+(174-z)+'" fill="'+(p[j]>0?'#118579':'#acbfc6')+'"/>'+txt(x,201,(j?'右　':'左　')+num(p[j],2)+' N')}
 $('stopplot').innerHTML=s;
 $('contactOut').textContent='下降 '+num(d)+' µm　右の残りすきま '+num(g)+' µm　｜　'+(f===0?'無荷重':f<h?'左だけで支える':f===h?'右がちょうど触れた':'左右で支える')
}
$('gap').oninput=$('load').oninput=contact;
$('stopReset').onclick=()=>{$('gap').value=4;$('load').value=6;contact()};
const series=[["mesh", 4.0, 0.0, 1.8270839079650025, 3.2403906282856623, 20.91759120010002, 1.2133333333333334, 1.2133333333333334], ["mesh", 6.0, 0.0, 1.9496649906092087, 3.235281256612393, 29.745106824673112, 1.2133333333333334, 1.2133333333333334], ["mesh", 8.0, 0.0, 2.019652445998211, 3.2327414709607174, 37.97191222491619, 1.2133333333333334, 1.2133333333333334], ["mesh", 10.0, 0.0, 2.0655152466593356, 3.231204183437885, 45.794124953914626, 1.2133333333333334, 1.2133333333333334], ["share", 8.0, 0.0, 2.019652445998199, null, 37.971912224915314, 1.2133333333333343, 1.2133333333333343], ["share", 8.0, 1.0, 2.6863172825325696, null, 49.985595082829306, 1.6215543802656547, 1.0092228098671745], ["share", 8.0, 2.0, 3.352980956798575, null, 61.99401205359523, 2.029762025462459, 0.8051189872687734], ["share", 8.0, 3.0, 4.01966177638404, null, 74.00215856120508, 2.4379978276548795, 0.6010010861725571], ["share", 8.0, 5.0, 5.353076938061068, null, 98.01490156048386, 3.2545367172164044, 0.19273164139179855], ["share", 8.0, 8.0, 5.986907881917087, null, 109.61279079082853, 3.6400000000000006, 0.0], ["share", 8.0, 10.0, 5.986907881917087, null, 109.61279079082853, 3.6400000000000006, 0.0], ["share", 8.0, 15.0, 5.986907881917087, null, 109.61279079082853, 3.6400000000000006, 0.0], ["share", 8.0, 20.0, 5.986907881917087, null, 109.61279079082853, 3.6400000000000006, 0.0], ["share", 8.0, 30.0, 5.986907881917087, null, 109.61279079082853, 3.6400000000000006, 0.0]];
$('pressure').innerHTML=series.filter(a=>a[0]==='mesh').map(a=>row([a[1],num(a[3],3),num(a[4],3),num(a[5])])).join('');
$('shares').innerHTML=series.filter(a=>a[0]==='share'&&[0,2,5,8].includes(a[2])).map(a=>'<div class="share"><span>差 '+a[2]+' µm</span><div>'+[a[6],a[7],a[7]].map(z=>'<i style="flex:'+z+'"></i>').join('')+'</div><b>'+num(100*a[6]/3.64,1)+'%</b></div>').join('');
bars();shape(2,4/3);contact();beam();
})();
