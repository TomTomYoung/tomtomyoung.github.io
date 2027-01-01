'use strict';
const $=s=>document.querySelector(s), all=s=>Array.from(document.querySelectorAll(s));
const movie=$('video'),cover=$('.screen'),chapters=all('[data-time]');
if(movie.canPlayType('video/mp4; codecs="avc1.64001f"')){
 movie.controls=false;cover.hidden=false;
}
function play(t){
 movie.controls=true;cover.hidden=true;
 if(t!==undefined)movie.currentTime=t;
 movie.play().catch(()=>{movie.controls=true;});
}
cover.onclick=()=>play();
movie.onclick=()=>{if(!cover.hidden)play()};
movie.onplay=()=>{movie.controls=true;cover.hidden=true};
movie.onended=()=>{cover.hidden=false;movie.controls=false;movie.currentTime=0};
chapters.forEach(btn=>btn.onclick=()=>play(Number(btn.dataset.time)));
movie.ontimeupdate=()=>chapters.forEach((b,i)=>b.classList.toggle('active',movie.currentTime>=+b.dataset.time&&movie.currentTime<(+(chapters[i+1]?.dataset.time||120))));
const anchors=all('.toc a'),sections=anchors.map(x=>$(x.hash));
function atSection(){let current=0;sections.forEach((s,i)=>{if(s.getBoundingClientRect().top<133)current=i});anchors.forEach((a,i)=>a.classList.toggle('active',i===current))}
addEventListener('scroll',atSection,{passive:true});atSection();
const cond=$('#cond'),rna=$('#rna'),svg=$('#graph'),obs=measurements.obs;
let cur='e';
function draw(){
 const id=cond.selectedIndex,d=measurements.runs[id],eve=cur==='e',r=eve&&rna.checked;
 const n=d[cur].length,a=eve?35.5:1.5,b=eve?92.5:99.5;
 const w=svg.clientWidth||330,h=svg.clientHeight||245,L=36,R=w-17,top=30,base=h-54;
 const x=i=>L+(R-L)*i/(n-1),y=v=>base-(base-top)*v;
 const text=(xx,yy,s,pos='middle')=>'<text x="'+xx+'" y="'+yy+'" font-size="12" fill="#435962" text-anchor="'+pos+'">'+s+'</text>';
 let markup=text(3,14,'相対濃度','start');
 for(let f of [0,.25,.5,.75,1]){
  markup+='<path d="M'+L+' '+y(f)+'H'+R+'" stroke="#d2e2df"/>'+text(L-7,y(f)+4,f,'end');
 }
 for(let f of (w>480?[0,0.2,0.4,0.6,0.8,1]:[0,.333,.667,1])){
   let value=f===1?b:f===0?a:Math.round((a+(b-a)*f)/5)*5;
   markup+=text(x(value-a),base+19,value);
 }
 markup+=text((L+R)/2,h-6,'前端からの位置（胚長 %）');
 const line=(v,stroke,dash)=>'<polyline fill="none" stroke="'+stroke+'" stroke-linejoin="round" stroke-width="2.4" stroke-dasharray="'+dash+'" points="'+v.map((z,i)=>x(i)+','+y(z)).join(' ')+'"/>';
 markup+=line(d[cur],'#00776b','none');
 if(r)markup+=line(obs.r,'#744897','5 4');
 markup+=obs[cur].map((v,i)=>'<circle cx="'+x(i)+'" cy="'+y(v)+'" r="'+(w<480?2.25:3.1)+'" fill="#b55b00" stroke="#fff" stroke-width=".7"><title>位置 '+(a+i)+'%　比較値 '+v.toFixed(3)+'　計算値 '+d[cur][i].toFixed(3)+'</title></circle>').join('');
 svg.innerHTML=markup;
 $('#score').textContent=n+'点　RMSE '+(eve?d.ee:d.eb).toFixed(5)+'　相関 '+(eve?d.ce:d.cb).toFixed(4);
 $('#outcome').innerHTML=[['第2縞の位置',d.ep.toFixed(1)+'%'],['20分後の陥入量',d.inv.toFixed(2)+' µm'],['孵化まで',d.hatch==null?'24時間で未完了':d.hatch+' 分']].map(([name,v])=>'<div><span>'+name+'</span><strong>'+v+'</strong></div>').join('');
 $('#insight').textContent=['標準条件です。Eveの第2〜7縞の位置の平均絶対差は胚長の0.83%です。','拡散を遅くすると、第2縞は標準より前端側へ3ポイントずれます。','拡散を速くすると、第2縞は標準より後端側へ1ポイントずれます。','核の移動量にわずかな差が出ます。計算の時間刻みでは孵化時刻に差が出ません。','荷重を変えるのは180分からです。166分のグラフは変わりません。未完了は生死の判定には使えません。','縞の形を保ったまま、腹溝の深さがほぼ半分になります。未完了は生死の判定には使えません。','標準より溝が深くなり、仮定した成熟と運動の関係を通じて脱出が早まります。'][id];
 if(r)$('#insight').textContent+=id===1||id===2?' 紫の破線は位置補正を加える前のRNAです。補正の影響が緑の線との違いに表れます。':' 紫の破線と緑の線は重なります。どの位置でも同じ時間応答を掛けるため、最大値で割ると形が一致します。';
 $('#samples').innerHTML='<thead><tr><th>位置 %</th><th>計算</th><th>比較</th>'+(r?'<th>入力RNA</th>':'')+'</tr></thead><tbody>'+obs[cur].map((v,i)=>'<tr><td>'+(i+a)+'</td><td>'+d[cur][i].toFixed(4)+'</td><td>'+v.toFixed(4)+'</td>'+(r?'<td>'+obs.r[i].toFixed(4)+'</td>':'')+'</tr>').join('')+'</tbody>';
}
all('[data-cur]').forEach(btn=>btn.onclick=()=>{cur=btn.dataset.cur;all('[data-cur]').forEach(x=>x.setAttribute('aria-pressed',String(x===btn)));rna.parentNode.hidden=cur!=='e';draw();});
cond.onchange=rna.onchange=draw;
$('#lab').hidden=false;draw();new ResizeObserver(draw).observe(svg);
