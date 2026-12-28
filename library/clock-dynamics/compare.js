'use strict';
(async function(){
 const $=id=>document.getElementById(id);
 const rows=await fetch('verification.json').then(r=>r.json());
 const buttons=[...document.querySelectorAll('[data-mu]')];
 function render(mu){
   for(const b of buttons)b.setAttribute('aria-pressed',Number(b.dataset.mu)===mu);
   const models=rows.filter(a=>a.mu===mu);
   const compact=window.innerWidth<610,W=compact?350:680,H=compact?270:326;
   const x=n=>44+n*(W-66)/100,y=v=>H-46-(H-90)*(Math.log10(v)+1.9)/2.68;
   const names=['棒テンプ','振り子','ひげぜんまい'],colors=['#ad461a','#006964','#475eae'];
   let s='<svg viewBox="0 0 '+W+' '+H+'" role="img" aria-label="速度のずれを対数目盛で示した折れ線。詳細は下表。">';
   function label(a,b,t,c='#374f5d',anchor='middle'){
     s+='<text x="'+a+'" y="'+b+'" fill="'+c+'" font-size="'+(compact?12:14)+'" text-anchor="'+anchor+'">'+t+'</text>';
   }
   for(let v of [5,1,.5,.1,.05]){
     s+='<path stroke="'+(v===.1?'#925c18':'#d1e1df')+'" d="M44 '+y(v)+'H'+x(100)+'" '+(v===.1?'stroke-dasharray="4 3"':'')+'/>';
     label(38,y(v)+4,v+'%',undefined,'end');
   }
   for(let n=0;n<=100;n+=20)label(x(n),H-26,n);
   label(W/2,H-5,'経過周期');
   const table=$('values').rows;
   for(let [i,r] of models.entries()){
     const series=r.errors.slice(0,r.recover+1),c=colors[i],v=series.at(-1);
     label([.16,.46,.79][i]*W,20,'● '+names[i],c);
     s+='<path fill="none" stroke="'+c+'" stroke-width="2.6" stroke-linejoin="round" d="'+series.map((v,j)=>(j?'L':'M')+x(j)+' '+y(v)).join('')+'"/>';
     s+='<circle fill="'+c+'" stroke="white" stroke-width="1.5" r="5" cx="'+x(r.recover)+'" cy="'+y(v)+'"/>';
     label(x(r.recover)+(i===0?6:0),y(v)+(i===0?-15:25),r.recover+' 周',c,i===0?'start':'middle');
     const cells=table[i].cells;
     cells[1].textContent=r.period.toFixed(6)+' 秒';cells[2].textContent=r.lambda.toFixed(5);cells[3].textContent=r.recover+' 周期';
   }
   $('chart').innerHTML=s+'</svg><figcaption>縦軸は定常速度からのずれの対数目盛。丸は、初めてずれが0.1%（破線）以下になった周期です。</figcaption>';
   $('caption').textContent=(mu===.1?'基準条件':'摩擦を増やした条件')+'　μ = '+mu.toFixed(2);
   const h=models[1],n=h.recover;
   $('readout').textContent='H04 の速度のずれは'+(n-1)+'周期目で '+h.errors[n-1].toFixed(5)+'%、'+n+'周期目で '+h.errors[n].toFixed(5)+'% です。';
 }
 for(const row of rows)for(const r of row.runs){
   const line=$('diff').insertRow();
   for(const v of [row.id.slice(4,7),row.mu.toFixed(2),Math.round(r.ratio*100)+'%',r.dtMs.toFixed(4),r.dvPct.toFixed(5)])line.insertCell().textContent=v;
 }
 let mu=.1;
 buttons.forEach(b=>b.onclick=()=>render(mu=Number(b.dataset.mu)));
 window.addEventListener('resize',()=>render(mu));
 render(mu);
})().catch(()=>{
 document.querySelector('.toggle').hidden=true;
 document.getElementById('chart').textContent='グラフの読み込みに失敗しました。基準条件は下の表で確認できます。';
});
