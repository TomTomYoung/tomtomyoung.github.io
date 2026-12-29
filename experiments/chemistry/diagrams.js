
'use strict';
const blue='#2467cb',aqua='#008174',gold='#ae5c13',violet='#7848bf',red='#bd4855',ink='#28476d',gray='#82a1c4';
const tx=(x,y,s,col=ink,n=23)=>tex(x,y,s,n,col,620);
const line=(x,y,z,w,col=gray,n=2,style='')=>`<line x1="${x}" y1="${y}" x2="${z}" y2="${w}" stroke="${col}" stroke-width="${n}" stroke-linecap="round" ${style}/>`;
const path=(q,fill,col='none',n=1.7)=>`<path d="${q}" fill="${fill}" stroke="${col}" stroke-width="${n}"/>`;
const group=(t,s)=>`<g transform="${t}">${s}</g>`;
const spot=(x,y,r,c)=>circle(x,y,r,c)+circle(x-r*.25,y-r*.35,r*.3,'#fff7');
const frame=(x,y,w,h)=>rect(x,y,w,h,14,'#ffffffaf','#adc8e4');
const sub=(s,col=blue)=>tx(310,391,s,col,24);
const heading=s=>tx(310,62,s,ink,24);
const bar=(x,y,w,k,col,h=22)=>rect(x,y,w,h,h/2,'#d5e5f6')+rect(x,y,w*Math.max(0,Math.min(k,1)),h,Math.min(h/2,w*k/2),col);
const tube=(cx,top,height,w,k,col='#6bc2f3')=>{
 const x=cx-w/2,H=k*(height-12);
 return rect(x,top,w,height,12,'url(#glass)',gray)+rect(x+6,top+height-6-H,w-12,H,5,col)+loop(9,n=>line(x+w-9,top+height-7-(height-12)*(n+1)/10,x+w-(n%2?22:16),top+height-7-(height-12)*(n+1)/10,'#547ba6',2))+rect(x-3,top,w+6,6,3,'url(#rim)',gray)
};
const thermo=(cx,t,col)=>rect(cx-12,99,24,192,12,'white',gray)+rect(cx-6,285-4.3*t,12,4.3*t,6,col)+circle(cx,292,22,'white')+circle(cx,292,16,col)+loop(9,j=>line(cx+19,285-j*21.5,cx+(j%2?27:34),285-j*21.5));
const scale=(p,t1,t2,col)=>bar(74,205,472,p,col)+tx(74,266,t1)+tx(546,266,t2)+line(74+p*472,189,74+p*472,240,ink,3)+spot(74+p*472,216,11,col);
const crystal=(cx,cy,col)=>group(`translate(${cx} ${cy})`,path('M-45 13L-30-34 6-54 45-14 36 25 0 51-31 40Z',col,ink)+path('M-29-33L6-53 42-14 4 0Z','#ffffff86')+path('M4 0L0 50 35 25 44-13Z','#092f642c'));
const molecule=(cx,cy,k=1)=>group(`translate(${cx} ${cy})scale(${k})`,line(-44,0,44,0,gray,9)+spot(0,0,18,ink)+spot(-42,0,21,red)+spot(42,0,21,red));
const blocks=(cx,y,arr)=>arr.map(([s,v,col],j)=>{
 const by=y+j*77;return tx(cx-182,by+18,s,col,21)+bar(cx-97,by,270,v,col,24)+tx(cx+233,by+18,(100*v).toFixed(1)+'%',col,20)
}).join('');
const compare=(t1,t2,y1,y2,p1,p2,c1=blue,c2=aqua)=>[t1,t2].map((s,j)=>{
 const xx=j?444:176,H=175*(j?p2:p1);return frame(xx-107,100,214,214)+rect(xx-76,295-H,152,H,7,j?c2:c1)+tx(xx,79,s)+tx(xx,350,j?y2:y1,j?c2:c1,24)
}).join('');


function illustrate(i,x,r,small){
 const d=Lab.definitions[i], [a,b,c]=r,[u,v]=x;
 const value=(j,n=d.digits[j])=>Number(r[j].toFixed(n))+' '+d.units[j];
 switch(i){
 case 6:return tube(151,90,214,119,v/100)+tube(453,90,214,119,a/100)+rect(421,298-2.02*b,64,2.02*b,2,'url(#metal)','#6485a8')+tx(151,65,'水のみ')+tx(453,65,'Al と水')+tx(151,337,v+' mL')+tx(453,337,value(0),blue)+tx(301,191,'+'+fmt(b)+' mL',blue)+line(231,207,373,207,blue)+sub('金属の体積　'+value(1));
 case 7:return heading('砂を通さず、イオンは通す')+path('M155 104H465L325 232V260H295V232Z','url(#glass)',gray)+path('M176 116H444L310 226Z','#a0d7ff')+path('M175 115L310 227 445 115','none','#fafafa',10)+loop(Math.round(5*a),j=>spot(310+(j%2?-1:1)*(j*37%58),209-(j*37%58)*.9-Math.floor(j/8)*2.6,4,gold))+rect(202,275,216,70,9,'#b7ddfe',gray)+dots(Math.round(b*5),'#a8672c',213,300,185,34,3.6)+dots(10,blue,224,288,172,49,3)+circle(310,266,5,blue)+tx(103,197,'残留砂')+tx(103,227,value(0),gold)+tx(508,278,'通過砂')+tx(508,310,value(1),gold)+sub('ろ液中の食塩　5 g');
 case 8:return heading('水だけが減るときの食塩水')+tube(310,98,225,207,b*.008,'#a6dfff')+dots(Math.round(c*2),blue,231,314-b*1.65,153,b*1.54,3.6)+crystals(a)+tx(100,192,'水')+tx(100,228,value(1),blue,25)+tx(518,225,'溶けた塩')+tx(518,261,value(2),aqua,24)+sub('固体　'+value(0));
 case 9:case 10:{
 const solid=i===9?b:b/.917,water=i===9?a-b:a,wh=water*.97,ih=solid*.97;
 return heading(i===9?'氷と水の体積を比較':'氷と水の割合を比較')+rect(202,84,216,246,12,'url(#glass)',gray)+rect(210,322-wh,200,wh,3,'#79c4fa')+rect(210,322-wh-ih,200,ih,4,'#cceff7',solid?'#72c8dc':'none')+loop(7,j=>line(391,311-j*32,408,311-j*32,gray))+tx(103,153,'氷')+tx(103,185,fmt(solid,1)+' mL',aqua)+tx(508,245,'水')+tx(508,277,fmt(water,1)+' mL',blue)+sub(i===9?'体積の増加率　'+value(2):'温度　'+value(2))}
 case 11:return heading('受け取った熱と失った熱は等しい')+thermo(115,40,red)+thermo(310,a,violet)+thermo(505,10,blue)+tx(119,341,u+' g',red)+tx(310,341,value(0),violet,25)+tx(505,341,v+' g',blue)+sub('移動した熱　'+value(1));
 case 12:{
 const y=330-u*3,Y=330-v*3;
 return rect(211,61,198,300,3,'#fffdf5','#abc0da')+rect(213,Y,194,330-Y,0,'#dff2fd')+line(210,330,410,330)+line(211,Y,410,Y,blue,2,'stroke-dasharray="7 4"')+circle(310,y,15,'#3677f7')+circle(310,y,9,'#175add')+line(321,y,450,y,blue)+line(175,Y,211,Y,blue)+tx(108,Y-11,'溶媒先端')+tx(108,Y+19,v+' mm',blue)+tx(514,y-8,'色素中心')+tx(514,y+22,u+' mm',blue)+tx(107,340,'基準線')+sub('Rf = '+u+' / '+v+' = '+value(0))}
 case 13:return heading('結露が始まる温度')+thermo(174,v,red)+thermo(432,a,blue)+tx(174,345,'室温 '+v+' °C',red)+tx(432,345,'露点 '+value(0),blue)+dots(Math.round(u/4),'#75bfee',255,122,109,135,5)+sub('冷却幅　'+value(2));
 case 14:return heading('空気 '+v+' L の体積比')+blocks(288,106,[['窒素',b/v,blue],['酸素',a/v,aqua],['水蒸気',u/100,violet]])+sub('その他　'+fmt(100*(1-(a+b)/v)-u,2)+' %');
 case 15:return compare('初めの銅','変化後の固体',u+' g',value(0),u/15.1,a/15.1,'#c17947','#44556a')+sub('加わった酸素　'+value(1));
 case 16:return heading('CO₂　分子の個数と構成')+frame(57,92,506,204)+loop(Math.round(b*10),j=>molecule(108+j%5*100,119+Math.floor(j/5)*48,.58))+tx(310,334,'分子図1組は約0.1 mol分')+sub('分子数　'+value(0));
 case 17:return heading('石英を除き、Ca の割合を求める')+crystal(164,170,'#fcf9da')+crystal(453,170,'#9ed5e2')+tx(164,254,'CaCO₃　'+value(1))+tx(453,254,'石英　'+value(2))+bar(95,290,430,u/100,blue,26)+sub('試料に含まれる Ca　'+value(0));
 case 18:return heading('MgSO₄ · 7H₂O')+crystal(310,197,'#a0e9e0')+loop(7,j=>{const ang=j*Math.PI*2/7;return group('translate('+(310+185*Math.cos(ang))+' '+(197+109*Math.sin(ang))+')',circle(0,0,23,'#c6daee')+`<g opacity="${1-u*.01}">`+spot(0,0,20,blue)+'</g>'+tx(0,6,'水',ink,16))})+sub('水の減少量　'+value(1));
 case 19:return heading('1気圧で体積が変化する気体')+tube(310,89,246,263,a/28,'#d4ebff')+dots(Math.round(v*90),blue,195,319-7.9*a,218,7.85*a,4.7)+rect(186,315-8.35*a,248,11,4,'url(#strip)')+tx(90,200,u+' °C',red,25)+tx(522,200,value(0,2),blue,25)+sub('絶対温度　'+value(1));
 case 20:return heading('同じ時間に実効速度で進む距離')+[a,b].map((v,j)=>{let y=147+j*128,col=j?red:blue;return line(97,y,97+.76*v,y,col,5)+spot(97+.76*v,y,19,col)+spot(125+.76*v,y,19,col)+tx(94,y-40,j?'酸素 O₂':'窒素 N₂',col)+tx(433,y-40,value(j),col)}).join('')+sub('速さの比　'+value(2));
 case 21:return compare('Na⁺ の寄与','Cl⁻ の寄与',value(1),value(2),b/80,c/80,blue,violet)+sub('合計　'+value(0));
 case 22:return heading('純水の凝固点を基準にする')+line(116,200,505,200,gray,7)+loop(11,j=>line(116+j*38.9,185,116+j*38.9,215,ink,2))+tx(116,257,'−1 °C')+tx(505,257,'0 °C')+line(505-a*389,158,505-a*389,227,blue,4)+tx(505-a*389,139,value(1),blue,23)+sub('凝固点降下　'+value(0));
 case 23:return heading('半透膜をはさんだ水とショ糖水')+frame(66,105,488,213)+rect(70,114,480,200,8,'#c4eaff')+dots(Math.round(u*4),violet,337,130,186,165,6)+line(310,95,310,326,ink,6,'stroke-dasharray="7 8"')+tx(177,347,'純水')+tx(437,347,'ショ糖水')+sub('つり合う圧力差　'+value(0));
 case 24:return heading('酢酸分子と酢酸イオンの割合')+frame(70,99,480,196)+loop(100,j=>spot(95+(j*37%20)*22.5,123+(j*37%100/20|0)*36,j<Math.round(a)?9:8,j<Math.round(a)?violet:'#74accf'))+tx(166,340,'CH₃COOH',blue)+tx(449,340,'CH₃COO⁻',violet)+sub('電離した割合　'+value(0));
 case 25:return heading('飽和指数 SI = log₁₀ Ω')+crystal(310,147,'#84d9cb')+group('translate(0 68)',scale(Math.min(1,Math.max(0,.5+b/6)),'未飽和','過飽和',a<1?blue:aqua))+line(310,249,310,318,ink)+tx(310,339,'飽和')+sub('SI　'+value(1));
 default:return higher(i,x,r,value)
 }
}


function higher(i,x,[a,b,c],val){
 const [u,v]=x;
 switch(i){
 case 26:case 27:{
 const steam=i===26?Math.round(a*12):Math.round(v/45),mass=i===26?0:Math.round(a);
 return heading(i===26?'水面と飽和水蒸気':'水と CO₂ の分配')+tube(310,95,243,327,.5,'#abe2f9')+dots(steam,i===26?blue:gold,166,112,284,91,5)+dots(mass,gold,166,227,284,93,5)+tx(75,152,'気相')+tx(75,283,'水相')+tx(542,222,u+' °C')+sub((i===26?'水蒸気圧　':'溶存量　')+val(0))}
 case 28:{
 let l=77+u*93;
 return heading('水中の濃度分布　'+v+' 分後')+'<defs>'+grad('diffusion',loopArray(101,j=>[j,blue,erfc(.05*j/(2*Math.sqrt(.000673*v*60)))]))+'</defs>'+frame(70,130,480,120)+rect(77,137,465,106,10,'url(#diffusion)')+line(l,118,l,262,ink,3)+tx(l,105,fmt(u)+' mm')+tx(81,293,'0 mm')+tx(535,293,'5 mm')+sub('境界の '+val(0))}
 case 29:{
 const radi=a*5.3;
 return heading('中心からの広がり　'+u+' s 後')+frame(73,79,474,262)+loop(110,j=>{const h=radi*Math.sqrt(-Math.log((j+.5)/110)),dx=h*Math.cos(2.4*j),dy=h*Math.sin(2.4*j);return Math.abs(dy)<129?circle(310+dx,210+dy,3,'#3372c9ae'):''})+`<circle cx="310" cy="210" r="${radi}" fill="none" stroke="${aqua}" stroke-width="2.5"/>`+line(310,210,310+radi,210,aqua,3)+sub('緑の円の半径　'+val(0))}
 case 30:return compare('濃度を基準にする','活量による補正','1.00000',a.toFixed(5),1,a,'#88aecd',violet).replace('y="62"','y="40"')+sub('低下率　'+fmt(100*(1-a),3)+' %');
 case 31:return heading('無機炭素の組成　pH '+fmt(u))+blocks(288,115,[['CO₂*',b/100,blue],['HCO₃⁻',a/100,aqua],['CO₃²⁻',c/100,violet]])+sub('炭素の合計　100 %');
 case 32:return heading('光源の方向を向いた断面')+circle(310,211,130,'#bed7f4')+circle(310,211,123,'white')+loop(36,j=>group('rotate('+10*j+' 310 211)',line(310,91,310,100,gray)))+line(310,92,310,330,gray,2,'stroke-dasharray="5 6"')+group('rotate('+a+' 310 211)',line(310,100,310,322,violet,5)+spot(310,100,8,violet))+circle(310,211,6,ink)+tx(107,221,'入射時',ink)+tx(516,221,'透過後',violet)+sub('旋光角　+'+val(0));
 case 33:{
 const angle=b*Math.PI/180,dx=224*Math.cos(angle),dy=224*Math.sin(angle);
 return heading('面間隔 0.282 nm')+loop(3,j=>line(68,235+j*45,552,235+j*45,gray)+loop(13,k=>spot(82+38*k,235+j*45,9,(k+j)%2?blue:aqua)))+path(`M${310-dx} ${235-dy}L310 235L${310+dx} ${235-dy}`,'none',red,4)+tx(310,174,'θ = '+val(1),red)+sub('回折角 2θ　'+val(0))}
 case 34:{
 const y=v=>300-182*(v/b)**2*Math.exp(1-(v/b)**2),curve=n=>`M80 300`+loop(101,j=>` L${80+n*j*.0031} ${y(n*j/100)}`)+'V300Z';
 return heading('速さの分布と、上限以下の面積')+path(curve(1500),'#d8e7fb',gray)+path(curve(u),'#84bfed',blue)+line(80+.31*u,105,80+.31*u,302,ink)+tx(80+.31*u,89,u+' m/s')+tx(87,332,'0')+tx(520,332,'1500 m/s')+sub('青い面積　'+val(0))}
 case 35:{
 const yy=t=>309-(Lab.definitions[35].calc(t)[1]-36)*32;
 return heading('定圧熱容量と積分区間')+path('M88 310'+loop(101,j=>`L${88+4.4*j} ${yy(298+j)}`)+'V310Z','#d9eafb',blue)+rect(88,yy(298),4.4*(u-298),310-yy(298),1,'#518cff77')+path(`M88 ${yy(298)}`+loop(101,j=>`L${88+.044*j*(u-298)} ${yy(298+(u-298)*j/100)}`)+`V${yy(298)}Z`,'#11ae97b3')+line(88+4.4*(u-298),94,88+4.4*(u-298),310,ink)+tx(86,345,'298 K')+tx(523,345,'398 K')+tx(310,91,'基準線 36 J/(mol·K)',ink,19)+sub('緑の差分　'+val(2))}
 }
}

