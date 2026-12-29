
'use strict';
const paths={
 menu:'M3 5h18M3 12h18M3 19h18',grid:'M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z',close:'M5 5l14 14M5 19 19 5',
 shield:'M12 2 3.5 5v6c0 5 3.5 9 8.5 11 5-2 8.5-6 8.5-11V5z M8.5 12l2.5 2.5 5-5',
 note:'M6 3h13q2 0 2 2v14q0 2-2 2H6q-2 0-2-2V5q0-2 2-2zM2 8h4M2 12h4M2 16h4M10 8h7M10 12h7M10 16h4',
 plusnote:'M5 3h14q2 0 2 2v14q0 2-2 2H5zM2 8h5M2 12h5M2 16h5M10 12h7M13.5 8.5v7',
 help:'M21.5 12a9.5 9.5 0 1 1-19 0 9.5 9.5 0 1 1 19 0M9 9a3 3 0 1 1 4 2.8Q12 12 12 14M12 17h.01',book:'M12 6Q7 3 2 5v14q5-2 10 1 5-3 10-1V5q-5-2-10 1v14',
 expand:'M4 9V4h5M15 4h5v5M4 15v5h5M20 15v5h-5',shrink:'M9 4v5H4M15 4v5h5M4 15h5v5M15 20v-5h5',
 controls:'M3 5h3m4 0h11M3 12h11m4 0h3M3 19h4m4 0h10M10 5a2 2 0 1 1-4 0 2 2 0 1 1 4 0M18 12a2 2 0 1 1-4 0 2 2 0 1 1 4 0M11 19a2 2 0 1 1-4 0 2 2 0 1 1 4 0',
 reset:'M3 4v6h6M3 10a9 9 0 1 1 1 7',drop:'M12 2Q5 11 5 14a7 7 0 1 0 14 0q0-3-7-12zM8.5 14q0 3 3 3.7',
 solid:'M12 2 3 7v10l9 5 9-5V7zM3 7l9 5 9-5M12 12v10M7 5l9 5',
 temp:'M14.5 13V5a3 3 0 0 0-6 0v8a5 5 0 1 0 6 0M11.5 10v8M18 6h3M18 10h2',
 acid:'M8 2h8M10 2v8L4 19q-1 2 2 2h12q3 0 2-2l-6-9V2M8 14h8',
 time:'M21.5 12a9.5 9.5 0 1 1-19 0 9.5 9.5 0 1 1 19 0M12 6v6l4 2',equil:'M3 8h18l-5-5M21 16H3l5 5',
 rate:'M3 19V4M3 19h18M6 15l5-6 3 3 6-8',
 length:'M3 16 16 3l5 5L8 21zM7 12l3 3M10 9l2 2M13 6l3 3',
 plot:'M3 3v18h18M6 15l5-6 4 3 6-8',bulb:'M9 18c0-3-4-4-4-9a7 7 0 1 1 14 0c0 5-4 6-4 9zM10 21h4',
 cursor:'M4 3l16 9-7 1 4 7-3 2-4-7-4 5z',done:'M4 12l5 5L20 6',play:'M6 4v16l13-8z',pause:'M7 5v14M17 5v14',
 trash:'M4 6h16M9 6V3h6v3M6 6l1 15h10l1-15M10 10v7M14 10v7',save:'M4 16v5h16v-5M12 3v13m-5-5 5 5 5-5'
};
function icon(k,size=19){return `<svg aria-hidden="true" width="${size}" height="${size}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="${k==='pause'?3:1.85}" stroke-linecap="round" stroke-linejoin="round"><path d="${paths[k]}"/></svg>`}
function mini(i,col){
 const drawing=[
  '<path fill="#d5ebff" d="M5 5h22l-2 4v17q0 3-3 3H10q-3 0-3-3V9z"/><path fill="#419bff" stroke="none" d="M8 15q4-2 8 0t8 0v11q0 2-3 2H11q-3 0-3-2z"/><path stroke="#fff" d="M11 16v8m9-6h4m-3 4h3"/><path d="M20 10h5M22 13h3"/>',
  '<path fill="#a1ede8" d="M5 25 3 13l6-3 6 4 4-7 6 1 4 13-7 6-9 2z"/><path fill="#38c9c3" d="M11 26 9 9l6-7 6 7-1 16-5 5z"/><path fill="#d4fffe" d="m9 9 6-7 6 7-6 3z"/><path stroke="#e2ffff" d="M15 13v15M5 15l3 7M25 14l1 6"/>',
  '<path fill="#e7d6ff" d="M12 2h8v14l-4 5-4-5z"/><path d="M10 2h12M10 17h12M16 19v3M13 6h3m-3 4h2" /><path fill="#9c64e3" d="M13 12h6v4h-6zM16 24q-5 6 0 6t0-6"/>',
  '<circle fill="#ffda91" cx="8" cy="10" r="5"/><circle fill="#fff0cc" cx="24" cy="22" r="5"/><path d="M16 9h12l-4-4M16 23H4l4 4" stroke-width="2.2"/>',
  '<path fill="#ffd4ea" d="m14 3 8 3v20l-8 3-6-3V6z"/><path fill="#f385b1" d="M9 14l5 2 7-2v12l-7 2-5-2z"/><path stroke="#fff" d="M14 9v17"/><path d="m8 6 6 3 8-3M2 18h28M3 14l2 1m-2 7 2-1" stroke-width="2"/>',
  '<path d="M4 4v24h25M7 7q6 18 21 18" stroke-width="2"/><path stroke="#3fc5b3" d="M8 24Q14 2 27 20" stroke-width="3"/><circle fill="#fff" cx="16" cy="12" r="3"/>'
 ];
 return `<svg width="30" height="30" aria-hidden="true" viewBox="0 0 32 32" fill="none" stroke="${col}" stroke-width="1.55" stroke-linejoin="round" stroke-linecap="round">${drawing[i]}</svg>`
}
const tex=(x,y,str,size=16,fill='#344f70',weight=550,anchor='middle')=>`<text x="${x}" y="${y}" fill="${fill}" font-size="${size}" font-weight="${weight}" text-anchor="${anchor}">${str}</text>`;
const circle=(x,y,r,c)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}"/>`;
const grad=(id,colors,vertical=false)=>`<linearGradient id="${id}" ${vertical?'x2="0" y2="1"':''}>${colors.map(([pos,c,o=1])=>`<stop offset="${pos}%" stop-color="${c}" stop-opacity="${o}"/>`).join('')}</linearGradient>`;
const colors=(...arr)=>arr.map((v,i)=>[100*i/(arr.length-1),v]);
const rect=(x,y,w,h,r,c,stroke='none')=>`<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${r}" fill="${c}" stroke="${stroke}"/>`;
const loop=(n,fn)=>Array.from({length:n},(_,i)=>fn(i)).join('');
const defs=`<defs>
${grad('glass',[[0,'#8cb8df',.64],[3,'#e8f8ff',.92],[7,'#fff',.9],[10,'#b0cfea',.39],[16,'#fff',.5],[33,'#fff',.12],[66,'#bbdbf6',.08],[80,'#cee1f5',.32],[91,'#b1ceea',.52],[96,'#fcffff',.89],[100,'#6090bf',.75]])}
${grad('rim',colors('#6798c9','#b9d9f5','#ffffff','#8cb5dc','#faffff','#9bc0e3','#6495c6'))}
${grad('side',[[0,'#ffffff',.64],[4,'#ffffff',.03],[11,'#115792',.17],[27,'#d4f8ff',.13],[57,'#ffffff',0],[87,'#174fa2',.2],[95,'#edfaff',.37],[100,'#155db4',.1]])}
${grad('metal',colors('#88a4c2','#f3f8ff','#c8d8eb','#fff','#91acc9'))}
${grad('strip',colors('#718da9','#d3e2f2','#a6bed6','#bccfe3','#698bac'))}
${grad('scale',colors('#e8f2ff','#ccdef2','#b3c9e1'),true)}
${grad('lcd',colors('#b9d6d3','#dbf4ec'),true)}
<radialGradient id="shade"><stop stop-color="#4e739e" stop-opacity=".38"/><stop offset="1" stop-color="#739ace" stop-opacity="0"/></radialGradient>
</defs>`;
function balance(value){
 return `<ellipse cx="315" cy="386" rx="220" ry="28" fill="url(#shade)"/>
 ${rect(184,381,34,15,5,'#6784a3')}${rect(402,381,34,15,5,'#6784a3')}
 <path d="M173 314H447Q456 314 459 325L473 357V377Q473 390 461 390H159Q147 390 147 377V357L161 325Q164 314 173 314Z" fill="url(#scale)" stroke="#94b0ce" stroke-width="1.45"/>
 <path d="M161 322Q164 314 173 314H447Q456 314 459 322L471 353Q473 358 465 358H155Q147 358 149 353Z" fill="#f6fbff" stroke="#c3d5ec"/>
 <path d="M150 357Q152 353 163 353H457Q468 353 470 357L470 378Q470 385 460 385H160Q150 385 150 378Z" fill="#e2efff"/>
 <ellipse cx="310" cy="329" rx="149" ry="23" fill="url(#shade)"/>
 <path d="M173 309h274v13q0 17-137 17t-137-17z" fill="url(#strip)" stroke="#819fbe"/>
 <ellipse cx="310" cy="309" rx="137" ry="18" fill="url(#metal)" stroke="#8aa9c8" stroke-width="1.5"/><ellipse cx="310" cy="310" rx="131" ry="15" fill="#ebf3fa" stroke="#ffffff" stroke-width="2"/>
 ${rect(236,346,148,38,7,'#6883a3')}${rect(238,347,144,35,6,'#30485f')}${rect(242,350,136,29,4,'url(#lcd)')}
 <g font-family="ui-monospace,Consolas,monospace">${tex(345,373,value.toFixed(1),25,'#213e4a',650,'end')}${tex(360,371,'g',16,'#213e4a',600)}</g>
 ${loop(4,i=>rect(174+i*10,363,5,4,2,'#a0b9d6'))}${rect(425,362,20,6,3,'#7596b9')}${rect(426,363,18,3,2,'#56d4b5')}`
}
function guide(side,y,label,value,color,tipX,tipY,small=false){
 const x=side===-1?85:535,end=x-side*77;
 return `<path d="M${x+side*61} ${y+13}H${end}L${tipX} ${tipY}" fill="none" stroke="#7999bc" stroke-width="1.5" stroke-linecap="round"/>
 <circle cx="${tipX}" cy="${tipY}" r="4.1" fill="${color}" stroke="white" stroke-width="1.8"/>
 ${tex(x,y-27,label,small?21:17,'#476282',550)}
 ${tex(x,y+1,value,small?26:24,color,700)}`;
}
function crystals(m){
 if(m<.0001)return '';
 const n=Math.ceil(m*1.4);
 return loop(n,i=>{
  const x=310+((i*49)%163-81)*Math.min(1,(n+1)/10),y=302-1.2*Math.abs(x-310)/20-Math.floor(i/10)*6+(i%3)*1.5;
  return `<g transform="translate(${x},${y}) rotate(${i*53%110-55}) scale(${.7+(i*3%8)*.08})"><path d="M-8 2l3-12 6-5 7 6v12L0 7Z" fill="#bffff2" stroke="#199eaa"/><path d="M0 7l1-16 7 1v11Z" fill="#61dfd2"/><path d="M-5-10l6-5 7 6-7 1Z" fill="#fff"/></g>`;
 })
}
function beaker(f,hu,sat,light,contents='',zoom=false){
 const y=288-187*f;
 const liquid=`hsl(${hu} ${sat}% ${light}%)`;
 const ca=`hsl(${hu} ${sat}% ${Math.min(94,light+15)}%)`;
 const lip='M201 77C199 56 409 56 420 75Q421 78 417 84L417 289Q417 312 401 315C358 322 250 322 219 314Q203 311 203 293L203 94L185 78Q182 72 201 77Z';
 return `<defs>${grad('liquid',[[0,ca],[40,liquid],[100,'hsl('+ (hu+6)+' '+sat+'% '+Math.max(light-9,15)+'%)']],true)}
 <clipPath id="waterShape"><path d="M210 ${y}H410V291Q410 306 399 308Q315 319 221 308Q210 306 210 291Z"/></clipPath></defs>
 <ellipse cx="310" cy="310" rx="121" ry="13" fill="url(#shade)"/>
 <path d="${lip}" fill="url(#glass)" stroke="#759ec8" stroke-width="1.7"/>
 <ellipse cx="310" cy="298" rx="101" ry="14" fill="#9dbfe4" opacity=".33"/>
 <path d="M211 87v197M409 86v199" stroke="#92b2d2" stroke-width="1.2" opacity=".75"/>
 <g clip-path="url(#waterShape)" opacity="${zoom?.4:.93}">
 ${rect(209,y,202,317-y,0,'url(#liquid)')}
 <ellipse cx="310" cy="300" rx="101" ry="13" fill="#c8ecff" opacity=".23"/>
 ${rect(210,y,200,317-y,0,'url(#side)')}
 
 </g>
 <ellipse cx="310" cy="${y}" rx="100" ry="11" fill="${ca}" stroke="${liquid}" stroke-width="1.6"/><ellipse cx="310" cy="${y+.8}" rx="97" ry="9.1" fill="none" stroke="white" stroke-opacity=".67" stroke-width="1.8"/>
 <g clip-path="url(#waterShape)">${contents}</g>
 <path d="M216 95V290Q216 302 223 303M403 97V286" fill="none" stroke="white" stroke-width="4" stroke-linecap="round" opacity=".68"/>
 <path d="M228 98V279" fill="none" stroke="white" stroke-width="11" stroke-linecap="round" opacity=".28"/>
 <path d="M392 98V277" stroke="white" stroke-width="6" stroke-linecap="round" opacity=".27"/>
 <path d="M206 298Q206 311 226 312Q312 323 400 312Q412 310 415 300" fill="none" stroke="url(#rim)" stroke-width="5"/>
 <path d="M209 310Q294 326 404 311" fill="none" stroke="#fff" stroke-width="2.5"/>
 ${!zoom?loop(17,i=>`<path d="M${389-(i%4===0?34:i%2?12:20)} ${109+i*10.5}h${i%4===0?34:i%2?12:20}" fill="none" stroke="${109+i*10.5>=y?'#faffff':'#7297bc'}" stroke-width="${i%4===0?2.8:1.9}" opacity=".93" stroke-linecap="round"/>`):''}
 <path d="M201 73C222 54 423 57 422 77C422 98 234 93 210 84L186 78Q181 75 187 73Z" fill="url(#glass)" stroke="#8eb1d3" stroke-width="2"/>
 <path d="M188 76L208 81C272 93 411 90 420 76" fill="none" stroke="#fff" stroke-width="3" stroke-linecap="round"/>
 <path d="M209 72Q275 55 400 70" stroke="#fff" stroke-width="2" fill="none"/>`
}
function dots(n,col,x,y,w,h,r=4){
 return loop(n,i=>circle(x+w*((i*.61803399+.42)%1),y+h*((i*.41421356+.37)%1),r,col))
}


function hue(ph){
 const hs=[350,388,417,506,550,590,640];
 const i=Math.min(5,Math.floor(ph*6/14));
 return hs[i]+(ph*6/14-i)*(hs[i+1]-hs[i]);
}
function titrationDrawing(v,ph,small){
 const hu=hue(ph);
 const g=beaker((20+v)/60,hu%360,79,60);
 return `<g transform="translate(87 128) scale(.72)">${g}</g>
 ${rect(298,11,24,112,6,'url(#glass)','#779bbb')}
 ${rect(302,19+v*2.4,16,98-v*2.4,2,'#9ad7ff')}
 ${loop(11,i=>rect(299,19+i*9.6,i%5===0?14:8,1.6,0,'#6788b0'))}
 <path d="M301 122l7 22h4l7-22" fill="url(#glass)" stroke="#7c9dc0"/>
 ${rect(286,117,48,9,4,'#6b8eb9')}${circle(310,121,8,'#3567ac')}${circle(310,121,3,'white')}
 ${v>0?'<path d="M310 149q-11 16 0 16t0-16" fill="#4dacf3"/>':''}
 ${guide(-1,116,'当量比',(v*5).toFixed(1)+' %','#2766d2',297,107,small)}
 ${guide(1,272,'水溶液','pH '+ph.toFixed(3),'#7044b9',352,321,small)}
 ${rect(103,378,414,10,5,'url(#ph)')}<defs>${grad('ph',loopArray(85,i=>[100*i/84,'hsl('+hue(i/6)%360+' 79% 55%)']))}</defs>
 <path d="M${103+414*ph/14} 378l-7-10h14Z" fill="#223751"/>
 ${tex(103,410,'0')}${tex(310,410,'7')}${tex(517,410,'14')}`
}
function particles(t,a,b,c,k,isEq,small,bar,param){
 // Total reverse conversions per 100 initial units. Rotate the membership of the A cohort by this count.
 const beta=64, lambda=1;
 const converted=isEq?Math.floor(.36*(beta*t+(param-beta)*(-Math.expm1(-lambda*t))/lambda)):0;
 const blue='#236ade',orange=isEq?'#d87c15':'#00957c',purple='#a153c3';
 const labels=isEq?['α','β']:['A','B','C'],names=[blue,orange,purple],values=[a,b,c];
 let n1=Math.round(a),n2=Math.round(a+b);
 const prop=labels.map((v,i)=>{
   const x=isEq?183+i*254:120+i*190;
   return circle(x-61,361,8,names[i])+tex(x+12,369,v+' '+values[i].toFixed(1)+' %',small?24:21,names[i],700)
 }).join('');
 const head=tex(310,67,isEq?'α  ⇌  β':'A  →  B  →  C',29,'#25405f',700)+tex(310,96,t.toFixed(1)+(isEq?' τ':' u'),21);
 const body=bar?labels.map((v,i)=>{
   const x=70, y=137+i*(isEq?88:62);
   return rect(x,y,480,34,9,'#dbe7f7')+rect(x,y,4.8*values[i],34,Math.min(9,2.4*values[i]),names[i])+tex(40,y+25,v,22,names[i],700)
 }).join(''):`${rect(39,121,542,202,22,'#fafdff','#a7c0df')}
 ${loop(100,i=>{
   const j=(i*37+13)%100, x=(j%20)*26+62, y=145+Math.floor(j/20)*38;
   const rank=(i+converted)%100, col=rank<n1?blue:rank<n2?orange:purple;
   const cx=x+Math.cos(i*5+t*1.7)*3,cy=y+Math.sin(i*7+t*1.6)*6;
   return circle(cx,cy,9.6,col)+circle(cx-2.1,cy-3,3,'#ffffff70')
 })}`;
 return head+body+prop+(isEq?tex(310,405,'正反応 '+(.64*a).toFixed(2)+' %/τ　　逆反応 '+(.36*b).toFixed(2)+' %/τ',small?21:18):tex(310,405,'B 生成 '+(k*a).toFixed(2)+' %/u　　B 消失 '+(param*b).toFixed(2)+' %/u',small?21:18))
}
function optics(c,l,a,t,small){
 const w=l*114,x=299-w/2;
 return `<ellipse cx="310" cy="312" rx="285" ry="24" fill="url(#shade)"/>
 ${rect(37,291,546,20,8,'url(#scale)','#849fbe')}${rect(47,285,524,11,4,'#a9bfd8')}
 ${rect(62,160,63,127,9,'url(#scale)','#7996b6')}${rect(118,191,19,54,4,'#425874')}
 ${rect(482,160,63,127,9,'url(#scale)','#7996b6')}${rect(474,191,17,54,4,'#425874')}
 ${rect(x-12,89,w+24,197,4,'url(#glass)','#88a8c5')}
 ${rect(x,133,w,145,3,`hsla(211 90% 48% / ${.02+.12*c})`)}
 ${rect(x,133,w,5,2,`hsla(337 80% 55% / ${.1+.12*c})`)}
 <defs>${grad('ray',loopArray(33,i=>[100*i/32,'#eb4734',10**(-a*i/32)]))}</defs>
 ${rect(137,209,x-137,18,0,'#eb4734')}${rect(x,209,w,18,0,'url(#ray)')}
 <g opacity="${t/100}">${rect(x+w,209,474-x-w,18,0,'#eb4734')}</g>
 ${rect(x-7,97,4,180,1,'#fff')}${rect(x+w+4,97,4,180,1,'#fff')}
 ${tex(93,112,'入射光',small?23:18)}${tex(93,142,'100 %',24,'#08745a',700)}
 ${tex(516,112,'透過光',small?23:18)}${tex(516,142,t.toFixed(2)+' %',24,'#08745a',700)}
 <path d="M${x} 59v18m0-9h${w}m0 9v-18" stroke="#6486aa" stroke-width="2" fill="none"/>
 ${tex(299,49,'光路長 '+l.toFixed(1)+' cm',small?23:19)}
 ${tex(310,366,'吸光度  '+a.toFixed(3),26,'#c43866',700)}
 ${tex(310,402,'食用青色1号  '+c+' mg/L',small?22:18)}`
}
function loopArray(n,fn){return Array.from({length:n},(_,i)=>fn(i))}
function drawExperiment(i,x,r,detail,small){
 let body='',tag='';
 const [u,v]=x,[a,b,c]=r;
 if(i===0){
  const f=b/220,y=288-187*f;
  const inside=detail?dots(u,'#54ace8',222,y+13,175,290-y,3.3)+dots(v,'#673cd7',231,y+15,168,290-y,5.7):'';
  body=balance(b)+beaker(f,199,74,86,inside,detail)
   +guide(-1,Math.max(128,y-27),'水（溶媒）',u+' g','#1261cf',241,y+18,small)
   +guide(1,241,'食塩（溶質）',v+' g','#6449bf',367,284,small);
  tag=detail?'模式図・1点は1 g分':'無色の液体を淡青で表示';
 }else if(i===1){
  const v0=b/290;
  body=balance(100+v)+beaker(.34+.41*v0,184,56,86,(detail?dots(Math.round(b/5),'#009b90',223,211,172,50,4.5):'')+crystals(a*.45),detail)
   +guide(-1,159,'水温',u+' °C','#1875b8',232,205,small)
   +guide(1,238,'結晶',a.toFixed(1)+' g','#037c78',377,294,small);
  tag='水 100 g 固定';
 }else if(i===2){
  body=titrationDrawing(u/5,a,small);
  body+=tex(98,46,'仮想指示色',small?22:16,'#526987');
 }else if(i===3||i===5){
  body=particles(u,b,a,c,v,i===3,small,detail,i===3?v:x[2]);
 }else if(i===4)body=optics(u,v,a,b,small);else body=illustrate(i,x,r,small);
 return {html:`<svg viewBox="0 0 620 420" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="${Lab.definitions[i].name}の模式図">${defs}${body}</svg>`,tag}
}

