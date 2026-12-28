// Original watch diagrams. All dimensions below are illustration units.
function dial(id){
 const index=RECORDS.findIndex(d=>d.id===id)
 const [kind,face,metal,band,style]=[
 ['cushion','ivory','gold','brown','tilt'],['oval','ivory','gold','navy','moon'],
 ['round','navy','steel','brown','chrono'],['flip','ivory','steel','brown','seconds'],
 ['circle','ivory','gold','brown','seconds'],['square','ivory','steel','navy','roman'],
 ['round','black','steel','steel','space'],['square','navy','steel','navy','chrono'],
 ['circle','black','steel','brown','pilot'],['oct','navy','steel','steel','flat'],
 ['circle','green','gold','brown','fork'],['circle','ivory','steel','brown','small'],
 ['round','navy','gold','navy','flight'],['cushion','black','steel','steel','led'],
 ['round','green','steel','steel','date'],['cushion','navy','steel','steel','sun'],
 ['oct','lcd','black','black','lcd'],['circle','ice','steel','steel','blue'],
 ['round','ivory','red','red','play'],['smart','black','steel','navy','smart']
 ][index]
 const color={gold:'#c29753',ivory:'#f6f0dc',steel:'#aebdc1',black:'#18202a',red:'#bf553b',navy:'#203e56',green:'#1a524b',ice:'#e4f0f2',lcd:'#b6c6b7',brown:'#674130'}
 let light=['ivory','lcd','ice'].includes(face),ink=light?'#112d40':'#f6f0d9',accent=style==='blue'?'#155caa':style==='play'?'#278883':'#c55537',slug='d'+id
 let out='<svg viewBox="-88 -95 176 190" aria-hidden="true" xmlns="http://www.w3.org/2000/svg"><defs>'
 function grad(key,palette){
  out+='<linearGradient id="'+slug+key+'" x2="1" y2=".35">'+palette.map((v,i)=>'<stop offset="'+i/(palette.length-1)+'" stop-color="'+v+'"/>').join('')+'</linearGradient>'
  return 'url(#'+slug+key+')'
 }
 const rim=grad('m',[color[metal],'#faf2d6',color[metal],metal==='gold'?'#745129':'#525c63',color[metal],'#eef0de',color[metal]]),strap=grad('s',[color[band],'#ffffff42',color[band]]),glass=grad('g',['#ffffff18','#ffffff04','#010f231a'])
 out+='</defs>'
 const shape=(type,attr,f='none',c='none',w=.8,extra='')=>out+='<'+type+' '+attr+' fill="'+f+'" stroke="'+c+'" stroke-width="'+w+'" '+extra+'/>'
 const rect=(x,y,w,h,r,...col)=>shape('rect','x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="'+r+'"',...col)
 const dot=(x,y,r,...col)=>shape('circle','cx="'+x+'" cy="'+y+'" r="'+r+'"',...col)
 const path=(d,...col)=>shape('path','d="'+d+'"',...col)
 const rotate=t=>out+='<g transform="rotate('+t+')">',end=()=>out+='</g>'
 const label=(x,y,text,sz,clr=ink,ff='Georgia,serif')=>out+='<text text-anchor="middle" font-family="'+ff+'" x="'+x+'" y="'+y+'" font-size="'+sz+'" fill="'+clr+'">'+text+'</text>'
 const outline=(r,...col)=>{
  if(kind==='oval')shape('ellipse','cx="0" cy="0" rx="'+r*.8+'" ry="'+r*1.2+'"',...col)
  else if(kind==='oct')path('M'+[-1,1,3,5,7,9,11,13].map(a=>[r*Math.cos(a*Math.PI/8)/.924,r*Math.sin(a*Math.PI/8)/.924].join(',')).join('L')+'Z',...col)
  else if(kind==='circle'||kind==='round')dot(0,0,r,...col)
  else if(kind==='flip')rect(-r*.73,-r*1.09,r*1.46,r*2.18,3,...col)
  else rect(-r,-(kind==='smart'?1.1:1)*r,r*2,kind==='smart'?r*2.2:r*2,kind==='cushion'?23:kind==='smart'?27:11,...col)
 }
 for(let s of [0,180]){
  rotate(s);let b=kind==='oval'?23:kind==='smart'?38:30
  rect(-b,-105,2*b,60,6,color[band]);rect(-b,-105,2*b,60,6,strap)
  if(band==='steel')for(let i=0;i<4;i++){let y=-97+i*11;rect(-b,y,2*b,10,1.6,rim,'#4c575d',.5);rect(-12,y,24,10,1.5,rim,'#566267',.5)}
  if(band==='brown'||band==='navy')for(let t of [-1,1])path('M'+t*(b-4)+' -96v41','none','#f6dcaa',1,'stroke-dasharray="4 3"')
  if(kind!=='smart')for(let t of [-1,1])rect(t*(b+3)-4,-71,8,34,3,rim,'#5b5b4b',.7)
  end()
 }
 let cr=kind==='flip'?44:kind==='oval'?48:60
 rect(cr,-8,9,16,3,rim,'#283438')
 for(let t of [-4,0,4])path('M'+cr+' '+t+'h9','none','#4d514b',.72)
 if(['chrono','space','flight','lcd'].includes(style))for(let t of [-1,1]){rotate(t*28);rect(54,-7,13,14,2,rim,'#445365');end()}
 outline(62,rim,'#34414a',1.2);outline(59,'none','#faf7e9',1)
 outline(54,color[face],'#364450',1.5)
 if(kind==='oct')for(let i=0;i<8;i++){rotate(i*45);dot(0,-58,2,'#45535d','#fffeea',.6);path('M-1 -58h2','none','#f0ede0');end()}
 if(kind==='flip')for(let t of [-1,1])for(let j=0;j<3;j++)path('M-41 '+t*(61+j*2.5)+'h82','none','#3a3e39')
 if(style==='led'||style==='lcd'){
  rect(-47,-27,94,54,5,style==='led'?'#401824':'#a5b6a6','#101823',3)
  label(0,10,'10:08',28,style==='led'?'#ff614f':'#223a33','monospace')
  if(style==='lcd'){label(0,-33,'SUN   12.  6',9);rect(-38,33,76,7,2,'#29333b')}
 }else if(style==='smart'){
  label(0,-30,'10:08',24)
  for(let j=0;j<3;j++)dot(0,11,33-j*9,'none',['#ed7162','#b3cd67','#3cbab5'][j],6,'stroke-dasharray="'+(135-j*45)+' 260" stroke-linecap="round" transform="rotate(-90 0 11)"')
 }else{
  if(style==='tilt')rotate(40)
  let R=kind==='flip'?37:kind==='oval'?41:50
  if(style==='flight'||style==='space'){dot(0,0,43,'none',ink,.9);R=41;for(let i=0;i<12;i++){rotate(i*30);label(0,-46,(i||12)*5,6);end()}}
  if(style==='sun')for(let i=0;i<4;i++){rotate(i*90);path('M2 2H38A37 37 0 0 1 2 38Z','#385877','#91a6ad',.6);end()}
  if(style==='fork')path('M-6 17v7a6 6 0 0 0 12 0v-7M0 30v5','none','#dfb468',2)
  dot(0,0,R+1,'none',ink,.65)
  for(let i=0;i<60;i++){
   rotate(i*6);let major=i%5===0
   rect(major?-1.35:-.35,-R,major?2.7:.7,major?6:2,.2,style==='small'&&i===0?accent:ink);end()
  }
  const chrono=['chrono','space','flight'].includes(style)
  if(!chrono&&style!=='sun'&&style!=='flat')for(let j=0;j<12;j++){
   if((j%3&&style!=='roman'&&style!=='small'&&style!=='pilot'&&style!=='tilt')||(j===6&&['small','seconds','fork'].includes(style))||j===3&&style==='date')continue
   let a=j*Math.PI/6
   label(Math.sin(a)*(R-12),-Math.cos(a)*(R-12)+3,style==='roman'?['XII','I','II','III','IV','V','VI','VII','VIII','IX','X','XI'][j]:(j||12),style==='roman'?9:10,style==='small'&&j===0?accent:ink)
  }
  if(style==='moon'){dot(0,-48,7,color.navy);dot(-2,-49,4,color.gold);dot(0,-50,4,color.navy)}
  if(style==='date'){rect(23,-7,17,14,1,'#f5f1da');label(31,4,'25',11,color.black)}
  if(chrono||['small','seconds'].includes(style))for(let [x,y] of chrono?[[-21,1],[21,1],[0,21]]:[[0,R*.51]]){
   dot(x,y,10.7,light?'#e6d5ac':color.ivory,ink,.6);dot(x,y,9,'none','#234153',.7);path('M'+x+' '+y+'l2 -7','none','#293540',1.3)
  }
  for(let [deg,l] of [[-56,.6],[49,.86]]){rotate(deg);path('M-2 4L-1.7 -'+R*l*.87+'L0 -'+R*l+'L1.7 -'+R*l*.87+'L2 4Z',style==='blue'?accent:ink,color[face],.48);end()}
  if(!['small','seconds','roman','moon'].includes(style)){rotate(153);path('M0 11V-'+R*.95,'none',accent,1.35);end()}
  dot(0,0,3.1,rim,'#36444e')
  if(style==='tilt')end()
 }
 outline(54,glass)
 return out+'</svg>'
}
