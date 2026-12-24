'use strict';

// All drawings are authored at a common scale. The ids match SPICE references.
// A highlighted step only changes the emphasis, never the electrical connections.
function schematic(item,v,change,description,precision=4) {
  const id=item.id, val=item.cases[v].label;
  let art='';
  const text=(x,y,s,align='middle',cls='')=>'<text class="'+cls+'" x="'+x+'" y="'+y+'" text-anchor="'+align+'">'+s+'</text>';
  const path=(s,cls='')=>'<path class="'+cls+'" d="'+s+'"/>';
  const circle=(x,y,r,cls='')=>'<circle class="'+cls+'" cx="'+x+'" cy="'+y+'" r="'+r+'"/>';
  const wire=d=>{art+=path(d,'wire');};
  const label=(x,y,s,align='middle',cls='')=>{art+=text(x,y,s,align,cls);};
  const dot=(x,y)=>{art+=circle(x,y,4,'junction');};
  const node=(x,y,name,dx=0,dy=-12,anchor='middle')=>{
    dot(x,y);
    if(name) label(x+dx,y+dy,name,anchor,'net');
  };
  const gnd=(x,y)=>{
    art+='<g data-ref="0" class="ground">'+path('M'+x+' '+y+'v10m-16 0h32m-26 6h20m-14 6h8')+'</g>';
  };
  function device(name,body) {
    art+='<g data-ref="'+name+'" class="device'+(name===change?' variable':'')+'">'+body+'</g>';
  }
  function symbol(x,y,s,angle=0) {
    return '<g transform="translate('+x+' '+y+') rotate('+angle+')">'+s+'</g>';
  }
  function pair(x,y,name,value,anchor) {
    return text(x,y,name,anchor,'ref')+(value?text(x,y+20,value,anchor,'value'):'');
  }
  function source(x,y,name,value,kind='dc',side=-1,angle=0) {
    const body=circle(0,0,21,'white')+(kind==='dc'?path('M-5 -9h10 M0 -14v10 M-5 10h10'):
      kind==='pulse'?path('M-13 7h5v-14h14v14h7'):path('M-14 0q7 -19 14 0t14 0'));
    const title=id==='noninvert' && name==='V1'?pair(290,221,name+'  '+value,'','middle'):angle?pair(x,y-51,name,value,'middle'):pair(x+side*31,y-3,name,value,side>0?'start':'end');
    device(name,symbol(x,y,body,angle)+title);
  }
  const resistor=path('M-38 0h9l5 -10 10 20 10 -20 10 20 10 -20 10 20 5 -10h7');
  const capacitor=path('M-38 0h31m0 -19v38m14 -38v38m0 -19h31');
  const inductor=path('M-38 0h10c0 -19 14 -19 14 0c0 -19 14 -19 14 0c0 -19 14 -19 14 0c0 -19 14 -19 14 0h10');
  const diode=path('M-38 0h24M13 0h25 M13 -16v32')+path('M-14 -16l27 16 -27 16z','solid');
  const ray=path('M-8 -22l13 -13m-8 0h8v8 M6 -20l13 -13m-8 0h8v8','rays');
  function part(x,y,name,value,angle=0,side=1,led=false) {
    const shape=({R:resistor,C:capacitor,L:inductor,D:diode})[name[0]];
    const caption=angle?pair(x+(led?47:27)*side,y+(value?-3:6),name,value,side>0?'start':'end'):
      pair(x,y+(side===1?(value?(name[0]==='C'?-47:-40):-24):36),name,value,'middle');
    device(name,symbol(x,y,shape+(led?ray:''),angle)+caption);
  }
  function standard(kind,value) {
    wire('M90 107V66H147 M90 149V210H352');
    source(90,128,'V1',value,kind);
    node(90,66,'IN');
    gnd(90,210);
  }
  if (['divider','load','led','charge','coil','lowpass','highpass','half'].includes(id)) {
    const loaded=id==='load', x=loaded?292:352, high=id==='highpass';
    const ac=['lowpass','highpass','half'].includes(id), pulse=['charge','coil'].includes(id);
    standard(ac?'ac':pulse?'pulse':'dc',id==='half'?val:ac?'1 V':id==='coil'?'1 V':'5 V');
    const cx=loaded?191:215;
    wire('M147 66H'+(cx-38)+'M'+(cx+38)+' 66H'+x+'V100M'+x+' 176V210');
    part(cx,66,id==='half'?'D1':high?'C1':'R1',id==='half'?'':high?'100 nF':id==='led'||id==='charge'||id==='lowpass'?val:id==='coil'?'22 Ω':'10 kΩ');
    const lower={
      divider:['R2',val],load:['R2','10 kΩ'],led:['D1','LED'],charge:['C1','1 µF'],
      coil:['L1',val],lowpass:['C1','100 nF'],highpass:['R1',val],half:['RL','1 kΩ']
    }[id];
    part(x,138,...lower,90,1,id==='led');
    if (loaded) {
      wire('M292 66H425V100M425 176V210H352'); dot(292,210);
      part(425,138,'RL',val,90);
    } else wire(precision>4?'M352 66H404':'M352 66H422');
    node(x,66,'OUT');
    if (id==='divider'||loaded||id==='led') {
      const voltage=Number(item.cases[v].dc['V(OUT)'].toPrecision(precision));
      label(loaded?420:462,loaded?50:72,voltage+' V','middle','net');
    }
    if (id==='half'||pulse) label(207,190,id==='half'?'50 Hz':id==='coil'?'0 → 1 V':'0 → 5 → 0 V','middle','note');
  } else if (id==='bridge') {
    wire('M84 105V34H377V46 M84 147V218H377V198 M199 34V46 M199 198V218 M199 122H230 M377 122H344');
    source(84,126,'V1','5 V');
    part(199,84,'R1','1 kΩ',90,-1); part(199,160,'R2','1 kΩ',90,-1);
    part(377,84,'R3','1 kΩ',90); part(377,160,'R4',val,90);
    node(199,122,'A',16,-10,'start'); node(377,122,'B',-16,-10,'end');
    node(199,34,'IN',0,-12); dot(199,218);
    label(286,128,'A − B','middle','note');
    label(286,92,'A  2.5 V','middle','net');
    label(286,166,'B  '+Number(item.cases[v].dc['V(B)'].toPrecision(4))+' V','middle','net');
    gnd(84,218);
  } else if (id==='resonance') {
    standard('ac','1 V');
    wire('M147 66H149 M225 66H259 M335 66H394V100 M394 176V210H352');
    part(187,66,'L1','10 mH'); part(297,66,'C1',val);
    part(394,138,'R1','100 Ω',90);
    node(242,66,'MID',0,30); node(394,66,'OUT');
    label(232,153,'L1 → C1 → R1','middle','note');
  } else if (id==='full'||id==='smooth') {
    // Both AC terminals float. The only reference is the negative DC rail.
    wire('M72 34H365V84 M72 34V43 M72 119V131 M72 207V216H365V160 M266 34V43 M266 119V131 M266 207V216 M72 125H148 M190 125H266');
    source(169,125,'V1',id==='full'?val:'5 V','ac',-1,-90);
    label(169,172,'50 Hz','middle','note');
    part(72,81,'D1','',-90,-1); part(72,169,'D3','',-90,-1);
    part(266,81,'D2','',-90); part(266,169,'D4','',-90);
    part(365,122,'RL','1 kΩ',90,-1);
    node(72,125,'A',-16,5,'end'); node(266,125,'B',15,5,'start');
    node(266,34,'OUT',0,-12); dot(266,216);
    if (id==='smooth') {
      wire('M365 34H430V84M430 160V216H365'); dot(365,34); dot(365,216);
      part(430,122,'C1',val,90);
    }
    gnd(266,216);
    if (id==='full') {
      // Only the external current path is shown. Both halves use the load
      // from top to bottom. The source terminals themselves are floating.
      art+='<g id="path-a" class="current">'+path('M72 125V119M72 43V34H365V84 M365 160V216H266V207 M266 131V125')+'</g>';
      art+='<g id="path-b" class="current">'+path('M266 125V119M266 43V34H365V84 M365 160V216H72V207 M72 131V125')+'</g>';
      art+='<g id="direction" class="current">'+path('M319 34l-12 -6v12z M305 216l12 -6v12z','arrow')+'</g>';
    }
  } else if (id==='npn'||id==='mos') {
    const npn=id==='npn';
    wire('M85 162V135H150 M85 204V223H432V147 M432 105V25H285V29 M285 105V113 M285 181V223');
    source(85,183,'V1',val); source(432,126,'VCC','5 V','dc',1);
    node(85,135,'IN'); node(285,109,'OUT',21,6,'start');
    part(285,67,npn?'RC':'RD','1 kΩ',90,1);
    if (npn) {
      wire('M226 135H252');
      part(188,135,'RB','10 kΩ');
      device('Q1',path('M252 123v45 M252 135v-1 M252 136l33 -23 M252 155l33 26')+
        path('M281 178l-12 -3 6 -8Z','solid')+pair(310,145,'Q1','NPN','start'));
      label(224,162,'B','middle','note'); label(266,116,'C','end','note'); label(271,197,'E','middle','note');
    } else {
      wire('M150 135H246');
      device('M1',path('M246 121v49 M255 121v12 M255 140v12 M255 159v12 M255 126h30v-13 M255 165h30v16 M255 146h30v19')+
        path('M257 146l10 -5v10Z','solid')+pair(310,145,'M1','NMOS','start'));
      label(225,124,'G','middle','note'); label(278,119,'D','end','note'); label(271,197,'S','middle','note');
    }
    dot(285,223); gnd(285,223);
  } else {
    const inv=id==='invert';
    wire('M202 113V60H270 M346 60H409V142H389 M409 142H468 M202 113H277');
    part(308,60,'RF',val);
    device('E1',path('M277 85L389 142 277 199Z','white')+text(296,120,'−','middle','polarity')+
      text(296,178,'+','middle','polarity')+text(331,148,'E1','middle','ref'));
    node(409,142,'OUT',27,-14,'start'); node(202,113,'FB',-12,-12,'end');
    if (inv) {
      wire('M78 145V113H101 M177 113H202 M277 171H230V213H78V187');
      part(139,113,'R1','10 kΩ'); source(78,166,'V1','0.2 V');
      node(78,113,'IN'); gnd(78,213);
    } else {
      wire('M202 113H135V117 M135 193V215 M277 171H208V179 M208 221V222');
      part(135,155,'R1','10 kΩ',90,-1);
      node(208,171,'IN',20,-12);
      source(208,200,'V1','0.2 V','dc',1);
      gnd(135,215); gnd(208,222);
    }
  }
  return '<svg id="diagram" role="img" viewBox="0 0 520 252" aria-labelledby="diagramTitle diagramDesc"><title id="diagramTitle">'+
    item.title+'　'+item.control+' '+val+'</title><desc id="diagramDesc">'+description+'</desc>'+art+'</svg>';
}
