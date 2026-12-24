'use strict';
(()=>{

// ── body.js ──
// Dimensions in scene cm. y points towards the viewer, z points up.
// Camera matches the 34 degree view of the original plate.
const sin=Math.sin,cos=Math.cos,exp=Math.exp,abs=Math.abs,min=Math.min,max=Math.max;
const clip=(x,a,b)=>x<a?a:x>b?b:x, sat=x=>clip(x,0,1),mix=(a,b,t)=>a+(b-a)*t;
const smooth=x=>{x=sat(x);return x*x*(3-2*x)};
const S=sin(34*Math.PI/180), C=cos(34*Math.PI/180), dt=1/120;
const profiles={
  hamster:{name:'ハムスター',en:'HAMSTER',left:0,right:700,mid:358,scale:66,floor:652,top:117,hard:32,damp:38,
    backX:474,cz:3.09,face:[286,295,175,140],nose:[286,355],ears:[[161,207,62,90],[411,211,62,85]],feet:[[224,625,50,83],[296,625,54,90]],motion:1},
  cat:{name:'猫',en:'CAT',left:700,right:1418,mid:358,scale:59,floor:650,top:12,hard:48,damp:28,
    backX:452,cz:3.47,face:[255,287,174,154],nose:[253,342],ears:[[126,182,73,166],[393,180,76,156]],feet:[[161,610,67,74],[293,610,66,79]],motion:.57},
  pom:{name:'ポメラニアン',en:'POMERANIAN',left:1418,right:2172,mid:383,scale:64,floor:652,top:12,hard:25,damp:44,
    backX:494,cz:3.26,face:[283,260,172,147],nose:[282,307],ears:[[167,147,79,132],[405,153,78,128]],feet:[[158,616,72,86],[289,617,79,80]],motion:.85}
};
class Spring {
  constructor(x=0){this.x=x;this.v=0}
  move(to,w,zeta,speed=1000){
    const a=w*w*(to-this.x)-2*w*zeta*this.v;
    this.v=clip(this.v+dt*a,-speed,speed);
    this.x+=this.v*dt;return this.x;
  }
}
// A co-moving volume. Each node has three displacement and velocity
// components, an elastic reference, and springs to adjacent volume nodes.
const NX=14,NY=10,NZ=11,NF=NX*NY,NN=NF*NZ;
const xMin=-6.5,yMin=-4.5;
class Volume{
  constructor(m){
    this.m=m;
    this.u=new Float32Array(3*NN);this.v=new Float32Array(3*NN);
    this.links=new Int32Array(6*NN);
    this.soft=new Float32Array(NN);
    this.coat=new Float32Array(NN);
    for(let a=0;a<NN;a++){
      const i=a%NX,j=(a/NX|0)%NY,k=a/NF|0;
      const x=xMin+i,y=yMin+j;
      this.links.set([i?3:0,i<NX-1?-3:0,j?NX*3:0,j<NY-1?-NX*3:0,k?NF*3:0,k<NZ-1?-NF*3:0],a*6);
      const high=smooth((k-3.5)/2.5);
      this.soft[a]=1-.84*high;
      this.coat[a]=exp(-.11*(x-.64)**2-.053*y*y-.097*(k-m.cz)**2);
    }
  }
  update(b){
    const {u,v,links,soft,coat,m}=this;
    const x0=b.pivot.x, h=b.height.x, held=b.squeeze.x, free=smooth(h/1.36);
    const k=175+b.hard*3.9, wave=100+b.hard*2.6, drag=7+.258*b.damp;
    const grip=held*(.52+b.force*.009)*(1.14-.0042*b.hard);
    const ax=clip(b.ax*.012,-1.45,1.45),az=clip(b.az*.009,-1.5,1.5);
    const breath=sin(b.time*m.motion*4.35)*.072;
    const press=b.press.x*1.33,pet=b.pet;
    const rub=pet.pressure.x,arch=pet.pleasure.x*pet.back.x*(1-free)*(1-.87*b.rest.q);
    const liftBack=b.key==='cat'?.55:b.key==='hamster'?.32:.28;
    for(let a=0,n=0;a<NN;a++,n+=3){
      const x=a%NX+xMin,y=((a/NX|0)%NY)+yMin,z=a/NF|0;
      const dx=x-x0,dz=z-b.level.x,wi=soft[a];
      const reach=exp(-dx*dx*.258-dz*dz*.28);
      const touch=press*exp(-.33*((x-b.touch[0])**2+(y-b.touch[1])**2+(z-b.touch[2])**2));
      // Opposing rounded contacts in the y direction. Normal force narrows
      // the coat locally; expansion along x and z redistributes that volume.
      const bias=dx-(y>0?.9:-.9);
      const pinch=grip*exp(-bias*bias*.27-dz*dz*.33)*wi;
      const edge=exp(-.28*(abs(y)-2.55)**2);
      const inertia=(z/10+.1);
      let tx=pinch*dx*.21-ax*inertia*.64+breath*coat[a]*x*.38;
      let ty=-pinch*y*.287*edge+breath*coat[a]*y*.52-touch*.34;
      let tz=pinch*(.16*dz+.23*edge)-touch*.62+breath*coat[a]*dz*.64;
      // Suspension load is concentrated in the chest. The remainder
      // sags in proportion to the distance from the point of support.
      tz+=free*b.g*(reach*.46-.22-.26*wi)-az*inertia*.47;
      // Compression and tangential drag follow the moving contact, while
      // the muscles on the back lift the spine into the stroking hand.
      if(rub>.001){
        const load=rub*exp(-.62*((x-pet.cx)**2+(y-pet.cy)**2+(z-pet.cz)**2));
        tx+=load*.19*pet.direction.x;
        ty+=load*(pet.verticalSpeed.x*.095-.18);
        tz-=load*(.23+pet.verticalSpeed.x*.09);
      }
      if(arch>.001)tz+=arch*liftBack*exp(-.12*(x-1.9)**2-.069*y*y)*smooth((z-.6)/3);
      if(z<2)tz=max(-h-.42*z,tz);
      if(z===0&&h<.02)tz=0;
      const j=a*6;
      for(let c=n;c<n+3;c++){
        const d=u[c],t=c===n?tx:c===n+1?ty:tz;
        const lap=u[c-links[j]]+u[c-links[j+1]]+u[c-links[j+2]]+
          u[c-links[j+3]]+u[c-links[j+4]]+u[c-links[j+5]]-6*d;
        v[c]+=dt*(k*(t-d)+wave*lap-drag*v[c]);
      }
    }
    for(let i=0;i<u.length;i++)u[i]+=dt*v[i];
  }
}
class Animal{
  constructor(key){
    this.key=key;this.m=profiles[key];this.volume=new Volume(this.m);this.pet=new Petting();this.rest=new Recline(key);this.gaze=new Gaze(key);this.rx=new Reaction(key);this.rx.prepare(this);
    this.level=new Spring(this.m.cz);this.preferred=this.m.cz;this.force=52;this.hard=this.m.hard;this.damp=this.m.damp;this.g=1;
    this.time=0;this.hand=false;this.action='idle';this.hover=false;this.hoverX=0;
    this.limit=5;this.side=3.64;this.touch=[0,1,3];this.ax=this.az=0;
    for(const n of ['x','height','pitch','sway','roll','squeeze','active','pivot','press','ear','paw','angle','bob'])this[n]=new Spring();
    this.targetX=0;this.targetH=0;this.px=0;this.gripTime=0;this.until=0;this.wave=0;this.began=0;this.tapped=-2;
  }
  aim(x,z){
    this.hover=x!=null;this.hoverX=x==null?0:clip(x,-3.52,3.52);
    if(x!=null)this.preferred=clip(z??this.m.cz,this.m.cz-1.15,this.m.cz+.85)
  }
  grip(x=0,demo=false,z=this.m.cz){
    this.preferred=clip(z,this.m.cz-1.15,this.m.cz+.85);
    this.rest.rise(this);
    this.action=demo?'demo':'held';this.gripTime=0;this.until=0;this.wave=0;
    this.px=clip(x,-3.42,3.42);
    this.began=this.x.x;this.startH=this.height.x;this.targetH=demo?this.limit*.88:this.startH;
    this.targetX=this.x.x;
  }
  drag(x,z){
    this.targetH=clip(z+this.startH,0,this.limit);
    this.targetX=clip(x+this.began,-this.side,this.side);
  }
  release(flick=false){
    if(flick&&this.action==='held'&&this.targetH>1.1&&this.height.x<.49){
      this.until=this.time+.38;this.targetH=min(this.targetH,2.18);return;
    }
    this.until=0;this.action='return';this.targetH=0;this.targetX=clip(this.x.x,-2.75,2.75);
  }
  tap(pt){
    this.rest.rise(this);
    this.rx.touch(this,pt);this.touch=pt||[0,2.1,3.8];this.tapped=this.time;
    this.press.v=21;this.press.x=min(.65,this.press.x+.12);
    this.ear.v=this.key==='cat'?2.2:1.08;
    this.bob.v=-1.9;
  }
  rock(){this.wave=1.55}
  get held(){return this.action==='demo'||this.action==='held'}
  get engaged(){return this.held||this.height.x>.074}
  step(){
    this.time+=dt;
    if(this.until&&this.time>this.until)this.release();
    if(this.held)this.gripTime+=dt;
    if(this.action==='return'&&this.height.x<.008)this.action='idle';
    this.wave=max(0,this.wave-dt);
    const shake=this.wave?sin(11*(1.55-this.wave))*smooth(this.wave/.65):0;
    const closing=this.engaged;
    const reach=this.active.move(!this.hand&&closing?1:0,23,1);
    const support=this.squeeze.move(closing?(this.hand?.36:smooth((reach-.12)/.7)):0,22,.95);
    const contact=this.pivot.move(closing?this.px:this.hover?this.hoverX:0,23,.98,28);
    this.level.move(this.hover||closing?this.preferred:this.m.cz,22,.98,14);
    const ready=(this.hand?1:smooth((support-.16)/.56))*(1-smooth(this.rest.q/.64));
    const xSpeed=this.x.v,zSpeed=this.height.v;
    const power=this.hand?1:smooth((this.force-3)/28);
    const lift=clip(this.targetH,0,this.limit)*power*ready;
    const w=this.held?13:8.5+this.g*1.2;
    const h=this.height.move(lift,w,1,this.held?15:11.7);
    this.x.move(clip((this.held?mix(this.began,this.targetX,ready):this.targetX)+(shake*.5),-this.side,this.side),13,1,14);
    this.ax=(this.x.v-xSpeed)/dt;this.az=(this.height.v-zSpeed)/dt;
    const free=smooth(h/1.45);
    const stiffness=13+this.hard*.07,damp=.33+this.damp*.005;
    this.pitch.move((contact*.044*this.g+.011*this.x.v)*free+.035*shake,11,damp,1.7);
    this.roll.move((this.hand?-.11:.05)*free+shake*.032,10,.62);
    this.sway.move((-.009*this.x.v-.00085*this.ax)+shake*.047,stiffness,.57);
    this.angle.move(-.0035*this.x.v+shake*.042,10,.73);
    this.bob.move(0,13,damp);this.press.move(0,18,damp);
    const twitch=(this.time+1.1*this.m.motion)%4.7;
    this.ear.move((twitch<.4?sin(twitch*21)*.12:0)-this.ax*.00065,21,.49);
    this.paw.move(free*(.58+.064*sin(5.8*this.time))-.011*this.height.v,16,.46);
    this.pet.step(this);this.gaze.step();this.rest.step(this);this.volume.update(this);this.rx.step(this);
  }
}

// ── interaction.js ──
// Screen space is only used for gesture intent. Subsequent strokes are
// evaluated against the moving surface in the animal's own reference frame.
function localPoint(b,hit){
  const m=b.m;
  if(hit?.local)return hit.local;
  return hit?[m.mid+m.scale*hit[0],m.floor+m.scale*(S*hit[1]-C*hit[2]-1.58)]:m.face;
}
class Gesture{
  constructor(e,hit,b,unit){
    this.id=e.pointerId;this.hit=hit;this.demo=b.action==='demo';
    this.x=this.lx=e.clientX;this.y=this.ly=e.clientY;
    this.dead=e.pointerType==='touch'?clip(unit*.32,5,9):clip(unit*.16,3,5);
    this.kind='tap';
  }
  move(b,e,unit,pick){
    const dx=e.clientX-this.x,up=this.y-e.clientY;
    if(this.kind==='tap'){
      if(Math.hypot(dx,up)<this.dead)return;
      // Commit once. An upward return stroke must never lift the animal.
      if(up>abs(dx)*1.26&&!this.demo){
        this.kind='lift';b.grip(this.hit[0],false,this.hit[2]);
      }else{
        this.kind='pet';b.aim(null);
      }
    }
    if(this.kind==='lift'){b.drag(dx/unit,up/(unit*C));return}
    const x=e.clientX-this.lx,y=e.clientY-this.ly,length=Math.hypot(x,y);
    if(length<.28)return;
    // Integrate bent paths and low-frequency touch events in short segments.
    const steps=clip(Math.ceil(length/(.48*unit)),1,28);
    for(let i=1;i<=steps;i++){
      const pt=pick(this.lx+x*i/steps,this.ly+y*i/steps);
      if(pt)b.pet.stroke(b,pt,length/(steps*unit),x/length,y/length);
      else b.pet.leave();
    }
    this.lx=e.clientX;this.ly=e.clientY;
  }
  end(b,cancel=false){
    if(this.kind==='pet')b.pet.leave();
    if(this.kind==='lift')b.release(!cancel);
    if(this.kind==='tap'&&!cancel)b.tap(this.hit);
  }
}
class Petting{
  constructor(){
    this.start=this.last=-40;this.amount=0;this.on=false;this.phase=0;this.zone='head';
    this.cx=0;this.cy=0;this.cz=0;this.aimSide=this.sweep=this.vertical=0;
    this.backGoal=0;
    for(const key of ['pleasure','back','direction','side','verticalSpeed','pressure'])this[key]=new Spring();
  }
  stroke(b,pt,distance,dx,dy){
    const [x,y]=localPoint(b,pt),m=b.m;
    const spine=smooth((x-m.backX+35)/72)*smooth((y-113)/104);
    const onPaws=y>521&&x<m.feet[1][0]+m.feet[1][2];
    const weight=onPaws?.30:1;
    if(b.time-this.last>.8){
      this.phase=0;this.start=b.time;
      b.rx.blinkAt=max(b.rx.blinkAt,b.time+2.15);
    }
    this.cx=pt[0];this.cy=pt[1];this.cz=pt[2];this.on=true;
    this.last=b.time;
    this.zone=pt.belly?'belly':spine>.47?'back':'head';
    this.backGoal=pt.belly?1:spine;
    if(pt.belly)b.rest.belly.stroke(b,pt,distance);
    this.aimSide=clip((x-m.face[0])/(m.face[2]*.88),-1,1);
    this.sweep=dx;this.vertical=dy;
    this.phase=(this.phase+min(.58,distance)*.48)%(Math.PI*2);
    b.rest.stroke(b,distance*weight);
    this.amount=sat(this.amount+distance*.58*weight);
    b.rx.wake=max(b.rx.wake,b.time+2.6);
  }
  leave(){this.on=false}
  step(b){
    const age=b.time-this.last;
    const moving=this.on?1-smooth((age-.06)/.23):0;
    // A short pass is still felt after the finger has left. A stationary
    // finger does not keep generating new strokes.
    if(age>.39)this.amount*=exp(-dt*2.0);
    const target=Math.sqrt(this.amount)*(1-smooth((age-.66)/1.07));
    const up=target>this.pleasure.x;
    this.pleasure.move(target,up?14:6.6,.91);
    this.pressure.move(moving*min(1,this.amount*3),27,.88);
    this.side.move(this.aimSide,10,.89);
    this.direction.move(this.sweep*max(moving,1-smooth(age/.54)),11,.85);
    this.verticalSpeed.move(this.vertical*moving,11,.85);
    this.back.move(this.backGoal,14,.94);
  }
}
// Each irregular bout has four parts of eye contact to one part looking
// away. The eyes move before the head and settle first on the way back.
class Gaze{
  constructor(key){
    this.clock=0;this.index=0;this.camera=true;
    this.tempo=key==='cat'?1.12:key==='pom'?.97:.84;
    this.length=6.5*this.tempo;
    this.eyeX=new Spring();this.eyeY=new Spring();this.headX=new Spring();this.headY=new Spring();
  }
  step(){
    this.clock+=dt;
    if(this.clock>=this.length){
      this.clock-=this.length;this.index++;
      this.length=this.tempo*(6.82+1.37*sin(this.index*2.36)+.92*cos(this.index*3.43));
    }
    this.camera=this.clock<this.length*.80;
    const sign=sin(this.index*2.09+1.8)<0?-1:1;
    const x=this.camera?0:sign*(.83+.17*cos(this.index*1.63));
    const y=this.camera?0:.74*sin(2.22*this.index-.8);
    this.eyeX.move(x,39,.88);this.eyeY.move(y,35,.94);
    this.headX.move(x,14,.86);this.headY.move(y,13,.9);
  }
}

// ── reaction.js ──
// Secondary joints are driven by touch, changes in support and the motion
// of the limbs. The event clock is the same fixed-step clock as the volume.
function pulse(t,rise,hold,fall){
  return smooth(t/rise)*(1-smooth((t-rise-hold)/fall));
}
class Reaction {
  constructor(key){
    this.key=key;
    this.touchTime=this.landTime=this.liftTime=this.waveTime=this.arrive=-30;
    this.air=false;this.attentive=false;this.glanceX=this.glanceY=0;this.side=1;this.zone='body';this.count=0;
    this.blinkAt=key==='cat'?2.65:key==='pom'?3.12:4.5;
    this.lids=0;this.wake=0;
    for(let k of ['jaw','nod','turn','tilt','reach','left','right','tail','frontL','frontR','sniff','whisker'])this[k]=new Spring();
  }
  touch(b,hit){
    const m=b.m;
    // Classify in rest coordinates so a lifted, tilted animal keeps the
    // same sensitive areas as one sitting on the plate.
    const [px,py]=localPoint(b,hit);
    const x=px-m.face[0];
    const earSide=px<(m.ears[0][0]+m.ears[1][0])*.5?-1:1;
    const [ex,ey,ew,eh]=m.ears[earSide<0?0:1];
    const pinna=py<ey+16&&((px-ex)/(ew*1.22))**2+((py-ey)/(eh*1.23))**2<1;
    this.count++;this.touchTime=b.time;
    this.zone=py>505&&px<m.feet[1][0]+103?'feet':
      px>m.backX&&py>193?'back':pinna?'ear':py<407?'face':'body';
    this.side=hit&&abs(x)>24?Math.sign(x):this.count%2?1:-1;
    if(this.zone==='ear')this.side=earSide;
    if(this.zone==='feet')this.side=px<(m.feet[0][0]+m.feet[1][0])*.5?-1:1;
    this.blinkAt=max(this.blinkAt,b.time+2.45);
    this.wake=b.time+2.4;
  }
  step(b){
    const t=b.time,cat=this.key==='cat',dog=this.key==='pom',ham=!cat&&!dog;
    if(!this.air&&b.height.x>.47){this.air=true;this.liftTime=t}
    if(this.air&&b.height.x<.145){this.air=false;this.landTime=t;this.wake=t+1.32}
    const near=b.hover&&!b.held;
    if(near&&!this.attentive&&t-this.arrive>1.22)this.arrive=t;
    this.attentive=near;
    if(b.wave>1.53&&t-this.waveTime>.36)this.waveTime=t;
    const tap=t-this.touchTime,land=t-this.landTime,rise=t-this.liftTime,shake=t-this.waveTime;
    const raised=smooth((b.height.x-.08)/1.37);
    const landing=pulse(land,.125,.02,.53);
    const lift=pulse(rise,.19,.22,.77);
    const contact=pulse(tap,.10,.13,.55),respond=pulse(tap-.055,.24,.38,.97);
    const pet=b.pet,gaze=b.gaze;
    const comfort=sat(pet.pleasure.x),spine=sat(pet.back.x),head=1-spine;
    const age=t-pet.start;
    const follow=comfort*(pet.side.x*.7+pet.direction.x*.3);
    const breathe=sin((t+.28)*4.36);
    const onset=pulse(age,.16,.07,.57)*comfort;
    const rub=comfort*sin(pet.phase+.54);
    const relaxed=1-.87*comfort;
    const animated=max(pulse(tap,.08,.76,1.22),pulse(shake,.15,.76,1.32),lift,landing);
    const front=this.zone==='face'||this.zone==='ear';
    const paw=this.zone==='feet',back=this.zone==='back';
    const side=this.side;
    // The head turns slightly towards the point of contact. Larger head
    // rotations come from the neck joint, leaving the facial surface firm.
    const look=near?clip((b.hoverX+1.65)/4,-1,1):0;
    const interest=near?pulse(t-this.arrive,.16,.28,1.1):0;
    const attention=look*(.21+.79*interest);
    const toSide=respond*(back?1.14:side*(paw?.43:.72));
    const searching=sin(1.83*t)*.11+sin(.74*t)*.18;
    const glance=attention*.22+toSide+raised*(.12+b.pivot.x*.08)+searching*.28;
    const yaw=gaze.headX.x*relaxed*(dog?.273:.282);
    this.turn.move(clip(glance*.18+yaw+follow*(cat?.093:dog?.062:.038)*(.45+.55*head),-.36,.36),17,.89);
    this.glanceX=relaxed*(gaze.eyeX.x-.26*gaze.headX.x);
    this.glanceY=relaxed*gaze.eyeY.x;
    const lean=follow*(cat?.061:dog?.041:.015)*head+rub*.009+gaze.headX.x*relaxed*(dog?.069:.019);
    const welcome=dog?pulse(tap,.21,.49,.7)*side-pulse(tap-1.01,.22,.17,.54)*side*.57:0;
    const bend=dog?.163*welcome+.057*interest+.079*raised*sin(3.3*rise):
      cat?side*.078*respond-.048*raised:side*.058*respond+.051*lift;
    this.tilt.move(clip(lean+bend-.035*attention-.018*sin(2.03*t)-.055*landing,-.30,.30),14,.76);
    const stretch=cat&&front?.47:dog?.39:.31;
    const dip=contact*(paw?.28:ham?.13:.24);
    const bob=ham?sin(16*t)*animated*.088:0;
    // The hamster settles; the kitten presses its crown into the hand.
    // A dog relaxes its jaw after contact and follows with its ears.
    const chin=cat?comfort*(.42*head+.11*spine)-.074*onset:
      dog?comfort*(.095*head+.048*spine)-.17*onset:
      -.193*comfort-.065*onset+.021*comfort*sin(16*t);
    const loose=dog?comfort*smooth((age-.105)/.32)*spine*(1-b.rest.prep):0;
    this.jaw.move(loose*(.95+.045*sin(t*9.4)),11.8,.96);
    const orient=gaze.headY.x*.4*relaxed;
    this.nod.move(chin+orient+rub*.029+stretch*respond-dip+interest*.16+.185*lift-.31*landing+bob+.04*sin(2.8*t),17,.75);
    this.reach.move(clip(comfort*(cat?.30:dog?.078:.14)+.18*interest+(front?.31:.15)*respond-.14*landing+.14*lift-.132*paw*contact,-.27,.47),12,.87);
    // Independent pinnae swivel in order, starting with the touched side.
    const flick=s=>{const q=tap-(s===side?0:.149);
      const turn=(s===side?.30:.16)*(this.zone==='ear'?1.27:1);
      return s*(turn*(pulse(q,.091,.036,.197)-.57*pulse(q-.197,.102,0,.26))
      +.16*pulse(rise-.05,.12,.09,.24)-.115*landing+
      .09*sin(shake*15+s*.9)*pulse(shake,.05,.56,.81))};
    const spread=comfort*(cat?.067:dog?.143:.095)+.01*rub+.036*onset;
    this.left.move(flick(-1)-spread+.043*follow,27,.54);
    this.right.move(flick(1)+spread+.043*follow,27,.54);
    const knead=comfort*(ham?.13:cat?.22:.026);
    const paws=max(knead,pulse(tap,.12,.55,.85)*(paw?1:ham?.91:cat?.46:.29),
      raised*(.41+.59*pulse(rise,.18,.84,1.1)),pulse(shake,.18,.18,1.4)*.62);
    const phase=(t-max(this.liftTime,this.touchTime,this.waveTime))*(ham?15.4:cat?6.9:8.7);
    for(let s of [-1,1]){
      const liftPaw=(.5+.5*sin(phase+s*1.56))**1.6;
      const withdraw=paw?pulse(tap,.12,.15,.59):0;
      const step=paws*liftPaw*(ham?.69:cat?.51:.39)*(1-withdraw)+
        (side===s?.72:.04)*withdraw+.11*landing;
      (s<0?this.frontL:this.frontR).move(step,ham?30:21,.67);
    }
    // A sniff is a short burst, not a continuous loop.
    const sample=ham?(.28+.72*pulse(age%1.36,.11,.39,.61)):.18;
    const sniff=max(comfort*sample,animated,interest*.86,pulse((t+1.6)%3.46,.12,.46,.62)*.52);
    this.sniff.move((.7*sin(39*t)+.42*sin(26*t+1.6))*sniff*(ham?.111:dog?.033:.026),54,.76);
    this.whisker.move((.05+sniff)*sin(22*t)+breathe*.065,28,.83);
    const wag=dog?(max(animated,raised*.63,interest*.63,comfort*(.81+spine*.19)))*(back?1.0:.91):0;
    this.tail.move(dog?wag*(.227*sin(t*13.8)+.050*sin(7.1*t)-.113):
      cat?(.15*sin(5.74*t)*max(animated,comfort)-.12*comfort-.13*respond-.082*raised+.019*sin(2*t)):0,
      dog?23:15,.61);
    if(t>this.blinkAt+.33)this.blinkAt=t+(cat?3.2:dog?2.85:5.6)+1.1*sin(t*3.7)**2;
    const idle=pulse(t-this.blinkAt,.07,.035,.145);
    const blink=cat?pulse(tap-.05,.155,front?.43:.16,.39):
      dog?pulse(tap,.082,.066,.148):pulse(tap,.067,.029,.11);
    const settle=smooth((age-.03)/.38);
    const soft=cat?smooth((comfort-.17)/.67)*(.12+.93*settle-.034*spine-.024*breathe):
      dog?comfort*(.115+.055*head+.045*breathe)+.107*onset:
      comfort*(.045+.026*head+.023*breathe);
    const flinch=dog?pulse(age-.095,.071,.012,.17)*comfort*head:0;
    this.lids=sat(max(soft,flinch,idle,blink,pulse(land,.072,.05,cat?.34:.18),
      pulse(shake-.16,.076,.046,.223),cat?.62*pulse(tap-.99,.17,.05,.35):0));
    const quiet=smooth((age-.31)/.62)*comfort;
    const settleEye=cat?.995:dog?.24:.67;
    this.lids=sat(max(this.lids,quiet*(ham?.52:dog?.71*head:.88),b.rest.prep*settleEye));
    this.prepare(b);
  }
  prepare(b){
    const m=b.m;
    this.pivot=(m.face[0]-m.mid)/m.scale;
    this.neck=b.key==='hamster'?4.9:5.51;
    const a=this.turn.x,r=this.tilt.x,h=this.nod.x*.185;
    this.ca=cos(a);this.sa=sin(a);this.cr=cos(r);this.sr=sin(r);this.ch=cos(h);this.sh=sin(h);
    this.st=sin(this.tail.x);this.ct=cos(this.tail.x);
  }
}
// Weight the soft coat to each anatomical joint once, in atlas space.
function attach(p,b,px,py){
  const m=b.m,dog=b.key==='pom',ham=b.key==='hamster';
  const neck=smooth((dog?574-py:543-py)/202);
  const side=smooth((m.face[0]+(dog?310:273)-px)/(dog?142:138));
  p.headW=neck*max(side,p.ear);
  p.face=max(p.face,smooth((p.headW-.33)/.65)*.88);
  const f=m.feet;
  // Continuous blend across the thin band between the forepaws.
  const pawY=smooth((py-(ham?482:456))/158);
  const radius=ham?.86:1;
  const kL=exp(-.93*((px-f[0][0])/(radius*f[0][2]))**2);
  const kR=exp(-.93*((px-f[1][0])/(radius*f[1][2]))**2);
  p.wLeft=pawY*kL/max(1,kL+kR);
  p.wRight=pawY*kR/max(1,kL+kR);
  p.tailW=ham?0:dog?smooth((px-476)/171)*smooth((524-py)/195):
    smooth((px-303)/142)*smooth((py-432)/160);
  const [nx,ny]=m.nose;
  p.jaw=dog?smooth((py-344)/36)*exp(-((px-nx)**2/5200+(py-373)**2/2400)):0;
  p.pad=ham?exp(-((abs(px-nx)-36)**2/1200+(py-ny-12)**2/1450)):0;
  p.nose=exp(-((px-nx)**2+(py-ny)**2)/(ham?2220:2900));
  p.muzzle=exp(-((px-nx)**2/9100+(py-ny-34)**2/3800));
}

// ── face.js ──
// Per-eye coordinates in the rest projection, followed by the observed
// heights of the closed margin running from the left to the right canthus.
// The eyelids slide on opposite sides of the cornea. They carry their own
// fur and shadow, so the iris remains circular as the visible opening narrows.
const orbits={
  hamster:{u:140,v:0,lift:4,eyes:[
    [223,272,22,22,-.32,[281,284,285,286,287,289,290,292,294]],
    [352,274,21,22,.35,[294,291,290,289,287,286,284,281,279]]]},
  cat:{u:805,v:144,lift:3,eyes:[
    [886,271,31,24,.21,[271,274,277,279,282,283,284,286,290]],
    [1023,274,31,24,-.17,[295,291,290,289,288,287,285,282,277]]]},
  pom:{u:1550,v:288,lift:6,eyes:[
    [1634,253,24,20,-.08,[267,268,270,270,270,269,269,269,269]],
    [1772,255,24,20,.09,[269,270,270,271,271,271,271,271,269]]]}
};
function margin(values,t){
  const k=clip(t*8,0,7.99999),i=k|0;
  return mix(values[i],values[i+1],k-i);
}
class Face{
  constructor(b,atlas,out){
    this.b=b;this.src=atlas.data;this.stride=atlas.width*4;
    this.out=out;this.tex=atlas.faces.data;this.row=atlas.faces.width*4;
    this.previous=0;this.gx=this.gy=0;this.open=0;
    this.eyes=[];this.jaw=[];
    const a=orbits[b.key];
    for(const [cx,cy,w,h,angle,closed] of a.eyes){
      for(let x=cx-w-24;x<=cx+w+24;x++){
        const i=x-cx,u=i/w;
        const seam=margin(closed,(u+1)*.5)-a.lift;
        const lift=Math.sqrt(max(0,1-u*u));
        const axis=cy+angle*i;
        const upper=axis-(h+1.4)*lift,lower=axis+(h-.6)*lift;
        const feather=smooth((w+21-abs(i))/17);
        for(let y=cy-51;y<=cy+51;y++){
          const v=(y-axis)/h;
          const alpha=feather*smooth((50-abs(y-cy))/19);
          if(!alpha)continue;
          const pupil=smooth((1.01-u*u-v*v)/.69);
          const n=(y*atlas.width+x)*4;
          const lid=((a.v+y+a.lift-192)*atlas.faces.width+x-a.u)*4;
          this.eyes.push({n,lid,alpha,y,seam,upper,lower,
            irisX:pupil*w*(b.key==='cat'?.354:.21),irisY:pupil*h*.17});
        }
      }
    }
    if(b.key==='pom'){
      // Lip opening and lower jaw socket. Teeth and tongue are behind
      // the upper lip, so the mouth can open without moving the nose.
      for(let y=318;y<435;y++)for(let x=1599;x<1802;x++){
        const dx=x-1700,q=dx/101;
        const alpha=smooth((1-q*q-((y-369)/63)**2)*2.3)*smooth((y-319)/18);
        if(!alpha)continue;
        const lip=354-5*q*q+2*Math.sin(abs(q)*4.2);
        const below=y>=lip?1:0;
        this.jaw.push({n:(y*atlas.width+x)*4,
          uv:((432+y+3-294)*atlas.faces.width+x+2-1550)*4,
          y,alpha,lip,below,flow:smooth((1.04-abs(q))*1.52)});
      }
    }
  }
  update(){
    const r=this.b.rx;
    const f=Math.round(sat(r.lids)*64)/64;
    const gx=Math.round(r.glanceX*42)/42,gy=-Math.round(r.glanceY*32)/32;
    const jaw=Math.round(sat(r.jaw.x)*60)/60;
    if(f!==this.previous||gx!==this.gx||gy!==this.gy){
      this.drawEyes(f,gx,gy);this.previous=f;this.gx=gx;this.gy=gy;
    }
    if(jaw!==this.open){
      this.drawMouth(jaw);this.open=jaw;
    }
  }
  drawEyes(f,gx,gy){
    const {src,tex,out,row,stride}=this;
    const closed=smooth((f-.88)/.12);
    const cover=smooth(f/.25);
    for(let j=0;j<this.eyes.length;j++){
      const q=this.eyes[j],n=q.n;
      // More of the sweep comes from the upper lid than the lower.
      const top=(1-f)*(q.upper-q.seam),bot=(1-f)*(q.lower-q.seam);
      const dist=q.y-q.seam;
      const upper=dist-top<bot-dist;
      const d=upper?top-dist:dist-bot;
      const a=q.alpha*cover*max(closed,smooth((d+1.55)/3.7));
      const shift=-(upper?top:bot)*smooth(1-d/40);
      const k=Math.floor(shift),sy=shift-k;
      const sample=q.lid+k*row;
      const xx=-gx*q.irisX,yy=-gy*q.irisY;
      const ix=Math.floor(xx),iy=Math.floor(yy),r=n+ix*4+iy*stride;
      const u=xx-ix,v=yy-iy;
      const shadow=1-.22*cover*(1-closed)*smooth((4-abs(d))*.25)*q.alpha;
      for(let c=0;c<3;c++){
        const z=r+c;
        const eye=(gx||gy)?mix(mix(src[z],src[z+4],u),mix(src[z+stride],src[z+stride+4],u),v):src[n+c];
        const fur=mix(tex[sample+c],tex[sample+row+c],sy);
        out[n+c]=mix(eye*shadow,fur,a);
      }
    }
  }
  drawMouth(open){
    const {src,tex,out,row}=this;
    for(let j=0;j<this.jaw.length;j++){
      const q=this.jaw[j],n=q.n;
      const gap=q.y-q.lip;
      const inset=26*(1-open)*q.flow;
      const depth=q.below*inset*smooth((65-gap)/35);
      const shift=Math.floor(depth);
      const uv=q.uv+shift*row;
      const amount=q.alpha*smooth(open/.17)*mix(.42,1,q.below);
      for(let c=0;c<3;c++){
        const inside=mix(tex[uv+c],tex[uv+row+c],depth-shift);
        out[n+c]=mix(src[n+c],inside,amount);
      }
    }
  }
}

// ── belly.js ──
// Distances here are in the material coordinates of the resting animal.
// The finger stays on the same patch of fur as the rib cage rotates.
const abdomen={
  hamster:[437,404,126,106],cat:[1135,390,123,91],pom:[1900,374,138,120]
};
function onBelly(body,p){
  if(!body.rest.down||body.rest.dial<.92||body.engaged||p.head>.37||p.tail>.2)return null;
  const shape=abdomen[body.key];
  if(ell(p.u,p.v,shape)>1||p.leg[2]>.62||p.leg[3]>.62)return null;
  return [(p.u-shape[0])/shape[2],(p.v-shape[1])/shape[3]];
}
class Belly{
  constructor(){
    this.since=this.last=-100;
    this.path=this.travel=this.bias=this.phase=this.fade=this.follow=0;
    for(const key of ['feel','near','far','turn','open','aim','curl','rib','ease'])this[key]=new Spring();
  }
  stroke(b,pt,len){
    if(!b.rest.down||b.rest.dial<.92||b.engaged)return;
    if(b.time-this.last>.8){
      this.since=b.time;this.path=this.travel=0;
      if(this.feel.x<.08)this.phase=0;
    }
    this.last=b.time;
    this.path+=len;
    this.travel+=len;
    this.bias=pt.belly[0];
    this.follow=pt.belly[1];
  }
  step(b){
    const t=b.time,r=b.rest,cat=b.key==='cat',dog=b.key==='pom',ham=b.key==='hamster';
    if(!r.down)this.last=-100;
    const age=t-this.last,elapsed=t-this.since;
    // A pass starts a finite response. Leaving the finger at rest never
    // feeds the limbs. The next pass can overlap the release of the first.
    const f=sat((this.path-.045)/.95),active=1-smooth((age-.12)/.37);
    const target=Math.sqrt(f)*(1-smooth((age-(cat?.59:.43))/(cat?.72:.55)));
    const weight=smooth((r.dial-.70)/.24);
    this.fade=weight;
    const feel=this.feel.move(target,target>this.feel.x?15:8,.89);
    this.aim.move(this.bias,11,.9);this.curl.move(this.follow,12,.86);
    const speed=this.ease.move(min(1,this.travel/(dt*11)),10,.95);
    this.travel=0;
    this.phase+=dt*(cat?5.75+speed*2.35:ham?8.1:4.5)*min(1,1.7*feel);
    const wave=sin(this.phase);
    const stretch=feel*smooth((elapsed-.10)/.30);
    const letGo=pulse(age-.13,.33,.045,.5)*f;
    const reach=smooth(elapsed/.18);
    let near=0,far=0,turn=0,open=0;
    if(ham){
      // One little hand comes in first. The other folds underneath the chin.
      near=feel*(.81+.13*wave+.11*this.curl.x);
      far=feel*(.91-.065*wave-.1*this.curl.x)*smooth((elapsed-.063)/.22);
      turn=feel*(.74-.26*this.aim.x)+.23*letGo;
      open=.85*letGo;
    }else if(cat){
      // An initial paired stretch, then alternating flexion of the toes.
      const pump=stretch*smooth((elapsed-.23)/.24)*(.77+.23*active);
      far=feel*(.84+.11*reach)+.18*wave*pump;
      near=stretch*(.88-.085*this.curl.x)-.25*wave*pump;
      open=smooth((elapsed-.015)/.18)*sat(feel*1.28);
      turn=stretch*(.88+.11*wave);
    }else{
      // The Pom curls both wrists first, then rolls onto the far shoulder.
      // The near foreleg follows the turn and stays up for a little longer.
      turn=feel*(.73*smooth((elapsed-.19)/.44)+.27*smooth((this.path-1.2)/3));
      near=turn*(1+.126*wave+.04*this.curl.x)-.17*feel*(1-turn)+.21*letGo;
      far=feel*(.58+.19*wave+.14*this.aim.x)*(1-.56*turn);
      open=turn;
    }
    this.near.move(near,ham?20:dog?12:15,.80);
    this.far.move(far,ham?23:17,.78);
    this.turn.move(turn,ham?16:dog?11:10,.83);
    this.open.move(open,open>this.open.x?24:10,.93);
    this.rib.move(feel*(.63+.22*this.aim.x)+.07*wave*active,10,.83);
  }
  pose(b){
    const r=b.rest,f=this.fade,turn=this.turn.x*f,breast=this.rib.x*f;
    const dog=b.key==='pom',cat=b.key==='cat',ham=b.key==='hamster';
    r.chestArc+=breast*(ham?.061:cat?.097:.095)+turn*(dog?.16:0);
    r.hipArc+=breast*(ham?.045:cat?.057:.13);
    r.x+=turn*(ham?.147:cat?-.178:.11);
    r.v+=turn*(ham?.063:cat?-.073:-.22);
    r.angle+=turn*(ham?.093:cat?.114:-.33);
    r.yaw+=turn*(ham?.12:cat?-.14:-.23);
    r.kick+=breast*(ham?.10:cat?.31:.21);
    // There is no generic pumping of the wrists during a belly stroke.
    r.freeL*=1-f*this.feel.x;r.freeR*=1-f*this.feel.x;
  }
}

// Near and far forelimbs are separate surfaces. The base coat uses a
// different UV chart underneath each one, so the wrist can travel across
// the body without dragging the pattern on the chest along with it.
// Each row describes elbow, carpus, toe centre, and the outline in the
// reference pose. The silhouette is feathered at the shoulder.
const forelegs={
  hamster:[
    [[311,498],[332,492],[356,476],[[303,484],[314,475],[324,466],[346,456],[360,456],[374,461],[382,474],[379,488],[367,498],[347,508],[319,517],[305,513]]],
    [[328,360],[331,396],[351,427],[[305,353],[341,336],[360,352],[363,381],[360,395],[368,411],[370,425],[363,439],[350,447],[335,442],[317,424],[310,403],[309,376]]]
  ],
  cat:[
    [[972,469],[1026,474],[1074,471],[[944,469],[953,452],[977,438],[1006,432],[1022,435],[1045,429],[1069,433],[1091,448],[1101,466],[1100,483],[1089,498],[1072,507],[1046,512],[988,512],[956,506],[942,491]]],
    [[988,308],[995,358],[1017,404],[[942,301],[949,270],[992,257],[1030,275],[1033,306],[1027,340],[1045,362],[1054,396],[1046,421],[1032,434],[1004,436],[983,423],[970,401],[956,380],[946,353]]]
  ],
  pom:[
    [[1751,465],[1803,469],[1842,487],[[1716,459],[1729,431],[1756,417],[1784,416],[1810,425],[1838,445],[1853,465],[1866,492],[1857,511],[1842,523],[1803,527],[1753,518],[1722,505],[1710,477]]],
    [[1771,242],[1780,287],[1814,332],[[1735,226],[1754,207],[1796,213],[1823,238],[1839,270],[1849,309],[1843,340],[1829,355],[1808,357],[1777,344],[1753,321],[1737,290],[1731,253]]]
  ]
};
function edgeDistance(u,v,shape){
  let d=1e5,inside=false;
  for(let i=0,j=shape.length-1;i<shape.length;j=i++){
    const [a,b]=shape[j],[c,h]=shape[i],x=c-a,y=h-b;
    if((b>v)!==(h>v)&&u<a+(v-b)*x/y)inside=!inside;
    const s=sat(((u-a)*x+(v-b)*y)/(x*x+y*y));
    d=min(d,(u-a-x*s)**2+(v-b-y*s)**2);
  }
  return Math.sqrt(d)*(inside?1:-1);
}
class Foreleg{
  constructor(surface,far,source,coat){
    this.body=surface;this.far=far;
    const b=surface.animal,key=b.key,ham=key==='hamster';
    const [elbow,wrist,toe,poly]=forelegs[key][+far];
    const ex=elbow[0],ey=elbow[1],vx=toe[0]-ex,vy=toe[1]-ey;
    const length=Math.hypot(vx,vy);
    this.ex=ex;this.ey=ey;
    this.dx=vx/length;this.dy=vy/length;
    this.wrist=wrist;
    const u0=min(...poly.map(v=>v[0]))-20,v0=min(...poly.map(v=>v[1]))-20;
    const width=max(...poly.map(v=>v[0]))-u0+21,height=max(...poly.map(v=>v[1]))-v0+21;
    const pixels=new Uint8ClampedArray(4*width*height);
    const tw=source.width,data=source.data;
    this.atlas={width,height,data:pixels};
    this.cover=[];
    // Project the matching upright chest onto the part of the barrel
    // that is hidden below these forelegs when they are folded.
    const cat=key==='cat';
    const coatSample=(u,v)=>{
      if(ham)return [277-.69*(v-433),486+.88*(u-345)];
      if(cat)return [948-.41*(v-410)+2*sin(.07*u),450+.47*(u-1006)];
      return [1673-.75*(v-383),452+.77*(u-1783)];
    };
    const axis=(x,y)=>((x-ex)*this.dx+(y-ey)*this.dy)/length;
    for(let y=0;y<height;y++)for(let x=0;x<width;x++){
      const u=u0+x,v=v0+y,k=4*(x+y*width),j=4*(u+v*tw);
      const a=axis(u,v),edge=edgeDistance(u,v,poly);
      const alpha=smooth((edge+3.8)/7.1)*smooth((a+.43)/.62);
      for(let ch=0;ch<3;ch++)pixels[k+ch]=data[j+ch];
      pixels[k+3]=alpha*data[j+3];
      if(!data[j+3])continue;
      const coverage=smooth((a+.23)/.69)*(cat?smooth((edge+19)/20):smooth((edge+9.0)/11));
      const lower=cat?497-.12*(u-981):ham?520:517-.085*(u-1760);
      const trim=far||ham?0:smooth((v-lower)/7)*smooth((a+.07)/.65);
      if(coverage===0&&!trim)continue;
      const [U,V]=coatSample(u,v),q=4*(Math.round(U)+Math.round(V)*coat.width);
      const shade=cat?.785+.22*smooth((u-949)/120)-.16*smooth((v-426)/61):
        ham?.96:.96+.078*smooth((u-1755)/77)-.13*smooth((v-459)/61);
      // Use the same fine coat detail across the two shoulder bindings.
      const fine=cat?coat.data[4*((1150+u%83)+(300+v%117)*coat.width)]:0;
      const grain=cat?.4*(fine-102):0;
      this.cover.push([j,coverage,...[0,1,2].map(z=>coat.data[q+z]*shade+grain-data[j+z]),trim]);
    }
    if(far)surface.shared=new Map(this.cover.map(([k,w])=>[k,w]));
    this.source=data;
    this.pts=[];this.tris=[];
    const m=b.rest.m;
    // Barycentric attachment to the active torso. At zero rotation the
    // limb surface is coincident with its exact original material points.
    const locate=(u,v)=>{
      const l=(u-m.bounds[0])*L/(m.bounds[1]-m.bounds[0]-1),j=(v-100)*J/476;
      const i=Math.floor(l),k=Math.floor(j),x=l-i,y=j-k,n=k*(L+1)+i;
      return {a:surface.pts[n],b:surface.pts[n+(x>y?1:L+1)],c:surface.pts[n+L+2],
        wa:1-max(x,y),wb:abs(x-y),wc:min(x,y)};
    };
    this.anchor=locate(ex,ey);
    const cols=16,rows=17;
    for(let j=0;j<=rows;j++)for(let i=0;i<=cols;i++){
      const u=i/cols*(width-1.01),v=j/rows*(height-1.01);
      const U=u+u0,V=v+v0,n=this.pts.length;
      const a=axis(U,V),side=(-(U-ex)*this.dy+(V-ey)*this.dx);
      this.pts.push({...locate(U,V),u,v,side,ax:a,light:1,
        bone:smooth((a+.32)/.56),pad:smooth((a-.52)/.47),
        depth:Math.sqrt(max(0,1-(side/(ham?26:45))**2))*(ham?8:16)});
      if(i&&j)this.tris.push(n-cols-2,n-cols-1,n,n-cols-2,n,n-1);
    }
  }
  update(){
    const s=this.body,b=s.animal,r=b.rest,g=r.belly,far=this.far;
    const cat=b.key==='cat',ham=b.key==='hamster',dog=b.key==='pom';
    const amount=(far?g.far.x:g.near.x)*g.fade;
    const reveal=smooth(abs(amount)*5.25);
    const coupled=cat&&min(g.far.x,g.near.x)*g.fade>.095;
    const raw=this.source,tex=s.atlas.data;
    if(this.reveal!==reveal||this.coupled!==coupled){
      for(const [k,w,x,y,z,trim] of this.cover){
        // At the midline the two sets of weights overlap. Never overwrite
        // the far surface with a fraction of the original white toe.
        if(!far&&coupled&&w<.995&&s.shared.has(k)&&s.shared.get(k)>w)continue;
        const a=w*reveal;
        tex[k]=raw[k]+a*x;tex[k+1]=raw[k+1]+a*y;tex[k+2]=raw[k+2]+a*z;
        tex[k+3]=raw[k+3]*(1-trim*reveal);
      }
      this.reveal=reveal;this.coupled=coupled;
    }
    this.active=reveal>.0001;
    if(!this.active)return;
    const sample=(p,k)=>p.a[k]*p.wa+p.b[k]*p.wb+p.c[k]*p.wc;
    const ax=sample(this.anchor,'X'),ay=sample(this.anchor,'Y');
    const sc=r.m.scale;
    const wx=(this.wrist[0]-this.ex)/sc,wy=(this.wrist[1]-this.ey)/sc;
    const phase=sin(g.phase)*(far?1:-1);
    // Rotate about the elbow, then the wrist. Angles depend on which
    // paw is closer to the supporting plane. Depth is along the camera ray.
    const rot=amount*(cat?(far?-1.41:.51):ham?(far?-.18:-.34):(far?.28:-.88));
    const tip=amount*(cat?(far?-.43:.145)+.20*phase:ham?(far?.30:-.37):(far?.20:-.49));
    const pitch=amount*(cat?(far?-.55:.37):dog?(far?.19:-.51):-.29);
    const c=cos(rot),a=sin(rot),t=cos(tip),h=sin(tip),e=cos(pitch),f=sin(pitch);
    const lift=amount*(cat?(far?-.57:.14):ham?(far?.192:-.062):(far?.02:-.46));
    const reach=amount*(cat?(far?.22:.21):ham?.215+.13*g.aim.x:far?.114:.47+.19*g.aim.x);
    this.opacity=reveal;
    for(const p of this.pts){
      const X=sample(p,'X'),Y=sample(p,'Y'),Z=sample(p,'D');
      const dx=X-ax,dy=Y-ay,dz=p.depth/sc;
      const u=dx-wx,v=dy-wy;
      const spread=p.side*p.pad*amount*(cat?.102+.133*phase:ham?.04:.026)/sc;
      const x=dx+p.pad*((t-1)*u-h*v)-spread*this.dy;
      const y=dy+p.pad*(h*u+(t-1)*v)+spread*this.dx;
      const swing=x*c-y*a,height=y*c+x*a;
      const k=p.bone;
      p.X=X+k*(swing-dx+reach*smooth(p.ax));
      p.Y=Y+k*(height*e-dz*f-dy+lift*smooth(p.ax));
      p.D=Z+k*(height*f+dz*e)+.32;
      p.light=sample(p,'light')+k*amount*(.035+.04*f);
    }
    // Cast a short soft contact shadow onto the coat underneath the palm.
    const q=this.pts[9*17+8];
    this.shadow={x:q.X,y:q.Y,z:q.D,r:ham?.59:cat?.99:1.17};
  }
  shadowOn(out,scale,x0,y0){
    const {x,y,r}=this.shadow;
    const xP=(x-x0)*scale,yP=(y-y0+.16)*scale,R=1.32*r*scale;
    const W=out.width,H=out.height,buf=out.data;
    const opacity=this.opacity*.15;
    for(let j=max(0,Math.floor(yP-R));j<min(H,yP+R);j++){
      const dy=(j-yP)/R;
      for(let i=max(0,Math.floor(xP-R));i<min(W,xP+R);i++){
        const a=(1-((i-xP)/R)**2-dy*dy);
        const n=4*(i+W*j);
        if(a<=0||!buf[n+3])continue;
        const k=1-opacity*a*a;
        for(let c=0;c<3;c++)buf[n+c]*=k;
      }
    }
  }
}

// ── recline.js ──
// Anatomical landmarks for the lateral surface, with positions in texture
// pixels. The two views share a skull axis, a rib cage and an articulated hip.
// The second view supplies the abdominal surface hidden in the upright view.
const recumbent={
  hamster:{bounds:[0,648],mid:324,floor:530,scale:56,eyes:[166,427],angle:-1.067,face:[174,411,141,140],
    ears:[[65,464,65,57],[140,285,55,78]],nose:[237,466],paws:[[345,480,47,44],[342,404,42,56],[543,492,54,49],[605,473,32,56]],
    spine:[400,357,250,178],start:[287,273],delay:.32,duration:1.11,stomach:.88},
  cat:{bounds:[648,1424],mid:1035,floor:532,scale:55,eyes:[832,415],angle:-1.17,face:[827,401,148,144],
    ears:[[735,475,76,54],[764,267,93,63]],nose:[882,449],paws:[[1059,472,78,55],[1013,396,55,67],[1256,492,68,62],[1335,485,54,59]],
    spine:[1133,349,288,161],start:[955,273],delay:.20,duration:.94,stomach:1.46},
  pom:{bounds:[1424,2171],mid:1798,floor:530,scale:55,eyes:[1610,395],angle:-1.093,face:[1594,382,156,145],
    ears:[[1479,424,64,65],[1537,255,76,64]],nose:[1657,417],paws:[[1812,477,83,66],[1795,303,70,69],[2024,493,71,68],[2108,452,66,64]],
    spine:[1899,351,263,188],start:[1703,254],delay:.24,duration:.89,stomach:2.22}
};
class Recline{
  constructor(key){
    this.m=recumbent[key];this.belly=new Belly();this.path=0;this.last=-50;this.dial=this.q=this.prep=0;
    this.down=false;this.moving=false;this.until=this.lock=0;
    this.chest=new Spring();this.hip=new Spring();this.limb=new Spring();
    this.landed=-40;this.drift=new Spring();this.nuzzle=new Spring();
  }
  stroke(b,len){
    if(b.engaged||b.time<this.lock||b.action!=='idle')return;
    if(this.down){this.until=max(this.until,b.time+5.4);return}
    if(b.time-this.last>1.38)this.path=0;
    this.last=b.time;this.path+=len;
    if(this.path>=4.53){
      this.path=0;this.down=true;this.until=b.time+this.m.duration+5.4;
      b.rx.wake=this.until;
    }
  }
  rise(b){
    if(this.down||this.dial>0)this.lock=b.time+.82;
    this.down=false;this.path=0;
  }
  step(b){
    const t=b.time,m=this.m,ham=b.key==='hamster',cat=b.key==='cat',dog=b.key==='pom';
    if(this.down&&t>=this.until&&!b.pet.on)this.rise(b);
    const old=this.dial;
    const speed=clip(.78+.22*Math.sqrt(b.g),.8,1.1);
    this.dial=sat(old+(this.down?dt*speed/m.duration:-dt/(b.held?.39:.75)));
    this.moving=this.dial!==old;
    if(!old&&!this.dial)return;
    this.belly.step(b);
    const u=this.dial;
    this.prep=smooth(u/(m.delay+.09));
    const phase=sat((u-m.delay)/(1-m.delay));
    // The shoulder yields first. The hindquarters have a separate angular
    // spring, so returning to a crouch does not play the fall in reverse.
    this.q=smooth(phase/.90);
    if(old<.88&&u>=.88)this.landed=t;
    const elapsed=t-this.landed;
    const damp=.44+.003*b.damp;
    this.chest.move(smooth(phase/.73),24,damp);
    this.hip.move(smooth((phase-.057)/.82),19,damp+.035);
    this.limb.move(smooth((phase-.12)/.74),19,damp-.068);
    this.drift.move(sin(b.pet.phase)*b.pet.pleasure.x,13,.79);
    const comfort=b.pet.pleasure.x,back=b.pet.back.x;
    this.nuzzle.move(comfort*(1-back)*(.62+.38*b.pet.side.x),10,.65);
    const breath=sin(t*(ham?4.8:cat?2.43:3.08));
    this.breath=(.64*breath+.25*sin(t*1.16)+.18*sin(t*3.5))*(ham?.067:.105);
    const rest=smooth((phase-.62)/.36);
    const cuddle=rest*comfort*back*(1-this.belly.feel.x);
    const stretch=rest*pulse(elapsed-.25,.44,.22,.76);
    this.chestArc=(this.chest.x-1)*m.stomach*.71 + rest*(.075*this.drift.x+.125*cuddle)+stretch*.08;
    this.hipArc=(this.hip.x-1)*m.stomach*.51 + rest*(.046*this.drift.x+.08*cuddle)+stretch*.13;
    const twitch=rest*pulse(elapsed-.07,.19,.03,.54);
    const pad=cat?.20:ham?.081:.14,beat=t*(cat?5.9:ham?10.8:6.6);
    this.freeL=(this.limb.x-1)*.79 + twitch*.21 + rest*comfort*pad*(1+sin(beat));
    this.freeR=(this.limb.x-1)*1.10 + twitch*.39 -stretch*.19 + rest*comfort*pad*(1.37+sin(beat+2.6));
    this.kick=stretch*(ham?.11:cat?.50:.25)+cuddle*(dog?.27:.096)*sin(t*(dog?11.6:6));
    const s=b.m,eyeX=(m.start[0]-s.left-s.mid)/s.scale,eyeY=(m.start[1]-s.floor)/s.scale+1.58;
    const sideX=(m.eyes[0]-m.mid)/m.scale,sideY=(m.eyes[1]-m.floor)/m.scale+1.49;
    this.eyeX=eyeX;this.eyeY=eyeY;this.sideX=sideX;this.sideY=sideY;
    const drop=(ham?.87:cat?.47:.44)*this.prep;
    const bounce=rest*exp(-max(0,elapsed)*6)*sin(max(0,elapsed)*19);
    this.x=mix(eyeX,sideX,this.q)-.24*sin(this.q*Math.PI)-.16*this.prep*(1-this.q);
    this.v=mix(eyeY+drop,sideY,smooth(phase/.92))+.14*bounce;
    this.v-=rest*(this.nuzzle.x*.19+stretch*.12+.36*this.breath);
    this.angle=m.angle*(.095*this.prep+.905*this.q)-.033*bounce+rest*(.06*this.drift.x-.072*this.nuzzle.x);
    this.yaw=rest*(.095*comfort*this.drift.x+.146*b.gaze.headX.x*(1-comfort)+.027*sin(1.9*t));
    this.belly.pose(b);
    this.aura=sat((this.q-.38)/.235);
    
    if(!this.dial){
      for(const s of [this.chest,this.hip,this.limb,this.nuzzle,this.drift])s.x=s.v=0;
      this.landed=-40;this.belly=new Belly();
    }
  }
}
// A contact sample keeps its 3D location for force response and carries
// a second coordinate for the petting and tap classifiers.
function sideVertex(b,u,v){
  const m=b.rest.m,s=m.scale,x=(u-m.mid)/s,h=(v-m.floor)/s+1.49;
  const skull=ell(u,v,m.face),chest=ell(u,v,m.spine);
  const head=smooth((1.63-skull)*1.07)*smooth((m.eyes[0]+201-u)/98);
  const ear=u<m.eyes[0]&&v>m.eyes[1]-24?0:1;
  const earW=exp(-.88*ell(u,v,m.ears[ear]));
  const front=max(head,earW);
  const d=1.64+2.57*Math.sqrt(max(.0,1-.81*min(skull,chest)))+.67*front;
  const z=max(0,S*d-C*h),y=(h+C*z)/S;
  const leg=m.paws.map(a=>exp(-.90*ell(u,v,a)));
  const nose=exp(-((u-m.nose[0])**2+(v-m.nose[1])**2)/1530);
  const tail=b.key==='pom'?smooth((u-1907)/145)*smooth((337-v)/100):
    b.key==='cat'?smooth((u-1329)/65)*smooth((v-241)/124):0;
  const p={x,y,z,u,v,X:x,Y:h,D:d,H:h,depth:d,light:1,head:front,earW,ear,leg,tail,nose,
    belly:exp(-chest)*(1-front),hip:smooth((x-.07)/3.22),rib:exp(-.92*chest)};
  bind(p);return p;
}
// Pairs of rig landmarks on the two views. Order along each body is
// consistent even where the forearm or tail obscures the other leg.
// A point has a rest projection in both charts, but just one animated
// position in space. Units here are texels. k: 0 skull, 1 chest,
// 2 hips, 3 nearer forepaw, 4 farther forepaw, 5 hindfoot.
const guides={
  cat:[
    [786,16,655,486],[764,206,722,506],[902,117,704,402],
    [1022,117,721,321],[1144,26,690,226],[1151,204,841,279],
    [886,271,806,463],[1023,274,856,367],[953,341,881,447],
    [954,431,932,456],[799,354,814,517],[1112,351,921,331],
    [1154,218,923,253,1],[1221,231,1027,216,1],[1308,286,1214,223,2],
    [1356,381,1350,276,2],[1364,471,1412,374,2],[1393,576,1416,462,2],
    [1344,628,1363,517,5],[1250,649,1329,539,5],[1196,599,1295,445,5],
    [1112,631,1232,535,5],[1130,493,1116,383,1],[1232,404,1241,323,2],
    [725,557,962,499,3],[850,649,1068,510,3],[860,608,1063,467,3],
    [926,567,1062,423,3],[997,610,1013,395,4],[1044,547,984,330,4],
    [929,482,959,416,1],[1087,625,1169,482,1]
  ],
  hamster:[
    [113,154,20,473],[125,243,80,511],[227,145,47,404],
    [357,142,90,336],[440,145,118,244],[444,236,191,280],
    [223,271,142,470],[352,274,190,384],[286,355,237,466],
    [288,439,282,486],[123,370,141,536],[449,362,289,347],
    [459,230,255,245,1],[529,262,372,202,1],[601,322,504,219,2],
    [660,454,610,325,2],[650,560,637,433,2],[598,618,592,506,5],
    [496,628,552,487,5],[436,537,485,406,2],[430,635,471,512,2],
    [56,466,213,528,3],[97,572,282,522,3],[181,625,318,513,3],
    [217,641,344,485,3],[305,636,344,412,4],[366,537,337,360,4],
    [282,532,310,448,1],[549,409,476,319,2]
  ],
  pom:[
    [1564,18,1438,384],[1494,146,1460,469],[1658,55,1467,339],
    [1745,61,1478,291],[1863,33,1498,223],[1922,188,1627,193],
    [1634,253,1586,441],[1772,255,1635,347],[1700,307,1657,417],
    [1699,423,1720,460],[1490,343,1569,519],[1885,342,1704,310],
    [1933,207,1702,194,1],[1966,200,1857,183,1],[2042,188,1979,141,2],
    [2149,314,2141,201,2],[2158,409,2157,337,2],[2152,540,2145,473,5],
    [2056,612,2103,507,5],[1994,611,2023,496,5],[1959,624,1973,513,2],
    [1972,418,1950,312,2],[1841,457,1880,387,1],[1437,530,1717,521,3],
    [1570,616,1818,477,3],[1573,652,1837,526,3],[1645,594,1844,410,3],
    [1711,612,1797,305,4],[1794,552,1768,235,4],[1664,495,1757,407,1],[1914,623,1948,512,2],[1772,650,1890,514,2]
  ]
};
// Bending energy coordinates propagate the motion of the skeleton through
// the attached skin. Solve the small augmented system once per view;
// the affine part reproduces rotations and translations exactly.
function fitSkin(mesh,side){
  const b=mesh.animal,m=b.m,r=b.rest,s=r.m;
  const ctrl=guides[b.key].map(([u,v,U,V,k=0])=>{
    // The far paw leaves the supporting surface and rolls in front of the
    // lower ribs. In the first view that patch belongs to the belly rim.
    if(!side&&k===4){
      if(b.key==='pom'){U=u===1711?1944:1984;V=u===1711?478:410}
      if(b.key==='cat'){U=u===997?1133:1124;V=u===997?461:386}
      if(b.key==='hamster'){U+=62;V+=62}
    }
    const x=(u-m.left-m.mid)/m.scale,y=(v-m.floor)/m.scale+1.58;
    const X=(U-s.mid)/s.scale,Y=(V-s.floor)/s.scale+1.49;
    return {k,x,y,X,Y,i:side?X:x,j:side?Y:y};
  });
  const n=ctrl.length,N=n+3;
  const kernel=(x,y)=>{const d=x*x+y*y;return d*Math.log(d+1e-10)};
  const row=(x,y)=>[...ctrl.map(a=>kernel(a.i-x,a.j-y)),1,x,y];
  const mat=Array.from({length:N},(_,i)=>{
    const a=i<n?row(ctrl[i].i,ctrl[i].j):ctrl.map(c=>i===n?1:i===n+1?c.i:c.j).concat(0,0,0);
    if(i<n)a[i]+=.095;
    return a.concat(ctrl.map((_,j)=>+(i===j)));
  });
  for(let i=0;i<N;i++){
    let pivot=i;
    for(let j=i+1;j<N;j++)if(abs(mat[j][i])>abs(mat[pivot][i]))pivot=j;
    [mat[pivot],mat[i]]=[mat[i],mat[pivot]];
    const div=mat[i][i];
    for(let j=i;j<N+n;j++)mat[i][j]/=div;
    for(let j=0;j<N;j++)if(j!==i){
      const scale=mat[j][i];
      for(let k=i;k<N+n;k++)mat[j][k]-=scale*mat[i][k];
    }
  }
  for(const p of mesh.pts){
    const w=p.rig=new Float32Array(n),k=row(p.x,p.Y0);
    for(let j=0;j<n;j++){
      let sum=0;
      for(let i=0;i<N;i++)sum+=mat[i][N+j]*k[i];
      w[j]=sum;
    }
  }
  mesh.ctrl=ctrl;
  mesh.dx=new Float64Array(n);mesh.dy=new Float64Array(n);
}
function flex(mesh){
  const b=mesh.animal,r=b.rest,m=r.m,side=mesh.side;
  const q=r.q,h=sin(q*Math.PI);
  const align=r.angle-m.angle;
  const x0=r.eyeX,y0=r.eyeY,x1=r.sideX,y1=r.sideY;
  for(let i=0;i<mesh.ctrl.length;i++){
    const {x,y,X,Y,k,i:rx,j:ry}=mesh.ctrl[i];
    let u,v;
    if(k===0){
      // Rotate the skull about its own centre. The outer ear tips fold
      // inward as each pinna meets the ground.
      const ca=cos(r.angle),sa=sin(r.angle),cb=cos(align),sb=sin(align);
      const a=x-x0,d=y-y0,c=X-x1,e=Y-y1;
      u=r.x+mix(a*ca-d*sa,c*cb-e*sb,q);
      v=r.v+mix(a*sa+d*ca,c*sb+e*cb,q);
    }else{
      const hip=k===2||k===5,front=k===3||k===4;
      const joint=hip?r.hip.x:r.chest.x;
      const f=q+(.21*(joint-q)+(front?.012:hip?-.06:.029)*h)*h;
      // Paw trajectories arc in depth about their wrist and hock joints.
      // The leading paw tucks; the other remains braced until liftoff.
      const arc=(k===4?(side?.40:.02):k===3?-.08:k===5?.28:.10)*h;
      const pitch=hip?r.hipArc:r.chestArc;
      const lift=sin(pitch)*arc,reach=(1-cos(pitch))*arc;
      u=mix(x,X,f)+(hip?.15:front?.09:-.08)*h;
      v=mix(y,Y,f)+(1-q)*smooth((1.7-y)/5)*r.prep*(hip?.24:.46)+C*lift+S*reach;
    }
    mesh.dx[i]=u-rx;mesh.dy[i]=v-ry;
  }
}
function bend(mesh,p){
  let x=0,y=0;
  for(let i=0;i<p.rig.length;i++){
    x+=p.rig[i]*mesh.dx[i];y+=p.rig[i]*mesh.dy[i];
  }
  const b=mesh.animal,q=b.rest.q;
  const live=mesh.side?smooth((q-.39)/.54):1-smooth((q-.02)/.57);
  p.X=p.x+b.x.x+x+live*(p.X-b.x.x-p.x);
  p.Y=p.Y0-C*b.height.x+y+live*(p.Y+C*b.height.x-p.Y0);
}

function reclineSide(b,p){
  const r=b.rest,m=r.m,t=b.time,dog=b.key==='pom',ham=b.key==='hamster';
  let x=p.x,y=p.y,z=p.z;
  const volume=b.volume.u;
  for(let k=0;k<8;k++){
    const i=p.indices[k],w=p.weights[k]*(1-.86*p.head);
    x+=volume[i]*w;y+=volume[i+1]*w;z+=volume[i+2]*w;
  }
  const pet=b.pet;
  const local=pet.pressure.x*exp(-.88*((p.x-pet.cx)**2+(p.y-pet.cy)**2+(p.z-pet.cz)**2));
  const tilt=mix(r.chestArc,r.hipArc,p.hip);
  const dy=y-1.28,dz=z-2.22;
  const a=sin(tilt),c=cos(tilt);
  const contact=smooth((1.74-p.H)/1.47);
  const amount=(.47+.53*p.rib)*contact;
  y+=((c-1)*dy-a*dz)*amount;
  z+=(a*dy+(c-1)*dz)*amount+contact*p.rib*r.breath;
  const [L,R,A,B]=p.leg;
  const wrist=r.freeL*L+r.freeR*R;
  z+=wrist*(ham?.49:.8)+.36*B*r.kick;
  y-=wrist*.46;
  x+=.45*(r.freeL*L-r.freeR*R)+r.kick*(A+.7*B);
  const wag=b.rx.tail.x*p.tail;
  z+=wag*(dog?2.3:1.6);y+=wag*1.25;x+=wag*(dog?1.48:1.09);
  const h=S*y-C*z,d=C*y+S*z;
  const offset=p.x-r.sideX,depth=p.depth-3.68;
  const yaw=depth*sin(r.yaw)+offset*(cos(r.yaw)-1);
  const flick=(p.ear?b.rx.right.x:b.rx.left.x)*p.earW;
  const look=p.nose*b.rx.sniff.x;
  const face=p.head;
  const X=mix(x,p.x+yaw+look-.9*flick,face);
  // When the dog turns its cheek to the far side, the nose has a
  // greater arc than the eyes and the more distant ear recedes.
  const pitch=dog?-.32*r.belly.turn.x*r.belly.fade:0;
  const vertical=p.H-r.sideY;
  const turn=(depth+.48*p.nose)*sin(pitch)+vertical*(cos(pitch)-1);
  const V=mix(h,p.H+turn+.29*look+.45*flick,face);
  p.X=b.x.x+X+local*.092*pet.direction.x;
  p.Y=V-C*b.height.x+local*.098;
  p.D=d+face*(depth*(cos(r.yaw)*cos(pitch)-1)-offset*sin(r.yaw)-vertical*sin(pitch));
  p.light=clip(1-.101*local+tilt*.08*contact+.024*r.breath-.037*r.yaw*face,.86,1.12);
}
// Lateral eyelid samples. Slide each lid across its own oblique eye
// aperture. Moving the lid leaves the pupil in place.
class SideFace{
  constructor(b,atlas,out){
    this.b=b;this.out=out;this.base=atlas.lying.data;this.fur=atlas.faces.data;
    this.lines=[];this.was=-1;
    const dog=b.key==='pom';
    const cat=b.key==='cat';
    const [tx,ty,tv]=cat?[750,310,976]:dog?[1510,270,768]:[40,330,576];
    for(const [x,y,angle,w,h,offset] of cat?
        [[810,462,-.69,24,17,-2],[850,368,-1.40,24,17,1]]:dog?
        [[1586,441,-.70,19,15,3],[1635,347,-1.23,20,16,7]]:
        [[142,470,-.29,20,14,-1],[190,384,-1.83,18,15,6]]){
      for(let j=-34;j<=34;j++)for(let i=-34;i<=34;i++){
        const u=i*cos(angle)+j*sin(angle),v=-i*sin(angle)+j*cos(angle);
        const weight=smooth((w+14-abs(u))/13)*smooth((h+13-abs(v))/10);
        if(!weight)continue;
        const n=((y+j)*atlas.lying.width+x+i)*4;
        const f=((y+j-ty+tv)*atlas.faces.width+x+i-tx)*4;
        this.lines.push({n,f,v,offset,weight,radius:h*Math.sqrt(sat(1-(u/w)**2))});
      }
    }
  }
  update(){
    const b=this.b,r=b.rest,p=b.pet,t=b.time;
    const ham=b.key==='hamster';
    const close=ham?.51+.33*p.pleasure.x+.118*sin(t*3):.035+p.pleasure.x*(.16+.56*(1-p.back.x));
    const hold=pulse(t-r.landed,.12,ham?.93:.08,.41);
    const cat=b.key==='cat',belly=r.belly,amount=belly.fade*belly.feel.x;
    const blink=pulse(t-b.rx.blinkAt,.076,.014,.16);
    const sleepy=ham?mix(close,.985,amount)-.43*belly.open.x*belly.fade:mix(close,.055,amount);
    const lid=Math.round(40*sat(cat?1-belly.open.x*belly.fade*(1-blink):
      max(sleepy,hold*(1-amount),b.rx.lids*(ham?.93-.65*belly.open.x:.32),blink)))/40;
    if(this.was===lid)return;
    this.was=lid;
    for(const q of this.lines){
      const edge=abs(q.v-q.offset*lid)-q.radius*(1-lid);
      const a=q.weight*smooth(lid/.32)*max(smooth((lid-.81)/.19),smooth((edge+1.5)/3));
      for(let c=0;c<3;c++)this.out[q.n+c]=mix(this.base[q.n+c],this.fur[q.f+c],cat?q.weight-a:a);
    }
  }
}

// ── surface.js ──
// The resting camera projects the fur atlas onto a rounded torso, head,
// ears and paws. Store a binding into the enclosing simulation cell once.
function bind(p){
  let x=clip(p.x-xMin,0,NX-1.001),y=clip(p.y-yMin,0,NY-1.001),z=clip(p.z,0,NZ-1.001);
  let X=x|0,Y=y|0,Z=z|0;
  p.indices=[];p.weights=[];
  for(let k=0;k<2;k++)for(let j=0;j<2;j++)for(let i=0;i<2;i++){
    p.indices.push(3*(X+i+(Y+j)*NX+(Z+k)*NF));
    p.weights.push((i?x-X:X+1-x)*(j?y-Y:Y+1-y)*(k?z-Z:Z+1-z));
  }
}
function ell(x,y,[a,b,rx,ry]){
  return ((x-a)/rx)**2+((y-b)/ry)**2;
}
function vertex(b,px,py){
  const m=b.m,sc=m.scale,x=(px-m.mid)/sc,v=(py-m.floor)/sc+1.58;
  // Reconstruct depth along each viewing ray in the oblique camera.
  const torso=ell(px,py,[m.mid,437,sc*5.7,sc*4.6]);
  const head=ell(px,py,m.face);
  const ear=px<.5*(m.ears[0][0]+m.ears[1][0])?m.ears[0]:m.ears[1];
  const paw=min(...m.feet.map(e=>ell(px,py,e)));
  const earW=smooth((ear[1]+36-py)/ear[3])*exp(-.64*((px-ear[0])/ear[2])**2);
  const front=1.5+3.01*Math.sqrt(max(0,1-torso));
  const snout=2.98+2.74*Math.sqrt(max(0,1-.73*head));
  const d=mix(mix(front,snout,exp(-.50*head)),2.23,smooth((py-511)/140));
  const z=max(0,S*d-C*v);
  const p={x,y:(v+C*z)/S,z,face:exp(-.9*head),cranium:smooth((495-py)/200)*exp(-.24*((px-m.face[0])/m.face[2])**2),
    ear:earW,pivotX:(ear[0]-m.mid)/sc,pivotV:(ear[1]-m.floor)/sc+1.58,foot:exp(-.75*paw),
    u:px+m.left,v:py,X:x,Y:v,D:d,light:1,side:ear===m.ears[0]?-1:1};
  attach(p,b,px,py);bind(p);return p;
}
function pose(b,pt){
  const a=b.pitch.x,r=b.roll.x,j=b.angle.x;
  const damping=1-.8*pt.face;
  let dx=0,dy=0,dz=0;
  for(let i=0;i<8;i++){
    const w=pt.weights[i],n=pt.indices[i],u=b.volume.u;
    dx+=w*u[n];dy+=w*u[n+1];dz+=w*u[n+2];
  }
  let x=pt.x+dx*damping,y=pt.y+dy*damping,z=pt.z+dz*damping;
  // Articulated ear roots, lightly damped shoulder joint and unsupported paws.
  const m=b.rx;const ear=pt.ear*(b.ear.x*(pt.side<0?1:-.59)+(pt.side<0?m.left:m.right).x);
  const nod=pt.cranium*(b.sway.x+.0085*sin(b.time*3.32));
  const center=(b.m.face[0]-b.m.mid)/b.m.scale;
  x+=ear*(pt.pivotV-pt.Y0)+nod*(pt.z-4.2)-b.paw.x*pt.foot*.23;
  z+=(-nod*(pt.x-center)+pt.cranium*b.bob.x-ear*(pt.x-pt.pivotX)*C)-b.paw.x*pt.foot;
  y+=pt.foot*b.paw.x*.28+pt.cranium*.061*sin(b.time*b.m.motion*4.35);

  // Rotate each vertex in the local frame of its joint before the
  // animal's whole-body rotation. Paws stay free under gravity.
  if(pt.wLeft+pt.wRight>.0001){
    const l=m.frontL.x*pt.wLeft,r=m.frontR.x*pt.wRight;
    const q=l+r;
    x+=b.key==='hamster'?(l-r)*.165:-.169*q;
    z+=q*.87;y-=.33*q;
  }
  if(pt.tailW>.0001){
    const dog=b.key==='pom',rX=dog?3.52:5.16,rZ=dog?1.4:.72;
    const U=x-rX,V=z-rZ;
    x+=pt.tailW*((m.ct-1)*U+m.st*V);
    z+=pt.tailW*((m.ct-1)*V-m.st*U);
    y+=pt.tailW*m.st*(dog?1.15:.84);
  }
  if(pt.jaw>0){
    // Rotate the lower mandible about the hinge behind the muzzle.
    const a=m.jaw.x*.128*pt.jaw;
    const vz=z-4.45,vy=y-.48;
    y+=(cos(a)-1)*vy+sin(a)*vz;
    z+=(cos(a)-1)*vz-sin(a)*vy;
  }
  if(pt.headW>.00001){
    // Camera-aligned yaw about the skull. The protruding muzzle travels
    // farther than the cheeks. Apply inverse camera pitch after roll.
    const u=x-m.pivot,v=y-.76,w=z-m.neck;
    const depth=C*v+S*w+.85*pt.muzzle,high=C*w-S*v;
    const xx=m.ca*u+m.sa*depth,yy=m.ca*depth-m.sa*u;
    const zz=m.ch*high+m.sh*yy,D=m.ch*yy-m.sh*high;
    const R=m.cr*xx+m.sr*zz,T=m.cr*zz-m.sr*xx;
    const up=T-high,forward=D-depth;
    const pet=b.pet,snuggle=pet.pleasure.x*(1-.69*pet.back.x);
    x+=pt.headW*(R-u+m.turn.x*.96+(b.key==='cat'?.22:.073)*snuggle*pet.side.x);
    y+=pt.headW*(C*forward-S*up+.46*m.reach.x);
    z+=pt.headW*(S*forward+C*up+.65*m.nod.x);
    z+=pt.nose*m.sniff.x+pt.muzzle*.029*m.whisker.x;
    x-=pt.nose*m.sniff.x*.5;
    y+=pt.nose*m.sniff.x*.25;
    x+=pt.pad*(pt.x<m.pivot?-1:1)*m.whisker.x*.055;
    z-=pt.ear*pet.pleasure.x*(b.key==='pom'?.163:b.key==='hamster'?.114:.033);
  }
  const contact=b.pet;
  const local=contact.pressure.x>.001?contact.pressure.x*exp(-.98*((pt.x-contact.cx)**2+(pt.y-contact.cy)**2+(pt.z-contact.cz)**2)):0;
  const coat=local*(1-.84*pt.face);
  z-=coat*.131;x+=coat*.08*contact.direction.x;
  const H=b.m.cz;
  const u=x*cos(j)-y*sin(j),v=x*sin(j)+y*cos(j);
  const q=(z-H)*cos(r)+v*sin(r);
  const X=u*cos(a)-q*sin(a)+b.x.x,Y=v*cos(r)-(z-H)*sin(r),
    Z=max(0,H+u*sin(a)+q*cos(a)+b.height.x);
  pt.X=X;pt.Y=S*Y-C*Z;pt.D=C*Y+S*Z;
  pt.light=clip(1-.12*local-.023*m.turn.x*pt.headW-.051*dx-.096*abs(dy)+.09*dz-.021*a*x-.014*j*y,.81,1.12);
}
const L=50,J=48;
class Surface{
  constructor(b,atlas,side=false){
    this.animal=b;
    // Per-painter eye layers must not leak a closed pose into another scene.
    this.side=side;
    const tex=side?atlas.lying:atlas;
    this.atlas={width:tex.width,height:tex.height,data:new Uint8ClampedArray(tex.data)};
    this.face=side?new SideFace(b,atlas,this.atlas.data):new Face(b,atlas,this.atlas.data);
    const [lo,hi]=b.rest.m.bounds;
    const m=b.m;
    this.pts=[];this.tris=[];
    for(let j=0;j<=J;j++)for(let i=0;i<=L;i++){
      const p=side?sideVertex(b,lo+(hi-lo-1)*i/L,100+476*j/J):vertex(b,i*(m.right-m.left-1)/L,j*691/J);
      p.Y0=p.Y;
      this.pts.push(p);
      const k=j*(L+1)+i;
      if(i&&j)this.tris.push(k-L-2,k-L-1,k,k-L-2,k,k-1);
    }
    if(side)this.arms=[new Foreleg(this,true,tex,atlas),new Foreleg(this,false,tex,atlas)];
  }
  update(){
    let left=100,right=-100,top=100,bottom=-100;
    const b=this.animal;
    if(b.rest.dial){if(!this.ctrl)fitSkin(this,this.side);flex(this)}
    for(let p of this.pts){
      if(this.side)reclineSide(b,p);
      else{
        pose(b,p);
      }
      if(b.rest.dial)bend(this,p);
      left=min(left,p.X);right=max(right,p.X);top=min(top,p.Y);bottom=max(bottom,p.Y);
    }
    if(this.arms)for(const arm of this.arms)arm.update();
    this.bounds={left,right,top,bottom};
  }
  raster(out,scale,x0,y0,over=null){
    if(!over)this.face.update();
    const {pts,atlas,tris}=this;
    const data=out.data, W=out.width,H=out.height;
    const tx=atlas.data,tw=atlas.width;
    this.last={out,scale,x0,y0};
    if(!over){
      data.fill(0);
      if(this.arms){
        if(!this.mask||this.mask.length!==W*H)this.mask=new Uint8Array(W*H);
        else this.mask.fill(0);
      }
    }
    for(let p of pts){p.sx=(p.X-x0)*scale;p.sy=(p.Y-y0)*scale}
    for(let j=0;j<tris.length;j+=3){
      const a=pts[tris[j]],b=pts[tris[j+1]],c=pts[tris[j+2]];
      const ax=a.sx,ay=a.sy,bx=b.sx-ax,by=b.sy-ay,cx=c.sx-ax,cy=c.sy-ay;
      const det=bx*cy-by*cx;if(det<.00001)continue;
      const x1=max(0,Math.floor(min(ax,b.sx,c.sx))),x2=min(W,Math.ceil(max(ax,b.sx,c.sx)));
      const y1=max(0,Math.floor(min(ay,b.sy,c.sy))),y2=min(H,Math.ceil(max(ay,b.sy,c.sy)));
      const ux=cy/det,vx=-by/det,uy=-cx/det,vy=bx/det;
      const us=b.u-a.u,ut=c.u-a.u,vs=b.v-a.v,vt=c.v-a.v;
      for(let y=y1;y<y2;y++){
        const fy=y+.5-ay,fx=x1+.5-ax;
        let s=fx*ux+fy*uy,t=fy*vy+fx*vx;
        let n=(y*W+x1)*4;
        for(let x=x1;x<x2;x++,s+=ux,t+=vx,n+=4){
          if(s<-.000001||t<-.000001||s+t>1.000001)continue;
          const U=a.u+s*us+t*ut,V=a.v+s*vs+t*vt;
          const i=U|0,k=V|0;
          const src=(k*tw+i)*4,below=src+tw*4;
          if(!(tx[src+3]|tx[src+7]|tx[below+3]|tx[below+7]))continue;
          const u=U-i,v=V-k,d=(1-u)*(1-v),e=u*(1-v),f=(1-u)*v,g=u*v;
          const l=a.light+s*(b.light-a.light)+t*(c.light-a.light);
          if(over){
            const alpha=this.opacity*(tx[src+3]*d+tx[src+7]*e+tx[below+3]*f+tx[below+7]*g)/255;
            if(alpha<.005)continue;
            const total=alpha+(1-alpha)*data[n+3]/255;
            for(let ch=0;ch<3;ch++){
              const value=tx[src+ch]*d+tx[src+4+ch]*e+tx[below+ch]*f+tx[below+4+ch]*g;
              data[n+ch]=mix(data[n+ch],value*l,alpha/total);
            }
            data[n+3]=total*255;
            if(alpha>.48)over[n>>2]=1;
            continue;
          }
          for(let ch=0;ch<4;ch++){
            const value=tx[src+ch]*d+tx[src+4+ch]*e+tx[below+ch]*f+tx[below+4+ch]*g;
            data[n+ch]=ch===3?value:value*l;
          }
        }
      }
    }
    if(this.arms)for(const arm of this.arms)if(arm.active){
      arm.shadowOn(out,scale,x0,y0);
      Surface.prototype.raster.call(arm,out,scale,x0,y0,this.mask);
    }
  }
  hit(x,y){
    if(!this.last)return null;
    const {scale,x0,y0,out}=this.last;
    const i=Math.floor((x-x0)*scale),j=Math.floor((y-y0)*scale);
    if(i<0||i>=out.width||j<0||j>=out.height||out.data[(j*out.width+i)*4+3]<52)return null;
    let best=Infinity,p=null;
    for(const k of this.pts){
      const d=(x-k.X)**2+(y-k.Y)**2;
      if(d<best){best=d;p=k}
    }
    const pt=[p.x,p.y,p.z];
    if(this.side){
      const m=this.animal.m;
      const paw=this.mask?.[j*out.width+i];
      const covered=this.arms.some(arm=>!arm.active&&p.leg[+arm.far]>.65);
      if(!paw&&!covered)pt.belly=onBelly(this.animal,p);
      pt.local=p.head>.38?[m.face[0]+(p.x-this.animal.rest.sideX)*38,234]:
        [m.backX+82,317];
    }
    return pt;
  }
  grid(p){
    p.save();p.lineWidth=.026;p.strokeStyle='#fefefe94';
    const show=(a,b)=>{
      const i=((a.v|0)*this.atlas.width+(a.u|0))*4;
      if(this.atlas.data[i+3]<138)return;
      p.moveTo(a.X,a.Y);p.lineTo(b.X,b.Y);
    };
    p.beginPath();
    for(let j=1;j<=J;j++)for(let i=1;i<=L;i++){
      const k=j*(L+1)+i;
      if(j%2===0)show(this.pts[k],this.pts[k-1]);
      if(i%2===0)show(this.pts[k],this.pts[k-L-1]);
    }
    p.stroke();p.restore();
  }
}

// ── view.js ──
function rodPose(b,near){
  const side=near?1:-1,R=smooth(b.active.x),h=b.height.x;
  const energy=sat(b.squeeze.x),pressure=(b.hand?0:b.force)/100;
  const close=energy*(.59+.41*pressure);
  const tip=b.pivot.x;
  const spread=1.19-close*.38;
  const X=b.x.x+tip+side*spread;
  // Keep the near rod alongside the torso, below the head.
  const Y=(near?-.46:-3.37)+side*(1-close)*.67-C*h-
    (b.level.x-b.m.cz)*(near?.74:.34)+
    (b.pitch.x*-1)*(X-b.x.x)-.08*sin(b.time*3.3)*energy;
  const x=mix(13.56+.43*side,X,R),y=mix(5.77+.087*side,Y,R);
  const angle=mix(-1.157-.009*side,near?-.287:-.177,R);
  const len=mix(13.43,(19.6-tip*.15)/cos(angle),R);
  return {x,y,angle,len,near};
}
function rod(p,r,b){
  const {x,y,angle,len}=r;
  p.save();p.translate(x,y);p.rotate(angle);
  const active=smooth(b.active.x);
  if(r.near&&active>.1){
    p.save();p.globalAlpha=active*b.squeeze.x*.60;
    const sh=p.createRadialGradient(0,.09,0,0,.13,.83);
    sh.addColorStop(0,'#352210');sh.addColorStop(.48,'#47261188');sh.addColorStop(1,'#7d402000');
    p.fillStyle=sh;p.fillRect(-1,-1,2,2);p.restore()
  }
  const band=(a,d,rad,colors)=>{
    let g=p.createLinearGradient(0,-rad,0,rad);
    for(let [k,color] of colors)g.addColorStop(k,color);
    p.fillStyle=g;p.fillRect(a,-.51,d-a,1.02);
  };
  let grd=p.createLinearGradient(0,0,len,0);
  grd.addColorStop(0,'#44231157');grd.addColorStop(.35,active>.8?'#4d2f1718':'#51271247');grd.addColorStop(1,active>.8?'#33180800':'#33180840');
  p.save();p.translate(-.10,.17);p.strokeStyle=grd;p.lineCap='round';
  for(let i=0;i<5;i++){p.globalAlpha=.19;p.lineWidth=.29+.136*i;p.beginPath();p.moveTo(0,0);p.lineTo(len,0);p.stroke()}
  p.restore();
  p.save();p.beginPath();p.moveTo(0,-.162);p.lineTo(len*.73,-.278);p.lineTo(len,-.28);
  p.arc(len,0,.28,-Math.PI/2,Math.PI/2);p.lineTo(len*.73,.278);p.lineTo(0,.162);
  p.arc(0,0,.162,Math.PI/2,1.5*Math.PI);p.closePath();p.clip();
  const wood=[[0,'#52250e'],[.13,'#a45e31'],[.29,'#d98e54'],[.51,'#ae6836'],[.77,'#843b17'],[1,'#421f11']];
  band(-.2,len+.34,.226,wood);band(-.2,len*.18,.169,wood);
  for(let i=0;i<11;i++){
    const t=.98*sin(i*7.4);p.strokeStyle=i%2?'#ffe3a348':'#6d391861';
    p.beginPath();p.moveTo(.015,t*.152);p.lineTo(len*.56,t*.251);p.lineWidth=.009+(i%3)*.004;p.stroke()
  }
  band(.54*len,len+.39,.281,[[0,'#441609'],[.16,'#832d1a'],[.25,'#ac4e35'],[.37,'#853326'],[.6,'#692014'],[1,'#30150e']]);
  for(let q of [len*.54-.28,len*.54,len*.54+.22,len-.35]){
    band(q,q+.072,.28,[[0,'#6a3718'],[.26,'#ffe9ae'],[.48,'#eeb85c'],[.85,'#a36221'],[1,'#6b3015']]);
  }
  p.beginPath();p.moveTo(0,-.072);p.lineTo(.83*len,-.162);p.strokeStyle='#ffe5c18c';p.lineWidth=.026;p.stroke();
  p.restore();
  // Fully round polished maple end, including the exposed front face.
  const rad=mix(.29,.405,active);
  const g=p.createRadialGradient(-.104,-.132,.012,0,0,rad);
  for(const [t,c] of [[0,'#ffde9f'],[.18,'#e6af75'],[.42,'#d59456'],[.73,'#b36c37'],[.9,'#85431c'],[1,'#602f12']])g.addColorStop(t,c);
  p.fillStyle=g;p.beginPath();p.arc(0,0,rad,0,Math.PI*2);p.fill();p.restore();
}
function shade(p,b){
  function layer(x,y,rx,ry,opacity){
    p.save();p.translate(x,y);p.scale(rx,ry);
    const g=p.createRadialGradient(0,0,0,0,0,1);
    g.addColorStop(0,'#281b13');g.addColorStop(.52,'#34251bba');g.addColorStop(.83,'#3d2b1d40');g.addColorStop(1,'#45291500');
    p.fillStyle=g;p.globalAlpha=opacity;p.fillRect(-1,-1,2,2);p.restore();
  }
  const x=b.x.x,h=b.height.x,q=b.rest.q,w=(b.key==='hamster'?4.45:5.15)+1.32*q;
  layer(x+1.23+h*.34,.5+h*.216,w*1.31+h*.22,2.51+h*.16,.29/(1+.108*h));
  layer(x+.21,.69-.35*q,w*1.12,1.77,(.51-.20*q)/(1+h*2.88));
  layer(x,1.23-.53*q,w,.64,(.53-.37*q)*exp(-h*2.9));
  for(const e of b.m.feet)layer(x+(e[0]-b.m.mid)/b.m.scale,1.59,1.46,.39,.41*(1-q)*exp(-h*5));
  if(q){
    const r=b.rest;
    layer(x+r.x,1.13,2.96,.56,.48*q);
    layer(x+.38,.99,3.11,.51,.36*q);
    layer(x+w*.65,1.32,2.80,.49,.47*q);
  }
}
class Painter{
  constructor(b,atlas,canvas){
    this.b=b;this.surf=this.front=new Surface(b,atlas);this.atlas=atlas;
    this.off=canvas;this.ctx=canvas.getContext('2d');
  }
  paint(p,density=30,wire=false){
    const b=this.b,r=b.rest,weight=r.aura||0;
    if(r.dial&&!this.side){
      this.side=new Surface(b,this.atlas,true);
      fitSkin(this.side,true);
    }
    const f=this.surf=weight>.5?this.side:this.front;
    const u=clip(density,17,47),W=Math.ceil(u*14.7),H=Math.ceil(u*14.7);
    if(!this.data||W!==this.off.width){
      this.off.width=W;this.off.height=H;this.data=this.ctx.createImageData(W,H);this.extra=null;
    }
    const x0=b.x.x-7.35,y0=-11.16-C*b.height.x;
    if(weight>0&&weight<1){
      if(!this.extra)this.extra=this.ctx.createImageData(W,H);
      this.front.update();this.side.update();
      this.front.raster(this.data,u,x0,y0);this.side.raster(this.extra,u,x0,y0);
      // The abdomen and paws emerge at different stages of rotation.
      // Composite the views once with premultiplied coverage at hair edges.
      const A=this.data.data,B=this.extra.data;
      for(let j=0,n=0;j<H;j++)for(let i=0;i<W;i++,n+=4){
        if(!(A[n+3]||B[n+3]))continue;
        const w=smooth(weight*3-2+2*smooth((i/u-2.3)/10.3));
        const ab=B[n+3]*w,a=A[n+3]*(1-w)+ab;
        if(a>.01)for(let c=0;c<3;c++)A[n+c]=mix(A[n+c],B[n+c],ab/a);
        A[n+3]=a;
      }
    }else{
      f.update();f.raster(this.data,u,x0,y0);
    }
    this.ctx.putImageData(this.data,0,0);
    shade(p,b);
    const rods=[rodPose(b,false),rodPose(b,true)];
    if(!b.hand)rod(p,rods[0],b);
    p.drawImage(this.off,x0,y0,W/u,H/u);
    if(wire)f.grid(p);
    if(!b.hand)rod(p,rods[1],b);
  }
}

// ── app.js ──
const $=id=>document.getElementById(id);
const html='<!doctype html>\n'+document.documentElement.outerHTML;
const pauseIcon=$('pause').innerHTML,playIcon='<svg viewBox="0 0 24 24"><path d="M7 4v16l13-8Z" fill="currentColor"/></svg>';
const stage=$('stage'),p=stage.getContext('2d'),hint=$('hint'),table=$('table');
const canvas=()=>document.createElement('canvas');
let animal,view,atlas,ratio,cx,cy,unit,paused=false,wire=false,slow=false;
let ptr=null,time=0,prev=0,drawn=0;
const mark=(id,s)=>$(id).setAttribute('aria-pressed',String(s));
function sync(){
  const b=animal;
  for(let id of Object.keys(profiles))mark(id,id===b.key);
  mark('slow',slow);mark('mesh',wire);mark('chop',!b.hand);mark('hand',b.hand);
  $('slow').textContent=slow?'¼×':'1×';
  $('slow').title=slow?'通常再生に戻す':'スロー再生に切り替える';
  $('pause').innerHTML=paused?playIcon:pauseIcon;
  $('pause').title=paused?'再生（スペース）':'一時停止（スペース）';
  $('pause').setAttribute('aria-label',paused?'再生':'一時停止');
  hint.classList.toggle('is-paused',paused);
  document.body.classList.toggle('handMode',b.hand);
  document.querySelector('h1').textContent=b.m.name+'の物理演算';
  document.querySelector('.roman').textContent=b.m.en+' PHYSICS';
  stage.setAttribute('aria-label','皿の上の'+b.m.name+'。頭や背中を横や下に何度か撫でると寝転びます。寝転んだらお腹も撫でられます。タップで起こし、上にドラッグして持ち上げます。');
  for(let key of ['hard','damp','g','force']){
    $(key).value=key==='g'?Math.round(b.g*10):b[key];
    $(key+'Val').textContent=key==='g'?b.g.toFixed(1)+' G':b[key];
  }
  $('force').style.setProperty('--power',b.force+'%');
  $('force').disabled=b.hand;
  state();
}
function state(){
  const b=animal;
  const text=paused?'一時停止中　再生する':
    b.held&&!b.hand&&b.force<13?'挟む力を上げると、持ち上がります':
    b.rest.down?'お腹を横に撫でる　タップで起こす':
    ptr?.kind==='pet'&&!b.engaged?'そのまま何度か撫でると寝転びます':
    b.action==='demo'?'持ち上げたまま、撫でたりつついたりできます':
    ptr?.kind==='lift'?'左右に移動、離すと皿に戻ります':
    b.hand?'横に撫でて寝かせる　上に引いて持ち上げる':
    '横に撫でて寝かせる　上に引いてつまむ';
  const tag=hint.querySelector('span');
  if(tag.textContent!==text)tag.textContent=text;
  const txt=b.action==='demo'?'おろす':'持ち上げる';
  if($('lift').querySelector('span').textContent!==txt)$('lift').querySelector('span').textContent=txt;
}
function draw(){
  if(!view||!unit)return;
  p.setTransform(1,0,0,1,0,0);p.clearRect(0,0,stage.width,stage.height);
  p.setTransform(ratio*unit,0,0,ratio*unit,cx*ratio,cy*ratio);
  const res=unit*max(1.22,ratio);
  view.paint(p,res,wire);
  if(!$('panel').hidden)$('thickness').textContent=animal.height.x.toFixed(2)+' cm';
}
function layout(){
  if(!view)return;
  const w=innerWidth,h=innerHeight,narrow=w<=540&&h>=500;
  const top=document.querySelector('header').getBoundingClientRect().bottom;
  const limit=hint.offsetHeight?hint.getBoundingClientRect().top:document.querySelector('.tray').getBoundingClientRect().top;
  const upper=h<500?10:min(102,max(46,h*.103));
  unit=max(2,min(w/(narrow?24.45:25.3),h/27.8,(limit-upper)/17.4));
  cx=w*.5;cy=min((limit+upper)/2+1.33*unit,limit-7.33*unit);
  if(h<500)cy=min(h*.535,limit-6.92*unit);
  if(narrow)cy=min(h*.478,limit-7.45*unit);
  if(h>=500)cy=min(limit-7.22*unit,max(cy,13.85*unit+8));
  const cap=w<720&&h>=500?top+7:17;
  const high=(animal.m.floor-animal.m.top)/animal.m.scale-1.15;
  animal.limit=clip(((cy-cap)/unit-high-.65)/C,1.3,6.55);
  animal.side=clip(w*.5/unit-6.58,1.4,3.65);
  if(animal.action==='demo')animal.targetH=animal.limit*.86;
  const y=cy-26*unit,x=cx-38*unit;
  table.style.cssText='width:'+76*unit+'px;height:'+52*unit+'px;left:'+x+'px;top:'+y+'px';
  $('fill').hidden=x<0&&x+76*unit>w&&y+2*unit<0&&y+50*unit>h;
  ratio=min(devicePixelRatio||1,2,Math.sqrt(4100000/(w*h)));
  stage.width=Math.ceil(w*ratio);stage.height=Math.ceil(h*ratio);
  draw();
}
function advance(now){
  requestAnimationFrame(advance);
  if(paused||document.hidden){prev=now;return}
  const active=ptr||animal.rest.moving||animal.time<animal.rx.wake||animal.engaged||animal.wave||abs(animal.active.v)>.001||animal.time-animal.tapped<1.55;
  if(now-drawn<(active?15:32))return;
  time+=prev?min(.095,(now-prev)*.001)*(slow?.25:1):dt;prev=drawn=now;
  const lying=animal.rest.down;
  while(time>=dt){time-=dt;animal.step()}
  if(lying!==animal.rest.down)state();
  draw();
}
function detach(){
  const save=ptr;ptr=null;animal.pet.leave();
  if(save&&stage.hasPointerCapture(save.id))stage.releasePointerCapture(save.id);
  stage.style.cursor='';animal.aim(null)
}
function stop(){
  if(!animal)return;
  detach();animal.release();state();
}
function choose(key,reset=false,defaults=false){
  const old=animal;
  if(old)detach();
  animal=new Animal(key);
  if(old&&!defaults){
    animal.hand=old.hand;animal.force=old.force;animal.g=old.g;
    if(reset){animal.hard=old.hard;animal.damp=old.damp}
  }
  view=new Painter(animal,atlas,canvas());
  paused=false;prev=0;time=0;
  sync();layout();
}
function force(v){
  animal.force=clip(Math.round(v),0,100);
  $('force').value=animal.force;$('forceVal').textContent=animal.force;
  $('force').style.setProperty('--power',animal.force+'%');state()
}
function panel(show){
  $('panel').hidden=!show;$('settings').setAttribute('aria-expanded',String(show));
  if(show){$('panel').scrollTop=0;draw()}
}
function resume(){if(paused){paused=false;prev=0;sync()}}
function togglePause(){if(ptr)stop();paused=!paused;prev=0;sync()}
function tool(hand){if(animal.hand===hand)return;stop();animal.hand=hand;sync();draw()}
function automatic(){
  resume();detach();
  if(animal.held)animal.release();
  else animal.grip(0,true);
  state()
}
function pick(x,y){return view.surf.hit((x-cx)/unit,(y-cy)/unit)}
function at(e){return pick(e.clientX,e.clientY)}
function bindUI(){
  for(const k of Object.keys(profiles))$(k).onclick=()=>choose(k);
  $('reset').onclick=()=>choose(animal.key,true);
  $('pause').onclick=togglePause;hint.onclick=()=>{if(paused)resume()};
  $('slow').onclick=()=>{slow=!slow;sync()};
  $('lift').onclick=automatic;
  $('chop').onclick=()=>tool(false);$('hand').onclick=()=>tool(true);
  $('force').oninput=e=>force(+e.target.value);
  $('tap').onclick=()=>{resume();animal.tap();state()};
  $('shake').onclick=()=>{resume();animal.rock()};
  $('defaults').onclick=()=>{slow=false;wire=false;choose(animal.key,false,true)};
  $('settings').onclick=()=>panel($('panel').hidden);
  $('close').onclick=()=>{panel(false);$('settings').focus()};
  $('mesh').onclick=()=>{wire=!wire;sync();draw()};
  for(let id of ['hard','damp','g'])$(id).oninput=e=>{
    animal[id]=+e.target.value/(id==='g'?10:1);sync()
  };
  $('save').onclick=()=>savePage('Animal-Belly.html');
  window.addEventListener('pointerdown',e=>{
    if(!$('panel').hidden&&!e.target.closest('#panel,#settings')&&(innerWidth<980||e.target===stage))panel(false);
  },true);
  stage.onpointerdown=e=>{
    if(ptr||!e.isPrimary||e.button!==0)return;
    const pt=at(e);if(!pt)return;
    resume();e.preventDefault();
    ptr=new Gesture(e,pt,animal,unit);
    stage.setPointerCapture(e.pointerId);stage.style.cursor='grab';
    animal.aim(null);state()
  };
  stage.onpointermove=e=>{
    if(!e.isPrimary)return;
    if(!ptr){
      if(paused)return;
      const pt=at(e);
      stage.style.cursor=pt?'grab':'';
      if(animal.held)return;
      // Keep the resting chopsticks out of the way of the hand.
      animal.aim(pt?pt[0]:null,pt?.[2]);return;
    }
    if(ptr.id!==e.pointerId)return;
    const kind=ptr.kind,down=animal.rest.down;
    ptr.move(animal,e,unit,pick);
    if(kind!==ptr.kind||down!==animal.rest.down){
      stage.style.cursor=ptr.kind==='lift'?'grabbing':'grab';
      state()
    }
  };
  stage.onpointerup=e=>{
    if(!ptr||ptr.id!==e.pointerId)return;
    const pressed=ptr;
    pressed.move(animal,e,unit,pick);
    pressed.end(animal);detach();state()
  };
  stage.onpointercancel=stage.onlostpointercapture=e=>{
    if(ptr?.id===e.pointerId){ptr.end(animal,true);detach();state()}
  };
  stage.onpointerleave=()=>{if(!ptr)animal.aim(null)};
  window.addEventListener('blur',()=>{if(ptr)stop();else animal.aim(null)});
  document.addEventListener('visibilitychange',()=>{if(document.hidden&&ptr)stop()});
  window.addEventListener('resize',()=>{if(ptr)stop();layout()});
  stage.addEventListener('wheel',e=>{
    if(!animal.hand&&(animal.held||animal.hover)){
      e.preventDefault();force(animal.force+(e.deltaY<0?3:-3))
    }
  },{passive:false});
  window.addEventListener('keydown',e=>{
    if(e.key==='Escape'){stop();panel(false);resume()}
    if(e.code==='Space'&&!e.repeat&&!e.target.closest('button,input,summary')){e.preventDefault();togglePause()}
  });
}
async function start(){
  $('fill').src=table.src;
  await Promise.all([$('atlas').decode(),$('faces').decode(),$('lying').decode(),table.decode()]);
  const tex=canvas(),image=$('atlas');
  tex.width=image.naturalWidth;tex.height=image.naturalHeight;
  const context=tex.getContext('2d');context.drawImage(image,0,0);
  atlas=context.getImageData(0,0,tex.width,tex.height);
  const lying=$('lying');
  tex.width=lying.naturalWidth;tex.height=lying.naturalHeight;
  context.drawImage(lying,0,0);atlas.lying=context.getImageData(0,0,tex.width,tex.height);
  const faces=$('faces');
  tex.width=faces.naturalWidth;tex.height=faces.naturalHeight;
  context.drawImage(faces,0,0);atlas.faces=context.getImageData(0,0,tex.width,tex.height);
  const requested=new URLSearchParams(location.search).get('animal');
  choose(Object.hasOwn(profiles,requested)?requested:'hamster');bindUI();requestAnimationFrame(advance);
}
start().catch(err=>{hint.querySelector('span').textContent='読み込みに失敗しました。再読み込みしてください。';console.error(err)});

// ── pack.js ──
// 「HTMLを保存」ではこのページが実行しているコードと絵を一つにまとめる。
async function offlinePage(){
  if(location.protocol==='file:')return html;
  const get=async path=>{
    const r=await fetch(path);
    if(!r.ok)throw Error(path);
    return r;
  };
  const items=[...new Set(Array.from(html.matchAll(/src="([a-z]+\.(?:webp|png))"/g),m=>m[1]))];
  const images=await Promise.all(items.map(async name=>{
    const blob=await (await get(name)).blob();
    return new Promise((resolve,reject)=>{
      const reader=new FileReader();
      reader.onload=()=>resolve([name,reader.result]);reader.onerror=reject;
      reader.readAsDataURL(blob);
    });
  }));
  let out=html;
  for(const [name,url] of images)out=out.replaceAll('src="'+name+'"','src="'+url+'"');
  out=out.replaceAll('href="/','href="https://tomtomyoung.github.io/');
  const code=await (await get('engine.js')).text();
  const mark='<script src="engine.js">'+'<'+ '/script>';
  return out.replace(mark,()=>'<script>\n'+code+'\n<'+ '/script>');
}
async function savePage(filename){
  const button=$('save');button.disabled=true;
  try{
    const output=await offlinePage();
    const a=document.createElement('a');
    a.download=filename;
    a.href=URL.createObjectURL(new Blob([output],{type:'text/html;charset=utf-8'}));
    document.body.append(a);a.click();a.remove();
    setTimeout(()=>URL.revokeObjectURL(a.href),30000);
  }catch(error){
    alert('保存できませんでした。通信を確認してからもう一度お試しください。');
  }finally{button.disabled=false}
}

})();
