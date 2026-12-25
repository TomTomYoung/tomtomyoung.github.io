// Distance along the plate diameter, in 1/1000ths of its width, plus height.
// The material solver works in the local frame of each moving centre of mass.
const makeBody=typeof module==='undefined'?createFood:require('./food.js');
// Name, tactic, mass, speed, drive, wind-up seconds, shadow, scale, height.
const roster={
  silk:   ['絹ごし豆腐','素早く踏み込み、先手で押す',.96,1.14,1.065,.54,99,19.3,92],
  cotton: ['木綿豆腐','重さと摩擦で踏みとどまる',1.10,.88,.96,.81,101,19.3,97],
  pudding:['プリン','高く跳んで上から崩す',.94,1.01,1.02,.61,95,21.8,100],
  konjac: ['こんにゃく','よく弾む。ため突進が強い',1.07,.91,1.10,.81,111,19,68],
  slime:  ['スライム','衝撃を吸収。伸びて追撃',1.01,.96,.93,.75,103,18.8,81],
  agar:   ['ところてん','短いためで連続突進',.97,1.05,.976,.415,100,18.4,59],
  egg:    ['生卵','滑って加速。黄身を守ろう',.92,1.28,1.06,.49,93,19.8,53]
};
// Dynamic friction, restitution, fracture work (relative game units).
const material={
 silk:  [.52,.32,1.01], cotton:[.74,.16,1.11], pudding:[.51,.75,1.09],
 konjac:[.43,.86,1.20], slime: [.63,.10,1.18], agar:[.47,.24,1.07], egg:[.29,.29,1.03]
};
const cutTo=(x,a,b)=>Math.min(b,Math.max(a,x));
const neutral=()=>({move:0,jump:false,press:false,hold:false,block:false});
const approach=(x,t,s)=>x+cutTo(t-x,-s,s);
const edge=500;
function scaleBody(p){
 const high=1-.18*p.charge-(p.guard?.19:0)-p.squash*.77+(p.dives?.11:0);
 const wide=(1+(1-high)*.58)*(p.dash>0?(p.type==='slime'?1.26:1.12):1);
 return [wide,high];
}
function surface(p){
 const [wide,high]=scaleBody(p);
 p.profile=p.model.skinProfile();
 p.wx=p.unit*wide;p.hz=p.unit*high;
 p.height=cutTo(p.profile.height*p.hz*.875,p.baseH*.50,p.baseH*1.47);
}
function reach(p,side,h){
 const band=cutTo(Math.floor(5*h/p.height),0,4);
 const radii=side*(p.i?-1:1)>0?p.profile.right:p.profile.left;
 return cutTo(radii[band]*p.wx,0,1.62*p.radius);
}
// A sampled common normal. Ignore empty slices and average the heights
// of near-maximal contacts; a broad contact spreads the work over more area.
function overlap(a,b,dir){
 const floor=Math.max(a.z,b.z),roof=Math.min(a.z+a.height,b.z+b.height);
 if(roof<=floor)return null;
 let span=0,weight=0,h=0;
 for(let k=0;k<12;k++){
   const z=floor+(roof-floor)*(k+.5)/12;
   const r=reach(a,dir,z-a.z),s=reach(b,-dir,z-b.z);
   if(r<1||s<1)continue;
   const width=r+s;
   if(width>span+14){weight=0;h=0}
   span=Math.max(span,width);
   if(width>=span-14){h+=z;weight++}
 }
 return {span:Math.max(span,(a.radius+b.radius)*.52),
         z:weight?h/weight:(floor+roof)/2,area:weight/12};
}
class Bout{
 constructor(types,signal=()=>{},random=Math.random,models=[]){
   this.signal=signal;this.random=random;
   this.f=types.map((type,i)=>{
    const [name,style,mass,speed,force,rate,radius,unit,baseH]=roster[type];
    const [mu,bounce,tough]=material[type];
    const model=models[i]||makeBody(type);
    return {type,i,name,mass,speed,force,rate,radius,unit,baseH,mu,bounce,tough,
      model,visc:model.visc,hard:model.hard}
   });
   this.reset(false);
 }
 reset(refresh=true){
  this.elapsed=0;this.freeze=0;this.result=null;this.cool=0;this.graze=0;
  this.steps=0;this.contacts=0;this.lastContacts=0;this.maxPenetration=0;this.crossings=0;
  this.bots=[0,1].map(()=>({think:.23+this.random()*.18,move:0,hold:0,block:0,wait:0}));
  this.f.forEach((p,i)=>{
    if(refresh)p.model.reset();
    Object.assign(p,{
     x:i?228:-228,z:0,v:0,vz:0,face:i?-1:1,move:0,ready:0,charge:0,wind:false,
     dash:0,power:0,dives:false,landing:false,stun:0,guard:false,parry:0,brace:0,
     flash:0,squash:0,brake:0,out:false,jumpQueue:0,queued:0,damage:0,
     broken:false,crackSide:1,hitZ:0,victor:false,load:0
    });
    surface(p);
  });
 }
 brain(dt,level,i=1){
  const a=this.bots[i],p=this.f[i],b=this.f[1-i],d=Math.abs(b.x-p.x),dir=Math.sign(b.x-p.x)||(i?-1:1);
  const rng=this.random;
  // A successful parry gives time for a follow-up. Stronger opponents
  // exploit the opening by chasing, or by leaping across a charging foe.
  if(a.chase>0&&!p.stun){
    a.chase-=dt;
    return {move:dir,hold:a.chase>0,press:!p.wind&&a.chase>.08,jump:false,block:false};
  }
  if(a.escape>0&&!p.stun){
    a.escape-=dt;
    const crossed=a.run*dir===-1;
    if(crossed&&p.z>48&&d<263){a.escape=0;return {move:0,jump:false,block:false,press:true,hold:false}}
    return {move:a.run,hold:false,jump:false,block:false,press:false}
  }
  if(p.stun>0){
    a.chase=0;a.escape=0;a.hold=0;a.block=0;a.wait=Math.min(a.wait,.20);a.think=p.stun+.012;
    a.response=1;
  }
  if(this.elapsed<.6&&level===2)a.think-=dt*.66;
  a.think-=dt;a.hold-=dt;a.block-=dt;a.wait-=dt;
  let jump=false,press=false;
  if(a.think<=0){
    a.think=[.27,.16,.089][level]*(.79+.55*rng());
    if(level>0&&d<330&&Math.abs(p.x)>188&&p.x*dir<0&&!p.stun&&!p.dash&&!p.wind&&!p.z&&!p.brake&&
       (p.x*b.v>0||b.wind)&&rng()<[0,.13,.57][level]){
      a.escape=.52;a.run=dir;a.hold=0;a.block=0;
      return {move:dir,jump:true,block:false,press:false,hold:false}
    }
    const lost=p.stun>0||Math.abs(p.x)>320&&p.v*p.x>0;
    if(level===2&&b.ready>.01&&b.ready<.143&&b.z===0&&d<291&&p.brace<=0&&p.stun<=0&&!p.wind&&!p.dash&&!p.z&&rng()<.63){
      a.block=.254;a.wait=.232;
    }
    const incoming=b.wind&&b.charge>.37||b.dash>0;
    const near=d<383;
    // Following a hit, mix up recovery. Do not read a human input until
    // its wind-up or movement can be seen by the simulated opponent.
    if(level&&near&&!p.stun&&!p.dash&&!p.wind&&!p.z&&a.block<=0&&a.response>0){
      const choice=rng();
      if(choice<[0,.14,.10][level]){jump=true;a.wait=.15}
      else if(choice<[0,.40,.45][level]){a.block=.19+rng()*.13;a.wait=a.block*.91}
      else a.wait=0;
      a.response=0;
      if(!jump&&a.block<=0&&level===2&&d<370&&!p.ready){a.hold=rng()<.38?.057:.215;press=true;a.wait=.34}
    }
    if(!p.stun&&incoming&&near&&!p.z&&!p.wind&&!p.dash&&!a.response&&a.block<=0&&rng()<[.03,.17,.37][level]){
      if(b.charge>.84||rng()<.31){jump=true;a.wait=.13}
      else{a.block=.23+rng()*.16;a.wait=a.block}
    }

    a.move=lost?-Math.sign(p.x):d>245||Math.abs(p.x)>280?dir:Math.abs(p.x)<130&&rng()<.28?0:dir;
    if(!jump&&!p.wind&&p.stun<=0&&p.dash<=0&&a.hold<=0&&a.wait<=0&&p.ready<=.055&&a.block<=0){
      if((b.wind&&b.charge>.48||b.dash>0)&&d<433&&rng()<[.07,.29,.49][level]&&p.z===0){
        if(rng()<.6)a.block=.32+rng()*.2;
        else jump=true;
        a.wait=.19;
      }else if(p.z>42&&d<255&&rng()<.85){
        press=true;a.wait=.41;
      }else if(p.z===0&&d<(.64+rng()*.51)*565){
        if(d<338&&rng()<[.11,.14,.19][level]){
          jump=true;a.wait=.1;
        }else if(rng()<[.48,.72,.89][level]){
          let power=d>366?.65+rng()*.4:rng();

          if(level===0)power*=.65;
          if(b.guard&&level>0)power=1;
          if(level>0&&b.wind&&d<310)power*=.34;
          if(level===2&&d<320&&!b.guard)power=rng()<.45?.26+rng()*.16:.04+rng()*.135;
          a.hold=power*p.rate+.025;press=true;
          a.wait=a.hold+[.71,.39,.19][level]+rng()*.21;
        }
      }
    }
  }
  return {move:a.move,hold:a.hold>0,press,jump,block:a.block>0};
 }
 drive(p,input,dt){
  const dec=k=>p[k]=Math.max(0,p[k]-dt);
  const wasDashing=p.dash>0;
  for(const key of ['ready','dash','stun','parry','brace','flash','squash','brake','jumpQueue','queued'])dec(key);
  if(input.jump)p.jumpQueue=.107;
  if(input.press)p.queued=.118;

  if(wasDashing&&!p.dash){p.v*=.41;p.brake=.125}
  p.landing=false;
  if(p.stun>0){
    p.guard=false;p.jumpQueue=0;p.queued=0;
    p.v*=Math.exp(-dt*(p.z>0?1.62:1.35+3.18*p.mu+1.22*p.visc));
  }else if(!p.dash&&!p.dives){
    const grounded=p.z===0;
    const guard=grounded&&input.block&&!p.wind&&!p.brake&&!p.queued;
    if(guard&&!p.guard&&!p.brace){p.parry=.16;p.brace=.66;this.signal('guard',p)}
    p.guard=guard;
    if(!guard)p.parry=0;
    if(grounded&&p.jumpQueue&&!p.wind&&!p.brake){
      p.vz=p.type==='pudding'?1225:986+101*p.bounce;p.jumpQueue=0;p.guard=false;
      p.model.impulse((p.i?1:-1)*p.v*.071,48);p.squash=.075;this.signal('jump',p);
    }
    if(p.queued&&!p.ready&&!p.wind&&!p.guard&&!p.brake){
      p.queued=0;
      if(!grounded||p.vz>0){
        p.dives=true;p.vz=-1540;p.v*=.54;p.ready=.46;
        this.signal('dive',p);
      }else{p.wind=true;p.charge=0;this.signal('wind',p)}
    }
    if(p.wind){
      const old=p.charge;
      p.charge=Math.min(1,p.charge+dt/p.rate);
      if(p.charge===1&&old<1)this.signal('full',p);
      if(!input.hold){
        const power=p.charge;
        p.dash=(.15+.068*power)*(p.type==='slime'?1.29:1);
        p.power=power;p.charge=0;p.wind=false;p.guard=false;
        p.ready=p.dash+(p.type==='agar'?.16:.30)+power*.075;
        p.v=p.face*(1010+540*power)*Math.sqrt(p.speed)*(1-.09*p.damage);
        p.model.impulse((p.i?1:-1)*p.face*48,-29);this.signal('dash',p);
      }
    }
    if(!p.dash&&!p.dives){
      p.move=p.guard?0:input.move;
      const top=336*p.speed*(p.wind?.47:p.brake?.31:1);
      const acc=p.guard?3900+1180*p.mu:p.z?2090:p.move?2420+1580*p.mu:1140+3880*p.mu;
      p.v=approach(p.v,p.move*top,dt*acc);
    }
  }
  p.x+=p.v*dt;
  let up=p.z>0;
  p.vz-=3100*dt;p.z+=p.vz*dt;
  if(p.z<=0){
    if(up||p.dives){
      p.landing=p.dives;p.squash=p.dives?.21:.12;
      p.model.impulse((p.i?1:-1)*p.v*.03,p.dives?114:70);
      if(p.dives)p.brake=.14;
      this.signal(p.dives?'slam':'land',p);
    }
    p.z=0;p.dives=false;p.vz=0;
  }
 }
 // Project a pressure patch into the material frame, then grow the
 // weakened region according to collision work and local compression.
 load(p,side,z,speed,work,area,down=0){
   const sign=side*(p.i?-1:1),h=cutTo((z-p.z)/p.height,0,1);
   const strain=p.model.loadSurface(sign,h*p.profile.height,speed/18,down);
   if(work<=0)return;
   const concentration=1+.21*(1-area)+.68*strain;
   const fracture=.53*work*concentration*(1-.24*p.visc-.20*p.bounce)/p.tough;
   p.crackSide=sign;p.hitZ=h;
   p.damage=Math.min(1,p.damage+fracture);
   p.model.weaken(p.damage);
 }
 strike(a,b,dir,power,slam,z,area){
   const counter=b.guard&&b.parry>0&&!slam;
   const broken=b.guard&&(slam||power>=.998);
   const resist=b.guard&&!broken;
   const absorb=b.wind&&b.charge>.31&&power<.235&&!slam;
   const closing=slam?1540:cutTo((a.v-b.v)*dir,80,2600);
   const gain=1+Math.min(.43,this.elapsed*.031);
   // A restitution impulse, followed by the attacker's driven follow-through.
   const reduced=a.mass*b.mass/(a.mass+b.mass);
   const e=(.75*a.bounce+.25*b.bounce)*(1-.39*b.visc);
   const drive=slam?815+(a.type==='pudding'?99:0):421+454*power;
   const impulse=reduced*(1+e)*closing*.25+drive*a.force*a.mass*.72;
   const hit=gain*impulse/b.mass;
   const shock=cutTo(impulse/830,.28,1.65);
   const work=(.128+.31*shock*shock)*gain;
   const recoil=.16+.11*a.hard;
   if(counter){
     this.load(a,dir,z,930,.37+.21*power,area,24);
     this.load(b,-dir,z,410,.026,area);
     this.knock(a,-dir,(685+220*b.bounce)*b.force/a.mass,.24,110);
     b.v=0;b.parry=0;b.ready=0;
     if(this.level!=null&&this.random()<[0,.44,.94][this.level])this.bots[b.i].chase=.178;
   }else{
     const transfer=absorb?.38:resist?.33:slam?1.22:1;
     this.load(a,dir,z,hit*.73,work*(resist?.56:recoil),area,9);
     this.load(b,-dir,z,hit,work*transfer,area,slam?88:12);
     if(absorb){
       b.v=dir*hit*.53;b.flash=.074;
       a.v=-dir*310;a.dash=0;a.brake=.127;
     }else{
       this.knock(b,dir,hit*(resist?.30:1),resist?.087:.157+.088*power,
                  resist?0:slam?290:77+80*power);
       a.v=dir*(resist?-425:slam?-50:-85-118*b.bounce);a.dash=0;
       a.brake=resist?.20:.073;
       if(!resist)a.ready=Math.min(a.ready,a.type==='agar'?.25:.368);
     }
   }
   this.freeze=.044+.032*power;this.cool=.097;
   this.signal('hit',a,b,dir,power,counter?'切り返し':absorb?'吸収':resist?'ふんばり':broken?'ふんばり崩し':slam?'のしかかり':power>=.998?'ぶちかまし':'');
 }
 knock(p,dir,v,stun,up){
   p.stun=stun;p.flash=.15;p.wind=false;p.charge=0;p.dash=0;
   p.v=v*dir;p.vz=up;p.dives=false;p.guard=false;p.parry=0;p.queued=0;
   p.ready=Math.min(p.ready,stun+.014);
 }
 contact(dt,oldDir){
  const [a,b]=this.f;
  const gap=Math.abs(b.x-a.x),dir=Math.sign(b.x-a.x)||oldDir;
  const above=(p,q)=>p.z>=q.z+q.height;
  if(above(a,b)||above(b,a)){
    if(dir!==oldDir)this.crossings++;
    return;
  }
  // The centre order is locked until one fighter clears the other's roof.
  // A descending fighter reaches the roof first and can rebound or slam.
  for(const p of this.f){
    const q=this.f[1-p.i],side=(p===a?dir:-dir);
    if(p.prevZ>=q.prevZ+q.prevH && gap<Math.max((p.radius+q.radius)*.6,reach(p,side,0)+reach(q,-side,q.height))){
      const slam=p.dives||p.landing;
      this.onTop=p.i;
      p.z=q.z+q.height;p.vz=slam?82:242;p.dives=false;p.landing=false;
      if(slam&&!this.cool){
        this.strike(p,q,side,.74,true,p.z,.65);
        p.vz=371;p.brake=.14;
      }else if(!slam){
        p.v=gap<8?-side*210:p.v-side*94;
        if(!this.graze){this.signal('bump',p,q,side);this.graze=.28}
      }
      if(dir!==oldDir)this.crossings++;
      return;
    }
  }
  const d=oldDir,patch=overlap(a,b,d);
  if(!patch)return;
  const depth=patch.span-(b.x-a.x)*d;
  if(depth<-1e-6)return;
  this.contacts++;
  const eff=p=>p.mass*(p.guard?4+3*p.mu:p.wind?1.12:1);
  const m1=eff(a),m2=eff(b);
  const correct=Math.max(0,depth);
  a.x-=d*correct*m2/(m1+m2);
  b.x+=d*correct*m1/(m1+m2);
  this.maxPenetration=Math.max(this.maxPenetration,patch.span-(b.x-a.x)*d);
  const attack=(p,s)=>p.dash>0&&p.face===s||p.landing;
  const h1=attack(a,d),h2=attack(b,-d);
  const approachSpeed=(a.v-b.v)*d;
  if(!this.cool&&(h1||h2)){
   const strength=p=>p.landing?1.42:(.84+p.power*.89)*p.force*Math.sqrt(p.mass);
   if(h1&&h2&&Math.abs(strength(a)-strength(b))<.23){
     const speed=420+approachSpeed*.096,work=.12+.19*(approachSpeed/2800)**2;
     this.load(a,d,patch.z,speed,work,patch.area,20);
     this.load(b,-d,patch.z,speed,work,patch.area,20);
     this.knock(a,-d,speed/a.mass,.175,220);this.knock(b,d,speed/b.mass,.175,220);
     this.cool=.12;this.freeze=.074;this.signal('hit',a,b,d,.66,'相打ち');
   }else{
     const first=h1&&(!h2||strength(a)>strength(b));
     const [p,q]=first?[a,b]:[b,a];
     this.strike(p,q,first?d:-d,p.landing?.74:p.power,p.landing,patch.z,patch.area);
   }
  }else if(approachSpeed>0){
    const bounce=approachSpeed>170?.49*(a.bounce+b.bounce):0;
    const J=(1+bounce)*approachSpeed/(1/m1+1/m2);
    a.v-=d*J/m1;b.v+=d*J/m2;
    // Sustained contact deforms both surfaces, even without pressing attack.
    const hold=approachSpeed*dt*.0012;
    this.load(a,d,patch.z,J/a.mass,hold*(a.guard?.26:1),patch.area);
    this.load(b,-d,patch.z,J/b.mass,hold*(b.guard?.26:1),patch.area);
    if(!this.graze&&approachSpeed>140){
      this.signal('bump',a,b,d);this.graze=.36;
    }
  }
 }
 decide(){
  const [a,b]=this.f;
  for(const p of this.f){
    p.out=Math.abs(p.x)>edge;
    if(p.damage>=1){
      p.model.burst(-p.crackSide);
      p.broken=p.model.separated();
    }
  }
  const lost=p=>p.out||p.broken;
  if(lost(a)||lost(b)){
    const loser=lost(a)?a:b,win=lost(a)&&lost(b)?-1:1-loser.i;
    this.result={win,reason:win<0?'同体':loser.broken?(loser.type==='egg'?'黄身の破裂':loser.type==='agar'?'束の断裂':'破断'):'押し出し'};
  }else if(this.steps>=3600){
    const delta=Math.abs(a.x)-Math.abs(b.x);
    this.result={win:Math.abs(delta)<1?-1:delta<0?0:1,reason:'時間切れ'};
  }
 }
 tick(dt,inputs,level){
  if(this.result)return;
  if(this.freeze>0){this.freeze=Math.max(0,this.freeze-dt);return}
  this.cool=Math.max(0,this.cool-dt);this.graze=Math.max(0,this.graze-dt);
  this.elapsed=++this.steps/120;
  const [a,b]=this.f;
  this.level=level;
  const second=level==null?inputs[1]:this.brain(dt,level);
  const dir=Math.sign(b.x-a.x)||1;
  for(const p of this.f){
    p.prevZ=p.z;p.prevH=p.height;
    if(!p.dash&&!p.dives)p.face=p.i?-dir:dir;
  }
  this.drive(a,inputs[0],dt);this.drive(b,second,dt);
  for(const p of this.f){
    const push=(p.i?-1:1)*cutTo(-p.v*.0032,-3,3);
    p.model.animate(dt,push,p.guard?.78:p.charge);
    surface(p);
  }
  this.onTop=-1;
  this.contact(dt,dir);
  // A parry, a cancelled wind-up, or a high-energy hit can change
  // both surfaces on this tick. Correct the new envelope as well.
  if(this.freeze>0||this.contacts!==this.lastContacts){
    this.lastContacts=this.contacts;
    for(const p of this.f)surface(p);
    // Do not eject sideways when the supporting roof rises after a
    // slam cancels a guard. Reproject on the original contact normal.
    if(this.onTop!==-1){
      const base=this.f[1-this.onTop];
      this.f[this.onTop].z=base.z+base.height;
    }
    const d=Math.sign(b.x-a.x)||dir,pa=overlap(a,b,d);
    if(pa){
      const more=Math.max(0,pa.span-(b.x-a.x)*d);
      a.x-=d*more*b.mass/(a.mass+b.mass);
      b.x+=d*more*a.mass/(a.mass+b.mass);
    }
  }
  this.decide();
 }
}
if(typeof module!=='undefined')module.exports={Bout,roster,material,neutral,overlap,scaleBody};
