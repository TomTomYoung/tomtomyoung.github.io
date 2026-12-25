'use strict';
const roster={
 silk:{name:'絹ごし豆腐',mass:.94,speed:342,spring:1.05,grip:1.02,armor:.96,air:1.10,tip:'素早く近づき、つかんで投げる。空中技も得意。'},
 cotton:{name:'木綿豆腐',mass:1.24,speed:270,spring:.88,grip:1.25,armor:1.11,air:.86,tip:'重くて打たれ強い。投げの威力は随一。'},
 pudding:{name:'プリン',mass:.85,speed:310,spring:1.27,grip:.89,armor:.92,air:1.3,tip:'高く弾む。ジャンプ中のボディプレスが強力。'},
 konjac:{name:'こんにゃく',mass:1.06,speed:304,spring:1.32,grip:.98,armor:1.02,air:.97,tip:'ロープで大きく加速。助走をつけたラリアットが得意。'},
 agar:{name:'ところてん',mass:.91,speed:339,spring:1.08,grip:1.06,armor:.92,air:1,tip:'長い束で遠くからつかめる。間合いを保って戦おう。'},
 slime:{name:'スライム',mass:1.1,speed:249,spring:.8,grip:1.14,armor:1.07,air:.99,tip:'粘りつく体でつかみが長持ち。フォールも返しやすい。'},
 egg:{name:'生卵',mass:.78,speed:396,spring:1.09,grip:.82,armor:.86,air:1.19,tip:'最速の滑り込み。体が軽いので投げには要注意。'}
};
const limit=(x,l,h)=>Math.max(l,Math.min(h,x));
const ringLimit=448;
const signature={
 silk:'絹ごしムーンサルト',cotton:'木綿パワーボム',pudding:'プリンスプラッシュ',
 konjac:'反動ラリアット',agar:'ところてん大回転',slime:'密着スライムプレス',egg:'黄身落とし'
};
// Every finisher uses the same two grab inputs. Positions interpolate from
// the actual grab point to an in-bounds landing, including at either post.
function finishPose(g){
 const {a,b}=g, f=limit(g.t/g.duration,0,1),pi=Math.PI,d=a.dir,k=a.type;
 const arc=Math.sin(f*pi),ramp=(s,e)=>{let x=limit((f-s)/(e-s),0,1);return x*x*(3-2*x)};
 const base=ramp(.02,.91),to=g.dest,from=g.bx,side=g.side;
 b.x=from+(to-from)*base;b.rot=side*1.49*base;b.h=200*arc;
 a.x=g.x;a.h=0;a.rot=0;
 if(k==='silk'||k==='pudding'){
  let toss=ramp(0,.38);
  b.x=from+(to-from)*toss;b.h=f<.38?Math.sin(pi*f/.38)*97:0;b.rot=side*1.49*toss;
  const flip=ramp(.18,1);a.x+=(to-g.x-side*11)*flip;
  if(k==='silk'){a.rot=d*flip*7.77;a.h=243*Math.sin(pi*flip)+93*flip}
  else{a.rot=d*flip*1.5;a.h=225*Math.abs(Math.sin(pi*1.63*flip))+86*flip;if(f>.8)a.h=90+(1-f)*295}
 }else if(k==='cotton'){
  let drop=ramp(.65,1);
  b.h=265*(ramp(0,.53)-drop);b.x=from+(g.x+side*51-from)*ramp(0,.56)+(to-g.x-side*51)*drop;
  b.rot=side*(3.12*ramp(.03,.58)-1.61*drop);a.rot=side*drop*.5
 }else if(k==='konjac'){
  let post=d*ringLimit;
  b.x=from+(post-from)*ramp(0,.47)+(to-post)*ramp(.47,.85);
  b.h=8*arc+85*Math.sin(pi*ramp(.79,1));b.rot=side*1.53*ramp(.76,1);
  a.x=g.x+(to-side*126-g.x)*ramp(.41,.87);a.rot=side*.6*ramp(.72,1)
 }else if(k==='agar'){
  b.x=g.x+(from-g.x)*Math.cos(pi*4*f)+(to-from)*base;
  b.h=135*arc+65*Math.abs(Math.sin(4*pi*f));b.rot=side*(4*pi+1.5)*f;
  a.rot=-d*.65*Math.sin(pi*4*f)
 }else if(k==='slime'){
  const together=ramp(.04,.27);
  b.h=182*arc;b.x=from+(to-from)*together;a.x=g.x+(to-g.x-41*side)*together;
  a.h=b.h+79*together;a.rot=side*1.55*base;b.rot=-side*Math.PI*2*base+side*1.52*base
 }else{
  b.h=278*Math.sin(pi*f*f);b.rot=side*(2*pi+1.53)*base;
  a.h=b.h*.67;a.rot=side*.74*Math.sin(f*2*pi)
 }
 a.x=limit(a.x,-ringLimit,ringLimit);b.x=limit(b.x,-ringLimit,ringLimit);
 return f>=1
}

class Fight{
 constructor(types,duo=false,level=1,random=Math.random){
  this.duo=duo;this.level=level;this.rng=random;this.time=90;this.events=[];this.elapsed=0;this.cool=.29;
  this.p=types.map((type,i)=>({type,i,m:roster[type],x:i?252:-252,v:0,h:0,vy:0,dir:i?-1:1,hp:100,power:0,state:'idle',age:0,ttl:0,rot:0,radius:95,run:0,aiThink:0,inv:0,buffer:0,hitDelay:0,streak:0}));
 }
 // The contact radius follows the outside of the compressed lower body.
 // Limit the contribution of stray strands and of detached egg white.
 sampleBodies(models){
  for(const p of this.p){
   const q=models[p.i].skinProfile();
   const width=(q.left[0]+q.right[0])*.15+(q.left[1]+q.right[1])*.21+(q.left[2]+q.right[2])*.14;
   const radius=limit(width*16.6,80,114);
   p.radius+=.34*(radius-p.radius)
  }
 }
 event(kind,p,name='',value=0){this.events.push({kind,i:p.i,x:p.x,h:p.h,name,value})}
 act(p,state,t=0){p.state=state;p.ttl=t;p.age=0;p.rot=0;p.hit=false;p.guard=false;p.buffer=0}
 idle(p){this.act(p,'idle');p.h=p.vy=0}
 down(p,t=2.85){this.act(p,'down',t);p.h=p.vy=p.run=0;p.rot=-p.dir*1.51;p.v*=.34}
 knock(p,dmg,dir,name,slam=false){
  const taken=Math.min(p.hp,dmg/p.m.armor);
  const attacker=this.p[1-p.i];
  if(name!==signature[attacker.type])attacker.power=Math.min(100,attacker.power+taken*1.86);
  p.power=Math.min(100,p.power+taken*1.31);
  p.hp=Math.max(0,p.hp-taken);p.inv=0;p.run=0;
  this.event('hit',p,name,dir*taken);
  if(p.hp<=0){this.act(p,'broken');p.v=p.h=p.vy=0;this.event('break',p);this.end(1-p.i,'TKO',name);return}
  if(slam){this.down(p,2.68+(100-p.hp)*.008);p.v=dir*130/p.m.mass}
  else{this.act(p,'stun',.25);p.v=dir*380/p.m.mass;p.h=p.vy=0}
 }
 end(winner,reason,move=''){this.result={winner,reason,move,time:90-this.time};this.hold=null}
 startPin(a,b){
  this.hold={kind:'pin',a,b,t:0,count:0,tried:false,ai:this.rng()};this.act(a,'cover');this.act(b,'pinned');a.h=b.h=a.v=b.v=0;a.dir=Math.sign(b.x-a.x)||a.dir;
  b.rot=-b.dir*1.48;this.event('cover',a,'フォール！');
 }
 pinData(){
  const {t,b,count}=this.hold;
  return {cursor:limit(t/.96-count,0,1),target:[.55,.64,.47][Math.min(2,count)],width:limit(.114+b.hp*.00335+(b.type==='slime'?.074:0)-count*.014,.095,.51)}
 }
 release(a,b,escape=false){
  this.hold=null;this.idle(a);this.idle(b);b.inv=.32;
  if(escape){a.v=-a.dir*460;b.v=a.dir*220;this.act(a,'recover',.32);this.event('escape',b,'キックアウト！')}
 }
 grab(a,b){
  this.act(a,'clinch');this.act(b,'held');a.v=b.v=a.h=b.h=a.vy=b.vy=a.run=b.run=0;
  this.hold={kind:'grab',a,b,t:0,ai:this.rng(),ai2:this.rng()};
  this.event('grab',a,'つかみ');
 }
 handleHold(dt,keys){
  const g=this.hold,{a,b}=g,u=keys[a.i],v=keys[b.i];g.t+=dt;
  a.age+=dt;b.age+=dt;
  if(g.kind==='grab'){
   a.x+=limit((b.x-a.dir*178-a.x)*.26,-12,12);
   a.x=limit(a.x,-ringLimit,ringLimit);b.x=limit(a.x+a.dir*178,-ringLimit,ringLimit);
   if(g.t>.04&&g.t<.35&&v.blockTap&&a.type!=='slime'){
    this.release(a,b);this.act(a,'stun',.44);a.v=-a.dir*380;this.event('escape',b,'切り返し！');return
   }
   if(u.x||u.z)g.queued={x:u.x,d:u.d};
   if(g.queued&&g.t>=.115){
    const {x,d}=g.queued;
    if(x&&d){
     this.hold=null;this.act(a,'recover',.28);this.act(b,'whip',2.1);
     a.dir=d;b.dir=d;b.v=d*680*Math.pow(a.m.grip/b.m.mass,.3);b.x=limit(a.x+d*185,-ringLimit,ringLimit);
     this.event('whip',b,'ロープスロー');return
    }
    if(x&&a.power>=100){
     a.power=0;g.kind='special';g.t=0;g.duration=1.2;g.x=a.x;g.bx=b.x;
     g.side=a.x*a.dir>250?-a.dir:a.dir;g.dest=limit(a.x+g.side*196,-ringLimit,ringLimit);
     this.act(a,'finisher');this.act(b,'thrown');this.event('special',a,signature[a.type]);return
    }
    g.kind=x?'suplex':'slam';g.t=0;g.x=a.x;g.bx=b.x;
    g.dest=limit(a.x+a.dir*(x?-206:212),-ringLimit,ringLimit);a.v=b.v=0;
    this.act(a,'lift');this.act(b,'thrown');this.event('lift',a,x?'スープレックス':'ボディスラム');
   }else if(g.t>(a.type==='slime'?2.4:1.52)){this.release(a,b);a.v=-a.dir*225}
  } else if(g.kind==='special'){
   if(a.type==='konjac'&&g.t>=g.duration*.47&&!g.bounced){this.event('rope',b,'ロープ反動',a.dir);g.bounced=true}
   if(finishPose(g)){
    this.hold=null;this.act(a,'recover',.36);a.h=0;b.dir=-g.side;
    this.knock(b,33+2*a.m.grip,g.side,signature[a.type],true)
   }
  } else if(g.kind==='pin'){
   const f=limit(g.t/.23,0,1);
   a.x=limit(a.x+(b.x-a.dir*64-a.x)*.30,-ringLimit,ringLimit);a.h=99*f;a.rot=a.dir*f*.23;b.rot=-b.dir*1.48;
   const {cursor,target,width}=this.pinData();
   if(v.z&&!g.tried){g.tried=true;if(Math.abs(cursor-target)<=width/2){this.release(a,b,true);return}else this.event('miss',b,'惜しい！')}
   if(g.t>=(g.count+1)*.96){
    g.count++;this.event('count',b,String(g.count));g.tried=false;g.ai=this.rng();
    if(g.count===3)this.end(a.i,'3カウント','フォール');
   }
  } else{
   const back=g.kind==='suplex',f=limit(g.t/(back?.72:.58),0,1),lift=Math.sin(Math.PI*f),s=f*f*(3-2*f);
   b.h=(back?253:211)*lift;b.x=g.bx+(g.dest-g.bx)*s;b.rot=a.dir*(back?-1.51:1.51)*s;
   a.rot=a.dir*(back?-.95:.46)*s;a.h=20*lift;
   if(f>=1){
    this.hold=null;this.act(a,'recover',back?.34:.19);a.h=0;
    const d=back?-a.dir:a.dir;b.dir=-d;
    this.knock(b,(back?25:19)*a.m.grip*Math.pow(b.m.mass,.29),d,back?'スープレックス':'ボディスラム',true);
   }
  }
 }
 bot(p,b){
  const u={d:0},g=this.hold,r=this.rng,level=this.level;
  if(g){
   if(g.kind==='pin'&&g.b===p&&!g.tried){
    const m=this.pinData();u.z=m.cursor>=m.target-.035&&g.ai<limit((p.hp-15)*.0125+level*.091+(p.type==='slime'?.12:0),.025,.96);
   }
   if(g.kind==='grab'){
    if(g.a===p&&g.t>.56-.12*level){u.x=p.power>=100||g.ai>.21;u.z=!u.x;if(p.power<100&&g.ai>.74)u.d=p.dir}
    if(g.b===p&&g.t>.245-.044*level)u.blockTap=g.ai2<[0,.11,.28][level];
   }
   return u
  }
  const dist=Math.abs(p.x-b.x);
  if(b.state==='down'&&p.state==='idle'){u.d=p.dir;u.x=dist<302&&b.age>.7-.16*level;return u}
  if(b.state==='whip')return u;
  if(b.state==='bounce'){u.z=dist<361;return u}
  if(p.state==='bounce'||p.state==='whip')return u;
  if(p.h>0){u.z=dist<318;return u}
  if(p.state!=='idle')return u;
  if(p.aiThink<=0){p.aiThink=.21+r()*.28;p.aiAct=r();p.aiNext=r()}
  if(dist>246+Math.min(0,p.radius+b.radius-190)*.66){
   u.d=p.dir;
   if(dist>372&&dist<536&&p.aiAct<.14&&this.cool<=0){u.jump=true;this.cool=.57}
  }else if(this.cool<=0&&p.aiAct>.13){
   if(p.aiNext<.4&&dist<246+Math.min(0,p.radius+b.radius-190)*.66)u.x=true;else u.z=true;
   this.cool=.43+r()*.5+(1-level)*.2
  }else if(p.aiAct<.31)u.block=true;
  return u
 }
 motion(p,b,u,dt){
  const s=p.state,dir=p.dir,d=u.d||0;
  if(s==='down'||s==='recover'||s==='stun'||s==='whiff'){
   p.v*=Math.exp(-6*dt);p.rot=s==='down'?-1.51*dir*Math.min(1,p.ttl*7):s==='stun'?-dir*.34*Math.sin(Math.PI*p.ttl/.25):0;
   if(p.ttl<=0){this.idle(p);if(s==='down')p.inv=.38}
  }else if(s==='whip'||s==='bounce'){
   if(s==='bounce'&&p.ttl<0)this.idle(p);
  }else if(s==='attack'){
   p.v*=Math.exp(-3.4*dt);if(p.ttl<=0&&p.h<=0)this.idle(p);
  }else if(s==='idle'){
   p.guard=!!u.block&&!p.h;
   if(!p.guard&&u.jump&&p.h===0){p.vy=720*Math.sqrt(p.m.air);this.event('jump',p)}
   if(p.run>.57&&!p.guard){p.v*=Math.exp(-.44*dt)}else if(!p.h&&!p.vy){
    let max=p.m.speed*(p.guard?.15:1);
    p.v+=(max*d-p.v)*(1-Math.exp(-dt*(p.type==='egg'?8:15)));
    if(p.guard)p.run=0;
   }else p.v+=(p.m.speed*d-p.v)*.056;
   if(u.z||u.x){p.buffer=.145;p.intent=u.x?'x':'z'}
  }
  if(p.h>0||p.vy!==0){
   p.vy-=1560*dt;p.h+=p.vy*dt;
   if(p.h<=0){p.h=p.vy=0;this.event('land',p)}
  }
  p.x+=p.v*dt;
  if(Math.abs(p.x)>=ringLimit){
   const sign=Math.sign(p.x);p.x=sign*ringLimit;
   if(s==='whip'||(s==='idle'&&Math.abs(p.v)>175&&d===sign&&p.run<=0)){
    const forced=s==='whip';
    p.v=-sign*(forced?572:554)*p.m.spring;p.run=1.2;p.dir=-sign;
    this.act(p,forced?'bounce':'idle',forced?1.47:0);p.h=p.vy=0;
    this.event('rope',p,'ロープ反動',sign);
   }else if(p.v*sign>0)p.v=0
  }
 }
 command(p,b,u){
  if(p.state!=='idle'||p.buffer<=0||p.guard)return;
  const reach=p.radius+b.radius-190,dist=Math.abs(p.x-b.x);p.buffer=0;p.inv=0;
  if(p.intent==='x'&&!p.h){
   if(b.state==='down'&&dist<=322){this.startPin(p,b);return}
   if(dist<=(p.type==='agar'?292:249)+reach*.65&&b.h<39&&!['down','whip','bounce'].includes(b.state)&&b.inv<=0){
    this.grab(p,b);return
   }
   this.act(p,'whiff',.29);p.v=p.dir*305;this.event('whiff',p,'もう一歩近く！');return
  }
  const air=p.h>0,run=p.run>0||b.state==='bounce';
  p.skill=air?'ボディプレス':run?'ラリアット':'チョップ';
  this.act(p,'attack',air?.32:run?.48:.345);
  p.v=p.dir*(air?365:run?525:195);p.run=0;this.event('swing',p,p.skill)
 }
 strike(p,b){
  if(p.state!=='attack'||p.hit||p.age<.047||b.inv>0||['whip','down','broken'].includes(b.state))return;
  const air=p.skill==='ボディプレス',run=p.skill==='ラリアット';
  if((!air&&p.age>(run?.31:.20))||Math.abs(p.x-b.x)>(air?232:run?295:278)+(p.radius+b.radius-190)*.77||Math.abs(p.h-b.h)>(air?139:111))return;
  p.hit=true;let dmg=air?20*p.m.air:run?20*(1+.5*(p.m.spring-1)):8.9*Math.sqrt(p.m.mass);
  if(b.guard){b.v=p.dir*285/b.m.mass;p.v=-p.dir*230;this.event('guard',b,'ガード');return}
  if(b.state==='bounce'){dmg*=1.31}
  b.streak=b.hitDelay>0?b.streak+1:1;b.hitDelay=1.21;
  const heavy=air||run||b.streak>=3;
  if(heavy)b.streak=0;
  this.knock(b,dmg,p.dir,p.skill,heavy);
  p.v=heavy?-p.dir*77:p.dir*106;
  if(heavy&&b.state==='down')b.v=p.dir*475/b.m.mass;
 }
 step(keys,dt=1/60){
  if(this.result)return;
  this.time=Math.max(0,this.time-dt);this.elapsed+=dt;this.cool-=dt;
  for(const p of this.p){
   p.aiThink-=dt;p.inv-=dt;p.run-=dt;p.hitDelay-=dt;p.buffer-=dt;
   if(!this.hold&&p.state==='idle')p.dir=Math.sign(this.p[1-p.i].x-p.x)||p.dir;
  }
  if(!this.duo)keys=[keys[0],this.bot(this.p[1],this.p[0])];
  if(this.hold)this.handleHold(dt,keys);
  else{
   for(const p of this.p){p.age+=dt;p.ttl-=dt;this.motion(p,this.p[1-p.i],keys[p.i],dt)}
   let [a,b]=this.p;
   if(Math.abs(a.h-b.h)<100&&![a,b].some(p=>['whip','down'].includes(p.state))){
    const separation=a.radius+b.radius-1,side=Math.sign(b.x-a.x)||a.dir,overlap=separation-Math.abs(b.x-a.x);
    if(overlap>0){
     const left=side>0?a:b,right=left===a?b:a;
     left.x=limit(left.x-overlap*right.m.mass/(left.m.mass+right.m.mass),-ringLimit,ringLimit-separation);
     right.x=left.x+separation;
    }
   }
   if(this.rng()<.5)[a,b]=[b,a];
   this.command(a,b,keys[a.i]);if(!this.hold)this.command(b,a,keys[b.i]);
   if(!this.hold){this.strike(a,b);if(!this.result)this.strike(b,a)}
  }
  if(!this.result&&this.time===0){const [a,b]=this.p;this.end(a.hp===b.hp?-1:a.hp>b.hp?0:1,'時間切れ判定')}
 }
}
if(typeof module!=='undefined')module.exports={Fight,roster,signature};
