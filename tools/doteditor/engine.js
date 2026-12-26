// quick-strikes.js
var common = `
color ink, light=#FFFFFF;
float weight, t, end, after;
float unit(float q){return constrain(q,0,1);}
float out(float q){return 1-sq(1-unit(q));}

// A four-point glint, or a short tapered impulse along a local axis.
void glint(float x,float y,float r,float a,color c){
  if(r<.3)return;
  push(); translate(x,y); rotate(a); fill(c);
  beginShape();
  for(int i=0;i<8;i++){
    float d=i%2==0?r:r*.21;
    vertex(cos(i*QUARTER_PI)*d,sin(i*QUARTER_PI)*d);
  }
  endShape(CLOSE); pop();
}
void pointRay(float x,float y,float a,float start,float tip,float w,color c){
  if(w<.13 || tip<=start)return;
  push(); translate(x,y); rotate(a); fill(c);
  float m=lerp(start,tip,.30);
  quad(start,0,m,-w,tip,0,m,w); pop();
}
`;
var blade = `
void sweep(float ax,float ay,float bx,float by,float cx,float cy,
           float head,float tail,float w,color edge,color core){
  float h=unit(head), l=unit(tail);
  if(h<=l || w<=.18)return;
  for(int pass=0;pass<2;pass++){
    fill(pass==0?edge:core);
    beginShape();
    for(int k=0;k<50;k++){
      float v=(k<25?k:49-k)/24;
      float q=lerp(l,h,v), d=1-q;
      float x=d*d*ax+2*d*q*bx+q*q*cx;
      float y=d*d*ay+2*d*q*by+q*q*cy;
      float dx=d*(bx-ax)+q*(cx-bx),dy=d*(by-ay)+q*(cy-by);
      float profile=4*v*(1-v)*(.50+.88*v);
      float side=k<25?-.42:(pass==0?.58:.21);
      float m=side*w*profile/max(.01,mag(dx,dy));
      vertex(x-dy*m,y+dx*m);
    }
    endShape(CLOSE);
  }
}
`;
var slashes = [
  // name, hint, colour, frames, contact frame, hold, recoil x/y, sketch
  [
    "抜き一閃",
    "横一線に抜き切る",
    "#62EEFF",
    12,
    2,
    1,
    1,
    0,
    `
  float h=out((t+.4)/3), cut=sq(after);
  float w=weight*(1-after)*(t<2?2+2*t:6);
  sweep(-59,3,-1,-1,59,-4,h,cut,w,ink,light);
  float p=unit(1-abs(t-2)/3);
  glint(lerp(-56,42,h),-3,15*p,.16,ink);
  glint(lerp(-56,42,h),-3,10*p,.16,light);`
  ],
  [
    "青月",
    "刃の腹を大きく見せる",
    "#3086FF",
    18,
    4,
    2,
    0.8,
    0.65,
    `
  float h=out((t+.36)/6), l=pow(after,1.6);
  float w=weight*(1-sq(after))*out((t+1)/5);
  sweep(-48,-35,46,-49,40,44,h,l,21*w,ink,light);
  sweep(-27,-38,46,-50,46,24,h-.10,l+.08,2.5*w,ink,ink);`
  ],
  [
    "逆薙ぎ",
    "下からすくい上げる",
    "#34EDA7",
    16,
    3,
    2,
    0.68,
    -0.87,
    `
  float h=out((t+.65)/5), l=out(after*.73)*1.1;
  float w=weight*out((t+1)/3)*(1-after);
  sweep(-55,13,10,53,37,-48,h,l,15*w,ink,light);
  if(t>=3)pointRay(12,5,-.93,8+32*after,46,2*w,light);`
  ],
  [
    "真っ二つ",
    "重い縦斬りを一度止める",
    "#FF493C",
    18,
    3,
    3,
    0,
    1,
    `
  float h=unit(.08+.22*t+.022*sq(t)), l=out(after);
  float w=weight*(1-after)*out((t+.25)/3);
  sweep(-3,-59,-1,-26,2,59,h,l,19*w,ink,light);
  if(t>=3){
    for(int i=-1;i<=1;i+=2)
      pointRay(2,20,HALF_PI-i*.57,5+30*l,35,3*w,ink);
  }`
  ],
  [
    "燕折り",
    "先端で角度を変えて返す",
    "#FFAD31",
    20,
    6,
    2,
    -1,
    0.27,
    `
  float h=out((t+.4)/3.6), r=out((t-3.2)/3.6);
  float l=out(unit((t-4)/7)), v=weight*(1-after);
  sweep(-41,-37,13,-21,49,-6,h,l,10*v*(1-l),ink,light);
  sweep(49,-6,25,30,-53,26,r,sq(after),14*v*r,ink,light);
  glint(48,-6,10*unit(1-abs(t-3.5)/2),0,light);`
  ],
  [
    "円抜き",
    "一周して弧がほどける",
    "#45E2DC",
    21,
    5,
    1,
    -1,
    0,
    `
  float h=out((t+.4)/8),len=5.84*h*(1-sq(after));
  float turn=-1.85+TAU*h+.96*after;
  for(int b=0;b<2;b++){
    fill(b==0?ink:light);
    beginShape();
    for(int k=0;k<98;k++){
      float q=(k<=48?k:97-k)/48;
      float a=turn-q*len;
      float w=(k<=48?0:(b==0?17:10))*weight;
      float radius=45-9*q-w*sq(sin(PI*pow(q,.65)))*(1-after);
      vertex(radius*cos(a),radius*sin(a));
    }
    endShape(CLOSE);
  }`
  ],
  [
    "二枚刃",
    "二筋がわずかにずれて走る",
    "#AC88FF",
    16,
    4,
    1,
    -0.65,
    0.85,
    `
  for(int i=0;i<2;i++){
    float h=out((t+.5-i*1.6)/4), l=unit((t-4-i)/(end-4-i));
    float d=i*15;
    sweep(28+d,-49+i*10,5+d,2,-49+d,35+i*10,h,l,(12-3*i)*weight*(1-l)*h,ink,light);
  }`
  ],
  [
    "刺突",
    "細い穂先が一気に伸びる",
    "#FFE162",
    13,
    2,
    2,
    1,
    -0.06,
    `
  rotate(-.13);
  float h=unit((t+.5)/3), l=out(after);
  float tip=-45+103*h,base=lerp(-55,tip,l);
  float w=weight*11*h*(1-after);
  fill(ink);quad(base,0,tip-26*h*(1-l),-w,tip,0,tip-26*h*(1-l),w);
  fill(light);quad(base,0,lerp(base,tip,.66),-w*.54,tip,0,lerp(base,tip,.66),w*.54);
  if(t>=2)for(int s=-1;s<=1;s+=2)
    pointRay(14,0,s*.5+PI,3+32*l,38,2.5*(1-l),ink);`
  ],
  [
    "交差斬",
    "一太刀目を残して交差",
    "#FF5577",
    21,
    7,
    2,
    -0.8,
    0.8,
    `
  float a=out((t+.3)/4), b=out((t-4)/3.6);
  float w=weight*(1-after);
  sweep(-42,-42,14,-1,39,43,a,sq(after),a*w*(14-7*b),ink,light);
  sweep(44,-39,9,6,-43,42,b,sq(after),b*w*15,ink,light);
  glint(4,2,13*unit(1-abs(t-7)/3),0,light);`
  ],
  [
    "影鎌",
    "黒い鎌が内側へ巻き込む",
    "#F159FF",
    22,
    5,
    3,
    0.84,
    -0.66,
    `
  float h=out((t+.58)/7), l=sq(after);
  float w=weight*(1-after)*out((t+1)/5);
  sweep(43,34,-84,35,-17,-54,h,l,24*w,ink,#180E32);
  sweep(40,36,-94,36,-17,-54,h,l,3.5*w,light,light);
  if(t>3)glint(-29,7,14*unit(1-abs(t-5)/4),-.17,light);`
  ]
];
var punch = `
void snap(float x,float y,int n,float a,float radius,float waist,float aspect,color c){
  if(radius<.25)return;
  push();translate(x,y);rotate(a);scale(1,aspect);
  for(int layer=0;layer<2;layer++){
    fill(layer==0?c:light);
    beginShape();
    for(int i=0;i<2*n;i++){
      float angle=i*PI/n;
      float d=i%2==0?(.89+.11*cos(i*2.3)):waist;
      float r=d*radius*(layer==0?1:.64);
      vertex(r*cos(angle),r*sin(angle));
    }
    endShape(CLOSE);
  }
  pop();
}
void ring(float x,float y,float r,float width,float aspect,color c){
  if(width<.18 || r<1)return;
  push();translate(x,y);scale(1,aspect);noFill();stroke(c);
  strokeWeight(width);circle(0,0,2*r);pop();
}
`;
var hits = [
  [
    "小突き",
    "小さく鋭い一発",
    "#FFB521",
    12,
    1,
    1,
    0.66,
    0,
    `
  float q=out(after), v=unit(.32+t);
  snap(0,0,4,-.27,30*v*weight*(1-q),.27,1,ink);
  for(int i=0;i<4;i++)
    pointRay(0,0,-.27+i*HALF_PI,7+33*q,41*v,2.7*(1-after),i%2==0?ink:light);`
  ],
  [
    "弾き",
    "芯が消えて輪だけが残る",
    "#40CEFF",
    16,
    2,
    1,
    0.52,
    -0.43,
    `
  float q=out(after), r=9+36*q;
  if(t>=2)ring(0,0,r,8*weight*(1-q),1,ink);
  glint(0,0,37*out((t+.4)/2.4)*(1-q),.12,light);
  if(t>=2)for(int i=0;i<4;i++)
    pointRay(0,0,QUARTER_PI+i*HALF_PI,8+42*q,32+18*q,2.8*(1-after),ink);`
  ],
  [
    "打ち抜き",
    "打点が右へ突き抜ける",
    "#FF7444",
    15,
    2,
    2,
    1,
    0,
    `
  float u=out((t+.4)/2.4), q=out(after);
  float x=-29+37*u+24*q;
  for(int i=-1;i<=1;i++)
    pointRay(x,0,PI+i*.22,5+41*q,22+34*u,3.5*(1-after),i==0?light:ink);
  snap(x,0,6,0,38*weight*(1-q)*u,.39,1.14,ink);
  if(t>=2)for(int i=-1;i<=1;i+=2)
    pointRay(x,0,i*.54,8+17*q,26,4*(1-after),ink);`
  ],
  [
    "鉄槌",
    "真下へ潰して横に逃がす",
    "#FF9933",
    21,
    4,
    3,
    0,
    1,
    `
  float q=out(after), v=unit((t+.6)/4.4);
  float y=-37+54*sq(v);
  pointRay(0,y,-HALF_PI,54*q,16+38*v,9*weight*(1-q),ink);
  pointRay(0,y,-HALF_PI,54*q,16+38*v,4*weight*(1-q),light);
  if(t>=4){
    snap(0,17,6,.02,46*(1-q),.45,.52,ink);
    ring(0,19,13+40*q,6*weight*(1-q),.22,light);
    for(int s=-1;s<=1;s+=2)
      pointRay(0,17,-HALF_PI+s*1.04,8+40*q,52,5*(1-after),ink);
  }`
  ],
  [
    "芯砕き",
    "重い一発、短い静止",
    "#FF3D38",
    20,
    2,
    4,
    1,
    -0.2,
    `
  float q=out(after), r=unit((t+.5)/2.5);
  if(t<2){fill(ink);circle(0,0,24*r);}
  snap(0,0,7,-.27,min(60,53*weight)*(1-q)*r,.36,1,ink);
  if(t>=2){
    for(int j=0;j<5;j++)
      pointRay(0,0,j*TAU/5+.21,18+38*q,55,4.5*(1-after),ink);
    glint(0,0,37*(1-q),.35,light);
  }`
  ],
  [
    "かち上げ",
    "縦に伸びながら跳ねる",
    "#FFD040",
    17,
    3,
    2,
    0.24,
    -1,
    `
  float q=out(after), v=out((t+.3)/3.3);
  float y=32-39*v-26*q;
  pointRay(0,y,HALF_PI+.17,4+46*q,16+35*v,10*weight*(1-q),ink);
  pointRay(0,y,HALF_PI+.17,4+46*q,16+35*v,4*(1-q),light);
  snap(0,y,5,-HALF_PI,34*weight*v*(1-q),.37,.87,ink);
  if(t>=3)for(int s=-1;s<=1;s+=2)
    pointRay(s*18,12,-HALF_PI+s*.24,-22+50*q,26+19*q,3*(1-q),ink);`
  ],
  [
    "受け流し",
    "硬い面から火花が返る",
    "#5BFBDD",
    16,
    2,
    2,
    -0.52,
    0.05,
    `
  float q=out(after),u=out((t+.3)/2.3);
  push();translate(5-23*(1-u),0);rotate(.23);
  float h=51*u*(1-sq(after));
  fill(ink);quad(-6,0,0,-h,2,0,0,h);
  fill(light);quad(-3,0,0,-h,1,0,0,h);
  pop();
  if(t>=2)for(int j=-1;j<=1;j++){
    float a=PI+.23+j*.81;
    pointRay(4,0,a,49*q,53,5.5*weight*(1-after),j==0?light:ink);
  }
  glint(4,0,18*u*(1-q),.22,light);`
  ],
  [
    "ワンツー",
    "小さく当てて深く入れる",
    "#FF806A",
    22,
    8,
    2,
    1,
    -0.25,
    `
  float first=unit((t-1)/8), q=out(after);
  snap(-16,-10,5,-.24,33*weight*unit(t+.35)*(1-out(first)),.31,1,#FFD966);
  for(int i=0;i<3;i++)
    pointRay(-16,-10,i*TAU/3,33*out(first),34,3*(1-first),#FFD966);
  if(t>5){
    float v=out((t-5)/3);
    snap(11,5,6,.34,42*weight*(1-q)*v,.34,1,ink);
    for(int j=0;j<4;j++)
      pointRay(11,5,j*HALF_PI+.33,5+42*q,47*v,3*(1-after),ink);
  }`
  ],
  [
    "砕け散り",
    "四片が回転して飛ぶ",
    "#8F9EFF",
    20,
    3,
    2,
    0.8,
    0.6,
    `
  float q=out(after), s=out((t+.5)/3.5);
  for(int i=0;i<4;i++){
    push();rotate(QUARTER_PI+i*HALF_PI);
    translate((13+33*q)*s,0);rotate((i%2==0?1:-1)*q*1.3);
    float w=weight*14*s*(1-after);
    fill(ink);quad(-w,0,-w*.2,-w*.81,w,0,0,w*.81);
    fill(light);triangle(-w,0,-w*.2,-w*.81,w,0);
    pop();
  }
  glint(0,0,44*s*(1-q),.02,light);`
  ],
  [
    "寸勁",
    "一点から左右に圧が走る",
    "#FFCB47",
    19,
    2,
    3,
    1,
    0,
    `
  float q=out(after);
  if(t<2){ring(0,0,19-7*t,3,1,ink);glint(0,0,5+2*t,0,light);}
  else{
    float w=weight*(1-q);
    fill(light);circle(0,0,26*(1-q));
    for(int i=0;i<2;i++){
      push();rotate(i*PI);
      pointRay(0,0,0,48*q,56,6*w,light);
      pointRay(0,0,.17,38*q,39,2*w,ink);
      pointRay(0,0,-.17,38*q,39,2*w,ink);
      pop();
    }
    ring(0,0,16+29*q,5*weight*pow(1-q,.72),1-.57*q,ink);
  }`
  ]
];
var firstContact = { 交差斬: 2, ワンツー: 1 };
var quickPoses = {};
function makeStrikes(graphOf2) {
  function build2(helpers5, [name, hint, color2, count2, contact, stop, dx, dy, body]) {
    const code = common + helpers5 + `
void draw(){
  clear(); noStroke();
  ink=picker("主色",${color2});
  weight=param("太さ",100,55,125)/100;
  float rotation=param("角度",0,-180,180);
  float hold=param("止め",${stop},0,5);
  float clock=progress*${count2 - 1};
  float hit=${contact};
  if(abs(clock-hit)<.00001)clock=hit;
  end=${count2 - 1 - stop};
  after=unit((clock-hit-hold)/(${count2 - 1}-hit-hold));
  t=clock<hit ? clock : hit+after*(end-hit);
  if(progress>=1)return;
  translate(width/2,height/2);
  scale(min(width,height)/128);
  rotate(radians(rotation));
  ${body.trim()}
}`;
    const g = graphOf2(
      name,
      [
        ["script", 0, 0, {}, code],
        ["output", 270, 42]
      ],
      [[1, "画像", 2, "画像"]],
      count2
    );
    g.fps = 60;
    quickPoses[name] = [contact, hint, stop, dx, dy, firstContact[name]];
    return g;
  }
  return {
    quickSlash: slashes.map((item) => build2(blade, item)),
    quickHit: hits.map((item) => build2(punch, item))
  };
}

// blast-forms.js
var fragments = `// 爆心から尾を引く火片。それぞれの着火時刻と冷却速度をずらす
  int count=int(param("破片数",13,6,21));
  float radius=param("飛距離",53,28,55);
  puff(0,0,26*ease(.24+t*5)*pow(1-t,.84),1.6-t*2.48);
  for(int i=0;i<count;i++){
    float a=(i+random(-.35,.35))*TWO_PI/count;
    float d=random(.65,1)*radius;
    float speed=random(1.13,1.72);
    float size=random(4,9);
    for(int j=0;j<9;j++){
      float u=sat(t*speed-j*.038);
      float h=1-j/10;
      if(u<=0)continue;
      float x=d*ease(u*1.49)*cos(a);
      float y=d*ease(u*1.49)*sin(a)+10*u*u;
      puff(x,y,size*sqrt(1-u)*h,1.48-1.37*u-.122*j);
      if(j==0){
        noStroke();fill(255,255*(1-u));circle(x,y,size*(1-u));
      }
    }
  }
  sparks(0,0,t,74,57,5,c,185);
  flash(0,0,25*sat(1-t*5),c);`;
var ground = `// 着弾直後に地面を押し広げ、炎の間から土塊が跳ね上がる
  float reach=param("噴き上げ",73,38,83);
  int rubble=int(param("土塊",36,6,44));
  float u=ease(t*3);
  puff(0,31,21*(1-t),1.6-2.5*t);
  for(int i=0;i<33;i++){
    float a=random(-1,1);
    float b=sat(t*random(1.07,1.72));
    float x=a*44*u, y=35-u*reach*random(.35,1)*(1-.93*abs(a));
    for(int k=0;k<4;k++){
      float f=1-.22*k;
      puff(x*f,35+(y-35)*f,(8+4*f)*sqrt(1-b),1.27-1.9*b+.09*k);
    }
  }
  for(int j=0;j<rubble;j++){
    float q=sat(t*random(1,2));
    float x=53*random(-1,1)*q;
    float y=36-4*random(25,reach+9)*q*(1-q);
    float s=random(1.2,4)*sqrt(1-q);
    if(q>=1)continue;
    push();translate(x,y);rotate(j+q*9);noStroke();
    fill(#452D26);quad(-s,-s,1.4*s,0,s,s,-s,1.1*s);
    fill(#FFBC69);triangle(-s,-s,s,0,-s,0);pop();
  }
  push();translate(0,33);scale(1,.43);
  flash(0,0,26*sat(1-3*t),c);pop();`;
var double = `// 最初の火球の外側で二段目が一斉に爆発
  float delay=param("再爆発",.31,.16,.48,.01);
  int count=int(param("外周の爆心",7,4,10));
  for(int k=0;k<=count;k++){
    float a=TWO_PI*k/count+.22;
    float q=k==0?t/.68:(t-delay)/(.99-delay);
    if(q<0 || q>=1)continue;
    float d=k==0?0:18+18*ease(q*2.1);
    float x=d*cos(a),y=d*sin(a);
    float r=k==0?30:16;
    puff(x,y,r*ease(.24+4*q)*sqrt(1-q),1.74-2.47*q);
    for(int i=0;i<10;i++){
      float f=i*TWO_PI/10;
      float dist=r*ease(q*3)*random(.55,.99);
      puff(x+dist*cos(f),y+dist*sin(f)-6*q,r*.53*sqrt(1-q),random(.91,1.32)-1.47*q);
    }
    flash(x,y,r*.66*sat(1-3*q),c);
  }
  sparks(0,0,t,59,53,5,c,66);`;
var rolling = `// 横へ走る爆風。後方に高温の芯と低い煙の尾が残る
  float spread=param("開き",.51,.15,.72,.01);
  float speed=param("初速",2.2,1.3,3,.1);
  float x= -39+77*ease(t*speed);
  for(int j=0;j<57;j++){
    float s=random(.05,1);
    float q=sat(t*random(1.04,1.38));
    float a=random(-spread,spread);
    float d=(x+39)*s;
    puff(-38+d*cos(a),d*sin(a)-q*9,random(6,16)*pow(1-q,.56),.96+.65*s-q*1.8);
  }
  for(int i=0;i<21;i++){
    float h=random(.57,1.17),y=(x+39)*random(-spread,spread);
    float p=-39+(x+39)*h;
    stroke(c,220*sat(1-1.4*t));strokeWeight(random(.5,2));
    line(p,y,p-24*ease(t*5),y*.76);
  }
  puff(x,0,22*ease(.26+4*t)*(1-t),1.57-t*2);
  flash(-34,0,12*sat(1-4*t),c);`;
var shell = `// 中心から急膨張した火球の殻が、ドーナツ状に裂ける
  float radius=param("爆炎半径",44,26,46);
  float split=param("破裂時刻",.23,.13,.4,.01);
  float u=sat((t-split)/(1-split));
  float r=radius*ease(t*2.4);
  puff(0,0,34*ease(.2+t*5)*sat(1-u*5),1.74-2.9*t);
  for(int i=0;i<42;i++){
    float a=i*TWO_PI/42;
    float d=r*random(.88,1.08);
    float s=pow(sat(1-u*random(1,1.77)),.58);
    float size=12+9*sat(1-4*u);
    puff(d*cos(a),d*sin(a),size*s,random(.94,1.4)-1.4*u);
  }
  noFill();strokeWeight(1.6);stroke(c,190*sat(1-t*1.8));
  circle(0,0,120*ease(t*2.1));
  sparks(0,0,t,49,59,1,c,29);flash(0,0,22*sat(1-t*6),c);`;
var aerial = `// 上空から飛来する光点が中央で炸裂。残り火は弧を描いて落下
  float hit=param("着火時刻",.22,.1,.35,.01);
  int trails=int(param("火の尾",12,5,16));
  float q=sat(t/hit);
  for(int k=0;k<10;k++){
    float a=max(0,q-.037*k);
    puff(-42+42*a,-52+43*a,4*(1-k*.08)*sat(1-3*(t-hit)),1.43-.098*k-2*(t-hit));
  }
  float age=sat((t-hit)/(1-hit));
  if(t<hit) flash(-42+42*q,-52+43*q,5,c);
  else{
    puff(0,-9,28*ease(.28+age*6)*(1-age),1.61-2.4*age);
    for(int j=0;j<trails;j++){
      float vx=random(-52,52),vy=random(-43,-15);
      for(int i=0;i<10;i++){
        float u=sat(age-i*.019);
        if(u<=0)continue;
        puff(vx*ease(1.29*u),-9+vy*ease(1.7*u)+82*u*u,
             (8-.64*i)*sqrt(1-u),1.4-.096*i-1.01*u);
      }
    }
    sparks(0,-9,age,55,53,19,c,40);
    flash(0,-9,25*sat(1-5*age),c);
  }`;
var fuel = `// 油煙を左右に巻き上げ、下に濃い炎を残す
  int count=int(param("火球の数",28,12,42));
  float lift=param("吹き上がり",31,13,35);
  for(int j=0;j<count;j++){
    float s=random(-1,1);
    float q=sat((t-random(0,.095))*random(1.14,1.44));
    float a=4*q+abs(s)*2;
    float d=ease(q*3.5);
    float x=35*s*d+sin(a)*8*s;
    float y=18-d*(lift*random(.5,1.15)+14*(1-abs(s)))+11*cos(a);
    float r=random(14,23)*ease(q*5)*pow(1-q,.34);
    puff(x,y,r,random(.98,1.3)-q*1.63);
    puff(x,22-(31-y)*.46,r*.79,1.28-q*1.13);
  }
  for(int k=0;k<26;k++){
    float a=TWO_PI*k/26;
    float r=49*ease(2.95*t);
    puff(r*cos(a),27+11*sin(a),random(6,11)*sqrt(1-t),1.18-2.4*t);
  }
  sparks(0,14,t,62,48,5,c,47);
  flash(0,17,22*sat(1-t*4),c);`;
var blastForms = [
  ["破片爆発", fragments, "#ff5c07", "#4b4259", "#FFD781", 1.18, "加算", 13, "火片が尾を引いて飛散"],
  ["地表爆発", ground, "#ff5415", "#765347", "#FFB14E", 1.12, "通常", 13, "土塊と爆炎を噴き上げる"],
  ["二段爆発", double, "#ff4909", "#503b50", "#FFE158", 1.03, "加算", 22, "外周で一斉に誘爆"],
  ["横向き爆発", rolling, "#ff3814", "#70464a", "#FFBB53", 1.06, "加算", 15, "右へ走る爆風と煙"],
  ["爆炎の殻", shell, "#ff750b", "#6d4144", "#FFD876", 1.24, "加算", 18, "膨らんだ火球が裂ける"],
  ["空中炸裂", aerial, "#ff440d", "#675862", "#FFA049", 0.98, "加算", 25, "飛来して炸裂、火の雨"],
  ["油槽爆発", fuel, "#ff3603", "#453a43", "#FF9936", 1.34, "加算", 17, "巻き上がる炎と油煙"]
];

// node-explosions.js
var common2 = `float[] heat = new float[384];
int used = 0;
float unit = 1;
float sat(float x){return constrain(x,0,1);}
float ease(float t){return 1-sq(1-sat(t));}

void puff(float x,float y,float r,float h){
  if(r<.35 || used>=384)return;
  outPoint("噴煙",x*unit,y*unit,r*unit);
  heat[used]=max(0,h);
  used++;
}

// 発光する芯と横に伸びる閃光
void flash(float x,float y,float r,color c){
  if(r<.25)return;
  push();
  translate(x,y);noStroke();blendMode(ADD);
  for(int i=8;i>0;i--){
    fill(c,17);circle(0,0,r*i*.48);
  }
  glow(c,4);
  fill(c,200);ellipse(0,0,4*r,.24*r);
  fill(255);circle(0,0,r*.85);
  quad(-2.1*r,0,0,-r*.12,2.1*r,0,0,r*.12);
  quad(0,-r*1.2,-r*.1,0,0,r*1.2,r*.1,0);
  pop();
}
`;
var streaks = `// 一粒ごとに初速と寿命を固定。空気抵抗で減速させ、重力で落とす
void sparks(float x,float y,float age,int count,float reach,float gravity,color c,int key){
  randomSeed(seed+key);
  push();
  blendMode(ADD);noFill();
  for(int i=0;i<count;i++){
    float a=random(TWO_PI),d=random(.46,1)*reach;
    float u=sat(age*random(1.06,1.94));
    float v=max(0,u-random(.03,.17)*(1-u));
    float vx=d*cos(a),vy=d*sin(a);
    float px=x+vx*ease(u),py=y+vy*ease(u)+gravity*u*u;
    float w=random(.65,2.3);
    if(u>=1 || age<=0)continue;
    strokeWeight(w*(1-u)+.2);stroke(c,235*(1-u));
    line(x+vx*ease(v),y+vy*ease(v)+gravity*v*v,px,py);
    stroke(#FFF7CA,255*(1-u*u));point(px,py);
  }
  pop();
}
`;
var fireball = `// 中央の白熱部が先に燃え尽き、周囲に火の塊と黒煙が残る
  int count=int(param("火の塊",19,6,32));
  float lift=param("煙の上昇",14,0,22);
  float spread=ease(t*2.5);
  float core=31*ease(.14+t*4)*sat(1.48-2*t);
  puff(0,-lift*t,core,1.95-2.8*t);
  for(int i=0;i<count;i++){
    float a=TWO_PI*i/count+random(-.24,.24);
    float u=sat((t-random(0,.085))*random(1.03,1.48));
    float d=spread*random(17,36);
    float r=random(16,26)*ease(u*4.1)*pow(1-u,.49);
    float x=d*cos(a)+u*3*cos(3*a);
    float y=d*sin(a)*.88-lift*t;
    puff(x,y,r,random(1.05,1.62)-1.65*u);
    puff(x*.86+5*sin(i),y*.9-4,r*.61,1.36-2*u);
  }
  sparks(0,0,t,66,58,11,c,133);
  flash(0,0,26*sat(1-t*4.6),c);`;
var ring = `// 薄い衝撃波が炎の輪を追い越す。中心はくり抜いたままにする
  int count=int(param("環の粒数",38,16,60));
  float thickness=param("環の太さ",11,4,14);
  float r=4+44*ease(t*1.55);
  for(int i=0;i<count;i++){
    float a=TWO_PI*i/count+.31*t;
    float d=r+random(-2.2,2.2);
    float u=sat(t*random(1.06,1.62));
    float h=1.28-u*1.24+random(-.16,.16);
    puff(d*cos(a),d*sin(a),thickness*random(.52,1.25)*pow(1-u,.57),h);
  }
  noFill();blendMode(ADD);
  for(int k=0;k<3;k++){
    float q=sat((t-.035*k)*1.8);
    float size=10+109*ease(q);
    stroke(c,255*(1-q));strokeWeight(2.5*(1-q)+.25);circle(0,0,size);
    stroke(255,228*(1-q));strokeWeight(.8);circle(0,0,size-2);
  }
  sparks(0,0,t,44,60,0,c,455);
  flash(0,0,25*sat(1-t*6),c);`;
var column = `// 地面の裂け目から断続的に吹き上がる火柱
  int jets=int(param("噴出口",5,1,7));
  float power=param("噴出高度",92,55,96);
  for(int k=0;k<jets;k++){
    float side=(k-(jets-1)*.5)/max(1,(jets-1)*.5);
    for(int j=0;j<11;j++){
      float u=(t-.032*j-.082*abs(side)-random(0,.034))/.56;
      float a=random(-.08,.08)+side*.38;
      float d=power*random(.82,1)*(1-.4*abs(side))*ease(u*1.17);
      float size=random(8,16)*(1-.45*abs(side));
      if(u<=0 || u>=1)continue;
      float x=side*9+a*d+4*sin(7*u+k*2);
      float y=46-d;
      puff(x,y,size*pow(sin(PI*pow(u,.63)),.65),1.11-1.32*u+.09*cos(k));
    }
  }
  // 炎の足元を一つにつなぎ、地表に沿って土煙を広げる
  puff(0,38,14*sat(1.6-t*2.7),1.21-1.25*t);
  for(int j=0;j<22;j++){
    float a=random(TWO_PI),u=sat(t*random(1.05,1.8));
    float r=ease(u*2)*47;
    puff(r*cos(a),45+5*sin(a)-u*9,random(6,11)*(1-u),.94-1.8*u);
  }
  for(int i=0;i<58;i++){
    float u=sat((t-random(0,.19))*random(1.35,2));
    float x=random(-55,55)*u,y=43-4*random(20,92)*u*(1-u);
    stroke(c,245*sin(PI*u));strokeWeight(random(.55,1.7));
    line(x,y,x*.93,y+9*(1-2*u));
  }
  push();translate(0,43);scale(1,.37);
  flash(0,0,23*sat(1-t*2.2),c);pop();`;
var chain = `// 導火線に沿って左から右へ。各爆心の時刻と火花の種を別にする
  int count=int(param("連鎖数",5,3,8));
  float delay=param("点火間隔",.14,.04,.16,.01);
  for(int k=0;k<count;k++){
    randomSeed(seed+47*k);
    float p=k/(count-1);
    float span=min(.62,delay*(count-1));
    float u=(t-p*span)/(1-span);
    float x=-40+80*p,y=17*cos(k*2.72)+random(-5,5);
    if(u<0 || u>=1)continue;
    float radius=.96+.35*sin(p*PI);
    puff(x,y-u*6,13*radius*(1-u),1.45-2.1*u);
    for(int i=0;i<12;i++){
      float a=i*TWO_PI/12;
      float d=radius*random(6,14)*ease(2.3*u);
      float r=radius*random(8,13)*ease(.17+4*u)*sqrt(1-u);
      puff(x+d*cos(a),y+d*sin(a)-10*u,r,random(1.02,1.4)-1.68*u);
    }
    sparks(x,y,u,27,22,5,c,81*k);
    flash(x,y,11*sat(1-u*3),c);
  }`;
var mushroom = `// 柱の上端を巻き込みながら笠を広げ、地面には低い砂煙を残す
  float rise=param("雲の高さ",80,52,85);
  float top=42-rise*ease(t*1.6);
  float wide=param("笠の幅",35,18,39)*ease(t*2.35);
  float fade=pow(sat((1-t)*3.1),.72);
  for(int i=0;i<22;i++){
    float f=i/21;
    float x=sin(f*13-6*t)*(2+4*f)+random(-4,4);
    float y=lerp(44,top,f);
    puff(x,y,random(6,11)*fade*(1+.31*cos(f*6)),1.2-t*2-.47*(1-f));
  }
  puff(0,top+1,19*fade*ease(.22+5*t),1.3-1.9*t);
  for(int i=0;i<48;i++){
    float a=TWO_PI*i/48;
    float u=sat(t*random(1,1.29));
    float roll=a-3*t;
    float x=wide*cos(a)*random(.82,1.08);
    float y=top+7*sin(a)+6*abs(cos(a))+3*cos(roll);
    float r=random(10,18)*ease(.12+t*5)*pow(sat((1-u)*2.3),.6);
    puff(x,y,r,1.32-1.87*t+.21*sin(a)+random(-.17,.21));
  }
  for(int i=0;i<24;i++){
    float x=(i/23-.5)*97*ease(t*2.9);
    puff(x,43+random(-3,4)-9*t,random(5,12)*fade,1.06-t*2.66);
  }
  float u=sat(t*1.72);
  noFill();stroke(c,200*(1-u));strokeWeight(1.9);
  ellipse(0,45,118*ease(u),25*ease(u));
  sparks(0,35,t,34,29,0,c,185);
  push();translate(0,40);scale(1,.45);
  flash(0,0,22*sat(1-t*5),c);pop();`;
var lightning = `// 稲妻は太い放電路から細い枝へ。放電路を数コマずつ保持
  int branches=int(param("放電路",9,4,16));
  float reach=param("放電距離",56,32,58);
  float u=ease(.1+t*4);
  float r=(7+17*u)*(1-t);
  for(int i=0;i<14;i++){
    float a=TWO_PI*i/14;
    puff(.65*r*cos(a),.65*r*sin(a),r*random(.38,.75),1.1-1.25*t);
  }
  puff(0,0,r,1.38-t*1.6);
  blendMode(ADD);
  for(int k=0;k<branches;k++){
    randomSeed(seed+k*37);
    float a=TWO_PI*k/branches+random(-.2,.2);
    float len=reach*random(.63,1)*u;
    float power=pow(sat(1-t*random(1.03,1.62)),.6);
    randomSeed(seed+k*107+floor(frameIndex/3)*43);
    push();rotate(a+.24*t);
    for(int pass=0;pass<2;pass++){
      randomSeed(seed+71*k+131*floor(frameIndex/3));
      float x=0,y=0;
      strokeWeight(pass==0?3.2:1);
      stroke(pass==0?c:#F8FFFF,power*(pass==0?141:255));
      for(int j=1;j<=11;j++){
        float nx=len*j/11,ny=sin(PI*j/12)*random(-9,9);
        line(x,y,nx,ny);
        if(j==6 || j==8){
          float dy=random(-15,15);
          line(x,y,x+5,y+dy*.64);
          line(x+5,y+dy*.64,x+4,y+dy);
          line(x+4,y+dy,x+15,y+dy*1.16);
        }
        x=nx;y=ny;
      }
    }
    pop();
  }
  noFill();strokeWeight(1.4);stroke(#B5FCFF,255*(1-t));
  circle(0,0,r*2.18);
  flash(0,0,19*pow(1-t,2)*(.82+.18*sin(37*t)),c);`;
var ice = `// 結晶を放射状に飛ばす。回転で変わる投影幅で面の明暗を切り替える
  int count=int(param("破片数",22,10,38));
  float size=param("結晶の長さ",22,8,29);
  for(int i=0;i<17;i++){
    float a=TWO_PI*i/17, d=random(9,34)*ease(t*2);
    puff(d*cos(a),d*sin(a),random(9,21)*sat(1-1.74*t),.93-t*1.24);
  }
  for(int k=0;k<count;k++){
    float a=(k+random(-.4,.4))*TWO_PI/count;
    float u=sat(t*random(1.02,1.49));
    float d=random(23,43)*ease(u*1.62);
    float spin=random(-1.8,1.8);
    float len=random(.5,1.04)*size*pow(1-u,.68);
    float face=cos(u*7+4*k);
    float w=len*(.12+.14*abs(face));
    if(len<.1)continue;
    push();translate(d*cos(a),d*sin(a)+17*u*u);
    rotate(a+spin*u);
    noStroke();
    fill(#1361CE);quad(-len*.48,0,-len*.08,-w,len*.89,0,0,w);
    fill(lerpColor(#217EEA,c,.45+.44*face));
    triangle(-len*.05,-w,len*.89,0,0,0);
    fill(lerpColor(c,#FFFFFF,.51-.48*face));triangle(0,0,len*.89,0,0,w);
    fill(#E9FFFF);triangle(-len*.48,0,0,0,0,-w);
    stroke(#D3FFFF,200*(1-u));strokeWeight(.86);
    line(0,-w,len*.89,0);
    pop();
  }
  sparks(0,0,t,70,55,6,c,48);
  flash(0,0,23*sat(1-t*3.2),c);`;
var fireworks = `// 昇り玉の軌跡。開いた火の玉を複数の過去時刻で描いて尾を引く
  int count=int(param("光の筋",48,18,70));
  float gravity=param("垂れ下がり",21,4,23);
  color second=picker("内輪の色",#62DAFF);
  float q=sat(t/.15);
  float y=53-62*ease(q);
  if(t<.19){
    stroke(c,224*sat((.19-t)*18));strokeWeight(2);line(0,y,0,y+min(57-y,19));
    flash(0,y,3,c);
  }
  float age=(t-.15)/.85;
  if(age>=0){
    for(int i=0;i<12;i++){
      float a=i*TWO_PI/12;
      float r=random(0,14)*ease(age*3);
      puff(r*cos(a),-9+r*sin(a)-age*13,random(6,15)*sat(1-age*3),.95-age*2.5);
    }
    blendMode(ADD);noStroke();
    for(int k=0;k<count;k++){
      float a=TWO_PI*(k+random(-.32,.32))/count;
      float d=random(44,55);
      if(k%4==0)d*=.55;
      float u=age*random(1.19,1.47);
      float fall=gravity*random(.68,1);
      color trail=lerpColor(k%4==0?second:c,#FFF280,random(.02,.47));
      float px=0,py=0;
      boolean tail=false;
      for(int j=16;j>=0;j--){
        float v=u-.019*j;
        if(v<0 || v>=1)continue;
        float f=(1-j/17)*sat((1-v)*3);
        float x=d*ease(v*1.12)*cos(a);
        float z=-9+d*ease(v*1.12)*sin(a)+fall*v*v;
        if(tail){
          stroke(trail,150*f);strokeWeight(1.36*f);
          line(px,py,x,z);noStroke();
        }
        px=x;py=z;tail=true;
        fill(trail,122*f);circle(x,z,.75+1.45*f);
        if(j==0){
          fill(255,250*f);circle(x,z,2*f);
          if(k%3==0)flash(x,z,f*(1.64+1.06*cos(32*t+k)),trail);
        }
      }
    }
    flash(0,-9,17*sat(1-4*age),c);
  }`;
var gravity = `// 先に光を吸い込み、中心がつぶれた瞬間に円盤を解放
  int arms=int(param("渦の腕",5,3,8));
  float spin=param("回転",1.2,.3,2,.1);
  float u=sat(t/.46),v=sat((t-.46)/.54);
  float hole=18*pow(sin(PI*u),.57);
  float wave=49*ease(v);
  for(int j=0;j<34;j++){
    float a=TWO_PI*j/34+u*3;
    float d=hole+wave+random(-2,2);
    float r=(5+7*sat(u*1.9))*(1-v);
    puff(d*cos(a),d*sin(a),r,random(.57,1.06)+.65*v-1.22*v*v);
  }
  push();rotate(-.32);
  noFill();blendMode(ADD);
  for(int k=0;k<arms;k++){
    float a=TWO_PI*k/arms+u*spin*TWO_PI;
    float x=0,y=0;
    for(int j=0;j<=32;j++){
      float f=j/32;
      float d=(1-f)*(58-hole)*sqrt(1-u)+hole+wave;
      float b=a+f*2.58+v*3;
      float px=cos(b)*d,py=sin(b)*d*.66;
      stroke(lerpColor(c,#FFFFFF,f*.68),230*sin(PI*f)*(1-u));
      strokeWeight(1+3*f);
      if(j>0)line(x,y,px,py);
      x=px;y=py;
    }
  }
  strokeWeight(1.4);stroke(#F0D5FF,255*(1-v));
  ellipse(0,0,2*wave,2*wave);
  if(hole>.1){
    blendMode(BLEND);
    fill(#070419);glow(c,6);stroke(#FFCCFF);
    circle(0,0,2*hole);
    noFill();stroke(c);strokeWeight(2.6);
    arc(0,0,hole*5.4,hole*1.11,-.6,PI+.6);
    stroke(255);strokeWeight(1.2);
    arc(0,0,hole*5.4,hole*1.15,-.3,PI+.22);
  }
  pop();
  sparks(0,0,v,57,60,0,c,91);
  flash(0,0,26*sat(1-abs(t-.46)*7),c);`;
var venom = `// 毒液が破裂して飛び散り、細かな泡が上昇しながら弾ける
  int drops=int(param("飛び散る粒",27,8,38));
  float lift=param("泡の上昇",33,12,39);
  for(int i=0;i<24;i++){
    float a=random(TWO_PI),u=sat(t*random(1.01,1.65));
    float d=random(8,34)*ease(2*u);
    float r=random(9,19)*ease(.18+u*6)*pow(1-u,.44);
    puff(d*cos(a),8+d*sin(a)*.87-lift*u*.65,r,random(.65,1.15)-.91*u);
  }
  for(int j=0;j<drops;j++){
    float u=sat(t*random(1.06,1.7));
    float a=TWO_PI*j/drops, d=random(30,57);
    float x=cos(a)*d*ease(u*1.52),y=9+sin(a)*d*.64*ease(1.86*u)-64*u*(1-u)+21*u*u;
    float r=random(1,5)*pow(1-u,.65);
    noStroke();fill(#327D20);
    circle(x,y,2*r+1.15*(1-u));
    fill(c);circle(x-.2*r,y-.23*r,r*1.67);
    fill(#F8FFC8);circle(x-r*.39,y-r*.55,r*.65);
    if(j%2==0 && u<.6){
      stroke(c,200*(1-u/.6));strokeWeight(.86*r);line(x,y,x*.79,y*.79);
    }
  }
  for(int i=0;i<19;i++){
    float u=sat((t-random(.08,.39))*random(1.7,2.1));
    float x=random(-42,42)+3*sin(i+9*u),y=random(2,32)-lift*u;
    float r=random(3,9)*pow(sin(u*PI),.64);
    if(r<.1)continue;
    fill(#0C351B,145);stroke(c);strokeWeight(1.3);circle(x,y,2*r);
    noFill();stroke(#F5FFC6);strokeWeight(1);arc(x,y,r*1.32,r*1.32,PI+.17,4.8);
  }
  flash(0,7,19*sat(1-5*t),c);`;
function sketch(body, accent) {
  return common2 + (body.includes("sparks(") ? streaks : "") + `
void draw(){
  clear();
  randomSeed(seed);
  used=0;
  float t=progress;
  unit=min(width,height)/128*param("規模",100,25,120)/100;
  color c=picker("閃光色",${accent});
  translate(width/2,height/2);
  scale(unit);
  blendMode(BLEND);
  noStroke();noFill();
  ${body}

  // 炎の濃度と前景を同時にフェードアウト
  outList("温度",heat);
  outNumber("余韻",sat((1-t)*7));
}`;
}
var presets = [
  ...blastForms,
  ["火球炸裂", fireball, "#ff5414", "#504855", "#FFAD38", 1.14, "通常", 11, "白熱する芯と黒煙"],
  ["環状衝撃波", ring, "#ff870c", "#8c5050", "#FFD36A", 0.87, "加算", 14, "先行する光の輪"],
  ["火柱噴出", column, "#ff340e", "#50333c", "#FFAC19", 1.12, "加算", 17, "噴き上がる炎と火の粉"],
  ["連鎖爆破", chain, "#ff5809", "#674764", "#FFE354", 1, "加算", 17, "時間差で次々と点火"],
  ["きのこ雲", mushroom, "#ff6a13", "#655461", "#FFB849", 0.95, "加算", 18, "上昇する笠と砂煙"],
  ["雷電炸裂", lightning, "#2948ff", "#35295d", "#438AFF", 1.13, "加算", 12, "枝分かれする放電"],
  ["氷晶破砕", ice, "#2498fa", "#397ba5", "#7BFAFF", 0.73, "通常", 14, "回転しながら飛ぶ結晶"],
  ["星屑花火", fireworks, "#ec3981", "#562f60", "#FF298A", 0.92, "加算", 25, "昇り玉と二重の花"],
  ["重力崩壊", gravity, "#9f27fa", "#442455", "#CD52FF", 0.85, "通常", 13, "吸い込みから反発へ"],
  ["毒液破裂", venom, "#6bc612", "#325539", "#BAFF36", 1.14, "通常", 14, "飛び散る液滴と気泡"]
];
var plumePoses = Object.fromEntries(
  presets.map(([name, , , , , , , frame2, hint]) => [name, [frame2, hint]])
);
function plumeGraphs(graphOf2) {
  return presets.map(([name, body, fire2, smoke, accent, rough, mode]) => {
    const graph = graphOf2(
      name,
      [
        ["script", 0, 20, {}, sketch(body, accent)],
        ["plume", 267, 221, { 炎色: fire2, 煙色: smoke, 半径: 1, 乱れ: rough }],
        ["blend", 552, 0, { 方法: mode }],
        ["output", 813, 36]
      ],
      [
        [1, "噴煙", 2, "点群"],
        [1, "温度", 2, "熱量列"],
        [1, "余韻", 2, "濃度"],
        [2, "画像", 3, "背景"],
        [1, "画像", 3, "前景"],
        [1, "余韻", 3, "不透明度"],
        [3, "画像", 4, "画像"]
      ],
      48
    );
    graph.fps = 30;
    return graph;
  });
}

// effects-lightning.js
var helpers = `
// 放電路に垂直な方向へ中間点をずらし、数コマごとに枝を張り替える
void arcBolt(float x,float y,float a,float b,float w,float zig,int key){
  if(w<.08)return;
  float len=dist(x,y,a,b);
  if(len<1)return;
  float nx=(y-b)/len,ny=(a-x)/len;
  int count=max(4,int(len/5));
  push();blendMode(ADD);noFill();
  for(int pass=0;pass<3;pass++){
    randomSeed(seed+key*371+43*floor(frameIndex/3));
    float px=x,py=y;
    stroke(pass==2?#F9FFFF:C,pass==0?51:(pass==1?182:244));
    strokeWeight(w*(pass==0?5:(pass==1?2.2:.83)));
    for(int i=1;i<=count;i++){
      float f=i/count;
      float off=random(-zig,zig)*pow(sin(PI*f),.48);
      float q=lerp(x,a,f)+nx*off,r=lerp(y,b,f)+ny*off;
      line(px,py,q,r);
      if(i%5==2 && i<count-1 && pass>0){
        float s=(random(1)>.5?1:-1)*zig;
        float u=q+s*nx+ny*4,v=r+s*ny-nx*4;
        strokeWeight(.44*w);
        line(q,r,u,v);line(u,v,u+nx*s*.78-ny*1.5,v+ny*s*.78+nx*1.5);
        strokeWeight(w*(pass==1?2.2:.83));
      }
      px=q;py=r;
    }
  }
  pop();
  dotLight(a,b,w*.61);
}
`;
var presets2 = [
  [
    "落雷",
    "#427aff",
    13,
    "上空から分岐して着地",
    `// 本流の先端が地面に届いたところで光る
  float w=param("雷の太さ",2.9,1,5);
  float u=ease(T*5);
  float y=-51+93*u;
  float p=.71+.29*sin(34*T);
  arcBolt(10,-51,-6,y,w*p,4+8*u,3);
  if(T>.06)arcBolt(8,-24,36,lerp(-24,13,u),1.36*p,7,1);
  if(T>.09)arcBolt(-8,3,-42,lerp(3,33,u),1.15*p,6,8);
  if(T>.15){
    flare(-6,42,13*p);
    noFill();stroke(C,192);strokeWeight(1.4);ellipse(-6,43,72*p,9);
    for(int j=0;j<18;j++){
      float v=(T*2+j/18)%1;
      dotLight(-6+38*sin(54*j)*v,43-14*sin(PI*v),1-v);
    }
  }`
  ],
  [
    "双極放電",
    "#00CFFF",
    19,
    "二極の間を飛ぶ火花",
    `// 両側の電極から中央へ
  int n=int(param("放電本数",4,1,6));
  float d=47*ease(.25+T*4);
  for(int j=0;j<n;j++){
    float y=22*sin(T*13+TWO_PI*j/n);
    arcBolt(-d,0,0,y,1.1,7,j);
    arcBolt(0,y,d,0,1.1,7,20+j);
  }
  for(int s=-1;s<=1;s+=2){
    flare(s*d,0,8+sin(19*T));
    noFill();stroke(C,177);strokeWeight(1.4);ellipse(s*d,0,14,46);
  }`
  ],
  [
    "連鎖電撃",
    "#D682FF",
    25,
    "標的を順番に伝導",
    `// 一つ前の着点から次の着点へ
  int n=int(param("中継点",5,3,7));
  float px=-51,py=30;
  for(int i=1;i<=n;i++){
    float u=sat(T*2.2*n-i+1);
    float x=102*i/n-51,y=(i%2==0?1:-1)*(25+9*sin(i*4));
    if(u>0){
      arcBolt(px,py,lerp(px,x,u),lerp(py,y,u),1.77,6,i*9);
      flare(px,py,5+2*sin(18*T-i));
      if(i==n)flare(x,y,6);
    }
    px=x;py=y;
  }`
  ],
  [
    "電磁環",
    "#548FFF",
    19,
    "輪の上を走る稲妻",
    `// 輪の受け渡し点を回転
  float radius=param("半径",41,20,46)*ease(.21+T*3);
  for(int j=0;j<10;j++){
    float a=T*2.9+TWO_PI*j/10,b=a+TWO_PI/10;
    arcBolt(radius*cos(a),radius*sin(a),radius*cos(b),radius*sin(b),1.6,7,j);
    if(j%2==0)flare(radius*cos(a),radius*sin(a),5);
  }
  noFill();stroke(C,125);strokeWeight(1.2);
  circle(0,0,2*radius-8);circle(0,0,2*radius+7);`
  ],
  [
    "球電",
    "#709FFF",
    15,
    "球面に沿うアーク",
    `// 球面上を滑る経線と中心核
  int n=int(param("経線",7,3,10));
  float r=36+4*cos(T*16);
  noStroke();
  for(int i=1;i<=7;i++){fill(C,17);circle(0,0,r*i*.29);}
  for(int i=0;i<n;i++){
    float a=T*6+i*TWO_PI/n;
    float x=r*cos(a),y=8*sin(a);
    arcBolt(0,-r,x,y,1+.46*sin(a),4.4,i);
    arcBolt(x,y,0,r,1+.46*sin(a),4.4,i+20);
  }
  noFill();stroke(C);strokeWeight(1.7);circle(0,0,2*r);
  flare(0,0,10+4*sin(13*T));`
  ],
  [
    "雷の檻",
    "#9A6EFF",
    20,
    "円周を囲む電柱",
    `// 手前と奥で太さを変える
  int n=int(param("電柱数",6,3,9));
  for(int s=-1;s<=1;s+=2){
    noFill();stroke(C);strokeWeight(2);ellipse(0,s*36,84,22);
  }
  for(int k=0;k<n;k++){
    float a=T*3.2+k*TWO_PI/n;
    float x=42*cos(a),z=sin(a);
    arcBolt(x,-36+11*z,x,36+11*z,1.5+.58*z,6,k);
    flare(x,36+11*z,4);
  }`
  ],
  [
    "昇雷",
    "#FFBB24",
    18,
    "地を走り上方へ放電",
    `// 地面の裂け目から扇状に逆放電
  int n=int(param("枝数",6,3,9));
  float u=ease(T*3);
  for(int j=0;j<n;j++){
    float a=j/(n-1)-.5;
    float y=42-u*(91-53*abs(a)+6*sin(j));
    arcBolt(0,42,91*a*u,y,1.54,6+3*cos(j),j);
  }
  arcBolt(-52,43,52,43,1.66,4,15);
  flare(0,42,13);`
  ],
  [
    "螺旋雷",
    "#1FFFC6",
    23,
    "絡み合う二本の放電",
    `// 二重らせんの節点を結ぶ
  float turns=param("巻き数",1.6,.7,3,.1);
  for(int side=-1;side<=1;side+=2){
    for(int i=0;i<14;i++){
      float a=turns*TWO_PI*i/14+T*11;
      float b=a+turns*TWO_PI/14;
      arcBolt(side*25*cos(a),7*i-49,side*25*cos(b),7*i-42,1.38+.5*side*sin(a),3.4,i+18*side);
    }
  }
  flare(0,0,7);`
  ],
  [
    "雷雲連撃",
    "#678EFF",
    21,
    "雲から落ちる複数の雷",
    `// 雲底の各放電に短い時間差をつける
  int n=int(param("雷の数",5,3,7));
  noStroke();
  for(int i=0;i<23;i++){
    float x=41*sin(i*8+T),y=-33+6*cos(4*i+T*3);
    fill(lerpColor(#1F2258,C,.27+.24*cos(i+T*13)),222);circle(x,y,19+9*sin(i));
  }
  for(int k=0;k<n;k++){
    float f=(k/(n-1)-.5)*81;
    float u=sat((T-.057*k)*1.62);
    if(u<=0 || u>=1)continue;
    float y=-24+67*ease(4*u);
    arcBolt(f,-33,f+5*cos(k),y,.45+1.8*sin(PI*u),6,k+1);
    flare(f+5*cos(k),y,6*sin(PI*u));
  }`
  ]
];
var lightning2 = { helpers, presets: presets2 };

// effects-frost.js
var helpers2 = `
// 幾つかの面を持つ氷の柱。角度が0のとき上に伸びる
void prism(float x,float y,float a,float r,float w,float light){
  if(r<.15)return;
  push();translate(x,y);rotate(a);
  noStroke();fill(#143579);
  quad(0,0,-w,-.24*r,0,-r,w,-.19*r);
  fill(lerpColor(#1857C8,C,.46+.24*light));
  triangle(0,0,-w,-.24*r,0,-r);
  fill(lerpColor(C,#FFFFFF,.62-.24*light));
  triangle(0,-.11*r,0,-r,w,-.19*r);
  fill(#528EFF,211);triangle(0,0,-w,-.24*r,w,-.19*r);
  fill(255,174);triangle(0,-.67*r,-.62*w,-.38*r,.54*w,-.49*r);
  stroke(#D9FFFF,202);strokeWeight(.84);
  line(-w,-.24*r,0,-r);line(0,-r,w,-.19*r);
  pop();
}
void snow(float wind,int count){
  randomSeed(seed+87);
  for(int i=0;i<count;i++){
    float u=(random(1)+T*random(.6,1.43))%1;
    float x=random(-46,46)+wind*(u-.5)+sin(i+u*6)*4;
    dotLight(x,-53+106*u,random(.29,1.17)*sin(PI*u));
  }
}
`;
var presets3 = [
  [
    "氷柱落とし",
    "#61DFFF",
    17,
    "上空から鋭い氷柱が落下",
    `// 長い氷柱が時間差で落下し、地表で割れる
  int n=int(param("氷柱数",7,3,10));
  for(int i=0;i<n;i++){
    float x=90*i/(n-1)-45;
    float q=sat((T-.05*i)*1.6);
    float r=random(24,53)*sat((1-q)*6);
    float y=-52+98*sat(q*q*2.3);
    prism(x,max(-54,y-r),PI,min(r,54+y),7,cos(i));
    if(q>.64)flare(x,45,6*sat((1-q)*5));
  }
  snow(8,49);`
  ],
  [
    "氷の壁",
    "#46C9F7",
    25,
    "足元から氷壁がせり出す",
    `// 中央の結晶から左右へ隆起
  int n=int(param("柱の数",9,4,12));
  for(int j=0;j<n;j++){
    float f=2*j/(n-1)-1;
    float q=ease(3.4*T-abs(f)*.85);
    float h=q*(81-32*abs(f)+9*cos(5*j));
    prism(f*41,43-.13*h,.17*f,h,12,sin(7*j));
    prism(f*43,44,.31*f,h*.46,10,cos(j));
  }
  noFill();stroke(C,164);ellipse(0,42,114,18);
  snow(-9,38);`
  ],
  [
    "霜の六花",
    "#70EAFF",
    29,
    "枝分かれして育つ霜",
    `// 六本の主枝に、成長の遅い側枝を付ける
  int n=int(param("枝の段数",6,3,8));
  float r=50*ease(T*1.6);
  push();rotate(T*.58);
  for(int i=0;i<6;i++){
    rotate(PI/3);
    strokeWeight(3.4);stroke(C);glow(C,4);line(0,0,0,-r);
    strokeWeight(1.04);stroke(255);line(0,0,0,-r);
    for(int j=0;j<n;j++){
      float d=7+j*38/n;
      float h=(15-8*j/n)*sat((r-d)/10);
      if(h<=0)continue;
      for(int s=-1;s<=1;s+=2){
        strokeWeight(1.62);stroke(#BFFFFF);line(0,-d,s*h,-d-h);
        line(.56*s*h,-d-.56*h,s*h,-d-h*.52);
      }
    }
    prism(0,0,0,r*.67,6,.21);
  }
  pop();snow(0,24);flare(0,0,6);`
  ],
  [
    "吹雪の渦",
    "#8CEBFF",
    20,
    "雪片を巻き上げる旋風",
    `// 高さごとに渦半径と奥行きを変える
  float speed=param("風速",2.5,1,5,.1);
  for(int i=0;i<10;i++){
    float u=(i/10+T)%1;
    float y=47-89*u,r=9+36*u;
    float a=T*speed*6+i;
    noFill();strokeWeight(1+3*sin(PI*u));
    stroke(C,169*sin(PI*u));arc(0,y,2*r,15,a,a+4.81);
    stroke(255,233*sin(PI*u));strokeWeight(1);
    arc(0,y-3,2*r,15,a+.3,a+3.7);
    prism(r*cos(a),y+6*sin(a),a+.61,11,3,sin(a));
  }
  snow(13,74);`
  ],
  [
    "凍結球",
    "#288FFF",
    21,
    "球面を走る氷の亀裂",
    `// 内側から凍り、ひびが外へ伝わる
  float r=param("球の半径",39,22,46)*ease(T*4+.12);
  noStroke();fill(#173470);circle(0,0,2*r);
  for(int j=0;j<18;j++){
    float a=TWO_PI*j/18,b=TWO_PI*(j+1)/18;
    float x=r*cos(a),y=r*sin(a);
    fill(lerpColor(#183878,C,.42+.31*sin(j*4+T*5)));
    triangle(0,0,x,y,r*cos(b),r*sin(b));
  }
  for(int k=0;k<7;k++){
    push();rotate(k*TAU/7);
    float px=0,py=0;
    for(int j=1;j<=6;j++){
      float q=sat(2*T-j*.082);
      float x=random(-5,5)*q,y=-r*(j/6)*q;
      stroke(255,201);strokeWeight(1.26);line(px,py,x,y);
      line(x,y,x+5*q,y+q*3);px=x;py=y;
    }
    pop();
  }
  noFill();strokeWeight(2);stroke(#C3FFFF);glow(C,6);
  circle(0,0,2*r);arc(0,0,r*1.72,r*1.72,3.6,4.44);
  glow(0,0);snow(0,23);`
  ],
  [
    "冷気の息",
    "#75E6FF",
    22,
    "扇状に広がる氷霧",
    `// 風下ほど流線間隔が広がる
  int n=int(param("流線",26,10,39));
  for(int k=0;k<n;k++){
    float u=(T*1.4+random(1))%1;
    float s=random(-1,1),x=-51+u*98,y=s*46*pow(u,1.25);
    noFill();strokeWeight(1+5*u);
    stroke(C,126*sin(PI*u));bezier(-47,0,-17,y*.04,x-14,y*1.16,x,y);
    prism(x,y,1.57+s*.5,9*sin(PI*u),2,cos(k));
    dotLight(x,y,sin(PI*u));
  }
  flare(-48,0,7);`
  ],
  [
    "氷輪の花",
    "#6CCFFF",
    23,
    "二層の氷刃が開く",
    `// 内外で逆向きに回転
  int n=int(param("花弁",12,6,16));
  for(int i=0;i<n;i++){
    float a=TWO_PI*i/n;
    prism(0,0,a+T*1.3,(45+7*cos(i*3))*ease(T*3),9,cos(a));
  }
  for(int j=0;j<6;j++)prism(0,0,PI*j/3-T,30*ease(3*T-.43),6,-1);
  flare(0,0,8);snow(0,31);`
  ],
  [
    "凍土の波",
    "#46D6F7",
    24,
    "地表を走る凍結前線",
    `// 氷の波紋が通った場所に杭を残す
  int n=int(param("氷の杭",16,8,22));
  float r=52*ease(T*1.47);
  noFill();stroke(C);strokeWeight(2);ellipse(0,17,2*r,r*.86);
  for(int i=0;i<n;i++){
    float a=TAU*i/n;
    float q=ease((T-i*.018)*2.2);
    float x=r*.87*cos(a),y=18+r*.42*sin(a);
    prism(x,y,.22*cos(a),random(17,41)*q,6,cos(4*a));
    dotLight(x,y,q*.89);
  }
  prism(0,22,.06,70*ease(T*3),14,.3);snow(0,18);`
  ],
  [
    "霰の群れ",
    "#86EBFF",
    26,
    "氷粒が斜めに降り注ぐ",
    `// 角張った粒と斜めの尾
  int n=int(param("霰の数",32,10,48));
  for(int j=0;j<n;j++){
    float u=(random(1)+T*random(.9,2.1))%1;
    float x=random(-34,34)+17-34*u, y=-51+98*u;
    float r=random(2,7)*sin(PI*u);
    stroke(C,159*sin(PI*u));strokeWeight(r*.57);line(x,y,x+4*r*.36,y-r*4);
    prism(x,y+r,0,2*r,r*.74,cos(j));dotLight(x,y,r*.076);
  }
  snow(-20,28);`
  ]
];
var frost = { helpers: helpers2, presets: presets3 };

// effects-slash.js
var helpers3 = `
// 二次曲線の接線から法線を求め、刃先と消えていく尾の間に帯を作る
void blade(float x,float y,float hx,float hy,float ex,float ey,float width,float age,color tint){
  if(age<=0 || age>=1)return;
  float head=ease(age*2.33);
  float tail=sq(sat((age-.30)/.70));
  float size=width*pow(sin(PI*pow(age,.71)),.73);
  push();noStroke();
  for(int pass=0;pass<4;pass++){
    float left=pass==0?-.64:(pass==1?-.46:(pass==2?.05:-.92));
    float right=pass==0?.52:(pass==1?.43:(pass==2?.33:-.86));
    if(pass==0){glow(tint,6);fill(tint,127);}
    if(pass==1){glow(0,0);fill(tint,213);}
    if(pass==2)fill(#FFFFFF,253);
    if(pass==3)fill(tint,211);
    beginShape();
    for(int k=0;k<42;k++){
      float f=k<=20?k/20:(41-k)/20;
      float q=lerp(tail,head,f);
      float px=lerp(lerp(x,hx,q),lerp(hx,ex,q),q);
      float py=lerp(lerp(y,hy,q),lerp(hy,ey,q),q);
      float vx=lerp(hx-x,ex-hx,q),vy=lerp(hy-y,ey-hy,q);
      float m=size*pow(sin(PI*f),.72)*(.47+.85*f)*(k<=20?left:right)/max(1,mag(vx,vy));
      vertex(px-vy*m,py+vx*m);
    }
    endShape(CLOSE);
  }
  pop();
}
void chips(float angle,float t){
  for(int i=0;i<25;i++){
    float q=sat((t-random(0,.24))*random(1.03,1.57));
    float f=random(-1,1)*46,h=random(-33,33)*q;
    float x=cos(angle)*f-h*sin(angle);
    float y=sin(angle)*f+h*cos(angle);
    dotLight(x,y,random(.3,1.2)*sin(PI*q));
  }
}
`;
var presets4 = [
  [
    "袈裟斬り",
    "#34C5FF",
    18,
    "肩口から斜めに一閃",
    `// 斜めに切り下ろし、刃の後ろに細い残像を残す
  float bend=param("反り",39,4,52);
  blade(-49,-47,bend,-bend,47,49,19,T+.035,C);
  blade(-39,-49,bend+9,-bend,50,34,3,T-.032,#B4FAFF);
  chips(.77,T);`
  ],
  [
    "水平一文字",
    "#FF9C29",
    16,
    "横に走る居合い抜き",
    `// 一瞬で引き抜いた刃の先を光らせる
  float y=param("高さ",0,-24,24);
  blade(-58,y+6,8,y-11,59,y-3,11,T+.05,C);
  blade(-47,y+12,15,y,46,y+6,2.6,T-.06,#FF482A);
  flare(-48+93*ease(2.31*T),y-3,8*sat(1-T));
  chips(0,T);`
  ],
  [
    "十字斬り",
    "#FF4579",
    21,
    "二太刀が時間差で交差",
    `// 二撃目が一撃目を横切る
  float delay=param("二撃目",.19,.09,.38,.01);
  blade(-46,-47,6,-8,46,46,13,T+.02,C);
  blade(46,-46,-8,-7,-46,46,16,(T-delay)/(1-delay),#FFD96D);
  flare(0,-4,12*sat(1-abs(T-delay-.19)*5));
  chips(T>delay?-.78:.78,T);`
  ],
  [
    "三連爪",
    "#C171FF",
    21,
    "三本の爪が平行に走る",
    `// 三筋の爪痕の長さと間隔をずらす
  float gap=param("間隔",14,8,17);
  for(int k=-1;k<=1;k++){
    float f=k*gap*.71;
    blade(-41+f,40+f,-44+f,-41+f,42+f,-38+f,11-abs(k)*2,T-k*.05,C);
  }
  chips(-.78,T);`
  ],
  [
    "円月斬",
    "#12E9C4",
    26,
    "全周を切り払う回転",
    `// 刃先の角度に合わせて軌跡を巻き取る
  float r=param("半径",40,24,44);
  float a=ease(1.39*T)*TAU*1.32;
  float length=5.68*sat(2*T+.11)*sat((1-T)*2.37);
  push();rotate(a);
  for(int j=0;j<3;j++){
    noStroke();fill(j==0?C:(j==1?#E4FFFF:C),j==2?157:242);
    if(j==0)glow(C,5);else glow(0,0);
    beginShape();
    for(int k=0;k<98;k++){
      float f=k<49?k/48:(97-k)/48;
      float b=-length*f;
      float w=sin(PI*pow(f,.58))*(j==0?16:(j==1?6:1.8));
      float d=r+(j==2?9:0)+(k<49?2:-w);
      vertex(d*cos(b),d*sin(b));
    }
    endShape(CLOSE);
  }
  pop();
  for(int i=0;i<21;i++){
    float b=a-random(.12,5.6),d=r+random(-15,12);
    dotLight(d*cos(b),d*sin(b),random(.4,1.4)*sin(PI*T));
  }`
  ],
  [
    "斬り上げ",
    "#84EE5E",
    19,
    "下から反り上がる曲線",
    `// 下端からすくい、鋭く振り上げる
  float h=param("軌道の深さ",67,36,77);
  blade(-52,16,46,h,28,-56,23,T+.04,C);
  blade(-37,27,53,49,37,-47,5,T-.065,#FFFA8B);
  chips(-.88,T);`
  ],
  [
    "唐竹割り",
    "#FF342F",
    16,
    "真上から縦に振り下ろす",
    `// 厚い刃を振り下ろし左右に火花を散らす
  float w=param("刃幅",21,8,27);
  blade(0,-59,-6,-16,0,55,w,T+.044,C);
  for(int s=-1;s<=1;s+=2){
    blade(6*s,-46,23*s,-3,3*s,52,4,T-.04,#FFB459);
  }
  flare(0,42,13*sat(1-abs(T-.43)*5));
  chips(HALF_PI,T);`
  ],
  [
    "燕返し",
    "#6994FF",
    25,
    "往路と復路で弧を描く",
    `// 切り抜けた先から折り返す
  float delay=param("折り返し",.28,.12,.42,.01);
  blade(-49,29,-2,-56,49,-17,14,T+.045,C);
  blade(49,-17,5,48,-49,-26,12,(T-delay)/(1-delay),#FF5FE8);
  flare(46,-17,7*sat(1-abs(T-delay)*6));
  chips(-.45,T);`
  ],
  [
    "乱れ斬り",
    "#FFE567",
    22,
    "角度の異なる高速連撃",
    `// 斬りつける角度と中心からの距離を毎回変える
  int n=int(param("斬撃数",8,4,10));
  for(int i=0;i<n;i++){
    float q=(T-.6*i/n)/.46;
    push();rotate(random(PI)+i*2.4);
    float h=random(-19,19);
    blade(-49,h,0,random(-32,32),49,h,random(5,11),q,i%2==0?C:#FF5348);
    pop();
  }
  chips(T*7,T);`
  ],
  [
    "双牙斬",
    "#FF7349",
    20,
    "両側から挟み切る",
    `// 二振りの曲刀が鏡像を描く
  float opening=param("開き",69,42,76);
  for(int s=-1;s<=1;s+=2){
    push();scale(s,1);
    blade(2,-51,opening,-12,1,52,16,T+.023,C);
    blade(14,-41,opening+12,-2,11,45,3.4,T-.06,#FFF4AD);
    pop();
  }
  chips(HALF_PI,T);
  flare(0,45,8*sat(1-abs(T-.39)*6));`
  ]
];
var slash = { helpers: helpers3, presets: presets4, fps: 60 };

// effects-impact.js
var helpers4 = `
// 打点に向かう線と、そこから伸びる太い角。芯を残して急速に縮める
void hit(float x,float y,float angle,float r,float w,int n,color c){
  if(r<=.05)return;
  push();translate(x,y);rotate(angle);scale(1,w);
  noStroke();
  for(int p=0;p<3;p++){
    float s=p==0?1:(p==1?.81:.56);
    fill(p==0?c:(p==1?lerpColor(c,#FFFFFF,.48):#FFFFFF));
    if(p==0)glow(c,4);else glow(0,0);
    beginShape();
    for(int k=0;k<2*n;k++){
      float a=PI*k/n;
      float d=k%2==0?.79+.21*cos(7.41*k):.36+.07*sin(k*5);
      vertex(r*s*d*cos(a),r*s*d*sin(a));
    }
    endShape(CLOSE);
  }
  pop();
}
void scatter(float x,float y,float t,float reach,float bias){
  if(t<0)return;
  push();noFill();
  for(int j=0;j<23;j++){
    float a=random(TAU),q=sat(t*random(1.01,1.54));
    float d=reach*random(.59,1);
    float dx=d*(cos(a)+bias),dy=d*sin(a);
    float h=ease(q*1.6),f=h-.34*(1-q);
    if(q>=1)continue;
    stroke(C,224*(1-q));strokeWeight(2.1*(1-q));
    line(x+dx*f,y+dy*f,x+dx*h,y+dy*h);
    dotLight(x+dx*h,y+dy*h,1.17*(1-q));
  }
  pop();
}
`;
var presets5 = [
  [
    "正拳突き",
    "#FF9B15",
    11,
    "まっすぐ突き抜ける衝撃",
    `// 速度線が一点へ集まり、命中後は前へ抜ける
  int rays=int(param("速度線",13,6,20));
  float x=-41+52*ease(T*6);
  for(int i=0;i<rays;i++){
    float y=random(-20,20);
    stroke(C,202*sat(1.25-2*T));strokeWeight(random(.6,3));
    line(-55+random(16),y,x,y*.4);
  }
  hit(x,0,.1,40*ease(.25+5*T)*sat(1.27-2*T),.88,11,C);
  scatter(10,0,T-.09,35,.33);`
  ],
  [
    "横殴り",
    "#FE5740",
    13,
    "横向きに潰れる打点",
    `// 左側の衝突面が扁平になり、右に押し出される
  float pushDist=param("押し込み",29,16,36);
  float x=-18+pushDist*ease(T*2.85);
  for(int j=0;j<3;j++){
    float u=sat(T*1.26-j*.07);
    noFill();stroke(C,255*(1-u));strokeWeight(4*(1-u));
    ellipse(x+8*j,0,12+15*u,106*ease(2.6*u));
  }
  hit(x-6,0,HALF_PI,45*sat(1.38-2.3*T),.5,10,C);
  scatter(x,0,T,27,.81);`
  ],
  [
    "アッパー",
    "#FFBB45",
    15,
    "下から突き上げる打点",
    `// 先行する打点と弧状の圧力線
  float h=param("突き上げ",74,36,78);
  float q=ease(T*2.2),y=31-h*q;
  for(int j=-3;j<=3;j++){
    noFill();stroke(C,195*(1-T));strokeWeight(2+.46*j);
    bezier(-36+j*4,49,16+j*9,50,26+j*6,20,2+j*4,y);
  }
  hit(2,y,-HALF_PI,28*sat(1.36-1.65*T),1.13,9,C);
  scatter(1,y,T,20,0);`
  ],
  [
    "叩きつけ",
    "#F8813A",
    16,
    "地面に響く重い一撃",
    `// 落下軌跡を止めて横向きに圧力を逃がす
  int count=int(param("飛び石",22,6,38));
  float v=sat(T*4.6);
  float y=-35+62*v*v;
  for(int j=-3;j<=3;j++){
    stroke(C,223*sat(1.47-3*T));strokeWeight(2.5);
    line(j*5,max(-52,y-56),j*2,y);
  }
  hit(0,y,0,(19+34*v)*sat(1.58-2*T),.53,13,C);
  float u=sat((T-.21)*1.32);
  noFill();stroke(#FFEDBC,231*(1-u));strokeWeight(2);ellipse(0,31,116*ease(2*u),26*ease(2*u));
  for(int k=0;k<count;k++){
    float x=random(-57,57)*ease(u),z=31-random(12,65)*4*u*(1-u);
    float r=random(2,6)*sin(PI*u);
    noStroke();fill(lerpColor(#AD5444,C,random(1)));triangle(x-r,z,x+r,z+r,x+r*.55,z-r);
    dotLight(x,z,sin(PI*u));
  }`
  ],
  [
    "連打",
    "#FF7264",
    19,
    "高速で移る打点",
    `// 打点ごとに独立した収縮と飛沫
  int n=int(param("ヒット数",7,3,10));
  for(int j=0;j<n;j++){
    float q=(T-j*.69/n)/.36;
    float x=32*cos(4.3*j+1),y=31*sin(2.29*j);
    if(q<0 || q>1)continue;
    hit(x,y,j*.84,28*sat(1-q),.95,8,j%2==0?C:#FFE86F);
    scatter(x,y,q,23,0);
  }`
  ],
  [
    "骨砕き",
    "#FFDB84",
    15,
    "打点から走るひび割れ",
    `// 打ち込んだ場所から亀裂が三段に分岐する
  int n=int(param("亀裂の数",9,5,14));
  for(int k=0;k<n;k++){
    float a=TAU*k/n+random(-.25,.25);
    push();rotate(a);
    float len=random(34,54)*ease(T*3);
    float ox=0,oy=0;
    for(int j=1;j<=7;j++){
      float x=len*j/7,y=random(-6,6);
      stroke(C);strokeWeight((8-j)*.58);line(ox,oy,x,y);
      stroke(#26172A);strokeWeight((8-j)*.33);line(ox,oy,x,y);
      if(j==4){
        stroke(C,184);strokeWeight(1.13);line(x,y,x+3,y+12);line(x+3,y+12,x+11,y+15);
      }
      ox=x;oy=y;
    }
    pop();dotLight(len*cos(a),len*sin(a),.68);
  }
  hit(0,0,T,35*sat(1.3-2.49*T),1,10,C);`
  ],
  [
    "受け止め",
    "#5FDBFF",
    15,
    "盾で弾き返す衝撃",
    `// 多角形の防御面で火花が逆方向へ折れ返る
  int sides=int(param("盾の辺",6,4,9));
  for(int j=0;j<3;j++){
    push();translate(14+j*5,0);scale(.51,1);
    stroke(C,235-60*j);strokeWeight(2.55);
    fill(C,29);beginShape();
    for(int k=0;k<sides;k++){
      float a=TWO_PI*k/sides+.13*sin(22*T);
      vertex(44*cos(a),44*sin(a));
    }
    endShape(CLOSE);pop();
  }
  float x=-38+31*ease(T*6);
  hit(x,0,HALF_PI,36*sat(1.45-2.4*T),.69,10,#FFF39A);
  scatter(-6,0,T,33,-.57);`
  ],
  [
    "急所打ち",
    "#FD3462",
    12,
    "一点に収束する強打",
    `// 遠くから集中線を集めて四方へ反射
  int count=int(param("集中線",29,12,50));
  for(int j=0;j<count;j++){
    push();rotate(TAU*(j+random(-.3,.3))/count);
    float a=12+38*abs(T-.24),b=random(44,59);
    noStroke();fill(C,172*(1-T));
    triangle(a,0,b,-random(1,3),b,random(1,3));pop();
  }
  hit(0,0,.4,36*sat(1.45-2.62*T),1,9,C);
  push();rotate(-.63);flare(0,0,26*sat(1-abs(T-.26)*3.4));pop();
  scatter(0,0,T-.2,49,0);`
  ],
  [
    "挟撃",
    "#FFA139",
    14,
    "左右から同時に衝突",
    `// 両側から押しつぶし、上下へ衝撃を逃がす
  float d=param("突進距離",46,25,49)*sq(1-sat(T*3.6));
  for(int side=-1;side<=1;side+=2){
    push();scale(side,1);
    for(int j=-3;j<=3;j++){
      stroke(C,165);strokeWeight(2.1);
      line(54,7*j,6+d,j*2.2);
    }
    hit(6+d,0,HALF_PI,16+17*sat(1-d/13),.6,7,C);
    pop();
  }
  hit(0,0,HALF_PI,55*sat(1-abs(T-.31)*3.1),.33,8,#FFE196);
  scatter(0,0,T-.22,44,0);`
  ],
  [
    "震脚",
    "#E3A16C",
    19,
    "重い踏み込みと三重の震動",
    `// 接地点を中心に三重の波と土埃が広がる
  float scaleWave=param("波の幅",112,60,116);
  for(int i=0;i<3;i++){
    float q=sat(T*1.36-.134*i);
    stroke(lerpColor(C,#FFFFFF,.3*i),250*(1-q));noFill();strokeWeight(3.2*(1-q));
    ellipse(0,13,scaleWave*ease(q),63*ease(q));
  }
  for(int k=0;k<28;k++){
    float a=TAU*k/28,q=sat(T*random(1.01,1.68));
    float x=47*cos(a)*ease(q),y=13+21*sin(a)*ease(q)-31*sin(q*PI);
    noStroke();fill(C,113*(1-q));circle(x,y,random(5,19)*sin(PI*q));
    dotLight(x,y,.78*sin(PI*q));
  }
  hit(0,13,0,31*sat(1-1.6*T),.68,13,C);`
  ]
];
var impact = { helpers: helpers4, presets: presets5, fps: 60, symbol: "菱形" };

// node-effects.js
var common3 = `float T=0, U=1;
color C=#FFFFFF;
float sat(float x){return constrain(x,0,1);}
float ease(float x){return 1-sq(1-sat(x));}
void dotLight(float x,float y,float s){
  if(s>.01)outPoint("光点",x*U,y*U,s*U);
}
void flare(float x,float y,float r){
  if(r<=.1)return;
  push();translate(x,y);noStroke();blendMode(ADD);
  for(int j=6;j>0;j--){
    fill(C,21);circle(0,0,j*r*.5);
  }
  fill(C,200);circle(0,0,r);
  glow(C,4);fill(255);
  quad(-r*1.82,0,0,-r*.16,r*1.82,0,0,r*.16);
  quad(0,-r*1.32,-r*.18,0,0,r*1.32,r*.18,0);
  pop();
}
`;
function build(graphOf2, group, [name, accent, pose, hint, body]) {
  const code = common3 + group.helpers + `
void draw(){
  clear();randomSeed(seed);
  T=progress;
  U=min(width,height)/128*param("規模",100,25,130)/100;
  C=picker("主色",${accent});
  translate(width/2,height/2);scale(U);
  noFill();noStroke();blendMode(BLEND);strokeWeight(1);
  ${body}
  outColor("光の色",lerpColor(C,#FFFFFF,.57));
  outNumber("残光",sat((1-T)*3.7));
}`;
  const graph = graphOf2(
    name,
    [
      ["script", 0, 20, {}, code],
      ["paint", 259, 155, { 形: group.symbol || "星", 直径: 4.5, 発光: 4 }],
      ["blend", 511, 0],
      ["move", 777, 18],
      ["output", 1039, 38]
    ],
    [
      [1, "光点", 2, "点群"],
      [1, "光の色", 2, "色"],
      [1, "画像", 3, "背景"],
      [2, "画像", 3, "前景"],
      [3, "画像", 4, "画像"],
      [1, "残光", 4, "不透明度"],
      [4, "画像", 5, "画像"]
    ],
    48
  );
  graph.fps = group.fps || 30;
  return graph;
}
var effectPoses = { ...plumePoses };
for (const set of [lightning2, frost, slash, impact]) {
  for (const [name, , pose, hint] of set.presets) effectPoses[name] = [pose, hint];
}
function makeEffects(graphOf2) {
  const plumes = new Map(plumeGraphs(graphOf2).map((g) => [g.name, g]));
  function take(name) {
    const g = plumes.get(name);
    if (!g) throw Error(name);
    plumes.delete(name);
    return g;
  }
  const extra = (set) => set.presets.map((preset) => build(graphOf2, set, preset));
  const groups = {
    explosions: [
      "火球炸裂",
      "破片爆発",
      "地表爆発",
      "連鎖爆破",
      "きのこ雲",
      "二段爆発",
      "横向き爆発",
      "爆炎の殻",
      "空中炸裂",
      "油槽爆発"
    ].map(take),
    lightning: [take("雷電炸裂"), ...extra(lightning2)],
    frost: [take("氷晶破砕"), ...extra(frost)],
    slash: extra(slash),
    impact: extra(impact)
  };
  return { groups, other: [...plumes.values()] };
}

// sketch-language.js
var types = new Set(
  "void float double int boolean color String char long let const var function".split(" ")
);
function tokenize(source) {
  const tokens = [];
  const pattern = /\s+|\/\/[^\n]*|\/\*[\s\S]*?\*\/|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'|#[\da-fA-F]{6}\b|(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?[fF]?|[\p{L}_$][\p{L}\p{N}_$]*|==|!=|<=|>=|\+\+|--|\+=|-=|\*=|\/=|%=|&&|\|\||./guy;
  let line = 1;
  for (const [value] of source.matchAll(pattern)) {
    if (!/^\s|^\/\/|^\/\*/.test(value)) tokens.push({ value, line });
    line += value.split("\n").length - 1;
  }
  tokens.push({ value: "", line });
  return tokens;
}

// motion.js
function makeCanvas(w, h) {
  if (typeof document === "undefined") return new OffscreenCanvas(w, h);
  const c = document.createElement("canvas");
  c.width = w;
  c.height = h;
  return c;
}

// spells.js
var { sin, cos, PI, sqrt, floor, abs, max, min, pow } = Math;
var tau = 2 * PI;
var clamp = (x) => max(0, min(1, x));
var phase = (t, a, b) => clamp((t - a) / (b - a));
var ease = (x) => 1 - (1 - clamp(x)) ** 3;
var env = (t, a, b, c, d) => phase(t, a, b) * (1 - phase(t, c, d));
var mix = (a, b, t) => a + (b - a) * t;
var white = "#fffef1";
function rnd(i, j = 0) {
  let x = Math.imul(i + 983, 374761393) ^ Math.imul(j + 89, 668265263);
  x = Math.imul(x ^ x >>> 13, 1274126177);
  return ((x ^ x >>> 16) >>> 0) / 4294967296;
}
function local(g, x, y, angle, alpha, fn) {
  if (alpha <= 0) return;
  g.save();
  g.globalAlpha *= clamp(alpha);
  g.translate(x, y);
  g.rotate(angle);
  fn();
  g.restore();
}
function path(g, points2, color2, width = 0, alpha = 1) {
  if (!points2.length || alpha <= 0) return;
  const a = g.globalAlpha;
  g.globalAlpha *= clamp(alpha);
  g.beginPath();
  g.moveTo(...points2[0]);
  for (let i = 1; i < points2.length; i++) g.lineTo(...points2[i]);
  if (width) {
    g.strokeStyle = color2;
    g.lineWidth = width;
    g.stroke();
  } else {
    g.fillStyle = color2;
    g.fill();
  }
  g.globalAlpha = a;
}
function orb(g, x, y, r, color2, alpha = 1, ry = r) {
  if (r <= 0 || ry <= 0 || alpha <= 0) return;
  const a = g.globalAlpha;
  g.globalAlpha *= clamp(alpha);
  g.fillStyle = color2;
  g.beginPath();
  g.ellipse(x, y, r, ry, 0, 0, tau);
  g.fill();
  g.globalAlpha = a;
}
function halo(g, x, y, r, color2, amount = 1, ry = r) {
  if (r <= 0 || ry <= 0 || amount <= 0) return;
  local(g, x, y, 0, amount, () => {
    g.scale(1, ry / r);
    const c = g.createRadialGradient(0, 0, 0, 0, 0, r);
    c.addColorStop(0, color2);
    c.addColorStop(0.35, color2 + "92");
    c.addColorStop(1, color2 + "00");
    g.fillStyle = c;
    g.fillRect(-r, -r, 2 * r, 2 * r);
  });
}
function ring2(g, x, y, r, ry, color2, width = 1, alpha = 1, from = 0, to = tau) {
  if (r <= 0 || ry <= 0 || alpha <= 0 || width <= 0) return;
  const a = g.globalAlpha;
  g.globalAlpha *= clamp(alpha);
  g.strokeStyle = color2;
  g.lineWidth = width;
  g.beginPath();
  g.ellipse(x, y, r, ry, 0, from, to);
  g.stroke();
  g.globalAlpha = a;
}
function star(g, x, y, r, color2, angle = 0, alpha = 1) {
  if (r <= 0.3) return;
  local(g, x, y, angle, alpha, () => {
    halo(g, 0, 0, r * 1.2, color2, 0.66);
    for (const [s, c] of [
      [1, color2],
      [0.72, white]
    ]) {
      path(
        g,
        [
          [0, -r * s],
          [r * 0.16 * s, -r * 0.15 * s],
          [r * 0.8 * s, 0],
          [r * 0.16 * s, r * 0.15 * s],
          [0, r * s],
          [-r * 0.16 * s, r * 0.15 * s],
          [-r * 0.8 * s, 0],
          [-r * 0.16 * s, -r * 0.15 * s]
        ],
        c
      );
    }
  });
}
function facet(g, x, y, w, h, a, c, d, opacity = 1) {
  local(g, x, y, a, opacity, () => {
    path(
      g,
      [
        [0, -h],
        [w, 0],
        [0, h],
        [-w, 0]
      ],
      c
    );
    path(
      g,
      [
        [0, -h],
        [w, 0],
        [0, h]
      ],
      d
    );
    path(
      g,
      [
        [0, -h],
        [-w, 0],
        [0, h * 0.12]
      ],
      white,
      0,
      0.75
    );
  });
}
function burst(g, x, y, u, r, count2, colors, gravity2 = 0, flat = 1) {
  if (u <= 0 || u >= 1) return;
  for (let i = 0; i < count2; i++) {
    const a = rnd(i, 4) * tau, d = (0.32 + 0.68 * rnd(i)) * r, life = clamp(u / (0.56 + 0.44 * rnd(i, 2)));
    const at = (t) => [
      x + d * cos(a) * (1 - (1 - t) ** 2),
      y + flat * d * sin(a) * (1 - (1 - t) ** 2) + gravity2 * t * t
    ];
    const [xx, yy] = at(life), c = colors[i % colors.length];
    path(
      g,
      [at(max(0, life - 0.025 - rnd(i, 6) * 0.12)), [xx, yy]],
      c,
      0.6 + 1.6 * rnd(i, 1),
      1 - life ** 2
    );
    if (i % 4 === 0) star(g, xx, yy, 4 * (1 - life), c, a);
  }
}
function streak(g, x, y, a, len, w, pal, amount = 1) {
  local(g, x, y, a, amount, () => {
    for (let i = 0; i < pal.length; i++) {
      let r = w * pow(0.48, i);
      path(
        g,
        [
          [-len, 0],
          [-0.2 * len, -r],
          [len, 0],
          [0.15 * len, r]
        ],
        pal[i]
      );
    }
  });
}
function prop(g, atlas, id, x, y, size, angle, alpha) {
  local(g, x, y, angle, alpha, () => {
    g.imageSmoothingEnabled = true;
    g.imageSmoothingQuality = "high";
    g.drawImage(atlas, id % 2 * 192, floor(id / 2) * 192, 192, 192, -size / 2, -size / 2, size, size);
  });
}
var blue = ["#284cff", "#179bff", "#63edff", white];
var gold = ["#ff5611", "#ffa125", "#ffe85a", white];
var violet = ["#6121eb", "#ae55ff", "#ff9afd", white];
var mint = ["#09ac83", "#46ffc5", "#c7ff79", white];
function crescent([back, g, dust2], t) {
  const u = phase(t, 0.04, 0.74), a = env(t, 0, 0.16, 0.52, 0.81);
  const start = -2.85 + 4.85 * phase(u, 0.35, 1) ** 1.55, end = -2.85 + 4.85 * ease(u * 1.54);
  local(g, -3, 3, -0.69, a, () => {
    for (let j = 0; j < 4; j++) {
      const outer = [], inner = [];
      for (let k = 0; k <= 55; k++) {
        const f = k / 55, b = mix(start, end, f), w = sin(f * PI) ** 0.75 * (1 + 0.32 * f);
        const point = (r) => [cos(b) * r, sin(b) * r * 0.63];
        outer.push(point(51 + (j === 0 ? 4 : 0) * w));
        inner.push(point(51 - [22, 16, 10, 4][j] * w));
      }
      path(g, outer.concat(inner.reverse()), blue[j]);
    }
    for (let j = 0; j < 3; j++)
      ring2(
        g,
        0,
        0,
        56 - j * 10,
        35 - j * 6,
        blue[2],
        1 - j * 0.22,
        0.86,
        start + j * 0.23,
        max(start + j * 0.23, end - 0.3 * j)
      );
    star(g, 51 * cos(end), 32 * sin(end), 13, "#33cfff", end);
  });
  halo(back, 0, 0, 54, "#0877ff", a * 0.55);
  const hit2 = env(t, 0.17, 0.24, 0.29, 0.56);
  streak(dust2, 1, 1, -0.66, 62, 4, blue, hit2);
  star(dust2, 1, 1, 23 * hit2, "#87faff", 0.28);
  burst(dust2, 2, 2, phase(t, 0.2, 0.93), 60, 33, blue, 8, 0.85);
}
function cross([b, g, d], t) {
  const red = ["#970538", "#ff185c", "#ff9f51", white];
  for (let j = 0; j < 2; j++) {
    const u = phase(t, 0.03 + j * 0.21, 0.62 + j * 0.21), a2 = env(u, 0, 0.2, 0.39, 1);
    local(g, 0, 0, j ? 0.77 : -0.77, a2, () => {
      const x = -64 + 128 * ease(u * 2.6);
      for (let k = 0; k < 13; k++) {
        const y = (rnd(k, j) - 0.5) * 25;
        path(
          g,
          [
            [x - 110 * rnd(k, 5), y],
            [x, y * 0.32]
          ],
          red[k % 3],
          rnd(k, 7) * 2,
          0.7
        );
      }
      streak(g, min(0, x), 0, 0, min(68, x + 64), 10 * (1 - u * u), red);
      star(g, x, 0, 13, "#ff3341", 0.5);
    });
  }
  const a = env(t, 0.23, 0.31, 0.39, 0.8);
  halo(b, 0, 0, 52, "#ec002d", a);
  for (let i = 0; i < 11; i++) streak(d, 0, 0, i * 2.4, 36 * rnd(i) * a, 2 * a, red);
  ring2(b, 0, 0, 50 * ease(phase(t, 0.31, 0.72)), 44 * ease(phase(t, 0.31, 0.72)), "#ff435a", 2 * a, a);
  star(d, 0, 0, 26 * a, "#ffce89", 0.12);
  burst(d, 0, 0, phase(t, 0.29, 0.96), 61, 53, red, 15);
}
function lightning3([b, g, d], t, i) {
  const u = phase(t, 0.09, 0.27), a = env(t, 0.04, 0.2, 0.39, 0.76);
  const flicker = i === 8 || i === 12 ? 0.52 : 1;
  const seed = floor(i / 3);
  const pts = [[8, -57]];
  for (let k = 1; k < 10; k++)
    pts.push([sin(k * 2.1 + seed) * 7 + (rnd(k, seed + 18) - 0.5) * 25, -57 + k * 9.2]);
  pts.push([0, 35]);
  const drawBolt = (list2, w) => {
    for (const [sz, c, opacity] of [
      [9, "#6035ff", 0.36],
      [4.8, "#996bff", 0.9],
      [2.45, "#ffed67", 1],
      [1.15, white, 1]
    ])
      path(g, list2, c, w * sz, opacity * a * flicker);
  };
  for (let k = 1; k < 10 * u; k += 2) {
    const branch = [pts[k]], dir = k % 4 === 1 ? 1 : -1;
    for (let n = 1; n < 6; n++)
      branch.push([pts[k][0] + dir * (n * 6 + rnd(n, k) * 9), pts[k][1] + n * 5 + rnd(n, seed) * 10]);
    drawBolt(branch, 0.38);
  }
  drawBolt(pts.slice(0, 1 + Math.ceil(10 * u)), 1.35);
  halo(b, 0, -9, 34, "#6422ff", a, 56);
  halo(b, 0, 33, 46, "#ffc33b", a, 13);
  const h = env(t, 0.22, 0.27, 0.37, 0.73);
  star(d, 0, 34, h * 27, "#ffd400", 0.02);
  streak(d, 0, 35, 0, 53, 6, gold, h);
  const r = ease(phase(t, 0.22, 0.89)) * 53;
  ring2(b, 0, 35, r, r * 0.22, "#fbb7ff", 2 * (1 - t), h);
  burst(d, 0, 32, phase(t, 0.21, 0.96), 61, 45, gold, 8, 0.6);
}
function ice2([b, g, d], t) {
  const f = env(t, 0.07, 0.21, 0.62, 0.86);
  halo(b, 0, 23, 53, "#008fff", f, 22);
  for (let i = 0; i < 4; i++) ring2(b, 0, 36, 45 - i * 5, 13 - i * 1.5, blue[i], 1, f);
  const pillars = [
    [-27, -0.5, 43, 8],
    [28, 0.46, 48, 10],
    [-16, -0.24, 65, 11],
    [14, 0.3, 69, 10],
    [0, 0, 88, 14]
  ];
  pillars.forEach(([x, angle, h, w], j) => {
    const k = ease(phase(t, 0.04 + j * 0.05, 0.31 + j * 0.05)), s = phase(t, 0.56 + j * 0.02, 0.8 + j * 0.02);
    local(g, x, 36, angle, 1 - s, () => {
      const len = h * k * (1 - 0.3 * s);
      if (len <= 2) return;
      g.scale(k, k);
      const peak = [0, -len], l = [-w, -len * 0.72], r = [w, -len * 0.66], m = [w * 0.28, -len * 0.54], foot = [0, 3];
      path(g, [l, peak, r, [w * 0.75, -2], foot, [-w * 0.6, -2]], "#2aa6fb");
      path(g, [l, m, foot, [-w * 0.6, -2]], "#2960d9");
      path(g, [m, peak, r, [w * 0.75, -2], foot], "#5edfff");
      path(g, [peak, l, m], "#c0fcff");
      path(g, [r, m, peak], white);
      path(g, [m, [w * 0.75, -2], foot], "#2396ff");
      path(g, [l, peak, r, [w * 0.75, -2]], white, 1.2);
      path(g, [l, m, foot], "#bbfaff", 1);
      if (t > 0.48)
        path(g, [l, [4, -len * 0.48], [-4, -len * 0.35], [w * 0.72, -len * 0.26]], white, 1.2);
      star(g, 0, -len, 4 + 3 * sin(j + 25 * t), "#c4fcff");
    });
  });
  const u = phase(t, 0.54, 0.98);
  for (let i = 0; i < 49; i++) {
    const x = (rnd(i) - 0.5) * (42 + 69 * ease(u)), y = 22 - rnd(i, 2) * 56 - 36 * u + 57 * u * u;
    if (i < 20 && t < 0.6) star(d, x, y, 5 * rnd(i, 7) * f, "#7effff", 0.2 + t);
    if (u > 0)
      facet(
        d,
        x,
        y,
        (1 + 3 * rnd(i)) * (1 - u),
        8 * (1 - u),
        u * 8 + i,
        "#98faff",
        "#3661e5",
        1 - u * u
      );
  }
}
function noise(x, y) {
  const i = floor(x), j = floor(y), a = x - i, b = y - j;
  return mix(mix(rnd(i, j), rnd(i + 1, j), a), mix(rnd(i, j + 1), rnd(i + 1, j + 1), a), b);
}
function fire([b, g, d], t) {
  const a = env(t, 0, 0.17, 0.5, 0.98), height = 86 * ease(phase(t, 0, 0.47)), y0 = 44 - 52 * phase(t, 0.65, 1);
  halo(b, 0, -1, 52, "#ff3406", a * 0.7, 58);
  const pal = ["#ba183b", "#ff3810", "#ff7210", "#ffb41b", "#fff65f", "#fffcd9"];
  const pixels = g.createImageData(128, 128);
  const colors = pal.map((c) => parseInt(c.slice(1), 16));
  for (let y = 0; y < 128; y++)
    for (let x = 0; x < 128; x++) {
      const z = (y0 + 64 - y) / max(1, height), r = x - 64;
      if (z < -0.08 || z > 1.2) continue;
      const nx = (r + sin(z * 10 - t * 20) * z * 11) / 10, ny = z * 4 - t * 8;
      const heat = 1.3 - z * 0.78 - abs(nx) * (0.35 + 0.08 * z) - pow(abs(r) / 39, 4) * 0.75 + (noise(nx * 0.72, ny) - 0.5) * 1.09 + (noise(nx * 2, ny * 2) - 0.5) * 0.42 + (noise(nx * 4, ny * 5) - 0.5) * 0.22;
      if (heat < 0.08) continue;
      const offset = (x + y * 128) * 4, c = colors[min(5, floor(heat * 5.3))];
      pixels.data[offset] = c >> 16;
      pixels.data[offset + 1] = c >> 8 & 255;
      pixels.data[offset + 2] = c & 255;
      pixels.data[offset + 3] = 255 * a * clamp((1.2 - z) * 6) * clamp((z + 0.08 - abs(r) * 3e-3) * 12) * clamp(heat * 5);
    }
  g.putImageData(pixels, 0, 0);
  halo(d, 0, y0 - 3, 46, "#ff9a16", a, 10);
  for (let i = 0; i < 63; i++) {
    const u = (t * 1.58 + rnd(i)) % 1, x = sin(i * 7 + u * 3) * (0.3 + rnd(i, 2)) * (18 + u * 25);
    streak(
      d,
      x,
      42 - 99 * u,
      -1.5 + 0.25 * sin(i),
      rnd(i) * 5 + 1,
      rnd(i, 3) * 1.4 + 0.55,
      gold,
      a * sin(u * PI)
    );
  }
}
function water([b, g, d], t) {
  const u = phase(t, 0.06, 0.89), v = sin(PI * u) ** 0.8, f = env(t, 0, 0.12, 0.71, 0.99);
  for (let i = 0; i < 4; i++) {
    const r = phase(t, i * 0.1, 0.81 + i * 0.06) * 56;
    ring2(b, 0, 27, r, r * 0.32, blue[i], 1.5, f * (1 - r / 58));
  }
  halo(b, 0, 18, 54, "#028dff", f, 33);
  for (let j = 0; j < 2; j++) {
    const edge = [], bottom = [];
    for (let k = 0; k <= 70; k++) {
      const a = PI * (j + k / 70), r = 14 + 34 * ease(u);
      const h = (25 + 22 * pow(0.5 + 0.5 * cos(7 * a + 0.8), 4) + sin(3 * a) * 7) * v;
      edge.push([cos(a) * r, 25 + sin(a) * r * 0.29 - h]);
      bottom.push([cos(a) * r * 0.71, 28 + sin(a) * r * 0.21]);
    }
    path(g, edge.concat(bottom.reverse()), j ? "#156ada" : "#2fcfff", 0, f * 0.85);
    path(g, edge, "#0dafff", 6, f);
    path(g, edge, "#77faff", 3.1, f);
    path(g, edge, white, 1, f);
    for (let k = 1; k < 69; k += 4) path(g, [edge[k], bottom[70 - k]], "#a2faff", 1, 0.48 * f);
  }
  for (let i = 0; i < 43; i++) {
    const w = phase(t, 0.04 + rnd(i, 9) * 0.25, 0.78 + rnd(i, 11) * 0.21);
    const x = (rnd(i) - 0.5) * (26 + 86 * ease(w)), y = 26 - (28 + 54 * rnd(i, 8)) * 4 * w * (1 - w);
    const r = (1.1 + 2.7 * rnd(i, 1)) * sin(w * PI);
    local(d, x, y, -0.1 + x * 0.02, 1, () => {
      orb(d, 0, 0, r, "#1182ff", 1, r * 1.5);
      orb(d, 0, -r * 0.3, 0.73 * r, "#54f3ff", 1, r);
      orb(d, -0.15 * r, -r * 0.7, r * 0.48, white);
    });
  }
}
function wind([b, g, d], t) {
  const f = env(t, 0, 0.23, 0.68, 0.985);
  halo(b, 0, -4, 42, "#18b893", f * 0.54, 54);
  for (let j = 0; j < 10; j++) {
    const edge = [], lower = [];
    for (let k = 0; k <= 42; k++) {
      const n = k / 42, v = (j + n * 1.45) / 11.5, ang = 18 * t + v * 23 + j * 0.38;
      const r = (8 + 42 * v) * (0.55 + 0.45 * f), x = sin(7 * v - 8 * t) * 7 + r * cos(ang), y = 42 - 82 * v + sin(ang) * r * 0.31;
      edge.push([x, y]);
      lower.push([x, y + (3 + j * 0.42) * sin(n * PI)]);
    }
    path(g, edge.concat(lower.reverse()), j % 2 ? "#3bdec9" : "#94fa81", 0, 0.8 * f);
    path(g, edge, j % 2 ? white : "#c1ffae", 1.3, f);
  }
  for (let i = 0; i < 36; i++) {
    const u = (rnd(i) + 1.12 * t) % 1, ang = i + u * 13, x = (18 + u * 38) * cos(ang), y = 50 - u * 92 + 8 * sin(ang);
    local(d, x, y, ang + 1, f * sin(u * PI), () => {
      const h = 2 + 4 * rnd(i, 2);
      path(
        d,
        [
          [-h, 0],
          [0, -h * 0.52],
          [h, 0],
          [0, h * 0.35]
        ],
        i % 3 ? "#7fee3b" : "#f8e85b"
      );
      path(
        d,
        [
          [-h, 0],
          [0, -h * 0.52],
          [h, 0]
        ],
        "#e3ffd1"
      );
    });
  }
}
function meteor([b, g, d, blast], t, i, assets) {
  const u = phase(t, 0, 0.5), a = env(t, 0, 0.09, 0.46, 0.54);
  const point = (p) => [-36 + 48 * p, -36 + 63 * p * p];
  const [x, y] = point(u);
  for (let k = 28; k >= 0; k--) {
    const v = k / 28, [xx, yy] = point(max(0, u - v * 0.55));
    const r2 = 18 * (1 - v * 0.86), dx = sin(k + 18 * t) * r2 * 0.6;
    halo(b, xx, yy, r2 * 1.8, "#ff3300", a * 0.52);
    orb(b, xx + dx, yy, r2, gold[floor(2.4 * (1 - v))], a * (1 - v * 0.72));
    if (k % 2 === 0) streak(d, xx + sin(k) * 23, yy + cos(k) * 17, 0.97, 7, 1.8, gold, a);
  }
  prop(g, assets.icons, 2, x, y, 47, t * 6.3, a);
  const j = i - 10;
  if (j >= 0 && j < 15) {
    local(blast, 7, 14, 0, env(t, 0.4, 0.48, 0.82, 1), () => {
      blast.imageSmoothingEnabled = false;
      blast.drawImage(assets.burst, j % 5 * 128, floor(j / 5) * 128, 128, 128, -50, -50, 100, 100);
    });
  }
  burst(d, 7, 26, phase(t, 0.46, 1), 57, 47, gold, 9, 0.71);
  const r = phase(t, 0.44, 0.82) * 55;
  ring2(d, 6, 32, r, r * 0.26, "#ffce66", 2, 1 - r / 55);
}
function seal(g, x, y, r, tilt, a, color2, alpha, points2 = 6) {
  local(g, x, y, 0, alpha, () => {
    g.scale(1, tilt);
    g.rotate(a);
    const pos = (k, m) => [cos(k) * m, sin(k) * m];
    for (const s of [1, 0.94, 0.75]) ring2(g, 0, 0, r * s, r * s, color2, 1.2);
    for (let j = 0; j < points2 * 4; j++) {
      local(g, ...pos(j * PI / (points2 * 2), r * 0.845), j * PI / (points2 * 2), 1, () => {
        if (j % 2)
          path(
            g,
            [
              [-2, -2],
              [2, 0],
              [-2, 2]
            ],
            color2,
            1.2
          );
        else {
          path(
            g,
            [
              [-3, 0],
              [3, 0]
            ],
            white,
            1.6
          );
          path(
            g,
            [
              [0, -2],
              [0, 2]
            ],
            color2,
            1
          );
        }
      });
    }
    for (let n = 0; n < points2; n++) {
      const angle = tau * n / points2;
      path(g, [pos(angle, 0.73 * r), pos(angle + tau * 2 / points2, 0.73 * r)], color2, 1.15);
      orb(g, ...pos(angle, 0.74 * r), 1.9, white);
    }
  });
}
function heal([b, g, d], t) {
  const f = env(t, 0, 0.22, 0.67, 1);
  seal(b, 0, 33, 43, 0.31, 2 * t, "#6fffaa", f);
  halo(b, 0, 8, 35, "#00e77d", f, 49);
  for (let j = 0; j < 14; j++) {
    const x = cos(j * 2.3) * 31, h = (20 + 67 * rnd(j)) * f;
    streak(b, x, 33 - h / 2, PI / 2, h / 2, 1.4, mint, f * (0.5 + 0.5 * sin(j + t * 10)));
  }
  for (let k = 0; k < 2; k++) {
    const edge = [], inside = [];
    for (let i = 0; i <= 60; i++) {
      const s = i / 60, y = 35 - 79 * s, q = k * PI + s * 6 + 8 * t, r = 31 + 6 * sin(4 * s);
      edge.push([r * sin(q), y + cos(q) * 6]);
      inside.push([(r - 4) * sin(q), y + cos(q) * 6 + 4 * sin(s * PI)]);
    }
    path(g, edge.concat(inside.reverse()), k ? "#4fffc8" : "#a4fa40", 0, 0.75 * f);
    path(g, edge, "#ddffbe", 1.2, f);
  }
  for (let i = 0; i < 19; i++) {
    const u = (t * 1.2 + rnd(i, 3)) % 1, x = 42 * sin(7 * i + u * 0.9), y = 40 - 87 * u;
    star(d, x, y, 6 * sin(u * PI) * f, "#d0ff65", 0.12);
  }
  for (let i = 0; i < 5; i++) {
    const u = phase(t, 0.04 + i * 0.087, 0.72 + i * 0.067), x = [0, 23, -24, 11, -10][i], y = 27 - 64 * u;
    local(d, x, y, 0, sin(PI * u), () => {
      const r = (i ? 6.2 : 12) * sin(PI * u) ** 0.48;
      halo(d, 0, 0, r * 2.4, "#26ef8a");
      for (const [w, c] of [
        [r + 1.3, "#07d471"],
        [r, "#a6ff99"],
        [r * 0.78, white]
      ]) {
        d.fillStyle = c;
        d.fillRect(-w / 3, -w, 2 * w / 3, w * 2);
        d.fillRect(-w, -w / 3, w * 2, w * 2 / 3);
      }
    });
  }
}
function shield([b, g, d], t) {
  const f = env(t, 0, 0.23, 0.74, 1), r = (0.32 + 0.68 * ease(t * 4)) * 46;
  halo(b, 0, 1, 60, "#0879fe", 0.66 * f);
  orb(b, 0, 0, r, "#153586", 0.4 * f);
  const strike = phase(t, 0.33, 0.88);
  for (let y = -3; y <= 3; y++)
    for (let x = -3; x <= 3; x++) {
      const xx = x * 16 + y % 2 * 8, yy = y * 13.87, h = Math.hypot(xx, yy);
      if (h > 52) continue;
      const verts = [];
      for (let n = 0; n <= 6; n++) {
        const a2 = tau * n / 6 + PI / 6, x0 = xx + cos(a2) * 9.25, y0 = yy + sin(a2) * 9.25;
        const dist = Math.max(1e-4, Math.hypot(x0, y0));
        const scale = r * sin(dist / 42) / dist;
        verts.push([x0 * scale, y0 * scale]);
      }
      const wave = clamp(1 - abs(Math.hypot(xx + 16, yy + 14) - strike * 90) / 16);
      const m = env(t, h / 400, 0.13 + h / 400, 0.72 + h / 370, 0.86 + h / 400);
      path(g, verts, wave > 0.45 ? "#adffff" : "#267aff", 0, m * (0.17 + wave * 0.68));
      path(g, verts, "#4feaff", 1 + 1.5 * wave, m * 0.84);
    }
  for (const [s, color2, w] of [
    [1.02, "#416bff", 3],
    [1, "#a0fbff", 2],
    [0.95, "#46dcff", 1]
  ]) {
    ring2(g, 0, 0, r * s, r * s, color2, w, f);
  }
  ring2(d, 0, 0, r - 3, r - 3, white, 2.2, f, 3.54 + t, 4.42 + t);
  const a = env(t, 0.25, 0.36, 0.4, 0.62);
  streak(d, -32, -32, 0.79, 34, 5, blue, a);
  star(d, -15, -13, 22 * a, "#aaeaff", 0.3);
  burst(d, -15, -13, phase(t, 0.34, 0.85), 42, 25, blue, 5);
}
function poison([b, g, d], t, i, assets) {
  const f = env(t, 0, 0.2, 0.64, 1);
  for (let k = 0; k < 26; k++) {
    const u2 = (rnd(k) + t * 0.87) % 1, x = sin(u2 * 6 + k * 13) * (12 + 29 * rnd(k, 2)), y2 = 32 - 67 * u2;
    const r = (9 + 11 * rnd(k, 3)) * sin(u2 * PI);
    halo(b, x, y2, r * 1.6, k % 2 ? "#aa25ff" : "#52078d", f * 0.85);
  }
  const u = phase(t, 0.08, 0.85);
  const y = 26 - 38 * ease(u * 2.3) + 4 * sin(t * 10);
  prop(
    g,
    assets.icons,
    1,
    0,
    y,
    71 * (0.5 + 0.5 * ease(u * 3)),
    0.06 * sin(8 * t),
    env(t, 0.06, 0.26, 0.64, 0.87)
  );
  for (let k = 0; k < 21; k++) {
    const s = (t * 1.36 + rnd(k, 9)) % 1, x = (k % 2 ? 1 : -1) * (23 + 23 * rnd(k) + sin(k * 16 + s * 3) * 6), yy = 43 - 91 * s;
    const r = (2 + 6 * rnd(k, 11)) * sin(s * PI) ** 0.4;
    const c = k % 3 ? "#b160ff" : "#9dff38";
    orb(d, x, yy, r, c, 0.24 * f);
    ring2(d, x, yy, r, r, c, 1.1, f);
    orb(d, x - r * 0.32, yy - r * 0.42, r * 0.22, white, f);
  }
  ring2(b, 0, 33, 35, 8, "#73fa3e", 1.2, f);
  for (let k = 0; k < 9; k++)
    orb(d, cos(k * 7) * 28, 32 + sin(k) * 5, (1 + sin(k + t * 20)) * 2, "#b4ff44", f);
}
function rebirth([b, g, d], t, i, assets) {
  const a = env(t, 0.03, 0.22, 0.68, 1), h = phase(t, 0.36, 0.9);
  halo(b, 0, 14, 39, "#ffbf2a", a, 52);
  for (let j = 0; j < 17; j++) {
    const x2 = (rnd(j, 5) - 0.5) * 85, y2 = 28 - (20 + 54 * rnd(j, 4)) * h;
    streak(b, x2, y2, PI / 2, 30 * a, rnd(j) * 3, gold, a * 0.74);
  }
  for (let k = 0; k < 3; k++) {
    const u = phase(t, 0.21 + k * 0.08, 0.76 + k * 0.08);
    ring2(b, 0, 37 - 21 * u, 45 * ease(u), 9 * ease(u), "#ffe78a", 1.6, sin(u * PI));
  }
  for (let j of [-1, 1]) {
    for (let n = 0; n < 7; n++) {
      const u = phase(t, 0.31 + n * 0.021, 0.69 + n * 0.023), ang = (0.32 + 0.117 * n) * u;
      const x2 = j * (9 + (1 - n * 0.095) * 31 * ease(u)), y2 = 20 - (36 - n * 5) * ease(u) - 11 * sin(ang);
      local(g, x2, y2, 0, sin(PI * u) * 0.86, () => {
        g.scale(j, 1);
        prop(g, assets.icons, 3, 0, 0, 39 - n * 2, 0.18 * n - 0.51, 1);
      });
    }
  }
  const x = -11 * sin(7 * t), y = -44 + 79 * phase(t, 0, 0.55) - 62 * ease(phase(t, 0.56, 1));
  prop(d, assets.icons, 3, x, y, 48 + 9 * cos(6 * t), -0.5 + 0.64 * sin(11 * t), a);
  star(d, 0, 24, 27 * env(t, 0.43, 0.54, 0.59, 0.76), "#fffcb9");
  for (let k = 0; k < 28; k++) {
    const u = (rnd(k, 5) + t) % 1;
    star(
      d,
      sin(k * 21 + u * 2) * 44,
      45 - u * 95,
      (3 + rnd(k, 6) * 4) * sin(PI * u) * a,
      "#fff5a3",
      0.05
    );
  }
}
function sword([b, g, d], t, i, assets) {
  const f = env(t, 0.01, 0.15, 0.76, 0.99), descent = phase(t, 0.2, 0.42) ** 2;
  const y = -18 + 19 * descent;
  halo(b, 0, -5, 43, "#ffaf13", f, 57);
  seal(b, 0, 40, 48, 0.28, t * 2, "#ffd644", env(t, 0.23, 0.42, 0.74, 0.98));
  for (let j = 0; j < 9; j++) {
    const x = 24 * sin(j * 4), h = env(t, 0.18 + rnd(j) * 0.18, 0.47, 0.51 + rnd(j) * 0.1, 0.91);
    streak(b, x, -3, PI / 2, 53, 1.8, gold, h * 0.85);
  }
  prop(g, assets.icons, 0, 0, y, 78 + 7 * descent, 0, f);
  star(d, 0, y - 15, 9 + 3 * sin(20 * t), "#5be9ff", 0.4, f);
  const hit2 = env(t, 0.37, 0.43, 0.49, 0.74);
  star(d, 0, 37, 28 * hit2, "#ffdf33", 0.2);
  streak(d, 0, 39, 0, 57, 8, gold, hit2);
  for (let k = 0; k < 44; k++) {
    const u = phase(t, 0.39, 0.77 + 0.21 * rnd(k)), x = (rnd(k, 2) - 0.5) * 110 * ease(u), yy = 39 - 4 * u * (1 - u) * rnd(k, 9) * 80;
    streak(d, x, yy, 1.58 + x / 110, 7 * (1 - u), 1.6, gold, sin(PI * u));
  }
}
function blossom([b, g, d], t) {
  const f = env(t, 0, 0.21, 0.64, 1);
  halo(b, 0, 0, 49, "#fc4998", 0.55 * f);
  for (let k = 0; k < 3; k++)
    local(b, 0, 0, -0.56 + k * 0.24, f, () => {
      const a = k * 2 + t * 5;
      ring2(b, 0, 0, 52 - k * 4, 24 + k * 6, "#fe5f9d", 2, 0.8, a, a + PI * 1.4);
      ring2(b, 0, 0, 54 - k * 4, 26 + k * 6, "#ffd7ef", 1, 0.96, a, a + PI * 0.95);
    });
  function petal(c, x, y, r, a, color2, opacity = 1, fold = 1) {
    local(c, x, y, a, opacity, () => {
      c.scale(r * fold, r);
      path(
        c,
        [
          [0, 0],
          [-0.4, -0.45],
          [-0.37, -0.86],
          [-0.16, -1],
          [0, -0.83],
          [0.18, -1],
          [0.39, -0.8],
          [0.38, -0.48]
        ],
        color2
      );
      path(
        c,
        [
          [0, 0],
          [0.06, -0.68],
          [0.18, -1],
          [0.39, -0.8],
          [0.38, -0.48]
        ],
        "#ffcde5",
        0,
        0.9
      );
      path(
        c,
        [
          [0, 0],
          [-0.25, -0.37],
          [0, -0.68],
          [0.06, -0.34]
        ],
        "#fff6cd",
        0,
        0.82
      );
    });
  }
  const s = env(t, 0.13, 0.35, 0.52, 0.75);
  for (let i = 0; i < 5; i++) petal(g, 0, 0, (21 + 11 * s) * s, t * 2 + i * tau / 5, "#ff79ae", s);
  for (let i = 0; i < 40; i++) {
    const v = phase(t, 0.28 + 0.14 * rnd(i), 0.83 + 0.17 * rnd(i)), a = i * 2.4 + v * 2 + 3 * t;
    const dist = 52 * (1 - ease(t * 3.1)) + 14 + 37 * ease(v);
    const x = cos(a) * dist, y = sin(a) * dist * 0.84 - x * 0.28;
    const alpha = env(t, 0, 0.19, 0.75, 0.995);
    petal(i % 3 ? b : d, x, y, 5 + 9 * rnd(i, 6), a + 9 * t, "#ff5494", alpha, sin(11 * t + i));
    if (i % 3 === 0) star(d, x, y, 4 * alpha, "#fcbbf3", a);
  }
  star(d, 0, 0, 13 * s, "#fff6ba", t);
}
function gate([b, g, d], t) {
  const a = env(t, 0.01, 0.25, 0.78, 1), r = 54 * ease(phase(t, 0, 0.32)) * (1 - phase(t, 0.77, 1) ** 2);
  halo(b, 0, 0, 57, "#039cad", a * 0.51);
  orb(b, 0, 0, r * 0.72, "#052650", a * 0.81);
  seal(g, 0, 0, r, 1, t * 1.33, "#4bfffa", a);
  seal(g, 0, 0, r * 0.68, 1, -2.1 * t, "#ffc755", a, 8);
  for (let k = 0; k < 8; k++) {
    const h = t * 1.33 + k * PI / 4, x = cos(h) * r * 0.93, y = sin(h) * r * 0.93;
    facet(d, x, y, 3, 6, h + PI / 2, "#fff685", "#ff801e", a);
  }
  for (let k = 0; k < 40; k++) {
    const u = (t * 1.5 + rnd(k)) % 1, v = k * 11.74 + 4 * t + u;
    const r0 = 33 * (1 - u);
    orb(b, r0 * cos(v), r0 * sin(v), 0.7 + 0.9 * rnd(k, 9), "#a7fbff", sin(u * PI) * a);
  }
  const q = env(t, 0.13, 0.39, 0.64, 0.93);
  halo(d, 0, 0, 17 * q, "#68fff6", q, 49);
  streak(d, 0, 0, PI / 2, 58 * q, 4, blue, q);
  star(d, 0, 0, 19 * q, "#b6ffff", t * PI);
}
function voidStar([b, g, d], t) {
  const f = env(t, 0, 0.25, 0.68, 1), size = 15 * f;
  halo(b, 0, 0, 58, "#6320d9", f * 0.8);
  for (let n = 0; n < 63; n++) {
    const u = (t * 1.5 + rnd(n)) % 1, r = 55 - 43 * u, a = n * 2 + 2 * t + u ** 3 * 3;
    const pts = [];
    for (let i = 0; i < 8; i++) {
      const az = a - 0.05 * i * u, r0 = r + i * 0.5;
      pts.push([r0 * cos(az), r0 * sin(az) * 0.89]);
    }
    path(b, pts, violet[n % 4], 0.4 + 0.86 * rnd(n, 8), sin(u * PI) * f);
  }
  for (let j = 0; j < 9; j++) {
    const a = 9 * t + j * 2.4, r = size * (1 + j * 0.075);
    ring2(b, 0, 0, r, r, violet[j % 4], 1.6, f, a, a + 4.2);
  }
  halo(g, 0, 0, 30 * f, "#fa79ff", f);
  orb(g, 0, 0, size, "#080015");
  ring2(g, 0, 0, size, size, "#ffd1ff", 1.6, f);
  local(d, 0, 0, -0.38 + 0.16 * sin(6 * t), f, () => {
    for (let k = 0; k < 14; k++) {
      const r = (26 + 1.98 * k) * f, a = (t * (6 - k * 0.2) + k * 2.4) % tau;
      ring2(d, 0, 0, r, r * 0.26, violet[k % 4], 1.3, 0.8, a, a + 1.95);
      ring2(d, 0, 0, r, r * 0.26, k % 2 ? "#c055ff" : "#ff92ce", 1.5, 0.42, 0, PI);
    }
    star(d, 39 * f, 0, 9 * f, "#ff9fe0", t);
  });
  const last = env(t, 0.75, 0.86, 0.88, 1);
  streak(d, 0, 0, 0, 55 * last, 4, violet, last);
  star(d, 0, 0, 18 * last, "#ffefff", 0.15);
}
var spells = [
  ["moon", "蒼月斬", "青い残光", "三日月の刃", "斬撃の火花", crescent, 8],
  ["cross", "紅蓮十字", "衝撃波", "二連斬り", "交差の閃光", cross, 9],
  ["bolt", "天雷", "地面の反射", "枝分かれする雷", "着弾の火花", lightning3, 7],
  ["ice", "氷晶破", "氷の波紋", "氷の柱", "砕けた結晶", ice2, 13],
  ["fire", "火柱", "熱気", "炎の流れ", "火の粉", fire, 11],
  ["water", "水の王冠", "水面の波紋", "水の壁", "水滴", water, 10],
  ["wind", "木枯らし", "風の光", "つむじ風", "舞い上がる葉", wind, 9],
  ["meteor", "隕石落下", "炎の尾", "隕石", "火花と衝撃波", meteor, 9],
  ["heal", "治癒", "光の泉", "光の螺旋", "回復の光", heal, 12],
  ["guard", "魔法障壁", "防壁の光", "六角形の結界", "着弾の光", shield, 9],
  ["poison", "猛毒", "毒霧", "魔物の髑髏", "毒の泡", poison, 10],
  ["rise", "蘇生", "光の柱", "両翼", "天使の羽根", rebirth, 13],
  ["sword", "聖剣降臨", "召喚陣", "聖剣", "地面の火花", sword, 11],
  ["sakura", "桜吹雪", "花の渦", "桜の花", "散る花びら", blossom, 10],
  ["gate", "星の門", "星の渦", "二重魔法陣", "星の光", gate, 12],
  ["void", "重力崩壊", "吸い込まれる星", "重力の核", "光の円盤", voidStar, 12]
].map(([id, name, back, core, front, draw2, peak]) => ({
  id,
  name,
  names: id === "meteor" ? [back, core, front, "着弾の爆発"] : [back, core, front],
  draw: draw2,
  peak
}));

// node-model.js
var num = (value = 0, min4 = -1e4, max4 = 1e4, step = 0.1) => ({ type: "number", value, min: min4, max: max4, step });
var count = (v, max4 = 2048) => num(v, 1, max4, 1);
var color = (value = "#69edff") => ({ type: "color", value });
var vec = (x = 0, y = 0) => ({ type: "vector", value: [x, y] });
var flag = (value = false) => ({ type: "flag", value });
var choice = (...options) => ({ type: "option", options, value: options[0] });
var points = { type: "points" };
var image = { type: "image" };
var list = { type: "list" };
var node = (name, category, inputs, outputs) => ({ name, category, inputs, outputs });
var P = { 点群: "points" };
var I = { 画像: "image" };
var N = { 値: "number" };
var library = {
  time: node(
    "シーン時間",
    "入力",
    {},
    { 周期: "number", 進行度: "number", 秒: "number", コマ: "number", 角度: "number" }
  ),
  value: node("数値", "入力", { 値: num(1) }, N),
  color: node("色", "入力", { 色: color("#ff9761") }, { 色: "color" }),
  vector: node("ベクトル", "入力", { X: num(), Y: num() }, { 位置: "vector" }),
  random: node(
    "乱数列",
    "入力",
    { 個数: count(48), 最小: num(), 最大: num(1), 種: num(0, 0, 1e6, 1) },
    { 数列: "list" }
  ),
  math: node(
    "数式",
    "計算",
    {
      演算: choice(
        "乗算",
        "加算",
        "減算",
        "除算",
        "累乗",
        "最小",
        "最大",
        "余り",
        "正弦",
        "余弦",
        "絶対値"
      ),
      A: num(1),
      B: num(2)
    },
    N
  ),
  wave: node("波形", "計算", { 周期: num(), 周波数: num(2), 振幅: num(6), 中心: num(12), 位相: num() }, N),
  compare: node(
    "比較",
    "計算",
    { A: num(), 条件: choice("より大きい", "より小さい", "等しい"), B: num(0.5) },
    { 結果: "flag" }
  ),
  choose: node("切り替え", "計算", { 条件: flag(), オン: num(1), オフ: num(0) }, N),
  mix: node(
    "色の補間",
    "計算",
    { 始点: color("#2cefff"), 終点: color("#fd51bd"), 割合: num(0.5, 0, 1, 0.01) },
    { 色: "color" }
  ),
  split: node("ベクトル分離", "計算", { 位置: vec() }, { X: "number", Y: "number", 長さ: "number" }),
  ring: node("円周に配置", "ジオメトリ", { 個数: count(12), 半径: num(42), 角度: num(), 中心: vec() }, P),
  grid: node("格子", "ジオメトリ", { 列: count(9, 64), 行: count(9, 64), 間隔: vec(11, 11) }, P),
  line: node("直線", "ジオメトリ", { 始点: vec(-50, 0), 終点: vec(50, 0), 個数: count(20) }, P),
  scatter: node("点を散布", "ジオメトリ", { 個数: count(72), 半径: num(52), 種: num(0, 0, 1e6, 1) }, P),
  transform: node(
    "点を変形",
    "ジオメトリ",
    { 点群: points, 移動: vec(), 倍率: num(1, -100, 100, 0.01), 角度: num() },
    P
  ),
  warp: node("ゆらぎ", "ジオメトリ", { 点群: points, 強さ: num(6), 周波数: num(0.7), 位相: num() }, P),
  join: node("点群を結合", "ジオメトリ", { 点群A: points, 点群B: points }, P),
  scale: node("サイズを設定", "ジオメトリ", { 点群: points, 倍率列: list }, P),
  paint: node(
    "点に図形を配置",
    "描画",
    {
      点群: points,
      色: color(),
      直径: num(9, 0, 4096, 0.5),
      形: choice("星", "円", "菱形", "四角", "十字", "リング"),
      角度: num(),
      発光: num(5, 0, 64, 0.5)
    },
    I
  ),
  path: node(
    "点を結ぶ",
    "描画",
    {
      点群: points,
      色: color("#708cff"),
      太さ: num(1.4, 0.1, 100, 0.1),
      閉じる: flag(true),
      発光: num(4, 0, 64, 0.5)
    },
    I
  ),
  instance: node(
    "点に画像を配置",
    "描画",
    { 点群: points, 原画: image, 幅: num(24, 0, 4096, 1), 角度: num() },
    I
  ),
  plume: node(
    "炎と煙を描画",
    "描画",
    {
      点群: points,
      熱量列: { ...list, fallback: [] },
      半径: num(12, 0, 1024, 0.5),
      炎色: color("#ff510d"),
      煙色: color("#53495c"),
      熱量: num(1, 0, 3, 0.05),
      乱れ: num(1, 0, 2, 0.01),
      濃度: num(1, 0, 1, 0.05)
    },
    I
  ),
  burst: node("爆発シート", "描画", { 進行度: num(0.36, 0, 1, 0.01), 大きさ: num(94, 0, 4096, 1) }, I),
  spell: node(
    "エフェクト素材",
    "描画",
    {
      素材: choice(...spells.map((s) => s.name)),
      自動再生: flag(true),
      進行度: num(0.4, 0, 1, 0.01),
      大きさ: num(128, 1, 4096, 1)
    },
    { 画像: "image", 背面: "image", 本体: "image", 前面: "image" }
  ),
  blend: node(
    "画像を合成",
    "合成",
    {
      背景: image,
      前景: image,
      方法: choice("加算", "通常", "スクリーン", "乗算", "マスク"),
      不透明度: num(1, 0, 1, 0.01)
    },
    I
  ),
  move: node(
    "画像を変形",
    "合成",
    {
      画像: image,
      移動: vec(),
      倍率: num(1, -100, 100, 0.01),
      角度: num(),
      不透明度: num(1, 0, 1, 0.01)
    },
    I
  ),
  script: node("スクリプト", "コード", {}, I),
  output: node("エフェクト出力", "出力", { 画像: image }, {})
};
var outputCalls = {
  outNumber: "number",
  outPoint: "points",
  outVector: "vector",
  outColor: "color",
  outImage: "image",
  outFlag: "flag",
  outList: "list"
};
var inputCalls = {
  inNumber: "number",
  inColor: "color",
  inX: "vector",
  inY: "vector",
  inFlag: "flag",
  pointCount: "points",
  pointX: "points",
  pointY: "points",
  pointSize: "points",
  inImage: "image",
  listSize: "list",
  listValue: "list",
  param: "number",
  picker: "color"
};
var inputsByType = { number: num(), color: color(), flag: flag(), vector: vec(), points, image, list };
var defaultScript = `// 点群、色、数値を別々の端子に出す
void draw() {
  clear();
  float r = inNumber("半径");
  for (int i=0; i<10; i++) {
    float a = TWO_PI*(phase+i/10);
    outPoint("軌道", r*cos(a), r*sin(a));
  }
  outColor("光", #56EFFF);
  outNumber("大きさ", 7+3*sin(TWO_PI*phase));
}`;
function scriptPorts(code) {
  const inputs = /* @__PURE__ */ Object.create(null), outputs = Object.assign(/* @__PURE__ */ Object.create(null), I);
  const tokens = tokenize(code);
  for (let i = 0; i < tokens.length - 2; i++) {
    const { value: fn, line } = tokens[i];
    const out2 = Object.hasOwn(outputCalls, fn);
    if (!out2 && !Object.hasOwn(inputCalls, fn) || tokens[i + 1].value !== "(") continue;
    const word = tokens[i + 2].value;
    if (!/^("[^"\\]{1,24}"|'[^'\\]{1,24}')$/.test(word)) {
      if (fn === "param" || fn === "picker") continue;
      throw Error(line + " 行目　端子名は引用符で囲んだ1〜24文字にしてください");
    }
    const key = word.slice(1, -1);
    if (!key.trim() || ["__proto__", "constructor", "prototype"].includes(key) || out2 && key === "画像")
      throw Error(line + " 行目　別の端子名を使ってください");
    const type = (out2 ? outputCalls : inputCalls)[fn];
    if (out2) {
      if (outputs[key] && outputs[key] !== type) throw Error(key + " の出力型が重複しています");
      outputs[key] = type;
    } else {
      if (inputs[key] && inputs[key].type !== type) throw Error(key + " の入力型が重複しています");
      if (inputs[key]) continue;
      let info = inputsByType[type];
      if (fn === "param" || fn === "picker") {
        const values = [];
        let k = i + 3;
        while (tokens[k]?.value === ",") {
          k++;
          let v = tokens[k++]?.value;
          if (v === "-") v = "-" + tokens[k++]?.value;
          values.push(v);
        }
        if (tokens[k]?.value !== ")") continue;
        if (fn === "picker") {
          const hex = values[0]?.replace(/["']/g, "");
          if (!/^#[a-f\d]{6}$/i.test(hex)) continue;
          info = color(hex);
        } else {
          const [v, lo, hi, step = 1] = values.map(Number);
          if (![v, lo, hi, step].every(Number.isFinite) || lo >= hi || step <= 0) continue;
          info = num(v, lo, hi, step);
        }
      }
      inputs[key] = info;
    }
  }
  if (Object.keys(inputs).length > 24 || Object.keys(outputs).length > 24)
    throw Error("入出力は各24端子までです");
  return { ...library.script, inputs, outputs };
}
var schema = (n) => n.kind === "script" ? scriptPorts(n.code) : library[n.kind];
function makeNode(id, kind, x, y, values = {}, code = defaultScript) {
  const n = { id, kind, x, y, values: {} };
  if (kind === "script") n.code = code;
  for (const [k, s] of Object.entries(schema(n).inputs)) {
    if (s.value !== void 0) n.values[k] = Object.hasOwn(values, k) ? values[k] : s.value;
  }
  if (kind === "script" && code === defaultScript && !Object.hasOwn(values, "半径")) n.values.半径 = 40;
  return n;
}

// sketch-examples.js
var examples = [
  [
    "双星の螺旋",
    48,
    24,
    17,
    `// 星の尾を、古い位置から順に重ねる
int arms = param("星の数", 3, 1, 8);
float twist = param("巻き方", 1.15, 0.3, 2, 0.05);
color ice = picker("外側", #36DFFF);
color fire = picker("内側", #AB48FF);

void setup() {
  noStroke();
  blendMode(ADD);
}

void draw() {
  clear();
  translate(width/2, height/2);
  scale(min(width, height) / 180);
  rotate(TWO_PI * phase);
  randomSeed(seed);
  for (int a=0; a<arms; a++) {
    rotate(TWO_PI / arms);
    for (int i=110; i>=0; i--) {
      float t = i / 110;
      float r = 8 + 59 * pow(1-t, 1.6);
      float u = -TWO_PI * t * twist;
      float x = r*cos(u), y = r*sin(u);
      color c = lerpColor(fire, ice, 1-t);
      fill(c, 15);
      circle(x, y, 24 - 11*t);
      fill(c, 140 - 78*t);
      circle(x, y, 6 - 4*t);
      fill(c, random(80,240));
      circle(x+random(-10,10), y+random(-10,10),
             random(0.5, 2.5));
    }
    fill(255);
    ellipse(67, 0, 4, 30);
    ellipse(67, 0, 26, 4);
    circle(67, 0, 10);
  }
  fill(ice, 100);
  for (int r=36; r>0; r-=5) circle(0, 0, r);
  fill(255);
  circle(0, 0, 12);
}`
  ],
  [
    "花火",
    36,
    24,
    87,
    `// 乱数を巻き戻して、同じ火花の軌跡を描く
int sparks = param("火花", 78, 10, 170);
float gravity = param("重力", 22, 0, 40);
color a = picker("中心", #FFD956);
color b = picker("外周", #FF315F);

void draw() {
  clear();
  noStroke();
  blendMode(ADD);
  translate(width/2, height*0.45);
  scale(min(width, height) / 180);
  randomSeed(seed);
  for (int i=0; i<sparks; i++) {
    float angle = random(TWO_PI);
    float speed = random(20, 72);
    color c = lerpColor(a, b, speed/72);
    for (int j=0; j<10; j++) {
      float t = max(0, progress - j*0.012);
      float r = speed * (1-pow(1-t, 4));
      float x = cos(angle)*r;
      float y = sin(angle)*r + gravity*t*t;
      float f = (1-progress)*(1-j/10);
      fill(c, f*72);
      circle(x,y, 8*f);
      fill(lerpColor(c, #FFFFFF, f), f*255);
      circle(x,y, 3*f+0.5);
    }
  }
}`
  ],
  [
    "雷の樹",
    30,
    24,
    53,
    `// 枝ごとに角度をずらして再帰描画
int depth = param("分岐の深さ", 5, 2, 7);
float spread = param("開き", 0.5, 0.1, 1, 0.05);
color tint = picker("電光", #7253FF);

void branch(float len, int n) {
  float x=0, y=0;
  for (int k=1; k<=6; k++) {
    float u = random(-len/5, len/5);
    float v = -len * k/6;
    stroke(tint, 64);
    strokeWeight(2*n);
    line(x, y, u, v);
    stroke(lerpColor(tint, #FFFFFF, n/depth));
    strokeWeight(n*0.4);
    line(x, y, u, v);
    x=u; y=v;
  }
  if (n<=1) return;
  translate(x, y);
  for (int j=-1; j<=1; j+=2) {
    pushMatrix();
    rotate(j * random(0.4,1.4)*spread);
    branch(len*0.74, n-1);
    popMatrix();
  }
}

void draw() {
  clear();
  translate(width/2, height*0.90);
  scale(min(width,height)/190);
  randomSeed(seed + floor(frameIndex/3));
  blendMode(ADD);
  branch(48, depth);
}`
  ],
  [
    "星の噴水",
    60,
    30,
    271,
    `// setup で初期化した配列を次のコマに引き継ぐ
int n = param("粒子数", 108, 8, 220);
float g = param("重力", 0.15, 0.08, 0.3, 0.01);
color c = picker("水の色", #37BFFF);
float[] x = new float[n];
float[] y = new float[n];
float[] vx = new float[n];
float[] vy = new float[n];

void launch(int i) {
  x[i]=0; y[i]=0;
  vx[i]=random(-1.1,1.1);
  vy[i]=-sqrt(2*g*random(42,138));
}

void setup() {
  for(int i=0; i<n; i++) launch(i);
  blendMode(ADD);
  noStroke();
}

void draw() {
  clear();
  translate(width/2, height*0.915);
  scale(min(width,height)/185);
  for(int i=0; i<n; i++) {
    if (i>frameCount*6) continue;
    x[i]+=vx[i];
    y[i]+=vy[i];
    vy[i]+=g;
    if(y[i]>0) launch(i);
    fill(c,50);
    circle(x[i],y[i],9);
    fill(c,240);
    circle(x[i],y[i],4);
    fill(255);
    circle(x[i],y[i],2);
  }
}`
  ],
  [
    "焔のゆらぎ",
    36,
    24,
    73,
    `// なめらかなノイズで火の輪郭を揺らす
float sway=param("揺らぎ", 23, 0, 38);
int columns=param("細かさ", 44, 12, 72);
color edge=picker("炎", #FF391A);
color core=picker("芯", #FFE843);

void draw() {
  clear();
  noStroke();
  translate(width/2,height*0.86);
  scale(min(width,height)/180);
  float a=TWO_PI*phase;
  for(int j=0; j<7; j++) {
    float k=j/7;
    fill(lerpColor(edge, core, k), 130+100*k);
    beginShape();
    for(int i=0; i<=columns; i++) {
      float u=i/columns;
      float n=noise(u*7, cos(a)+j*0.2, sin(a));
      float h=sin(PI*u)*(70+88*n)*(1-k);
      float wind=noise(h/36,cos(a),sin(a));
      vertex((u-0.5)*96*(1-k*0.65)
          + (wind-0.5)*sway*h/54, -h);
    }
    vertex(0,12-10*k);
    endShape(CLOSE);
  }
}`
  ],
  [
    "星環の魔法陣",
    60,
    30,
    203,
    `// 多角形の頂点を飛ばしながら結ぶ
int n=param("頂点", 9, 5, 17);
int skip=param("飛ばす数", 3, 1, 6);
color ring=picker("外輪", #FFAC37);
color gem=picker("結晶", #26FFF4);

void draw() {
  clear();
  translate(width/2,height/2);
  scale(min(width,height)/182);
  rotate(phase*TWO_PI);
  noFill();
  blendMode(ADD);
  strokeWeight(1.4);
  stroke(ring);
  glow(ring, 5);
  circle(0,0,156);
  circle(0,0,138);
  circle(0,0,68);
  for(int i=0;i<72;i++) {
    rotate(TWO_PI/72);
    line(0,72,0, i%3==0 ? 78 : 74);
  }
  for(int i=0;i<n;i++) {
    rotate(TWO_PI/n);
    float a=TWO_PI*skip/n;
    stroke(ring);
    line(64,0,64*cos(a),64*sin(a));
    stroke(gem);
    quad(54,0,64,-4,74,0,64,4);
  }
  rotate(-phase*TWO_PI*2);
  glow(gem, 8);
  for(int i=0;i<6;i++) {
    rotate(PI/3);
    triangle(0,0,24,-6,24,6);
  }
}`
  ],
  [
    "誘爆",
    36,
    24,
    73,
    `// 元の15コマの爆発を配置して時間をずらす
int count=param("爆発の数", 8, 2, 20);
float radius=param("広がり", 42, 0, 54);
float sizePx=param("大きさ", 78, 26, 100);

void draw() {
  clear();
  randomSeed(seed);
  translate(width/2,height/2);
  scale(min(width,height)/192);
  for(int i=0; i<count; i++) {
    float a=TWO_PI*i/count;
    float r=radius*random(0.52,1);
    float start=0.54*i/count;
    explosion(r*cos(a), r*sin(a), sizePx,
              (progress-start)/0.42);
  }
  explosion(0, 0, 1.5*sizePx, (progress-0.4)/0.6);
}`
  ],
  [
    "基本の円",
    36,
    24,
    1,
    `// 半径を変えて動きを確認
float r = param("半径", 40, 0, 54);
color c = picker("色", #FFAE54);

void setup() {
  noStroke();
  fill(c);
}

void draw() {
  clear();
  translate(width/2, height/2);
  rotate(TWO_PI * phase);
  circle(r, 0, 16);
}`
  ],
  [
    "新規スケッチ",
    24,
    20,
    1,
    `void setup() {
  noStroke();
}

void draw() {
  clear();
  fill(255);
  circle(width/2, height/2, 24);
}`
  ]
].map(([name, count2, fps, seed, code]) => ({ name, code, count: count2, fps, seed, w: 128, h: 128, values: {} }));

// node-samples.js
var phoenix = `// 翼の付け根から風切羽まで、羽ばたきの位相をずらす
void draw(){
  clear();
  float t=TWO_PI*phase;
  int count=int(param("羽の枚数",13,8,18));
  float beat=param("羽ばたき",19,6,23);
  color flame=picker("翼の色",#FF3414);
  float y=4*sin(t*2);
  translate(64,61+y);
  noStroke();
  // 炎の尾
  for(int j=-3;j<=3;j++){
    for(int k=33;k>=0;k--){
      float q=k/33;
      float x=12*j*q+q*9*sin(7*q-t*2+j);
      float h=q*(52-abs(j)*6);
      fill(lerpColor(#FF182B,#FFCE25,1-q),190);
      circle(x,h,1+7*(1-q));
    }
  }
  for(int side=-1;side<=1;side+=2){
    push();
    scale(side,1);
    for(int i=count-1;i>=0;i--){
      float u=i/(count-1);
      float x=53-31*u*u;
      float h=-29+51*u+beat*sin(2*t-1.6*u);
      float bend=-12+beat*0.58*sin(2*t-0.48);
      fill(lerpColor(flame,#FFA519,u*0.64),246);
      beginShape();
      vertex(1,2);
      bezierVertex(10,bend-7,31,bend+u*20,x,h);
      bezierVertex(x-6,h+15,17,10+u*5,2,5);
      endShape(CLOSE);
      fill(lerpColor(#FF8335,#FFF392,u));
      triangle(1,1,13,bend*0.5+10*u,x-3,h+4);
      if(i%2==0)outPoint("火の粉",side*(x-2),h+y-4,0.56+0.35*cos(t*4+i));
    }
    for(int k=0;k<8;k++){
      float u=k/8;
      fill(#FFF085);
      ellipse(6+u*19,1+u*(-11+9*sin(2*t-.4)),7,7-u*5);
    }
    pop();
  }
  glow(#FF8B10,6);
  fill(#FFF5B4);
  ellipse(0,-2,12,28);
  triangle(-4,-6,4,-5,0,38);
  ellipse(1,-16,9,16);
  triangle(-2,-17,-8,-28,2,-20);
  triangle(0,-18,10,-15,4,-13);
  fill(#CC3111);circle(3,-18,2);
  glow(0,0);
  outColor("火花色",#FFE176);
}`;
var frost2 = `// 一つの枝を六方向に複製。枝先の座標は別の端子へ
void draw(){
  clear();
  translate(64,64);
  float t=phase*TWO_PI;
  float d=param("結晶半径",50,24,54);
  color c=picker("氷の色",#58CAFF);
  noFill();
  for(int j=0;j<6;j++){
    float a=PI*j/3;
    push();
    rotate(a);
    stroke(c);glow(c,5);strokeWeight(2.4);
    line(0,0,d,0);
    line(12,0,18,10.4);line(12,0,18,-10.4);
    noStroke();
    fill(c,82);quad(5,0,d*.57,-5,d*.85,0,d*.57,5);
    for(int k=0;k<4;k++){
      float h=d*(0.31+0.147*k);
      float s=(14-2*k)*(0.81+0.19*sin(t*2-k));
      for(int m=-1;m<=1;m+=2){
        stroke(c);strokeWeight(1.9);
        line(h,0,h+s,m*s);
        stroke(255);strokeWeight(.8);
        line(h,0,h+s,m*s);
        if(k<2)line(h+s*.6,m*s*.6,h+s,m*s*.56);
      }
    }
    stroke(255);line(0,0,d,0);
    fill(255);quad(d-9,0,d-4,-2,d,0,d-4,2);
    pop();
    outPoint("枝先",d*cos(a),d*sin(a),0.78+.25*sin(2*t+j*PI/3+t/6));
  }
  fill(255);noStroke();circle(0,0,6+3*sin(t*3));
  outNumber("回転角",60*phase);
}`;
var butterfly = `// 蝶の左右の翼を同じ模様で描き、羽ばたきで投影幅を変える
void draw(){
  clear();translate(64,64);
  float t=TWO_PI*phase;
  int flap=int(param("羽ばたき",3,1,7));
  color blue=picker("翅の色",#1ABFFF);
  float spread=.32+.68*pow(.5+.5*cos(t*flap),.66);
  rotate(.19*sin(t));
  for(int side=-1;side<=1;side+=2){
    push();scale(spread*side,1);
    noStroke();fill(#252062);
    beginShape();vertex(0,-3);
    bezierVertex(12,-29,44,-38,46,-34);
    bezierVertex(48,-24,41,-4,28,1);
    bezierVertex(42,15,29,25,22,31);
    vertex(22,40);vertex(15,28);
    bezierVertex(6,31,2,14,0,4);endShape(CLOSE);
    for(int i=0;i<6;i++){
      float u=i/5;
      fill(lerpColor(blue,#AE5CFF,u*.78),241);
      beginShape();vertex(2,0);
      bezierVertex(9,-12,21,-23+u*16,41-u*u*15,-30+u*29);
      bezierVertex(45-u*16,-24+u*27,25,-6+u*9,2,0);
      endShape(CLOSE);
      fill(lerpColor(blue,#F449F8,u));
      triangle(3,2,28-16*u,5+u*22,24-16*u,10+u*18);
      fill(#F7E9FF);circle(43-12*u*u,-27+u*23,2.5);
    }
    stroke(#24225F);strokeWeight(.9);
    for(int j=1;j<=5;j++)line(2,1,42-13*j/5,-29+6*j);
    noStroke();fill(#FDDC80);circle(20,19,7);
    fill(#252062);circle(20,19,4);
    fill(#ADFFFF);circle(21,18,1.8);
    fill(blue,170);triangle(2,-2,22,-17,19,-7);
    stroke(#DAE8FF);strokeWeight(.8);noFill();
    bezier(0,-12,3,-19,13,-23,10,-24);
    pop();
  }
  noStroke();fill(#C5F6FF);ellipse(0,0,4,29);circle(0,-12,6);
  outVector("飛行位置",10*sin(t),8*cos(2*t));
  for(int i=0;i<16;i++){
    float u=(phase+i/16)%1;
    outPoint("鱗粉",38*sin(i*13+u)+6*sin(t),-10+64*u,sin(PI*u));
  }
}`;
var cannon = `// 発射中だけ光線を合成し、反動をレンズの位置に返す
void draw(){
  clear();
  float t=phase;
  float kick=constrain(1-abs(t-.4)*9,0,1);
  float power=constrain(min(t*3,(1-t)*6),.16,1);
  float x=30-6*kick;
  color c=picker("主砲色",#1AF1FF);
  translate(x,64);
  noFill();strokeWeight(1.3);
  for(int j=0;j<3;j++){
    stroke(lerpColor(c,#8D41FF,j*.45),power*255);
    float r=22+12*j+6*sin(t*TWO_PI*3+j);
    ellipse(-j*6,0,r*.37,r);
  }
  noStroke();blendMode(ADD);
  for(int i=0;i<10;i++){
    fill(c,25*power);circle(0,0,4+(10-i)*4*power);
  }
  fill(255,255*power);circle(0,0,4+16*power);
  randomSeed(seed);
  for(int j=0;j<28;j++){
    float u=(random(1)+3*t)%1;
    float a=random(TWO_PI);
    stroke(c,210*power*(1-u));strokeWeight(1.3);
    line(22*u*cos(a),51*u*sin(a),20*u*cos(a),42*u*sin(a));
  }
  outImage("集光器");
  clear();noStroke();
  float d=param("ビーム幅",12,4,18)*(1+.16*cos(TWO_PI*8*t));
  float len=constrain((t-.34)*900,0,128-x);
  for(int i=5;i>=1;i--){
    fill(c,44);rect(0,-d*i*.22,len,d*i*.44);
  }
  fill(#FFFFFF);rect(0,-d*.24,len,d*.48);
  stroke(#9E89FF);strokeWeight(1.3);
  for(int m=-1;m<=1;m+=2){
    float y=0;
    for(int i=1;i<=13;i++){
      float z=m*d*random(.55,1.6);
      line((i-1)*len/13,y,i*len/13,z);
      y=z;
    }
  }
  outFlag("照射中", t>.34 && t<.84);
}`;
var water2 = `// 着水後の経過時間で二次の放物線と同心円を描く
void draw(){
  clear();
  translate(64,87);
  float q=phase;
  float hit=.32;
  float t=(q-hit)/(1-hit);
  color c=picker("水色",#36AAFF);
  float h=param("水柱の高さ",48,18,62);
  noFill();
  for(int j=0;j<3;j++){
    float u=(q+1-hit-j*.115)%1;
    float d=11+101*sqrt(u);
    stroke(c,220*(1-u));strokeWeight(2-u);glow(c,4);
    ellipse(0,0,d,d*.31);
    stroke(255,170*(1-u));strokeWeight(.7);
    arc(0,-1,d-3,d*.3,0,2.4);
  }
  glow(0,0);noStroke();
  if(t<0){
    float v=q/hit;
    float y=-68+64*v*v;
    fill(c);triangle(-6,y,0,y-16,6,y);circle(0,y,13);
    fill(255);ellipse(-2,y-2,3,5);
  }else{
    float r=10+38*t;
    float a=sin(PI*min(t*1.65,1));
    for(int side=-1;side<=1;side+=2){
      push();scale(side,1);
      fill(c,164*(1-t));
      beginShape();vertex(0,4);
      bezierVertex(r*.5,1,r*.65,-5,r,-h*a*.88);
      bezierVertex(r*.91,-2,r+7,0,r+4,1);
      endShape(CLOSE);
      fill(#AFFAFF);
      triangle(r*.53,0,r,-h*a*.9,r*.77,-5*a);
      pop();
    }
    fill(c,210*(1-t));ellipse(0,-h*a*.31,12,h*a*.72);
    fill(#EDFFFF);ellipse(-1,-h*a*.39,3,h*a*.41);
    randomSeed(seed);
    for(int i=0;i<23;i++){
      float u=constrain(t*random(1.03,1.95),0,1);
      float x=random(-53,53)*u;
      float y=-h*4*u*(1-u)*random(.42,1.21);
      outPoint("飛沫",x,23+y,random(.32,1)*sin(u*PI));
    }
  }
}`;
var jelly = `// 傘が縮んだ直後に上昇し、触手は遅れて追従
void draw(){
  clear();
  float t=TWO_PI*phase;
  float p=cos(t*2);
  float w=31+6*p;
  color c=picker("傘の色",#28EAD5);
  translate(64+6*sin(t),54+7*sin(2*t+.65));
  noFill();
  int n=int(param("触手の数",12,6,19));
  for(int i=0;i<n;i++){
    float a=PI*i/(n-1);
    float length=37+17*sin(i*5.2);
    float x=.76*w*cos(a),y=0;
    stroke(lerpColor(c,#CD5CFF,.6+.39*sin(i)),190);
    strokeWeight(1+sin(i)*.48);
    for(int k=1;k<=21;k++){
      float u=k/21;
      float x2=.76*w*cos(a)*(1-.32*u)+u*10*sin(t*2-6*u+i)+4*sin(11*u+t+i);
      float y2=length*u;
      line(x,y,x2,y2);
      x=x2;y=y2;
    }
  }
  noStroke();fill(c,103);
  float h=32-4*p;
  beginShape();vertex(-w,1);
  bezierVertex(-w,-h*1.54,w,-h*1.54,w,1);
  bezierVertex(w,8,-w,8,-w,1);endShape(CLOSE);
  noFill();strokeWeight(1);stroke(c,200);glow(c,4);
  for(int j=-3;j<=3;j++){
    float x=j*w/3;
    bezier(0,-h*1.14,x*.85,-h,x,-13,x,0);
  }
  strokeWeight(2);stroke(#AAFFFF);
  bezier(-w,1,-w,-h*1.54,w,-h*1.54,w,1);
  stroke(#C17CFF);ellipse(0,0,w*2,10);
  fill(#E5FFFF);noStroke();
  for(int k=0;k<13;k++){
    circle(w*cos(PI*k/12),5*sin(PI*k/12),2.5);
  }
  glow(0,0);fill(255,160);ellipse(-w*.45,-h*.83,7,3);
  randomSeed(seed);
  for(int k=0;k<12;k++){
    float u=(phase+random(1))%1;
    outPoint("気泡",random(-54,54),54-108*u,sin(PI*u));
  }
}`;
var hourglass = `// 上下の砂量と落下する粒を分け、最後に全体を反転
void draw(){
  clear();translate(64,64);
  float f=min(1,phase/.79);
  color sand=picker("砂の色",#FFBB44);
  color rim=picker("枠の色",#FFC67A);
  for(int side=-1;side<=1;side+=2){
    push();scale(1,side);
    stroke(#82DFFF);strokeWeight(1.4);fill(#387BCD,58);
    beginShape();vertex(-2,0);
    bezierVertex(-2,-9,-25,-15,-25,-36);
    vertex(25,-36);
    bezierVertex(25,-15,2,-9,2,0);endShape(CLOSE);
    noStroke();fill(rim);
    rect(-31,-44,62,6,2);rect(-26,-38,52,2);
    fill(#99542B);rect(-29,-40,58,2);
    fill(#FFEFAC);rect(-29,-44,58,1.5);
    for(int j=-1;j<=1;j+=2){
      fill(rim);rect(29*j-1.5,-38,3,38);
      circle(29*j,-34,6);circle(29*j,-4,6);
      fill(#FFFADE);circle(29*j-1,-35,2);
    }
    stroke(#BBFFFF,195);strokeWeight(1.5);noFill();
    bezier(-21,-33,-21,-25,-18,-21,-16,-19);
    pop();
  }
  noStroke();
  float a=sqrt(1-f);
  fill(sand);triangle(-20*a,-31*a,20*a,-31*a,0,0);
  fill(#FFF2A7);ellipse(0,-31*a,40*a,3*a);
  // 反転中は砂が首の方へ移動し、次の周の上室に続く
  float slip=constrain((phase-.89)/.11,0,1);
  float base=35-4*slip;
  float edge=(35-16*f)*(1-slip);
  float wide=14*f*(1-slip);
  float peak=(35-25*f)*(1-slip);
  fill(sand);quad(-20,base,20,base,wide,edge,-wide,edge);
  triangle(-wide,edge+.5,0,peak,wide,edge+.5);
  fill(#FFF2A7);ellipse(0,base,40,3*slip);
  triangle(-wide,edge,0,peak,0,peak+2*f*(1-slip));
  if(f<1){
    for(int k=0;k<15;k++){
      float y=(k/15+phase*5)%1;
      outPoint("砂粒",sin(k*2+phase*12),y*(35-25*f),1);
    }
  }
  float rot=constrain((phase-.79)/.21,0,1);
  outNumber("反転",180*rot*rot*(3-2*rot));
}`;
var vortex = `// 高さで半径を変え、手前と奥を明るさで区別
void draw(){
  clear();
  float t=phase*TWO_PI;
  int n=int(param("風の筋",12,5,22));
  color c=picker("風色",#47FF98);
  translate(64,64);
  for(int k=0;k<n;k++){
    float u=(k/n+phase)%1;
    float d=8+42*pow(u,1.3);
    float x=6*sin(t+u*6);
    float y=49-93*u;
    float a=k*2.4-t*3;
    float f=sin(PI*u);
    noFill();stroke(c,f*140);strokeWeight(1+u);
    arc(x,y,2*d,d*.38,a,a+4.2);
    noStroke();fill(c,188*f);
    beginShape();
    for(int j=0;j<=30;j++){
      float q=a+j*.11;
      vertex(x+d*cos(q),y+d*.2*sin(q)-j*.26);
    }
    for(int j=30;j>=0;j--){
      float q=a+j*.11;
      vertex(x+(d-2)*cos(q),y+d*.2*sin(q)-j*.26+sin(j*PI/30)*5);
    }
    endShape(CLOSE);
    stroke(#D5FFFA,230*f);strokeWeight(1);
    line(x+d*cos(a),y+d*.2*sin(a),x+d*cos(a+.29),y+d*.2*sin(a+.29));
    outPoint("舞う葉",x+d*cos(a),y+d*.2*sin(a),f);
  }
  outNumber("葉の向き",phase*720);
}`;
var leaf = `// 一枚の葉を描き、点群上で共有する
void draw(){
  clear();noStroke();
  fill(#B2FF40);
  beginShape();vertex(9,64);
  bezierVertex(43,9,80,28,119,64);
  bezierVertex(76,117,32,90,9,64);
  endShape(CLOSE);
  fill(#279954);triangle(12,64,105,64,58,83);
  stroke(#F0FFD3);strokeWeight(4);line(15,64,105,63);
}`;
var eclipse = `// 光球の周りの磁気ループと、手前を横切る月
void draw(){
  clear();
  float t=TWO_PI*phase;
  color c=picker("コロナ",#FF4D23);
  translate(64,64);
  noFill();blendMode(ADD);
  for(int i=0;i<56;i++){
    float a=i*TWO_PI/56;
    float l=6+16*pow(.5+.5*sin(t*3+i*13),2);
    push();rotate(a);
    stroke(c,163);strokeWeight(.8);
    bezier(34,-2,41+l,-5,35+l,12,32,7);
    stroke(#FFB618,113);line(35,0,37+l*.4,1);
    pop();
  }
  stroke(c);glow(c,9);strokeWeight(6);circle(0,0,72);
  noStroke();fill(#FFAB2E);circle(0,0,71);
  fill(#FFF2BC);circle(0,0,68);
  glow(0,0);
  outImage("太陽");
  clear();blendMode(BLEND);
  fill(#080722);circle(0,0,69);
  noFill();stroke(#AD85FF,194);strokeWeight(1.4);circle(0,0,68);
  stroke(#6342B7,83);strokeWeight(1);
  arc(0,0,62,62,2.3,4.5);
  outVector("月の位置",param("移動距離",18,0,23)*pow(sin(t),3),3*sin(t));
}`;
var lotus = `// 外弁から内弁へ、開く角度を少しずつ遅らせる
void petal(float r,float w,color c){
  noStroke();fill(c,231);
  beginShape();vertex(0,0);
  bezierVertex(-w*.9,-r*.22,-w*.58,-r*.66,0,-r);
  bezierVertex(w*.56,-r*.66,w*.9,-r*.22,0,0);endShape(CLOSE);
  fill(255,74);triangle(0,-2,0,-r,w*.34,-r*.52);
  noFill();stroke(255,150);strokeWeight(.8);
  bezier(0,-r,w*.56,-r*.66,w*.9,-r*.22,0,0);
}
void draw(){
  clear();translate(64,78);
  float t=phase*TWO_PI;
  color c=picker("花の色",#FF387E);
  noFill();strokeWeight(1);
  for(int k=0;k<3;k++){
    float u=(phase+k/3)%1;
    stroke(#6A99FF,160*(1-u));
    ellipse(0,6,57+55*u,13+22*u);
  }
  for(int row=0;row<3;row++){
    float u=.5+.5*sin(t-.55*row);
    for(int k=-3;k<=3;k++){
      push();
      rotate((.16+.42*u)*k*(1-row*.17));
      float r=50-8*row+3*cos(k*3);
      color col=lerpColor(c,#FFF3D4,.13+row*.25-.035*abs(k));
      petal(r,18+7*u,col);
      pop();
    }
  }
  randomSeed(seed);
  for(int j=0;j<20;j++){
    float u=(random(1)+phase)%1;
    outPoint("花粉",random(-45,45)*(.52+.48*u),8-u*64,random(.5,1.5)*sin(u*PI));
  }
}`;
function sparks(graphOf2, name, code, port, style, angle = null, light = null) {
  const nodes = [
    ["script", 0, 30, {}, code],
    ["paint", 255, 155, style],
    ["blend", 510, 0]
  ];
  const links = [
    [1, "画像", 3, "背景"],
    [1, port, 2, "点群"],
    [2, "画像", 3, "前景"]
  ];
  if (light) links.push([1, light, 2, "色"]);
  if (angle) {
    nodes.push(["move", 765, 55]);
    links.push([3, "画像", 4, "画像"], [1, angle, 4, "角度"]);
  }
  nodes.push(["output", 255 * nodes.length, 32]);
  links.push([nodes.length - 1, "画像", nodes.length, "画像"]);
  return graphOf2(name, nodes, links);
}
function extraGraphs(graphOf2) {
  return [
    sparks(graphOf2, "紅蓮の鳳凰", phoenix, "火の粉", { 形: "星", 直径: 8, 発光: 5 }, null, "火花色"),
    sparks(graphOf2, "雪華六紋", frost2, "枝先", { 形: "星", 直径: 10, 色: "#c5faff", 発光: 6 }, "回転角"),
    graphOf2(
      "胡蝶の舞",
      [
        ["script", 0, 60, {}, butterfly],
        ["move", 254, 0],
        ["paint", 254, 282, { 形: "星", 直径: 5, 発光: 5, 色: "#B1A1FF" }],
        ["blend", 508, 116],
        ["output", 758, 153]
      ],
      [
        [1, "画像", 2, "画像"],
        [1, "飛行位置", 2, "移動"],
        [1, "鱗粉", 3, "点群"],
        [2, "画像", 4, "背景"],
        [3, "画像", 4, "前景"],
        [4, "画像", 5, "画像"]
      ]
    ),
    graphOf2(
      "雷光砲",
      [
        ["script", 0, 0, {}, cannon],
        ["choose", 253, 202, { オン: 1, オフ: 0 }],
        ["blend", 506, 0],
        ["output", 758, 36]
      ],
      [
        [1, "集光器", 3, "背景"],
        [1, "画像", 3, "前景"],
        [1, "照射中", 2, "条件"],
        [2, "値", 3, "不透明度"],
        [3, "画像", 4, "画像"]
      ]
    ),
    graphOf2(
      "水鏡",
      [
        ["script", 0, 0, {}, water2],
        ["random", 0, 262, { 個数: 23, 最小: 0.55, 最大: 1.45 }],
        ["scale", 250, 185],
        ["paint", 500, 137, { 形: "円", 色: "#97F8FF", 直径: 5, 発光: 4 }],
        ["blend", 750, 0],
        ["output", 1e3, 35]
      ],
      [
        [1, "飛沫", 3, "点群"],
        [2, "数列", 3, "倍率列"],
        [3, "点群", 4, "点群"],
        [1, "画像", 5, "背景"],
        [4, "画像", 5, "前景"],
        [5, "画像", 6, "画像"]
      ]
    ),
    graphOf2(
      "深海の灯",
      [
        ["script", 0, 20, {}, jelly],
        ["time", 0, 260],
        ["wave", 255, 268, { 中心: 5, 振幅: 2 }],
        ["paint", 515, 160, { 形: "リング", 色: "#89D8FF", 発光: 4 }],
        ["blend", 765, 0],
        ["output", 1015, 42]
      ],
      [
        [1, "気泡", 4, "点群"],
        [2, "周期", 3, "周期"],
        [3, "値", 4, "直径"],
        [1, "画像", 5, "背景"],
        [4, "画像", 5, "前景"],
        [5, "画像", 6, "画像"]
      ]
    ),
    sparks(
      graphOf2,
      "時の砂",
      hourglass,
      "砂粒",
      { 形: "菱形", 直径: 2.5, 色: "#FFDF69", 発光: 3 },
      "反転"
    ),
    graphOf2(
      "翠の竜巻",
      [
        ["script", 0, 0, {}, vortex],
        ["script", 0, 292, {}, leaf],
        ["instance", 276, 186, { 幅: 12 }],
        ["blend", 536, 0, { 方法: "通常" }],
        ["output", 796, 38]
      ],
      [
        [1, "舞う葉", 3, "点群"],
        [1, "葉の向き", 3, "角度"],
        [2, "画像", 3, "原画"],
        [1, "画像", 4, "背景"],
        [3, "画像", 4, "前景"],
        [4, "画像", 5, "画像"]
      ]
    ),
    graphOf2(
      "金環日食",
      [
        ["script", 0, 30, {}, eclipse],
        ["move", 260, 180],
        ["blend", 520, 0, { 方法: "通常" }],
        ["output", 780, 44]
      ],
      [
        [1, "画像", 2, "画像"],
        [1, "月の位置", 2, "移動"],
        [1, "太陽", 3, "背景"],
        [2, "画像", 3, "前景"],
        [3, "画像", 4, "画像"]
      ]
    ),
    graphOf2(
      "蓮華開花",
      [
        ["script", 0, 0, {}, lotus],
        ["time", 0, 238],
        ["mix", 255, 205, { 始点: "#FFEB64", 終点: "#FF9CFF" }],
        ["paint", 505, 157, { 形: "星", 直径: 5, 発光: 5 }],
        ["blend", 755, 0],
        ["output", 1005, 44]
      ],
      [
        [1, "画像", 5, "背景"],
        [1, "花粉", 4, "点群"],
        [2, "周期", 3, "割合"],
        [3, "色", 4, "色"],
        [4, "画像", 5, "前景"],
        [5, "画像", 6, "画像"]
      ]
    )
  ];
}

// node-examples.js
var starCode = `// 中心を原点に、光の軌道と星を別々に作る
void draw() {
  clear();
  float r = param("半径",43,5,54);
  float t = TWO_PI * phase;
  float s = min(width, height) / 128;
  int n = int(param("頂点",9,3,24));
  translate(width/2, height/2);
  scale(s);
  rotate(t);
  noFill();
  blendMode(ADD);
  stroke(#347CFF, 145);
  glow(#1780FF, 5);
  strokeWeight(0.8);
  for (int j=0; j<4; j++) {
    beginShape();
    for (int i=0; i<240; i++) {
      float a = i*TWO_PI/240;
      float d = (r-9) * (0.73+0.23*cos(n*a+t*2+j*0.4));
      vertex(d*cos(a),d*sin(a));
    }
    endShape(CLOSE);
  }
  for (int k=0; k<n; k++) {
    float a = k*TWO_PI/n;
    float d = r+3*cos(3*t);
    stroke(#FFC474, 160);
    line(d*cos(a), d*sin(a), d*cos(a+2*TWO_PI/n), d*sin(a+2*TWO_PI/n));
    outPoint("星の位置", s*d*cos(a+t), s*d*sin(a+t),
             1+0.28*sin(t*3+a*2));
  }
  stroke(#FFE099);
  circle(0,0,2*d2(r,t));
  circle(0,0,2*d2(r,t)+5);
  stroke(#66FFFF);
  circle(0,0,18+4*sin(2*t));
  noStroke();
  fill(#A9FFFF);
  ellipse(0,0,25,3);
  ellipse(0,0,3,25);
  outColor("星の色",lerpColor(#48FCFF,#FFB1EC,0.5+0.5*sin(t)));
  outNumber("光の幅", s*(13+4*cos(3*t)));
}
float d2(float r, float t) {
  return r+3*cos(3*t);
}`;
var dust = `// ひとつの点群から、別の画像を2枚出力
void draw() {
  clear();
  translate(width/2,height/2);
  blendMode(ADD);
  noStroke();
  for(int i=0;i<pointCount("粒子");i++){
    float x=pointX("粒子",i);
    float y=pointY("粒子",i);
    fill(#AC43FF,80);
    circle(x,y,10);
  }
  outImage("光の粒");
  clear();
  for(int i=0;i<pointCount("粒子");i++){
    float x=pointX("粒子",i);
    float y=pointY("粒子",i);
    fill(#7AFFFF);
    ellipse(x,y,2,7);
    ellipse(x,y,7,2);
  }
  outImage("十字の星");
}`;
var sizes = `// 配列とベクトルを同時に出す
float[] sizes = new float[64];
void draw(){
  float t=TWO_PI*phase;
  for(int i=0;i<64;i++){
    sizes[i]=0.7+0.55*sin(t*2+i*0.41);
  }
  outList("波",sizes);
  outVector("変位",6*cos(t),6*sin(t));
}`;
function graphOf(name, nodes, links, count2 = 48) {
  return {
    version: 1,
    name,
    w: 128,
    h: 128,
    count: count2,
    fps: 24,
    seed: 17,
    nodes: nodes.map((args, i) => makeNode(i + 1, ...args)),
    links
  };
}
function fromSketch(recipe) {
  const g = graphOf(
    recipe.name,
    [
      ["script", 0, 0, recipe.values, recipe.code],
      ["output", 280, 45]
    ],
    [[1, "画像", 2, "画像"]]
  );
  for (const k of ["w", "h", "fps", "seed", "count"]) g[k] = recipe[k];
  return g;
}
var sampleGraphs = extraGraphs(graphOf);
var { groups: effectGroups, other: otherGraphs } = makeEffects(graphOf);
var explosionGraphs = effectGroups.explosions;
var quickGroups = makeStrikes(graphOf);
var sampleGroups = { ...effectGroups, originals: sampleGraphs, ...quickGroups };
var graphExamples = [
  graphOf(
    "星の紋章",
    [
      ["script", 0, 36, { 半径: 43, 頂点: 9 }, starCode],
      ["paint", 265, 155, { 形: "星", 発光: 7 }],
      ["blend", 530, 0],
      ["output", 790, 30]
    ],
    [
      [1, "星の位置", 2, "点群"],
      [1, "星の色", 2, "色"],
      [1, "光の幅", 2, "直径"],
      [1, "画像", 3, "背景"],
      [2, "画像", 3, "前景"],
      [3, "画像", 4, "画像"]
    ]
  ),
  graphOf(
    "光の波紋",
    [
      ["time", 0, 0],
      ["ring", 245, 40, { 個数: 32, 半径: 40 }],
      ["warp", 490, 80, { 強さ: 11, 周波数: 1.18 }],
      ["paint", 730, 0, { 形: "菱形", 色: "#ffb758", 直径: 8, 発光: 7 }],
      ["path", 730, 290, { 色: "#e44c9c", 太さ: 1.8 }],
      ["blend", 985, 150],
      ["output", 1235, 185]
    ],
    [
      [1, "角度", 2, "角度"],
      [2, "点群", 3, "点群"],
      [1, "周期", 3, "位相"],
      [3, "点群", 4, "点群"],
      [3, "点群", 5, "点群"],
      [5, "画像", 6, "背景"],
      [4, "画像", 6, "前景"],
      [6, "画像", 7, "画像"]
    ]
  ),
  graphOf(
    "星屑の渦",
    [
      ["time", 0, 0],
      ["scatter", 0, 242, { 個数: 60, 半径: 53 }],
      ["transform", 258, 150],
      ["script", 520, 116, {}, dust],
      ["blend", 780, 150],
      ["output", 1045, 195]
    ],
    [
      [1, "角度", 3, "角度"],
      [2, "点群", 3, "点群"],
      [3, "点群", 4, "粒子"],
      [4, "光の粒", 5, "背景"],
      [4, "十字の星", 5, "前景"],
      [5, "画像", 6, "画像"]
    ],
    72
  ),
  graphOf(
    "星の格子",
    [
      ["script", 0, 205, {}, sizes],
      ["grid", 0, 0, { 列: 8, 行: 8, 間隔: [13, 13] }],
      ["scale", 255, 30],
      ["transform", 510, 120],
      ["paint", 770, 40, { 形: "星", 色: "#9f80ff", 発光: 6, 直径: 12 }],
      ["output", 1025, 75]
    ],
    [
      [1, "波", 3, "倍率列"],
      [2, "点群", 3, "点群"],
      [3, "点群", 4, "点群"],
      [1, "変位", 4, "移動"],
      [4, "点群", 5, "点群"],
      [5, "画像", 6, "画像"]
    ]
  ),
  graphOf(
    "爆発の輪",
    [
      ["time", 0, 0],
      ["math", 260, 0, { B: 48 }],
      ["ring", 509, 0, { 個数: 12 }],
      ["burst", 510, 250, { 大きさ: 118 }],
      ["instance", 768, 120, { 幅: 35 }],
      ["output", 1025, 160]
    ],
    [
      [1, "進行度", 2, "A"],
      [2, "値", 3, "半径"],
      [1, "進行度", 4, "進行度"],
      [3, "点群", 5, "点群"],
      [4, "画像", 5, "原画"],
      [5, "画像", 6, "画像"]
    ],
    24
  ),
  fromSketch(examples[0]),
  ...sampleGraphs,
  ...Object.values(effectGroups).flat(),
  ...otherGraphs,
  ...Object.values(quickGroups).flat(),
  graphOf("新規グラフ", [["output", 550, 160]], [])
];

// painted-strikes.js
var moves = [
  ["flash", "crescent", "upswing", "cleave", "swallow", "orbit", "twin", "thrust", "cross", "hook"],
  ["jab", "repel", "drive", "hammer", "crush", "uppercut", "parry", "one-two", "split", "pulse"]
];
var paintedStrikes = Object.fromEntries(
  ["quickSlash", "quickHit"].map((key, row) => [
    key,
    quickGroups[key].map(({ name, w, h, count: count2, fps }, index) => {
      const [peak, hint, hold, , , early] = quickPoses[name];
      return {
        key,
        row,
        index,
        name,
        w,
        h,
        count: count2,
        fps,
        peak,
        hint: moves[row][index] === "hook" ? "紫の鎌が内側へ巻き込む" : hint,
        hold,
        early,
        stroke: moves[row][index],
        layers: row ? ["衝撃の余波", "打点", "火花と破片"] : ["刃の残光", "筆の軌跡", "刃先の光"]
      };
    })
  ])
);
var { min: min2, max: max2, round, abs: abs2, atan2, hypot, PI: PI2 } = Math;
var clamp2 = (n) => min2(1, max2(0, n));
var out = (t) => 1 - (1 - clamp2(t)) ** 2;
var fade = (t) => 1 - clamp2(t) ** 2;
var ctx = () => makeCanvas(128, 128).getContext("2d", { willReadFrequently: true });
function path2(id, x, y) {
  switch (id) {
    case "flash":
    case "thrust":
      return [x, y];
    case "crescent":
      return [atan2(y, x + 51), hypot(x + 51, y)];
    case "upswing":
      return [x - y, x + y];
    case "cleave":
      return [y, x];
    case "swallow":
      return [y < 0 ? x - 47 : 47 - x, y, y < 0 ? 0 : 1];
    case "orbit":
      return [atan2(-x, y), hypot(x, y)];
    case "twin":
      return [y - x, x + y, x + y < 0 ? 0 : 1];
    case "cross":
      return [y, x, abs2(x - y) < abs2(x + y) ? 0 : 1];
    case "hook":
      return [atan2(x + 10, 31 - y), hypot(x + 10, 31 - y)];
  }
}
function blade2(spec, pixels) {
  var _a;
  const { stroke, peak, hold, count: count2 } = spec;
  const parts = [];
  for (const p of pixels) {
    const [u, v, k = 0] = path2(stroke, p.x, p.y);
    if (stroke === "cross" && k === 1 && abs2(p.x - p.y) < 10 && abs2(p.y) < 10) {
      (parts[0] ?? (parts[0] = { lo: Infinity, hi: -Infinity, points: [], widths: [] })).points.push({
        ...p,
        u,
        v
      });
    }
    const part = parts[k] ?? (parts[k] = { lo: Infinity, hi: -Infinity, points: [], widths: [] });
    part.lo = min2(part.lo, u);
    part.hi = max2(part.hi, u);
    p.u = u;
    p.v = v;
    part.points.push(p);
  }
  for (const part of parts) {
    for (const p of part.points) {
      p.u = (p.u - part.lo) / max2(1e-3, part.hi - part.lo);
      const bin = round(39 * p.u);
      const span = (_a = part.widths)[bin] ?? (_a[bin] = [Infinity, -Infinity]);
      span[0] = min2(span[0], p.v);
      span[1] = max2(span[1], p.v);
      p.span = span;
    }
    for (const p of part.points) {
      const [a, b] = p.span;
      p.edge = abs2(2 * p.v - a - b) / (b - a + 1);
    }
  }
  const buffers = [ctx(), ctx(), ctx()];
  const tiles = buffers.map((g) => g.createImageData(128, 128));
  const offset = stroke === "twin" ? 1 : stroke === "swallow" ? 3 : stroke === "cross" ? 4 : 0;
  return (layers, i) => {
    const q = clamp2((i - peak - hold) / (count2 - 1 - peak - hold));
    for (const tile2 of tiles) tile2.data.fill(0);
    for (const [k, part] of parts.entries()) {
      const start = k === 1 ? offset : 0;
      const end = parts.length === 1 || k === 1 ? peak : stroke === "cross" ? spec.early : peak - offset;
      const h = clamp2((i - start + 0.7) / (end - start + 0.7));
      if (!h) continue;
      const head = h * (1.52 - 0.52 * h);
      const exit = parts.length === 2 && k === 0 ? clamp2(q * 1.36) : q;
      const tail = exit * (1.2 - 0.2 * exit);
      const width = 1 - 0.95 * exit ** 1.35;
      for (const { u, edge, color: color2, j } of part.points) {
        const reach = head - u;
        if (reach < 0) continue;
        const tip = h === 1 ? 1 : clamp2(12 * reach - 1.35 * edge + 0.22);
        const bank = clamp2(9 * (width - edge) + 1);
        const sweep = clamp2(7 * (u - tail) + 1 - 2 * edge * min2(exit * 6, 1));
        const opacity = bank * tip * sweep * fade(exit);
        const glint = clamp2(1 - abs2(reach - 0.07) / 0.135) * (1 - exit);
        const trace = 0.32 * tip * fade(exit) * clamp2(5 * (u - tail + 0.29)) * clamp2(exit * 12) * (1 - opacity);
        if (trace > 0) {
          tiles[0].data.set(color2, j);
          tiles[0].data[j + 3] = round(color2[3] * trace);
        }
        if (!opacity) continue;
        const d = tiles[1].data;
        d.set(color2, j);
        d[j + 3] = round(color2[3] * opacity);
        if (glint > 0) {
          const light = tiles[2].data;
          light[j] = light[j + 1] = light[j + 2] = 255;
          light[j + 3] = round(165 * glint * opacity * color2[3] / 255);
        }
      }
    }
    tiles.forEach((tile2, n) => {
      buffers[n].putImageData(tile2, 0, 0);
      layers[n].drawImage(buffers[n].canvas, -64, -64 + (n === 0 ? round(3 * q) : 0));
    });
  };
}
function partsOf(pixels, group) {
  const pieces = [];
  for (const p of pixels) {
    const k = group(p), piece = pieces[k] ?? (pieces[k] = { g: ctx(), x: 0, y: 0, m: 0 });
    piece.buf ?? (piece.buf = piece.g.createImageData(128, 128));
    piece.buf.data.set(p.color, p.j);
    const weight = p.color[3];
    piece.m += weight;
    piece.x += p.x * weight;
    piece.y += p.y * weight;
  }
  return pieces.map(({ g, x, y, m, buf }) => {
    g.putImageData(buf, 0, 0);
    return { image: g.canvas, x: x / m, y: y / m };
  });
}
function draw(g, part, x = 0, y = 0, sx = 1, sy = sx, turn = 0, alpha = 1) {
  if (!part || alpha <= 0 || sx <= 0 || sy <= 0) return;
  g.save();
  g.translate(part.x + x, part.y + y);
  g.rotate(turn);
  g.scale(sx, sy);
  g.globalAlpha = clamp2(alpha);
  g.drawImage(part.image, -64 - part.x, -64 - part.y);
  g.restore();
}
function impact2(spec, pixels, original) {
  const { stroke, peak, hold, count: count2 } = spec;
  const center = { image: original, x: 0, y: 0 };
  const split = {
    repel: ({ r }) => Number(r > 25),
    drive: ({ x }) => Number(x < -6),
    hammer: ({ x, y }) => abs2(x) < 9 + (31 - y) * 0.46 ? 0 : x < 0 ? 1 : 2,
    uppercut: ({ x, y }) => abs2(x) < max2(0, (46 - y) * 0.22) ? 0 : x < 0 ? 1 : 2,
    parry: ({ x, y }) => Math.floor(clamp2((atan2(y - 43, x + 40) + 1.57) / 1.58) * 4.99),
    "one-two": ({ x, y }) => Number(x - y > 0),
    split: ({ x, y, r }) => r < 14 ? 0 : 1 + Number(x > 0) + 2 * Number(y > 0),
    pulse: ({ x, y }) => abs2(x) + 1.4 * abs2(y) < 25 ? 0 : 1 + Number(x > 0)
  };
  const pieces = partsOf(
    pixels,
    split[stroke] ?? (({ x, y }) => Math.floor((atan2(y, x) + PI2) * 4 / PI2) % 8)
  );
  const halo2 = ctx();
  halo2.drawImage(original, 0, 0);
  halo2.globalCompositeOperation = "source-in";
  halo2.fillStyle = "white";
  halo2.fillRect(0, 0, 128, 128);
  const white2 = { ...center, image: halo2.canvas };
  return ([back, body, front], i) => {
    const a = clamp2((i + 0.4) / (peak + 0.4));
    const q = clamp2((i - peak - hold) / (count2 - 1 - peak - hold)), e = out(q);
    const s = out(a), strength = fade(q), blink = clamp2(1 - 4 * q);
    if (stroke === "one-two") {
      const t = clamp2((i + 0.5) / (spec.early + 0.5)), u = clamp2((i - spec.early) / (peak - spec.early));
      const v = out(clamp2((i - peak + 3) / 3));
      draw(
        back,
        pieces[0],
        12 * (1 - t) - 7 * e,
        -10 * (1 - t) + 4 * e,
        t * (1 - 0.28 * u - 0.68 * e),
        t * (1 - 0.28 * u - 0.68 * e),
        -0.24 * e,
        (1 - 0.32 * u) * fade(q * 1.5)
      );
      draw(
        body,
        pieces[1],
        -18 * (1 - v) + 8 * e,
        15 * (1 - v) - 5 * e,
        v * (1 - 0.82 * e),
        v * (1 - 0.82 * e),
        0.3 * e,
        strength
      );
      if (v === 1) draw(front, pieces[1], 0, 0, 1 + 0.14 * e, 1 + 0.14 * e, 0, 0.48 * blink);
      return;
    }
    if (stroke === "split" || stroke === "parry") {
      const fan = stroke === "parry";
      pieces.forEach((p, k) => {
        const x = p.x + (fan ? 40 : 0), y = p.y - (fan ? 43 : 0);
        const sign = k % 2 ? -1 : 1;
        const expand = fan ? 0.18 : 0.58;
        const t = (s - 1) * 0.79 + expand * e;
        const size = (0.25 + 0.75 * s) * (1 - 0.83 * q);
        if (!fan && k === 0) draw(body, p, 0, 0, s * blink);
        else
          draw(
            k % 2 ? front : back,
            p,
            x * t + sign * 3 * q,
            y * t + (fan ? 5 : 17) * q * q,
            size,
            size,
            sign * e * (fan ? 0.23 : 1.63),
            strength
          );
      });
      if (fan) draw(body, white2, 0, 0, 1, 1, 0, 0.42 * blink * s ** 8);
      return;
    }
    if (stroke === "repel" || stroke === "pulse") {
      const ring3 = stroke === "repel";
      draw(body, pieces[0], 0, 0, s * blink, s * blink, ring3 ? 0.8 * e : 0);
      const scale = s * (1 + (ring3 ? 0.29 : 0.07) * e);
      for (let k = 1; k < pieces.length; k++) {
        draw(
          back,
          pieces[k],
          ring3 ? 0 : (k === 1 ? -4 : 4) * e,
          0,
          scale,
          ring3 ? scale : s * (1 - 0.84 * e),
          ring3 ? 0.76 * e : 0,
          (1 - 0.58 * q) * strength
        );
      }
      draw(front, white2, 0, 0, 1, 1, 0, 0.33 * s ** 9 * blink);
      return;
    }
    if (stroke === "drive") {
      draw(
        back,
        pieces[1],
        -7 * (1 - s) + 42 * e,
        0,
        0.86 + 0.14 * s - 0.48 * e,
        s * (1 - 0.91 * e),
        0,
        fade(q * 1.25)
      );
      draw(
        body,
        pieces[0],
        -47 * (1 - s) + 14 * e,
        0,
        s * (1 - 0.61 * e),
        s * (1 - 0.86 * e),
        0,
        strength
      );
    } else if (stroke === "hammer" || stroke === "uppercut") {
      const up = stroke === "uppercut", cy = up ? 39 : 27, direction = up ? -1 : 1;
      const sx = s * (1 + (up ? -0.77 : 0.17) * e), sy = (0.36 + 0.64 * s) * (1 - (up ? 0.64 : 0.93) * e);
      if (q === 0) {
        draw(body, center, 0, (1 - sy) * cy - 30 * (1 - s) * direction, sx, sy, 0, s);
      } else {
        const main = pieces[0];
        draw(body, main, 0, (1 - sy) * (cy - main.y) - (up ? 43 : 0) * e, sx, sy, 0, fade(1.3 * q));
        for (const k of [1, 2]) {
          const sign = k === 1 ? -1 : 1;
          draw(
            back,
            pieces[k],
            sign * (up ? 21 : 25) * e,
            (up ? -34 : -11) * e + 9 * q * q,
            1 - 0.75 * q,
            1 - 0.9 * q,
            sign * 0.53 * e,
            strength
          );
        }
      }
    } else {
      const big = stroke === "crush";
      if (q === 0) draw(body, center, 0, 0, s, s, (1 - s) * -0.31);
      else {
        draw(body, center, 0, 0, 1 - 0.83 * e, 1 - 0.83 * e, 0.27 * e, clamp2(1 - 2.5 * q));
        pieces.forEach((p, k) => {
          const dist = hypot(p.x, p.y) || 1;
          const fly = (big ? 30 : 34) * e;
          const size = 1 - 0.92 * e;
          draw(
            back,
            p,
            p.x / dist * fly,
            p.y / dist * fly,
            size,
            size,
            (k % 2 ? 1 : -1) * q * 0.54,
            strength
          );
        });
      }
    }
    draw(front, white2, 0, 0, 1, 1, 0, 0.29 * blink * s ** 16);
  };
}
function preparePaintedStrike(original, spec) {
  const source = original.getContext("2d").getImageData(0, 0, 128, 128).data;
  const pixels = [];
  for (let j = 0; j < source.length; j += 4) {
    if (!source[j + 3]) continue;
    const x = j / 4 % 128 - 64, y = Math.floor(j / 512) - 64;
    pixels.push({ j, x, y, r: hypot(x, y), color: source.subarray(j, j + 4) });
  }
  const animate = spec.row === 0 ? blade2(spec, pixels) : impact2(spec, pixels, original);
  return { spec, original, animate };
}

// image-effects.js
var families = [
  [
    "explosions",
    ["衝撃波", "爆炎", "火の粉"],
    [
      ["bloom", "紅蓮の火球", "中心から膨らみ、煙に変わる", 12],
      ["corona", "環状爆発", "爆心が抜け、外周まで燃え抜く", 14],
      ["geyser", "地雷噴火", "土塊を巻き上げる火柱", 13],
      ["cap", "大爆煙", "幹が伸びて煙の傘が広がる", 18],
      ["spike", "閃光爆破", "白い閃光から放射状に炸裂", 9],
      ["jet", "噴進爆風", "右へ突き抜ける爆風", 13],
      ["soot", "黒煙爆発", "噴煙の割れ目に赤い火が走る", 15],
      ["cascade", "三連誘爆", "左下から奥へ連続点火", 21],
      ["drill", "螺旋爆炎", "火を巻き上げる上昇流", 17],
      ["sun", "日輪爆破", "圧縮した光が二重に破裂", 17]
    ]
  ],
  [
    "lightning",
    ["放電", "雷光", "火花"],
    [
      ["fork", "紫電落とし", "枝分かれして地面を撃つ", 10],
      ["rail", "雷走", "左端から走る横放電", 11],
      ["ball", "球雷", "帯電した球から外へ飛び火", 16],
      ["twin", "双雷", "左右の雷が一点に落ちる", 14],
      ["loop", "雷輪", "環を一周して再放電", 17],
      ["root", "逆さ稲妻", "根元から枝先へ駆け上がる", 12],
      ["rain", "雷雲招来", "雲の下を順に落雷が移動", 19],
      ["coil", "螺旋雷柱", "二筋の電流が絡んで昇る", 14],
      ["nova", "金雷八方", "中心から八方へ走る金の雷", 10],
      ["bars", "雷牢", "上下の輪を雷の格子で結ぶ", 18]
    ]
  ],
  [
    "frost",
    ["冷気", "氷晶", "氷片"],
    [
      ["fan", "氷槍扇", "中央から扇状に立ち上がる", 17],
      ["drop", "氷柱墜落", "空中で凍結してから落下", 17],
      ["flake", "六花結晶", "六本の枝を伸ばして回転", 19],
      ["globe", "凍結核", "結氷した球体が砕け散る", 19],
      ["wall", "氷壁", "端から順にせり上がる五本柱", 20],
      ["twister", "雪嵐", "雪と破片を吸い上げる渦", 16],
      ["breath", "氷結吐息", "冷気の塊が右へ広がる", 15],
      ["wreath", "氷輪", "氷の穂先が環を描いて開く", 18],
      ["burst", "氷晶爆砕", "破片が放射状に飛び散る", 11],
      ["surf", "凍波", "氷の波が地表を走る", 16]
    ]
  ],
  [
    "slash",
    ["残像", "刃の軌跡", "切っ先"],
    [
      ["azure", "蒼月斬り", "左上から右下へ振り抜く", 12],
      ["quick", "居合一閃", "水平に抜き、遅れて光る", 9],
      ["cross", "紅十字", "逆方向の二太刀が交差", 19],
      ["claws", "紫爪三連", "三本の爪が時間差で走る", 18],
      ["orbit", "旋風斬", "一周して刃先が追いつく", 19],
      ["jade", "翠の逆袈裟", "右上へ跳ね上がる曲線", 12],
      ["cleave", "真っ向斬り", "上から一直線に両断", 11],
      ["swallow", "燕二段", "上段と下段を往復", 20],
      ["flurry", "乱れ桜", "四方向から連続で斬り込む", 23],
      ["fang", "双牙挟み", "二つの弧が両脇から迫る", 14]
    ]
  ],
  [
    "impact",
    ["衝撃波", "打点", "飛散物"],
    [
      ["jab", "打ち込み", "一点を圧縮して弾き返す", 9],
      ["hook", "横打ち", "左から滑り込み右へ弾く", 12],
      ["upper", "打ち上げ", "下から曲線を描いて打ち上げる", 13],
      ["smash", "岩盤砕き", "真下へ打ち込み岩が跳ねる", 14],
      ["triple", "三点連打", "左右と頭上で三度弾ける", 20],
      ["heavy", "会心打", "一瞬止めて赤い衝撃を放つ", 13],
      ["block", "盾受け", "盾がのけぞり火花を返す", 14],
      ["daze", "気絶星", "衝撃の後を三つの星が巡る", 18],
      ["press", "挟み潰し", "両側から押し込み中心で衝突", 14],
      ["stomp", "震踏", "踏み込んだ足元から土煙が広がる", 15]
    ]
  ]
];
var pictures = Object.fromEntries(
  families.map(([key, layers, items], row) => [
    key,
    items.map(([id, name, hint, peak], index) => ({
      key,
      id,
      name,
      hint,
      peak,
      row,
      index,
      layers,
      w: 128,
      h: 128,
      count: 48,
      fps: row < 3 ? 30 : 60
    }))
  ])
);
var { PI: PI3, sin: sin2, cos: cos2, hypot: hypot2, atan2: atan22, abs: abs3, floor: floor2, round: round2, min: min3, max: max3 } = Math;
var tau2 = PI3 * 2;
var sat = (x) => max3(0, min3(1, x));
var phase2 = (t, a, b) => sat((t - a) / (b - a));
var ease2 = (x) => 1 - (1 - sat(x)) ** 3;
var bell = (x, c, w) => sat(1 - abs3(x - c) / w);
var period = (x) => x - floor2(x);
var ramp = (t, a, b, c, d) => phase2(t, a, b) * (1 - phase2(t, c, d));
function rand(n, k = 0) {
  let v = Math.imul(1531 + n, 374761393) ^ Math.imul(k + 400, 668265263);
  v = Math.imul(v ^ v >>> 13, 1274126177);
  return ((v ^ v >>> 16) >>> 0) / 4294967296;
}
function surface(w = 128, h = 128) {
  const g = makeCanvas(w, h).getContext("2d", { willReadFrequently: true });
  g.imageSmoothingEnabled = false;
  return g;
}
function tile(sheet, row, col) {
  const g = surface();
  g.drawImage(sheet, col * 128, row * 128, 128, 128, 0, 0, 128, 128);
  return g.canvas;
}
function arrival(id, x, y, r, a) {
  const right = (x + 50) / 100, down = (y + 50) / 100, up = 1 - down;
  const diagonal = (x + y + 86) / 172, rising = (x - y + 86) / 172;
  const radial = r / 55, angle = period(a / tau2 + 0.25);
  switch (id) {
    case "geyser":
    case "drill":
    case "root":
    case "coil":
    case "twister":
      return up;
    case "cap":
      return 0.77 * up + 0.23 * abs3(x) / 50;
    case "jet":
    case "rail":
    case "quick":
    case "hook":
    case "breath":
      return right;
    case "soot":
      return 0.58 * radial + 0.42 * up;
    case "cascade":
      return (rising < 0.3 ? 0 : rising < 0.54 ? 0.34 : 0.67) + 0.32 * radial;
    case "fork":
    case "cleave":
    case "drop":
      return down;
    case "twin":
      return 0.76 * down + (x > 0 ? 0.22 : 0);
    case "loop":
    case "orbit":
      return angle;
    case "rain":
      return y < 0 ? 0.07 * down : 0.22 + 0.31 * right + 0.47 * max3(0, y / 42);
    case "bars":
      return 0.74 * down + 0.25 * abs3(x) / 40;
    case "fan":
      return 0.73 * up + 0.25 * abs3(x) / 49;
    case "wall":
      return 0.48 * floor2(sat(right) * 5) / 4 + 0.52 * sat((32 - y) / 64);
    case "wreath":
      return 0.55 * radial + 0.43 * angle;
    case "surf":
      return 0.65 * right + 0.35 * up;
    case "azure":
      return diagonal;
    case "cross":
      return abs3(x - y) < abs3(x + y) ? 0.44 * diagonal : 0.57 + 0.43 * rising;
    case "claws":
      return 0.24 * (x + y < -17 ? 0 : x + y > 16 ? 2 : 1) + 0.52 * (1 - rising);
    case "jade":
      return rising;
    case "swallow":
      return y < 4 - 0.42 * x ? 0.42 * right : 0.56 + 0.44 * (1 - right);
    case "flurry": {
      const lane = abs3(x - y) < 12 ? 0 : abs3(x + y) < 9 ? 3 : abs3(y) < 13 ? 1 : 2;
      return 0.231 * lane + 0.3 * [diagonal, 1 - right, down, rising][lane];
    }
    case "fang":
      return x < 0 ? down : up;
    case "upper":
      return 0.28 * right + 0.72 * up;
    case "smash":
      return hypot2(x, y - 23) / 64;
    case "triple":
      return y < -1 ? 0.65 + 0.32 * hypot2(x, y + 20) / 26 : 0.32 * hypot2(abs3(x) - 22, y - 17) / 26 + (x > 0 ? 0.32 : 0);
    case "block":
      return hypot2(x + 9, y) / 60;
    case "press":
      return 1 - abs3(x) / 50;
    case "stomp":
      return hypot2(x, y * 1.5) / 55;
    default:
      return radial;
  }
}
function fracture(pixels, seed) {
  const seeds = Array.from({ length: 28 }, (_, i) => {
    const angle = i * 2.39996, r = 10 * Math.sqrt(i);
    return { x: cos2(angle) * r, y: sin2(angle) * r, points: [], i };
  });
  for (const p of pixels) {
    let best = Infinity, selected;
    for (const s of seeds) {
      const d = (s.x - p.x) ** 2 + (s.y - p.y) ** 2;
      if (d < best) {
        best = d;
        selected = s;
      }
    }
    selected.points.push(p);
  }
  return seeds.filter((s) => s.points.length).map(({ points: points2, i }) => {
    const xs = points2.map((p) => p.x), ys = points2.map((p) => p.y);
    const x = min3(...xs), y = min3(...ys), w = max3(...xs) - x + 1, h = max3(...ys) - y + 1;
    const g = surface(w, h), pic = g.createImageData(w, h);
    for (const p of points2) pic.data.set(p.color, 4 * ((p.y - y) * w + p.x - x));
    g.putImageData(pic, 0, 0);
    const cx = x + w / 2, cy = y + h / 2, angle = atan22(cy, cx) + 0.36 * (rand(i, seed) - 0.5);
    const speed = 14 + rand(i, seed + 1) * 30, depth = rand(i, seed + 2) - 0.5;
    return {
      image: g.canvas,
      x: cx,
      y: cy,
      vx: speed * cos2(angle),
      vy: speed * sin2(angle) - 24,
      z: depth,
      spin: 6 * (rand(i, seed + 3) - 0.5)
    };
  });
}
function preparePicture(sheet, spec) {
  const { row, index, id } = spec;
  const original = tile(sheet, row, index);
  if (spec.stroke) return preparePaintedStrike(original, spec);
  const source = original.getContext("2d").getImageData(0, 0, 128, 128).data;
  const pixels = [], g = surface(), buffer = g.createImageData(128, 128);
  for (let j = 0; j < source.length; j += 4) {
    if (!source[j + 3]) continue;
    const x = j / 4 % 128 - 64, y = floor2(j / 512) - 64, r = hypot2(x, y), a = atan22(y, x);
    const distance = arrival(id, x, y, r, a);
    const noise2 = 0.5 + 0.2 * sin2(0.31 * x + 0.12 * y) + 0.15 * cos2(0.39 * y - 0.22 * x) + 0.15 * (rand(floor2(x / 3), floor2(y / 3)) - 0.5);
    const roughness = row === 0 ? 0.18 : row === 1 ? 0.09 : row === 2 ? 0.055 : 0.012;
    const u = sat(distance + (noise2 - 0.5) * roughness);
    pixels.push({ x, y, r, a, u, noise: noise2, color: source.subarray(j, j + 4), j });
  }
  const bits = row === 2 || row === 4 && [3, 9].includes(index) ? fracture(pixels, 25 * row + index) : null;
  const stars = id === "daze" ? separateStars(pixels) : null;
  const tips = [];
  if (row === 3)
    for (let k = 0; k < 48; k++) {
      let best = -Infinity;
      for (const p of pixels) {
        const score = p.color[0] + p.color[1] + p.color[2] - 12e3 * abs3(p.u - k / 47);
        if (score > best) {
          best = score;
          tips[k] = p;
        }
      }
    }
  return {
    spec,
    original,
    pixels,
    bits,
    tips,
    stars,
    g,
    buffer,
    extra: [tile(sheet, row, 10), tile(sheet, row, 11)]
  };
}
function sprite(g, src, x = 0, y = 0, s = 1, angle = 0, alpha = 1, sy = s) {
  if (alpha <= 5e-3 || abs3(s) < 2e-3 || abs3(sy) < 2e-3) return;
  g.save();
  g.translate(round2(x), round2(y));
  if (angle) g.rotate(angle);
  g.scale(s, sy);
  g.globalAlpha = sat(alpha);
  g.drawImage(src, -src.width / 2, -src.height / 2);
  g.restore();
}
function streak2(g, x, y, dx, dy, width, color2, alpha) {
  if (alpha <= 0) return;
  g.globalAlpha = sat(alpha);
  g.strokeStyle = color2;
  g.lineWidth = width;
  g.beginPath();
  g.moveTo(round2(x), round2(y));
  g.lineTo(round2(x + dx), round2(y + dy));
  g.stroke();
  g.globalAlpha = 1;
}
function pulse(g, x, y, r, flat, color2, alpha, width = 1.4) {
  if (r < 1 || alpha <= 0) return;
  g.strokeStyle = color2;
  g.lineWidth = width;
  g.globalAlpha = sat(alpha);
  g.beginPath();
  g.ellipse(x, y, r, r * flat, 0, 0, tau2);
  g.stroke();
  g.globalAlpha = 1;
}
function flare(g, x, y, r, color2, level = 1) {
  if (r < 1 || level <= 0) return;
  g.save();
  g.translate(x, y);
  for (let k = 4; k > 0; k--) {
    const a = r * k / 4;
    g.globalAlpha = sat(level * (k === 1 ? 1 : 0.46 / k));
    g.fillStyle = k === 1 ? "#ffffff" : color2;
    g.beginPath();
    g.arc(0, 0, a, 0, tau2);
    g.fill();
  }
  streak2(g, -r * 1.35, 0, r * 2.7, 0, 1.4, "#fffbea", level);
  streak2(g, 0, -r, 0, r * 2, 1, "#fff", level);
  g.restore();
}
function shards(g, art, u, dx = 0, dy = 0) {
  for (const b of art.bits) {
    const depth = 1 / (1 - b.z * u * 0.9), t = u * (1 + b.z * 0.36);
    const size = (1 - phase2(t, 0.28, 1) * 0.78) * depth;
    sprite(
      g,
      b.image,
      dx + (b.x + b.vx * t) * depth,
      dy + (b.y + b.vy * t + 42 * t * t) * depth,
      size,
      b.spin * t,
      1 - phase2(u, 0.28 + b.z * 0.27, 0.99),
      size * cos2(t * b.spin * 1.35)
    );
  }
}
function reveal(art, head = 1, tail = -1, light = 0, erode = 0, hot = false) {
  const { buffer, pixels, g, original } = art;
  if (head >= 1.1 && tail < -0.1 && !light && !erode) return original;
  const d = buffer.data;
  d.fill(0);
  for (const p of pixels) {
    const { j, u, noise: noise2, color: c } = p;
    const front = head - u, back = u - tail;
    if (front < -0.01 || back < 0) continue;
    const burn = noise2 * 0.63 + 0.37 * u - erode;
    if (erode > 0 && burn < 0) continue;
    const rim = front < 0.085 ? 1 - front / 0.085 : back < 0.04 ? 0.55 : 0;
    const f = sat(light + rim * 0.86);
    if (hot && erode > 0) {
      const heat = sat((burn - 0.045) * 4.2);
      d[j] = 64 + (c[0] - 64) * heat;
      d[j + 1] = 42 + (c[1] - 42) * heat;
      d[j + 2] = 68 + (c[2] - 68) * heat;
    } else {
      d[j] = c[0] + (255 - c[0]) * f;
      d[j + 1] = c[1] + (255 - c[1]) * f;
      d[j + 2] = c[2] + (255 - c[2]) * f;
    }
    d[j + 3] = c[3] * sat(front * 30 + 1) * sat(back * 28) * sat(burn * 13);
  }
  g.putImageData(buffer, 0, 0);
  return g.canvas;
}
function explosion([back, body, front], art, t, p) {
  const k = art.spec.index;
  const x = k === 5 ? -36 : k === 7 ? -34 : 0, y = [0, 0, 40, 40, 0, 0, 7, 31, 43, 0][k];
  const grow = phase2(t, 0, p), cool = phase2(t, p, 1);
  const smoke = k === 6, floorShot = [2, 3, 8].includes(k);
  const burst2 = k === 9 ? 0.14 : 0;
  const eye = k === 7 ? [
    [x, y],
    [-12, 10],
    [17, -15]
  ] : [[x, y]];
  for (const [n, [xx, yy]] of eye.entries()) {
    const a = phase2(t, n * 0.131 + burst2, n * 0.131 + burst2 + 0.39);
    const shock = 53 * ease2(a);
    if (floorShot || [1, 4, 9].includes(k)) {
      pulse(
        back,
        xx * (1 - a),
        yy * (1 - a * 0.24),
        shock,
        floorShot ? 0.21 : 1,
        "#ff962d",
        0.74 * (1 - a),
        3 - 2 * a
      );
      pulse(
        back,
        xx * (1 - a),
        yy * (1 - a * 0.24),
        shock * 0.82,
        floorShot ? 0.21 : 1,
        "#fff6a6",
        0.62 * (1 - a)
      );
    } else flare(back, xx, yy, 32 * bell(a, 0.4, 0.42), "#ff9425", 0.85);
    flare(front, xx, yy, 23 * bell(t, n * 0.131 + burst2 + 0.056, 0.105), "#ffab20", 0.95);
  }
  for (let i = 0; i < (smoke ? 13 : 8); i++) {
    const a = tau2 * i / 8 + rand(i, 9), age = phase2(t, 0.16 + 0.4 * rand(i, k + 1), 1);
    const r = ease2(age) * (14 + rand(i, 6) * 18), z = rand(i, 3);
    const dx2 = k === 5 ? -28 + 27 * age : k === 7 ? eye[i % 3][0] : 0;
    const lift = k === 3 ? 42 : k === 8 ? 47 : k === 6 ? 24 : k === 7 ? 18 : 27;
    const baseY = k === 7 ? eye[i % 3][1] : floorShot ? 25 : y * 0.3;
    sprite(
      back,
      art.extra[0],
      dx2 + cos2(a) * r,
      baseY + sin2(a) * r * 0.68 - age * lift,
      (0.14 + z * 0.36) * ease2(age * 1.95),
      a + 0.8 * age,
      (smoke ? 0.92 : 0.68) * ramp(age, 0, 0.13, 0.47, 0.99)
    );
  }
  const launch = ease2(phase2(t, burst2, p));
  const push = 1 + 0.1 * sin2(PI3 * cool);
  let sx = launch * push, sy = sx, dx = 0, dy = -cool * (smoke ? 12 : 6), angle = 0, head = 1.2;
  switch (k) {
    case 0:
      sx *= 1 + 0.04 * sin2(25 * t);
      sy *= 1 - 0.03 * sin2(25 * t);
      break;
    case 1:
      angle = 0.9 * (grow - 1) + cool * 0.32;
      sx = sy = (0.14 + 0.86 * launch) * push;
      break;
    case 2:
    case 3:
    case 8:
      head = 1.13 * grow;
      sy = 0.52 + 0.48 * launch;
      sx = 0.5 + 0.5 * launch;
      dy += 42 * (1 - sy);
      if (k === 3) sx *= 0.64 + 0.36 * ease2(phase2(t, 0.14, p));
      if (k === 8) dx = 3 * sin2(t * 19);
      break;
    case 4:
      sx = sy = push * ease2(phase2(t, 0.025, p));
      angle = -0.19 * (1 - launch);
      break;
    case 5:
      sx = 0.18 + 0.82 * launch;
      sy = 0.22 + 0.78 * launch;
      dx = -40 * (1 - launch) + cool * 16;
      head = 1.12 * grow;
      break;
    case 6:
      sy = launch * (1 + cool * 0.16);
      dy -= cool * 4;
      break;
    case 7:
      sx = sy = 0.9 + 0.1 * grow;
      head = 1.14 * grow;
      break;
    case 9:
      if (t < burst2) {
        sprite(body, art.original, 0, 0, 0.44 - 0.25 * t / burst2, -2 * t, 1);
        flare(front, 0, 0, 11, "#ffce3a");
      } else {
        sx = sy = (0.16 + 0.84 * launch) * push;
        angle = 0.16 * (launch - 1);
      }
      break;
  }
  const hot = bell(t, burst2 + 0.086, 0.12) * 0.8;
  sprite(
    body,
    reveal(art, head, -1, hot, phase2(cool, 0.1, 1) * 0.93, true),
    dx,
    dy,
    sx,
    angle,
    1 - phase2(cool, 0.42, 0.98),
    sy
  );
  if (k === 1) pulse(front, 0, 0, 14 * grow + 39 * cool, 1, "#ffdf6e", bell(t, 0.32, 0.35));
  if (k === 9) pulse(front, 0, 0, 58 * ease2(phase2(t, 0.28, 0.82)), 0.32, "#fff2ac", bell(t, 0.48, 0.27), 2);
  if (k === 4 || k === 9) flare(front, 0, 0, 27 * bell(t, p, 0.18), "#ffe244");
  for (let i = 0; i < 32; i++) {
    const [xx, yy] = eye[i % eye.length], age = phase2(t, burst2 + i % eye.length * 0.131 + rand(i, k) * 0.12, 0.77 + 0.23 * rand(i, 18));
    const a = floorShot ? -PI3 * rand(i, 5) : k === 5 ? (rand(i, k) - 0.5) * 1.85 : tau2 * rand(i, k + 12);
    const speed = (floorShot || k === 5 ? 92 : 62) * (0.46 + 0.54 * rand(i, 7)), r = speed * (1 - (1 - age) ** 2);
    const px = xx + r * cos2(a), py = yy + r * sin2(a) + age ** 2 * (floorShot ? 44 : 18);
    const visible = ramp(age, 0, 0.12, 0.51, 0.99) * ramp(t, 0, 0.11, 0.8, 1);
    const trail = t < p + 0.12 ? back : front;
    if (i % 4 === 0) sprite(trail, art.extra[1], px, py, 0.14 * (1 - age * 0.82), a + PI3 / 4, visible);
    else
      streak2(
        trail,
        px,
        py,
        -cos2(a) * (1 - age) * 6,
        -sin2(a) * (1 - age) * 6,
        1 + rand(i, 1),
        i % 3 ? "#ffb22e" : "#fffaae",
        visible
      );
  }
}
function electric([back, body, front], art, t, p) {
  const k = art.spec.index;
  const x = [0, 42, 0, 0, 0, 0, 0, 0, 0, 0][k], y = [44, 0, 0, 36, 0, 43, 37, 41, 0, 34][k];
  const charge = phase2(t, 0, p), late = phase2(t, p, 1), wave = sin2(28 * t), full = 1 - phase2(t, 0.62, 1);
  const gold2 = k === 6 || k === 8, hue = gold2 ? "#ffbf32" : k === 9 ? "#b579ff" : "#4ccbff";
  const flashes = bell(t, p, 0.079) + 0.89 * bell(t, p + 0.19, 0.052) + 0.65 * bell(t, 0.764, 0.065);
  const flicker = 0.79 + 0.21 * cos2(62 * t + k);
  const idle = k === 2 || k === 4 || k === 8;
  const end = phase2(t, 0.68, 0.98);
  let turn = 0, size = 1, sx = 1, dx = 0, dy = 0;
  if (idle) {
    size = (0.18 + 0.82 * ease2(charge)) * (1 + 0.04 * wave + 0.07 * late);
    turn = k === 2 ? 3.6 * t : k === 4 ? -0.8 * t : 0.2 * late;
    pulse(back, 0, 0, 56 * ease2(phase2(t, p * 0.44, p + 0.32)), 1, hue, full * 0.6 * flicker);
  } else {
    const u = phase2(t, p - 0.05, p + 0.46);
    pulse(back, x * (1 - u * 0.22), y, 42 * ease2(u), 0.23, hue, 1 - u);
    if (k === 1) dx = -7 * (1 - charge) + 6 * late;
    if (k === 3) sx = 0.76 + 0.24 * ease2(charge);
    if (k === 7) sx = 1 + sin2(t * 31) * 0.15;
    if (k === 9) {
      sx = 0.3 + 0.7 * ease2(charge);
      pulse(back, 0, -36, 35 * sx, 0.25, hue, full * 0.7);
    }
  }
  const fade2 = phase2(t, 0.56, 0.98);
  const head = 1.11 * charge;
  const tail = k === 6 ? -0.2 : 1.14 * end - 0.1;
  const alpha = full * (0.62 * flicker + 0.31 * sat(flashes) + 0.25);
  const lit = reveal(art, head, tail, 0.28 * flashes);
  if (t > p && k !== 6) {
    const revisit = period((t - p) * 5.3);
    sprite(
      back,
      lit,
      dx + (revisit - 0.5) * 13,
      dy,
      size * sx,
      turn + 0.05,
      full * 0.38 * (1 - revisit),
      size
    );
  }
  sprite(body, lit, dx, dy, size * sx, turn, alpha, size);
  if (k === 6) {
    for (let i = 0; i < 3; i++) {
      const q = phase2(t, 0.23 + 0.14 * i, 0.38 + 0.14 * i);
      flare(front, -30 + i * 30, 34, 14 * sin2(q * PI3), hue);
    }
  } else if (k === 4 || k === 7) {
    for (let i = 0; i < 2; i++) {
      const a = tau2 * (1.7 * t + i / 2);
      sprite(
        front,
        art.extra[0],
        cos2(a) * (k === 4 ? 39 : 17),
        k === 4 ? sin2(a) * 38 : 43 - period(1.95 * t + i / 2) * 86,
        0.21 + 0.14 * flashes,
        a,
        full
      );
    }
  } else flare(front, x, y, 18 * flashes, hue);
  for (let i = 0; i < 14; i++) {
    const a = tau2 * rand(i, k + 1), age = phase2(t, rand(i, k + 18) * 0.57, 0.82 + 0.18 * rand(i, 14));
    const radius = idle ? 22 + 34 * age : 10 + 28 * age;
    const px = x * (1 - age * 0.24) + radius * cos2(a), py = y * 0.52 + radius * sin2(a);
    const spark = bell(period(t * 3.6 + rand(i, 17)), 0.5, 0.32);
    sprite(
      i % 3 ? back : front,
      art.extra[i % 2],
      px,
      py,
      0.12 + 0.17 * spark,
      a + 0.3 * wave,
      full * phase2(age, 0, 0.12) * spark
    );
  }
  if (k === 5 || k === 0 || k === 1 || k === 3) {
    const u = k === 5 ? 1 - charge : charge;
    sprite(
      front,
      art.extra[0],
      k === 1 ? u * 92 - 46 : 0,
      k === 1 ? 0 : u * 88 - 44,
      0.27 + 0.13 * flashes,
      0,
      sat(1.3 - charge) * full
    );
  }
}
function frost3([back, body, front], art, t, p) {
  const k = art.spec.index;
  const ground2 = [0, 4, 5, 9].includes(k), floorY = k === 4 ? 29 : k === 9 ? 26 : 43;
  const grow = phase2(t, 0, p), bloom = ease2(grow), impact3 = k === 1 ? 0.55 : k === 8 ? 0.35 : k === 6 ? 0.58 : 0.64;
  const travel = phase2(t, impact3, 1);
  let x = 0, y = 0, s = 1, rot = 0, head = 1.14 * grow;
  if (ground2) pulse(back, 0, floorY, 54 * bloom, 0.2, "#73f4ff", ramp(t, 0, 0.14, 0.55, 0.82), 2);
  switch (k) {
    case 1:
      y = -17 * (1 - bloom) + 20 * phase2(t, p, impact3) ** 2;
      s = 0.61 + 0.39 * bloom;
      break;
    case 2:
      rot = 1.35 * (t - p);
      s = 0.3 + 0.7 * bloom;
      break;
    case 3:
      rot = 0.32 * (t - p);
      s = 0.18 + 0.82 * bloom;
      break;
    case 5:
      x = 4 * sin2(17 * t);
      break;
    case 6:
      x = -13 * (1 - bloom) + 10 * phase2(t, p, impact3);
      break;
    case 7:
      s = 0.56 + 0.44 * bloom;
      rot = -1.6 * (t - p);
      break;
    case 8:
      s = 0.12 + 0.88 * bloom;
      head = 1.15;
      break;
    case 9:
      x = -10 * (1 - bloom);
      break;
  }
  for (let i = 0; i < 9; i++) {
    const age = phase2(t, 0.38 * rand(i, k), 0.82 + 0.18 * rand(i, 16)), a = tau2 * rand(i, 13) + 0.56 * age;
    const r = (0.43 + 0.5 * rand(i, 0)) * 48 * ease2(age);
    sprite(
      back,
      art.extra[1],
      k === 6 ? age * 80 - 42 : cos2(a) * r,
      ground2 ? floorY - 8 * age : sin2(a) * r,
      0.19 + 0.23 * age,
      a,
      0.49 * sin2(PI3 * age)
    );
  }
  if (t <= impact3) {
    sprite(body, reveal(art, head, -1, 0.42 * bell(t, impact3, 0.044)), x, y, s, rot);
    const q = phase2(t, p - 0.02, impact3);
    if (q > 0 && q < 1) {
      body.save();
      body.globalCompositeOperation = "source-atop";
      body.fillStyle = "#f8ffffa6";
      body.rotate(0.37);
      body.fillRect(round2(q * 130) - 65, -70, 6, 140);
      body.restore();
    }
  } else {
    body.save();
    body.translate(x, y);
    body.rotate(rot);
    shards(body, art, ease2(travel * 0.68));
    body.restore();
  }
  for (let i = 0; i < 24; i++) {
    const age = phase2(t, 0.44 * rand(i, 32), 0.75 + 0.25 * rand(i, 11));
    const a = tau2 * i / 24 + (k === 5 ? 11 : 1.5) * age;
    const r = k === 5 ? 6 + 41 * age : 16 + 38 * age;
    const dx = k === 6 ? age * 108 - 54 : r * cos2(a);
    const dy = k === 5 ? 48 - age * 100 : k === 6 ? sin2(a) * 22 : sin2(a) * r;
    const alpha = sin2(PI3 * age) * (0.6 + 0.4 * sin2(22 * age + i));
    if (i % 3 === 0) sprite(front, art.extra[0], dx, dy, 0.063 + 0.094 * rand(i, 7), a, alpha);
    else flare(front, dx, dy, (3 + 4 * rand(i, 9)) * alpha, "#9ceaff", alpha);
  }
  flare(
    front,
    k === 6 ? 32 : 0,
    ground2 ? floorY : k === 1 ? 44 : 0,
    23 * bell(t, impact3, 0.076),
    "#8eeeff"
  );
}
function cut([back, body, front], art, t, p) {
  const k = art.spec.index;
  const hue = [
    "#5be6ff",
    "#ffda36",
    "#ff5830",
    "#d767ff",
    "#39eacf",
    "#92ff55",
    "#317eff",
    "#ffbf33",
    "#ff67cb",
    "#659cff"
  ][k];
  const travel = phase2(t, 0, p);
  const head = 1.09 * travel;
  const tail = 1.35 * phase2(t, p * 0.8, 0.86) - 0.16;
  const late = phase2(t, p, 1);
  const rot = k === 4 ? 1.4 * (t - p) : 0;
  const x = k === 1 ? late * 8 : 0, y = k === 6 ? late * 10 : 0;
  const w = k === 9 ? 1.14 - travel * 0.14 - late * 0.55 : 1;
  const ghost = reveal(art, head, tail - 0.14);
  const a = 1 - phase2(t, p, 0.86);
  sprite(back, ghost, x - 6 * late, y + 7 * late, w * 1.05, rot - 0.055, 0.4 * a, 1.03);
  const img = reveal(art, head, tail, 0.33 * bell(t, p, 0.072));
  sprite(body, img, x, y, w, rot, 1 - phase2(t, p + 0.05, 0.83), 1);
  if (k === 1) flare(front, 0, 0, 12 * bell(t, 0.42, 0.13), hue);
  if (k === 2 || k === 8 || k === 9) flare(front, 0, 0, 19 * bell(t, p, 0.105), hue);
  for (let i = 0; i < 34; i++) {
    const start = p * (0.02 + 0.9 * rand(i, k)), age = phase2(t, start, start + 0.33 + 0.25 * rand(i, 7));
    if (age <= 0 || age >= 1) continue;
    const b = art.tips[floor2(48 * start / p)];
    if (!b) continue;
    const angle = tau2 * rand(i, 22), length = (8 + 19 * rand(i, 8)) * age;
    const ax = b.x + length * cos2(angle), ay = b.y + length * sin2(angle) + 9 * age * age;
    if (i % 4 === 0) sprite(front, art.extra[0], ax, ay, 0.07 + 0.095 * (1 - age), angle, 1 - age);
    else streak2(front, ax, ay, 5 * cos2(angle) * (1 - age), 5 * sin2(angle) * (1 - age), 1.2, hue, 1 - age);
  }
  if (travel < 1) {
    const tip = art.tips[floor2(travel * 48)];
    if (tip) sprite(front, art.extra[0], tip.x, tip.y, 0.3, rot, 0.94);
  }
  if (k === 5 || k === 0 || k === 7 || k === 3) {
    const d = k === 0 ? 0.98 : k === 3 ? -0.27 : 0;
    sprite(back, art.extra[1], -3, late * 16, 1.05, d, 0.54 * bell(t, p + 0.14, 0.21));
  }
  for (let i = 0; i < 11; i++) {
    const u = phase2(t, p + 0.17 * rand(i, k), 0.82 + 0.18 * rand(i, 8)), b = art.tips[i * 4 + 3];
    if (b) flare(front, b.x + sin2(i) * u * 13, b.y + u * u * 21, 4 * sin2(u * PI3), hue, 0.8);
  }
}
function separateStars(pixels) {
  const centers = [
    [-2, -22],
    [32, 4],
    [-31, 19]
  ];
  const shapes = centers.map(() => surface()), orbit = surface();
  const targets = [...shapes, orbit], buffers = targets.map((g) => g.createImageData(128, 128));
  for (const { x, y, j, color: color2 } of pixels) {
    const which = centers.findIndex(([cx, cy]) => hypot2(x - cx, y - cy) < 16);
    buffers[which < 0 ? 3 : which].data.set(color2, j);
  }
  targets.forEach((g, i) => g.putImageData(buffers[i], 0, 0));
  return { centers, orbit: orbit.canvas, shapes: shapes.map((g) => g.canvas) };
}
function dizzy([back, body, front], art, t, p) {
  const { centers, orbit, shapes } = art.stars;
  const grow = ease2(t / 0.18), alpha = 1 - phase2(t, 0.68, 0.98), turn = (t - p) * tau2 * 1.33;
  const y0 = 6 - 16 * ease2(t * 0.92);
  sprite(back, orbit, 0, y0, grow, 0, alpha * (0.55 + 0.35 * cos2(5 * turn)));
  for (const [i, [x, y]] of centers.entries()) {
    const a = atan22((y + 0.24 * x) / 24, x / 39) + turn;
    const px = 39 * cos2(a) * grow, py = 24 * sin2(a) * grow - 0.24 * px + y0;
    const scale = grow * (0.98 + 0.19 * sin2(a));
    body.save();
    body.translate(px, py);
    body.rotate(turn * 0.6);
    body.scale(scale, scale);
    body.globalAlpha = alpha;
    body.drawImage(shapes[i], -64 - x, -64 - y);
    body.restore();
    flare(front, px, py, 10 * max3(0, cos2(3 * a)) ** 4, "#ffda35", alpha);
  }
}
function hit([back, body, front], art, t, p) {
  const k = art.spec.index;
  const [x, y] = [
    [0, 0],
    [31, 0],
    [11, -22],
    [0, 21],
    [0, -18],
    [0, 4],
    [-8, 0],
    [0, 0],
    [0, 0],
    [0, 9]
  ][k];
  const ground2 = k === 3 || k === 9, heavy = k === 5 || ground2;
  const gold2 = k === 6 ? "#63dfff" : k === 5 ? "#ff3041" : "#ffb929";
  const charge = phase2(t, 0, p), q = phase2(t, p, 1);
  const power = ease2(charge);
  const targets = k === 4 ? [
    [-20, 14, 0.09],
    [20, 14, 0.24],
    [0, -17, p]
  ] : [[x, y, p]];
  for (const [cx, cy, start] of targets) {
    const j = phase2(t, start - 0.1, start + 0.32);
    pulse(
      back,
      cx * (1 - j * 0.4),
      cy,
      55 * ease2(j),
      ground2 ? 0.28 : 1,
      gold2,
      ramp(j, 0, 0.1, 0.24, 1),
      3 - 2 * j
    );
    if (k !== 7) flare(front, cx, cy, 15 * bell(t, start, 0.082), gold2, 0.9);
  }
  let sx = 0.14 + 0.86 * power, sy = sx, dx = 0, dy = 0, rot = 0, head = 1.11 * charge, alpha = 1 - phase2(q, 0.14, 0.71);
  switch (k) {
    case 0:
      dx = -14 * (1 - charge) + q * 8;
      sy *= 1 + 0.12 * bell(t, p, 0.115);
      break;
    case 1:
      dx = -27 * (1 - charge) + q * 16;
      sy = 1;
      break;
    case 2:
      dy = 20 * (1 - power) - q * 17;
      rot = -0.15 * (1 - power);
      break;
    case 3:
    case 9:
      sx = power;
      sy = 0.38 + 0.62 * power;
      dy = (1 - sy) * 22;
      break;
    case 4:
      sx = sy = 1;
      head = 1.17 * charge;
      break;
    case 5:
      sx = sy = charge < 0.48 ? 0.21 : 0.6 + 0.4 * ease2((charge - 0.48) * 2);
      rot = 0.035 * sin2(76 * t);
      break;
    case 6:
      dx = 9 * bell(t, p + 0.05, 0.11);
      sx = 1 - 0.22 * bell(t, p + 0.045, 0.098);
      sy = 1;
      head = 1.2 * ease2(charge);
      break;
    case 7:
      dizzy([back, body, front], art, t, p);
      return;
    case 8:
      sx = 1.15 - 0.15 * power - 0.26 * bell(t, p + 0.07, 0.1);
      sy = 0.58 + 0.42 * power;
      break;
  }
  if (ground2 && q > 0.14) shards(body, art, phase2(q, 0.14, 0.98));
  else {
    if ([1, 2, 8].includes(k))
      sprite(back, art.original, dx - 4, dy + 4, sx * 1.12, rot, 0.26 * bell(t, p, 0.21), sy * 0.94);
    sprite(
      body,
      reveal(art, head, -1, 0.36 * bell(t, p, 0.054), ground2 ? 0 : phase2(q, 0.24, 0.87) * 0.8),
      dx,
      dy,
      sx,
      rot,
      ground2 ? 1 : alpha,
      sy
    );
  }
  for (let i = 0; i < (heavy ? 30 : 21); i++) {
    const [cx, cy, start] = targets[i % targets.length];
    const u = phase2(t, start - 0.064 + 0.08 * rand(i, k + 4), 0.71 + 0.29 * rand(i, k + 6));
    if (u <= 0 || u >= 1) continue;
    const angle = ground2 ? -PI3 * rand(i, 4) : k === 1 ? PI3 + 2.9 * (rand(i, 7) - 0.5) : k === 2 ? PI3 / 2 + 2.1 * (rand(i, 2) - 0.5) : tau2 * rand(i, 5);
    const speed = (ground2 ? 87 : 61) * (0.48 + 0.56 * rand(i, 39));
    const r = u * speed * (1.9 - 0.95 * u), vx = cos2(angle), vy = sin2(angle);
    const px = cx + r * vx, py = cy + r * vy + (ground2 ? 69 : 16) * u * u;
    const alpha2 = ramp(u, 0, 0.08, 0.38, 1);
    const sparks2 = u < 0.19 ? back : front;
    if (ground2 && i % 2 === 0)
      sprite(sparks2, art.extra[0], px, py, 0.06 + 0.15 * rand(i, 7), angle + u * 4, alpha2);
    else if (ground2 && i % 3 === 0)
      sprite(back, art.extra[1], px * 0.72, 24 - u * 23, 0.1 + 0.31 * ease2(u), angle, 0.75 * alpha2);
    else {
      streak2(sparks2, px, py, -vx * 12 * (1 - u), -vy * 12 * (1 - u), 2.1 * (1 - u) + 0.7, gold2, alpha2);
      streak2(sparks2, px, py, -vx * 4 * (1 - u), -vy * 4 * (1 - u), 1, "#fff", alpha2);
    }
  }
}
var animation = [explosion, electric, frost3, cut, hit];
var feather;
function edgeMask() {
  const g = surface(), pixels = g.createImageData(128, 128);
  for (let y = 0; y < 128; y++)
    for (let x = 0; x < 128; x++) {
      const d = min3(x, y, 127 - x, 127 - y);
      pixels.data[(y * 128 + x) * 4 + 3] = round2(255 * phase2(d, 1, 10));
    }
  g.putImageData(pixels, 0, 0);
  return g.canvas;
}
function paint(contexts, art, i) {
  for (const g of contexts) {
    g.setTransform(1, 0, 0, 1, 0, 0);
    g.clearRect(0, 0, 128, 128);
    g.translate(64, 64);
  }
  const { row, peak, count: count2 } = art.spec;
  if (i === count2 - 1) return;
  if (art.animate) art.animate(contexts, i);
  else animation[row](contexts, art, i / (count2 - 1), peak / (count2 - 1));
  feather ?? (feather = edgeMask());
  for (const g of contexts) {
    g.save();
    g.globalCompositeOperation = "destination-in";
    g.drawImage(feather, -64, -64);
    g.restore();
  }
}
function picturePreview(art) {
  const layers = [surface(), surface(), surface()];
  return (i) => {
    paint(layers, art, i);
    const g = surface();
    for (const layer of layers) g.drawImage(layer.canvas, 0, 0);
    return g.canvas;
  };
}

// strike-preview.js
var dummy = [
  "    oo       oo    ",
  "    oco     oco    ",
  "   oobbooooobboo   ",
  "  ooccccccbbbbboo  ",
  " oocccccccbbbbbao  ",
  " occccbbbbbbbbbao  ",
  "occcbbbbbbbbbbbaao ",
  "ocbbbbbbbbbbbbbbao ",
  "obbbboobbbboobbbao ",
  "obbbbwwbbbbwwbbaao ",
  "oabbbwwbbbbwwbbaao ",
  "oaabbbbbbbbbbbaaao ",
  " oaabbbbbbbbaaaao  ",
  "  oaaaaaaaaaaaao   ",
  "   oooooooooooo    ",
  "   obbao   oabbo   ",
  "   ooooo   ooooo   "
];
var fills = { o: "#1b223a", a: "#3b4e70", b: "#647fa2", c: "#9eb6d2", w: "#fcfaf1" };
var struck = { o: "#c7e2ff", a: "#322248", b: "#573854", c: "#95617a", w: "#ffe194" };
function target(palette) {
  const c = document.createElement("canvas");
  c.width = 19;
  c.height = 17;
  const g = c.getContext("2d");
  dummy.forEach(
    (row, y) => [...row].forEach((k, x) => {
      if (k === " ") return;
      g.fillStyle = palette[k];
      g.fillRect(x, y, 1, 1);
    })
  );
  return c;
}
var sprites;
function drawStrike(ctx2, image2, age, pose) {
  const [contact, , hold, dx, dy, early] = pose;
  sprites ?? (sprites = [target(fills), target(struck)]);
  const at = age - contact;
  const jab = early !== void 0 && age >= early && at < 0;
  const lock = jab ? age === early : at >= 0 && at < hold + 1;
  const t = Math.max(0, at - hold);
  const kick = jab ? 6 * Math.sin(Math.PI * (age - early) / (contact - early)) : t < 22 ? Math.sin(t * 0.275) * Math.exp(-t * 0.16) * (12 + hold * 4) : 0;
  let x = 64 + dx * kick, y = 64 + dy * kick;
  if (lock) {
    x += dx * 3;
    y += dy * 3;
  }
  const squash = lock ? 0.18 : 9e-3 * kick;
  const shape = Math.abs(dy) > 0.8 ? 1 + squash : 1 - squash;
  ctx2.clearRect(0, 0, 128, 128);
  ctx2.save();
  ctx2.fillStyle = "#24304b";
  ctx2.beginPath();
  ctx2.ellipse(64, 89, 28, 4, 0, 0, 2 * Math.PI);
  ctx2.fill();
  ctx2.imageSmoothingEnabled = false;
  ctx2.translate(Math.round(x), Math.round(y));
  ctx2.rotate(kick * dx * 0.017);
  ctx2.scale(shape, 1 / shape);
  ctx2.drawImage(sprites[Number(lock)], -27, -27, 57, 51);
  ctx2.restore();
  if (image2) {
    ctx2.save();
    ctx2.globalCompositeOperation = "source-over";
    ctx2.drawImage(image2, 0, 0);
    ctx2.restore();
  }
}
export {
  drawStrike,
  effectPoses,
  paintedStrikes,
  picturePreview,
  pictures,
  preparePicture,
  quickPoses,
  sampleGroups
};
