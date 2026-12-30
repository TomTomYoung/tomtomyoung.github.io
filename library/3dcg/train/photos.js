import {F,clip,floor,min,max,abs,cos,sin,rad,dot,norm,mul,sub,unit,cross,normalize,orbit,BG} from './common.js';

export function fromJSON(json){
  if(!Array.isArray(json.frames)||json.frames.length<1)throw Error('transforms.json に frames がありません。');
  return json.frames.map(frame=>{
    const t=frame.transform_matrix,m={...json,...frame};
    if(![0,1,2].every(i=>t?.[i]?.length===4&&t[i].every(Number.isFinite)))throw Error('カメラ行列が不正です。');
    const col=i=>[t[0][i],t[1][i],t[2][i]];
    return {name:frame.file_path,...intrinsics(m),o:col(3),r:col(0),d:mul(col(1),-1),f:mul(col(2),-1)};
  });
}
function intrinsics(m){
  const model=m.camera_model||'OPENCV';
  if(!['PINHOLE','SIMPLE_PINHOLE','SIMPLE_RADIAL','RADIAL','OPENCV'].includes(model)||m.k4||m.k5||m.k6)
    throw Error('未対応のレンズです。歪み補正済みの PINHOLE 形式を使ってください。');
  return {w:m.w,h:m.h,fl_x:m.fl_x,fl_y:m.fl_y,angle:m.camera_angle_x,cx:m.cx,cy:m.cy,
    distortion:['k1','k2','k3','p1','p2'].map(k=>m[k]??0)};
}
function fromColmap(cameraText,imageText){
  const db=new Map(),rows=s=>s.split(/\r?\n/).filter(line=>!line.trim().startsWith('#'));
  for(const line of rows(cameraText)){
    if(!line.trim())continue;
    const [id,model,...str]=line.trim().split(/\s+/),[w,h,...p]=str.map(Number);
    if(!['PINHOLE','SIMPLE_PINHOLE','SIMPLE_RADIAL','RADIAL','OPENCV'].includes(model))
      throw Error('未対応の COLMAP カメラ形式です。PINHOLE などに変換してください。');
    const single=model.includes('SIMPLE')||model==='RADIAL';
    const [fl_x,fl_y,cx,cy,k1,k2,p1,p2]=single?[p[0],...p]:p;
    db.set(id,intrinsics({w,h,fl_x,fl_y,cx,cy,k1,k2,p1,p2,camera_model:model}));
  }
  const lines=rows(imageText),frames=[];
  for(let i=0;i<lines.length;i++){
    if(!lines[i].trim())continue;
    const a=lines[i].trim().split(/\s+/),c=db.get(a[8]);i++;
    if(!c)throw Error('images.txt と cameras.txt のカメラ番号が一致しません。');
    const [w,x,y,z,...T]=a.slice(1,8).map(Number);
    const r=[1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w)];
    const d=[2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w)];
    const f=[2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)];
    const o=[0,1,2].map(j=>-dot([r[j],d[j],f[j]],T));
    frames.push({...c,o,r,d,f,name:a.slice(9).join(' ')});
  }
  return frames.sort((a,b)=>order(a.name,b.name));
}
export {fromColmap};
const order=(a,b)=>a.localeCompare(b,'ja',{numeric:true});
const stem=s=>String(s).split(/[\\/]/).at(-1).replace(/\.(jpe?g|png|webp)$/i,'');
export async function fileset(list){
  const files=Array.from(list),photos=files.filter(f=>/\.(jpg|jpeg|png|webp)$/i.test(f.name));
  const json=files.find(f=>/\.json$/i.test(f.name)),cams=files.find(f=>/^cameras\.txt$/i.test(f.name)),ims=files.find(f=>/^images\.txt$/i.test(f.name));
  if(photos.length<4||photos.length>48)throw Error('写真を4〜48枚選んでください。');
  if(new Set(photos.map(f=>stem(f.name))).size!==photos.length)throw Error('拡張子を除く写真名が重複しています。');
  if(json&&(cams||ims)||files.filter(f=>/\.json$/i.test(f.name)).length>1)throw Error('カメラ情報は1組だけ選択してください。');
  if((cams||ims)&&!(cams&&ims))throw Error('COLMAP は cameras.txt と images.txt の両方が必要です。');
  if(!json&&!cams)return {mode:'等間隔',files:photos.sort((a,b)=>order(a.name,b.name))};
  const frames=json?fromJSON(JSON.parse(await json.text())):fromColmap(await cams.text(),await ims.text());
  const match=new Map(photos.map(f=>[stem(f.name),f]));
  const views=frames.filter(v=>match.has(stem(v.name)));
  const matched=new Set(views.map(v=>stem(v.name)));
  if(matched.size!==photos.length||views.length!==matched.size)throw Error('カメラ情報に一致しない写真名、または重複があります。');
  return {aux:json?[json]:[cams,ims],mode:json?'transforms.json':'COLMAP',files:views.map(v=>match.get(stem(v.name))),views};
}
export function squareCamera(c,W,H){
  if(!c)return null;
  const w=c.w??W,h=c.h??H,fx=c.fl_x??(.5*w/Math.tan(c.angle/2)),fy=c.fl_y??fx;
  if(![w,h,fx,fy].every(x=>Number.isFinite(x)&&x>0)||abs(w/h-W/H)>.02)
    throw Error('写真の縦横比または焦点距離を確認してください。');
  const side=min(w,h),cam={o:c.o,r:c.r,d:c.d,f:c.f,fx:fx/side,fy:fy/side,
    cx:.5+((c.cx??w/2)-w/2)/side,cy:.5+((c.cy??h/2)-h/2)/side};
  if(![...cam.o,cam.fx,cam.fy,cam.cx,cam.cy,...c.distortion].every(Number.isFinite)||
    [cam.r,cam.d,cam.f].some(a=>abs(norm(a)-1)>.02)||dot(cross(cam.r,cam.d),cam.f)<.98)
    throw Error('カメラの回転・位置・レンズ値を読み取れません。');
  return cam;
}
// Inverse sampling. Start at a rectified pixel, then find its location in the distorted source.
export function correct(pix,W,H,size,cam,coeff){
  const out=new F(size*size*3),side=min(W,H);
  const [k1,k2,k3,p1,p2]=coeff||[0,0,0,0,0];
  for(let j=0;j<size;j++)for(let i=0;i<size;i++){
    let u=(i+.5)/size,v=(j+.5)/size;
    if(cam){
      const x=(u-cam.cx)/cam.fx,y=(v-cam.cy)/cam.fy,q=x*x+y*y;
      const a=1+q*(k1+q*(k2+q*k3));
      u=cam.cx+cam.fx*(a*x+2*p1*x*y+p2*(q+2*x*x));
      v=cam.cy+cam.fy*(a*y+p1*(q+2*y*y)+2*p2*x*y);
    }
    const x=clip(W/2+(u-.5)*side-.5,0,W-1.001),y=clip(H/2+(v-.5)*side-.5,0,H-1.001);
    const ix=floor(x),iy=floor(y),a=x-ix,b=y-iy;
    for(let k=0;k<3;k++){
      const n=4*(iy*W+ix)+k,m=n+4*W;
      out[3*(j*size+i)+k]=((1-b)*((1-a)*pix[n]+a*pix[n+4])+b*((1-a)*pix[m]+a*pix[m+4]))/255;
    }
  }
  return out;
}
export function manualCams(n,{arc=120,elev=12,fov=45,reverse=false}={}){
  return Array.from({length:n},(_,i)=>orbit((reverse?-1:1)*arc*(i/(arc===360?n:n-1)-.5),elev,fov));
}
export async function readSet(set,size,hold,settings,onProgress){
  const images=[],cams=[],names=[];
  const canvas=document.createElement('canvas'),ctx=canvas.getContext('2d',{willReadFrequently:true});
  for(let i=0;i<set.files.length;i++){
    const file=set.files[i],spec=set.views?.[i];onProgress?.(i+1,set.files.length);
    const img=await createImageBitmap(file).catch(()=>{throw Error(file.name+' を読み込めません。')});
    const cam=squareCamera(spec,img.width,img.height);
    const scale=Math.min(1,size*2/min(img.width,img.height)),W=Math.round(img.width*scale),H=Math.round(img.height*scale);
    if(min(W,H)<16||max(W,H)>2048){img.close();throw Error('画像の大きさや縦横比が適切ではありません。')}
    canvas.width=W;canvas.height=H;ctx.fillStyle='#112234';ctx.fillRect(0,0,W,H);
    ctx.imageSmoothingQuality='high';ctx.drawImage(img,0,0,W,H);img.close();
    images.push(correct(ctx.getImageData(0,0,W,H).data,W,H,size,cam,spec?.distortion));
    cams.push(cam);names.push(file.name);
  }
  return {size,hold,images,cams:set.views?normalize(cams,hold):manualCams(images.length,settings),names};
}
