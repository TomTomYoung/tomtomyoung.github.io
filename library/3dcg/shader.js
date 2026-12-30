import {sin,cos} from './geometry.js';
import {backdrop} from './raster.js';
export const vertexSource=`attribute vec2 xy;
uniform float amplitude;
uniform float aspect;
varying vec3 tint;
void main(){
  float x=xy.x, y=xy.y;
  float z=amplitude*sin(5.0*x+2.0*y)*cos(4.0*y);
  float depth=1.0-0.32*y;
  gl_Position=vec4(1.18*x/aspect, -0.57*y+z, y*0.3, depth);
  tint=vec3(0.13+z,0.66+z,0.78-z*0.55);
}`;
const fragmentSource=`precision mediump float;
varying vec3 tint;
void main(){gl_FragColor=vec4(tint,1.0);}`;
let engine;
function createGL(){
  const c=document.createElement('canvas');
  const gl=c.getContext('webgl',{alpha:true,antialias:true,preserveDrawingBuffer:true});
  if(!gl)return null;
  const p=gl.createProgram();
  for(const [type,source] of [[gl.VERTEX_SHADER,vertexSource],[gl.FRAGMENT_SHADER,fragmentSource]]){
    const s=gl.createShader(type);gl.shaderSource(s,source);gl.compileShader(s);
    if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))return null;
    gl.attachShader(p,s);
  }
  gl.linkProgram(p);
  if(!gl.getProgramParameter(p,gl.LINK_STATUS))return null;
  gl.useProgram(p);
  const a=gl.getAttribLocation(p,'xy');
  gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());
  gl.enableVertexAttribArray(a);gl.vertexAttribPointer(a,2,gl.FLOAT,false,0,0);
  return {gl,p,c};
}
export function shaderLab(ctx,W,H,t,right){
  if(engine===undefined)engine=createGL();
  backdrop(ctx,W,H,false);
  const amp=right?t/100:0,aspect=Math.max(1.85,W/H),data=[];
  for(let j=20;j>=-20;j--)for(let i=-30;i<30;i++){
    data.push(i/30,j/25,(i+1)/30,j/25);
    if(j<20)data.push(i/30,j/25,i/30,(j+1)/25);
  }
  if(engine&&!engine.gl.isContextLost()){
    const {gl,p,c}=engine;c.width=W;c.height=H;
    gl.viewport(0,0,W,H);gl.clear(gl.COLOR_BUFFER_BIT);
    gl.uniform1f(gl.getUniformLocation(p,'aspect'),aspect);
    gl.uniform1f(gl.getUniformLocation(p,'amplitude'),amp);
    gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(data),gl.STATIC_DRAW);
    gl.drawArrays(gl.LINES,0,data.length/2);
    ctx.drawImage(c,0,0);
    return 'WebGL / GLSL';
  }
  ctx.strokeStyle='#5dd4ea';ctx.lineWidth=1;
  ctx.beginPath();
  for(let i=0;i<data.length;i+=2){
    const x=data[i],y=data[i+1],z=amp*sin(5*x+2*y)*cos(4*y),d=1-.32*y;
    ctx[i%4?'lineTo':'moveTo'](W*(1+1.18*x/aspect/d)/2,H*(1+(.57*y-z)/d)/2);
  }
  ctx.stroke();return 'CPU 代替描画';
}
