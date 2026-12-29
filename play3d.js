'use strict'
// Room-scale 3D scenes for the playground pages (bed.html, lift.html).
// Loaded after img/revf/poses/geometry.js and rev-f-walk.js. It uses that file's robot model, joint limits and gait (the same
// kinematics as the main playground) and brings its own renderer: perspective camera, one sun light with a shadow map.
// Lengths in mm, angles in degrees, z up. Everything lives in P3 so nothing here clashes with rev-f-walk.js.
const P3=(()=>{
const TICK=1/240
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],add=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]],mulS=(a,s)=>[a[0]*s,a[1]*s,a[2]*s]
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
const len=a=>Math.hypot(a[0],a[1],a[2]),norm=a=>{const l=len(a)||1;return [a[0]/l,a[1]/l,a[2]/l]}
const lin=h=>rgb(h).map(v=>Math.pow(v,2.2))
const ONE=[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]
const persp=(fov,asp,n,f)=>{const t=1/Math.tan(fov*D/2);return [t/asp,0,0,0,0,t,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0]}
const ortho=(r,n,f)=>[1/r,0,0,0,0,1/r,0,0,0,0,-2/(f-n),0,0,0,-(f+n)/(f-n),1]
const lookAt=(e,t,up)=>{const f=norm(sub(t,e)),s=norm(cross(f,up)),u=cross(s,f);return [s[0],u[0],-f[0],0,s[1],u[1],-f[1],0,s[2],u[2],-f[2],0,-dot(s,e),-dot(u,e),dot(f,e),1]}

// ---- shapes: {p, n, uv, i}. n is left out for shapes that should look faceted (the shader then takes the face's own direction).
function box(lo,hi){
 const p=[];for(let k=0;k<8;k++)p.push(k&1?hi[0]:lo[0],k&2?hi[1]:lo[1],k&4?hi[2]:lo[2])
 return {p,i:[0,2,1,1,2,3,4,5,6,5,7,6,0,1,4,1,5,4,2,6,3,3,6,7,0,4,2,2,4,6,1,3,5,3,7,5]}
}
/** A box with rounded edges, smooth. m: steps round each edge. */
function roundBox(lo,hi,r,m=3){
 const c=[0,1,2].map(k=>(lo[k]+hi[k])/2),h=[0,1,2].map(k=>(hi[k]-lo[k])/2);r=Math.min(r,h[0],h[1],h[2])
 const axis=k=>{const a=[];for(let j=m;j>=0;j--)a.push(-(h[k]-r)-r*Math.tan(j/m*Math.PI/4));for(let j=0;j<=m;j++)a.push(h[k]-r+r*Math.tan(j/m*Math.PI/4));return a}
 const P=[],N=[],I=[]
 for(let f=0;f<6;f++){
  const k=f>>1,s=f&1?1:-1,u=(k+1)%3,v=(k+2)%3,au=axis(u),av=axis(v),base=P.length/3,w=av.length
  for(const a of au)for(const b of av){
   const q=[0,0,0];q[k]=s*h[k];q[u]=a;q[v]=b
   const e=q.map((x,j)=>clamp(x,-(h[j]-r),h[j]-r)),d=sub(q,e),l=len(d)||1
   for(let j=0;j<3;j++){P.push(c[j]+e[j]+d[j]/l*r);N.push(d[j]/l)}
  }
  for(let a=0;a<au.length-1;a++)for(let b=0;b<w-1;b++){const i0=base+a*w+b,i1=i0+w;I.push(i0,i1,i1+1,i0,i1+1,i0+1)}
 }
 return {p:P,n:N,i:I}
}
const frameOf=d=>{const n=norm(d),u=norm(cross(n,Math.abs(n[2])<.9?[0,0,1]:[1,0,0]));return [n,u,cross(n,u)]}
/** A round bar through the given points, smooth. closed: join the last point to the first. */
function tube(pts,r,seg=8,closed=false){
 const P=[],N=[],I=[],n=pts.length;let u0=null
 for(let k=0;k<n;k++){
  const a=pts[closed?(k+n-1)%n:Math.max(0,k-1)],b=pts[closed?(k+1)%n:Math.min(n-1,k+1)];let [t,u,v]=frameOf(sub(b,a))
  if(u0){u=norm(sub(u0,mulS(t,dot(u0,t))));v=cross(t,u)}                  // carry the frame along so the bar does not twist
  u0=u
  for(let j=0;j<seg;j++){const an=j/seg*2*Math.PI,d=add(mulS(u,Math.cos(an)),mulS(v,Math.sin(an)));P.push(pts[k][0]+d[0]*r,pts[k][1]+d[1]*r,pts[k][2]+d[2]*r);N.push(...d)}
 }
 for(let k=0;k<(closed?n:n-1);k++)for(let j=0;j<seg;j++){const a=k*seg+j,b=k*seg+(j+1)%seg,c=((k+1)%n)*seg+j,d=((k+1)%n)*seg+(j+1)%seg;I.push(a,c,b,b,c,d)}
 if(!closed)for(const [k,o] of [[0,-1],[n-1,1]]){const c=P.length/3,t=norm(sub(pts[Math.min(n-1,k+1)],pts[Math.max(0,k-1)]));P.push(...pts[k]);N.push(...mulS(t,o));for(let j=0;j<seg;j++)I.push(c,k*seg+j,k*seg+(j+1)%seg)}
 return {p:P,n:N,i:I}
}
const cylinder=(a,b,r,seg=16)=>{const t=norm(sub(b,a)),s=tube([a,b],r,seg);s.i=s.i.slice(0,seg*6);return merge([s,cap(a,mulS(t,-1),r,seg),cap(b,t,r,seg)])}
function cap(c,n,r,seg){const [t,u,v]=frameOf(n),P=[...c],N=[...t],I=[];for(let j=0;j<seg;j++){const an=j/seg*2*Math.PI;P.push(c[0]+(u[0]*Math.cos(an)+v[0]*Math.sin(an))*r,c[1]+(u[1]*Math.cos(an)+v[1]*Math.sin(an))*r,c[2]+(u[2]*Math.cos(an)+v[2]*Math.sin(an))*r);N.push(...t);I.push(0,1+j,1+(j+1)%seg)}return {p:P,n:N,i:I}}
function ring(c,R,r,axis=[0,0,1],seg=28){const [t,u,v]=frameOf(axis),pts=[];for(let j=0;j<seg;j++){const a=j/seg*2*Math.PI;pts.push(add(c,add(mulS(u,R*Math.cos(a)),mulS(v,R*Math.sin(a)))))}return tube(pts,r,7,true)}
/** A cushion: a ball squared off by the exponents (1 = ball, towards 0 = box). */
function cushion(c,rad,ex=.5,ez=.9,n=28){
 const P=[],I=[],pw=(x,e)=>Math.sign(x)*Math.pow(Math.abs(x),e)
 for(let a=0;a<=n;a++)for(let b=0;b<=2*n;b++){const th=a/n*Math.PI,ph=b/n*Math.PI,x=Math.sin(th)*Math.cos(ph),y=Math.sin(th)*Math.sin(ph),z=Math.cos(th);P.push(c[0]+pw(x,ex)*rad[0],c[1]+pw(y,ex)*rad[1],c[2]+pw(z,ez)*rad[2])}
 for(let a=0;a<n;a++)for(let b=0;b<2*n;b++){const i0=a*(2*n+1)+b,i1=i0+2*n+1;I.push(i0,i1,i0+1,i0+1,i1,i1+1)}
 const g={p:P,i:I};g.n=normals(P,I,true);return g
}
/** Vertex directions averaged from the faces. weld: points at the same place share one direction (for shapes with a seam). */
function normals(p,i,weld){
 const n=new Float32Array(p.length);let id=null
 if(weld){const seen=new Map();id=new Int32Array(p.length/3);for(let k=0;k<id.length;k++){const key=Math.round(p[3*k]*8)+','+Math.round(p[3*k+1]*8)+','+Math.round(p[3*k+2]*8);if(!seen.has(key))seen.set(key,k);id[k]=seen.get(key)}}
 for(let f=0;f<i.length;f+=3){
  const a=3*i[f],b=3*i[f+1],c=3*i[f+2],ux=p[b]-p[a],uy=p[b+1]-p[a+1],uz=p[b+2]-p[a+2],vx=p[c]-p[a],vy=p[c+1]-p[a+1],vz=p[c+2]-p[a+2],x=uy*vz-uz*vy,y=uz*vx-ux*vz,z=ux*vy-uy*vx
  for(const k of [i[f],i[f+1],i[f+2]]){const t=3*(id?id[k]:k);n[t]+=x;n[t+1]+=y;n[t+2]+=z}
 }
 if(id)for(let k=0;k<id.length;k++)if(id[k]!==k){n[3*k]=n[3*id[k]];n[3*k+1]=n[3*id[k]+1];n[3*k+2]=n[3*id[k]+2]}
 for(let k=0;k<n.length;k+=3){const l=Math.hypot(n[k],n[k+1],n[k+2])||1;n[k]/=l;n[k+1]/=l;n[k+2]/=l}
 return n
}
function merge(list){
 const g={p:[],n:[],i:[]};let flat=false
 for(const s of list){const o=g.p.length/3;for(const v of s.p)g.p.push(v);if(s.n)for(const v of s.n)g.n.push(v);else{flat=true;for(let k=0;k<s.p.length;k++)g.n.push(0)};for(const v of s.i)g.i.push(v+o)}
 if(flat&&list.every(s=>!s.n))g.n=null
 else if(flat){                                            // a mix: give the faceted parts their own corners so they stay faceted
  const out={p:[],n:[],i:[]}
  for(const s of list){const t=s.n?s:facet(s),o=out.p.length/3;for(const v of t.p)out.p.push(v);for(const v of t.n)out.n.push(v);for(const v of t.i)out.i.push(v+o)}
  return out
 }
 return g
}
function facet(s){const p=[],n=[],i=[];for(let f=0;f<s.i.length;f+=3){const a=[0,1,2].map(k=>[s.p[3*s.i[f+k]],s.p[3*s.i[f+k]+1],s.p[3*s.i[f+k]+2]]),d=norm(cross(sub(a[1],a[0]),sub(a[2],a[0])));for(const q of a){p.push(...q);n.push(...d);i.push(i.length)}}return {p,n,i}}
function moved(g,m){const p=[],n=g.n?[]:null;for(let k=0;k<g.p.length;k+=3){p.push(...at(m,[g.p[k],g.p[k+1],g.p[k+2]]));if(n)for(let r=0;r<3;r++)n.push(m[r]*g.n[k]+m[4+r]*g.n[k+1]+m[8+r]*g.n[k+2])}return {p,n,i:g.i}}

// ---- drawing
const view={az:-58,el:30,dist:3600,at:[0,0,400],fov:30,min:500,max:9000}
const scene={objects:[],centre:[0,0,300],radius:2200,sun:norm([-.42,-.6,1]),sky:'#dfe3e1',labels:[],showLabels:false}
let main,depth,shadowTex,shadowBuf,robotParts,W=1,H=1,VP=ONE,LP=ONE,eye=[0,0,0],finish=0
const SHADOW=2048
function program(vs,fs){
 const p=gl.createProgram()
 for(const [type,src] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(p,s)}
 gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p))
 const u={};return {p,u:n=>u[n]??(u[n]=gl.getUniformLocation(p,n))}
}
function init(){
 const vs=`layout(location=0) in vec3 vertex; layout(location=1) in vec3 normal; layout(location=2) in vec2 uv;
 uniform mat4 model,viewproj,lightproj; uniform float unit;
 out vec3 p,n,o; out vec4 ls; out vec2 t;
 void main(){o=vertex*unit;vec4 w=model*vec4(o,1.);p=w.xyz;n=mat3(model)*normal;t=uv;ls=lightproj*w;gl_Position=viewproj*w;}`
 main=program(vs,`precision highp float; precision highp sampler2DShadow;
 in vec3 p,n,o; in vec4 ls; in vec2 t;
 uniform vec3 color,eyepos,sun,tint,grain; uniform float smoothed,glow,quilt,emit,shine; uniform sampler2DShadow shadow;
 out vec4 pixel;
 float hash(vec3 q){return fract(sin(dot(q,vec3(127.1,311.7,74.7)))*43758.5453);}
 float noise(vec3 q){vec3 i=floor(q),f=fract(q);f=f*f*(3.-2.*f);
  return mix(mix(mix(hash(i),hash(i+vec3(1,0,0)),f.x),mix(hash(i+vec3(0,1,0)),hash(i+vec3(1,1,0)),f.x),f.y),mix(mix(hash(i+vec3(0,0,1)),hash(i+vec3(1,0,1)),f.x),mix(hash(i+vec3(0,1,1)),hash(i+vec3(1,1,1)),f.x),f.y),f.z);}
 void main(){
  vec3 V=normalize(eyepos-p);
  vec3 N=smoothed>.5?normalize(n):normalize(cross(dFdx(p),dFdy(p)));
  if(dot(N,V)<0.)N=-N;
  vec3 c=color;
  if(grain.x+grain.y+grain.z>0.)c*=.84+.22*(noise(o*grain)*.65+noise(o*grain*2.7)*.35);
  if(quilt>0.){vec2 q=abs(fract(t/quilt)-.5);c*=1.-.09*smoothstep(.455,.5,max(q.x,q.y));}
  vec3 s=ls.xyz/ls.w*.5+.5;float lit=1.,facing=max(dot(N,sun),0.);
  if(s.x>0.&&s.x<1.&&s.y>0.&&s.y<1.&&s.z<1.){
   float b=.0007+.0022*(1.-facing),e=1./${SHADOW}.;lit=0.;
   for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)lit+=texture(shadow,vec3(s.xy+vec2(x,y)*e*1.3,s.z-b));
   lit/=9.;
  }
  float key=facing*lit;
  vec3 amb=mix(vec3(.34,.30,.27),vec3(.50,.52,.55),.5+.5*N.z);
  vec3 l=c*(amb+vec3(1.,.96,.9)*.92*key)+shine*lit*pow(max(dot(N,normalize(sun+V)),0.),36.)+c*emit;
  l=mix(l,tint,glow);
  pixel=vec4(pow(l,vec3(1./2.2)),1.);
 }`)
 depth=program(`layout(location=0) in vec3 vertex; uniform mat4 model,lightproj; uniform float unit;
 void main(){gl_Position=lightproj*model*vec4(vertex*unit,1.);}`,`precision highp float; void main(){}`)
 shadowTex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,shadowTex)
 gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,SHADOW,SHADOW)
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR)
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE)
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL)
 shadowBuf=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,shadowBuf);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,shadowTex,0);gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);gl.bindFramebuffer(gl.FRAMEBUFFER,null)
 gl.enable(gl.DEPTH_TEST)
 const graphite={'#bd7558':'#41464b','#484644':'#303439','#e6cfaf':'#595f65','#b04a29':'#697077'}
 robotParts=robot.meshes.map(([name,c,s],i)=>{const m=upload({p:cpu[i].v,i:cpu[i].f});m.name=name;m.colors=[c,s,graphite[c]??c].map(lin);return m})
}
/** Puts a shape on the graphics card. dynamic: its points will be replaced often (cloth, cords). */
function upload(g,dynamic){
 const vao=gl.createVertexArray();gl.bindVertexArray(vao)
 const use=dynamic?gl.DYNAMIC_DRAW:gl.STATIC_DRAW,buf=(type,data)=>{const b=gl.createBuffer();gl.bindBuffer(type,b);gl.bufferData(type,data,use);return b}
 const short=g.p instanceof Int16Array,m={vao,unit:short?.01:1,smooth:!!g.n}
 m.pb=buf(gl.ARRAY_BUFFER,short?g.p:new Float32Array(g.p));gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,short?gl.SHORT:gl.FLOAT,false,0,0)
 if(g.n){m.nb=buf(gl.ARRAY_BUFFER,new Float32Array(g.n));gl.enableVertexAttribArray(1);gl.vertexAttribPointer(1,3,gl.FLOAT,false,0,0)}
 if(g.uv){m.ub=buf(gl.ARRAY_BUFFER,new Float32Array(g.uv));gl.enableVertexAttribArray(2);gl.vertexAttribPointer(2,2,gl.FLOAT,false,0,0)}
 const big=g.p.length/3>65535;m.type=g.i instanceof Uint16Array||!big?gl.UNSIGNED_SHORT:gl.UNSIGNED_INT
 m.ib=buf(gl.ELEMENT_ARRAY_BUFFER,g.i instanceof Uint16Array?g.i:big?new Uint32Array(g.i):new Uint16Array(g.i));m.count=g.i.length
 gl.bindVertexArray(null);return m
}
/** Replaces the points (and directions, and optionally the triangles) of a dynamic shape. */
function refresh(m,g){
 gl.bindVertexArray(m.vao)
 gl.bindBuffer(gl.ARRAY_BUFFER,m.pb);gl.bufferData(gl.ARRAY_BUFFER,g.p instanceof Float32Array?g.p:new Float32Array(g.p),gl.DYNAMIC_DRAW)
 if(g.n&&m.nb){gl.bindBuffer(gl.ARRAY_BUFFER,m.nb);gl.bufferData(gl.ARRAY_BUFFER,g.n instanceof Float32Array?g.n:new Float32Array(g.n),gl.DYNAMIC_DRAW)}
 if(g.i){gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,m.ib);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(g.i),gl.DYNAMIC_DRAW);m.count=g.i.length}
 gl.bindVertexArray(null)
}
/** Adds a shape to the scene. o: color '#rrggbb', model (matrix), grain [x,y,z] (wood or weave: how fine along each axis), quilt, shine, emit, cast (throws a shadow), hide(eye) -> true to skip it. */
function put(g,o={}){
 const obj={mesh:upload(g,o.dynamic),model:ONE,color:'#cccccc',cast:true,visible:true,grain:[0,0,0],quilt:0,shine:.08,emit:0,glow:0,tint:'#ffffff',...o}
 obj.rgb=lin(obj.color);obj.paint=c=>{obj.color=c;obj.rgb=lin(c)};scene.objects.push(obj);return obj
}
function drawMesh(prog,m,model,o,color){
 gl.uniformMatrix4fv(prog.u('model'),false,model);gl.uniform1f(prog.u('unit'),m.unit)
 if(prog===main){
  gl.uniform3fv(prog.u('color'),color);gl.uniform1f(prog.u('smoothed'),m.smooth?1:0);gl.uniform3fv(prog.u('grain'),o?o.grain:[0,0,0]);gl.uniform1f(prog.u('quilt'),o?o.quilt:0)
  gl.uniform1f(prog.u('shine'),o?o.shine:.16);gl.uniform1f(prog.u('emit'),o?o.emit:0);gl.uniform1f(prog.u('glow'),o?o.glow:0);if(o&&o.glow)gl.uniform3fv(prog.u('tint'),lin(o.tint))
 }
 gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.count,m.type,0)
}
const DRAWER=robot.meshes.findIndex(m=>m[0]==='drawer'),BRICK=robot.meshes.findIndex(m=>m[0]==='brick')
/** The robot body's frame in the room: where it stands, its heading, and the height of what it stands on. */
const robotBase=()=>mul(move(0,0,bot.z),baseOf(bodyPose()))
const legFrames=()=>{const base=robotBase();return sim.q.map((q,i)=>frames(i,q).map(m=>mul(base,m)))}
function pass(prog,shadowPass){
 for(const o of scene.objects){
  if(!o.visible||(shadowPass&&!o.cast)||(!shadowPass&&o.hide&&o.hide(eye)))continue
  drawMesh(prog,o.mesh,o.model,o,o.rgb)
 }
 if(!bot.visible)return
 const base=robotBase(),f=sim.q.map((q,i)=>frames(i,q))
 for(const [id,i,g] of robot.rig){
  if(id===BRICK)continue
  drawMesh(prog,robotParts[id],i<0?(id===DRAWER?mul(base,move(sim.drawer,0,0)):base):mul(base,f[i][g]),null,robotParts[id].colors[finish])
 }
}
function camera(){
 W=stage.clientWidth;H=stage.clientHeight
 const a=view.az*D,e=clamp(view.el,2,88)*D,dir=[Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)]
 eye=add(view.at,mulS(dir,view.dist))
 VP=mul(persp(view.fov,W/H,Math.max(20,view.dist/40),view.dist*4+8000),lookAt(eye,view.at,[0,0,1]))
 const R=scene.radius,up=Math.abs(scene.sun[2])>.95?[0,1,0]:[0,0,1]
 LP=mul(ortho(R,10,R*4),lookAt(add(scene.centre,mulS(scene.sun,R*2)),scene.centre,up))
}
const project=p=>{const x=VP[0]*p[0]+VP[4]*p[1]+VP[8]*p[2]+VP[12],y=VP[1]*p[0]+VP[5]*p[1]+VP[9]*p[2]+VP[13],w=VP[3]*p[0]+VP[7]*p[1]+VP[11]*p[2]+VP[15];return w>1?[W/2+x/w*W/2,H/2-y/w*H/2,w]:null}
/** The line of sight through a point of the picture (pixels from its top left): where it starts and which way it goes. */
function ray(x,y){
 const f=norm(sub(view.at,eye)),s=norm(cross(f,[0,0,1])),u=cross(s,f),t=Math.tan(view.fov*D/2)
 return {from:eye,dir:norm(add(f,add(mulS(s,(2*x/W-1)*t*W/H),mulS(u,(1-2*y/H)*t)))),forward:f}
}
function draw(){
 camera()
 const d=Math.min(devicePixelRatio||1,2)
 for(const c of stage.querySelectorAll('canvas'))if(c.width!==Math.round(W*d)||c.height!==Math.round(H*d)){c.width=Math.round(W*d);c.height=Math.round(H*d)}
 gl.bindFramebuffer(gl.FRAMEBUFFER,shadowBuf);gl.viewport(0,0,SHADOW,SHADOW);gl.clear(gl.DEPTH_BUFFER_BIT)
 gl.useProgram(depth.p);gl.uniformMatrix4fv(depth.u('lightproj'),false,LP);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(1.5,3);pass(depth,true);gl.disable(gl.POLYGON_OFFSET_FILL)
 gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.viewport(0,0,canvas.width,canvas.height)
 const bg=lin(scene.sky).map(v=>Math.pow(v,1/2.2));gl.clearColor(bg[0],bg[1],bg[2],1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 gl.useProgram(main.p);gl.uniformMatrix4fv(main.u('viewproj'),false,VP);gl.uniformMatrix4fv(main.u('lightproj'),false,LP)
 gl.uniform3fv(main.u('eyepos'),eye);gl.uniform3fv(main.u('sun'),scene.sun);gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,shadowTex);gl.uniform1i(main.u('shadow'),0)
 pass(main,false)
 const fg=$('#overlay').getContext('2d');fg.setTransform(d,0,0,d,0,0);fg.clearRect(0,0,W,H)
 if(scene.showLabels){
  fg.font='600 13px system-ui';fg.textBaseline='middle'
  for(const l of scene.labels){
   const p=typeof l.p==='function'?l.p():l.p,s=p&&project(p);if(!s)continue
   const w=fg.measureText(l.text).width,x=clamp(s[0]+(l.dx??18),6,W-w-14),y=clamp(s[1]+(l.dy??-26),14,H-14)
   fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.moveTo(s[0],s[1]);fg.lineTo(x+w/2+4,y);fg.stroke();fg.fillStyle='#10261c';fg.beginPath();fg.arc(s[0],s[1],3.5,0,7);fg.fill()
   fg.fillStyle='#ffffffe8';fg.fillRect(x-4,y-11,w+16,22);fg.strokeRect(x-4,y-11,w+16,22);fg.fillStyle='#10261c';fg.fillText(l.text,x+4,y+1)
  }
 }
 if(app.overlay)app.overlay(fg)
}

// ---- the robot in the room. rev-f-walk.js walks it on a flat plane; bot.z is the height of what that plane rests on here.
const bot={z:0,visible:true,ground:()=>0}
function teleport(x,y,a){
 reset();sim.pose=[x,y,a];sim.feet=legs.map((_,i)=>[...toWorld(sim.pose,home(i)),0]);sim.from=sim.feet.map(f=>f.slice());sim.order=[0,0,0];bot.z=standingOn()
}
const standingOn=()=>sim.feet.reduce((s,f)=>s+bot.ground(f[0],f[1]),0)/4
function stepRobot(dt){
 if(!sim.order)sim.order=[0,0,0]
 advance(dt);const z=standingOn();bot.z+=(z-bot.z)*(1-Math.exp(-dt/.1))
}
const wrap=a=>a-360*Math.round(a/360),mix=(a,b,s)=>a.map((v,k)=>v+(b[k]-v)*s)
const cache=new Map()
/** Scales a wanted motion down to what the legs can do (reach, joint limits, servo speed), as the main playground does. */
function rein(v){
 const q=v.map(x=>Math.round(x/8)*8),key=[set.gait,set.rate,set.step,set.height,set.stance,...q].join()
 if(!cache.has(key)){let k=1;if(q.some(x=>x))while(k>.15&&!check(1,q.map(x=>x*k)).ok)k*=.7;cache.set(key,k*.95)}
 const k=cache.get(key);return v.map(x=>x*k)
}
/** Walk towards a pose [x, y, heading]. True once there. */
function drive(to,top=80,close=6,angle=4){
 const e=toBody(sim.pose,to),d=Math.hypot(e[0],e[1]),da=wrap(to[2]-sim.pose[2])
 if(d<close&&Math.abs(da)<angle){sim.order=[0,0,0];return true}
 const v=Math.min(top,d*2.4+5)/(d||1);sim.order=rein([e[0]*v,e[1]*v,clamp(da*2.2,-34,34)]);return false
}
const still=()=>!sim.moving&&Math.hypot(sim.v[0],sim.v[1])<1&&Math.abs(sim.v[2])<1
function inside(pts,c){
 const m=[0,1].map(k=>pts.reduce((s,p)=>s+p[k],0)/pts.length),o=pts.slice().sort((p,q)=>Math.atan2(p[1]-m[1],p[0]-m[0])-Math.atan2(q[1]-m[1],q[0]-m[0]));let d=1e9
 o.forEach((p,n)=>{const q=o[(n+1)%o.length],l=Math.hypot(q[0]-p[0],q[1]-p[1]);d=Math.min(d,((q[0]-p[0])*(c[1]-p[1])-(q[1]-p[1])*(c[0]-p[0]))/l)});return d
}
/** How far to shift the body so its middle is well inside the three feet that stay down when leg i lifts. */
function leanFor(i,feet){
 const pts=feet.filter((_,k)=>k!==i),m=[0,1].map(k=>pts.reduce((s,p)=>s+p[k],0)/3)
 for(let s=0;s<=1;s+=.05)if(inside(pts,[m[0]*s,m[1]*s])>=16)return [m[0]*s,m[1]*s]
 return m
}
const pitch=q=>q[1]-q[2]                                   // of the shin: -90 points straight down
/** Joint angles that put point P of leg i's shin at p (body frame), with the shin pitched as near to `want` as the leg allows. */
function reach(i,p,P,claw=CLAW,want=-90,lo=-150,hi=-10){
 let best=null
 for(const bend of [-1,1]){const q=solve(i,p,P,bend,claw);if(q&&allowed(i,q)&&pitch(q)>lo&&pitch(q)<hi&&(!best||Math.abs(pitch(q)-want)<Math.abs(pitch(best)-want)))best=q}
 return best
}
function clearWay(i,a,b){const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/3)||1;for(let k=0;k<=n;k++)if(!allowed(i,mix(a,b,k/n)))return false;return true}
/** Arm poses to pass through from a to b without parts touching, or null. */
function armPath(i,a,b){
 if(clearWay(i,a,b))return [b]
 for(const v of [[a[0],60,0],[b[0],60,0],[45,60,0],[45,80,-20],[60,40,20],[a[0],30,40],[b[0],30,40]]){const via=[...v,a[3]];if(clearWay(i,a,via)&&clearWay(i,via,b))return [via,b]}
 return null
}
// routines are generators: each yield waits one tick (1/240 s)
function* walk(to,top=80,close=6,angle=4){while(!drive(to,top,close,angle))yield;while(!still())yield}
function* wait(s){for(let t=0;t<s;t+=TICK)yield}
function* lean(L){const a=(sim.leanAim||[0,0]).slice(),b=L||[0,0],T=Math.max(.1,Math.hypot(b[0]-a[0],b[1]-a[1])/45);for(let t=0;t<T;t+=TICK){const u=t/T;sim.leanAim=mix(a,b,u*u*(3-2*u));yield}sim.leanAim=L?b:null}
/** Shift onto three feet and free leg i to be used as an arm. */
function* freeLeg(i){sim.order=[0,0,0];while(!still())yield;const feet=sim.feet.map(f=>toBody(sim.pose,f));sim.arm={leg:i,q:sim.q[i].slice(),from:sim.q[i].slice()};yield* lean(leanFor(i,feet))}
function* arm(q,rate=170){const a=sim.arm.q.slice(),T=Math.max(.12,...a.map((v,k)=>Math.abs(q[k]-v)/(k===3?260:rate)));for(let t=0;t<T;t+=TICK){const u=t/T;sim.arm={...sim.arm,q:mix(a,q,u*u*(3-2*u))};yield}sim.arm={...sim.arm,q:q.slice()}}
function* armVia(q,rate){const w=armPath(sim.arm.leg,sim.arm.q,q)||[q];for(const s of w)yield* arm(s,rate)}
/** Put the arm leg back on the floor and stand on four feet again. */
function* plantLeg(){if(!sim.arm)return;yield* armVia(sim.arm.from,140);sim.arm=null;yield* lean(null)}

// ---- running
const app={speed:1,paused:false,tick:null,frame:null,overlay:null,job:null,onGrab:null,onDrag:null,onDrop:null,onHover:null}
/** Start a routine (a generator). It replaces the one that was running. */
function run(make){app.job=make?make():null}
let before=0,owed=0
const one=()=>{if(app.job){const r=app.job.next();if(r.done)app.job=null};stepRobot(TICK);if(app.tick)app.tick(TICK)}
/** Run the simulation ahead by s seconds without drawing (for tests). */
const skip=s=>{for(let t=0;t<s;t+=TICK)one()}
function loop(now){
 const dt=Math.min(.05,(now-before)/1000||0);before=now
 if(!app.paused){
  owed=Math.min(owed+dt*app.speed,.25);const until=performance.now()+13
  while(owed>=TICK&&performance.now()<until){
   owed-=TICK;one()
  }
  if(owed>=TICK*4)owed=0                                   // the machine cannot keep up at this speed: run as fast as it can instead
 }
 if(app.frame)app.frame(dt)
 draw();requestAnimationFrame(loop)
}
function controls(){
 let grab=null
 const spot=e=>{const r=stage.getBoundingClientRect();return [e.clientX-r.left,e.clientY-r.top]}
 stage.onpointerdown=e=>{
  stage.setPointerCapture(e.pointerId);const s=spot(e)
  if(app.onGrab&&app.onGrab(ray(...s),e)){grab={thing:true};return}
  grab={x:e.clientX,y:e.clientY,az:view.az,el:view.el,at:view.at.slice(),pan:e.shiftKey||e.button===2||e.button===1}
 }
 stage.onpointermove=e=>{
  const s=spot(e)
  if(!grab){if(app.onHover)app.onHover(ray(...s));return}
  if(grab.thing){app.onDrag&&app.onDrag(ray(...s));return}
  const dx=e.clientX-grab.x,dy=e.clientY-grab.y
  if(grab.pan){const r=ray(W/2,H/2),sx=norm(cross(r.forward,[0,0,1])),k=view.dist*Math.tan(view.fov*D/2)*2/H;view.at=[grab.at[0]-sx[0]*dx*k,grab.at[1]-sx[1]*dx*k,clamp(grab.at[2]+dy*k,0,1500)]}
  else{view.az=grab.az-dx*.35;view.el=clamp(grab.el+dy*.28,3,88)}
 }
 stage.onpointerup=stage.onpointercancel=()=>{if(grab&&grab.thing&&app.onDrop)app.onDrop();grab=null}
 stage.oncontextmenu=e=>e.preventDefault()
 stage.addEventListener('wheel',e=>{e.preventDefault();view.dist=clamp(view.dist*Math.exp(e.deltaY*.0012),view.min,view.max)},{passive:false})
}
const zoom=k=>{view.dist=clamp(view.dist*k,view.min,view.max)}
function buttons(sel,names,click){return names.map(name=>{const b=document.createElement('button');b.textContent=name;b.onclick=()=>click(name,b);$(sel).append(b);return b})}
const stats=rows=>{$('.stats').innerHTML=rows.map(([l,n])=>'<div><small>'+l+'</small><b>'+n+'</b></div>').join('')}
/** Call once the scene is built. Returns false where WebGL 2 is missing. */
function start(){
 if(!gl){stage.innerHTML='<p style="padding:20px;color:#213a30">This page needs WebGL 2, which this browser does not offer.</p>';return false}
 controls();if(matchMedia('(prefers-reduced-motion: reduce)').matches)app.paused=true
 requestAnimationFrame(loop);return true
}
if(gl)init()
return {TICK,sub,add,mulS,dot,cross,len,norm,lin,ONE,box,roundBox,tube,cylinder,ring,cushion,normals,merge,facet,moved,put,upload,refresh,view,scene,project,ray,
 bot,teleport,stepRobot,robotBase,legFrames,wrap,mix,rein,drive,still,leanFor,reach,pitch,armPath,walk,wait,lean,freeLeg,arm,armVia,plantLeg,app,run,skip,start,zoom,buttons,stats,
 get finish(){return finish},set finish(v){finish=v}}
})()
