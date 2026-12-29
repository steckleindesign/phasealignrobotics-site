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
const scene={objects:[],centre:[0,0,300],radius:2200,sun:norm([-.42,-.6,1]),sky:'#dfe3e1',labels:[],showLabels:false,
 lamps:[],                                                   // small lights without shadows, at most 6: {p:[x,y,z], color:'#ffd9a0', power:1, reach:1800}
 sunlight:[1.14,1.04,.90],skylight:[.43,.465,.51],floorlight:[.285,.25,.215],exposure:1}   // colours of the sun, of the light from above and of the light thrown back by the floor
let main,depth,shadowTex,shadowBuf,robotParts,aoProg,blurProg,backProg,emptyVao,plain,noiseTex,half=null,quality=2,crisp=1,W=1,H=1,VP=ONE,LP=ONE,eye=[0,0,0],finish=0
const SHADOW=2048
function program(vs,fs){
 const p=gl.createProgram()
 for(const [type,src] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(p,s)}
 gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p))
 const u={};return {p,u:n=>u[n]??(u[n]=gl.getUniformLocation(p,n))}
}
/** Surfaces. Give put() a mat to say what a thing is made of; without one it is guessed from grain and shine, so older scenes gain as well.
 *  k: which pattern the shader draws, s: size of the pattern (1 = natural), b: how deep it feels, r: roughness 0 (mirror) to 1 (chalk), m: metal, sheen: the soft rim of cloth */
const MATS={
 flat:{k:0,r:.7},paint:{k:4,s:1,b:.5,r:.78},plaster:{k:4,s:1.8,b:1.6,r:.95},gloss:{k:0,r:.24},
 oak:{k:1,s:1,b:.5,r:.5},walnut:{k:1,s:.8,b:.5,r:.42},pine:{k:1,s:1.5,b:.5,r:.6},floorwood:{k:1,s:1.15,b:.45,r:.36},rawwood:{k:1,s:1,b:1,r:.88},
 cloth:{k:2,s:1,b:1,r:.95,sheen:.35},linen:{k:2,s:1.7,b:1.2,r:.95,sheen:.25},cotton:{k:2,s:.6,b:.5,r:.95,sheen:.2},velvet:{k:2,s:.4,b:.3,r:.9,sheen:1},knit:{k:2,s:3.2,b:2,r:1,sheen:.4},denim:{k:2,s:.9,b:.9,r:.95,sheen:.12},
 carpet:{k:3,s:1,b:1.6,r:1,sheen:.35},wool:{k:3,s:.7,b:.8,r:1,sheen:.5},towel:{k:3,s:.6,b:.9,r:1,sheen:.45},fur:{k:3,s:.8,b:.6,r:.95,sheen:.6},
 ceramic:{k:5,s:1,b:.12,r:.14},tile:{k:5,s:1.4,b:.3,r:.24},porcelain:{k:0,r:.09},stone:{k:6,s:1,b:.5,r:.5},marble:{k:6,s:1.5,b:.05,r:.12},concrete:{k:9,s:1,b:.9,r:.9},terracotta:{k:9,s:.6,b:.5,r:.85},soil:{k:9,s:1.8,b:4,r:1},
 leather:{k:7,s:1,b:.8,r:.42},metal:{k:8,s:1,b:.1,r:.34,m:1},steel:{k:8,s:.6,b:.08,r:.26,m:1},chrome:{k:0,r:.07,m:1},brass:{k:0,r:.24,m:1},iron:{k:9,s:.5,b:.5,r:.6,m:.5},
 plastic:{k:0,r:.42},rubber:{k:4,s:.6,b:.4,r:.9},paper:{k:4,s:.7,b:.25,r:.95},wicker:{k:10,s:1,b:3,r:.75},leaf:{k:11,s:1,b:.4,r:.45,sheen:.2},skin:{k:12,s:1,b:.12,r:.55},glass:{k:0,r:.05},print:{k:2,s:1,b:.8,r:.75}}
function guess(o,m){
 if(o.mat)return MATS[o.mat]||MATS.flat
 const g=o.grain,hi=Math.max(...g),lo=Math.min(...g),r=clamp(.92-.95*Math.sqrt(o.shine),.08,.9)
 if(hi>0&&hi>lo*3)return {k:1,s:clamp(.1/hi,.5,1.6),b:.45,r:Math.min(r,.62)}
 if(hi>0&&!m.moving)return hi>=.08?{k:2,s:clamp(.25/hi,.5,1.6),b:.9,r:.95,sheen:.25}:{k:4,s:1.2,b:.5,r}
 return {k:0,r}
}
/** Small tiling picture of noise: red soft blotches, green fine grain, blue a weave, alpha specks. */
function noiseMap(){
 const S=512,d=new Uint8Array(S*S*4);let q=7;const rnd=()=>{q=q+0x6D2B79F5|0;let t=Math.imul(q^q>>>15,1|q);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
 const layer=n=>{const g=Float32Array.from({length:n*n},rnd),k=n/S;return (x,y)=>{const u=x*k,v=y*k,a=Math.floor(u),b=Math.floor(v),f=u-a,h=v-b,s=f*f*(3-2*f),t=h*h*(3-2*h),G=(i,j)=>g[(j%n)*n+i%n];return (G(a,b)*(1-s)+G(a+1,b)*s)*(1-t)+(G(a,b+1)*(1-s)+G(a+1,b+1)*s)*t}}
 const L=[8,16,32,64,128,256].map(layer),fine=layer(512),mid=layer(170)
 for(let y=0;y<S;y++)for(let x=0;x<S;x++){
  const i=4*(y*S+x),soft=L[0](x,y)*.5+L[1](x,y)*.25+L[2](x,y)*.13+L[3](x,y)*.07+L[4](x,y)*.05
  const a=x/16,b=y/16,over=(Math.floor(a)+Math.floor(b))%2,u=a%1-.5,v=b%1-.5,thread=over?Math.cos(u*Math.PI)*(.75+.25*Math.cos(v*2.4)):Math.cos(v*Math.PI)*(.75+.25*Math.cos(u*2.4))
  d[i]=255*clamp((soft-.5)*1.5+.5,0,1);d[i+1]=255*(fine(x,y)*.5+L[5](x,y)*.3+L[4](x,y)*.2);d[i+2]=255*clamp(thread*.85+.15*fine(x,y),0,1);d[i+3]=255*clamp((mid(x,y)*.6+L[5](x,y)*.4-.5)*2.4+.5,0,1)
 }
 const t=gl.createTexture();gl.activeTexture(gl.TEXTURE6);gl.bindTexture(gl.TEXTURE_2D,t);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,S,S,0,gl.RGBA,gl.UNSIGNED_BYTE,d);gl.generateMipmap(gl.TEXTURE_2D)
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);const e=gl.getExtension('EXT_texture_filter_anisotropic');if(e)gl.texParameterf(gl.TEXTURE_2D,e.TEXTURE_MAX_ANISOTROPY_EXT,4)
 gl.activeTexture(gl.TEXTURE0);return t
}
/** The part of the shader that draws the surfaces, for pages with a shader of their own. It needs: in p,n,o,no,t (place, normal, own place, own normal, uv); uniforms color, grain, mA (P3 object's surface[0]), byuv, smoothed, sampler2D noises (P3.noises);
 *  before it: vec3 V (to the eye) and N (facing it). After it: c the colour, N with the relief in it, Ng without, rough, cav (0..1, darkness in the hollows), k the pattern. */
const SURFACE=`  vec3 c=color,Ng=N;float h=0.,rough=mA.w,cav=1.;int k=int(mA.x+.5);
  vec3 a=abs(smoothed>.5?no:normalize(cross(dFdx(o),dFdy(o))));
  if(k>0){
   vec2 q=byuv>.5?t:a.z>=a.x&&a.z>=a.y?o.xy:a.y>=a.x?o.xz:o.yz;q/=mA.y;
   if(k==1){                                                // wood: long streaks and rings along the axis with the smallest grain
    vec3 g=grain;int L=0;if(g.x+g.y+g.z>0.){L=g.x<=g.y&&g.x<=g.z?0:g.y<=g.z?1:2;}
    float u=o[L]/mA.y,v=(L==0?(a.z>=a.y?o.y:o.z):L==1?(a.z>=a.x?o.x:o.z):(a.y>=a.x?o.x:o.y))/mA.y,w=(L==0?(a.z>=a.y?o.z:o.y):L==1?(a.z>=a.x?o.z:o.x):(a.y>=a.x?o.y:o.x))/mA.y;
    if(a[L]>.8){u=v;v=w;}
    float s=N4(vec2(u/2600.,v/420.+.13)).r,e=N4(vec2(u/900.,v/60.)).g,f=N4(vec2(u/240.,v/16.)).a,r1=.5+.5*sin((v/26.+s*7.)*6.283);
    c*=.74+.24*s+.14*e+.10*r1+.08*f;c=mix(c,c*vec3(1.05,.97,.88),r1*.5);h=(e*.5+f*.35)*mA.z*.5;rough+=.12*(1.-e);
   }else if(k==2){vec4 a4=N4(q/36.);float s=N4(q/700.).r,sl=N4(vec2(q.x/520.,q.y/70.)).g+N4(vec2(q.x/70.,q.y/520.)).g;c*=.58+.30*a4.b+.16*s+.20*sl;h=a4.b*mA.z*.55;cav=.8+.2*a4.b;
   }else if(k==3){float s=N4(q/60.).a,e=N4(q/25.).g,m=N4(q/800.).r,cl=N4(q/330.).a;c*=.50+.26*s+.20*e+.20*m+.26*cl;h=(s*.7+e*.5+cl*1.6)*mA.z;cav=.72+.28*s;
   }else if(k==4){float s=N4(q/1700.).r,e=N4(q/110.).g;c*=.955+.05*s+.03*e;h=e*mA.z*.35;
   }else if(k==5){float s=N4(q/520.).r,e=N4(q/90.).a;c*=.91+.13*s+.03*e;h=s*mA.z*1.5;rough+=.05*e;
   }else if(k==6){float s=N4(q/900.).r,v=N4(q/650.+s*.35).r,e=N4(q/70.).a;float vein=pow(1.-abs(v*2.-1.),14.);c*=.93+.12*s+.03*e;c=mix(c,c*vec3(.62,.63,.66),vein*.55);h=e*mA.z*.2;
   }else if(k==7){float s=N4(q/50.).a,m=N4(q/420.).r;float cr=smoothstep(.25,.55,s);c*=.84+.12*cr+.12*m;h=cr*mA.z*.35;rough+=.12*(1.-cr);
   }else if(k==8){float e=N4(vec2(q.x/900.,q.y/9.)).g;c*=.93+.12*e;h=e*mA.z*.1;rough+=.10*e;
   }else if(k==9){float s=N4(q/700.).r,e=N4(q/60.).a,f=N4(q/21.).g;c*=.70+.22*s+.20*e+.12*f;h=(e*.6+f*.35)*mA.z*.6;cav=.8+.2*e;
   }else if(k==10){vec4 a4=N4(q/150.);c*=.52+.58*a4.b;h=a4.b*mA.z;cav=.55+.45*a4.b;
   }else if(k==11){float s=N4(q/160.).r,e=N4(q/40.).g;c*=.84+.24*s+.08*e;h=e*mA.z*.3;
   }else if(k==12){float s=N4(q/190.).r,e=N4(q/36.).a;c*=vec3(.97+.05*s,.93+.08*s,.92+.09*s);h=e*mA.z*.12;}
   if(h!=0.){vec3 dx=dFdx(p),dy=dFdy(p),r1=cross(dy,N),r2=cross(N,dx);float det=dot(dx,r1);vec3 G=sign(det)*(dFdx(h)*r1+dFdy(h)*r2);N=normalize(abs(det)*N-G);if(dot(N,V)<0.)N=Ng;}
  }
`
const quad='out vec2 q; void main(){q=vec2(gl_VertexID&1,gl_VertexID>>1)*2.;gl_Position=vec4(q*2.-1.,0.,1.);}'
function init(){
 const vs=`layout(location=0) in vec3 vertex; layout(location=1) in vec3 normal; layout(location=2) in vec2 uv;
 uniform mat4 model,viewproj,lightproj; uniform float unit;
 out vec3 p,n,o,no; out vec4 ls; out vec2 t;
 void main(){o=vertex*unit;vec4 w=model*vec4(o,1.);p=w.xyz;n=mat3(model)*normal;no=normal;t=uv;ls=lightproj*w;gl_Position=viewproj*w;}`
 main=program(vs,`precision highp float; precision highp sampler2DShadow;
 in vec3 p,n,o,no; in vec4 ls; in vec2 t;
 uniform vec3 color,eyepos,sun,tint,grain,sky,skylight,floorlight,sunlight; uniform float smoothed,glow,paneK,quilt,emit,shine,byuv,exposure; uniform vec4 mA,mB,paneA,paneB; uniform vec2 screen; uniform int lamps,best; uniform vec4 lampP[6]; uniform vec3 lampC[6];
 uniform sampler2DShadow shadow; uniform sampler2D depths,noises,ao;
 out vec4 pixel;
 const vec2 DISC[16]=vec2[](vec2(.05,.02),vec2(-.42,.12),vec2(.10,-.50),vec2(.13,.42),vec2(-.326,-.406),vec2(-.840,-.074),vec2(-.696,.457),vec2(-.203,.621),vec2(.962,-.195),vec2(.473,-.480),vec2(.519,.767),vec2(.185,-.893),vec2(.507,.064),vec2(.896,.412),vec2(-.322,-.933),vec2(-.792,-.598));
 vec4 N4(vec2 q){return texture(noises,q);}
 vec3 room(vec3 R,float r){                                  // what a shiny thing mirrors: floor, walls, ceiling and a bright window on the side of the sun
  vec3 c=mix(floorlight*.75,sky*.8,smoothstep(-.25,.2,R.z));c=mix(c,skylight*1.15,smoothstep(.25,.95,R.z));
  vec3 s=normalize(vec3(sun.xy,.42*length(sun.xy)+.0001)),x=normalize(vec3(-s.y,s.x,0.));float w=.05+r*.55;
  float win=smoothstep(.34+w,.34-w,abs(dot(R,x)))*smoothstep(.36+w,.36-w,abs(R.z-.42))*step(0.,dot(R,s))*(1.-smoothstep(.02,.05+r*.2,.018-abs(dot(R,x)))*(1.-r));
  return c+sunlight*win*1.5*(1.-.75*r);
 }
 void main(){
  vec3 V=normalize(eyepos-p);
  vec3 N=smoothed>.5?normalize(n):normalize(cross(dFdx(p),dFdy(p)));
  if(dot(N,V)<0.)N=-N;
${SURFACE}  if(quilt>0.){vec2 q=abs(fract(t/quilt)-.5);c*=1.-.09*smoothstep(.455,.5,max(q.x,q.y));}
  float power=length(sun);vec3 S=sun/max(power,.0001);
  vec3 s=ls.xyz/ls.w*.5+.5;float lit=1.,facing=max(dot(N,S),0.),fg=max(dot(Ng,S),0.);
  if(s.x>0.&&s.x<1.&&s.y>0.&&s.y<1.&&s.z<1.){
   float b=.0006+.0022*(1.-fg),e=1./${SHADOW}.,an=6.283*fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584))));mat2 R=mat2(cos(an),sin(an),-sin(an),cos(an));
   float w=2.2;
   if(best>0){float d=0.,m=0.;for(int i=4;i<14;i++){float z=texture(depths,s.xy+R*DISC[i]*e*14.).r;if(z<s.z-b*1.5){d+=z;m++;}}if(m<.5)w=0.;else w=clamp((s.z-d/m)*mB.z,1.1,13.);}
   if(w>0.){lit=0.;for(int i=0;i<16;i++)lit+=texture(shadow,vec3(s.xy+R*DISC[i]*e*w,s.z-b*(1.+w*.12)));lit/=16.;}
  }
  if(paneB.y>0.){                                           // sunlight that came in through a window: bright panes, the rest a little dimmer
   vec2 g=normalize(S.xy+vec2(.0001));vec2 rel=p.xy-paneB.zw;float go=paneB.x-dot(rel,g),z=p.z+go*S.z/max(length(S.xy),.05),u=dot(rel,vec2(-g.y,g.x))-paneA.x;
   vec2 q=(vec2(u,z-paneA.y))/paneA.zw+vec2(.5,0.);float so=.012+go*.0000075,bar=.018;
   vec2 cr=vec2(floor(paneB.y),floor(fract(paneB.y)*10.+.5));vec2 f=abs(fract(q*cr)-.5)/cr;vec2 e2=.5/cr;
   float in_=smoothstep(-so,so,q.x)*smoothstep(-so,so,1.-q.x)*smoothstep(-so,so,q.y)*smoothstep(-so,so,1.-q.y)*smoothstep(bar-so,bar+so,e2.x-f.x)*smoothstep(bar-so,bar+so,e2.y-f.y);
   lit*=mix(1.-paneK*.62,1.+paneK*.55,in_);}
  float occ=best>0?texture(ao,gl_FragCoord.xy/screen).r:1.;
  float metal=mB.x,sheen=mB.y,nv=max(dot(N,V),.001),wrap=k==12?clamp((dot(N,S)+.35)/1.35,0.,1.)*mix(.55,1.,lit):facing*lit;
  vec3 up=mix(floorlight,skylight,.5+.5*N.z)+sky*.10*(1.-abs(N.z))+skylight*.16*max(dot(N.xy,normalize(S.xy+.0001)),0.);
  vec3 aoc=mix(vec3(occ),pow(vec3(occ),vec3(1.)-c*.45),.8);
  vec3 dif=up*aoc*cav+sunlight*power*wrap*mix(1.,occ,.35);
  if(k==12)dif+=vec3(.10,.03,.015)*power*(1.-abs(dot(N,S)))*lit;
  vec3 R=reflect(-V,N),F0=mix(vec3(.04),c,metal);rough=clamp(rough,.05,1.);
  vec3 F=F0+(max(vec3(1.-rough),F0)-F0)*pow(1.-nv,5.);
  vec3 H=normalize(S+V);float al=rough*rough,nh=max(dot(N,H),0.),dn=nh*nh*(al*al-1.)+1.,D=al*al/(3.1416*dn*dn+1e-5),vis=.25/mix(nv*facing+.02,1.,al*.5+.3);
  vec3 spec=room(R,rough)*F*mix(1.,occ,.8)*(1.-.55*rough)+sunlight*power*min(D*vis,24.)*F*facing*lit;
  vec3 lamp=vec3(0);
  for(int i=0;i<lamps;i++){vec3 d=lampP[i].xyz-p;float r=length(d);d/=r;float f=pow(clamp(1.-pow(r/lampP[i].w,2.),0.,1.),2.)/(1.+pow(r/(lampP[i].w*.22),2.));float nl=max(dot(N,d),0.);vec3 h2=normalize(d+V);lamp+=lampC[i]*f*(c*(1.-metal)*(nl*.85+.15)*mix(1.,occ,.6)+F*pow(max(dot(N,h2),0.),mix(90.,6.,rough))*(1.-rough)*2.*nl);}
  vec3 l=c*(1.-metal*.92)*dif+spec+lamp+c*emit;
  l+=sheen*c*pow(1.-nv,3.)*(up*occ+sunlight*power*wrap*.6)*.9;
  l=mix(l,tint,glow)*exposure;
  float Y=dot(l,vec3(.2126,.7152,.0722));l=max(mix(vec3(Y),l,.95),0.);l=mix(l,.55+.45*(1.-exp(-(l-.55)/.45)),step(.55,l));l=mix(l,l*l*(3.-2.*l),.22*step(l,vec3(1.)));
  if(exposure>5.){pixel=vec4(vec3(exposure<7.?occ:exposure<9.?lit:N.z*.5+.5),1.);return;}
  pixel=vec4(pow(max(l,0.),vec3(1./2.2))+(fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584))))-.5)/255.,1.);
 }`)
 depth=program(`layout(location=0) in vec3 vertex; uniform mat4 model,lightproj; uniform float unit;
 void main(){gl_Position=lightproj*model*vec4(vertex*unit,1.);}`,`precision highp float; void main(){}`)
 // soft darkness where things meet: looks at the depth picture round every point
 aoProg=program(quad,`precision highp float; in vec2 q; uniform sampler2D z; uniform vec4 pr; uniform float radius; out vec4 o;
 float far(float d){return pr.w/(d*2.-1.+pr.z);}
 vec3 P(vec2 u){float d=far(texture(z,u).r);return vec3((u*2.-1.)*pr.xy*d,-d);}
 void main(){float raw=texture(z,q).r;if(raw>=1.){o=vec4(1);return;}
  vec2 px=1./vec2(textureSize(z,0));vec3 p=P(q),l=P(q-vec2(px.x,0)),r=P(q+vec2(px.x,0)),b=P(q-vec2(0,px.y)),t=P(q+vec2(0,px.y));
  vec3 dx=abs(l.z-p.z)<abs(r.z-p.z)?p-l:r-p,dy=abs(b.z-p.z)<abs(t.z-p.z)?p-b:t-p,N=normalize(cross(dx,dy));
  float an=6.283*fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584)))),s=0.;
  for(int k=0;k<2;k++){float R=k==0?radius:radius*.28,sr=R/(-p.z)/pr.y*.5;
   for(int i=0;i<9;i++){float f=(float(i)+.5)/9.,g=an+float(i)*2.4+float(k);vec2 u=q+vec2(cos(g)*pr.y/pr.x,sin(g))*sr*f;vec3 v=P(u)-p;float d2=dot(v,v),vn=dot(v,N);s+=max(vn-.012*-p.z*.02-R*.02,0.)/(sqrt(d2)+1e-3)*smoothstep(R*R,0.,d2)*(k==0?1.:.8);}}
  o=vec4(pow(clamp(1.-s/18.*4.2,0.,1.),1.5));}`)
 blurProg=program(quad,`precision highp float; in vec2 q; uniform sampler2D z,a; uniform vec4 pr; out vec4 o; float far(float d){return pr.w/(d*2.-1.+pr.z);}
 void main(){vec2 px=1./vec2(textureSize(a,0));float d=far(texture(z,q).r),s=0.,w=0.;for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++){vec2 u=q+vec2(x,y)*px;float e=exp(-abs(far(texture(z,u).r)-d)/(d*.006+1.));s+=texture(a,u).r*e;w+=e;}o=vec4(s/w);}`)
 backProg=program(quad,`precision highp float; in vec2 q; uniform vec3 sky; out vec4 o; void main(){vec2 c=(q-vec2(.5,.56))*vec2(1.,.9);float v=1.06-.42*dot(c,c)-.10*(1.-q.y);o=vec4(pow(sky*v,vec3(1./2.2))+(fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584))))-.5)/255.,1.);}`)
 emptyVao=gl.createVertexArray()
 shadowTex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,shadowTex)
 gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,SHADOW,SHADOW)
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR)
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE)
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL)
 shadowBuf=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,shadowBuf);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,shadowTex,0);gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);gl.bindFramebuffer(gl.FRAMEBUFFER,null)
 plain=gl.createSampler();for(const [a,b] of [[gl.TEXTURE_COMPARE_MODE,gl.NONE],[gl.TEXTURE_MIN_FILTER,gl.NEAREST],[gl.TEXTURE_MAG_FILTER,gl.NEAREST],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]])gl.samplerParameteri(plain,a,b)
 noiseTex=noiseMap()
 gl.enable(gl.DEPTH_TEST)
 const graphite={'#bd7558':'#41464b','#484644':'#303439','#e6cfaf':'#595f65','#b04a29':'#697077'}
 robotParts=robot.meshes.map(([name,c,s],i)=>{const m=upload(creased(cpu[i].v,cpu[i].f));m.name=name;m.colors=[c,s,graphite[c]??c].map(lin);m.surface=FINISH[name]||(name.startsWith('horn')?FINISH.rim:NYLON);return m})
}
// what the robot's parts are made of: powder-printed nylon, the motors' black plastic, metal horns, a glass lens, rubber feet
const NYLON=[[4,.28,.55,.72],[0,.10,1,0]],MOTOR=[[4,.2,.12,.40],[0,0,1,0]],FINISH={hip:MOTOR,knee:MOTOR,foot:MOTOR,micro:MOTOR,cam_tool:MOTOR,chip:MOTOR,rim:[[0,1,0,.30],[1,0,1,0]],lens:[[0,1,0,.06],[0,0,1,0]],shoe:[[4,.3,.6,.92],[0,0,1,0]],boot:[[4,.3,.6,.92],[0,0,1,0]],fpad:[[4,.3,.6,.92],[0,0,1,0]],ribbon:[[0,1,0,.35],[0,0,1,0]],board:[[0,1,0,.35],[0,0,1,0]],pi:[[0,1,0,.35],[0,0,1,0]]}
/** The robot's CAD triangles with directions per corner: round parts smooth, edges over 35 degrees sharp. */
function creased(v,f){
 const n=f.length/3,F=new Float32Array(3*n),A=new Float32Array(3*n),near=new Map(),id=new Int32Array(v.length/3);for(let k=0;k<id.length;k++){const key=(v[3*k]+32768)*4294967296+(v[3*k+1]+32768)*65536+v[3*k+2]+32768;let e=near.get(key);if(e===undefined){e=near.size;near.set(key,e)}id[k]=e}
 const at_=Array.from({length:near.size},()=>[]);for(let t=0;t<n;t++){const [a,b,c]=[3*f[3*t],3*f[3*t+1],3*f[3*t+2]],ux=v[b]-v[a],uy=v[b+1]-v[a+1],uz=v[b+2]-v[a+2],wx=v[c]-v[a],wy=v[c+1]-v[a+1],wz=v[c+2]-v[a+2],x=uy*wz-uz*wy,y=uz*wx-ux*wz,z=ux*wy-uy*wx,l=Math.hypot(x,y,z)||1;F.set([x/l,y/l,z/l],3*t);A.set([x,y,z],3*t);for(let k=0;k<3;k++)at_[id[f[3*t+k]]].push(t)}
 const P=new Int16Array(9*n),N=new Float32Array(9*n),I=3*n>65535?new Uint32Array(3*n):new Uint16Array(3*n)
 for(let t=0;t<n;t++)for(let k=0;k<3;k++){const o=3*t+k,q=f[o];let x=0,y=0,z=0;for(const e of at_[id[q]])if(F[3*e]*F[3*t]+F[3*e+1]*F[3*t+1]+F[3*e+2]*F[3*t+2]>.82){x+=A[3*e];y+=A[3*e+1];z+=A[3*e+2]}const l=Math.hypot(x,y,z)||1;P[3*o]=v[3*q];P[3*o+1]=v[3*q+1];P[3*o+2]=v[3*q+2];N[3*o]=l>1?x/l:F[3*t];N[3*o+1]=l>1?y/l:F[3*t+1];N[3*o+2]=l>1?z/l:F[3*t+2];I[o]=o}
 return {p:P,n:N,i:I}
}
/** The pictures the soft darkness is worked out in, at half the size of the canvas. */
function halfSize(w,h){
 if(half&&half.w===w&&half.h===h)return;if(half){for(const t of [half.z,half.a,half.b])gl.deleteTexture(t);for(const f of [half.fz,half.fa,half.fb])gl.deleteFramebuffer(f)}
 const tex=(f,filter)=>{const t=gl.createTexture();gl.activeTexture(gl.TEXTURE5);gl.bindTexture(gl.TEXTURE_2D,t);gl.texStorage2D(gl.TEXTURE_2D,1,f,w,h);for(const [a,b] of [[gl.TEXTURE_MIN_FILTER,filter],[gl.TEXTURE_MAG_FILTER,filter],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]])gl.texParameteri(gl.TEXTURE_2D,a,b);return t}
 const buf=(t,at)=>{const f=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,at,gl.TEXTURE_2D,t,0);if(at===gl.DEPTH_ATTACHMENT){gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE)}return f}
 const z=tex(gl.DEPTH_COMPONENT24,gl.NEAREST),a=tex(gl.R8,gl.LINEAR),b=tex(gl.R8,gl.LINEAR)
 half={w,h,z,a,b,fz:buf(z,gl.DEPTH_ATTACHMENT),fa:buf(a,gl.COLOR_ATTACHMENT0),fb:buf(b,gl.COLOR_ATTACHMENT0)};gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.activeTexture(gl.TEXTURE0)
}
function contact(){
 const w=Math.max(8,canvas.width>>1),h=Math.max(8,canvas.height>>1);halfSize(w,h)
 gl.viewport(0,0,w,h);gl.bindFramebuffer(gl.FRAMEBUFFER,half.fz);gl.clear(gl.DEPTH_BUFFER_BIT);gl.useProgram(depth.p);gl.uniformMatrix4fv(depth.u('lightproj'),false,VP);pass(depth,'look')
 const t=Math.tan(view.fov*D/2),n=Math.max(20,view.dist/40),f=view.dist*4+8000,pr=[t*W/H,t,-(f+n)/(f-n),-2*f*n/(f-n)]
 gl.disable(gl.DEPTH_TEST);gl.bindVertexArray(emptyVao)
 const step=(pg,fb,list)=>{gl.bindFramebuffer(gl.FRAMEBUFFER,fb);gl.useProgram(pg.p);list.forEach(([u,x],k)=>{gl.activeTexture(gl.TEXTURE4+k);gl.bindTexture(gl.TEXTURE_2D,x);gl.uniform1i(pg.u(u),4+k)});gl.uniform4fv(pg.u('pr'),pr);if(pg===aoProg)gl.uniform1f(pg.u('radius'),scene.contact??clamp(view.dist*.09,35,360));gl.drawArrays(gl.TRIANGLES,0,3)}
 step(aoProg,half.fa,[['z',half.z]]);step(blurProg,half.fb,[['z',half.z],['a',half.a]])
 gl.enable(gl.DEPTH_TEST);gl.bindVertexArray(null);gl.activeTexture(gl.TEXTURE0)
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
 const mesh=upload(g,o.dynamic);mesh.moving=!!o.dynamic;const obj={mesh,model:ONE,color:'#cccccc',cast:true,visible:true,grain:[0,0,0],quilt:0,shine:.08,emit:0,glow:0,tint:'#ffffff',...o}
 obj.rgb=lin(obj.color);obj.paint=c=>{obj.color=c;obj.rgb=lin(c)};const S=guess(obj,mesh);obj.surface=[[S.k,S.s*(obj.scale??1)||1,S.b||0,obj.rough??S.r],[S.m||0,S.sheen||0,1,0]];obj.byuv=mesh.moving&&!!g.uv&&!!o.mat;scene.objects.push(obj);return obj
}
const BODY=[[0,1,0,.5],[0,0,1,0]]                            // the robot's printed nylon and its motors
function drawMesh(prog,m,model,o,color){
 gl.uniformMatrix4fv(prog.u('model'),false,model);gl.uniform1f(prog.u('unit'),m.unit)
 if(prog===main){
  gl.uniform3fv(prog.u('color'),color);gl.uniform1f(prog.u('smoothed'),m.smooth?1:0);gl.uniform3fv(prog.u('grain'),o?o.grain:[0,0,0]);gl.uniform1f(prog.u('quilt'),o?o.quilt:0)
  gl.uniform1f(prog.u('byuv'),o&&o.byuv?1:0);const sf=o&&o.surface||m.surface||BODY;gl.uniform4fv(prog.u('mA'),sf[0]);gl.uniform4f(prog.u('mB'),sf[1][0],sf[1][1],scene.radius*4*.9,0);gl.uniform1f(prog.u('emit'),o?o.emit:0);gl.uniform1f(prog.u('glow'),o?o.glow:0);if(o&&o.glow)gl.uniform3fv(prog.u('tint'),lin(o.tint))
 }
 gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.count,m.type,0)
}
const DRAWER=robot.meshes.findIndex(m=>m[0]==='drawer'),BRICK=robot.meshes.findIndex(m=>m[0]==='brick')
/** The robot body's frame in the room: where it stands, its heading, and the height of what it stands on. */
const robotBase=()=>mul(move(0,0,bot.z),baseOf(bodyPose()))
const legFrames=()=>{const base=robotBase();return sim.q.map((q,i)=>frames(i,q).map(m=>mul(base,m)))}
function pass(prog,shadowPass){
 for(const o of scene.objects){
  if(!o.visible)continue
  if(shadowPass==='look'){if(o.hid||o.clear)continue}else if(shadowPass){if(!o.cast)continue}else if(o.hide&&(o.hid=!!o.hide(eye)))continue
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
 const d=Math.min(devicePixelRatio||1,2)*crisp
 for(const c of stage.querySelectorAll('canvas'))if(c.width!==Math.round(W*d)||c.height!==Math.round(H*d)){c.width=Math.round(W*d);c.height=Math.round(H*d)}
 gl.bindFramebuffer(gl.FRAMEBUFFER,shadowBuf);gl.viewport(0,0,SHADOW,SHADOW);gl.clear(gl.DEPTH_BUFFER_BIT)
 gl.useProgram(depth.p);gl.uniformMatrix4fv(depth.u('lightproj'),false,LP);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(1.5,3);pass(depth,true);gl.disable(gl.POLYGON_OFFSET_FILL)
 if(quality>0&&scene.objects.length)contact()
 gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.viewport(0,0,canvas.width,canvas.height)
 const bg=lin(scene.sky).map(v=>Math.pow(v,1/2.2));gl.clearColor(bg[0],bg[1],bg[2],1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 if(scene.objects.length){gl.disable(gl.DEPTH_TEST);gl.useProgram(backProg.p);gl.uniform3fv(backProg.u('sky'),lin(scene.sky));gl.bindVertexArray(emptyVao);gl.drawArrays(gl.TRIANGLES,0,3);gl.bindVertexArray(null);gl.enable(gl.DEPTH_TEST)}
 gl.useProgram(main.p);gl.uniformMatrix4fv(main.u('viewproj'),false,VP);gl.uniformMatrix4fv(main.u('lightproj'),false,LP)
 gl.uniform3fv(main.u('eyepos'),eye);gl.uniform3fv(main.u('sun'),scene.sun);gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,shadowTex);gl.uniform1i(main.u('shadow'),0)
 const L=scene.lamps.slice(0,6);gl.uniform3fv(main.u('sky'),lin(scene.sky));for(const k of ['sunlight','skylight','floorlight'])gl.uniform3fv(main.u(k),scene[k]);gl.uniform1f(main.u('exposure'),scene.exposure);gl.uniform1i(main.u('best'),quality);gl.uniform2f(main.u('screen'),canvas.width,canvas.height)
 const w=scene.panes;gl.uniform4fv(main.u('paneB'),w?[w.far,w.cols+w.rows/10,...(w.at||scene.centre).slice(0,2)]:[0,0,0,0]);if(w){gl.uniform4fv(main.u('paneA'),[w.u,w.z,w.w,w.h]);gl.uniform1f(main.u('paneK'),w.k)}
 gl.uniform1i(main.u('lamps'),L.length);if(L.length){gl.uniform4fv(main.u('lampP'),L.flatMap(l=>[...l.p,l.reach??1800]));gl.uniform3fv(main.u('lampC'),L.flatMap(l=>lin(l.color||'#ffd9a0').map(v=>v*(l.power??1))))}
 gl.activeTexture(gl.TEXTURE5);gl.bindTexture(gl.TEXTURE_2D,half?half.b:noiseTex);gl.uniform1i(main.u('ao'),5);gl.activeTexture(gl.TEXTURE6);gl.bindTexture(gl.TEXTURE_2D,noiseTex);gl.uniform1i(main.u('noises'),6)
 gl.activeTexture(gl.TEXTURE7);gl.bindTexture(gl.TEXTURE_2D,shadowTex);gl.bindSampler(7,plain);gl.uniform1i(main.u('depths'),7);gl.activeTexture(gl.TEXTURE0)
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
// Slower graphics chips: first a slightly coarser picture, then without the soft darkness. Not while a script is taking pictures.
let slow=0,seen=0
function pace(ms){if(navigator.webdriver||document.hidden||ms>400)return;if(++seen<40)return;slow+=((ms>30?1:0)-slow)*.03;if(slow>.75&&seen>120){seen=0;slow=0;if(crisp>.7)crisp*=.84;else if(quality>0)quality=0}}
function loop(now){
 const dt=Math.min(.05,(now-before)/1000||0);pace(now-before);before=now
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
 bot,teleport,stepRobot,robotBase,legFrames,wrap,mix,rein,drive,still,leanFor,reach,pitch,armPath,walk,wait,lean,freeLeg,arm,armVia,plantLeg,app,run,skip,start,zoom,buttons,stats,MATS,SURFACE,get noises(){return noiseTex},
 get quality(){return quality},set quality(v){quality=v},
 get finish(){return finish},set finish(v){finish=v}}
})()
