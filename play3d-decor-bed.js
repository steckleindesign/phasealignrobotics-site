'use strict'
// Bedrooms and nurseries for the 3D pages: bed frames, mattresses, pillows, a duvet that is drawn from a grid of points, clothes, shoes, toys.
// Loaded after play3d.js and play3d-decor.js, before the page's own script. mm, z up. Same conventions as DECOR: pieces face -y, at is the middle on the floor, turn in degrees.
const DECOR_BED=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,normals,merge,moved,facet,put,refresh,sub,add,mulS,norm,cross,dot,len}=P3
const {M,X,Y,Z,wood,shade,blend,randoms,turnY,piece,lathe,sheet,puff,piping,pillow,mould,plate,disc,taper,books}=DECOR
const PI=Math.PI,sq=v=>v*v,soft=(a,b,v)=>{const t=clamp((v-a)/(b-a),0,1);return t*t*(3-2*t)}

// ---- tools
/** A block with rounded edges whose skin is pushed in or out by f(face axis, side, x, y, z). fine: distance of the points near the ends, step: in the middle. */
function softBox(lo,hi,r,f,step=60,fine=18){
 const c=[0,1,2].map(k=>(lo[k]+hi[k])/2),h=[0,1,2].map(k=>(hi[k]-lo[k])/2);r=Math.min(r,...h);const P=[],I=[]
 const axis=k=>{const e=h[k]-r,a=[];for(let j=4;j>0;j--)a.push(-e-r*Math.tan(j/4*PI/4));const g=[];for(let x=0,d=fine;x<e;x+=d,d=Math.min(step,x<150?fine:d*1.35))g.push(x-e);for(const x of g)a.push(x);if(g.at(-1)<-1)a.push(0);for(const x of g.slice().reverse())if(-x>.5||g.at(-1)>=-1)a.push(-x);for(let j=1;j<=4;j++)a.push(e+r*Math.tan(j/4*PI/4));return a}
 for(let F=0;F<6;F++){const k=F>>1,s=F&1?1:-1,u=(k+1)%3,v=(k+2)%3,au=axis(u),av=axis(v),base=P.length/3,w=av.length
  for(const a of au)for(const b of av){const q=[0,0,0];q[k]=s*h[k];q[u]=a;q[v]=b;const e=q.map((x,j)=>clamp(x,-(h[j]-r),h[j]-r)),d=norm(sub(q,e)),p=[0,1,2].map(j=>c[j]+e[j]+d[j]*r),g=f?f(k,s,...p)*Math.max(0,1-sq(sq(a/h[u])))*Math.max(0,1-sq(sq(b/h[v]))):0;p[k]+=s*g;P.push(...p)}
  for(let a=0;a<au.length-1;a++)for(let b=0;b<w-1;b++){const i0=base+a*w+b,i1=i0+w;s>0?I.push(i0,i1,i1+1,i0,i1+1,i0+1):I.push(i0,i1+1,i1,i0,i0+1,i1+1)}}
 return {p:P,i:I,n:normals(P,I,true)}
}
/** A closed smooth surface where f(p)=0 inside the box lo..hi, cells of size c (for plush, animals, anything that grows together). */
function flesh(f,lo,hi,c){
 const n=[0,1,2].map(k=>Math.ceil((hi[k]-lo[k])/c)+1),[nx,ny,nz]=n,id=(x,y,z)=>(z*ny+y)*nx+x,F=new Float32Array(nx*ny*nz),V=new Int32Array(nx*ny*nz).fill(-1),P=[],N=[],I=[]
 for(let z=0;z<nz;z++)for(let y=0;y<ny;y++)for(let x=0;x<nx;){const v=f([lo[0]+x*c,lo[1]+y*c,lo[2]+z*c]),skip=Math.max(1,Math.floor(v/c*.6));for(let k=0;k<skip&&x<nx;k++)F[id(x++,y,z)]=v}
 const E=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]],e=c*.15
 for(let z=0;z<nz-1;z++)for(let y=0;y<ny-1;y++)for(let x=0;x<nx-1;x++){
  const v=[];let m=0;for(let k=0;k<8;k++){v[k]=F[id(x+(k&1),y+(k>>1&1),z+(k>>2))];if(v[k]<0)m|=1<<k}if(!m||m===255)continue
  const s=[0,0,0];let q=0;for(const [a,b] of E)if((v[a]<0)!==(v[b]<0)){const t=v[a]/(v[a]-v[b]);for(let r=0;r<3;r++)s[r]+=(a>>r&1)+((b>>r&1)-(a>>r&1))*t;q++}
  const p=[lo[0]+(x+s[0]/q)*c,lo[1]+(y+s[1]/q)*c,lo[2]+(z+s[2]/q)*c];V[id(x,y,z)]=P.length/3;P.push(...p);N.push(...norm([0,1,2].map(k=>{const a=p.slice(),b=p.slice();a[k]+=e;b[k]-=e;return f(a)-f(b)})))}
 const quad=(a,b,d,g,flip)=>{if(a<0||b<0||d<0||g<0)return;flip?I.push(a,b,d,a,d,g):I.push(a,d,b,a,g,d)}
 for(let z=1;z<nz-1;z++)for(let y=1;y<ny-1;y++)for(let x=1;x<nx-1;x++){const a=F[id(x,y,z)]<0
  if(a!==F[id(x+1,y,z)]<0)quad(V[id(x,y-1,z-1)],V[id(x,y,z-1)],V[id(x,y,z)],V[id(x,y-1,z)],a)
  if(a!==F[id(x,y+1,z)]<0)quad(V[id(x-1,y,z-1)],V[id(x-1,y,z)],V[id(x,y,z)],V[id(x,y,z-1)],a)
  if(a!==F[id(x,y,z+1)]<0)quad(V[id(x-1,y-1,z)],V[id(x,y-1,z)],V[id(x,y,z)],V[id(x-1,y,z)],a)}
 return {p:P,n:N,i:I}
}
/** A rounded bar from a to b as a distance, thickness ra to rb. */
const bone=(a,b,ra,rb=ra)=>{const d=sub(b,a),l=dot(d,d)||1;return p=>{const e=sub(p,a),t=clamp(dot(e,d)/l,0,1);return Math.hypot(e[0]-d[0]*t,e[1]-d[1]*t,e[2]-d[2]*t)-ra-(rb-ra)*t}}
/** An ellipsoid as a distance (roughly). */
const egg=(c,r)=>{const m=Math.min(...r);return p=>{const k=Math.hypot((p[0]-c[0])/r[0],(p[1]-c[1])/r[1],(p[2]-c[2])/r[2]);return (k-1)*m*(k>1?1.0:1)}}
const grow=(list,k)=>p=>{let d=1e9;for(const f of list){const v=f(p),h=Math.max(k-Math.abs(d-v),0)/k;d=Math.min(d,v)-h*h*k*.25}return d}
/** Narrower towards the top: scales x and y about (cx,cy) from 1 at z0 to kx, ky at z1. */
function pinch(g,z0,z1,kx,ky,cx=0,cy=0){const p=[];for(let k=0;k<g.p.length;k+=3){const t=clamp((g.p[k+2]-z0)/(z1-z0),0,1);p.push(cx+(g.p[k]-cx)*(1+(kx-1)*t),cy+(g.p[k+1]-cy)*(1+(ky-1)*t),g.p[k+2])}return {p,i:g.i,n:g.n?normals(p,g.i,true):null}}
/** A thread of stitches along points: short dashes. */
function stitches(pts,l=7,gap=4,r=.7){const o=[];let q=0;for(let k=1;k<pts.length;k++){const a=pts[k-1],b=pts[k],d=len(sub(b,a)),u=mulS(sub(b,a),1/(d||1));for(;q<d;q+=l+gap)o.push(tube([add(a,mulS(u,q)),add(a,mulS(u,Math.min(d,q+l)))],r,4));q-=d}return o}
/** A flat mark in the x-y plane at height 0..t: 'circle','star','heart','square','triangle','moon','cloud' or a letter A to F, about 2r across. */
function mark(kind,r,t=.5){
 const arc=(cx,cy,q,a,b,n=14)=>Array.from({length:n+1},(_,k)=>{const w=(a+(b-a)*k/n)*D;return [cx+q*Math.cos(w),cy+q*Math.sin(w)]}),bar=(a,b,w=r*.26)=>{const l=Math.hypot(b[0]-a[0],b[1]-a[1]),n=[-(b[1]-a[1])/l*w/2,(b[0]-a[0])/l*w/2];return plate([[a[0]+n[0],a[1]+n[1]],[a[0]-n[0],a[1]-n[1]],[b[0]-n[0],b[1]-n[1]],[b[0]+n[0],b[1]+n[1]]],0,t)}
 const s=(x,y)=>[x*r*.62,y*r*.8],curve=(cx,cy,q,a,b)=>{const p=arc(cx,cy,q,a,b,10),o=[];for(let k=1;k<p.length;k++)o.push(bar(p[k-1],p[k]));return o}
 if(kind==='circle')return plate(arc(0,0,r,0,345,23),0,t)
 if(kind==='square')return plate([[-r,-r],[r,-r],[r,r],[-r,r]].map(p=>p.map(v=>v*.8)),0,t)
 if(kind==='triangle')return plate([[-r*.95,-r*.7],[r*.95,-r*.7],[0,r*.95]],0,t)
 if(kind==='star'){const p=[0,0,0,0,0,t],i=[];for(let k=0;k<10;k++){const a=(90+k*36)*D,q=k%2?r*.44:r;for(const z of [0,t])p.push(q*Math.cos(a),q*Math.sin(a),z)}for(let k=0;k<10;k++){const a=2+2*k,b=2+2*((k+1)%10);i.push(1,a+1,b+1,a,b,b+1,a,b+1,a+1)}return {p,i}}
 if(kind==='heart')return merge([plate(arc(-r*.45,r*.3,r*.5,0,345,20),0,t),plate(arc(r*.45,r*.3,r*.5,0,345,20),0,t),plate([[-r*.88,r*.06],[0,-r*.9],[r*.88,r*.06],[0,r*.45]],0,t*.98)])
 if(kind==='cloud')return merge([plate(arc(-r*.5,0,r*.38,0,345,18),0,t),plate(arc(0,r*.2,r*.52,0,345,20),0,t*.97),plate(arc(r*.52,0,r*.4,0,345,18),0,t*.94),plate([[-r*.5,-r*.38],[r*.52,-r*.4],[r*.52,r*.1],[-r*.5,r*.1]],0,t*.9)])
 if(kind==='moon'){const a=arc(0,0,r,60,300,20),b=arc(r*.42,0,r*.80,72,288,20),p=[],i=[];for(let k=0;k<=20;k++)for(const q of [a[k],b[k]])for(const z of [0,t])p.push(...q,z);for(let k=0;k<20;k++){const c=4*k;i.push(c+1,c+5,c+7,c+1,c+7,c+3,c,c+4,c+5,c,c+5,c+1,c+2,c+3,c+7,c+2,c+7,c+6)}return {p,i}}
 const L={A:[bar(s(-1,-1),s(0,1)),bar(s(1,-1),s(0,1)),bar(s(-.6,-.25),s(.6,-.25))],B:[bar(s(-.8,-1),s(-.8,1)),...curve(-r*.2,r*.4,r*.38,-90,90),...curve(-r*.2,-r*.4,r*.42,-90,90),bar([-r*.5,r*.78],[-r*.2,r*.78]),bar([-r*.5,0],[-r*.2,0]),bar([-r*.5,-r*.82],[-r*.2,-r*.82])],C:curve(r*.05,0,r*.7,50,310),D:[bar(s(-.8,-1),s(-.8,1)),...curve(-r*.3,0,r*.78,-90,90)],E:[bar(s(-.7,-1),s(-.7,1)),bar(s(-.7,.9),s(.8,.9)),bar(s(-.7,0),s(.6,0)),bar(s(-.7,-.9),s(.8,-.9))],F:[bar(s(-.7,-1),s(-.7,1)),bar(s(-.7,.9),s(.8,.9)),bar(s(-.7,0),s(.6,0))]}
 return merge(L[kind]||L.A)
}

// ---- the duvet: a sheet of points turned into something thick, sewn into boxes, printed, with a hemmed edge
/** o: nx, ny points across and along; w, l its size when flat (mm); sub: how many times finer it is drawn; thick: half its thickness; box: size of the sewn boxes (0: none); swell: how much the filling puffs between the seams (0..1);
 *  face(u,v), back(u,v): which colour (index into colors) a spot has, u and v in mm; colors; rim: colour index of the edge; mat; crease: depth of the small creases (mm); opt: more put() options.
 *  returns {objs, update(points)}: points are nx*ny*3 numbers, row by row. */
function duvet(o){
 const {nx,ny,w,l,sub=2,thick=12,box:cell=200,swell=.55,face=()=>0,back=()=>0,colors=['#ffffff'],rim=0,mat='cotton',crease=2.2,opt={}}=o
 const FX=(nx-1)*sub+1,FY=(ny-1)*sub+1,n=FX*FY,q=randoms(o.seed||5),ph=Array.from({length:8},()=>q()*7),T=new Float32Array(n),Wv=new Float32Array(n)
 for(let i=0;i<FY;i++)for(let j=0;j<FX;j++){
  const u=j/(FX-1)*w,v=i/(FY-1)*l,e=Math.min(u,w-u,v,l-v),k=i*FX+j,edge=Math.sqrt(1-sq(1-clamp((e+3)/26,0,1)))
  const s=cell?Math.pow(Math.abs(Math.sin(u/cell*PI)*Math.sin(v/cell*PI)),.42):1
  T[k]=thick*(1-swell+swell*1.12*s)*Math.max(.24,edge)
  Wv[k]=crease*edge*(Math.sin(u*.047+Math.sin(v*.021+ph[0])*2.4+ph[1])*Math.sin(v*.039+Math.sin(u*.027+ph[2])*2+ph[3])*.7+.5*Math.sin(u*.021+v*.063+ph[4]+Math.sin(v*.017+ph[5])*1.6))*(cell?.45+.55*s:1)
 }
 // which finished point goes into which colour's shape
 const G=colors.map(()=>({at:new Map(),src:[],i:[]})),take=(g,s)=>{let k=g.at.get(s);if(k===undefined){k=g.src.length;g.at.set(s,k);g.src.push(s)}return k}
 for(let i=0;i<FY-1;i++)for(let j=0;j<FX-1;j++){const a=i*FX+j,u=(j+.5)/(FX-1)*w,v=(i+.5)/(FY-1)*l,f=G[face(u,v)],b=G[back(u,v)],c=[a,a+1,a+FX+1,a+FX].map(k=>take(f,k)),d=[a,a+1,a+FX+1,a+FX].map(k=>take(b,k+n));f.i.push(c[0],c[1],c[2],c[0],c[2],c[3]);b.i.push(d[0],d[2],d[1],d[0],d[3],d[2])}
 const loop=[];for(let j=0;j<FX;j++)loop.push([j,FX+j]);for(let i=1;i<FY;i++)loop.push([i*FX+FX-1,i*FX+FX-2]);for(let j=FX-2;j>=0;j--)loop.push([(FY-1)*FX+j,(FY-2)*FX+j]);for(let i=FY-2;i>0;i--)loop.push([i*FX,i*FX+1])
 {const g=G[rim];loop.forEach((_,k)=>{const a=2*n+3*k,b=2*n+3*((k+1)%loop.length);for(const r of [0,1]){const c=[a+r,b+r,b+r+1,a+r+1].map(s=>take(g,s));g.i.push(c[0],c[2],c[1],c[0],c[3],c[2])}})}
 const all=2*n+3*loop.length,P=new Float32Array(3*all),N=new Float32Array(3*all),C=new Float32Array(3*n),R=new Float32Array(3*ny*FX),uvOf=s=>s<2*n?[(s%n)%FX/(FX-1)*w,((s%n)/FX|0)/(FY-1)*l]:(k=>[(k%FX)/(FX-1)*w,(k/FX|0)/(FY-1)*l])(loop[(s-2*n)/3|0][0])
 const Wt=Array.from({length:sub},(_,k)=>{const t=k/sub;return [(-t+2*t*t-t*t*t)/2,(2-5*t*t+3*t*t*t)/2,(t+4*t*t-3*t*t*t)/2,(-t*t+t*t*t)/2]})
 const out=G.map((g,k)=>g.src.length?{src:Int32Array.from(g.src),p:new Float32Array(3*g.src.length),n:new Float32Array(3*g.src.length),obj:put({p:new Float32Array(3*g.src.length),n:new Float32Array(3*g.src.length),uv:g.src.flatMap(uvOf),i:g.i},{color:colors[k],mat,dynamic:true,quilt:cell,...opt})}:null).filter(Boolean)
 const cross_=(A,off,N_,no,flip)=>{for(let i=0;i<FY;i++)for(let j=0;j<FX;j++){const k=i*FX+j,a=off+3*(j?k-1:k),b=off+3*(j<FX-1?k+1:k),c=off+3*(i?k-FX:k),d=off+3*(i<FY-1?k+FX:k),ux=A[b]-A[a],uy=A[b+1]-A[a+1],uz=A[b+2]-A[a+2],vx=A[d]-A[c],vy=A[d+1]-A[c+1],vz=A[d+2]-A[c+2];let x=uy*vz-uz*vy,y=uz*vx-ux*vz,z=ux*vy-uy*vx;const m=flip/(Math.sqrt(x*x+y*y+z*z)||1),e=no+3*k;N_[e]=x*m;N_[e+1]=y*m;N_[e+2]=z*m}}
 const mid=new Float32Array(3*n)
 function update(S){
  for(let i=0;i<ny;i++)for(let j=0;j<FX;j++){const t=j%sub,a=Math.min(nx-1,(j/sub)|0),e=3*(i*FX+j);if(!t){const s=3*(i*nx+a);R[e]=S[s];R[e+1]=S[s+1];R[e+2]=S[s+2];continue}
   const w4=Wt[t],b=3*(i*nx+a),c=b+3,A=a?b-3:b,d=a<nx-2?c+3:c;for(let r=0;r<3;r++){const pa=a?S[A+r]:2*S[b+r]-S[c+r],pd=a<nx-2?S[d+r]:2*S[c+r]-S[b+r];R[e+r]=w4[0]*pa+w4[1]*S[b+r]+w4[2]*S[c+r]+w4[3]*pd}}
  for(let i=0;i<FY;i++){const t=i%sub,a=Math.min(ny-1,(i/sub)|0),w4=Wt[t];for(let j=0;j<FX;j++){const e=3*(i*FX+j),b=3*(a*FX+j);if(!t){C[e]=R[b];C[e+1]=R[b+1];C[e+2]=R[b+2];continue}const c=b+3*FX;for(let r=0;r<3;r++){const pa=a?R[b-3*FX+r]:2*R[b+r]-R[c+r],pd=a<ny-2?R[c+3*FX+r]:2*R[c+r]-R[b+r];C[e+r]=w4[0]*pa+w4[1]*R[b+r]+w4[2]*R[c+r]+w4[3]*pd}}}
  cross_(C,0,mid,0,1)
  for(let k=0;k<n;k++){const e=3*k,f=e+3*n,t=T[k],c=Wv[k];for(let r=0;r<3;r++){P[e+r]=C[e+r]+mid[e+r]*(t+c);P[f+r]=C[e+r]-mid[e+r]*(t-c)}}
  cross_(P,0,N,0,1);cross_(P,3*n,N,3*n,-1)
  loop.forEach(([k,m],r)=>{const e=3*k,f=3*m,g=6*n+9*r;let x=C[e]-C[f],y=C[e+1]-C[f+1],z=C[e+2]-C[f+2];const h=1/(Math.sqrt(x*x+y*y+z*z)||1);x*=h;y*=h;z*=h;for(let c=0;c<3;c++){const o_=[x,y,z][c];P[g+c]=P[e+c];P[g+3+c]=C[e+c]+o_*3.2;P[g+6+c]=P[e+3*n+c];N[g+c]=N[e+c]*.6+o_*.6;N[g+3+c]=o_;N[g+6+c]=N[e+3*n+c]*.6+o_*.6}})
  for(const g of out){const {src,p,n:nn}=g;for(let k=0;k<src.length;k++){const a=3*src[k],b=3*k;p[b]=P[a];p[b+1]=P[a+1];p[b+2]=P[a+2];nn[b]=N[a];nn[b+1]=N[a+1];nn[b+2]=N[a+2]}refresh(g.obj.mesh,{p,n:nn})}
 }
 return {objs:out.map(g=>g.obj),update}
}
/** Prints for the duvet: functions of u, v (mm) that answer 0 (ground), 1, 2. */
const PRINT={
 plain:()=>()=>0,
 stripes:(p=80,a=13)=>u=>u%p<a?1:0,
 pane:(p=200,a=13,at=100)=>(u,v)=>(u+at)%p<a||(v+at)%p<a?1:0,
 gingham:(p=80)=>(u,v)=>(u%(2*p)<p?1:0)+(v%(2*p)<p?1:0),
 border:(w,l,d=90,a=26)=>(u,v)=>{const e=Math.min(u,w-u,v,l-v);return e>d&&e<d+a||e>d+a*1.8&&e<d+a*2.3?1:0},
 bands:(l,at=[.12,.16,.2],a=30)=>(u,v)=>at.some(t=>Math.abs(v-l*t)<a/2)?1:0,
}

// ---- the bed
/** A mattress in its fitted sheet. The top is flat at hi[2]; the sheet pulls into folds at the corners. */
function mattress(o){
 const {lo,hi,color='#f4f0e6',mat='cotton',r=38,seed=2}=o,q=randoms(seed),a=q()*6,b=q()*6
 const fold=(k,s,x,y,z)=>{if(k===2)return s>0?-1.2+.9*Math.sin(x*.017+a+Math.sin(y*.006)*2)*Math.sin(y*.011+b):0
  const t=k?x:y,d=Math.min(t-(k?lo[0]:lo[1]),(k?hi[0]:hi[1])-t),dep=hi[2]-z,h=hi[2]-lo[2];return 5.5*Math.exp(-d/95)*Math.sin((d*.75+dep*.55)*.13+a)*soft(0,60,dep)+2.2*Math.sin(t*.021+dep*.012+b)*soft(20,h*.7,dep)*Math.sin(dep/h*PI)}
 return piece(o,to=>{to({color,mat},softBox(lo,hi,r,fold,46,17));const g=[];for(const z of [lo[2]+16])g.push(piping(lo[0]+3,lo[1]+3,hi[0]-3,hi[1]-3,z,r,3.6));to({color:shade(color,-.10),mat},g)})
}
/** The base: 'upholstered' (padded, piped, on turned feet), 'wood' (rails with a shadow gap, on legs) or 'plinth'. */
function base(o){
 const {lo,hi,style='upholstered',color='#8d8377',mat='linen',legs='#4a3426',wm='oak',foot=90}=o
 return piece(o,to=>{
  const z0=lo[2],z1=hi[2]
  if(style==='upholstered'){to({color,mat},softBox([lo[0],lo[1],z0],[hi[0],hi[1],z1],22,(k,s,x,y,z)=>k===2?0:1.4*Math.sin((k?x:y)*.013+k)*Math.sin((z-z0)/(z1-z0)*PI),70,24));to({color:shade(color,-.2),mat},piping(lo[0]-1,lo[1]-1,hi[0]+1,hi[1]+1,z1-15,24,3.4),piping(lo[0]-1,lo[1]-1,hi[0]+1,hi[1]+1,z0+15,24,3.4))
   to(wood(legs,Z,'walnut'),...[-1,1].flatMap(a=>[-1,0,1].map(b=>taper((a>0?hi[0]:lo[0])-a*75,b?(b>0?hi[1]:lo[1])-b*75:(lo[1]+hi[1])/2,0,z0+4,16,27,a*10,b*10))))
  }else{
   const x=wood(color,X,wm),y=wood(color,Y,wm),t=34,hgt=o.rail||z1-z0;to(y,roundBox([lo[0],lo[1]+t-4,z1-hgt],[lo[0]+t,hi[1],z1],7,2),roundBox([hi[0]-t,lo[1]+t-4,z1-hgt],[hi[0],hi[1],z1],7,2));to(x,roundBox([lo[0],lo[1],z1-hgt],[hi[0],lo[1]+t,z1],9,3))
   to(wood(shade(color,-.35),X,wm),box([lo[0]+t,lo[1]+t,z1-60],[hi[0]-t,hi[1],z1-40]))
   if(style==='plinth')to(wood(shade(color,-.45),X,wm),box([lo[0]+50,lo[1]+60,0],[hi[0]-50,hi[1]-10,z1-hgt+6]));else to(wood(shade(color,-.05),Z,wm),...[-1,1].flatMap(a=>[-1,1].map(b=>taper((a>0?hi[0]:lo[0])-a*48,(b>0?hi[1]:lo[1])-b*48,0,z1-hgt+6,17,27,a*6,b*6))))
   to(M.steel,...[-1,1].flatMap(a=>[.33,.67].map(u=>cylinder([a>0?hi[0]-1:lo[0]+1,lo[1]+(hi[1]-lo[1])*u,z1-hgt/2],[a>0?hi[0]+1:lo[0]-1,lo[1]+(hi[1]-lo[1])*u,z1-hgt/2],7,14))))}
 })
}
/** A headboard, at: middle of its lower back edge (it stands w wide, t deep towards -y, up to height h). style 'channels','buttons','wood','slats','arch'. */
function headboard(o){
 const {w=1500,h=1100,t=60,z0=40,style='channels',color='#8c9a92',mat='velvet',n=Math.round(w/150),wm='oak'}=o
 return piece(o,to=>{
  if(style==='channels'||style==='buttons'){
   const a=o.pitch||190,R=t*.8,H=h-z0,L=H-R+R*PI/2,f=(u,v)=>{const x=(u-.5)*w,s=v*L,end=Math.sqrt(1-sq(1-clamp(Math.min(u,1-u)*w/26,0,1)));let k
     if(style==='channels'){const c=(u*n)%1,d=Math.min(c,1-c)*w/n;k=.62+.38*Math.sqrt(1-sq(1-clamp(d/(w/n*.42),0,1)))}
     else{const Zs=s-H*.08,p=x/a+Zs/(a*1.15),q=x/a-Zs/(a*1.15);k=.55+.45*Math.pow(Math.abs(Math.sin(p*PI)*Math.sin(q*PI)),.36)}
     const an=clamp((s-(H-R))/R,0,PI/2),rr=(t-R)+R*(.2+.8*k),y=an>0?-(t-R)-(rr-(t-R))*Math.cos(an):-rr,z=an>0?h-R+R*Math.sin(an)*(.9+.1*k):z0+s;return [x,y*(.35+.65*end),z-(1-end)*10]}
   to({color,mat},sheet(Math.min(220,Math.round(w/(style==='channels'?w/n/12:15))),style==='channels'?26:Math.round(L/15),f));to({color:shade(color,-.15),mat:'linen'},roundBox([-w/2+3,-t*.36,z0],[w/2-3,0,h-2],10,2))
   if(style==='buttons'){const b=[];for(let i=-20;i<20;i++)for(let j=-20;j<20;j++){const x=(i+j)*a/2,s=(i-j)*a*1.15/2+H*.08;if(Math.abs(x)<w/2-30&&s>25&&s<H-R*.6)b.push(cushion([x,-t*.62,z0+s],[11,7,11],1,1,8))}to({color:shade(color,-.12),mat},b)}
   to({color:shade(color,-.2),mat},tube([[-w/2+1,-t*.45,z0],[-w/2+1,-t*.45,h-R],[-w/2+8,-t*.45,h-8],[w/2-8,-t*.45,h-8],[w/2-1,-t*.45,h-R],[w/2-1,-t*.45,z0]],3,6))
  }else if(style==='wood'){                                 // a framed board: posts, rails, three sunk panels, a rounded cap
   const x=wood(color,X,wm),z=wood(color,Z,wm),s=62;to(z,roundBox([-w/2,-t,0],[-w/2+s,0,h-16],7,2),roundBox([w/2-s,-t,0],[w/2,0,h-16],7,2));to(x,roundBox([-w/2-14,-t-9,h-26],[w/2+14,0,h],9,3),box([-w/2+s,-t+5,h-26-s],[w/2-s,-4,h-20]),box([-w/2+s,-t+5,z0+140],[w/2-s,-4,z0+140+s]))
   const k=3,W=(w-2*s)/k;for(let j=0;j<k;j++){const a=-w/2+s+j*W;to(wood(shade(color,-.07),Z,wm),box([a,-t+20,z0+140],[a+W,-8,h-60]));if(j)to(z,roundBox([a-21,-t+4,z0+140],[a+21,-4,h-60],3,1));to(wood(shade(color,.04),Z,wm),softBox([a+46,-t+9,z0+248],[a+W-46,-10,h-132],9,null,400,400))}
  }else{                                                    // rail and slats, straight or with a bow on top
   const z=wood(color,Z,wm),x=wood(color,X,wm),up=u=>style==='arch'?60*Math.sin(u*PI):0,post=(e)=>{const c=e*(w/2-24);return [roundBox([c-24,-t,0],[c+24,0,h-30],10,3),cushion([c,-t/2,h-14],[27,27,24],1,1,12)]};to(z,post(-1),post(1))
   const top=Array.from({length:17},(_,k)=>[-w/2+40+(w-80)*k/16,-t/2,h-75+up(k/16)]);to(x,moved(tube(top.map(([a,,c])=>[a,0,c]),24,12),[1,0,0,0,0,.72,0,0,0,0,1,0,0,-t/2,0,1]),roundBox([-w/2+30,-t+9,z0+180],[w/2-30,-9,z0+240],8,2))
   const m=o.slats||Math.round((w-100)/105);for(let k=1;k<=m;k++){const u=k/(m+1),a=-w/2+40+(w-80)*u;to(z,roundBox([a-17,-t/2-9,z0+230],[a+17,-t/2+9,h-72+up(u)],7,2))}}
 })
}
/** The shapes of a lying pillow in its case, middle at the origin: [material, shape] pairs. rx, ry, rz are half sizes; trim: colour of the band and cord; flange: a flat border of that width. */
function pillowParts(rx,ry,rz,o={}){
 const {color='#fbf8f1',trim=null,mat='cotton',seed=3,dent=.16,flange=0,cord=true,open=1}=o,q=randoms(seed),a=q()*6,b=q()*6,c=q()*6,n=34,fx=rx-flange,fy=ry-flange
 const F=(s,u,v,out=0)=>{const U=u*2-1,V=v*2-1,pin=.045,x=fx*U*(1-pin*(1-V*V)*Math.abs(U)**3),y=fy*V*(1-pin*1.5*(1-U*U)*Math.abs(V)**3),e=Math.pow(Math.max(0,1-Math.abs(U)**3.2)*Math.max(0,1-Math.abs(V)**3.2),.46),r=Math.hypot(U,V),an=Math.atan2(V,U)
  const crease=(1-e)*e*4*(Math.sin(an*7+a+r*2)+.7*Math.sin(an*13+b))*rz*.035+e*rz*.03*Math.sin(x*.031+Math.sin(y*.02+c)*2+b)*Math.sin(y*.027+a);const d=s>0?dent*rz*Math.exp(-(sq(U-.1)*3.2+sq(V)*4.5)):0;return [x,y,s*(rz*e+out)+crease-d]}
 const list=[[{color,mat},merge([sheet(n,n,(u,v)=>F(1,u,v)),sheet(n,n,(u,v)=>F(-1,1-u,v))])]],edge=[];for(const [f,m] of [[t=>[t,0],0],[t=>[1,t],0],[t=>[1-t,1],0],[t=>[0,1-t],0]])for(let k=0;k<n;k++)edge.push(F(1,...f(k/n)))
 const T={color:trim||shade(color,-.07),mat};if(flange){const g=edge.map(([x,y])=>{const l=Math.max(Math.abs(x)/fx,Math.abs(y)/fy)||1;return [x+Math.sign(x)*flange*soft(.72,1,Math.abs(x)/fx/l),y+Math.sign(y)*flange*soft(.72,1,Math.abs(y)/fy/l)]}),m=edge.length,P=[],I=[];for(let r=0;r<=3;r++)for(let k=0;k<m;k++){const t=r/3;P.push(edge[k][0]+(g[k][0]-edge[k][0])*t,edge[k][1]+(g[k][1]-edge[k][1])*t,-rz*.10*t+2.5*Math.sin(k*.5+a)*t)}for(let r=0;r<3;r++)for(let k=0;k<m;k++){const p=r*m+k,s=r*m+(k+1)%m;I.push(p,p+m,s+m,p,s+m,s)}list.push([{color,mat},{p:P,i:I,n:normals(P,I)}]);list.push([T,tube(edge,2,5,true)])}
 else if(cord)list.push([T,tube(edge,2.6,6,true)])
 if(open){const hem=(u0,u1,o_)=>sheet(3,n,(u,v)=>F(1,u0+(u1-u0)*u,.012+v*.976,o_)),hb=(u0,u1,o_)=>sheet(3,n,(u,v)=>F(-1,u1-(u1-u0)*u,.012+v*.976,o_));if(trim)list.push([{color:trim,mat},merge([hem(.80,.845,.9),hb(.80,.845,.9)])]);const s=[];for(let k=2;k<n-1;k++)s.push(F(1,.79,k/n,1.2));list.push([{color:shade(color,-.13),mat},merge(stitches(s,9,6,.9))])}
 return list
}
/** A pillow lying at a place. w, d, h outside size. */
const bedPillow=o=>piece(o,to=>{const {w=480,d=360,h=130}=o;for(const [m,g] of pillowParts(w/2,d/2,h/2,o))to(m,moved(g,move(0,0,h/2)))})
/** Pillows and other things given as [material, shape] pairs, each put so that it can be moved: returns the list of objects. */
const putParts=(list,o={})=>{const bins=new Map();for(const [m,g] of list){const k=JSON.stringify(m);if(!bins.has(k))bins.set(k,[m,[]]);bins.get(k)[1].push(g)}return [...bins.values()].map(([m,l])=>put(merge(l),{...m,...o}))}

// ---- cupboards
/** A wardrobe: plinth, framed doors, cornice, long handles. */
function wardrobe(o={}){
 const {w=1100,d=560,h=2050,color='#e6e0d2',mat='gloss',doors=2,knob='brass',wm=null}=o,c=wm?wood(color,Z,wm):{color,mat,rough:.42},x=wm?wood(color,X,wm):c,K=knob==='black'?M.iron:M.brass
 return piece(o,to=>{to(c,box([-w/2,-d/2+22,70],[w/2,d/2,h-40]));to(x,roundBox([-w/2-6,-d/2+8,0],[w/2+6,d/2,74],4,1),roundBox([-w/2-10,-d/2+4,h-42],[w/2+10,d/2,h-20],4,2),roundBox([-w/2-24,-d/2-12,h-22],[w/2+24,d/2,h],7,2))
  const W=w/doors,f=72;for(let k=0;k<doors;k++){const a=-w/2+k*W+3,b=a+W-6,lo=84,hi=h-50,mid=lo+(hi-lo)*.36;to(c,roundBox([a,-d/2-2,lo],[a+f,-d/2+22,hi],3,1),roundBox([b-f,-d/2-2,lo],[b,-d/2+22,hi],3,1));to(x,...[[lo,lo+f],[mid-f/2,mid+f/2],[hi-f,hi]].map(([p,q])=>box([a+f-2,-d/2-1,p],[b-f+2,-d/2+22,q])));to(c,...[[lo+f,mid-f/2],[mid+f/2,hi-f]].flatMap(([p,q])=>[box([a+f-2,-d/2+12,p],[b-f+2,-d/2+22,q]),softBox([a+f+16,-d/2+4,p+18],[b-f-16,-d/2+16,q-18],5,null,900,900)]))
   const hx=k%2?a+f/2:b-f/2,hz=mid+(hi-mid)*.28;to(K,tube([[hx,-d/2,hz-70],[hx,-d/2-26,hz-64],[hx,-d/2-28,hz],[hx,-d/2-26,hz+64],[hx,-d/2,hz+70]],5.5,8),...[hz-70,hz+70].map(z=>cylinder([hx,-d/2-3,z],[hx,-d/2,z],10,14)));to(K,...[lo+140,hi-140].map(z=>cylinder([k%2?b+1:a-1,-d/2-3,z-22],[k%2?b+1:a-1,-d/2-3,z+22],4,8)))}
 })
}
/** A padded bench for the end of a bed. */
const bench=o=>piece(o,to=>{const {w=1100,d=400,h=450,color='#b7a58c',mat='linen',legs='#4a3426'}=o;to({color,mat},softBox([-w/2,-d/2,h-110],[w/2,d/2,h],34,(k,s,x,y)=>k===2&&s>0?-7*(1-Math.pow(Math.abs(Math.cos(x/(w/5)*PI)),.3)):0,28,28));to({color:shade(color,-.18),mat},piping(-w/2+1,-d/2+1,w/2-1,d/2-1,h-92,34,3));to(wood(legs,X,'walnut'),roundBox([-w/2+30,-d/2+30,h-132],[w/2-30,d/2-30,h-106],4,1));to(wood(legs,Z,'walnut'),...[-1,1].flatMap(a=>[-1,1].map(b=>taper(a*(w/2-70),b*(d/2-60),0,h-130,12,20,a*26,b*14))))})
const glassOfWater=o=>piece(o,to=>{const {r=30,h=104}=o,w=h*.62;to({color:'#a9c6ce',mat:'glass',rough:.04},lathe(0,0,[[r*.80,10],[r*.80+(r*.2-1)*.62,w]],28),disc(0,0,w,r*.92));to({color:'#e3ecec',mat:'glass'},lathe(0,0,[[0,0],[r*.80,0],[r*.84,3],[r*.85,10],[r*.80,10]],28),lathe(0,0,[[r*.92,w],[r,h],[r-1.6,h],[r*.90,w]],28))})
/** A bell alarm clock. */
const bellClock=o=>piece(o,to=>{const {r=48,color='#c4553f',time=[7,0]}=o,z=r+16,T=mul(move(0,0,z),turnX(90)),c={color,mat:'gloss',rough:.3},hand=(a,l,w,y)=>moved(roundBox([-w,-4,0],[w,l,1.4],.6,1),mul(mul(T,move(0,0,y)),turnZ(-a)));to(c,moved(lathe(0,0,[[0,-26],[r-6,-26],[r,-20],[r,20],[r-3,25],[r-7,25],[r-7,20]],36),T));to(M.paper,moved(disc(0,0,20.5,r-7,36),T));to(M.black,...[...Array(12)].map((_,k)=>moved(box([-1,r-17,0],[1,r-11,.8]),mul(mul(T,move(0,0,20.6)),turnZ(-30*k)))),hand((time[0]%12+time[1]/60)*30,r*.42,2,22),hand(time[1]*6,r*.62,1.4,23.6));to(M.brass,...[-1,1].flatMap(s=>[moved(lathe(0,0,[[0,14],[9,13],[17,7],[20,0],[18,0],[0,9]],18),mul(move(s*24,0,z+r*.86),turnY(s*28))),cylinder([s*20,0,z+r*.7],[s*26,0,z+r+4],2.4,8)]),tube([[-20,0,z+r+16],[-14,0,z+r+34],[14,0,z+r+34],[20,0,z+r+16]],2.2,6),cylinder([0,0,z+r-4],[0,0,z+r+17],1.8,6));to(c,...[-1,1].map(s=>taper(s*26,0,0,24,4,6,s*12,0)))})

// ---- clothes
/** Folded clothes in a pile: every layer a soft slab with a round fold in front. */
function folded(o={}){
 const {w=300,d=240,colors=['#6f8ea6','#e8e2d4','#c9785a'],t=26,seed=4,mat='knit'}=o,q=randoms(seed);let z=0
 return piece(o,to=>{colors.forEach((c,k)=>{const a=w*(1-.05*q()),b=d*(1-.06*q()),g=t*(.85+.3*q()),T=mul(move((q()-.5)*14,(q()-.5)*12,z),turnZ((q()-.5)*7)),m={color:c,mat:o.mats?o.mats[k]:mat},half=g/2
  to(m,moved(softBox([-a/2,-b/2,0],[a/2,b/2,half+1.5],half*.5,(f,s,x,y)=>f===2&&s>0?1.6*Math.sin(x*.04+k)*Math.sin(y*.05):0,30,15),T),moved(softBox([-a/2+2,-b/2-2,half],[a/2-3,b/2-3,g],half*.5,(f,s,x,y)=>f===2&&s>0?1.8*Math.sin(x*.035+k*2)*Math.sin(y*.04+1):0,30,15),T));to({color:shade(c,-.12),mat:m.mat},moved(tube([[-a/2+6,-b/2-2.4,half+1],[0,-b/2-3.4,half+1.4],[a/2-6,-b/2-2.4,half+1]],1.1,4),T));z+=g})})
}
/** A jumper dropped on the floor: heaped knit with folds, a sleeve lying out, ribbed cuff. r: about how far it reaches. */
const dropped=o=>piece(o,to=>{const {r=180,h=78,color='#6f8f7f',mat='knit',seed=2,second=null}=o,q=randoms(seed),p=Array.from({length:6},()=>q()*6.28)
 const heap=(cx,cy,R,H,k)=>sheet(72,26,(u,v)=>{const a=u*2*PI,e=1+.13*Math.sin(a*2+p[k])+.08*Math.sin(a*3+p[k+1])+.03*Math.sin(a*7+p[2]),s=v*R*e,fold=Math.pow(Math.abs(Math.sin(a*2.5+v*3.4+p[k])),1.6)*.36+Math.pow(Math.abs(Math.sin(a*4+v*5+p[k+1])),2)*.18;return [cx+Math.cos(a)*s,cy+Math.sin(a)*s,2+H*Math.pow(1-v*v,.55)*(.55+fold*Math.min(1,v*2.4)+.2*(1-v))]})
 to({color,mat},heap(-r*.12,0,r*.74,h,0));const path=[[r*.1,-r*.2,h*.42],[r*.45,-r*.38,h*.36],[r*.72,-r*.22,20],[r*.86,r*.08,17],[r*.80,r*.34,17]],tubeFlat=(pts,w,t)=>{const g=tube(pts,1,14),P=[];g.p.forEach((v,k)=>P.push(v));for(let k=0;k<pts.length;k++)for(let j=0;j<14;j++){const e=3*(k*14+j),dx=g.p[e]-pts[k][0],dy=g.p[e+1]-pts[k][1],dz=g.p[e+2]-pts[k][2];P[e]=pts[k][0]+dx*w;P[e+1]=pts[k][1]+dy*w;P[e+2]=pts[k][2]+dz*t}return {p:P,i:g.i,n:normals(P,g.i)}}
 const fine=[];for(let k=0;k<path.length-1;k++)for(let j=0;j<5;j++){const t=j/5,a=path[Math.max(0,k-1)],b=path[k],c=path[k+1],d=path[Math.min(path.length-1,k+2)];fine.push([0,1,2].map(m=>.5*(2*b[m]+(c[m]-a[m])*t+(2*a[m]-5*b[m]+4*c[m]-d[m])*t*t+(3*b[m]-a[m]-3*c[m]+d[m])*t*t*t)+(m===2?3*Math.sin((k*5+j)*1.3):0)))}to({color,mat},tubeFlat(fine,36,15));const e=fine.at(-1),f=fine.at(-3),dd=norm(sub(e,f));to({color:shade(color,-.14),mat},tubeFlat([0,1,2,3,4,5].map(k=>add(e,mulS(dd,k*7))),30,13))
 if(second)to({color:second,mat:'cotton'},heap(-r*.36,r*.34,r*.46,h*.62,3))})
/** A shoe, toe towards +x, middle at the origin on the floor. style 'sneaker', 'slipper' (felt, soft lining), 'mule' (open at the back). l, w outside size. As [material, shape] pairs. */
function shoeParts(o={}){
 const {l=270,w=98,color='#46617a',style='sneaker',side=1,sole='#f0ece2',lining='#e9dfca',lace='#f4f1ea'}=o,sn=style==='sneaker',mule=style==='mule',st=sn?26:14,top=sn?86:mule?58:62,n=60,H=l/2,W=w/2,out=[]
 const foot=(a,g=0)=>{const c=Math.cos(a),s=Math.sin(a),x=c*(H-g),u=(c+1)/2,ww=(W-g)*(.76+.24*soft(.25,.72,u)-.10*soft(.86,1,u)*0),y=Math.sign(s)*Math.pow(Math.abs(s),.72)*ww;return [x,y+side*6*Math.sin(u*PI)*(u-.4)-side*4*u*u]}
 const hole=a=>{const c=Math.cos(a),s=Math.sin(a),hx=mule?-H*.46:-H*.44,rx=mule?l*.29:l*.225;return [hx+rx*c,Math.sign(s)*Math.pow(Math.abs(s),.85)*W*(mule?.70:.56),top*(sn?1-.16*soft(-1,.9,c)+.18*soft(.5,1,-c):1-.1*c)*(mule?soft(-1.02,-.1,c)*.86+.14:1)]}
 const P=(a,t)=>{const O=foot(a),K=hole(a),c=Math.cos(a),front=soft(.1,.9,c),z0=st-2,b=front>.02?1-Math.pow(1-t,2.1+1.3*front):1-Math.pow(1-t,1.5),x=O[0]+(K[0]-O[0])*t,y=O[1]+(K[1]-O[1])*t,puffs=(1-front)*3.5*Math.sin(t*PI);const len_=Math.hypot(O[0]-K[0],O[1]-K[1])||1;return [x+(O[0]-K[0])/len_*puffs,y+(O[1]-K[1])/len_*puffs,z0+(K[2]-z0)*b*(1-.10*front*Math.sin(t*PI)*0)+(sn?0:2*Math.sin(a*9+t*6)*Math.sin(t*PI)*front)]}
 const up=(t0,t1,m)=>sheet(n,m,(u,v)=>P(u*2*PI,t0+(t1-t0)*v)),body={color,mat:sn?'cloth':'wool'}
 out.push([body,up(0,1,14)])
 const rim=[];for(let k=0;k<n;k++)rim.push(hole(k/n*2*PI));if(!mule)out.push([{color:sn?shade(color,-.18):lining,mat:sn?'cloth':'fur'},tube(rim,sn?4.4:7.5,8,true)]);else{const f=rim.filter((_,k)=>Math.cos(k/n*2*PI)>-.25),i=rim.findIndex((_,k)=>Math.cos(k/n*2*PI)<=-.25),j=rim.length-i;void j;const a=[];for(let k=-26;k<=26;k++)a.push(hole(k/26*104*D));void f;out.push([{color:lining,mat:'fur'},tube(a,6,8)])}
 out.push([{color:lining,mat:sn?'cloth':'fur'},sheet(n,8,(u,v)=>{const a=u*2*PI,K=hole(a),F=foot(a,9),cx=-H*.44,t=v<.6?v/.6:1,q=v<.6?0:(v-.6)/.4;const x=K[0]+(clamp(F[0],-H+12,H*.3)*.96-K[0])*0,y=K[1];return v<.6?[x,y,K[2]+(st+5-K[2])*t]:[x+(cx-x)*q,y*(1-q),st+5]})])
 // sole: rounded edge, a line round it, a tread
 const ringAt=(g,z)=>Array.from({length:n},(_,k)=>[...foot(k/n*2*PI,g),z]),lay=[[8,0],[1.5,0],[-3.2,4],[-3.8,st*.55],[-2.6,st-3],[0,st]],SP=[],SI=[];for(const [g,z] of lay)for(const p of ringAt(g,z))SP.push(...p);for(let r=0;r<lay.length-1;r++)for(let k=0;k<n;k++){const a=r*n+k,b=r*n+(k+1)%n;SI.push(a,b,b+n,a,b+n,a+n)}{const c=SP.length/3;SP.push(0,0,0);for(let k=0;k<n;k++)SI.push(c,(k+1)%n,k);const e=SP.length/3;SP.push(-10,0,st);const s=(lay.length-1)*n;for(let k=0;k<n;k++)SI.push(e,s+k,s+(k+1)%n)}
 out.push([{color:sn?sole:shade(color,-.35),mat:'rubber'},{p:SP,i:SI,n:normals(SP,SI)}])
 if(sn){const line=ringAt(-4,st*.42);out.push([{color:shade(color,-.05),mat:'rubber'},tube(line,1.5,5,true)])
  out.push([{color:sole,mat:'rubber'},sheet(26,6,(u,v)=>{const a=(-52+104*u)*D,p=P(a,v*.30*(1-.35*Math.abs(u-.5)*2)),c=[Math.cos(a),Math.sin(a)];return [p[0]+c[0]*1.7,p[1]+c[1]*1.7,p[2]+1.2]})])      // toe cap
  out.push([{color:shade(color,.16),mat:'cloth'},sheet(10,8,(u,v)=>{const y=(u-.5)*W*.78*(1-.15*v),x=-H*.02+l*.20*(1-v)-l*.10*v;const base_=P(Math.atan2(y,l*.5),clamp(1-(x+H*.02+l*.1)/(l*.52),0,1));return [x,y,Math.max(base_[2],top*(.74+.38*v))+4-Math.abs(u-.5)*7+5*v]})])
  const L=[],E=[];for(let k=0;k<5;k++){const t=.42+k*.125,a=.62+.17*k,p=P(a,t),q=P(-a,t),r=P(a,Math.min(1,t+.125)),m=[(p[0]+q[0])/2,0,Math.max(p[2],q[2])+3+k*.8];for(const s of [1,-1]){const e=s>0?p:q,f=s>0?P(-(a+.17),Math.min(1,t+.125)):r;void f;E.push(ring([e[0],e[1],e[2]+1.2],3.4,1,[.25,s*.35,1],12))}L.push(tube([[p[0],p[1],p[2]+2],[m[0]+1,W*.18,m[2]],[m[0]-1,-W*.18,m[2]],[q[0],q[1],q[2]+2]],2.5,6));if(k<4){const p2=P(a+.17,t+.125),q2=P(-(a+.17),t+.125);L.push(tube([[p[0],p[1],p[2]+2],[(p[0]+q2[0])/2,0,m[2]+2.5],[q2[0],q2[1],q2[2]+2]],2.2,6))}}
  const z=top+8,x=-H*.03;for(const s of [-1,1]){L.push(tube([[x,0,z+3],[x+7,s*12,z+5],[x+13,s*23,z-3],[x+9,s*28,z-11],[x+3,s*21,z-7],[x,0,z+2]],2,6));L.push(tube([[x,0,z+3],[x+14,s*9,z-1],[x+26,s*22,z-12],[x+30,s*33,z-26]],1.8,6))}out.push([{color:lace,mat:'cotton'},merge(L)],[{color:'#c9cdd0',mat:'metal'},merge(E)])
  out.push([{color:shade(color,-.22),mat:'leather'},sheet(12,5,(u,v)=>{const a=PI+(u-.5)*.9,p=P(a,v*.98);return [p[0]-1.6,p[1],p[2]+.5]})])
  for(const s of [1,-1])out.push([{color:sole,mat:'leather'},sheet(12,3,(u,v)=>{const a=s*(1.25+.75*u),p=P(a,.18+.55*u*u+.13*v*(1-u*.4));return [p[0],p[1]+s*1.4,p[2]+.6]})])
 }else{const s=[];for(let k=0;k<=30;k++){const a=(-75+150*k/30)*D,p=P(a,.09);s.push([p[0]+1.5,p[1]*1.01,p[2]+1.5])}out.push([{color:shade(color,.35),mat:'cotton'},merge(stitches(s,6,4,.9))])}
 return out
}
const shoe=o=>piece(o,to=>{for(const [m,g] of shoeParts(o))to(m,g)})
/** Two of them as they were kicked off: a list of [material, shape]. */
const pairParts=(o,a=[0,-62,6],b=[18,64,-9])=>[[a,-1],[b,1]].flatMap(([p,s])=>shoeParts({...o,side:s}).map(([m,g])=>[m,moved(g,mul(move(p[0],p[1],0),turnZ(p[2])))]))
/** A canvas bag standing on the floor, w by d by h, with handles, seams and a leather bottom. */
function toteParts(o={}){
 const {w=320,d=160,h=200,color='#c8b48f',leather='#8a5a3a'}=o,out=[],f=(u,v)=>{const a=u*2*PI,c=Math.cos(a),s=Math.sin(a),e=.42,k=1-.10*v+.03*Math.sin(v*5+a*2),pin=1-.42*soft(.55,1,v);return [Math.sign(c)*Math.pow(Math.abs(c),e)*w/2*k+3*Math.sin(v*9+a*3)*v,Math.sign(s)*Math.pow(Math.abs(s),e)*d/2*k*pin+4*Math.sin(v*7+c*3)*v,v*h+(v===1?6*c*c:0)]}
 out.push([{color,mat:'denim'},sheet(64,18,(u,v)=>f(u,.26+v*.74))],[{color:leather,mat:'leather'},sheet(64,5,(u,v)=>{const p=f(u,v*.28);return [p[0]*1.012,p[1]*1.02,p[2]]})],[{color:shade(color,-.55),mat:'cotton'},sheet(48,2,(u,v)=>{const p=f(u,1);return [p[0]*(1-v*.98),p[1]*(1-v*.98),p[2]-12-v*30]})])
 const r=[];for(let k=0;k<64;k++)r.push(f(k/64,1));out.push([{color:shade(color,-.12),mat:'denim'},tube(r,3.2,6,true)])
 for(const s of [-1,1]){const y=s*d*.30;out.push([{color:leather,mat:'leather'},merge([tube([[-w*.22,y,h*.86],[-w*.21,y*.9,h+20],[-w*.13,y*.7,h+78],[0,y*.6,h+94],[w*.13,y*.7,h+78],[w*.21,y*.9,h+20],[w*.22,y,h*.86]],5,8),...[-1,1].map(e=>roundBox([e*w*.22-13,y+(s>0?0:-8),h*.62],[e*w*.22+13,y+(s>0?8:0),h*.90],3,1))])]);out.push([{color:'#c9a259',mat:'brass'},merge([-1,1].flatMap(e=>[h*.67,h*.84].map(z=>cylinder([e*w*.22,y,z],[e*w*.22,y+s*10,z],3.4,8))))])}
 return out
}
/** A closed book lying flat, spine to -x. */
function bookParts(o={}){const {w=200,h=150,t=26,color='#7a5a86',mark:mk=null,ink='#e8d9a8',mat='cloth'}=o,b=Math.min(3,t*.14),out=[[{color,mat},merge([roundBox([-w/2,-h/2,0],[w/2,h/2,b],b*.45,1),roundBox([-w/2,-h/2,t-b],[w/2,h/2,t],b*.45,1),sheet(8,1,(u,v)=>{const a=PI/2+u*PI;return [-w/2+3+Math.cos(a)*Math.min(8,t*.32),-h/2+h*v,t/2+Math.sin(a)*t/2]})])],[M.paper,merge([box([-w/2+3,-h/2+4,b],[w/2-4,h/2-4,t-b]),...Array.from({length:Math.max(2,Math.floor(t/4))},(_,k)=>box([w/2-4,-h/2+4,b+1+k*4],[w/2-3.4,h/2-4,b+2+k*4]))])]]
 const a=[];if(mk)a.push(moved(mark(mk,Math.min(w,h)*.22,.5),mul(move(w*.05,h*.06,t),turnZ(90))));a.push(box([-w*.30,-h*.32,t],[-w*.30+4,h*.32,t+.5]),box([w*.38,-h*.36,t],[w*.38+1.6,h*.36,t+.5]));out.push([{color:ink,mat:'paper'},merge(a)]);return out}

// ---- toys
/** A wooden block with painted frames and a mark on every side, edge 2h, middle at the origin. */
function blockParts(h,color,o={}){const marks=o.marks||['A','star','B','heart','C','circle'],fr=[],mk=[],T=[[0,0],[180,0],[90,0],[-90,0],[0,90],[0,-90]].map(([a,b])=>mul(turnX(a),turnY(b)));T.forEach((m,k)=>{const q=mul(m,move(0,0,h-.12)),a=h*.80,b=h*.66;fr.push(...[[[-a,-a],[a,-b]],[[-a,b],[a,a]],[[-a,-b],[-b,b]],[[b,-b],[a,b]]].map(([p,r])=>moved(box([...p,0],[...r,.32]),q)));mk.push(moved(mark(marks[k%marks.length],h*.44,.34),q))})
 return [[{color:o.wood||'#d9b98a',mat:'pine',grain:X},roundBox([-h,-h,-h],[h,h,h],h*.16,3)],[{color,mat:'gloss',rough:.45},merge([...fr,...mk])]]}
/** A toy car, front to +x, middle on the ground plane z=0 at the wheels' feet; length 2a, width 2b, height h. */
function carParts(a,b,h,color,o={}){
 const wr=o.wheel||h*.25,z0=wr*.62,zb=h*.56,c={color,mat:'gloss',rough:.18},wx=[-a*.60,a*.60],body=pinch(roundBox([-a,-b*.94,z0],[a,b*.94,zb],h*.12,4),z0,zb,.97,.92),cab=pinch(roundBox([-a*.52,-b*.84,zb-h*.05],[a*.40,b*.84,h],h*.13,4),zb-h*.05,h,.72,.80,-a*.06,0)
 const glass={color:'#27343d',mat:'glass',rough:.06},shell=pinch(roundBox([-a*.535,-b*.72,zb+h*.02],[a*.415,b*.72,h*.90],h*.09,3),zb-h*.05,h,.735,.80,-a*.06,0),sides=pinch(merge([roundBox([-a*.44,-b*.855,zb+h*.035],[-a*.08,b*.855,h*.885],h*.05,2),roundBox([-a*.02,-b*.855,zb+h*.035],[a*.31,b*.855,h*.885],h*.05,2)]),zb-h*.05,h,.735,.80,-a*.06,0)
 const out=[[c,merge([body,cab])],[glass,merge([shell,sides])]],T=[],R=[],A=[]
 for(const x of wx)for(const s of [-1,1]){const y=s*b*.90,m=mul(move(x,y,wr),turnX(s>0?-90:90));T.push(moved(lathe(0,0,[[0,-b*.20],[wr*.86,-b*.20],[wr,-b*.13],[wr,b*.07],[wr*.88,b*.13],[wr*.62,b*.13],[wr*.60,b*.08],[0,b*.08]],22),m));R.push(moved(lathe(0,0,[[0,b*.115],[wr*.18,b*.115],[wr*.24,b*.09],[wr*.58,b*.09],[wr*.60,b*.12],[wr*.52,b*.13],[wr*.46,b*.10]],18),m));A.push(moved(lathe(0,0,[[0,0],[wr*1.22,0],[wr*1.22,.6],[0,.6]],22),mul(move(x,s*b*.925,wr),turnX(s>0?-90:90))))}
 out.push([{color:'#1c1f21',mat:'rubber'},merge(T)],[{color:'#141617',mat:'plastic'},merge([...A,roundBox([a*.955,-b*.42,z0+h*.09],[a*1.005,b*.42,z0+h*.20],1,1)])],[{color:'#d8dcde',mat:'chrome'},merge([...R,...[-1,1].map(s=>roundBox([s*a*.985-a*.03,-b*.86,z0+h*.01],[s*a*.985+a*.03,b*.86,z0+h*.075],h*.03,2))])])
 out.push([{color:'#fff3cf',mat:'glass',emit:.15},merge([-1,1].map(s=>moved(lathe(0,0,[[0,0],[h*.075,0],[h*.07,h*.03],[0,h*.045]],12),mul(move(a*.965,s*b*.62,z0+h*.25),turnY(-90)))))],[{color:'#b8231c',mat:'glass'},merge([-1,1].map(s=>roundBox([-a*.995,s*b*.62-b*.14,z0+h*.20],[-a*.955,s*b*.62+b*.14,z0+h*.28],.8,1)))])
 const lines=[];for(const s of [-1,1])for(const x of [-a*.05,a*.34])lines.push(box([x-.35,s*b*.945-.4,z0+h*.08],[x+.35,s*b*.945+.4,zb-h*.04]));for(const s of [-1,1])lines.push(roundBox([-a*.16,s*b*.95-.5,zb-h*.10],[-a*.07,s*b*.95+.5,zb-h*.07],.4,1));out.push([{color:shade(color,-.45),mat:'gloss'},merge(lines)])
 out.push([{color:o.stripe||'#f6efdf',mat:'gloss',rough:.3},merge([-.22,.22].map(y=>moved(box([a*.40,y*b-b*.09,0],[a*.93,y*b+b*.09,.5]),move(0,0,zb-.15))).concat([-.22,.22].map(y=>box([-a*.36,y*b-b*.08,h-.2],[a*.23,y*b+b*.08,h+.35]))))]);return out
}
/** A ball of coloured panels with stitched seams, radius r. */
function ballParts(r,colors,o={}){const n=o.n||6,out=colors.map(()=>[]);for(let k=0;k<n;k++)out[k%colors.length].push(sheet(8,24,(u,v)=>{const a=(k+u)/n*2*PI,t=v*PI,e=Math.min(u,1-u),q=r*(1-.022*Math.exp(-e*22)*Math.sin(t));return [Math.sin(t)*Math.cos(a)*q,Math.sin(t)*Math.sin(a)*q,-Math.cos(t)*q]}));const L=out.map((g,k)=>[{color:colors[k],mat:o.mat||'plastic',rough:o.rough??.34},merge(g)]);const c=[];for(const s of [-1,1])c.push(lathe(0,0,(s>0?[[r*.26,r*.968],[r*.20,r*.987],[0,r*1.008]]:[[0,-r*1.008],[r*.20,-r*.987],[r*.26,-r*.968]]),22));L.push([{color:o.cap||'#f6efdf',mat:o.mat||'plastic',rough:.34},merge(c)]);return L}
/** A plush bear. b: its balls [x (right), y (up), z (front), radius], in the order body, belly, head, two ears, arm and paw left, right, leg and foot left, right. As [material, shape]; fine: cell size. */
const BEAR=[[0,-25,0,36],[0,18,0,34],[0,72,2,31],[-26,96,2,12],[26,96,2,12],[-44,28,4,15],[-62,16,4,14],[44,28,4,15],[62,16,4,14],[-28,-62,4,18],[-34,-88,8,18],[28,-62,4,18],[34,-88,8,18]]
function bearParts(color,o={}){
 const B=o.balls||BEAR,c=o.cell||4.2,pale=o.pale||shade(color,.42),ball=(k,s=[1,1,1])=>egg(B[k].slice(0,3),s.map(v=>v*B[k][3])),e=B[0][3]/36
 const f=grow([grow([ball(0,[1.04,1.03,.98]),ball(1,[1.0,1.03,.95])],14*e),grow([ball(2,[1.05,.97,.97]),ball(3,[1.02,1.02,.62]),ball(4,[1.02,1.02,.62])],5*e),grow([bone(B[1].slice(0,3).map((v,k)=>k===1?v+8:v+(k?0:-20)),B[6].slice(0,3),12*e,14.5*e)],1),bone(B[1].slice(0,3).map((v,k)=>k===1?v+8:v+(k?0:20)),B[8].slice(0,3),12*e,14.5*e),bone([-18,-46,2],B[10].slice(0,3),17*e,18.5*e),bone([18,-46,2],B[12].slice(0,3),17*e,18.5*e)],6*e)
 const lo=[0,1,2].map(k=>Math.min(...B.map(b=>b[k]-b[3]))-6),hi=[0,1,2].map(k=>Math.max(...B.map(b=>b[k]+b[3]))+6),H=B[2],out=[]
 out.push([{color,mat:'fur'},flesh(f,lo,hi,c)])
 out.push([{color:pale,mat:'fur'},merge([cushion([H[0],H[1]-9,H[2]+25],[15,11.5,11],1,1,12),cushion([0,-6,B[1][2]+24],[23,33,14],1,1,14),...[3,4].map(k=>cushion([B[k][0],B[k][1],B[k][2]+5],[7,7,4.5],1,1,8)),...[10,12].map(k=>cushion([B[k][0]*1.04,B[k][1]-13,B[k][2]+7],[11,7,10],1,1,10))])])
 const z=H[2],y=H[1];out.push([{color:'#241c18',mat:'gloss',rough:.12},merge([-11.5,11.5].map(x=>cushion([x,y+6,z+28],[3.9,4.2,3.4],1,1,10)))],[{color:'#3a2620',mat:'velvet'},merge([cushion([0,y-4.5,z+36],[5.6,3.8,3.4],1,1,10),tube([[0,y-8,z+37],[0,y-13,z+36]],.9,5),tube([[-7,y-15,z+33],[-3.5,y-16.4,z+34.8],[0,y-13,z+36],[3.5,y-16.4,z+34.8],[7,y-15,z+33]],.9,5),...[10,12].flatMap(k=>[-5,0,5].map(d=>tube([[B[k][0]*1.04+d,B[k][1]-14,B[k][2]+16.5],[B[k][0]*1.04+d*1.2,B[k][1]-10,B[k][2]+18.6]],.7,4)))])])
 if(o.scarf!==null){const s={color:o.scarf||'#c4473c',mat:'knit'},r=[];for(let k=0;k<22;k++){const a=k/22*2*PI;r.push([25*Math.cos(a),45+2.5*Math.sin(a*2),2+24*Math.sin(a)])}out.push([s,merge([moved(tube(r,6.2,9,true),ONE_),cushion([11,43,27],[8,7,6],1,1,8),pinch(roundBox([6,16,25],[17,42,30],2,2),0,1,1,1),roundBox([12,20,24],[22,42,28.5],2,2)])])
  const fr=[];for(let k=0;k<5;k++)fr.push(tube([[7+k*2.2,17,27.5],[7+k*2.4,10,28]],.8,4),tube([[13+k*2.1,21,26],[13.5+k*2.3,14,26.5]],.8,4));out.push([{color:'#f0e4cc',mat:'knit'},merge([...fr,roundBox([5.8,22,24.8],[17.2,25,30.3],1,1),roundBox([11.8,26,23.8],[22.2,29,28.8],1,1)])])}
 return out
}
const ONE_=[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]
/** The bear sitting (legs forward) for a shelf or a bed, about h high. */
const teddy=o=>piece(o,to=>{const s=(o.h||230)/200,B=BEAR.map(b=>b.slice());B[9]=[-26,-50,26,18];B[10]=[-34,-52,58,18];B[11]=[26,-50,26,18];B[12]=[34,-52,58,18];B[6]=[-52,0,22,14];B[8]=[52,0,22,14];const f=grow([],1);void f
 const T=mul(mul(move(0,0,70*s),turnX(90)),[s,0,0,0,0,s,0,0,0,0,s,0,0,0,0,1]);for(const [m,g] of bearParts(o.color||'#b98a5c',{balls:B,cell:5,...o,sit:true}))to(m,(q=>({...q,n:q.n?normals(q.p,q.i,true):null}))(moved(g,T)))})
/** Rings on a peg. */
const ringStack=o=>piece(o,to=>{const {r=62,colors=['#c65b4d','#e28b4c','#e6b445','#5f9a72','#4d7fb3']}=o;to(wood('#d2ab78',X,'pine'),lathe(0,0,[[0,0],[r+6,0],[r+8,5],[r+4,15],[0,15]],32),cylinder([0,0,10],[0,0,r*2.5],7,12));colors.forEach((c,k)=>to({color:c,mat:'gloss',rough:.35},moved(ring([0,0,0],r-12-k*7.5,12,[0,0,1],30),move(0,0,27+k*23))));to({color:'#c65b4d',mat:'gloss',rough:.35},cushion([0,0,r*2.5+8],[14,14,14],1,1,12))})
/** A little wooden train with two wagons, along x. */
const train=o=>piece(o,to=>{const G=(c)=>({color:c,mat:'gloss',rough:.4}),wh=(x,r)=>[-1,1].map(s=>moved(lathe(0,0,[[0,0],[r,0],[r+1,2],[r,7],[r*.5,8],[0,8]],18),mul(move(x,s*21,r),turnX(-s*90)))),w=[];to(G('#4d7fb3'),roundBox([-52,-20,12],[52,20,24],4,2),roundBox([-52,-20,22],[-14,20,66],4,2));to(G('#c65b4d'),cylinder([-14,0,42],[46,0,42],17,20),roundBox([-57,-24,64],[-9,24,72],4,2),lathe(32,0,[[0,56],[6,56],[7,74],[11,82],[0,82]],16));for(const x of [-34,2,34])w.push(...wh(x,12));[['#e6b445',-120],['#5f9a72',-214]].forEach(([c,x])=>{to(G(c),roundBox([x-38,-20,12],[x+38,20,22],4,2),...[-1,1].flatMap(s=>[roundBox([x-38,s*18-2,20],[x+38,s*18+2,44],1.5,1),roundBox([x+s*36-2,-20,20],[x+s*36+2,20,44],1.5,1)]));w.push(...wh(x-24,11),...wh(x+24,11))});to(wood('#d2ab78',X,'pine'),w,...[-120,-214].flatMap(x=>[-16,4,20].map((e,k)=>roundBox([x+e-9,-12+k*4,22],[x+e+9,8+k*4,40+k*6],2,1))));to(M.iron,...[-62,-164].map(x=>tube([[x-8,0,17],[x+8,0,17]],2,6)))})
/** A string of pennants on a wall from [x0,z] to [x1,z] (at gives the wall), hanging by sag. */
const bunting=o=>piece({cast:false,...o},to=>{const {w=1400,sag=120,n=11,colors=['#d8604f','#e6b445','#5f9a72','#4d7fb3','#e8dcc6'],s=120}=o,f=u=>-sag*Math.sin(u*PI),L=[];for(let k=0;k<=30;k++)L.push([(k/30-.5)*w,-9,f(k/30)]);to({color:'#f1ead9',mat:'cotton'},tube(L,2.6,5));for(let k=0;k<n;k++){const u=(k+.5)/n,x=(u-.5)*w,z=f(u),h=w/n*.44,sl=(f(u+.01)-f(u-.01))/(.02*w),P=(a,b)=>[x+a*h*(1-b),-10-5*Math.sin(b*2.6)+2.5*Math.sin(a*3+k),z+a*h*(1-b)*sl-b*s];to({color:colors[k%colors.length],mat:'linen'},sheet(6,8,(a,b)=>P(a*2-1,b*.995)));if(k%2)to({color:'#f6efdf',mat:'linen'},...[[-.35,.25],[.3,.3],[0,.55]].map(([a,b])=>{const p=P(a,b);return moved(disc(0,0,0,7,12),mul(move(p[0],p[1]-1.5,p[2]),turnX(90)))}))}})
/** A wall shelf with a rounded board and two brackets, things can stand on it at height 0. */
const wallShelf=o=>piece({cast:false,...o},to=>{const {w=800,d=190,color='#c49a67',mat='oak'}=o;to(wood(color,X,mat),roundBox([-w/2,-d,-24],[w/2,0,0],7,2));to(M.brass,...[-1,1].map(s=>tube([[s*w*.36,-d*.82,-26],[s*w*.36,-d*.5,-60],[s*w*.36,-6,-128]],5,8)),...[-1,1].map(s=>roundBox([s*w*.36-9,-5,-140],[s*w*.36+9,0,-20],3,1)))})
/** Pegs on a board with a small backpack or a dressing gown on them. */
const pegs=o=>piece({cast:false,...o},to=>{const {w=620,color='#c49a67',n=4,bag='#4d7fb3',gown=null}=o;to(wood(color,X),roundBox([-w/2,-20,-38],[w/2,0,38],8,2),...Array.from({length:n},(_,k)=>moved(lathe(0,0,[[0,0],[9,0],[8,44],[15,56],[14,64],[0,68]],14),mul(move((k-(n-1)/2)*w/n,-18,2),turnX(76)))));const x0=-(n-1)/2*w/n
 if(bag){const x=x0,z=-250;to({color:bag,mat:'denim'},softBox([x-110,-150,z-130],[x+110,-28,z+140],46,(k,s,a,b,c)=>2*Math.sin(a*.03+c*.02),40,24),softBox([x-82,-186,z-112],[x+82,-140,z+6],22,null,40,24));to({color:shade(bag,-.35),mat:'denim'},tube([[x-14,-60,z+136],[x-10,-62,z+190],[x-4,-62,6],[x+4,-62,6],[x+10,-62,z+190],[x+14,-60,z+136]],4.5,6),tube([[x-80,-186,z-6],[x,-190,z+2],[x+80,-186,z-6]],2.6,5));to(M.brass,roundBox([x+52,-194,z-14],[x+64,-187,z+2],2,1))}
 if(gown){const x=x0+w/n*(n-1);to({color:gown,mat:'towel'},sheet(40,26,(u,v)=>{const s=(60+150*Math.min(1,v*2.2))*(1+.1*v),a=(u-.5)*2;return [x+a*s,-34-Math.max(0,60*Math.min(1,v*3)*Math.sqrt(1-a*a*.98)*(.7+.3*Math.sin(u*34+v*2))),12-v*980+(1-Math.abs(a))*18]}));to({color:shade(gown,-.15),mat:'towel'},tube([[x-60,-96,-430],[x,-108,-440],[x+60,-96,-430]],8,8),tube([[x+10,-106,-440],[x+20,-112,-560],[x+16,-108,-690]],7,8))}})
/** Paper or wooden shapes on a wall: list of [kind, x, z, radius, colour, turn]. */
const wallMarks=o=>piece({cast:false,...o},to=>{for(const [k,x,z,r,c,a] of o.list)to({color:c,mat:o.mat||'paper'},moved(mark(k,r,o.t||3),mul(mul(move(x,-.5,z),turnX(90)),turnZ(a||0))))})
/** A dog asleep on its side, about 2r long; origin on the floor in the middle. As [material, shape]. The tail is left to the page. */
function dogParts(color='#b07f4e',o={}){
 const f=grow([grow([egg([-52,14,82],[165,92,80]),egg([88,0,94],[118,112,94]),egg([-182,22,86],[108,116,88]),egg([-128,-44,62],[84,78,58])],42),bone([130,40,104],[232,72,92],78,62),grow([egg([268,66,86],[72,66,60]),bone([300,52,66],[366,26,50],36,26)],22),bone([70,-96,52],[176,-150,26],38,24),bone([176,-150,26],[262,-128,24],23,25),bone([-150,-70,56],[-70,-150,30],52,28),bone([-70,-150,30],[40,-158,24],25,25),bone([110,-60,40],[250,-70,24],34,24),bone([250,-70,24],[300,-52,24],24,25)],26)
 const s=o.cell||12.5,pale=o.pale||'#ead9bd',out=[[{color,mat:'fur'},flesh(f,[-330,-210,-12],[420,190,220],s)]]
 out.push([{color:pale,mat:'fur'},merge([cushion([336,36,46],[42,29,24],1,1,14),...[[268,-128,24],[46,-158,24],[304,-50,24]].map(p=>cushion(p,[34,27,23],1,1,12)),cushion([20,-92,60],[120,34,42],1,1,16)])])
 const ear=(c,a,k)=>moved(cushion([0,0,0],[50,30,11],.85,1,12),mul(mul(move(...c),turnZ(a)),turnX(k)));out.push([{color:shade(color,-.38),mat:'fur'},merge([ear([238,124,96],38,58),ear([246,18,132],-26,-24)])])
 out.push([{color:'#231c1a',mat:'gloss',rough:.25},merge([cushion([379,20,54],[12,15,11],1,1,10),tube([[300,96,86],[314,92,82],[326,82,82]],2.4,6),tube([[318,20,102],[330,14,96],[338,22,92]],2.4,6),tube([[384,20,42],[372,18,34],[344,34,29]],1.8,6)])],[{color:'#b3402f',mat:'leather'},moved(ring([0,0,0],70,8,[1,0,0],30),mul(mul(move(196,62,96),turnZ(18)),turnY(-6)))],[{color:'#c9a259',mat:'brass'},lathe(214,-12,[[0,58],[12,58],[13,60],[12,62],[0,62]],16)]);return out
}

/** A brass wall light with a small shade; on: glows (add a P3.scene.lamps entry for its light). */
const sconce=o=>piece({cast:false,...o},to=>{const {on=true,shade:sh='#efe4cd'}=o;to(M.brass,moved(lathe(0,0,[[0,0],[46,0],[46,6],[38,12],[0,14]],28),turnX(90)),tube([[0,-10,0],[0,-80,-6],[0,-118,10],[0,-122,46]],6,10),cylinder([0,-122,40],[0,-122,70],13,14),ring([0,-122,58],88,2,[0,0,1],30),ring([0,-122,208],62,2,[0,0,1],30));to({color:on?'#ffe6bb':sh,mat:'linen',emit:on?.55:.04},lathe(0,-122,[[88,58],[62,208],[58,208],[84,58],[88,58]],36))})


// ---- the flat of the alarm and the night light pages: bedroom, hall with the bathroom behind it, kitchen, in one row. Cut away like an architect's model:
// inside walls end 11 cm up, an outside wall is whole when the eye is on its far side and 11 cm high otherwise. Sizes are those the pages plan their ways with.
const FLAT={X0:-3400,X1:5200,Y0:-1500,Y1:1500,H:2400,BED:{x0:-3050,x1:-1850,y0:-520,y1:1480,z:500},STAND:[-1800,1130,-1440,1480],DOOR1:[-1350,-500],HALLN:-200,DOOR2:[1450,2250],OPEN3:[-1400,-300],COUNTER:[3300,880,5200,1500],DINER:[4250,-1150,4950,-450],TUB:[60,740,1330,1500],BASIN:[1420,1080,1960,1500],LOO:[2150,860,2530,1500],RUG:[-1560,-560,-820,900,3]}
/** style: {floor, wall, wall2 (bath), wall3 (kitchen), wood, wm, bed:'wood'|'buttons', fabric, sheet, front (painted fronts), curtain, rug, night} */
function flat(s){
 const {X0,X1,Y0,Y1,H,BED,STAND,DOOR1,HALLN,DOOR2,OPEN3,COUNTER,DINER,TUB,BASIN,LOO,RUG}=FLAT,Q=DECOR,wm=s.wm||'oak',view=s.night?'night':'garden',N={mat:'gloss',rough:.42}
 // floors
 Q.planks({x0:X0,y0:Y0,x1:-50,y1:Y1,color:s.floor,w:135,seed:3});Q.planks({x0:-50,y0:Y0,x1:2650,y1:HALLN+50,color:s.floor,w:135,seed:8})
 Q.tiles({x0:0,y0:HALLN+50,x1:2650,y1:Y1,w:s.bathTile||170,pattern:s.bathPattern||'hex',color:'#eceae2',b:s.accent,grout:'#b3b0a6'});Q.tiles({x0:2650,y0:Y0,x1:X1,y1:Y1,w:310,pattern:'checker',color:'#e6dfd0',b:s.tile2||'#c9bda6',grout:'#a59c8c'})
 // outside walls, one piece per room
 const shell=(from,to,color,o={})=>{Q.wall({from,to,h:H,color,...o});const L=Math.hypot(to[0]-from[0],to[1]-from[1]),n=[-(to[1]-from[1])/L,(to[0]-from[0])/L],hide=e=>!((e[0]-from[0])*n[0]+(e[1]-from[1])*n[1]<10);piece({at:[from[0],from[1],0],turn:Math.atan2(to[1]-from[1],to[0]-from[0])/D,hide,cast:false},p=>{p({color,mat:'paint'},box([0,-90,0],[L,0,104]));p(cap,roundBox([0,-91,104],[L,1,110],2,1))})}
 const cap={color:s.cap||'#8f7a62',mat:'oak',grain:X},p1={paper:s.paper,panel:s.panel||0,panelColor:s.panelColor}
 shell([-100,Y1],[X0,Y1],s.wall,p1);shell([X0,Y1],[X0,Y0],s.wall,p1);shell([X0,Y0],[-100,Y0],s.wall);shell([2600,Y1],[0,Y1],s.wall2,{panel:1150,panelColor:'#eef0ec'});shell([-100,Y0],[2600,Y0],s.wall);shell([X1,Y1],[2700,Y1],s.wall3);shell([2600,Y0],[X1,Y0],s.wall3);shell([X1,Y0],[X1,Y1],s.wall3)
 // inside walls and the frames in their openings
 const low=[[-100,DOOR1[1],0,Y1],[-100,Y0,0,DOOR1[0]],[0,HALLN,DOOR2[0],HALLN+100],[DOOR2[1],HALLN,2600,HALLN+100],[2600,OPEN3[1],2700,Y1],[2600,Y0,2700,OPEN3[0]]]
 piece({},p=>{for(const [a,b,c,d] of low){p({color:'#ece7db',mat:'paint'},box([a,b,0],[c,d,104]));p(c-a>d-b?cap:{...cap,grain:Y},roundBox([a-1,b-1,104],[c+1,d+1,110],2,1));if(c-a>d-b)p(M.trim,roundBox([a,b-12,0],[c,b,78],3,1),roundBox([a,d,0],[c,d+12,78],3,1));else p(M.trim,roundBox([a-12,b,0],[a,d,78],3,1),roundBox([c,b,0],[c+12,d,78],3,1))}
  for(const y of DOOR1){const q=y===DOOR1[0]?-46:0;p(M.trim,roundBox([-116,y+q,0],[16,y+q+46,116],5,2))}for(const x of DOOR2){const q=x===DOOR2[0]?-46:0;p(M.trim,roundBox([x+q,HALLN-16,0],[x+q+46,HALLN+116,116],5,2))}for(const y of OPEN3){const q=y===OPEN3[0]?-46:0;p(M.trim,roundBox([2584,y+q,0],[2716,y+q+46,116],5,2))}
  // the open bedroom door, cut at the same height
  p({color:'#f1ede3',...N},roundBox([-146,DOOR1[1]+5,8],[-106,DOOR1[1]+815,106],3,1),box([-150,DOOR1[1]+110,30],[-146,DOOR1[1]+710,40]));p({...cap,grain:Y},box([-145,DOOR1[1]+6,106],[-107,DOOR1[1]+814,110]));p(M.brass,cylinder([-126,DOOR1[1]+1,30],[-126,DOOR1[1]+1,90],7,10))})
 // the bedroom: bed, bedside table, chest of drawers, window, what hangs on the walls
 const bx=(BED.x0+BED.x1)/2
 if(s.bed==='buttons'){headboard({at:[bx,Y1,0],w:1280,h:1060,t:72,style:'buttons',color:s.fabric,mat:'velvet',pitch:200});base({lo:[BED.x0,BED.y0,60],hi:[BED.x1,BED.y1-52,300],color:s.fabric,mat:'velvet',legs:s.legs||'#4a3426'})}
 else{headboard({at:[bx,Y1,0],w:1250,h:1000,t:40,style:'wood',color:s.wood,wm});base({lo:[BED.x0,BED.y0,40],hi:[BED.x1,BED.y1-20,300],style:'wood',rail:150,color:s.wood,wm})}
 mattress({lo:[BED.x0+10,BED.y0+10,285],hi:[BED.x1-10,BED.y1-52,BED.z],color:s.sheet||'#f3eee2'})
 const sx=(STAND[0]+STAND[2])/2,sy=(STAND[1]+STAND[3])/2;Q.cabinet({at:[sx,sy+6,0],w:334,d:326,h:520,rows:s.standRows||[['d'],['o']],legs:120,color:s.wood,mat:wm,front:s.front||null,knob:s.knob||'brass'})
 Q.tableLamp({at:[sx-46,sy+70,520],h:370,color:s.lamp||'#6f8f8a',on:!!s.lampOn});glassOfWater({at:[sx+96,sy-60,520]});piece({at:[sx+30,sy-92,520],turn:12},p=>{for(const [m,g] of bookParts({w:150,h:105,t:22,color:s.accent,mark:'circle'}))p(m,g)})
 const dx=-2850,dy=-1275;Q.cabinet({at:[dx,dy+4,0],turn:180,w:1050,d:404,h:760,rows:[['d','d'],['d'],['d']],split:[.3,.35,.35],legs:70,color:s.wood,mat:wm,front:s.front||null,knob:s.knob||'brass'});piece({at:[dx,dy-205,0],turn:0},p=>{p(wood(shade(s.wood,-.12),X,wm),roundBox([-500,-3,86],[500,1,728],2,1));p(M.steel,...[-460,0,460].flatMap(x=>[120,700].map(z=>cylinder([x,-4,z],[x,-2,z],4,10))))})
 if(!s.night)Q.plant({at:[-3180,-1290,760],h:360,r:78,kind:'trailing',color:s.pot||'#e8e2d5',potMat:'ceramic',trail:60});Q.bookStack({at:[-2800,-1290,760],turn:8,n:3,colors:[s.accent,'#e8e2d3',s.accent2]});if(!s.night)Q.candle({at:[-2790,-1290,836],r:30,h:56,color:'#efe6d2'});Q.tray({at:[-2480,-1280,760],w:210,d:150,color:s.wood});if(!s.night)Q.candle({at:[-2510,-1280,769],r:24,h:70,glass:s.accent2});piece({at:[-2440,-1275,769]},p=>{p({color:s.accent,mat:'glass'},lathe(0,0,[[0,0],[17,0],[20,5],[20,36],[8,46],[8,54],[0,54]],20));p(M.brass,lathe(0,0,[[0,54],[9,54],[9,68],[0,69]],16))})
 Q.window({at:[X0,0,885],turn:90,w:1000,h:1035,bars:[2,2],view,curtains:s.curtain,rod:s.rod||'#c9a259',closed:.05,drop:-790,seed:3})
 const N_=e=>e[1]>Y1,S_=e=>e[1]<Y0
 for(const [x,z,w,h,art] of s.pictures||[])Q.picture({hide:N_,at:[x,Y1,z],w,h,art,frame:s.frame||'#4a3728',colors:s.art})
 if(s.gown)pegs({hide:N_,at:[-560,Y1,1700],w:560,n:4,bag:null,gown:s.gown,color:s.wood});Q.socket({at:[-1330,Y1,320]});Q.socket({at:[-200,Y1,1080],kind:'switch'});Q.plant({at:[-3240,1300,0],h:880,kind:'snake',r:105,color:s.pot||'#e8e2d5',potMat:'ceramic'})
 {const [a,b,c,d,z]=RUG;Q.rug({x0:a,y0:b,x1:c,y1:d,t:z,fringe:false,...s.rug})}
 // the hall: a runner, pictures seen from inside
 Q.rug({x0:260,y0:-1270,x1:2380,y1:-640,t:1.1,...(s.runner||{style:'border',c:['#cdbb9d',s.accent,'#8f3d33','#33475c']}),fringe:false})
 if(!s.night)Q.picture({hide:S_,at:[900,Y0,1550],turn:180,w:420,h:540,art:'hills',frame:s.frame||'#4a3728'});pegs({hide:S_,at:[1750,Y0,1600],turn:180,w:700,bag:s.accent,color:s.wood})
 // the bathroom
 const pc={color:'#f6f5f1',mat:'porcelain'},ring_=(x,y,k,z,e)=>Array.from({length:44},(_,j)=>{const a=j/44*2*PI,c=Math.cos(a),q=Math.sin(a);return [(TUB[0]+TUB[2])/2+Math.sign(c)*Math.pow(Math.abs(c),e)*x*k,(TUB[1]+TUB[3])/2+Math.sign(q)*Math.pow(Math.abs(q),e)*y*k,z]}),loft=R=>{const p=[],i=[],n=R[0].length;for(const r of R)for(const q of r)p.push(...q);for(let k=0;k<R.length-1;k++)for(let j=0;j<n;j++){const a=k*n+j,b=k*n+(j+1)%n;i.push(a,b,b+n,a,b+n,a+n)}return {p,i,n:normals(p,i)}}
 const tx=(TUB[2]-TUB[0])/2,ty=(TUB[3]-TUB[1])/2-6
 piece({},p=>{p(pc,loft([ring_(tx,ty,.80,40,.55),ring_(tx,ty,.88,200,.5),ring_(tx,ty,.95,480,.45),ring_(tx,ty,1,520,.42),ring_(tx,ty,1,536,.42),ring_(tx,ty,.97,541,.42),ring_(tx,ty,.90,534,.45),ring_(tx,ty,.86,470,.48),ring_(tx,ty,.78,170,.55),ring_(tx,ty,.60,132,.6),ring_(tx,ty,.02,130,.8)]));p(M.brass,...[-1,1].flatMap(a=>[-1,1].map(b=>taper((TUB[0]+TUB[2])/2+a*430,(TUB[1]+TUB[3])/2+b*210,0,70,20,34))))
  const x=TUB[2]-30,y=(TUB[1]+TUB[3])/2;p(M.chrome,tube([[x,y,535],[x,y,660],[x-20,y,700],[x-110,y,700],[x-130,y,670]],12,12),...[-70,70].flatMap(e=>[cylinder([x,y+e,535],[x,y+e,585],14,14),tube([[x,y+e-24,590],[x,y+e+24,590]],6,8)]))
  p({color:s.accent2,mat:'towel'},moved(softBox([-190,-34,0],[190,34,14],6,null,60,30),move(420,TUB[1]+22,541)),sheet(18,12,(u,v)=>[230+380*u,TUB[1]-8+2*Math.sin(u*14),548-250*v]))
  // washbasin on its cupboard, tap, toothbrushes, soap
  const [a,b,c,d]=BASIN,m=(a+c)/2;p({color:s.front||'#8fa39b',...N},roundBox([a+30,b+30,70],[c-30,d,770],4,1),...[0,1].flatMap(k=>{const u=a+38+k*(c-a-76)/2,w=(c-a-76)/2-6;return [roundBox([u+3,b+16,90],[u+w,b+32,750],3,1),softBox([u+46,b+11,136],[u+w-42,b+20,704],4,null,900,900)]}));p({color:'#23272a',mat:'plastic'},box([a+44,b+60,0],[c-44,d,72]));p(M.brass,...[-1,1].map(e=>cylinder([m+e*24,b+16,470],[m+e*24,b-6,470],9,14)))
  p(pc,roundBox([a,b,768],[c,d,830],16,3),lathe(m,b+190,[[205,830],[212,834],[206,838],[190,832],[168,800],[60,780],[0,778]],40));p(M.chrome,tube([[m,d-60,830],[m,d-60,950],[m,d-90,985],[m,d-150,985],[m,d-172,955]],11,12),...[-1,1].map(e=>lathe(m+e*80,d-60,[[0,830],[18,830],[14,852],[22,862],[22,874],[0,876]],16)));p({color:s.accent2,mat:'ceramic'},lathe(a+72,d-70,[[0,830],[32,830],[36,840],[34,925],[30,925],[30,850],[0,848]],24));p(pc,tube([[a+68,d-70,850],[a+52,d-62,990]],3.6,6));p(pc,tube([[a+76,d-74,850],[a+96,d-80,985]],3.6,6))
  p(pc,cushion([c-86,b+70,842],[36,24,13],.7,.9,12))
  // the toilet
  const lx=(LOO[0]+LOO[2])/2,egg_=(kx,ky,z,cy,n=40)=>Array.from({length:n},(_,j)=>{const w=j/n*2*PI,q=Math.sin(w);return [lx+Math.cos(w)*kx,cy+q*ky*(q<0?1.12:.9),z]})
  p(pc,loft([egg_(120,190,0,1180),egg_(112,180,40,1180),egg_(104,170,170,1190),egg_(150,215,300,1150),egg_(180,240,385,1130),egg_(184,244,402,1130),egg_(150,200,404,1130),egg_(120,170,330,1130),egg_(20,30,260,1130)]),softBox([lx-190,1320,400],[lx+190,1494,770],26,null,90,40),softBox([lx-197,1312,772],[lx+197,1497,802],11,null,90,40));p({color:'#fbfaf6',mat:'plastic',rough:.25},loft([egg_(186,246,404,1130),egg_(190,250,412,1130),egg_(188,248,424,1130),egg_(170,228,430,1130),egg_(2,3,432,1130)]));p(M.chrome,lathe(lx,1404,[[0,802],[24,802],[24,808],[20,811],[0,811]],20))
  p({color:'#f4f1e8',mat:'paper'},moved(lathe(0,0,[[18,-50],[52,-50],[52,50],[18,50],[18,-50]],26),mul(move(LOO[0]-90,1440,700),turnY(90))));p(M.chrome,tube([[LOO[0]-90,1496,700],[LOO[0]-160,1470,700],[LOO[0]-160,1440,700],[LOO[0]-30,1440,700]],5,8))})
 Q.mirror({hide:N_,at:[(BASIN[0]+BASIN[2])/2,Y1,1430],w:470,h:640,round:!!s.roundMirror});Q.rug({x0:360,y0:260,x1:1060,y1:640,t:9,style:'shag',c:[s.accent2],fringe:false});Q.plant({at:[1290,430,0],h:620,kind:'fern',r:100,color:s.pot||'#e8e2d5',potMat:'ceramic'})
 // the kitchen
 const [kx0,ky0,kx1,ky1]=COUNTER,fr=4640,fc=s.kitchen||'#93a89a'
 piece({},p=>{p({color:'#23272a',mat:'plastic'},box([kx0+10,ky0+60,0],[fr,ky1,100]));p({color:shade(fc,-.12),...N},box([kx0,ky0+24,98],[fr,ky1,862]));const n=3,w=(fr-kx0)/n;for(let k=0;k<n;k++){const a=kx0+k*w+4,b=a+w-8,f=56;if(k===1){                                   // the oven
    p({color:'#2b3033',mat:'gloss',rough:.2},roundBox([a,ky0+4,110],[b,ky0+24,720],5,2));p({color:'#15191b',mat:'glass',rough:.08},roundBox([a+50,ky0+1,200],[b-50,ky0+8,600],6,2));p(M.steel,roundBox([a,ky0+3,726],[b,ky0+24,856],4,1),tube([[a+50,ky0+4,660],[a+50,ky0-26,664],[b-50,ky0-26,664],[b-50,ky0+4,660]],8,10));p(M.black,...[0,1,2,3].map(j=>moved(lathe(0,0,[[0,0],[18,0],[16,20],[0,22]],18),mul(move(a+80+j*(w-170)/3,ky0+3,792),turnX(90)))));continue}
   p({color:fc,...N},roundBox([a,ky0+4,110],[a+f,ky0+24,856],3,1),roundBox([b-f,ky0+4,110],[b,ky0+24,856],3,1),...[[110,110+f],[640,640+f],[856-f+16,856]].map(([u,v])=>box([a+f-1,ky0+5,u],[b-f+1,ky0+24,v])),box([a+f-2,ky0+15,120],[b-f+2,ky0+25,850]));p(M.brass,tube([[(a+b)/2-60,ky0+4,765],[(a+b)/2-60,ky0-18,765],[(a+b)/2+60,ky0-18,765],[(a+b)/2+60,ky0+4,765]],5,8),tube([[b-28,ky0+4,430],[b-28,ky0-18,430],[b-28,ky0-18,560],[b-28,ky0+4,560]],5,8))}
  p(wood(s.top||'#c49a67',X,'oak'),roundBox([kx0-14,ky0-22,862],[fr-3,ky1,900],6,2))
  p({color:'#f0ede3',mat:'tile'},...Array.from({length:4},(_,r)=>Array.from({length:Math.ceil((fr-kx0)/152)+1},(_,k)=>{const a=Math.max(kx0,kx0+(k-(r%2)*.5)*152),b=Math.min(fr-4,kx0+(k+1-(r%2)*.5)*152-4);return b-a>8?roundBox([a,ky1-9,902+r*78],[b,ky1,976+r*78],2,1):null}).filter(Boolean)).flat())
  p(M.steel,roundBox([kx0+120,ky0+110,900.5],[kx0+470,ky0+480,904],3,1),tube([[kx0+295,ky1-70,900],[kx0+295,ky1-70,1130],[kx0+295,ky1-110,1180],[kx0+295,ky1-190,1180],[kx0+295,ky1-220,1130]],10,10),cylinder([kx0+350,ky1-70,900],[kx0+350,ky1-70,950],11,12));p(M.steel,box([kx0+140,ky0+130,904],[kx0+450,ky0+460,904.8]))
  p({color:'#15191b',mat:'glass',rough:.08},roundBox([kx0+520,ky0+90,900],[kx0+880,ky0+500,906],4,1));p(M.steel,...[[610,190,54],[790,190,42],[610,380,42],[790,380,60]].map(([x,y,r])=>ring([kx0+x,ky0+y,906],r,1.2,[0,0,1],30)))
  // kettle, bread board, jars, mugs
  const x=kx0+790,y=ky0+385;p({color:s.kettle||'#c94f3d',mat:'gloss',rough:.16},lathe(x,y,[[0,908],[76,908],[84,918],[82,960],[66,1010],[44,1034],[0,1040]],36),tube([[x-66,y,960],[x-104,y,990],[x-122,y,1022]],11,10));p(M.black,tube([[x-34,y,1026],[x-40,y,1082],[x+40,y,1082],[x+34,y,1026]],7,8),cushion([x,y,1046],[12,12,9],1,1,8))
  p(wood('#b98552',Z,'walnut'),moved(roundBox([-115,-9,0],[115,9,330],12,2),mul(move(kx0+960,ky1-60,901),turnX(-9))));p(wood('#d9b98a',X,'pine'),cylinder([kx0+960,ky0+300,900],[kx0+960,ky0+300,916],96,30));p({color:'#c98a4b',mat:'leaf',rough:.8},cushion([kx0+960,ky0+300,950],[92,58,38],.9,1,16))
  ;[[s.accent2,1130,46,150],['#e9e2d2',1240,42,120]].forEach(([c,u,r,h])=>{p({color:c,mat:'ceramic'},lathe(kx0+u,ky1-110,[[0,900],[r,900],[r+3,906],[r+3,900+h-20],[r-4,900+h-12],[0,900+h-12]],26));p(wood('#b98552',X),lathe(kx0+u,ky1-110,[[0,888+h],[r-2,888+h],[r,892+h],[r-3,904+h],[0,905+h]],24))})
  // the fridge
  p({color:s.fridge||'#d9dcd2',mat:'gloss',rough:.22},softBox([fr+6,ky0+30,40],[kx1-14,ky1-4,1180],40,null,140,40),softBox([fr+6,ky0+30,1188],[kx1-14,ky1-4,1690],40,null,140,40));p(M.chrome,...[[1010,1130],[1240,1360]].map(([a,b])=>tube([[fr+70,ky0+34,a],[fr+70,ky0-4,a+6],[fr+70,ky0-4,b-6],[fr+70,ky0+34,b]],8,8)),...[fr+60,kx1-70].map(x=>cylinder([x,ky0+120,0],[x,ky0+120,42],16,12)));p(M.paper,moved(box([0,0,0],[110,1.4,140]),mul(move(fr+230,ky0+27,840),turnY(4))));p(M.black,cylinder([fr+285,ky0+22,965],[fr+285,ky0+28,965],10,14))
 })
 Q.mug({at:[kx0+1080,ky0+190,900],color:s.accent,turn:40});Q.mug({at:[kx0+1200,ky0+170,900],color:'#e9e2d2',turn:-70})
 wallShelf({hide:N_,at:[kx0+680,ky1,1440],w:1050,d:210,color:s.top||'#c49a67'});piece({at:[kx0+680,ky1-110,1440]},p=>{for(let k=0;k<5;k++)p({color:['#e9e2d2',s.accent][k%2],mat:'ceramic'},lathe(-430+k*88,0,[[0,0],[28,0],[36,6],[38,70],[34,70],[32,10],[0,8]],22));for(let k=0;k<5;k++)p({color:'#eeeae0',mat:'ceramic'},lathe(110,0,[[0,k*9],[50,k*9],[98,k*9+12],[96,k*9+15],[48,k*9+4],[0,k*9+4]],30))});if(!s.night)Q.plant({at:[kx0+1090,ky1-110,1440],h:220,r:58,kind:'herb'})
 Q.clock({hide:N_,at:[2960,Y1,1720],r:130,time:s.night?[3,5]:[7,4],color:s.accent})
 {const a=(DINER[0]+DINER[2])/2,b=(DINER[1]+DINER[3])/2;Q.table({at:[a,b,0],w:DINER[2]-DINER[0],d:DINER[3]-DINER[1],h:745,top:28,inset:30,lr:22,legs:'square',color:s.wood,mat:wm});Q.chair({at:[a+300,b,0],turn:-90,color:s.wood,mat:wm,pad:s.accent2});Q.chair({at:[a,b+470,0],turn:0,color:s.wood,mat:wm,pad:s.accent2});Q.bowl({at:[a+20,b+60,745],r:115,color:s.accent,fruit:!s.night});if(!s.night)Q.mug({at:[a-190,b-120,745],color:'#e9e2d2',drink:'#4a2f1f'});}
}
/** What stands on the floor for the robot to come home to: a low charging dock, the robot faces +x on it. at: middle of the plate. */
const dock=o=>piece(o,to=>{to({color:'#ebe8df',mat:'plastic'},roundBox([-130,-100,0],[130,100,4],1.8,1),softBox([-152,-100,0],[-132,100,120],8,null,80,30));to({color:'#43494c',mat:'rubber'},roundBox([-96,-78,3.6],[96,78,4.3],.4,1),...[-1,1].map(s=>roundBox([-131.4,s*62-7,18],[-130.4,s*62+7,54],.4,1)));to(M.brass,...[-20,0,20].map(y=>cylinder([-60,y,4],[-60,y,5.2],5.5,14)));to({color:'#2b2f33',mat:'rubber'},tube([[-150,60,14],[-180,64,6],[-230,90,4],[-300,70,4],[-420,100,4]],3.4,6))})

/** Joins the finished, unmoving shapes of a scene that have the same surface (and are hidden from the same places) into one each: far fewer draw calls. Call it when the room stands, before anything that is kept by name. */
function compact(list=P3.scene.objects){
 const bins=new Map(),fn=new Map(),id=f=>{if(!f)return 0;if(!fn.has(f)){let s='';for(let x=-13500;x<=13500;x+=1125)for(let y=-13500;y<=13500;y+=1125)s+=f([x,y,1500])?1:0;fn.set(f,s)}return fn.get(f)}
 const place=new Map(),turned=o=>{const m=o.model,g=[...o.grain],s=Math.hypot(m[0],m[1],m[2]),R=[0,1,2,4,5,6,8,9,10].map(k=>m[k]/s),r=[0,1,2].map(c=>Math.abs(R[c]*g[0]+R[3+c]*g[1]+R[6+c]*g[2])),flat_=R.every(v=>Math.abs(v)<.02||Math.abs(v)>.98);return !g.some(v=>v)?{b:true,g}:flat_?{b:true,g:r.map(v=>+v.toFixed(3))}:{b:false,g}}
 for(const o of list.slice()){if(o.mesh.moving||o.mesh.unit!==1||!o.visible)continue
  const w=turned(o);place.set(o,w)
  const k=JSON.stringify([o.color,o.surface,w.g,o.emit,o.glow,o.tint,o.quilt,!!o.cast,o.shine,id(o.hide),w.b?0:[0,1,2,4,5,6,8,9,10].map(q=>+o.model[q].toFixed(5))]);if(!bins.has(k))bins.set(k,[]);bins.get(k).push(o)}
 const read=(b,T,type=gl.ARRAY_BUFFER)=>{gl.bindBuffer(type,b);const a=new T(gl.getBufferParameter(type,gl.BUFFER_SIZE)/T.BYTES_PER_ELEMENT);gl.getBufferSubData(type,0,a);return a}
 gl.bindVertexArray(null)
 for(const l of bins.values()){if(l.length<2)continue
  const M=l[0].model.slice();M[12]=M[13]=M[14]=0;const s2=M[0]*M[0]+M[1]*M[1]+M[2]*M[2],g=l.map(o=>({t:[0,1,2].map(c=>(M[4*c]*o.model[12]+M[4*c+1]*o.model[13]+M[4*c+2]*o.model[14])/s2),p:read(o.mesh.pb,Float32Array),n:o.mesh.smooth?read(o.mesh.nb,Float32Array):null,i:read(o.mesh.ib,o.mesh.type===gl.UNSIGNED_INT?Uint32Array:Uint16Array,gl.ELEMENT_ARRAY_BUFFER)})),some=l.some(o=>o.mesh.smooth)
  if(place.get(l[0]).b){l.forEach((o,k)=>{const m=o.model,q=g[k],s=Math.hypot(m[0],m[1],m[2]);q.done=true;for(const [A,w,e] of [[q.p,1,1],[q.n,0,1/s]])if(A)for(let j=0;j<A.length;j+=3){const x=A[j],y=A[j+1],z=A[j+2];A[j]=(m[0]*x+m[4]*y+m[8]*z)*e+m[12]*w;A[j+1]=(m[1]*x+m[5]*y+m[9]*z)*e+m[13]*w;A[j+2]=(m[2]*x+m[6]*y+m[10]*z)*e+m[14]*w}});M.splice(0,16,...ONE_)}
  if(some)for(const q of g)if(!q.n){const m=q.i.length,p=new Float32Array(3*m),n=new Float32Array(3*m),i=new Uint32Array(m);for(let k=0;k<m;k++){i[k]=k;for(let c=0;c<3;c++)p[3*k+c]=q.p[3*q.i[k]+c]}
   for(let k=0;k<3*m;k+=9){const a=[p[k+3]-p[k],p[k+4]-p[k+1],p[k+5]-p[k+2]],b=[p[k+6]-p[k],p[k+7]-p[k+1],p[k+8]-p[k+2]],c=norm(cross(a,b));for(let e=0;e<9;e++)n[k+e]=c[e%3]}Object.assign(q,{p,n,i})}
  const np=g.reduce((s,q)=>s+q.p.length,0),ni=g.reduce((s,q)=>s+q.i.length,0),p=new Float32Array(np),n=some?new Float32Array(np):null,i=new Uint32Array(ni);let a=0,b=0
  for(const q of g){if(!q.done)for(let k=0;k<q.p.length;k+=3){p[a+k]=q.p[k]+q.t[0];p[a+k+1]=q.p[k+1]+q.t[1];p[a+k+2]=q.p[k+2]+q.t[2]}
   else p.set(q.p,a);if(n)n.set(q.n,a);for(let k=0;k<q.i.length;k++)i[b+k]=q.i[k]+a/3;a+=q.p.length;b+=q.i.length}
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,null)
  const o=l[0],m=P3.upload(n?{p,n,i}:{p,i},false);m.moving=false;for(const q of l){for(const b_ of [q.mesh.pb,q.mesh.nb,q.mesh.ub,q.mesh.ib])if(b_)gl.deleteBuffer(b_);gl.deleteVertexArray(q.mesh.vao)}
  o.mesh=m;o.model=M;o.grain=place.get(o).g;const gone=new Set(l.slice(1));for(let k=list.length-1;k>=0;k--)if(gone.has(list[k]))list.splice(k,1)
 }
}

return {softBox,flesh,bone,egg,grow,pinch,stitches,mark,duvet,PRINT,mattress,base,headboard,pillowParts,bedPillow,putParts,wardrobe,bench,glassOfWater,bellClock,folded,dropped,shoeParts,shoe,pairParts,toteParts,bookParts,
 blockParts,carParts,ballParts,bearParts,BEAR,teddy,ringStack,train,bunting,wallShelf,pegs,wallMarks,dogParts,sconce,FLAT,flat,dock,compact}
})()
