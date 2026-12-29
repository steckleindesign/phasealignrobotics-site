'use strict'
// People for the 3D pages (global FIGURE): real faces, hair, ordinary clothes with folds and seams, hands with fingers. Loaded after play3d.js,
// before the page's own script. mm, z up. It replaces the FIG that nap, highchair, fall, pills, alarm, nightlight and glass carry in their own files:
// same skeleton (1.73 m), same solvePose, CAPS, lerp, UA, FA, HN, BI, skin, bone, blend, same pose data, same api (build, pose, dist, show, J, T, P, caps).
//   To switch a page: load this file, delete its `const FIG=(()=>{...})()`, write `const FIG=FIGURE`, and give make() a few of the options below.
//   const who=FIGURE.make({man:true,top:'shirt',shirt:'#7d8fa8',trousers:'#5b5f6d',hair:'#4a3226',skin:FIGURE.TONES.tan}); who.build(); who.pose(P)
// Clothes  top:'sweater' 'cardigan' 'shirt' 'polo' 'tee' 'hoodie' 'pyjama'   bottom:'jeans' 'chinos' 'jogger' 'pyjama'   shirt, trousers, collar, stripes: colours
//          tuck:true (shirt in the trousers, with a belt: belt:'#5a3d28' or false)   piping, buttons, stitch: colours
// Feet     socks:colour (the same colour as skin: bare feet)   shoes:colour, soles, laces, shoeStyle:'leather'   slippers:colour      show(visible, shod) hides or shows shoes
// Head     hairStyle:'short' 'side' 'bun' 'bob' 'curly' 'bald' 'none'   hair, brow, iris, lips: colours   beard:true or 'short'   glasses:true or colour
//          man:true (broader, stronger jaw and brows)   age:0..1 (lines from .45)   smile:0..1   face:{jaw,nose,cheek} 1 = usual   gaze:[sideways, up] degrees
// Body     shape:{wide,belly,chest,hip}: wide 1 = usual, belly 0..1, chest and hip mm
// Hands    curl:0 flat .. 1 closed (.22)   grips:true also makes a closed hand; the pose then says which: P.grip=[0,1]
// Pose     as before; P.asleep closes the eyes. P.reach:[x,y,z] moves the head that much against the chest (a craned neck; up to about 40 mm). who.place(matrix) moves the posed figure as a whole. who.objects(): all its scene objects.
// FIGURE.TONES: porcelain fair sand olive tan brown deep. 53 000 to 64 000 triangles, 30 to 46 objects; building the first one takes about 0.11 s, another with the same options a few ms, bending it about 3 ms (more on a hot or busy computer), so do it only when the pose changes.
const FIGURE=(()=>{
const {add,sub,mulS,dot,cross,tube,cushion,merge}=P3,len=a=>Math.sqrt(a[0]*a[0]+a[1]*a[1]+a[2]*a[2]),norm=a=>{const l=len(a)||1;return [a[0]/l,a[1]/l,a[2]/l]}
// ---- the skeleton in its rest pose: standing, facing -y, side 1 (index 0) at +x
const SDS=[1,-1],A0=norm([.62,0,-.78]),UA=280,FA=245,HN=78,TH=420,SH=400
const RJ={belly:[0,0,190],neck:[0,-4,560],head:[0,-14,676],crown:[0,-10,742]}
const rs=s=>{const S=[s*165,0,480],d=[A0[0]*s,0,A0[2]],E=add(S,mulS(d,UA)),W=add(E,mulS(d,FA));return {S,E,W,H:add(W,mulS(d,HN)),d,hip:[s*88,0,-10],K:[s*88,0,-10-TH],A:[s*88,0,-10-TH-SH],T:[s*94,-135,-10-TH-SH-34]}}
const RS=SDS.map(rs)
const smin=(a,b,k)=>{const e=a-b;if(e>=k)return b;if(e<=-k)return a;const h=(k-(e<0?-e:e))/k;return (e<0?a:b)-h*h*k*.25},smax=(a,b,k)=>-smin(-a,-b,k)
const seg=(p,a,b)=>{const dx=b[0]-a[0],dy=b[1]-a[1],dz=b[2]-a[2],ex=p[0]-a[0],ey=p[1]-a[1],ez=p[2]-a[2],l=dx*dx+dy*dy+dz*dz||1;let t=(ex*dx+ey*dy+ez*dz)/l;t=t<0?0:t>1?1:t;const u=ex-dx*t,v=ey-dy*t,w=ez-dz*t;return [Math.sqrt(u*u+v*v+w*w),t]}
/** The ball the next points lie in (radius 0: anywhere). A blend then only looks at the bones that can matter there. */
let EP=1,FX=0,FY=0,FZ=0,FR=0
const focus=(x,y,z,r)=>{EP++;FX=x;FY=y;FZ=z;FR=r}
/** Distance from bone number k of the flat list q: start, direction, 1/length^2, radius, growth of the radius. */
const boneAt=(q,k,x,y,z)=>{const ex=x-q[k],ey=y-q[k+1],ez=z-q[k+2],dx=q[k+3],dy=q[k+4],dz=q[k+5];let t=(ex*dx+ey*dy+ez*dz)*q[k+6];t=t<0?0:t>1?1:t;const u=ex-dx*t,v=ey-dy*t,w=ez-dz*t;return Math.sqrt(u*u+v*v+w*w)-q[k+7]-q[k+8]*t}
const bone=(a,b,ra,rb)=>{const d=sub(b,a),q=[a[0],a[1],a[2],d[0],d[1],d[2],1/(dot(d,d)||1),ra,rb-ra],f=p=>boneAt(q,0,p[0],p[1],p[2]);f.q=q;return f}
const ball=(c,r)=>bone(c,c,r,r)
/** The nearest of many shapes. */
const least=list=>{const all=new Float64Array(list.flatMap(b=>b.q)),n=all.length,use=new Int32Array(list.length),D=new Float64Array(list.length);let ep=0,m=0
 return p=>{if(ep!==EP){ep=EP;m=0;if(FR>0){let e=1e9;for(let j=0,i=0;j<n;j+=9,i++){const v=D[i]=boneAt(all,j,FX,FY,FZ);if(v<e)e=v}for(let j=0,i=0;j<n;j+=9,i++)if(D[i]<e+2.3*FR)use[m++]=j}else for(let j=0;j<n;j+=9)use[m++]=j}
  const x=p[0],y=p[1],z=p[2];let d=1e9;for(let i=0;i<m;i++){const v=boneAt(all,use[i],x,y,z);if(v<d)d=v}return d}}
/** Shapes melted into one another over k mm. */
const blend=(list,k)=>{
 if(!list.every(b=>b.q))return p=>{let d=1e9;for(const b of list)d=smin(d,b(p),k);return d}
 const all=new Float64Array(list.flatMap(b=>b.q)),n=all.length,q=new Float64Array(all),D=new Float64Array(list.length);let ep=0,m=n
 return p=>{
  if(ep!==EP){ep=EP;m=0;if(FR>0){let e=1e9;for(let j=0,i=0;j<n;j+=9,i++){const v=D[i]=boneAt(all,j,FX,FY,FZ);if(v<e)e=v}e+=2.3*FR+1.6*k;for(let j=0,i=0;j<n;j+=9,i++)if(D[i]<e){for(let r=0;r<9;r++)q[m+r]=all[j+r];m+=9}}else{q.set(all);m=n}}
  const x=p[0],y=p[1],z=p[2];let d=1e9;for(let j=0;j<m;j+=9){const v=boneAt(q,j,x,y,z),e=d-v;d=e>=k?v:e<=-k?d:(e<0?d:v)-(k-(e<0?-e:e))*(k-(e<0?-e:e))/k*.25}return d}
}
const grad=(f,[x,y,z],e=1.5)=>{const a=f([x+e,y-e,z-e]),b=f([x-e,y-e,z+e]),c=f([x-e,y+e,z-e]),d=f([x+e,y+e,z+e]);return norm([a-b-c+d,-a-b+c+d,-a+b-c+d])}
const mid=(a,b,t)=>add(a,mulS(sub(b,a),t)),both=g=>[g(RS[0],1,0),g(RS[1],-1,1)].flat()
const step=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)},bump=(x,m,w)=>{const u=(x-m)/w;return u>4.5||u<-4.5?0:Math.exp(-u*u)}
/** A curve through [x,y] points. */
const curve=t=>x=>{let k=0;const n=t.length;if(x<=t[0][0])return t[0][1];if(x>=t[n-1][0])return t[n-1][1];while(t[k+1][0]<x)k++;const a=t[k],b=t[k+1],h=b[0]-a[0],u=(x-a[0])/h,s=j=>j<=0||j>=n-1?0:(t[j+1][1]-t[j-1][1])/(t[j+1][0]-t[j-1][0]),u2=u*u,u3=u2*u;return a[1]*(2*u3-3*u2+1)+b[1]*(3*u2-2*u3)+h*(s(k)*(u3-2*u2+u)+s(k+1)*(u3-u2))}
const randoms=s=>()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const hex=c=>'#'+c.map(v=>Math.round(clamp(v,0,1)*255).toString(16).padStart(2,'0')).join(''),shade=(c,k)=>hex(rgb(c).map(v=>k>0?v+(1-v)*k:v*(1+k))),mixc=(a,b,t)=>{const p=rgb(a),q=rgb(b);return hex(p.map((v,k)=>v+(q[k]-v)*t))}
/** A smooth surface where f(p)=0 inside the box lo..hi (surface nets), its points then moved on to the surface exactly. jumps: [axis,value] of planes where f makes a jump. */
function skin(f,lo,hi,c,jumps=[]){
 const n=[0,1,2].map(k=>Math.ceil((hi[k]-lo[k])/c)+1),nx=n[0],ny=n[1],nz=n[2],nxy=nx*ny,F=new Float32Array(nxy*nz),K=new Uint8Array(nxy*nz),V=new Int32Array(nxy*nz).fill(-1),P=[],N=[],I=[],x0=lo[0],y0=lo[1],z0=lo[2],p=[0,0,0],L=1.25,from=new Int32Array(ny*nz).fill(nx),to=new Int32Array(ny*nz).fill(-1),cells=[],jump=(x,y,z,m)=>jumps.some(([a,v])=>{const t=(v-(a?y0:x0))/c-(a?y:x);return t>-1&&t<m})
 const at=(x,y,z)=>{p[0]=x0+x*c;p[1]=y0+y*c;p[2]=z0+z*c;return f(p)},fill=(v,x,y,z,m)=>{const X=Math.min(nx,x+m),Y=Math.min(ny,y+m),Z=Math.min(nz,z+m);for(let k=z;k<Z;k++)for(let j=y;j<Y;j++)for(let i=x,q=k*nxy+j*nx+x;i<X;i++)F[q++]=v}
 // first blocks of 4x4x4 points, then of 2x2x2, then single points: a block that is far enough from the surface only needs its sign
 for(let z=0;z<nz;z+=4)for(let y=0;y<ny;y+=4)for(let x=0;x<nx;x+=4){
  focus(x0+(x+1.5)*c,y0+(y+1.5)*c,z0+(z+1.5)*c,3*c);const v=at(x+1.5,y+1.5,z+1.5);if(Math.abs(v)>2.6*c*L&&!jump(x,y,z,4)){fill(v,x,y,z,4);continue}
  for(let k=z;k<z+4&&k<nz;k+=2)for(let j=y;j<y+4&&j<ny;j+=2)for(let i=x;i<x+4&&i<nx;i+=2){
   const w=at(i+.5,j+.5,k+.5);if(Math.abs(w)>.87*c*L&&!jump(i,j,k,2)){fill(w,i,j,k,2);continue}
   for(let e=0;e<8;e++){const X=i+(e&1),Y=j+(e>>1&1),Z=k+(e>>2);if(X<nx&&Y<ny&&Z<nz){const q=Z*nxy+Y*nx+X,r=Z*ny+Y;F[q]=at(X,Y,Z);K[q]=1;if(X<from[r])from[r]=X;if(X>to[r])to[r]=X}}}
 }
 const v=new Float64Array(8),off=[0,1,nx,nx+1,nxy,nxy+1,nxy+nx,nxy+nx+1],e=1.5
 for(let z=0;z<nz-1;z++)for(let y=0;y<ny-1;y++){const r=z*ny+y,x1=Math.min(nx-2,Math.max(to[r],to[r+1],to[r+ny],to[r+ny+1]));for(let x=Math.max(0,Math.min(from[r],from[r+1],from[r+ny],from[r+ny+1])-1),q=z*nxy+y*nx+x;x<=x1;x++,q++){
  const neg=F[q]<0;if(F[q+1]<0===neg&&F[q+nx]<0===neg&&F[q+nx+1]<0===neg&&F[q+nxy]<0===neg&&F[q+nxy+1]<0===neg&&F[q+nxy+nx]<0===neg&&F[q+nxy+nx+1]<0===neg)continue
  focus(x0+(x+.5)*c,y0+(y+.5)*c,z0+(z+.5)*c,.87*c+3)
  for(let k=0;k<8;k++)v[k]=F[q+off[k]]
  let sx=0,sy=0,sz=0,m=0;for(let g=0;g<24;g+=2){const a=EDGE[g],b=EDGE[g+1];if(v[a]<0===v[b]<0)continue
   for(let h=g;h<g+2;h++){const k=EDGE[h],o=q+off[k];if(!K[o]){K[o]=1;const w=at(x+(k&1),y+(k>>1&1),z+(k>>2));v[k]=F[o]=w<0===v[k]<0?w:v[k]<0?-.01:.01}}
   const t=v[a]/(v[a]-v[b]);sx+=(a&1)+((b&1)-(a&1))*t;sy+=(a>>1&1)+((b>>1&1)-(a>>1&1))*t;sz+=(a>>2)+((b>>2)-(a>>2))*t;m++}
  // four samples round the point give both its distance and its direction
  const X=x0+(x+sx/m)*c,Y=y0+(y+sy/m)*c,Z=z0+(z+sz/m)*c;p[0]=X+e;p[1]=Y-e;p[2]=Z-e;const a=f(p);p[0]=X-e;p[2]=Z+e;const b=f(p);p[1]=Y+e;p[2]=Z-e;const g=f(p);p[0]=X+e;p[2]=Z+e;const d=f(p)
  let gx=a-b-g+d,gy=-a-b+g+d,gz=-a+b-g+d;const l=Math.sqrt(gx*gx+gy*gy+gz*gz)||1,ragged=Math.max(a,b,g,d)-Math.min(a,b,g,d)>9;if(ragged){p[0]=X;p[1]=Y;p[2]=Z}
  const h=clamp(ragged?f(p):(a+b+g+d)/4,-c*.4,c*.4);gx/=l;gy/=l;gz/=l
  V[q]=P.length/3;cells.push(q);P.push(X-gx*h,Y-gy*h,Z-gz*h);N.push(gx,gy,gz)
 }}
 focus(0,0,0,0)
 const quad=(a,b,d,e,flip)=>{if(a<0||b<0||d<0||e<0)return;flip?I.push(a,b,d,a,d,e):I.push(a,d,b,a,e,d)}
 for(const q of cells){                                     // an edge that goes through the surface starts at the first corner of such a cell
  if(q<nxy||q%nxy<nx||q%nx===0)continue;const a=F[q]<0
  if(a!==F[q+1]<0)quad(V[q-nx-nxy],V[q-nxy],V[q],V[q-nx],a)
  if(a!==F[q+nx]<0)quad(V[q-1-nxy],V[q-1],V[q],V[q-nxy],a)
  if(a!==F[q+nxy]<0)quad(V[q-1-nx],V[q-nx],V[q],V[q-1],a)
 }
 return {p:P,n:N,i:I}
}
const EDGE=[0,1,2,3,4,5,6,7,0,2,1,3,4,6,5,7,0,4,1,5,2,6,3,7]
const BONES=[['pelvis',[0,0,0],RJ.belly,140,120],['chest',RJ.belly,[0,0,500],122,120],['head',RJ.neck,RJ.crown,62,84],
 ...SDS.flatMap((s,k)=>{const j=RS[k];return [['ua'+k,j.S,j.E,58,44],['fa'+k,j.E,j.W,42,32],['hand'+k,j.W,j.H,28,38],['th'+k,j.hip,j.K,90,60],['sh'+k,j.K,j.A,57,43],['ft'+k,j.A,j.T,42,34]]})]
const BI=Object.fromEntries(BONES.map((b,k)=>[b[0],k]))
const rot3=(R,v)=>[R[0]*v[0]+R[3]*v[1]+R[6]*v[2],R[1]*v[0]+R[4]*v[1]+R[7]*v[2],R[2]*v[0]+R[5]*v[1]+R[8]*v[2]]
const mm=(A,B)=>{const o=[];for(let c=0;c<3;c++)o.push(...rot3(A,[B[3*c],B[3*c+1],B[3*c+2]]));return o}
const frame=(lat,u)=>{const z=norm(u),x=norm(sub(lat,mulS(z,dot(lat,z)))),y=cross(z,x);return [...x,...y,...z]}
/** The smallest turn that takes direction a to direction b. */
function swing(a,b){const c=dot(a,b);let v=cross(a,b);if(c<-.9999){v=norm(cross(a,Math.abs(a[0])<.8?[1,0,0]:[0,1,0]));return [2*v[0]*v[0]-1,2*v[0]*v[1],2*v[0]*v[2],2*v[0]*v[1],2*v[1]*v[1]-1,2*v[1]*v[2],2*v[0]*v[2],2*v[1]*v[2],2*v[2]*v[2]-1]}
 const k=1/(1+c);return [1-k*(v[1]*v[1]+v[2]*v[2]),k*v[0]*v[1]+v[2],k*v[0]*v[2]-v[1],k*v[0]*v[1]-v[2],1-k*(v[0]*v[0]+v[2]*v[2]),k*v[1]*v[2]+v[0],k*v[0]*v[2]+v[1],k*v[1]*v[2]-v[0],1-k*(v[0]*v[0]+v[1]*v[1])]}
function twoBones(a,t,l1,l2,pole,low){
 let d=sub(t,a),l=len(d);const m=(l1+l2)*.995,n=norm(d);if(l>m)l=m;if(l<Math.abs(l1-l2)+8)l=Math.abs(l1-l2)+8
 const x=(l1*l1-l2*l2+l*l)/(2*l),h=Math.sqrt(Math.max(0,l1*l1-x*x)),q=add(a,mulS(n,x));let p=norm(sub(pole,mulS(n,dot(pole,n))))
 if(low!==undefined&&q[2]+p[2]*h<low&&h>1){                // the bend would go through the floor: turn it round the limb until it lies on it
  const u=norm(sub([0,0,1],mulS(n,n[2]))),c=clamp((low-q[2])/(h*u[2]||1),-1,1),w=cross(n,u),e=Math.sign(dot(w,p))||1;p=add(mulS(u,c),mulS(w,e*Math.sqrt(1-c*c)))
 }
 return [add(q,mulS(p,h)),add(a,mulS(n,l))]
}
const lerp=(a,b,u)=>typeof a==='number'?a+(b-a)*u:Array.isArray(a)?a.map((v,k)=>lerp(v,b[k],u)):a&&typeof a==='object'?Object.fromEntries(Object.keys(a).map(k=>[k,b[k]===undefined?a[k]:lerp(a[k],b[k],u)])):a
/** Where every joint is, and how every bone is turned, in a pose. */
function solvePose(P){
 const T=[],J={},set_=(n,R,rest,to)=>{T[BI[n]]={R,o:sub(to,rot3(R,rest))}}
 const Rp=frame(P.lat,P.up),pel=P.at;J.pelvis=pel;set_('pelvis',Rp,[0,0,0],pel)
 const Rc=frame(P.latC||P.lat,P.upC||P.up),bel=add(pel,rot3(Rp,RJ.belly)),inC=p=>add(bel,rot3(Rc,sub(p,RJ.belly)));J.belly=bel;set_('chest',Rc,RJ.belly,bel);J.chest=inC([0,0,390]);J.neck=inC(RJ.neck);J.top=inC([0,0,500])
 const Rh=frame(P.latH||P.latC||P.lat,P.upH||P.upC||P.up),Ho=P.reach?add(J.neck,P.reach):J.neck;set_('head',Rh,RJ.neck,Ho);J.head=add(Ho,rot3(Rh,sub(RJ.head,RJ.neck)));J.crown=add(Ho,rot3(Rh,sub(RJ.crown,RJ.neck)))
 SDS.forEach((s,k)=>{
  const r=RS[k],h=P.hands[k],f=P.feet[k],S=add(inC(r.S),P.sh?rot3(Rc,P.sh[k]):[0,0,0]),[E,W]=twoBones(S,h.to,UA,FA,h.pole,P.floor===undefined?undefined:P.floor+46),d1=norm(sub(E,S)),d2=norm(sub(W,E))
  const R1=mm(swing(rot3(Rc,r.d),d1),Rc);let R2=mm(swing(rot3(R1,r.d),d2),R1)
  let hd=norm(h.dir||d2),pn=h.palm;const n0=[s*A0[2],0,-A0[0]]                       // which way the palm looks in the rest pose
  if(!h.palm)pn=rot3(R2,n0)
  const Rh0=frame(hd,mulS(pn,-1)),z=mulS(norm(sub(pn,mulS(hd,dot(pn,hd)))),-1),y=cross(z,hd)
  // the forearm takes half of the turn of the hand, so that the sleeve does not wring
  {const pr=rot3(R2,n0),a=norm(sub(pr,mulS(d2,dot(pr,d2)))),b=sub(mulS(z,-1),mulS(d2,-dot(z,d2)));if(len(b)>.2){const bn=norm(b),an=Math.atan2(dot(cross(a,bn),d2),dot(a,bn))/2,c=Math.cos(an),q=Math.sin(an),[u,v,w]=d2;R2=mm([c+u*u*(1-c),v*u*(1-c)+w*q,w*u*(1-c)-v*q,u*v*(1-c)-w*q,c+v*v*(1-c),w*v*(1-c)+u*q,u*w*(1-c)+v*q,v*w*(1-c)-u*q,c+w*w*(1-c)],R2)}}
  set_('ua'+k,R1,r.S,S);set_('fa'+k,R2,r.E,E);T[BI['hand'+k]]={R:[...hd,...y,...z],o:W,own:true}
  J['shoulder'+k]=S;J['elbow'+k]=E;J['wrist'+k]=W;J['hand'+k]=add(W,mulS(hd,HN));J['tip'+k]=add(W,mulS(hd,108))
  const H=add(pel,rot3(Rp,r.hip)),[Kn,An]=twoBones(H,f.to,TH,SH,f.pole,P.floor===undefined?undefined:P.floor+61),e1=norm(sub(Kn,H)),e2=norm(sub(An,Kn)),Q1=mm(swing(rot3(Rp,[0,0,-1]),e1),Rp),Q2=mm(swing(rot3(Q1,[0,0,-1]),e2),Q1),tr=norm(sub(r.T,r.A)),td=norm(f.dir||rot3(Q2,tr)),Q3=mm(swing(rot3(Q2,tr),td),Q2)
  set_('th'+k,Q1,r.hip,H);set_('sh'+k,Q2,r.K,Kn);set_('ft'+k,Q3,r.A,An);J['hip'+k]=H;J['knee'+k]=Kn;J['ankle'+k]=An;J['toe'+k]=add(An,mulS(td,len(sub(r.T,r.A))))
 })
 return {T,J}
}
const CAPS=J=>{const l=[[J.pelvis,J.belly,100,90,'pelvis'],[J.belly,J.chest,90,97,'chest'],[J.chest,J.neck,95,56,'chest'],[J.neck,J.head,52,60,'head'],[J.head,J.crown,86,92,'head'],[J.hip0,J.hip1,96,96,'pelvis']]
 for(const k of [0,1])l.push([J.chest,J['shoulder'+k],90,60,'chest'],[J['shoulder'+k],J['elbow'+k],58,46,'ua'+k],[J['elbow'+k],J['wrist'+k],45,33,'fa'+k],[J['wrist'+k],J['tip'+k],28,20,'hand'+k],[J['hip'+k],J['knee'+k],88,60,'th'+k],[J['knee'+k],J['ankle'+k],59,43,'sh'+k],[J['ankle'+k],J['toe'+k],40,33,'ft'+k]);return l}
// ================= the head =================
const HC=[0,6,735],EYE=s=>[s*31,-75,705]
/** The head and neck without hair, as a distance. face: {jaw,nose,cheek} 1 = usual; age 0..1. */
function headForm(o){
 const F={jaw:1,nose:1,cheek:1,...o.face},age=o.age??.3,j=F.jaw,n=F.nose,w=o.man?1:.93
 const ell=(c,r)=>{const m=Math.min(...r),[a,b,g]=c,A=1/r[0],B=1/r[1],G=1/r[2];return p=>{const x=(p[0]-a)*A,y=(p[1]-b)*B,z=(p[2]-g)*G;return (Math.sqrt(x*x+y*y+z*z)-1)*m}}
 const skull=ell([0,8,738],[74,88,77]),face=ell([0,-28,684],[57*w,55,66]),neck=[bone([0,11,520],[0,9,640],53*w,(o.man?48:43))],soft=[]
 for(const s of SDS){soft.push(bone([s*(o.man?45:41)*j,-6,667],[s*15*j,-66,631],15,14),ell([s*35,-57,683],[24*F.cheek,24,22]));neck.push(bone([s*42,16,655],[s*9,-30,540],9,8))}
 const WF=Math.max(24*F.cheek,24),WM=Math.min(24*F.cheek,22),JR=60*Math.max(j,1)+16,JM=Math.min(17*j,13),RM=Math.max(17*j,14),chin=ell([0,-73,629],[17*j,14,13]),brow=blend(SDS.map(s=>bone([s*10,-79,725],[s*43,-64,725],9,8)),8),nk=blend(neck,16)
 const nose=blend([bone([0,-79,719],[0,-97,688],5.6*n,7.2*n),bone([0,-76,712],[0,-84,684],8*n,12*n),ball([0,-100,683],8.6*n),...SDS.map(s=>ball([s*8.6*n,-91,680],6*n))],6),mouth=ell([0,-84,654],[25,14,15])
 const line=[];if(age>.45)for(const s of SDS){line.push([bone([s*17,-95,676],[s*29,-82,652],1.2,1),1.5+2*age]);line.push([bone([s*20,-91,693],[s*38,-80,692],1.2,.8),1+2*age])}
 if(age>.6)for(const z of [742,752,761])line.push([bone([-26,-88,z],[26,-88,z],1,1),1.4*age])
 return p=>{
  // each part only where it can still change the distance d: outside a ball round it there is nothing to melt
  const x=p[0],y=p[1],z=p[2],X=x<0?-x:x,far=(b,c,r)=>r<0||X*X+(y-b)*(y-b)+(z-c)*(z-c)>r*r
  let d=smin(skull(p),face(p),26);for(let k=0;k<4;k++){const r=k&1?0:JR;if(!r){if(!((d+20)/WM+1<Math.sqrt((X-35)*(X-35)+(y+57)*(y+57)+(z-683)*(z-683))/WF))d=smin(d,soft[k](p),20)}else if(!far(-36,649,d+20+r))d=smin(d,soft[k](p),20)}
  if(!far(-73,629,((d+16)/JM+1)*RM))d=smin(d,chin(p),16);if(z<718+d)d=smin(d,nk(p),22);if(!far(-72,725,d+12+58))d=smin(d,brow(p),12)
  if(d>-60&&z>640&&z<770){const h=24-d;for(const s of SDS){const a=(x-s*32.5)/1.12,b=y+88,c=(z-706)*1.1,q=a*a+b*b+c*c;if(h>0&&q<h*h)d=smax(d,17-Math.sqrt(q),7)}}
  if(!far(-84,654,((d+12)/14+1)*25))d=smin(d,mouth(p),12);if(!far(-86,700,d+8+28+10*n))d=smin(d,nose(p),8)
  if(y<-50)for(const [g,k] of line){const v=g(p);if(v<9)d+=k*Math.exp(-(v*v)/7)}
  return d
 }
}
/** From inside point c outwards along d to the surface: the distance. t: where to start looking, a little short of it. */
const out=(f,c,d,max=190,t=0)=>{const p=[0,0,0];let s=.85,t0=0,v0=0;for(let k=0;k<60;k++){p[0]=c[0]+d[0]*t;p[1]=c[1]+d[1]*t;p[2]=c[2]+d[2]*t;const v=f(p);if(v>-.05&&v<.05)break;if(v>0&&!k){if(!t)break;t=0;continue}s=nearer(v,v0,t,t0,k,s);t0=t;v0=v;t-=v*s;if(t>max)return max;if(t<0)return 0}return t}
/** The next step towards the surface: from the slope between the last two places, carefully. */
const nearer=(v,v0,t,t0,k,s)=>{if(!k||t===t0||!v0)return s;const m=(v-v0)/(t-t0);return m>0?1/clamp(m,.7,1.6):.6}
const dirOf=(az,el)=>[Math.sin(az)*Math.cos(el),-Math.cos(az)*Math.cos(el),Math.sin(el)]   // az 0: forwards, towards side 1 positive
function headMesh(f,low=520){
 const nu=74,rows=[],P=[],N=[],I=[],last=new Float64Array(nu+1),q=[0,0,0],E=1.1;let fx=0,fy=0,fz=0;for(let k=0;k<=8;k++)rows.push([697,-26,90-52*(k/8)**.85]);for(let k=1;k<=30;k++)rows.push([697,-26,38-84*k/30]);for(let k=1;k<=11;k++){const u=k/11;rows.push([697+(low-697)*u,-26+32*Math.min(1,u*1.6),-46*(1-step(.35,1,u))])}
 for(const [z,y,e] of rows)for(let a=0;a<=nu;a++){const u=a/nu*2-1,az=Math.PI*(.6*u+.4*u*u*u),d=dirOf(az,e*D),c=[0,y,z];fx=c[0];fy=c[1];fz=c[2];let t=out(f,c,d,190,last[a]*.93)
  // four samples round the point give its direction and the last fraction of a mm to the surface
  const four=()=>{const x=fx+d[0]*t,y=fy+d[1]*t,z=fz+d[2]*t;q[0]=x+E;q[1]=y-E;q[2]=z-E;const g=f(q);q[0]=x-E;q[2]=z+E;const h=f(q);q[1]=y+E;q[2]=z-E;const i=f(q);q[0]=x+E;q[2]=z+E;const j=f(q);nx=g-h-i+j;ny=-g-h+i+j;nz=-g+h-i+j;const l=Math.sqrt(nx*nx+ny*ny+nz*nz)||1;nx/=l;ny/=l;nz/=l;return (g+h+i+j)/4}
  let nx=0,ny=0,nz=0,w=four(),s=nx*d[0]+ny*d[1]+nz*d[2];if(s>.7&&w<1&&w>-1)t-=w/s;last[a]=t;P.push(fx+d[0]*t,fy+d[1]*t,fz+d[2]*t);N.push(nx,ny,nz)}
 for(let r=0;r<rows.length-1;r++)for(let a=0;a<nu;a++){const k=r*(nu+1)+a,q=k+nu+1;I.push(k,q+1,k+1,k,q,q+1)}
 return {p:P,n:N,i:I}
}
/** A sheet f(u,v) with smooth directions. */
function sheet(nu,nv,f){const p=[],i=[];for(let b=0;b<=nv;b++)for(let a=0;a<=nu;a++)p.push(...f(a/nu,b/nv));for(let b=0;b<nv;b++)for(let a=0;a<nu;a++){const k=b*(nu+1)+a,q=k+nu+1;i.push(k,k+1,q+1,k,q+1,q)}return {p,i,n:normals(p,i,true)}}
/** Directions averaged from the faces. weld: points at the same place share one (for shapes with a seam). */
function normals(p,i,weld){
 const n=new Float32Array(p.length),m=p.length/3;let id=null
 if(weld){const seen=new Map();id=new Int32Array(m);for(let k=0;k<m;k++){const key=((Math.round(p[3*k]*8)+8192)*16384+Math.round(p[3*k+1]*8)+8192)*16384+Math.round(p[3*k+2]*8)+8192,o=seen.get(key);if(o===undefined){seen.set(key,k);id[k]=k}else id[k]=o}}
 for(let f=0;f<i.length;f+=3){
  const a=3*i[f],b=3*i[f+1],c=3*i[f+2],X=p[a],Y=p[a+1],Z=p[a+2],ux=p[b]-X,uy=p[b+1]-Y,uz=p[b+2]-Z,vx=p[c]-X,vy=p[c+1]-Y,vz=p[c+2]-Z,x=uy*vz-uz*vy,y=uz*vx-ux*vz,z=ux*vy-uy*vx
  for(let r=0;r<3;r++){const k=i[f+r],t=3*(id?id[k]:k);n[t]+=x;n[t+1]+=y;n[t+2]+=z}
 }
 for(let k=0;k<m;k++){const t=3*k;if(id&&id[k]!==k){const s=3*id[k];n[t]=n[s];n[t+1]=n[s+1];n[t+2]=n[s+2];continue}const l=Math.sqrt(n[t]*n[t]+n[t+1]*n[t+1]+n[t+2]*n[t+2])||1;n[t]/=l;n[t+1]/=l;n[t+2]/=l}
 return n
}
/** A lock of hair: flat bar through the points, w wide and t thick, tapering to both ends. up: away from the head. */
function lock(pts,w,t,up,seg=4,tip=.12,root=.35){
 const P=[],I=[],n=pts.length;for(let k=0;k<n;k++){const a=pts[Math.max(0,k-1)],b=pts[Math.min(n-1,k+1)],d=norm(sub(b,a)),U=up(pts[k]),s=norm(cross(d,U)),h=cross(s,d),u=k/(n-1),g=Math.max(tip,Math.min(1,root+u*2.6)*Math.pow(1-u**2.6,.8));for(let j=0;j<seg;j++){const q=j/seg*2*Math.PI,x=Math.cos(q)*w*.5*g,y=Math.sin(q)*t*.5*Math.sqrt(g);P.push(pts[k][0]+s[0]*x+h[0]*y,pts[k][1]+s[1]*x+h[1]*y,pts[k][2]+s[2]*x+h[2]*y)}}
 for(let k=0;k<n-1;k++)for(let j=0;j<seg;j++){const a=k*seg+j,b=k*seg+(j+1)%seg;I.push(a,a+seg,b,b,a+seg,b+seg)}
 return {p:P,i:I,n:normals(P,I)}
}
const slerp=(a,b,u)=>{const c=clamp(dot(a,b),-1,1),w=Math.acos(c);if(w<.01)return a;const s=Math.sin(w);return add(mulS(a,Math.sin((1-u)*w)/s),mulS(b,Math.sin(u*w)/s))}
// height of the hairline round the head: angle from the front in degrees -> z
const LINE={woman:curve([[0,783],[25,780],[45,764],[60,744],[72,722],[84,712],[96,740],[110,722],[122,690],[138,656],[180,640]]),man:curve([[0,786],[22,784],[38,782],[50,764],[62,748],[74,712],[84,700],[95,738],[112,722],[124,684],[140,652],[180,636]]),
 bald:curve([[0,900],[62,900],[70,762],[76,720],[84,705],[95,738],[112,728],[124,690],[140,656],[180,642]])}
/** Hair. style: 'short','side','bun','bob','curly','bald' (a rim at the sides and back), 'none'. to(tone,shape): tone 0,1,2 */
function hairOf(o,f,to){
 const style=o.hairStyle||(o.bun?'bun':'short');if(style==='none')return;const q=randoms(o.seed||5),line=LINE[style==='bald'?'bald':o.man||style==='short'?'man':'woman'],up=p=>norm(sub(p,[HC[0],HC[1],Math.min(HC[2],p[2]+20)]))
 const skull=(d,h=0)=>{const t=out(f,HC,d,190,62)+h;return add(HC,mulS(d,t))},thick={short:9,side:12,bun:7,bob:10,curly:10,bald:3.5}[style]
 // the cap under the locks
 const az=p=>Math.abs(Math.atan2(p[0],-(p[1]-HC[1])))/D,T=(d,p)=>{const u=step(-2,20,p[2]-line(az(p)));return -4-22*step(6,34,line(az(p))-p[2])+(thick+4)*u*(style==='bald'?1:(.75+.25*step(740,800,p[2])))}
 to(1,(()=>{const g=sheet(48,24,(u,v)=>{const a=(u*2-1)*Math.PI,e=(90-142*v)*D,d=dirOf(a,Math.max(e,-62*D)),p=skull(d),r=Math.sin(a*61)*.5+Math.sin(a*37+v*5)*.5;return add(p,mulS(d,T(d,p)+(v>.1?r*.9:0)))});return g})())
 const at_=(a,e)=>dirOf(a*D,e*D),low=a=>{let i=0,j=55;const z=line(Math.abs(a));while(i<j){const m=i+j>>1;if(skull(at_(a,60-2*m))[2]<z)j=m;else i=m+1}return 61-2*i}       // the first of 60, 58, ... degrees that lies under the hairline
 const path=(d0,d1,n,h)=>{const L=[];for(let k=0;k<=n;k++){const u=k/n;L.push(skull(slerp(d0,d1,u),h(u)))}return L}
 if(style==='short'||style==='side'){
  const part=o.part??1,top=style==='side'?20:13
  for(let k=0;k<104;k++){                                    // from a parting (or the whorl) down and round to the hairline
   const u=(k+.5)/104,s=k%2?1:-1,a1=s*(6+172*((k>>1)+.5)/52)+(q()-.5)*7,back=Math.abs(a1)>105,x0=part*24+s*(4+8*q()),y0=back?30+q()*26:-52+78*q(),d0=norm(sub([x0*(back?.6:1),y0,812],HC)),e1=low(a1),layer=k%3,d1=at_(a1+(Math.abs(a1)<48?part*-s*0+(-part)*(16+10*q()):0),e1+(layer?5+q()*16:-1))
   const front=Math.abs(a1)<46,h=t=>front?thick+top*Math.sin(Math.min(1,t*1.15)*Math.PI*.92)*.75-t*3:thick*(.75+.25*q())+3.5*Math.sin(t*Math.PI)-(layer?4:7)*t*t
   void u;to(k%5===0?2:k%3?1:0,lock(path(d0,d1,7,h),17+7*q(),7+2*q(),up))}
  for(let k=0;k<26;k++){const a=(q()-.5)*300,e=low(a),d0=at_(a+(q()-.5)*14,e+24+q()*14),d1=at_(a,e-2);to(k%3,lock(path(d0,d1,5,t=>thick*.8*(1-t*.75)),11+4*q(),5,up,4))}
 }else if(style==='bun'){
  const B=[0,97,752],dB=norm(sub([0,88,752],HC));for(let k=0;k<74;k++){const s=k%2?1:-1,a=s*(2+176*((k>>1)+.5)/37),e=low(a),d0=at_(a,e-1),mid_=Math.abs(a)<70?norm(add(at_(a*.8,72),[0,.12*(Math.abs(a)<40?1:0),0])):null,h=t=>1.5+thick*Math.min(1,t*4)+2*Math.sin(k*2.1)-2*t
   let L;if(mid_){const A=path(d0,mid_,5,t=>1.5+thick*Math.min(1,t*3)),C=path(mid_,dB,6,()=>thick+1.5*Math.sin(k*2.1));L=[...A,...C.slice(1)]}else L=path(d0,dB,7,h);to(k%5===0?2:k%3?1:0,lock(L,18,5.5,up,4,.5,.5))}
  for(let k=0;k<11;k++){const a0=k/11*2*Math.PI,R=30,L=[];for(let j=0;j<=10;j++){const t=j/10,w=a0+t*2.6,e=-.35+t*1.75;L.push([B[0]+R*Math.cos(w)*Math.cos(e),B[1]+8+R*.86*Math.sin(e),B[2]+R*Math.sin(w)*Math.cos(e)])}to(k%4===0?2:k%2,lock(L,19,10,p=>norm(sub(p,B)),6,.35,.6))}
  to(0,cushion([B[0],B[1]+6,B[2]],[26,22,26],1,1,9))
  for(let k=0;k<8;k++){const s=k%2?1:-1,a=s*(70+q()*14),e=low(a);to(1,lock(path(at_(a,e+8),at_(a+s*2,e-16-q()*12),5,t=>5*(1-t)),4,2.4,up,4,.2,.8))}
 }else if(style==='bob'){
  const px=(o.part??1)*22,lowz=o.hairLow??632;for(let k=0;k<86;k++){const s=k%2?1:-1,w=((k>>1)+.5)/43,layer=k%6>3?1:0,y0=-58+w*112,d0=norm(sub([px+s*3,y0,820-layer*10],HC)),a1=s*(62+w*116),d1=at_(a1,-14),L=path(d0,d1,8,t=>thick*(1-layer*.3)+6*Math.sin(t*Math.PI*.9)+1.5*Math.sin(k*1.7)),e=L.at(-1),r=norm([e[0],e[1]-HC[1],0]),z1=lowz+(q()-.5)*9+(1-w)*-6;for(let j=1;j<=4;j++){const u=j/4;L.push([e[0]+r[0]*(5*Math.sin(u*2)-15*u*u),e[1]+r[1]*(5*Math.sin(u*2)-15*u*u),e[2]+(z1-e[2])*u])}
   to(k%5===0?2:k%3?1:0,lock(L,23+5*q(),7.5,up,4,.35,.4))}
  for(let k=0;k<9;k++){const u=k/8,d0=norm(sub([px,-62,812],HC)),d1=at_(-Math.sign(px)*(20+u*48),50-u*46);to(k%3,lock(path(d0,d1,7,t=>thick+9*Math.sin(t*Math.PI*.8)-6*t),15,6,up,5,.2))}
 }else if(style==='curly'){
  for(let k=0;k<210;k++){const e=Math.asin(1-1.55*(k+.5)/210),a=((k*137.508)%360)-180,d=dirOf(a*D,e),p=skull(d);if(p[2]<line(Math.abs(a))+3)continue;const r=9.5+4*q(),c=add(HC,mulS(d,out(f,HC,d,190,62)+7+7*q())),L=[],x=norm(cross(d,[.3,.2,1])),y=cross(d,x),w=q()*6;for(let j=0;j<=5;j++){const t=j/5*4.4+w;L.push(add(c,add(mulS(x,r*.62*Math.cos(t)),add(mulS(y,r*.62*Math.sin(t)),mulS(d,j*1.1)))))}to(k%5===0?2:k%3?1:0,tube(L,r*.46,5))}
 }else if(style==='bald')for(let k=0;k<70;k++){const s=k%2?1:-1,a=s*(72+108*((k>>1)+.5)/35),e=low(a),n=k%3;to(k%4?1:2,lock(path(at_(a-s*(8+q()*8),Math.min(38,e+30-n*7)),at_(a,e-3+n*8),5,t=>thick*(1.35-t*.5)+n),12+4*q(),5,up,4,.2,.5))}
}
function beardOf(o,f,to){
 const q=randoms(9),edge=curve([[0,640],[14,641],[24,652],[40,664],[60,680],[74,702],[84,716]]),C=[0,-14,672],full=o.beard===true||o.beard==='full',th=full?8:3.5,S=(a,e,h)=>{const d=dirOf(a*D,e*D);return add(C,mulS(d,out(f,C,d,190,40)+h))},under=(a,st)=>{let i=0,j=Math.ceil(110/st);const z=edge(Math.abs(a));while(i<j){const m=i+j>>1;if(S(a,40-st*m,0)[2]<z)j=m;else i=m+1}return 40-st*i}
 to(1,sheet(40,14,(u,v)=>{const a=(u*2-1)*86,p0=[];const e1=under(a,2),e=e1+3+(-62-e1)*v,k=Math.min(1,v*5)*Math.min(1,(1-v)*4)*Math.min(1,(1-Math.abs(u*2-1))*9);void p0;return S(a,e,-1.5+(th+1)*k+Math.sin(a*1.9)*k*.7)}))
 for(let k=0;k<(full?130:90);k++){const a=(q()*2-1)*82;const e1=under(a,3),e=e1-2-q()*(44+e1),L=[];for(let j=0;j<=3;j++)L.push(add(S(a*(1-j*.03),e-j*(full?4.5:3),th*.7+(1-j/3)*1.5),[0,0,-j*1.5]));to(k%4===0?2:k%2,lock(L,6+3*q(),3.4,p=>norm(sub(p,C)),4,.2,.6))}
 for(const s of SDS)for(let k=0;k<11;k++){const u=k/10,L=[];for(let j=0;j<=4;j++){const t=j/4,x=s*(1+u*13+t*(9+u*6)),z=670-u*2-t*(5+u*9),y=front(f,x,z);L.push([x,y-3.2+t*1.4,z])}to(k%3,lock(L,6,3.6,()=>[0,-1,0],4,.25,.6))}
}
/** The front of the surface at x,z: y. */
const inward=(f,x,z,y0,e)=>{const p=[x,0,z];let t=0,t0=0,v0=0,s=.8;for(let k=0;k<60;k++){p[1]=y0+e*t;const v=f(p);if(v<.05&&(v>-.05||!k))break;s=nearer(-v,-v0,t,t0,k,s);t0=t;v0=v;t+=v*s;if(y0+e*t>40&&e>0||y0+e*t<-40&&e<0)break}return y0+e*t}
const front=(f,x,z)=>inward(f,x,z,-135,1),back=(f,x,z)=>inward(f,x,z,170,-1)
function earMesh(s){                                         // the shell with its rolled rim, the inner fold, and the lobe
 const c=[s*71,12,707],n=norm([s*.90,-.30,0]),b=norm([s*.30,.90,-.18]),w0=norm(cross(n,b)),w=w0[2]>0?w0:mulS(w0,-1),R=t=>{const x=Math.cos(t),y=Math.sin(t);return [x*(13.5+3.5*Math.max(0,y)),y*(y>0?25:26)*(1-.10*x)]},on=(x,y,h)=>add(c,add(mulS(b,x+3),add(mulS(w,y),mulS(n,h))))
 const pr=[[.80,-6,0],[.93,0,0],[1.02,5,1],[1.03,8.5,1],[.95,10.5,1],[.86,9,1],[.80,5.5,1],[.62,4,.7],[.42,1.5,.4],[.05,.5,0]],out_=t=>3.5*Math.cos(t)
 const g=[sheet(22,9,(a,v)=>{const t=-a*2*Math.PI*s,[x,y]=R(t),q=pr[Math.round(v*9)],lobe=y<-14?(-14-y)/12:0;return on(x*q[0],y*q[0],q[1]*(1-lobe*.25)+out_(t)*q[2])})],A=[]
 for(let j=0;j<=8;j++){const t=(82-j*20)*D;A.push(on(Math.cos(t)*7.5-.5,Math.sin(t)*14-1,6+2*Math.sin(j/8*Math.PI)))}g.push(tube(A,2.3,5),cushion(on(-6.5,-2,4.5),[2.6,4,5],1,1,5));return g
}
const capOn=(c,r,az,el,ang,n=16,m=4)=>{const d=dirOf(az*D,el*D),s=norm(cross(d,[0,0,1])),u=cross(s,d),p=[...add(c,mulS(d,r))],N=[...d],I=[];for(let j=1;j<=m;j++)for(let k=0;k<n;k++){const a=j/m*ang*D,b=k/n*2*Math.PI,v=add(mulS(d,Math.cos(a)),add(mulS(s,Math.sin(a)*Math.cos(b)),mulS(u,Math.sin(a)*Math.sin(b))));p.push(...add(c,mulS(v,r)));N.push(...v)}for(let k=0;k<n;k++)I.push(0,1+k,1+(k+1)%n);for(let j=0;j<m-1;j++)for(let k=0;k<n;k++){const a=1+j*n+k,b=1+j*n+(k+1)%n;I.push(a,a+n,b,b,a+n,b+n)}return {p,n:N,i:I}}
/** Eyes, lids, brows, lips. put_(name,shape,options) */
function features(o,f,put_){
 const skinC=o.skin,R=12.9,Rl=14.1,dark=shade(skinC,-.62),lash='#1d1512',edge=(open,u)=>open?(20*Math.pow(Math.max(0,1-u*u),.62)+1):-15*Math.pow(Math.max(0,1-u*u),.7),lowE=u=>-18*Math.pow(Math.max(0,1-u*u),.7)-1,sp=(s,a,e,r)=>add(EYE(s),mulS(dirOf(a*D,e*D),r)),W=58,tilt=(s,u)=>u*s*3.5
 put_('eyes',merge(SDS.map(s=>capOn(EYE(s),R,0,0,66,18,5))),{color:'#f2ede6',mat:'gloss',rough:.18})
 const gz=o.gaze||[0,-3];put_('eyes',merge(SDS.map(s=>capOn(EYE(s),R+.22,gz[0]-s*2,gz[1],34,18,3))),{color:o.iris||'#5a3d28',mat:'gloss',rough:.12})
 put_('eyes',merge([...SDS.map(s=>capOn(EYE(s),R+.4,gz[0]-s*2,gz[1],16,14,2)),...SDS.map(s=>{const L=[];for(let k=0;k<=12;k++){const u=k/6-1;L.push(sp(s,u*W,edge(true,u)+tilt(s,u)-1,Rl+.5))}return tube(L,1.15,5)})]),{color:lash,mat:'gloss',rough:.15})
 put_('eyes',merge(SDS.map(s=>capOn(EYE(s),R+.75,gz[0]-6,gz[1]+11,5,8,1))),{color:'#ffffff',mat:'flat',emit:1})
 const lid=(s,open,upper)=>sheet(16,6,(a,v)=>{const u=a*2-1,e=upper?edge(open,u):(open?lowE(u):-15*Math.pow(Math.max(0,1-u*u),.7)-1.5);return sp(s,u*(W+18*v),e+tilt(s,u)*(1-v)+(upper?1:-1)*v*(upper?(open?46:78):42),Rl+(v===0?-.9:0)-v*v*1.2)})
 const lidc={color:shade(skinC,-.07),mat:'skin'};put_('eyes',merge(SDS.flatMap(s=>[lid(s,true,true),lid(s,true,false)])),lidc);put_('lids',merge(SDS.flatMap(s=>[lid(s,false,true),lid(s,false,false)])),lidc)
 put_('lids',merge(SDS.map(s=>{const L=[];for(let k=0;k<=12;k++){const u=k/6-1;L.push(sp(s,u*(W-2),edge(false,u)+tilt(s,u)-1,Rl+.7))}return tube(L,1.1,5)})),{color:lash,mat:'flat'})
 // brows: a tapering band of short hairs
 const bw=o.man?1.25:.9,by=o.browUp||0,B=[];for(const s of SDS){B.push(sheet(14,4,(u,v)=>{const x=s*(12+36*u),zc=727+by+7*Math.sin(Math.min(1,u*1.35)*Math.PI*.62)-u*u*3.5,h=(3.6-2.4*u*u)*bw*(u<.08?.7:1),z=zc+(v*2-1)*h;return [x,front(f,x,z)-.4-1.9*Math.sin(v*Math.PI),z]}));for(let k=0;k<13;k++){const u=k/13,x=s*(12+36*u),z=727+by+7*Math.sin(Math.min(1,u*1.35)*Math.PI*.62)-u*u*3.5-1.8*bw,x2=x+s*6,z2=z+(3.4-u*2.6)*bw+1;B.push(tube([[x,front(f,x,z)-1.4,z],[x2,front(f,x2,z2)-1.5,z2]],.75,4))}}put_('face',merge(B),{color:o.brow,mat:'fur'})
 // mouth
 const ex=o.smile??.5,zm=u=>654.5+u*u*(4.5*ex)-(1-u*u)*.6,Wm=21+2*ex,lp=o.man?.72:1,age=o.age??.3,lip=(upper)=>sheet(20,6,(a,v)=>{const u=a*2-1,x=u*Wm,k=Math.pow(Math.max(0,1-u*u),.62),e=upper?(5.6*k-1.6*Math.exp(-((u*5)**2)))*lp*(1-age*.3):-7*k*lp*(1-age*.25),z=zm(u)+e*v;return [x,front(f,x,z)-(v<.02?-1.2:.2+2.6*k*Math.sin(Math.PI*Math.min(1,.18+v*.86))),z]})
 put_('face',merge([lip(true),lip(false)]),{color:mixc(o.skin,o.lips||'#a8443f',o.man?.28:.46),mat:'skin',rough:.42})
 const L=[];for(let k=0;k<=12;k++){const u=k/6-1,x=u*(Wm+.6);L.push([x,front(f,x,zm(u))-.35,zm(u)])}put_('face',merge([tube(L,.85,5),...SDS.map(s=>cushion([s*4.6,front(f,s*4.6,675.6)+1.6,675],[2.3,1.6,1.2],1,1,6))]),{color:mixc(dark,'#4a1a18',.35),mat:'flat',cast:false})
 put_('face',merge(SDS.flatMap(earMesh)),{color:shade(skinC,-.03),mat:'skin'})
 if(o.glasses){const g=typeof o.glasses==='string'?o.glasses:'#4a3a30',e=[];for(const s of SDS){const c=[s*31,-103,702],P=[];for(let k=0;k<30;k++){const a=k/30*2*Math.PI,ex_=.72,x=Math.sign(Math.cos(a))*Math.abs(Math.cos(a))**ex_*21,z=Math.sign(Math.sin(a))*Math.abs(Math.sin(a))**ex_*17.5;P.push([c[0]+x,c[1]+(x*s>0?x*s*.22:0),c[2]+z])}e.push(tube(P,2.1,7,true),tube([[s*50,-97,708],[s*58,-90,709],[s*76,-40,709],[s*79,4,708],[s*77,20,700],[s*74,28,686]],1.7,6),cushion([s*9,-99,694],[2,3,4.5],1,1,6))}e.push(tube([[-11,-103,706],[-5,-106,709],[5,-106,709],[11,-103,706]],1.9,6));put_('face',merge(e),{color:g,mat:'gloss',rough:.22})}
}
// ================= hands and feet =================
/** A hand in its own frame: wrist at the origin, fingers along +x, palm facing -z, thumb towards +y*s. curl 0 (flat) to 1 (closed). */
const FING=[[-23,71,[25,16,14],7.6],[-8,76,[29,19,15],8.1],[8,75,[27,18,15],7.9],[22.5,69,[21,14,13],6.9]]   // y of the knuckle, x, lengths, radius; first is next to the thumb
function fingers(s,curl){
 return FING.map(([y0,x0,l,r],k)=>{const y=-y0*s,sp=(-y0*s)*.0035*(1-curl*.6);let a=-(.10+curl*(.75+k*.04)),p=[x0,y,1],L=[p];l.forEach((q,j)=>{p=[p[0]+q*Math.cos(a)*Math.cos(sp),p[1]+q*Math.sin(sp),p[2]+q*Math.sin(a)];L.push(p);a-=(j?.16:.2)+curl*(j?.75:1.15)});return {L,r}})
}
const thumbOf=(s,curl)=>{const c=curl;return {L:[[16,17*s,-6],[42,(37-c*5)*s,-13-c*8],[64,(45-c*18)*s,-18-c*14],[82,(47-c*30)*s,-22-c*17]],r:8.6}}
/** People with the same build and curl share their hands. */
const HANDS=new Map()
function handMesh(s,o,curl){const key=[s,!!o.man,curl]+'';if(!HANDS.has(key))HANDS.set(key,handShape(s,o,curl));return HANDS.get(key)}
function handShape(s,o,curl){
 const w=o.man?1.06:.95,list=[bone([-34,0,-1],[6,0,-1],23*w,22*w)],fs=fingers(s,curl),th=thumbOf(s,curl)
 for(const [k,f] of fs.entries()){const y=f.L[0][1];list.push(bone([14,y*.62,-1],[f.L[0][0]-6,y*.98,-1],12.5,10.2))}
 list.push(bone([18,18*s,-9],[44,24*s,-12],13,9),bone([18,-17*s,-8],[52,-20*s,-7],12,9))
 const palm=blend(list,14),dig=[...fs,th].map(f=>blend(f.L.slice(1).map((b,j)=>bone(f.L[j],b,(f.r-(j)*.55)*w,(f.r-(j+1)*.55)*w)),2.5)),kn=fs.map(f=>ball(add(f.L[0],[-2,0,4]),7.5)),wk=[...fs,th].flatMap(f=>[f.L[1],f.L[2]])
 // near the ball that is being worked on (focus) only some of the fingers, knuckles and wrinkles count
 const box=dig.map((g,k)=>{const L=[...fs,th][k].L;return blend([bone(L[0],L[1],0,0),bone(L[1],L[2],0,0),bone(L[2],L[3],0,0)],.01)});let ep=0,Dg=dig,Kn=kn,Wk=wk
 const pick=()=>{ep=EP;if(!(FR>0)){Dg=dig;Kn=kn;Wk=wk;return}const c=[FX,FY,FZ],v=box.map(b=>b(c)),m=Math.min(...v)+2.3*FR+14;Dg=dig.filter((_,k)=>v[k]<m);Kn=kn.filter(b=>b(c)<8+4*FR);Wk=wk.filter(w=>len(sub(w,c))<14+FR)}
 const f=p=>{if(ep!==EP)pick();let d=palm(p);for(const g of Kn)d=smin(d,g(p),6);let e=1e9;for(const g of Dg)e=Math.min(e,g(p));d=smin(d,e,7);if(d<6)for(const c of Wk){const x=p[0]-c[0],y=p[1]-c[1],z=p[2]-c[2],q=x*x+y*y+z*z;if(q<196)d-=.7*Math.exp(-q/60)}return d}
 const lo=[-32,-60,-78],hi=[152,64,36],g=skin(f,lo,hi,6.1),nail=[...fs,th].map((q,k)=>{const a=q.L[2],b=q.L[3],d=norm(sub(b,a)),side=k===4?norm([.25,.55*s,.8]):[0,0,1],u=norm(sub(side,mulS(d,dot(side,d)))),t=cross(d,u),r=(q.r-1.5)*w,c=add(b,add(mulS(d,r*.18),mulS(u,r*.80)));return sheet(4,5,(x,y)=>{const X=(x*2-1),Y=(y*2-1),e=Math.sqrt(Math.max(0,1-X*X*.98))*Math.sqrt(Math.max(0,1-Y*Y*.6));return add(c,add(mulS(t,X*r*.66),add(mulS(d,Y*r*.80),mulS(u,1.5*e-X*X*r*.30-Math.max(0,Y)*r*.15-.6))))})})
 return {hand:g,nails:merge(nail)}
}
const SOLE=-912,FT=k=>RS[k]
// the foot: heel, instep, ball, toes
const footForm=(grow=0)=>blend(both((j,s)=>[bone([j.A[0],2,-790],[j.A[0],6,-838],36+grow,34+grow),bone([j.A[0],30,-868],[j.A[0]+s*1,8,-862],28+grow,30+grow),bone([j.A[0],-6,-846],[j.A[0]+s*3,-86,-876],33+grow,24+grow),bone([j.A[0]-s*12,-88,-877],[j.A[0]-s*6,-136,-881],21+grow,17+grow),bone([j.A[0]+s*22,-76,-879],[j.A[0]+s*22,-120,-883],18+grow,14+grow),bone([j.A[0]+s*16,20,-880],[j.A[0]+s*20,-60,-880],17+grow,17+grow)]),26)
const flat=(f,z)=>p=>smax(f(p),z-p[2],8)
function footParts(o,add_){
 const bare=!o.shoes&&!o.slippers&&o.socks===o.skin||o.barefoot,bn=['sh0','sh1','ft0','ft1'],lo=[-150,-190,-910],hi=[150,80,-742],c=o.shoes||o.slippers?12:9.6
 if(bare){
  const base=footForm(-1.5),toes=both((j,s)=>[[-19,-142,12],[-2,-146,8.6],[10,-141,8],[21,-133,7.6],[31,-122,7.2]].map(([x,y,r])=>bone([j.A[0]+s*(x+1),y+34,-880],[j.A[0]+s*x,y-8,-897+r],r+1,r))),tn=least(toes),tf=p=>p[1]<-80?tn(p):1e9
  const cut=p=>smax(base(p),-124-p[1],14),mal=both((j,s)=>[ball([j.A[0]-s*32,2,-832],9),ball([j.A[0]+s*31,8,-840],8)])
  add_('feet',skin(flat(p=>{let d=smin(cut(p),tf(p),9);for(const m of mal)d=smin(d,m(p),14);return d},-898),lo,hi,6.6),{color:o.skin,mat:'skin'},bn)
  add_('feet',merge(both((j,s)=>[[-19,-150,12],[-2,-154,8.6],[10,-149,8],[21,-141,7.6],[31,-130,7.2]].map(([x,y,r])=>cushion([j.A[0]+s*x,y-4,-897+r*1.75],[r*.6,r*.55,r*.24],1,1,6)))),{color:mixc(o.skin,'#f2d8cc',.45),mat:'gloss',rough:.4},bn);return
 }
 const f0=footForm(),f=p=>f0(p)+(p[2]>-850&&p[2]<-796?Math.sin(p[2]*.2+Math.sin(p[0]*.07)*1.2+p[1]*.05)*1.1*step(-850,-832,p[2]):0),s0=flat(f,-899),m={color:o.socks,mat:'knit'},acc={color:o.sockTip||shade(o.socks,-.18),mat:'knit'}
 const heel=p=>Math.sqrt((p[1]-44)*(p[1]-44)+(p[2]+886)*(p[2]+886))-34,toe=p=>p[1]+124+.03*p[2]*0
 add_('feet',skin(s0,lo,hi,c),m,bn);add_('feet',skin(p=>Math.max(s0(p)-1.3,Math.min(toe(p),heel(p))),lo,[150,90,-845],c),acc,bn)
 add_('feet',merge(both((j,s)=>[band(p=>f0(p),[j.A[0],3,0],[0,0,1],-790,-744,66,3,(a,v)=>1.2+1.1*Math.sin(a*30)+(v>.98?-2:0))])),{...m,color:shade(o.socks,.06)},bn)
 if(o.shoes)shoeParts(o,add_);else if(o.slippers)slipperParts(o,add_)
}
/** The outline of a sole from above: distance. */
const sole2=(j,s,g)=>{const c=[[0,28,33],[1,-10,30],[2,-60,37],[1,-104,41],[-3,-134,33]];return p=>{let d=1e9;for(let k=0;k<c.length-1;k++){const a=c[k],b=c[k+1],[e,t]=seg([p[0],p[1],0],[j.A[0]+s*a[0],a[1],0],[j.A[0]+s*b[0],b[1],0]);d=smin(d,e-a[2]-(b[2]-a[2])*t,10)}return d-g}}
/** The sole: its outline swept over a rounded side with a groove; the toe lifts a little. */
function soleMesh(j,s,g,h){const f=sole2(j,s,g),c=[j.A[0]+s*1,-58],pr=[[-60,0],[-7,0],[-1.5,1.5],[0,5],[0,h*.46],[-1.6,h*.52],[0,h*.58],[0,h-4],[-1.5,h-1],[-8,h],[-60,h]];return sheet(44,pr.length-1,(u,v)=>{const a=-s*u*2*Math.PI,d=[Math.cos(a),Math.sin(a)],q=pr[Math.round(v*(pr.length-1))];let t=0;for(let k=0;k<40;k++){const e=f([c[0]+d[0]*t,c[1]+d[1]*t]);if(e>-.05)break;t-=e}t=Math.max(0,q[0]<=-60?0:t+q[0]);const y=c[1]+d[1]*t;return [c[0]+d[0]*t,y,SOLE+q[1]+7*step(-110,-175,y)*(1-.4*v)+(y>0&&v>.6?3*step(0,40,y):0)]})}
function shoeParts(o,add_){
 const bn=['ft0','ft1'],f0=footForm(5),top=p=>-834+18*step(-10,50,p[1])-24*step(10,-60,p[1])*0,col=o.shoes,sneak=o.shoeStyle!=='leather',mat=sneak?(o.shoeMat||'cloth'):'leather'
 const upper=p=>{const d=smax(f0(p),SOLE+20-p[2],6);return Math.max(d,p[2]-top(p)-(p[1]<-6?40:0))}
 const open=p=>{const x=Math.abs(p[0])-88,z=p[2]+806;const a=x/33,b=(p[1]+2)/44,c=z/30;return Math.sqrt(a*a+b*b+c*c)-1},up_=p=>Math.max(upper(p),-open(p)*28),lo=[-165,-205,-920],hi=[165,95,-792]
 add_('shoes',skin(up_,lo,hi,9,[[1,-6]]),{color:col,mat,...(sneak?{}:{rough:.3})},bn)
 add_('soles',merge(both((j,s)=>[soleMesh(j,s,5.5,26)])),{color:o.soles||(sneak?'#f1ece0':'#33261d'),mat:'rubber',rough:.65},bn)
 const F=p=>f0(p),on=(x,y,h)=>{let z=-790;for(let k=0;k<50;k++){const v=F([x,y,z]);if(v<.05)break;z-=v*.8}return [x,y,z+h]},lace=[],trim=[],eye=[]
 for(const s of SDS){const cx=s*88;for(let k=0;k<5;k++){const y=-44-k*13,w=13-k*.6;lace.push(tube([[-w-4,y+2],[-w*.5,y-1],[0,y-3],[w*.5,y-1],[w+4,y+2]].map(([x,q],i)=>on(cx+x,q,i===0||i===4?1:3.6)),2.1,4));if(k<4)lace.push(tube([[-w,y],[0,y-7],[w,y-13]].map(([x,q])=>on(cx+x,q,3)),1.9,4));for(const e of SDS)eye.push(cushion(on(cx+e*(w+4),y+2,.8),[3,3,1.6],1,1,6))}
  const kx=on(cx,-40,6);for(const e of SDS)lace.push(tube([kx,add(kx,[e*13,7,5]),add(kx,[e*22,-3,2]),add(kx,[e*11,-7,2]),kx],1.8,5),tube([kx,add(kx,[e*8,-14,0]),on(cx+e*19,-66,3)],1.7,5))
  trim.push(sheet(8,8,(u,v)=>{const p=on(cx+(u*2-1)*15,-28-v*62,1.4+1.2*Math.sin(u*Math.PI));return v<.12?add(p,[0,6,9*(1-v/.12)]):p}),tube([...Array(19)].map((_,k)=>{const a=(-60+k*300/18)*D,x=Math.sin(a+Math.PI/2+.0)*0;void x;const q=[cx+Math.cos((90-150+k*300/18)*D)*31,6+Math.sin((90-150+k*300/18)*D)*36];return [q[0],q[1],top([0,q[1],0])+3-5*Math.abs(Math.cos((90-150+k*300/18)*D))]}),4.2,7))}
 add_('shoes',merge(lace),{color:o.laces||'#f4efe4',mat:'cotton'},bn);add_('shoes',merge(trim),{color:shade(col,-.16),mat},bn);add_('shoes',merge(eye),{color:'#c9ccce',mat:'metal'},bn)
 add_('shoes',merge(both((j,s)=>[-108,-112].map(y0=>tube([...Array(11)].map((_,k)=>{const u=k/5-1;return on(j.A[0]-s*2+u*36,y0+13*u*u,.5-5*Math.abs(u)**6)}),.95,4)))),{color:shade(col,.3),mat:'cotton'},bn)
}
function slipperParts(o,add_){
 const bn=['ft0','ft1'],f0=footForm(5.5),col=o.slippers,lo=[-165,-205,-920],hi=[165,95,-810],none=0
 add_('shoes',skin(p=>Math.max(smax(f0(p),SOLE+10-p[2],5),p[1]+34-.35*(p[2]+860)),lo,hi,9),{color:col,mat:'wool'},bn);add_('soles',merge(both((j,s)=>[soleMesh(j,s,3,15)])),{color:o.soles||'#5b4636',mat:'rubber'},bn)
 add_('shoes',merge(both((j,s)=>[tube([...Array(17)].map((_,k)=>{const a=k/16*Math.PI,x=j.A[0]+s*1+Math.cos(a)*44,z0=-898+Math.sin(a)*66;const y=-34+.35*(z0+860),c=[j.A[0]+s*1,y,-880],d=norm(sub([x,y,z0],c));return add(c,mulS(d,out(f0,c,d)-1))}),4.4,6)])),{color:o.trimCol||'#efe6d6',mat:'fur'},bn)
}
/** A ring of cloth lying on the surface f round the axis through c along ax, from h0 to h1 (in the axis direction), n columns. lift(angle,v) mm */
function band(f,c,ax,h0,h1,n,m,lift){
 const d=norm(ax),x=norm(cross(Math.abs(d[1])<.9?[0,1,0]:[1,0,0],d)),y=cross(d,x)
 return sheet(n,m,(u,v)=>{const a=u*2*Math.PI,r=add(mulS(x,Math.cos(a)),mulS(y,Math.sin(a))),q=add(c,mulS(d,h0+(h1-h0)*v)),t=out(f,q,r,240);return add(q,mulS(r,t+lift(a,v)))})
}
// ================= clothes =================
const TORSO={                                                // z -> half width, front, back
 a:curve([[-120,140],[-60,154],[0,155],[60,152],[130,149],[190,149],[260,152],[330,157],[400,160],[450,151],[495,122],[530,82],[560,61],[590,54]]),
 f:curve([[-120,84],[-60,92],[0,93],[100,91],[190,91],[300,99],[380,105],[440,98],[500,78],[540,57],[565,50],[590,48]]),
 b:curve([[-120,92],[-60,104],[0,104],[90,88],[180,86],[290,96],[380,104],[440,103],[500,88],[540,70],[565,62],[590,56]])}
const fine=(p,k=1)=>k*(Math.sin(p[0]*.043+p[2]*.021+Math.sin(p[1]*.05)*1.3)+Math.sin(p[2]*.037-p[0]*.027+2+p[1]*.03))
/** Along a limb a->b: distance beyond b (minus before), radius out from the axis, angle round it. */
const limb=(a,b)=>{const d=norm(sub(b,a)),x=norm(cross(d,[0,1,0])),y=cross(d,x),L=len(sub(b,a));return p=>{const e=sub(p,a),u=dot(e,x),v=dot(e,y);return [dot(e,d),Math.atan2(v,u),Math.hypot(u,v),L]}}
/** Only how far along a limb a->b a point is. */
const along=(a,b)=>{const d=norm(sub(b,a)),o=dot(a,d),x=d[0],y=d[1],z=d[2];return p=>p[0]*x+p[1]*y+p[2]*z-o}
function bodies(o){
 const sh=o.shape||{},wide=sh.wide??(o.man?1:.955),belly=sh.belly??0,chest=sh.chest??(o.man?0:9),hip=sh.hip??(o.man?0:3),thin=o.top==='tee'?.6:1
 const hang=o.tuck?0:o.top==='tee'?.8:1                       // a loose top falls straight from the chest instead of following the waist
 // half width, front and back at every mm of height
 const HA=new Float64Array(712),HF=new Float64Array(712),HB=new Float64Array(712);let maxA=0,maxB=0;for(let k=0;k<712;k++){const z=Math.min(590,k-120);HA[k]=TORSO.a(z)*wide+hip*bump(z,-30,90)-(o.man?0:3)*bump(z,170,70)+hang*(8*bump(z,150,120)+3*bump(z,20,60));HF[k]=TORSO.f(z)+chest*bump(z,370,75)+belly*15*bump(z,95,115)+hang*5*bump(z,180,110);HB[k]=TORSO.b(z)+hang*7*bump(z,130,120);maxA=Math.max(maxA,HA[k]);maxB=Math.max(maxB,HF[k],HB[k])}
 const torso=(x,y,pz)=>{const u=(pz<-120?-120:pz>590?590:pz)+120,i=u|0,t=u-i,H=y<0?HF:HB,a=HA[i]+(HA[i+1]-HA[i])*t,b=H[i]+(H[i+1]-H[i])*t,r=Math.sqrt(x*x+y*y);if(r<1)return -b;const k=Math.pow(Math.pow(Math.abs(x)/a,2.35)+Math.pow(Math.abs(y)/b,2.35),1/2.35),d=r*(1-1/k),e=pz>590?pz-590:pz<-120?-120-pz:0;return (e?Math.sqrt((d>0?d*d:0)+e*e):d)*.86},tor=p=>torso(p[0],p[1],p[2])
 // the torso melted (over k mm) into something that is d away; not worked out where it is too far off to matter
 const withTorso=(p,d,k,o_)=>{const x=p[0]<0?-p[0]:p[0],m=(d+k-o_)/.86;return x-maxA>m||p[1]-maxB>m||-p[1]-maxB>m?d:smin(torso(p[0],p[1],p[2])+o_,d,k)}
 const armr=o.man?1:.92,arms=both(j=>[bone(add(j.S,[-Math.sign(j.S[0])*11,0,-5]),mid(j.S,j.E,.45),50*wide,47*armr),bone(mid(j.S,j.E,.45),j.E,48*armr,43*armr),bone(j.E,mid(j.E,j.W,.25),43*armr,43*armr),bone(mid(j.E,j.W,.25),j.W,43*armr,31*armr)])
 const limbs=RS.map(j=>limb(j.S,j.E)),lower=RS.map(j=>limb(j.E,j.W)),alongU=RS.map(j=>along(j.S,j.E)),alongF=RS.map(j=>along(j.E,j.W))
 const legList=both((j,s)=>[bone(add(j.hip,[-s*3,0,0]),mid(j.hip,j.K,.35),81,74),bone(mid(j.hip,j.K,.35),j.K,75,58),bone([s*34,0,-74],[s*60,0,-110],50,54),bone(j.K,mid(j.K,j.A,.3),58,54),bone(mid(j.K,j.A,.3),[j.A[0],3,j.A[2]+34],54,o.slim?44:49)]),pel=p=>{const z=clamp(p[2],-60,110);return smax(torso(p[0],p[1],z)+3,Math.max(-58-p[2],p[2]-110),20)}
 const legs=blend(legList,30),legFold=p=>{
  let w=0;const k=p[0]>0?0:1,s=SDS[k],z=p[2],b1=bump(z,-425-s*14,60),b2=bump(z,-775,42)
  if(b1>1e-4||b2>1e-4){const a=Math.atan2(p[1],(p[0]-s*88)*s);w+=1.9*b1*Math.sin(z*.085+Math.sin(a+.6+s*.5)*2.2+s)*(.25+.75*Math.pow(.5+.5*Math.sin(a+s*.7),2));w+=2.5*b2*Math.sin(z*.14+Math.sin(a+1.2+s*.8)*1.7)}
  if(z>-190){const d=Math.sqrt(p[0]*p[0]+(z+88)*(z+88)),q=Math.atan2(z+88,Math.abs(p[0]));w+=1.1*Math.exp(-(((d-92)/32)**2))*Math.sin(q*3.4+1+s*.9)*(s>0?1:.55)*(Math.abs(p[1])>30?1:.3)}
  return w+fine(p,.75)*thin}
 const slack=p=>{const d=legs(p),z=p[2];return -58-z>d+34||z-110>d+34?d:smin(d,pel(p),34)},trousers=p=>{const d=slack(p);return d>14?d:d-legFold(p)}
 const armFold=p=>{
  const k=p[0]>0?0:1,t=alongU[k](p),t2=alongF[k](p),b1=bump(t2,-4,58),b2=bump(t2,205,38),b3=bump(t,90,80);let w=0
  if(b1>1e-4||b2>1e-4){const a2=lower[k](p)[1];w+=2.8*b1*Math.sin(t2*.13+Math.sin(a2+.4)*1.8)*(.5+.5*Math.cos(a2)*Math.cos(a2));w+=2.4*b2*Math.sin(t2*.16+Math.sin(a2+2)*1.2)}if(b3>1e-4)w+=1.6*b3*Math.sin(t*.07+limbs[k](p)[1]*2)
  return w}
 const bodyFold=p=>{
  const x=Math.abs(p[0]),z=p[2];let w=2.7*bump(z,60,75)*Math.sin(z*.085+Math.sin(p[0]*.021+(p[1]>0?1.4:0))*1.6);const d=Math.sqrt((x-128)*(x-128)+(z-415)*(z-415)),q=Math.atan2(z-415,x-128);w+=2.4*Math.exp(-(((d-66)/36)**2))*Math.sin(q*6+(p[1]>0?1:0))*(q<0||q>2?1:.25);w+=1.5*bump(x,95,60)*bump(z,250,130)*Math.sin(x*.07+z*.012)
  return w+fine(p,.9)*thin}
 const yoke=both((j,s)=>[bone([s*30,9,549],[s*92,6,519],43,43),bone([s*92,6,519],[s*146,2,484],43,44)]);arms.push(...yoke);const armU=blend(arms,24),bare_=p=>withTorso(p,armU(p),40,0)
 const hem=o.tuck?64:(o.hem??(o.top==='shirt'?-86:-74)),over=o.tuck?0:o.top==='tee'?4.5:6.5
 const top0=p=>{let d=withTorso(p,armU(p),40,-1);if(p[2]<120&&!o.tuck)d=smin(d,slack(p)-over,10);return d}
 const top=p=>{const d=top0(p);if(d>14)return d;const u=step(150,190,Math.abs(p[0]));return d-(u<1?bodyFold(p)*(1-u)*(o.top==='tee'?.75:1):0)-(u>0?armFold(p)*u*(o.top==='tee'?.5:1):0)-(o.tuck?5*bump(p[2],92,26):0)}
 return {tor,armU,bare:bare_,slack,trousers,top,top0,hem,over,alongU,alongF}
}
/** The trousers, with everything sewn on them. */
function trousersOf(o,B,add_){
 const st=o.bottom||'jeans',col=o.trousers,mat={jeans:'denim',chinos:'cotton',pyjama:'cotton',jogger:'knit'}[st]||'denim',bn=null,m={color:col,mat},zTop=o.tuck?84:20,hemZ=o.cuffZ??-812,f=B.trousers
 const g=skin(p=>smax(smax(f(p),p[2]-zTop,4),hemZ-p[2],3),[-215,-130,-835],[215,130,zTop+12],16.6);add_('trousers',g,m,bn)
 const pt=(x,z,h,bk)=>{const y=bk?back(f,x,z):front(f,x,z);return [x,y+(bk?h:-h),z]},seam=[],patch=[]
 const hemB=both((j,s)=>[band(f,[j.A[0],3,0],[0,0,1],hemZ-3,hemZ+(st==='jogger'?44:20),st==='jogger'?84:30,4,(a,v)=>(v<.05?-2:v>.95?0:1.7)+(st==='jogger'?Math.sin(a*28)*.9:0))]);add_('trousers',merge(hemB),{color:shade(col,.05),mat},bn)
 if(st==='jeans'||st==='chinos'){
  const th=st==='jeans'?{color:o.stitch||'#c08c50',mat:'cotton'}:{color:shade(col,-.2),mat:'cotton'}
  for(const s of SDS){const L=[],R=[];for(let k=0;k<=10;k++){const u=k/10,x=s*(66+u*72),z=(o.tuck?70:12)-Math.pow(u,2.4)*66-u*8;L.push(pt(x,z,.9))}seam.push(tube(L,.95,4));for(let k=0;k<=34;k++){const z=hemZ+18+(zTop-10-hemZ-18)*k/34,c=[s*(z>-10?0:88),0,z],t=out(f,c,[s,.04,0],240);R.push([c[0]+s*(t+.4),.04*t,z])}seam.push(tube(R,1,4))
   if(st==='jeans'){const zz=o.tuck?6:-14,x0=s*46,x1=s*118;patch.push(sheet(8,8,(u,v)=>{const x=x0+(x1-x0)*u,z=zz-88*v+(v>.95?-9*(1-Math.abs(u*2-1)):0);return pt(x,z,u<.01||u>.99||v<.01||v>.99?.2:2,true)}));const Q=[[0,0],[1,0],[1,1],[.5,1.1],[0,1],[0,0]].map(([u,v])=>pt(x0+(x1-x0)*(.05+.9*u),zz-3-80*v,2.4,true));for(let k=0;k<5;k++){const A=Q[k],E=Q[k+1];seam.push(tube([0,.25,.5,.75,1].map(t=>{const q=mid(A,E,t);return pt(q[0],q[2],2.5,true)}),.9,4))}}}
  const fly=[];for(let k=0;k<=9;k++)fly.push(pt(k<7?20:20-(k-6)*6.5,(o.tuck?66:10)-k*9.5+(k>6?(k-6)*4:0),.8));seam.push(tube(fly,.9,4));add_('trousers',merge(seam),th,bn);if(patch.length)add_('trousers',merge(patch),{color:shade(col,-.06),mat},bn)
 }else if(st==='pyjama'){const R=[];for(const s of SDS){const L=[];for(let k=0;k<=34;k++){const z=hemZ+4+(zTop-hemZ-8)*k/34,c=[s*(z>-10?0:88),0,z],t=out(f,c,[s,0,0],240);L.push([c[0]+s*(t+.6),0,z])}R.push(tube(L,2,5))}add_('trousers',merge(R),{color:o.piping||shade(col,.55),mat:'cotton'},bn)}
 if(o.tuck){
  add_('trousers',band(f,[0,0,0],[0,0,1],56,96,60,5,(a,v)=>(v<.02?0:v>.98?-3:2)),{color:shade(col,-.04),mat},bn);const lp=[];for(const a of [35,90,145,215,325,270])lp.push(a);if(o.belt!==false){const bl=o.belt||'#5a3d28';add_('trousers',band(f,[0,0,0],[0,0,1],60,91,72,5,(a,v)=>(v<.02||v>.98?2:4.6)),{color:bl,mat:'leather'},bn)
   const c=pt(0,75.5,6),e=[[-19,-17],[19,-17],[19,17],[-19,17]];add_('trousers',merge([tube(e.map(([x,z])=>[x,c[1]+Math.abs(x)*.05,75.5+z]),2.4,6,true),tube([[-19,c[1]-.5,75.5],[12,c[1]-1.5,75.5]],1.7,5)]),{color:'#c9b27a',mat:'brass'},bn)}
  add_('trousers',merge([[-72,0],[72,0],[-128,1],[128,1],[0,1]].map(([x,b])=>sheet(2,6,(u,v)=>pt(x+(u*2-1)*5.5,53+47*v,v<.02||v>.98?1:7,b)))),{color:shade(col,-.08),mat},bn)}
}
function topOf(o,B,add_){
 const kind=o.top,col=o.shirt,mat=o.topMat||{sweater:'knit',cardigan:'knit',shirt:'cotton',tee:'cotton',pyjama:'cotton',hoodie:'cloth',polo:'cotton'}[kind]||'knit',short=kind==='tee'||kind==='polo',m={color:col,mat},rib=kind==='sweater'||kind==='cardigan'||kind==='hoodie',f=B.top
 const NZ=p=>p[2]-567-.34*p[1]*(p[1]<0?1:.35),endS=short?.60:null,cuffT=(rib?FA-52:FA-30)
 const cut=p=>{let d=smax(f(p),NZ(p),5);const h=rib&&!o.tuck?B.hem+30:B.hem;if(rib&&!o.tuck)d+=4*step(h+22,h+2,p[2]);d=smax(d,h-p[2],3);const k=p[0]>0?0:1;if(Math.abs(p[0])>170){d=short?smax(d,B.alongU[k](p)-UA*endS,3):smax(d,B.alongF[k](p)-cuffT,3)}return d}
 add_('shirt',skin(cut,[short?-330:-520,-140,B.hem-4],[short?330:520,150,600],16,short?[[0,170],[0,-170]]:[]),m,null)
 const pt=(x,z,h,bk)=>{const y=bk?back(f,x,z):front(f,x,z);return [x,y+(bk?h:-h),z]},t0=[0,0,0],dirL=RS.map(j=>norm(sub(j.W,j.E)))
 if(rib){                                                  // knitted bands at the hem, the wrists and the neck
  const R=[];if(!o.tuck)R.push(band(B.top0,t0,[0,0,1],B.hem-8,B.hem+38,120,4,(a,v)=>(v<.03?-4:v>.97?-1.5:.2)+1.6+1.1*Math.sin(a*40)*Math.min(1,v*8)))
  RS.forEach((j,k)=>R.push(band(B.armU,j.E,dirL[k],FA-62,FA-4,60,4,(a,v)=>(v>.97?-4:v<.03?-1.5:.4)+.95*Math.sin(a*20)*Math.min(1,(1-v)*8))));add_('shirt',merge(R),{color:shade(col,-.07),mat},null)}
 else if(short)add_('shirt',merge(RS.map((j,k)=>band(f,j.S,norm(sub(j.E,j.S)),UA*endS-17,UA*endS+2,34,4,(a,v)=>(v>.95?-3:v<.05?0:1.5)))),{color:shade(col,-.03),mat},null)
 else{const cf=kind==='pyjama'?{color:o.piping||shade(col,.55),mat}:m;add_('shirt',merge(RS.map((j,k)=>band(f,j.E,dirL[k],FA-66,FA-10,44,6,(a,v)=>(v>.98?-3.5:v<.03?0:2.6)))),{...cf,color:shade(cf.color,kind==='pyjama'?0:.04)},null)
  if(kind!=='pyjama'){const b=RS.map((j,k)=>{const c=add(j.E,mulS(dirL[k],FA-38)),r=norm([dirL[k][2]*-.0,1,0]),q=norm(sub(r,mulS(dirL[k],dot(r,dirL[k])))),t=out(f,c,q);return button(add(c,mulS(q,t+3)),q,5)});add_('shirt',merge(b),{color:o.buttons||'#efe9dc',mat:'plastic'},null)}}
 if(!rib&&!o.tuck)add_('shirt',band(f,t0,[0,0,1],B.hem-3,B.hem+15,64,4,(a,v)=>(v<.05?-3:v>.95?0:1.4)),{color:shade(col,-.03),mat},null)
 // the neck
 const nR=a=>{const x=Math.sin(a),y=-Math.cos(a);return [x,y]},ell=(a,r,h)=>{const [x,y]=nR(a),c=[0,4,565],k=1/Math.hypot(x/(59+r),y/((y<0?55:61)+r));return [c[0]+x*k,c[1]+y*k,c[2]+h+(y<0?-15*(-y)**1.6:9*y)]}
 if(kind==='shirt'||kind==='pyjama'||kind==='polo'||o.collar&&kind==='cardigan'){
  const cc=kind==='cardigan'?{color:o.collar,mat:'cotton'}:{color:o.collar&&kind!=='shirt'?o.collar:shade(col,.05),mat},open=kind==='shirt'?6:15
  const leaf=(u,v)=>{const a=(open+(360-2*open)*u)*D,w=Math.pow(Math.abs(Math.cos(a/2)),7),W=v<.35?v/.35:1,dn=v<.35?0:(v-.35)/.65,h=v<.35?-6+W*29:23+4*Math.sin(dn*Math.PI)-dn*(33+22*w),r=v<.35?-1-W*3:-4+3*Math.sin(Math.min(1,dn*3)*1.57)+dn*(13+7*w),p=ell(a,r,h);if(dn>.6&&w>.2){const [x]=nR(a);p[0]+=Math.sign(x)*w*10*(dn-.6);p[1]=Math.min(p[1],front(f,p[0],p[2])-2.5)}return p}
  add_('shirt',sheet(72,12,leaf),cc,['chest']);if(kind==='pyjama'){const L=[];for(let k=0;k<=60;k++)L.push(leaf(k/60,1));add_('shirt',tube(L,1.8,5),{color:o.piping||shade(col,.55),mat},['chest'])}
 }else if(kind!=='cardigan'){
  const L=u=>ell(u*2*Math.PI,2,0);add_('shirt',sheet(96,7,(u,v)=>{const a=u*2*Math.PI,w=v*2*Math.PI*.8-.9,rr=kind==='tee'?5:7.2,q=ell(a,3+rr*Math.cos(w)*.72+(kind==='tee'?0:.55*Math.sin(a*32)),3+(kind==='tee'?8:11)*Math.sin(w));return q}),{color:shade(col,-.07),mat},['chest']);void L
  if(o.collar)add_('shirt',sheet(60,4,(u,v)=>ell(u*2*Math.PI,-3+v*.5,-4+22*v)),{color:o.collar,mat:'cotton'},['chest'])}
 // down the front
 if(kind==='shirt'||kind==='pyjama'||kind==='cardigan'||kind==='polo'){
  const z1=kind==='cardigan'?508:536,z0=kind==='polo'?400:B.hem+4,w=kind==='cardigan'?17:14.5,xo=kind==='cardigan'?0:2;add_('shirt',sheet(4,46,(u,v)=>{const z=z0+(z1-z0)*v;return pt(xo+(u*2-1)*w,z,u<.01||u>.99?.3:2.4)}),{color:shade(col,kind==='cardigan'?-.08:.05),mat},null)
  const n=kind==='polo'?3:kind==='cardigan'?6:7,b=[];for(let k=0;k<n;k++){const z=z1-(kind==='polo'?18:kind==='cardigan'?16:14)-k*(z1-z0-(kind==='polo'?48:44))/(n-(kind==='polo'?1:.6));if(o.tuck&&z<98)continue;const p=pt(xo,z,2.8);b.push(button(p,grad(f,[xo,p[1]+3,z]),kind==='cardigan'?7:5))}add_('shirt',merge(b),{color:o.buttons||(kind==='cardigan'?'#5b4330':'#f1ece0'),mat:'plastic'},null)
  if(kind==='cardigan'){const yv=(x,z,h)=>Math.min(front(f,x,Math.min(z,536)),-48-(560-z)*.32)-h,V=(e,v)=>[e*(48*Math.pow(1-v,1.15)+7*v),566-62*v];add_('shirt',sheet(20,9,(u,v)=>{const [x1,z]=V(1,v),x=(u*2-1)*x1;return [x,yv(x,z,3.2),z-(1-v)*9*(1-(u*2-1)**2)]}),{color:o.collar||'#efe9dd',mat:'cotton'},['chest']);add_('shirt',merge(SDS.map(e=>sheet(4,14,(u,v)=>{const [x,z]=V(e,v),k=u*2-1;return [x+e*k*8,yv(x+e*k*8,z,3.6+1.6*(1-k*k)),z+k*4]}))),{color:shade(col,-.08),mat},['chest'])}}
 if((kind==='shirt'||kind==='pyjama')&&o.pocket!==false){const x0=44,x1=112,z1=404,H=80,e=(u,v)=>pt(x0+(x1-x0)*u,z1-H*v-(v>.95?8*(1-Math.abs(u*2-1)):0),u<.01||u>.99||v>.99?.3:v<.01?3.2:2);add_('shirt',sheet(8,8,e),{color:shade(col,.03),mat},null);add_('shirt',sheet(8,2,(u,v)=>pt(x0-.5+(x1-x0+1)*u,z1+2-15*v,3.5)),{color:shade(kind==='pyjama'?(o.piping||shade(col,.5)):col,kind==='pyjama'?0:-.05),mat},null)}
 if(kind==='hoodie'){add_('shirt',sheet(16,8,(u,v)=>{const x=(u*2-1)*(78+22*v)*1,z=112-104*v;return pt(x,z,u<.01||u>.99||v>.99||v<.01?.4:5)}),{color:shade(col,-.04),mat},null);add_('shirt',sheet(40,12,(u,v)=>{const a=(28+304*u)*D,b=.5-.5*Math.cos(a),w=v*Math.PI*1.1-.3;return ell(a,6+b*24*Math.sin(w)+6*Math.sin(w),4+14*Math.cos(w)*(1+b*.8)-b*34*v)}),m,['chest']);add_('shirt',merge(SDS.map(s=>tube([ell(s*24*D,9,0),pt(s*27,505,4),pt(s*30,455,4),pt(s*29,410,5)],2.1,5))),{color:'#efe9dc',mat:'cotton'},null)}
 if(o.stripes&&!short||o.stripes&&short){const S=[];for(let z=(rib?B.hem+58:B.hem+40);z<440;z+=o.stripeGap||46)S.push(band(f,t0,[0,0,1],z,z+(o.stripeW||15),64,2,(a,v)=>{const x=Math.cos(a);return z>300&&Math.abs(x)>.9?-14:v<.02||v>.98?.2:.9}));add_('shirt',merge(S),{color:o.stripes,mat},null)}
}
const button=(c,n,r)=>{const u=norm(cross(n,[.1,.2,1])),v=cross(n,u),P=[],I=[],N=[],q=(x,h)=>{for(let k=0;k<12;k++){const a=k/12*2*Math.PI;P.push(...add(c,add(mulS(n,h),add(mulS(u,Math.cos(a)*x),mulS(v,Math.sin(a)*x)))));N.push(...norm(add(mulS(n,1),add(mulS(u,Math.cos(a)*.5),mulS(v,Math.sin(a)*.5)))))}};q(r,-1);q(r,1);q(r*.72,1.7);q(r*.62,1);for(let j=0;j<3;j++)for(let k=0;k<12;k++){const a=j*12+k,b=j*12+(k+1)%12;I.push(a,b,b+12,a,b+12,a+12)}const m=P.length/3;P.push(...add(c,mulS(n,1)));N.push(...n);for(let k=0;k<12;k++)I.push(m,36+k,36+(k+1)%12);return {p:P,n:N,i:I}}
// ================= putting it together =================
const CLOTH=['pelvis','chest','ua0','ua1','fa0','fa1','th0','th1','sh0','sh1'],JOINT=[['ua0','fa0',44],['ua1','fa1',44],['th0','sh0',58],['th1','sh1',58],['pelvis','th0',80],['pelvis','th1',80]].map(([a,b,r])=>[BI[a],BI[b],r])
const flatOf=names=>names.F||(names.F=new Float64Array(names.flatMap(n=>{const [,a,b,ra,rb]=BONES[BI[n]],d=sub(b,a);return [...a,...d,1/(dot(d,d)||1),ra,rb-ra,BI[n]]})))
/** How much each bone near the points of a surface carries them along: up to four bones a point, the strongest first. */
function shares(P,names){
 const F=flatOf(names),m=names.length,n=P.length/3,bi=new Uint8Array(4*n),w=new Float32Array(4*n),W=new Float64Array(m),cloth=names===CLOTH,i0=names.indexOf('th0'),i1=names.indexOf('th1')
 for(let v=0,o=0;v<n;v++,o+=4){
  const x=P[3*v],y=P[3*v+1],z=P[3*v+2],lap=cloth&&y<0&&z<28&&z>-230?step(12,-55,y)*step(28,-50,z)*step(-230,-150,z):0;let e=1e9,s=0
  for(let k=0,q=0;k<m;k++,q+=10){const ex=x-F[q],ey=y-F[q+1],ez=z-F[q+2],dx=F[q+3],dy=F[q+4],dz=F[q+5];let t=(ex*dx+ey*dy+ez*dz)*F[q+6];t=t<0?0:t>1?1:t;const a=ex-dx*t,b=ey-dy*t,c=ez-dz*t,d=W[k]=Math.sqrt(a*a+b*b+c*c)/(F[q+7]+F[q+8]*t);if(d<e)e=d}
  for(let k=0;k<m;k++){const d=W[k]-e;s+=W[k]=d>1.2?0:Math.exp(-7*d)}
  if(lap>0){const r=step(-50,50,x);for(let k=0;k<m;k++)W[k]=W[k]/s*(1-lap)+(k===i0?lap*r:k===i1?lap*(1-r):0);s=1}     // the front of the hem lies on the lap when sitting
  let sum=0;for(let j=0;j<4;j++){let b=-1,g=.02*s;for(let k=0;k<m;k++)if(W[k]>g){g=W[k];b=k}if(b<0)break;bi[o+j]=F[10*b+9];w[o+j]=g;sum+=g;W[b]=0}
  for(let j=0;j<4;j++)w[o+j]/=sum
 }
 return {bi,w}
}
/** The head is drawn a little larger than its measurements, which looks friendlier. */
const grown=g=>{if(g.big)return g;g.big=true;for(let k=0;k<g.p.length;k+=3){const s=.162*step(570,634,g.p[k+2]-.3*g.p[k+1]);g.p[k]*=1+s;g.p[k+1]+=(g.p[k+1]+4)*s;g.p[k+2]+=(g.p[k+2]-614)*s}return g}
const headShare=P=>{const n=P.length/3,bi=new Uint8Array(4*n),w=new Float32Array(4*n);for(let v=0;v<n;v++){const x=step(552,612,P[3*v+2]-.42*P[3*v+1]),h=x>.5;bi[4*v]=h?BI.head:BI.chest;w[4*v]=h?x:1-x;if(x>0&&x<1){bi[4*v+1]=h?BI.chest:BI.head;w[4*v+1]=h?1-x:x}}return {bi,w}}
/** Splits the points where the cloth's pattern changes its plane, and gives every point its place in the pattern. from: which point each one was. */
function unwrap(g){
 const {p,n,i}=g,m=p.length/3,seen=new Int32Array(3*m).fill(-1),from=new Int32Array(3*m),plane=new Uint8Array(3*m),I=new Uint32Array(i.length);let c=0
 for(let f=0;f<i.length;f+=3){const a=3*i[f],b=3*i[f+1],d=3*i[f+2],ax=Math.abs(n[a]+n[b]+n[d]),ay=Math.abs(n[a+1]+n[b+1]+n[d+1]),az=Math.abs(n[a+2]+n[b+2]+n[d+2]),x=az>ax&&az>ay?2:ay>=ax?1:0
  for(let k=0;k<3;k++){const v=i[f+k],key=v*3+x;let j=seen[key];if(j<0){j=seen[key]=c++;from[j]=v;plane[j]=x}I[f+k]=j}}
 const P=new Float32Array(3*c),N=new Float32Array(3*c),U=new Float32Array(2*c)
 for(let j=0;j<c;j++){const v=3*from[j],x=plane[j];for(let r=0;r<3;r++){P[3*j+r]=p[v+r];N[3*j+r]=n[v+r]}U[2*j]=p[x?v:v+1];U[2*j+1]=p[x===2?v+1:v+2]}
 return {p:P,n:N,uv:U,i:I,from:from.subarray(0,c)}
}
const WEAVE={knit:1.15,cotton:.8,denim:.75,wool:.8}            // finer cloth than on furniture
const LOOKS={sweater:{bottom:'jeans'},shirt:{bottom:'chinos'},tee:{bottom:'jeans'},polo:{bottom:'chinos'},cardigan:{bottom:'chinos'},hoodie:{bottom:'jogger'},pyjama:{bottom:'pyjama'}}
/** All shapes of a person: [list, shape, options, bone], the soft ones with their weights. Two people with the same options share them. */
const SHAPES=new Map()
function shapeOf(o){
 const key=JSON.stringify(o);if(SHAPES.has(key))return SHAPES.get(key)
 const all=[],bins=new Map(),add_=(name,g,opt,names)=>{const key=name+JSON.stringify(opt);if(!bins.has(key))bins.set(key,{name,opt,list:[]});if(!g.n)g=P3.facet(g);bins.get(key).list.push([unwrap(g),typeof names==='function'?names(g.p):shares(g.p,names||CLOTH)])}
 const B=bodies(o),fix=(list,g,opt,k)=>{if(k===BI.head)grown(g);all.push([list,{p:new Float32Array(g.p),n:g.n&&new Float32Array(g.n),i:new Uint16Array(g.i)},{scale:WEAVE[opt.mat]||1,...opt},k])}
 trousersOf(o,B,add_);topOf(o,B,add_);footParts(o,add_)
 if(o.top==='tee'||o.top==='polo'){const f=blend(both(j=>[bone(mid(j.S,j.E,.4),j.E,43,o.man?38:35),bone(j.E,mid(j.E,j.W,.28),o.man?38:35,o.man?39:35),bone(mid(j.E,j.W,.28),j.W,o.man?39:35,o.man?25.5:23)]),14);add_('arms',skin(p=>{const k=p[0]>0?0:1;return Math.max(f(p),UA*.5-B.alongU[k](p),B.alongF[k](p)-FA+4)},[-520,-80,40],[520,80,400],9.5),{color:o.skin,mat:'skin'},null)}
 // head: what turns with it stays as it is on the graphics card, only the neck is bent
 const hf=headForm(o),hm=grown(headMesh(hf)),wh=headShare(hm.p),stiff=[],soft=[],still=v=>wh.w[4*v]===1&&wh.bi[4*v]===BI.head;for(let k=0;k<hm.i.length;k+=3){const a=hm.i[k],b=hm.i[k+1],c=hm.i[k+2];(still(a)&&still(b)&&still(c)?stiff:soft).push(a,b,c)}
 const only=(g,i)=>{const m=new Map(),p=[],n=[];const I=i.map(v=>{let j=m.get(v);if(j===undefined){m.set(v,j=p.length/3);p.push(g.p[3*v],g.p[3*v+1],g.p[3*v+2]);n.push(g.n[3*v],g.n[3*v+1],g.n[3*v+2])}return j});return {p,n,i:I,big:true}}
 fix('face',only(hm,stiff),{color:o.skin,mat:'skin'},BI.head);add_('neck',only(hm,soft),{color:o.skin,mat:'skin'},headShare)
 features(o,hf,(list,g,opt)=>fix(list,g,opt,BI.head))
 const tones=c=>[shade(c,-.20),c,shade(c,.13)],hb=[[],[],[]],bb=[[],[],[]];hairOf(o,hf,(k,g)=>hb[k].push(g));tones(o.hair).forEach((c,k)=>hb[k].length&&fix('hairs',merge(hb[k]),{color:c,mat:'velvet',rough:.62},BI.head))
 if(o.beard){beardOf(o,hf,(k,g)=>bb[k].push(g));tones(o.beardColor||o.hair).forEach((c,k)=>bb[k].length&&fix('hairs',merge(bb[k]),{color:c,mat:'velvet',rough:.7},BI.head))}
 for(const closed of o.grips?[0,1]:[0])for(const k of [0,1]){const h=handMesh(k?1:-1,o,closed?.85:(o.curl??.22)),l=k+closed*2;fix(l,h.hand,{color:o.skin,mat:'skin'},BI['hand'+k]);fix(l,h.nails,{color:mixc(o.skin,o.nails||'#f0cfc4',o.nails?.9:.5),mat:'gloss',rough:.32},BI['hand'+k])}
 const S=new Float64Array(BONES.length)
 for(const {name,opt,list} of bins.values()){
  let n=0,m=0;for(const [u] of list){n+=u.p.length/3;m+=u.i.length}
  const g={name,p:new Float32Array(3*n),n:new Float32Array(3*n),uv:new Float32Array(2*n),i:n>65535?new Uint32Array(m):new Uint16Array(m),bi:new Uint8Array(4*n),w:new Float32Array(4*n),j:new Int8Array(n).fill(-1),a:new Float32Array(n)};let v=0,e=0
  for(const [u,s] of list){const c=u.p.length/3;g.p.set(u.p,3*v);g.n.set(u.n,3*v);g.uv.set(u.uv,2*v);for(let k=0;k<u.i.length;k++)g.i[e++]=u.i[k]+v
   for(let k=0;k<c;k++,v++){const f=4*u.from[k],t=4*v;for(let r=0;r<4&&s.w[f+r];r++){g.bi[t+r]=s.bi[f+r];S[g.bi[t+r]]=g.w[t+r]=s.w[f+r]}
    if(g.w[t+1])for(let r=0;r<JOINT.length;r++){const [p,q,R]=JOINT[r],x=4*S[p]*S[q]*R;if(x>g.a[v]){g.a[v]=x;g.j[v]=r}}
    for(let r=0;r<4;r++)S[g.bi[t+r]]=0}}
  all.push(['parts',g,{scale:WEAVE[opt.mat]||1,...opt,dynamic:true}])
 }
 SHAPES.set(key,all);return all
}
function make(given={}){
 const top=given.top||'sweater',o={skin:'#d3a183',shirt:'#8c9db0',trousers:'#4f5562',socks:'#7a4b40',hair:'#d9d6cf',top,...LOOKS[top],...given};if(!o.brow)o.brow=mixc(o.hair,'#3a2c24',.35)
 const parts=[],rigid=[],api={J:null,T:null,caps:[],parts,options:o,hands:[],eyes:[],lids:[],face:[],hairs:[]}
 api.build=()=>{
  for(const [list,g,opt,k] of shapeOf(o)){                  // every figure has its own copy of what moves, the shapes themselves are shared
   const obj=P3.put(g,opt);if(list!=='parts'){obj.name='figure';(typeof list==='string'?api[list]:api.hands[list]=api.hands[list]||[]).push(obj);rigid.push([obj,k]);continue}
   obj.name=g.name;const n=g.p.length/3;parts.push({obj,name:g.name,p0:g.p,n0:g.n,p:new Float32Array(3*n),n:new Float32Array(3*n),i:g.i,bi:g.bi,w:g.w,j:g.j,a:g.a,count:n})}
  return api
 }
 const flat=new Float32Array(12*BONES.length)
 api.pose=P=>{
  const {T,J}=solvePose(P);api.T=T;api.J=J;api.P=P;api.caps=CAPS(J)
  if(!parts.length)return api
  T.forEach(({R,o:t},k)=>{flat.set(R,12*k);flat.set(t,12*k+9)})
  const d=(a,b)=>norm(sub(J[b],J[a])),Z=T[BI.pelvis].R.slice(6,9).map(v=>-v),pairs=[[d('shoulder0','elbow0'),d('elbow0','wrist0')],[d('shoulder1','elbow1'),d('elbow1','wrist1')],[d('hip0','knee0'),d('knee0','ankle0')],[d('hip1','knee1'),d('knee1','ankle1')],[Z,d('hip0','knee0')],[Z,d('hip1','knee1')]]
  const bend=pairs.map(([a,b])=>({c:1-Math.sqrt(Math.max(0,(1+dot(a,b))/2)),o:norm(add(sub(a,b),[1e-6,0,0]))}))        // a bent joint would get thin on its outer side: fill it up again
  for(const q of parts){const {p0,n0,p,n,bi,w,j,a}=q
   for(let v=0,i=0,m=0;v<q.count;v++,i+=3,m+=4){let x=0,y=0,z=0,e=0,f=0,g=0;const px=p0[i],py=p0[i+1],pz=p0[i+2],nx=n0[i],ny=n0[i+1],nz=n0[i+2]
    for(let k=0;k<4;k++){const s=w[m+k];if(!s)break;const b=12*bi[m+k];x+=s*(flat[b]*px+flat[b+3]*py+flat[b+6]*pz+flat[b+9]);y+=s*(flat[b+1]*px+flat[b+4]*py+flat[b+7]*pz+flat[b+10]);z+=s*(flat[b+2]*px+flat[b+5]*py+flat[b+8]*pz+flat[b+11]);e+=s*(flat[b]*nx+flat[b+3]*ny+flat[b+6]*nz);f+=s*(flat[b+1]*nx+flat[b+4]*ny+flat[b+7]*nz);g+=s*(flat[b+2]*nx+flat[b+5]*ny+flat[b+8]*nz)}
    const l=Math.sqrt(e*e+f*f+g*g)||1;e/=l;f/=l;g/=l
    if(j[v]>=0){const B=bend[j[v]];if(B.c>.004){const s=e*B.o[0]+f*B.o[1]+g*B.o[2];if(s>0){const h=a[v]*B.c*s;x+=e*h;y+=f*h;z+=g*h}}}
    p[i]=x;p[i+1]=y;p[i+2]=z;n[i]=e;n[i+1]=f;n[i+2]=g}
   if(api.fit)api.fit(q);P3.refresh(q.obj.mesh,{p,n})}
  const M=T.map(t=>[...t.R.slice(0,3),0,...t.R.slice(3,6),0,...t.R.slice(6,9),0,...t.o,1]);for(const r of rigid)r[2]=M[r[1]];api.place(api.frame)
  api.on!==undefined?api.show(api.on,api.shod):api.show(true);return api
 }
 /** Put the whole figure, as posed, into another frame (a matrix), without bending it anew. */
 api.place=F=>{api.frame=F;for(const r of rigid)r[0].model=F?mul(F,r[2]):r[2];if(F)for(const q of parts)q.obj.model=F}
 /** How far a point is from the person (negative: inside). skip: names of bones to leave out. */
 api.dist=(p,skip)=>{let d=1e9;for(const [a,b,ra,rb,n] of api.caps){if(skip&&skip.includes(n))continue;const [e,t]=seg(p,a,b),v=e-ra-(rb-ra)*t;if(v<d)d=v}return d}
 /** Show or hide. shod: with or without the shoes (left out: with them, if it has any). */
 api.show=(v,shod=true)=>{api.on=v;api.shod=shod;const s=!!(api.P&&api.P.asleep),g=api.P&&api.P.grip||[0,0];for(const q of parts)q.obj.visible=v&&(q.name==='shoes'||q.name==='soles'?!!shod:true);for(const l of [api.face,api.hairs])for(const b of l)b.visible=v;for(const b of api.eyes)b.visible=v&&!s;for(const b of api.lids)b.visible=v&&s
  api.hands.forEach((l,k)=>{const want=api.hands.length>2&&g[k%2]>.5?1:0;for(const b of l)b.visible=v&&(k>>1)===want})}
 /** Every scene object of the figure. */
 api.objects=()=>[...parts.map(q=>q.obj),...rigid.map(r=>r[0])]
 return api
}
const TONES={porcelain:'#efc9b0',fair:'#e3b394',sand:'#d3a183',olive:'#bf8c66',tan:'#a9734f',brown:'#84543a',deep:'#5f3b2a'}
return {make,lerp,solvePose,CAPS,UA,FA,HN,BI,skin,bone,blend,TONES,shade,mixc,sheet,band}
})()
if(typeof module!=='undefined')module.exports={FIGURE}
