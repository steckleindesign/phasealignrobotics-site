'use strict'
// Wiping up a trail of muddy paw prints: the hall, the dog's walk, the mud, two pads and the routine. Loaded after play3d.js.
// x: from the garden door (west) into the house, y north, z up; mm, seconds, grams. The mud is a thin film on a 3 mm grid that dries, softens
// when it is wet again, comes off on a pad and smears when the pad is full. The robot goes through the same kinematics as the other pages:
// the gait places the feet, the arms are solved from where the pad must be, and every pose is kept inside the design's joint limits.
const PAWS=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,refresh,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
let seed=(Math.random()*2**31)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)],cs=a=>[Math.cos(a*D),Math.sin(a*D)]
const st={spent:{},busy:false,what:'Waiting',said:'',stage:-1,time:0,forced:0,joints:0,hits:{},log:[],n:0,ended:false,sits:0,strokes:0,swaps:0,steps:0,blots:0,choice:'random',clock:0},look={}
// ---- getting about: a map of how much room there is round every spot, and a search over place and heading with the robot's outline
const rectGap=(o,x,y)=>{const q=toBody([...o.c,o.a],[x,y]),u=Math.abs(q[0])-o.h[0],v=Math.abs(q[1])-o.h[1];return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
const boxGap=(b,x,y)=>{const u=Math.max(b[0]-x,x-b[2]),v=Math.max(b[1]-y,y-b[3]);return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
const HULL=(()=>{                                          // the robot's outline from above: legs stepping and sitting, body, drawer
 const pts=[[98,-40],[98,40],[-69,-76],[-69,76]];for(const h of [34,.3])legs.forEach((_,i)=>{for(const dx of h>1?[-12,0,12]:[0]){const n=home(i),q=place(i,[n[0]+dx,n[1],-h]);if(q)for(const b of boxes(i,q))for(const s of [-1,1])for(const t of [-1,1])for(const r of [-1,1])pts.push([0,1].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k]))}})
 pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const half=l=>{const o=[];for(const p of l){while(o.length>1&&(o[o.length-1][0]-o[o.length-2][0])*(p[1]-o[o.length-2][1])-(o[o.length-1][1]-o[o.length-2][1])*(p[0]-o[o.length-2][0])<=0)o.pop();o.push(p)}o.pop();return o}
 const h=[...half(pts),...half(pts.slice().reverse())],out=[];for(let x=-150;x<=180;x+=34)for(let y=-150;y<=150;y+=34)if(h.every((p,n)=>{const q=h[(n+1)%h.length];return (q[0]-p[0])*(y-p[1])-(q[1]-p[1])*(x-p[0])>0}))out.push([x,y]);h.forEach((p,n)=>{const q=h[(n+1)%h.length],m=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/30);for(let k=0;k<m;k++)out.push([p[0]+(q[0]-p[0])*k/m,p[1]+(q[1]-p[1])*k/m])});return out
})()
/** area: [x0,y0,x1,y1]. still(): list of boxes [x0,y0,x1,y1] and circles [x,y,r] that do not move. people(): figures. extra(x,y): room to things that do. */
function makeNav({area:[X0,Y0,X1,Y1],still,people,keep=60,spots=()=>[],carried=()=>null}){
 const G=45,NX=Math.floor((X1-X0)/G)+1,NY=Math.floor((Y1-Y0)/G)+1,NA=16,g=22.5,nx=Math.ceil((X1-X0)/g)+1,ny=Math.ceil((Y1-Y0)/g)+1,fixed=new Float32Array(nx*ny),free=new Float32Array(nx*ny),N={moved:false}
 /** Call when furniture or people have moved. */
 N.build=()=>{
  const S=still(),B=S.filter(s=>s.length===4),C=S.filter(s=>s.length===3),O=S.filter(s=>s.h)       // O: boxes turned by an angle, {c,a,h}
  for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const x=X0+i*g,y=Y0+j*g;let d=Math.min(x-X0,X1-x,y-Y0,Y1-y);for(const b of B)d=Math.min(d,boxGap(b,x,y)-14);for(const c of C)d=Math.min(d,Math.hypot(x-c[0],y-c[1])-c[2]-14);for(const o of O)d=Math.min(d,rectGap(o,x,y)-14);fixed[j*nx+i]=d}
  for(const P of people())for(const [a,b,ra,rb] of P.caps){   // only spots near a part of the body; heights up to where the robot's back is
   const R=Math.max(ra,rb),m=R+keep+150,i0=Math.max(0,Math.floor((Math.min(a[0],b[0])-m-X0)/g)),i1=Math.min(nx-1,Math.ceil((Math.max(a[0],b[0])+m-X0)/g)),j0=Math.max(0,Math.floor((Math.min(a[1],b[1])-m-Y0)/g)),j1=Math.min(ny-1,Math.ceil((Math.max(a[1],b[1])+m-Y0)/g)),dx=b[0]-a[0],dy=b[1]-a[1],dz=b[2]-a[2],ll=dx*dx+dy*dy+dz*dz||1
   for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const x=X0+i*g-a[0],y=Y0+j*g-a[1];let d=1e9;for(let z=15;z<=130;z+=38){const e=z-a[2];let t=(x*dx+y*dy+e*dz)/ll;t=t<0?0:t>1?1:t;d=Math.min(d,Math.hypot(x-dx*t,y-dy*t,e-dz*t)-ra-(rb-ra)*t)}const k=j*nx+i;if(d-keep<fixed[k])fixed[k]=d-keep}
  }
  N.survey()
 }
 N.survey=()=>{free.set(fixed);for(const [x,y,r] of spots()){const n=Math.ceil((r+130)/g),a=Math.round((x-X0)/g),b=Math.round((y-Y0)/g);for(let j=Math.max(0,b-n);j<=Math.min(ny-1,b+n);j++)for(let i=Math.max(0,a-n);i<=Math.min(nx-1,a+n);i++){const k=j*nx+i,d=Math.hypot(X0+i*g-x,Y0+j*g-y)-r;if(d<free[k])free[k]=d}}}
 const room=N.room=(x,y)=>{const u=(x-X0)/g,v=(y-Y0)/g;if(u<0||v<0||u>=nx-1||v>=ny-1)return -99;const i=Math.floor(u),j=Math.floor(v),a=u-i,b=v-j,F=free,k=j*nx+i;return (F[k]*(1-a)+F[k+1]*a)*(1-b)+(F[k+nx]*(1-a)+F[k+nx+1]*a)*b}
 // for the search: the outline at each heading as steps on the same map
 const turned_=Array.from({length:NA},(_,a)=>{const c=Math.cos(a*2*Math.PI/NA),s=Math.sin(a*2*Math.PI/NA),o=new Map();for(const [x,y] of [...HULL,...(carried()||[])]){const u=Math.round((c*x-s*y)/g),v=Math.round((s*x+c*y)/g);o.set(u+','+v,[u,v])}return [...o.values()]})
 const fitNode=n=>{const a=n%NA,k=(n-a)/NA,i=2*(k%NX),j=2*Math.floor(k/NX);for(const [u,v] of turned_[a]){const x=i+u,y=j+v;if(x<0||y<0||x>=nx||y>=ny||free[y*nx+x]<0)return false}return true}
 const fits=N.fits=(p,more=0)=>{if(room(p[0],p[1])<20)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),e=carried();for(const [x,y] of HULL)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more)return false;if(e)for(const [x,y] of e)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more-9)return false;return true}
 const nodeOf=(i,j,a)=>(j*NX+i)*NA+a,poseOf=n=>{const a=n%NA,k=(n-a)/NA;return [X0+k%NX*G,Y0+Math.floor(k/NX)*G,P3.wrap(a*360/NA)]}
 N.flood=function*(from){
  const M=NX*NY*NA,cost=new Float32Array(M).fill(1e9),prev=new Int32Array(M).fill(-1),ok=new Int8Array(M),fit=n=>{if(!ok[n])ok[n]=fitNode(n)?1:-1;return ok[n]>0}
  const i0=Math.round((from[0]-X0)/G),j0=Math.round((from[1]-Y0)/G),a0=Math.round(from[2]*NA/360);let s=-1,best=1e9
  for(let di=-4;di<=4;di++)for(let dj=-4;dj<=4;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA),q=poseOf(n),d=Math.hypot(q[0]-from[0],q[1]-from[1])+Math.abs(P3.wrap(q[2]-from[2]));if(d<best&&fit(n)){best=d;s=n}}
  if(s<0)return {cost,prev}
  const line=[[s]];cost[s]=0;let count=0
  for(let c=0;c<line.length;c++)if(line[c])for(const n of line[c]){
   if(cost[n]!==c)continue;if(++count%2500===0)yield
   const a=n%NA,k=(n-a)/NA,i=k%NX,j=(k-i)/NX,go=(m,w)=>{const t=c+Math.round(w);if(t<cost[m]&&fit(m)){cost[m]=t;prev[m]=n;(line[t]||(line[t]=[])).push(m)}}
   go(nodeOf(i,j,(a+1)%NA),24);go(nodeOf(i,j,(a+NA-1)%NA),24)
   for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj||i+di<0||j+dj<0||i+di>=NX||j+dj>=NY)continue;const off=Math.abs(P3.wrap(Math.atan2(dj,di)/D-a*360/NA));go(nodeOf(i+di,j+dj,a),G*Math.hypot(di,dj)*(1+.6*off/180))}
  }
  return {cost,prev}
 }
 /** The reachable node nearest to a pose, close enough to step from it straight into the pose. */
 N.nodeBy=(F,p)=>{
  const i0=Math.round((p[0]-X0)/G),j0=Math.round((p[1]-Y0)/G),a0=Math.round(p[2]*NA/360);let best=null
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA);if(F.cost[n]>1e8)continue;const q=poseOf(n),c=F.cost[n]+2*Math.hypot(q[0]-p[0],q[1]-p[1])+2*Math.abs(P3.wrap(q[2]-p[2]));if(!best||c<best.c)best={n,c}}
  return best
 }
 N.wayTo=(F,n,last)=>{
  const all=[];for(let k=n;k>=0;k=F.prev[k])all.unshift(poseOf(k));if(last)all.push(last)
  const ok=(a,b)=>{const da=P3.wrap(b[2]-a[2]);if(Math.abs(da)>50)return false;const m=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/16)+3;for(let k=0;k<=m;k++)for(const t of [k/m,Math.min(1,k/m*2)])if(!fits([a[0]+(b[0]-a[0])*k/m,a[1]+(b[1]-a[1])*k/m,a[2]+da*t],2))return false;return true}
  const out=[];let k=0;while(k<all.length-1){let j=Math.min(all.length-1,k+45);while(j>k+1&&!ok(all[k],all[j]))j--;out.push(all[j]);k=j}return out
 }
 N.along=function*(way,top=115){
  yield* standUp(UP)
  for(let k=0;k<way.length;k++){const last=k===way.length-1;let n=0;while(!P3.drive(way[k],last?Math.min(75,top):top,last?4:12,last?1.5:7)){if(N.moved){sim.order=[0,0,0];while(!P3.still())yield;return false}if(++n>240*45)break;yield}}
  while(!P3.still())yield;return true
 }
 /** Walk to a pose. False if there is no way. */
 N.goTo=function*(p,top){for(let n=0;n<6;n++){N.moved=false;N.survey();const F=yield* N.flood(sim.pose),e=N.nodeBy(F,p);if(!e)return false;if(yield* N.along(N.wayTo(F,e.n,p),top))return true}return false}
 return N
}
/** A short walk into a pose. What counts as there grows slowly, so that it never dithers for the last millimetre. */
function* stepTo(p,top,close,angle){for(let n=0;!P3.drive(p,top,close*(1+n/1200),angle*(1+n/1200));n++)yield;while(!P3.still())yield}
function* sitDown(){set.height=.3;set.stance=20;sim.order=[0,0,0];while(Math.abs(sim.h-.3)>.05||!P3.still())yield;yield* P3.wait(.15)}
const UP=34
function* standUp(h=UP){if(set.height===h&&Math.abs(sim.h-h)<.1)return;set.height=h;set.stance=0;while(Math.abs(sim.h-h)>.05)yield;yield* P3.wait(.12)}
const sitting=()=>set.height<5
const hyp=Math.hypot,bell=()=>(rnd()+rnd()+rnd()+rnd()-2)*1.73,ringPts=(c,r,n)=>Array.from({length:n},(_,k)=>[c[0]+r*Math.cos(k/n*6.2832),c[1]+r*Math.sin(k/n*6.2832)])
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}
// ================= the hall =================
const AREA=[-1490,-790,1850,690],BENCH=[-1000,430,-330,680],TABLE=[760,430,1400,680],POT=[1650,560,110]
const rug={on:true,x0:-200,y0:-300,x1:760,y1:300,z:8},tableLegs=[[790,460],[1370,460],[790,650],[1370,650]]
const onRug=(x,y,m=0)=>rug.on&&x>rug.x0-m&&x<rug.x1+m&&y>rug.y0-m&&y<rug.y1+m
bot.ground=(x,y)=>onRug(x,y)?rug.z:0
const HIP=[C.HX,C.HY],KS=[1560,-430,-90],KPRE=[1560,-270,-90],spot=(a,r)=>{const p=[HIP[0]+r*Math.cos(a*D),HIP[1]+r*Math.sin(a*D)];return {a,r,p,w:toWorld(KS,p)}}
const KIT={used:spot(3,121),freshA:spot(-34,121),freshB:spot(40,121)},kitItems=Object.values(KIT).map(s=>[...s.w,38])
const still_=()=>[BENCH,...tableLegs.map(([x,y])=>[x-22,y-22,x+22,y+22]),POT,...kitItems]
let spots=[]
const nav=makeNav({area:AREA,people:()=>[],still:still_,spots:()=>nav.wade?[]:spots}),navS=makeNav({area:AREA,people:()=>[],still:still_})
const flatGap=(x,y)=>{let d=Math.min(690-y,x+1490,boxGap(BENCH,x,y),hyp(x-POT[0],y-POT[1])-POT[2]);for(const l of tableLegs)d=Math.min(d,boxGap([l[0]-22,l[1]-22,l[0]+22,l[1]+22],x,y));return d}

// ================= the mud =================
// mud: how thick (mm); dry: 0 wet to 1 dried on; wat: a film of water from the damp pad (mm)
const CELL=3,GX0=-1500,GY0=-800,NI=1120,NJ=500,NC=NI*NJ,mud=new Float32Array(NC),dry=new Float32Array(NC),wat=new Float32Array(NC),mine=new Uint8Array(NC),seam=new Uint8Array(NC),SEEN=.004,RHO=.0015    // g per mm3
let cells=[],prints=[],paintAll=true;const hurt={i0:NI,i1:-1,j0:NJ,j1:-1},soil=(i,j)=>{if(i<hurt.i0)hurt.i0=i;if(i>hurt.i1)hurt.i1=i;if(j<hurt.j0)hurt.j0=j;if(j>hurt.j1)hurt.j1=j}
const cellAt=(x,y)=>{const i=Math.floor((x-GX0)/CELL),j=Math.floor((y-GY0)/CELL);return i<0||j<0||i>=NI||j>=NJ?-1:j*NI+i}
const note_=k=>{if(!mine[k]){mine[k]=1;cells.push(k)}}
// a paw from above, pointing along x: the big pad, four toes, two claws. [x, y, half length, half width, turn]
const PAW=[[-11,0,15,18,0],[-17,-9,9,8,0],[-17,9,9,8,0],[15,-8.5,10.5,6.6,-6],[15,8.5,10.5,6.6,6],[3,-22,10,6.2,-20],[3,22,10,6.2,20],[29.5,-8,2.6,1.6,0],[29.5,8,2.6,1.6,0]]
const nz=(x,y)=>{const f=(a,b)=>{const s=Math.sin(a*127.1+b*311.7)*43758.5;return s-Math.floor(s)},i=Math.floor(x),j=Math.floor(y),u=x-i,v=y-j,s=u*u*(3-2*u),t=v*v*(3-2*v);return (f(i,j)*(1-s)+f(i+1,j)*s)*(1-t)+(f(i,j+1)*(1-s)+f(i+1,j+1)*s)*t}
/** One paw comes down. load: how thick the mud is on it; slide: how far it slips as it does. */
function stamp(x,y,a,size,load,slide=0){
 const c=cs(a),P={x,y,a,cells:[],m0:0},R=52*size+slide,j0=nz(x,y)*40;for(let u=x-R;u<=x+R;u+=CELL)for(let v=y-R;v<=y+R;v+=CELL){
  const dx=u-x,dy=v-y,X=(c[0]*dx+c[1]*dy)/size,Y=(-c[1]*dx+c[0]*dy)/size;let f=0,near=[9,9,9,9,9]
  for(const [px,py,l,w,t] of PAW){const e=cs(t),n=slide?3:1;for(let s=0;s<n;s++){const qx=X-px+s*slide/2/size,qy=Y-py,r=Math.hypot((e[0]*qx+e[1]*qy)/l,(-e[1]*qx+e[0]*qy)/w);if(r<1.12){const h=(r<.8?.75:r<1?1.15:.4)*(s?.55:1);if(h>f)f=h}}}
  if(!f)continue;const k=cellAt(u,v);if(k<0)continue
  // the bare lines between the big pad and the toes: only for the picture
  if(!slide){PAW.forEach(([px,py,l,w,t],q)=>{if(q>6)return;const e=cs(t),r=Math.hypot((e[0]*(X-px)+e[1]*(Y-py))/l,(-e[1]*(X-px)+e[0]*(Y-py))/w),g=q<3?0:q-2;if(r<near[g])near[g]=r});near.sort((a,b)=>a-b);seam[k]=near[1]<1.75&&near[1]-near[0]<.58?1:0}
  const n=nz(u*.11+j0,v*.11),h=load*f*(.45+1.1*n)*(n>.5-load*4?1:.25);if(h<SEEN*.5)continue
  mud[k]+=h;dry[k]=0;note_(k);P.cells.push(k);P.m0+=h}
 if(P.cells.length>12){P.cells=[...new Set(P.cells)];prints.push(P)}
}
function drop(x,y,r,h){for(let u=-r;u<=r;u+=CELL)for(let v=-r;v<=r;v+=CELL)if(u*u+v*v<=r*r){const k=cellAt(x+u,y+v);if(k>=0){mud[k]+=h;dry[k]=0;note_(k)}}}
/** The dog comes in from the garden: a walk along a wandering path, one paw after the other, each a little cleaner than the last time. */
const dog={path:[],size:1,shake:null}
function walkIn(){
 dog.size=between(.85,1.2);const y0=between(-260,260),turn=rug.on?[(rug.x0+rug.x1)/2+between(-330,330),between(-230,250)]:[between(0,500),between(-400,200)]
 const K=[[-1650,y0],[-1430,y0+between(-40,40)],[between(-1000,-700),between(-380,250)],turn,[between(1000,1250),between(-60,240)],[2100,between(60,320)]],P=[],n=26
 const G=i=>K[clamp(i,0,K.length-1)];for(let i=0;i<K.length-1;i++)for(let s=0;s<n;s++){const t=s/n,[a,b,c,d]=[G(i-1),G(i),G(i+1),G(i+2)];P.push([0,1].map(q=>.5*(2*b[q]+(c[q]-a[q])*t+(2*a[q]-5*b[q]+4*c[q]-d[q])*t*t+(3*b[q]-a[q]-3*c[q]+d[q])*t*t*t)))}
 const S=[0];for(let k=1;k<P.length;k++)S.push(S[k-1]+hyp(P[k][0]-P[k-1][0],P[k][1]-P[k-1][1]));const at_=s=>{let k=1;while(k<S.length-1&&S[k]<s)k++;const u=clamp((s-S[k-1])/(S[k]-S[k-1]),0,1),a=P[k-1],b=P[k];return [a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u,Math.atan2(b[1]-a[1],b[0]-a[0])/D]}
 dog.path=P;const stride=between(560,690)*Math.sqrt(dog.size),L=S[S.length-1],wide=between(46,64)*dog.size,fade=between(3.4,5.4),load0=between(.085,.125),paws=[[0,1,0],[0,-1,.5],[1,1,-.04],[1,-1,.46]].map(([h,s,o])=>({h,s,o:o*stride,n:0,m:load0*between(.75,1.2)*(h?.8:1)}))
 // a dog often stops to shake itself: drops all round, and it stands still for a moment
 dog.shake=chance(.45)?between(500,1500):null
 for(let q=0;q*stride<L;q++)for(const p of paws){
  const s=q*stride+p.o;if(s<150||s>L)continue;const [x,y,a]=at_(s),c=cs(a+90),m=p.m*Math.exp(-p.n++/fade);if(m<.0045)continue
  const X=x+c[0]*p.s*wide+bell()*6,Y=y+c[1]*p.s*wide+bell()*6;stamp(X,Y,a+p.s*-5+bell()*5,dog.size*(p.h?.88:1),m,chance(.09)?between(18,45):0)}
 if(dog.shake){const [x,y]=at_(dog.shake),n=60+Math.floor(rnd()*70);for(let k=0;k<n;k++){const a=rnd()*6.28,d=70+Math.abs(bell())*230;drop(x+Math.cos(a)*d,y+Math.sin(a)*d*.8,rnd()<.2?between(3,5.5):between(1,3),between(.015,.06))}}
}
const TAU=h=>200+h*15000                                   // seconds until a film of this thickness has mostly dried: assumed
function age(s){for(const k of cells){dry[k]=1-(1-dry[k])*Math.exp(-s/TAU(mud[k]))}}
let slow=0
function mudStep(dt){
 if((slow+=dt)<.25)return;const t=slow;slow=0;let show=false
 for(const k of cells){
  if(wat[k]>0){if(mud[k]>0)dry[k]=Math.max(0,dry[k]-t*Math.min(1,wat[k]/.008)/16);wat[k]=Math.max(0,wat[k]-t*.00011);const i=k%NI;soil(i,(k-i)/NI);show=true}
  else if(mud[k]>0&&dry[k]<1)dry[k]+=(1-dry[k])*t/TAU(mud[k])
 }
 if((st.repaint=(st.repaint||0)+t)>4){st.repaint=0;paintAll=true}
}
// ---- pads
const PADW=31,PADR=22,CAPG=1.5,FULL=1.05,FRESH=8           // half sizes of a pad (mm); grams of mud it can hold; at how many it is changed; clean pads in the box. Assumed.
const pads={on:{g:0,w:3},fresh:FRESH,used:[],n:1,dryer:{g:0,w:0}}
const head={on:false,x:0,y:0,z:99,a:0,vx:0,vy:0,leg:0};let headWas=null
/** What the pad does to the film under it while it slides (damp pad on the left claw, dry pad on the right one). */
function padWork(ds,press){
 const P=head.leg?pads.dryer:pads.on;if(!P)return
 const c=cs(head.a),r=40,i0=Math.floor((head.x-r-GX0)/CELL),i1=Math.floor((head.x+r-GX0)/CELL),j0=Math.floor((head.y-r-GY0)/CELL),j1=Math.floor((head.y+r-GY0)/CELL),f=Math.min(1,P.g/CAPG),A=CELL*CELL,leave=.0009+.0052*Math.pow(f,1.6),k0=1-Math.exp(-ds/24);let got=0,wet=0,any=false
 for(let j=Math.max(0,j0);j<=Math.min(NJ-1,j1);j++)for(let i=Math.max(0,i0);i<=Math.min(NI-1,i1);i++){
  const x=GX0+(i+.5)*CELL-head.x,y=GY0+(j+.5)*CELL-head.y,u=c[0]*x+c[1]*y,v=-c[1]*x+c[0]*y;if(Math.abs(u)>PADR||Math.abs(v)>PADW)continue
  const k=j*NI+i,h=mud[k],w=wat[k],cloth=onRug(GX0+(i+.5)*CELL,GY0+(j+.5)*CELL)
  if(cloth!==(bot.z>4))continue
  if(cloth){if(press&&h>0){const q=h*.42*(1-dry[k]);mud[k]-=q;got+=q;any=true}continue}
  if(ds<=0)continue
  if(head.leg===0){                                       // damp: takes wet mud, only scratches at dried mud, leaves water and, when it is dirty, a smear
   const film=.013*Math.min(1,P.w/1.5);if(w<film){const q=(film-w)*k0;wat[k]+=q;wet-=q;note_(k)}
   if(h>leave){const q=(h-leave)*k0*(.02+.98*Math.pow(1-dry[k],1.4))*(1-.7*f);mud[k]-=q;got+=q}else if(leave-h>.0004&&P.g>.02){const q=(leave-h)*k0*.35;mud[k]+=q;got-=q;note_(k)}
  }else{if(w>0){const q=w*k0*.92;wat[k]-=q;wet+=q}if(h>0){const q=h*k0*.55*(1-dry[k]*.9);mud[k]-=q;got+=q}}
  any=true}
 if(any){P.g=Math.max(0,P.g+got*A*RHO);P.w=Math.max(0,P.w+wet*A/1000);soil(Math.max(0,i0),Math.max(0,j0));soil(Math.min(NI-1,i1),Math.min(NJ-1,j1))}
}

// ================= the arms. Both wipers have a handle that a claw grips along its length and a head 5 cm lower. =================
const P_=[78,0,-50],HOLD=10,CRADLE=[10,112,-72,HOLD],OPENED=[10,112,-72,30],LIFTED=[10,103,-63,HOLD]
const tool={claw:-1}                                       // which claw has its wiper out of the cradle: 0 left (damp), 1 right (dry), -1 none
const SG=i=>i?-1:1
/** Joint angles that put the wiper's head at a point of the robot's frame, z above the floor. */
function toolQ(i,x,y,z,claw=HOLD){
 let best=null;for(const bend of [-1,1]){const q=solve(i,[x,y,z-sim.h],P_,bend,claw);if(!q||!allowed(i,q))continue;const p=q[1]-q[2];if(p<-90||p>38)continue;if(!best||Math.abs(p+20)<Math.abs(best[1]-best[2]+20))best=q}
 return best
}
const shinNow=i=>mul(P3.robotBase(),frames(i,sim.q[i])[2])
function headStep(dt){
 if(tool.claw<0){head.on=false;headWas=null;return}
 const m=shinNow(tool.claw),p=at(m,P_);head.leg=tool.claw;head.vx=headWas?(p[0]-headWas[0])/dt:0;head.vy=headWas?(p[1]-headWas[1])/dt:0;const z=p[2]-bot.z,down=z<3.2,was=head.z<3.2&&head.on
 headWas=p;head.x=p[0];head.y=p[1];head.z=z;head.a=Math.atan2(m[1],m[0])/D;head.on=true
 if(down)padWork(was?hyp(head.vx,head.vy)*dt:0,!was)
}
function* glide(i,way,speed){let a=sim.arm.q.slice(),pa=null;for(const [q,p] of way){const T=Math.max(TICK,(pa?hyp(p[0]-pa[0],p[1]-pa[1],p[2]-pa[2]):8)/speed,...[0,1,2].map(j=>Math.abs(q[j]-a[j])/480));for(let t=TICK;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,q,t/T)};yield}sim.arm={...sim.arm,q:q.slice()};yield;a=q;pa=p}}
function hover_(i,p,z){for(let r=0;r<=60;r+=6)for(let a=0;a<360;a+=(r?30:360)){const q=[p[0]+r*Math.cos(a*D),p[1]+r*Math.sin(a*D),z];if(toolQ(i,...q))return q}return null}
function* takeArm(i){sim.arm={leg:i,q:sim.q[i].slice(),from:sim.q[i].slice()};yield}
const clear_=(i,a,b)=>{const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/3)||1;for(let k=0;k<=n;k++)if(!allowed(i,mix(a,b,k/n)))return false;return true}
/** Arm poses to pass through from a to b without parts of the robot touching: the engine's own list first, then a small search. */
function wayFor(i,a,b){
 const w=P3.armPath(i,a,b);if(w)return w
 const V=[a,b];for(const h of [a[0],b[0],20,45])for(const [k,n] of [[60,0],[80,-20],[100,-60],[30,40],[60,40],[0,60],[-10,60],[0,30]])if(allowed(i,[h,k,n,a[3]]))V.push([h,k,n,a[3]])
 const from=V.map(()=>-1),line=[0];from[0]=0;for(let n=0;n<line.length;n++){const u=line[n];if(u===1)break;for(let v=1;v<V.length;v++)if(from[v]<0&&clear_(i,V[u],V[v])){from[v]=u;line.push(v)}}
 if(from[1]<0){st.forced++;st.log.push(['arm',st.what,i,a.map(Math.round),b.map(Math.round)]);return [b]}const o=[];for(let v=1;v!==0;v=from[v])o.unshift(V[v]);return o
}
function* via(q,rate=190){for(const s of wayFor(sim.arm.leg,sim.arm.q,q))yield* P3.arm(s,rate)}
function* legBack(){if(!sim.arm)return;yield* via(sim.arm.from);sim.arm=null}
function* fromCradle(i){yield* takeArm(i);yield* via(OPENED,210);yield* P3.arm(CRADLE,130);tool.claw=i;yield* P3.arm(LIFTED,130)}
function* toCradle(){yield* via(LIFTED,210);yield* P3.arm(CRADLE,130);tool.claw=-1;yield* P3.arm(OPENED,130);yield* legBack()}
let onSeat=null
function* sitDown_(){yield* sitDown();onSeat=bodyPose()}
function* getUp(){onSeat=null;yield* standUp(UP)}

// ================= planning =================
// the mud in squares of 9 mm: [x, y, worth, thickness, dryness, on the rug]
const BS=9,MX=374,MY=167,bin=new Float32Array(MX*MY),fail=new Float32Array(MX*MY);let list=[]
function survey(){
 bin.fill(0);const m=new Map();for(const k of cells){if(mud[k]<SEEN)continue;const i=k%NI,j=(k-i)/NI,b=Math.floor(j/3)*MX+Math.floor(i/3);bin[b]++;let o=m.get(b);if(!o)m.set(b,o=[0,0,0]);o[0]++;o[1]+=mud[k];o[2]+=dry[k]}
 list=[];for(const [b,[n,h,d]] of m){const i=b%MX,x=GX0+(i+.5)*BS,y=GY0+((b-i)/MX+.5)*BS;list.push([x,y,(n/9)*Math.min(1,.35+h/n*20)/(1+fail[b]),h/n,d/n,onRug(x,y),b])}
 const c=new Map();for(const q of list){if(q[2]*(1+fail[q[6]])<.12)continue;const k=Math.round(q[0]/32)+','+Math.round(q[1]/32);if(!c.has(k))c.set(k,[Math.round(q[0]/32)*32,Math.round(q[1]/32)*32,20])}spots=[...c.values()]
}
const floorList=()=>list.filter(q=>!q[5]),rugList=()=>list.filter(q=>q[5])
const muddy=(x,y,r)=>{const i0=Math.floor((x-r-GX0)/BS),i1=Math.floor((x+r-GX0)/BS),j0=Math.floor((y-r-GY0)/BS),j1=Math.floor((y+r-GY0)/BS);for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++)if(i>=0&&j>=0&&i<MX&&j<MY&&bin[j*MX+i]>2)return true;return false}
const SITFEET=[[139,98],[139,-98],[-127,112],[-127,-112]],HOMES=[0,1,2,3].map(i=>home(i))
// the floor in front of the sitting robot that BOTH pads can reach, in 6 mm squares: worked out once
const ZX=118,ZY=-60,ZN=18,ZM=20,zone=new Uint8Array(ZN*ZM)
{const h=sim.h;sim.h=.3;for(let i=0;i<ZN;i++)for(let j=0;j<ZM;j++){const x=ZX+(i+.5)*6,y=ZY+(j+.5)*6;zone[i*ZM+j]=(toolQ(0,x,y,1.5)?1:0)+(toolQ(1,x,y,1.5)?2:0)}sim.h=h}
const zoneAt=(x,y)=>{const i=Math.floor((x-ZX)/6),j=Math.floor((y-ZY)/6);return i>=0&&j>=0&&i<ZN&&j<ZM?zone[i*ZM+j]:0}
const levelOf=p=>{let n=0;for(const [x,y] of HULL){const w=toWorld(p,[x,y]);if(onRug(w[0],w[1]))n++}return n===0?'floor':n===HULL.length?'rug':null}
/** The best place to sit: much mud in reach of both pads, none under the feet or the body, not far to walk. */
function* chooseSeat(F,level){
 const L=list.filter(q=>q[5]===(level==='rug')&&fail[q[6]]<3);if(!L.length)return null
 const T=L.length>44?L.filter((_,k)=>k%Math.ceil(L.length/44)===0):L,seats=[];let n=0
 for(const t of T)for(let h=0;h<16;h++)for(const [ox,oy] of [[172,0],[190,0],[165,26],[165,-26]]){
  if(++n%50===0)yield
  const a=h*22.5+(rnd()-.5)*8,o=toWorld([0,0,a],[ox,oy]),p=[t[0]-o[0],t[1]-o[1],a];if(!navS.fits(p,1)||levelOf(p)!==level)continue
  if(SITFEET.some(f=>muddy(...toWorld(p,f),15))||[[0,0],[45,40],[45,-40],[-45,40],[-45,-40],[85,0],[0,50],[0,-50]].some(f=>muddy(...toWorld(p,f),22)))continue
  const pre=[p[0]-cs(a)[0]*105,p[1]-cs(a)[1]*105,wrap(a)];if([0,.35,.7].some(u=>HOMES.some(f=>muddy(...toWorld([p[0]+(pre[0]-p[0])*u,p[1]+(pre[1]-p[1])*u,a],f),13))))continue
  let v=0;const c=cs(a);for(const q of L){const dx=q[0]-p[0],dy=q[1]-p[1];if(dx*dx+dy*dy>62000)continue;const z=zoneAt(c[0]*dx+c[1]*dy,-c[1]*dx+c[0]*dy);if(z===3||level==='rug'&&z&1)v+=q[2]}
  if(v<1.2)continue;const e=nav.nodeBy(F,pre);if(!e)continue;const s=v/(26+v*.35+e.c/75);seats.push([s,p,pre,v,e])
 }
 seats.sort((a,b)=>b[0]-a[0]);return seats.length?{p:seats[0][1],pre:seats[0][2],v:seats[0][3],e:seats[0][4]}:null
}
const armFree=(p,i,x,y)=>{const h=toWorld(p,[HIP[0],HIP[1]*SG(i)]),e=toWorld(p,[x,y]);for(let u=.35;u<=1.01;u+=.13)if(flatGap(h[0]+(e[0]-h[0])*u,h[1]+(e[1]-h[1])*u)<(u>.9?PADW+3:18))return false;return true}
let arcs=null
/** Wiping strokes for each arm: arcs round its shoulder at several distances. */
function solveArcs(){
 if(arcs)return;const h=sim.h;sim.h=.3;arcs=[[],[]]
 for(const i of [0,1])for(let r=74;r<=130;r+=8)for(let a=-50;a<=30;a+=8)for(const b of [22,36,52]){const w=[];let ok=true;for(let k=0;k<=b/4&&ok;k++){const t=(a+k*4)*SG(i)*D,p=[HIP[0]+r*Math.cos(t),HIP[1]*SG(i)+r*Math.sin(t),1.5],q=p[0]>120&&toolQ(i,...p);if(!q)ok=false;else w.push([q,p])}if(ok)arcs[i].push(w)}
 sim.h=h
}
const at_=(i,q)=>{const p=at(frames(i,q)[2],P_);return [p[0],p[1],p[2]+sim.h]}
/** Lift the wiper over to the start of a stroke and lower it. */
function* over(i,to,first){
 const u=hover_(i,to[1],18);if(first)yield* via(toolQ(i,...u),220);else{const a=at_(i,sim.arm.q),w=[];for(let k=0;k<=5;k++){const o=hover_(i,[a[0]+(u[0]-a[0])*k/5,a[1]+(u[1]-a[1])*k/5],18);if(o)w.push([toolQ(i,...o),o])}yield* glide(i,w,330)}
 yield* via(to[0],170)
}
/** Wipe with the damp pad until what is in reach is gone or the pad is full. Dried mud is wetted first and gets time to soften. */
function* wipeHere(){
 solveArcs();const p=onSeat;let first=true,was=1e9
 yield* fromCradle(0)
 for(let n=0;n<15;n++){
  if(pads.on.g>CAPG*.92)break;survey()
  const W=floorList().map(q=>[toBody(p,q),q]).filter(([q])=>q[0]>90&&q[0]<240&&Math.abs(q[1])<120);let best=null
  for(const w of arcs[0]){let v=0;for(const [q,m] of W)if(w.some(([,o])=>hyp(o[0]-q[0],o[1]-q[1])<23))v+=m[2];v-=w.length*.05;if(v<=.3||best&&v<=best.v)continue;if(!w.every(([,o])=>armFree(p,0,o[0],o[1])))continue;best={v,w}}
  if(!best)break
  let w=best.w;const near=W.filter(([q])=>w.some(([,o])=>hyp(o[0]-q[0],o[1]-q[1])<23)),hard=near.reduce((s,[,m])=>s+m[4],0)/near.length,sum=near.reduce((s,[,m])=>s+m[3],0)
  if(sum>was*.93&&n>3){for(const [,m] of near)fail[m[6]]+=1}was=sum
  if(!first){const h=at_(0,sim.arm.q);if(hyp(h[0]-w[0][1][0],h[1]-w[0][1][1])>hyp(h[0]-w[w.length-1][1][0],h[1]-w[w.length-1][1][1]))w=w.slice().reverse()}
  st.what=hard>.45?'Wetting dried mud':'Wiping';say(hard>.45?'This mud has dried on. The damp pad wets it first, and it waits for it to soften. Rubbing dry mud only scratches.':'Wiping with the damp pad.')
  yield* over(0,w[0],first);first=false;const back_=w.slice().reverse();yield* glide(0,w,120);yield* glide(0,back_,130);st.strokes+=2
  if(hard>.45){yield* P3.arm(toolQ(0,...hover_(0,back_[back_.length-1][1],16)),200);st.what='Letting it soak';yield* P3.wait(2+7*hard);yield* via(back_[back_.length-1][0],170);st.what='Wiping'}
  yield* glide(0,w,120);yield* glide(0,back_,130);st.strokes+=2;yield* P3.arm(toolQ(0,...hover_(0,sim.arm?at_(0,sim.arm.q):back_[0][1],18)),220)
 }
 yield* toCradle()
}
/** The dry pad in the other claw takes up the water, and with it most of the last haze. */
function* dryHere(){
 const p=onSeat;let first=true
 for(let n=0;n<7;n++){
  const c=[];for(const k of cells)if(wat[k]>.0035){const i=k%NI,x=GX0+(i+.5)*CELL,y=GY0+((k-i)/NI+.5)*CELL;if((i+(k-i)/NI)%3===0&&!onRug(x,y)){const q=toBody(p,[x,y]);if(q[0]>90&&q[0]<240&&Math.abs(q[1])<120)c.push(q)}}
  let best=null;for(const w of arcs[1]){let v=0;for(const q of c)if(w.some(([,o])=>hyp(o[0]-q[0],o[1]-q[1])<23))v++;v-=w.length*.6;if(v<=9||best&&v<=best.v)continue;if(!w.every(([,o])=>armFree(p,1,o[0],o[1])))continue;best={v,w}}
  if(!best)break
  if(first){st.what='Drying';say('The other claw follows with a dry pad: a wet floor is slippery, and water left to dry leaves marks.');yield* fromCradle(1)}
  yield* over(1,best.w[0],first);first=false;yield* glide(1,best.w,150);yield* glide(1,best.w.slice().reverse(),170);st.strokes+=2;yield* P3.arm(toolQ(1,...hover_(1,best.w[0][1],18)),230)
 }
 if(!first)yield* toCradle()
}
/** On the rug it only presses the pad down and lifts it again. */
function* blotHere(){
 const p=onSeat;let first=true;const done=[];yield* fromCradle(0)
 for(let n=0;n<9;n++){
  if(pads.on.g>CAPG*.92)break;survey();const W=rugList().map(q=>[toBody(p,q),q]).filter(([q,m])=>q[0]>90&&q[0]<240&&m[4]<.75);let best=null
  for(let x=126;x<=206;x+=12)for(let y=-60;y<=96;y+=12){if(done.some(d=>hyp(d[0]-x,d[1]-y)<30))continue;const q=toolQ(0,x,y,1.5);if(!q)continue;const a=Math.atan2(y-HIP[1],x-HIP[0]),c=[Math.cos(a),Math.sin(a)];let v=0;for(const [o,m] of W){const dx=o[0]-x,dy=o[1]-y;if(Math.abs(c[0]*dx+c[1]*dy)<PADR&&Math.abs(-c[1]*dx+c[0]*dy)<PADW)v+=m[2]}if(v>.8&&(!best||v>best.v))best={v,x,y,q}}
  if(!best)break
  done.push([best.x,best.y]);yield* over(0,[best.q,[best.x,best.y,1.5]],first);first=false
  for(let k=0;k<3;k++){yield* P3.wait(.45);yield* P3.arm(toolQ(0,...hover_(0,[best.x,best.y],9)),160);if(k<2)yield* P3.arm(best.q,160)}st.blots++;yield* P3.arm(toolQ(0,...hover_(0,[best.x,best.y],18)),200)
 }
 for(const [q,m] of rugList().map(q=>[toBody(p,q),q]))if(q[0]>90&&q[0]<240&&Math.abs(q[1])<130)fail[m[6]]+=3
 yield* toCradle()
}
// ---- at the tool mat
function* goSeat(p,pre,top=45){if(!(yield* nav.goTo(pre)))return false;yield* stepTo(p,top,3,1.2);return true}
function* newPad(){
 phase(3);st.what='Fetching a clean pad';say('This pad is full: it would only smear from here on. Back to the mat for a clean one.')
 if(!(yield* goSeat(KS,KPRE))){nav.wade=true;const ok=yield* goSeat(KS,KPRE);nav.wade=false;if(!ok)return false}
 yield* sitDown_();st.what='Changing the pad';say('It pulls the dirty pad off in the box for used ones and presses the wiper on to a clean, damp one.')
 yield* fromCradle(0);const P=k=>toBody(onSeat,KIT[k].w);let p=P('used');yield* via(toolQ(0,...hover_(0,p,30)),210);yield* P3.arm(toolQ(0,p[0],p[1],7)||toolQ(0,...hover_(0,p,8)),110);yield* P3.wait(.25);if(pads.on){pads.used.push({...pads.on});pads.on=null}yield* P3.arm(toolQ(0,...hover_(0,p,30)),100)
 const s=pads.fresh>4?'freshB':'freshA',n=pads.fresh>4?pads.fresh-4:pads.fresh;p=P(s);const q=hover_(0,p,30),a=at_(0,sim.arm.q),w=[];for(let k=0;k<=6;k++){const o=hover_(0,[a[0]+(q[0]-a[0])*k/6,a[1]+(q[1]-a[1])*k/6],30);if(o)w.push([toolQ(0,...o),o])}yield* glide(0,w,220)
 yield* P3.arm(toolQ(0,...hover_(0,p,3+n*4.4)),100);yield* P3.wait(.3);pads.fresh--;pads.n++;st.swaps++;pads.on={g:0,w:3};yield* P3.arm(toolQ(0,...hover_(0,p,30)),110)
 yield* toCradle();yield* getUp();yield* stepTo(KPRE,60,14,5);return true
}

// ================= the job. It looks again before every move, so it can be stopped and started again at any point =================
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t}
const STEPS=['Follow the trail from its clean end towards the door','Sit down in front of a print, without stepping on one','Wipe with the damp pad, then dry with the other claw','Change the pad when it is full','On the rug: only press, never rub','Say what is left']
const phase=n=>{st.stage=n;if(!live)return;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
function* flood(){nav.survey();return yield* nav.flood(sim.pose)}
function* job(){
 st.busy=true;st.ended=false;let idle=0,wade=0;fail.fill(0);yield* standUp(UP);phase(0);st.what='Looking';say('It starts at the faint end of the trail, inside the house, and works towards the door. That way the pad stays clean for longest and it never has to cross the prints.');yield* P3.wait(.5)
 for(let round=0;round<120;round++){
  survey();if(pads.on.g>FULL){if(!pads.fresh)break;if(yield* newPad())continue;if(++idle>3)break;continue}
  const F=yield* flood();let level='floor',s=yield* chooseSeat(F,'floor');const R=rugList().filter(q=>fail[q[6]]<3),wet=R.filter(q=>q[4]<.75)
  if(R.length&&wet.length>6&&(!s||s.e.c>500)){const b=yield* chooseSeat(F,'rug');if(b&&(!s||b.e.c<s.e.c)){s=b;level='rug'}}
  if(!s){if(wade++<2&&floorList().some(q=>fail[q[6]]<3)){nav.wade=true;const G=yield* flood();s=yield* chooseSeat(G,'floor');if(s){st.what='Walking';say('There is no way round the prints here. It has to cross them.');const ok=yield* nav.goTo(s.pre);nav.wade=false;if(ok)continue}nav.wade=false}break}
  phase(1);st.what='Walking';say(level==='rug'?'Some of the prints are on the rug. It walks on to it, between the prints.':'Walking to the next prints, round the outside, so that no foot comes down in the mud.')
  if(!(yield* nav.goTo(s.pre))){for(const q of list)if(hyp(q[0]-s.p[0],q[1]-s.p[1])<230)fail[q[6]]+=.5;if(++idle>8)break;continue}
  yield* stepTo(s.p,45,4,1.5);yield* sitDown_();st.sits++;phase(level==='rug'?4:2);const before=list.reduce((t,q)=>t+q[3]*q[2],0)
  if(level==='rug'){st.what='Blotting';say('On a rug it must not rub: that works the mud in. It presses the pad down and lifts it, again and again. Mud that has dried is left for the vacuum.');yield* blotHere()}
  else{yield* wipeHere();yield* dryHere()}
  yield* getUp();survey();if(before-list.reduce((t,q)=>t+q[3]*q[2],0)<.004)for(const q of list){const o=toBody(s.p,q);if(o[0]>90&&o[0]<240&&Math.abs(o[1])<120)fail[q[6]]+=1}
 }
 phase(5);st.what='Walking home';say('Going back to its mat.');if(!(yield* nav.goTo(KPRE))){nav.wade=true;yield* nav.goTo(KPRE);nav.wade=false}
 survey();phase(6);st.busy=false;st.ended=true;st.what='Done';report_()
}
const area=l=>l.reduce((t,q)=>t+q[2]*(1+fail[q[6]]),0)*BS*BS/100
const gone=()=>prints.filter(P=>{let m=0;for(const k of P.cells)if(mud[k]>=SEEN)m+=mud[k];return m<P.m0*.05}).length
const mudOn=()=>{let f=0,r=0;for(const k of cells)if(mud[k]>=SEEN){const i=k%NI;if(onRug(GX0+(i+.5)*CELL,GY0+((k-i)/NI+.5)*CELL))r++;else f++}return [f*.09,r*.09]}
const rugGrams=()=>{let m=0;for(const k of cells){const i=k%NI;if(mud[k]>0&&onRug(GX0+(i+.5)*CELL,GY0+((k-i)/NI+.5)*CELL))m+=mud[k]}return m*CELL*CELL*RHO}
function report_(){
 const up=st.rug0>.01?Math.round((1-rugGrams()/st.rug0)*100):0
 const [f,r]=mudOn();say('Done in '+clock(st.time)+' with '+pads.n+(pads.n===1?' pad':' pads')+'. '+gone()+' of '+prints.length+' prints are gone. '+(f>1?'Still visible on the hard floor: '+f.toFixed(0)+' cm² of mud'+(pads.fresh?'':', and the clean pads have run out')+'. ':'The hard floor is clean. ')+(r>1?(st.blots&&up>0?'Blotting lifted '+up+'% of the mud on the rug. Let the rest dry right through, then vacuum it.':'The mud on the rug has dried, so it left that alone: vacuum it.'):''))
}
/** Stop: the wiper goes back into its cradle and the robot stands on four feet. */
function* recover(){
 sim.order=[0,0,0];nav.wade=false
 if(sim.arm){if(tool.claw>=0){if(!pads.on&&tool.claw===0&&pads.fresh>0){pads.on={g:0,w:3};pads.fresh--;pads.n++}yield* via(LIFTED,210);yield* P3.arm(CRADLE,130);tool.claw=-1;yield* P3.arm(OPENED,130)}yield* legBack()}
 while(!P3.still())yield;yield* getUp();sim.leanAim=null
}
function* halt(){st.what='Stopping';yield* recover();survey();st.busy=false;phase(-1);st.what='Stopped';say('Stopped. It has put the wiper away and stands on four feet. Press Wipe the prints to go on from here.')}

// ================= a new start =================
const AGES={'Just now':[0,60],'A while ago':[500,900],'Dried on':[3600,7200]}
function deal(){
 P3.run(null);mud.fill(0);dry.fill(0);wat.fill(0);mine.fill(0);cells=[];prints=[];paintAll=true;fail.fill(0);onSeat=null;tool.claw=-1;nav.wade=false
 Object.assign(st,{busy:false,ended:false,time:0,sits:0,strokes:0,swaps:0,steps:0,blots:0,spent:{},forced:0,joints:0,hits:{},log:[],what:'Waiting'});Object.assign(pads,{on:{g:0,w:3},fresh:FRESH,used:[],n:1,dryer:{g:0,w:0}})
 rug.on=chance(.75);const w=between(820,1060),h=between(560,700),x=between(-280,150),y=between(-470,-250);Object.assign(rug,{x0:x,x1:x+w,y0:y,y1:y+h})
 walkIn();st.choice_=st.choice==='random'?pick(Object.keys(AGES)):st.choice;st.age=between(...AGES[st.choice_]);age(st.age)
 set.gait='Trot';set.rate=GAITS.Trot.rate;set.step=14;set.height=UP;set.stance=0;P3.teleport(...KPRE);nav.build();navS.build();survey();st.start=mudOn();st.rug0=rugGrams();phase(-1);if(live)placeRug()
 let d=0,n=0;for(const k of cells)if(mud[k]>SEEN){d+=dry[k];n++}st.dry0=d/n
 say(prints.length+' prints'+(dog.shake?', and a place where the dog shook itself':'')+'. It came in '+(st.age<90?'just now, so the mud is wet':'about '+Math.round(st.age/60)+' minutes ago, so the mud is '+(st.dry0>.8?'dried on':'half dry'))+'. Press Wipe the prints.')
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
const footUp=[false,false,false,false]
app.tick=dt=>{
 st.n++;if(st.busy){st.time+=dt;st.spent[st.what]=(st.spent[st.what]||0)+dt}
 headStep(dt);mudStep(dt)
 for(let i=0;i<4;i++){const up=sim.air[i]||sim.arm&&sim.arm.leg===i;if(!up&&footUp[i]){const f=sim.feet[i];let h=0;for(const [u,v] of [[0,0],[6,0],[-6,0],[0,6],[0,-6]]){const k=cellAt(f[0]+u,f[1]+v);if(k>=0&&dry[k]<.8)h=Math.max(h,mud[k])}if(h>.012){st.steps++;st.log.push(['step',st.what,i,f.map(Math.round),+h.toFixed(3)])}}footUp[i]=up}
 if(st.n%12===0){                                         // for the tests: joints inside their limits, nothing of the robot inside furniture
  const w=sim.q.findIndex((q,i)=>!allowed(i,q)||sim.bad[i]);if(w>=0){st.joints++;if(st.log.length<8)st.log.push(['joint',st.what,w,sim.q[w].map(Math.round)])}
  const hit=k=>{st.hits[k+' '+st.what]=(st.hits[k+' '+st.what]||0)+1}
  P3.legFrames().forEach((m,i)=>{for(const o of [at(m[2],i<2?[66,0,0]:foot[i].p),at(m[1],[C.FEM,0,0])])if(o[2]<120&&flatGap(o[0],o[1])<3)hit('leg '+i)});if(head.on&&head.z<40&&flatGap(head.x,head.y)<PADW-4)hit('pad')
 }
}
const report=()=>{const [f,r]=mudOn();return {what:st.what,busy:st.busy,ended:st.ended,t:Math.round(st.time),age:Math.round(st.age/60),dry:+st.dry0.toFixed(2),rug:rug.on,shake:!!dog.shake,prints:prints.length,gone:gone(),floor0:+st.start[0].toFixed(0),floor:+f.toFixed(1),rug0:+st.start[1].toFixed(0),rugg:+st.rug0.toFixed(2)+'>'+rugGrams().toFixed(2),rugNow:+r.toFixed(1),padg:pads.on?+pads.on.g.toFixed(2):null,pads:pads.n,used:pads.used.map(p=>+p.g.toFixed(2)).join(),dryer:pads.dryer.g.toFixed(2)+'g '+pads.dryer.w.toFixed(1)+'ml',sits:st.sits,strokes:st.strokes,blots:st.blots,steps:st.steps,forced:st.forced,joints:st.joints,hits:st.hits,log:st.log.slice(0,5),spent:Object.entries(st.spent).map(([k,v])=>k+' '+Math.round(v)).join(', ')}}
// ================= drawing =================
const hideN=e=>e[1]>680,hideW=e=>e[0]<-1480
function lathe(x,y,prof,N=30){const P=[],I=[];for(const [r,z] of prof)for(let j=0;j<=N;j++){const t=j/N*2*Math.PI;P.push(x+Math.cos(t)*r,y+Math.sin(t)*r,z)}for(let k=0;k<prof.length-1;k++)for(let j=0;j<N;j++){const a=k*(N+1)+j,b=a+N+1;I.push(a,a+1,b,a+1,b+1,b)}const g={p:P,i:I};g.n=P3.normals(P,I,true);return g}
const FLOOR='#bdb199',RUG='#bfc6bd'
const hex=c=>[1,3,5].map(k=>parseInt(c.slice(k,k+2),16)),blend=(a,b,t)=>{const p=hex(a),q=hex(b);return '#'+p.map((v,k)=>Math.round(v+(q[k]-v)*t).toString(16).padStart(2,'0')).join('')}
// mud in six looks (thin, middle, thick; wet or dry) on the floor and on the rug, and water
const LOOKS=[]
for(const base of [FLOOR,RUG])for(const wet of [1,0])for(const t of [.38,.68,.95])LOOKS.push({color:blend(base,wet?'#3d2516':'#8a6540',t),mat:base===RUG?'carpet':wet?'gloss':'paper',rough:base===RUG?1:wet?.32:.97})
LOOKS.push({color:blend(FLOOR,'#8f9a96',.5),mat:'glass',rough:.08})
const EASTX=2140
function room(){
 const Q=DECOR,H=DECOR_HALL,M=Q.M,s0=seed,UP='#efe4cb',LOW='#7f95a0',WD='#b07f50',hideE=e=>e[0]>EASTX-20;seed=9
 H.batch(()=>{
 // stone slabs, 40 cm
 {const tones=[FLOOR,blend(FLOOR,'#c4b79f',.45),blend(FLOOR,'#efe8d9',.45),blend(FLOOR,'#c9c3b8',.6)],G=tones.map(()=>[]);for(let i=-4;i<7;i++)for(let j=-7;j<2;j++)G[Math.floor(rnd()*4)].push(roundBox([i*400-300+1.5,j*400-110+1.5,-9],[Math.min(EASTX,(i+1)*400-300)-1.5,Math.min(690,(j+1)*400-110)-1.5,0],1.2,2));G.forEach((l,k)=>l.length&&put(merge(l),{color:tones[k],mat:'paint',scale:.8,rough:.5,cast:false}));put(box([-1500,-2900,-12],[EASTX,690,-1.6]),{color:'#a89d88',mat:'concrete',cast:false})}
 // walls: painted boards below, plaster above
 Q.wall({from:[EASTX,690],to:[-1500,690],color:UP,hide:hideN,skirt:false,openings:[{a:EASTX-1480,b:EASTX-680,z0:1120,z1:2020}]});Q.wall({from:[-1500,690],to:[-1500,-2900],color:UP,hide:hideW,skirt:false,openings:[{a:250,b:1130,z0:0,z1:2062}]});Q.wall({from:[EASTX,-2900],to:[EASTX,690],color:UP,hide:hideE,skirt:false,openings:[{a:2560,b:3440,z0:0,z1:2062}]})
 H.boards({at:[-1500,690,0],w:EASTX+1500,color:LOW,hide:hideN});H.boards({at:[-1500,-2900,0],turn:90,w:3590,color:LOW,holes:[[2374,3426]],hide:hideW});H.boards({at:[EASTX,690,0],turn:-90,w:3590,color:LOW,holes:[[64,1116]],hide:hideE})
 // the garden door, half glass, and what lies behind it
 Q.piece({at:[-1500,0,0],turn:90,cast:false,hide:hideW},to=>{H.casing(to,880,2062,{sill:5});H.leafParts(to,{w:864,h:2040,color:'#4f7259',top:'glazed',view:'garden',metal:'iron',kick:false,seed:4})})
 // the way on into the house
 Q.piece({at:[EASTX,100,0],turn:-90,cast:false,hide:hideE},to=>H.casing(to,880,2062));Q.planks({x0:EASTX,y0:-1300,x1:3500,y1:1500,w:130,color:'#b98d60',dir:'x',seed:3});Q.piece({cast:false,hide:hideE},to=>{to({color:'#dcc9a2',mat:'paint'},box([3500,-1300,0],[3520,1500,2500]),box([EASTX+90,1500,0],[3500,1520,2500]));to(M.trim,box([3486,-1300,0],[3500,1500,92]))});Q.picture({at:[3500,90,1450],turn:-90,w:460,h:560,art:'hills',hide:hideE})
 // the bench with rubber boots under it, coats, a hat and the dog's lead above
 {const [x0,y0,x1,y1]=BENCH,cx=(x0+x1)/2;H.bench({at:[cx,(y0+y1)/2,0],w:x1-x0,d:y1-y0,h:432,shelf:128,side:28,color:WD,cushion:'#b9583f',padT:34});for(const [k,x,c,h] of [[0,-900,'#48705a',240],[1,-795,'#48705a',240],[0,-560,'#d9a53a',200],[1,-468,'#d9a53a',200]])H.rubberBoot({at:[x,566,128],turn:-90,len:h===240?235:185,side:k,color:c,look:{h}})
  const R={at:[-660,677,1590],w:760,hooks:[-.40,-.12,.16,.40],color:WD,hide:hideN};H.coatRack({...R,metal:'iron'});H.coat({at:H.hook(R,0),style:'coat',color:'#66704a',k:.86,seed:3,hide:hideN});H.coat({at:H.hook(R,1),style:'rain',color:'#d9a53a',k:.62,len:480,seed:5,hide:hideN});H.lead({at:H.hook(R,3),color:'#b9583f',len:560,hide:hideN});H.scarf({at:H.hook(R,2),color:'#8f4a3a',stripe:'#efe4cb',len:600,w:86,hide:hideN})}
 H.shelf({at:[-660,690,1830],w:760,d:190,color:WD,metal:'iron',hide:hideN});Q.basket({at:[-900,592,1830],r:92,h:150,hide:hideN});Q.piece({at:[-600,590,1830],hide:hideN},to=>{const c={color:'#dcc089',mat:'wicker'};to(c,Q.lathe(0,0,[[0,4],[96,4],[168,10],[172,14],[166,16],[98,12],[92,60],[78,92],[40,104],[0,106]],48));to({color:'#5f7f8a',mat:'cotton'},Q.lathe(0,0,[[99,12],[97,14],[95,38],[93,40]],48))});Q.piece({at:[-380,600,1830],hide:hideN},to=>{to({color:'#b9674a',mat:'terracotta'},...[0,1].map(k=>Q.lathe(0,0,[[0,k*26],[38,k*26],[50,k*26+74],[56,k*26+74],[58,k*26+94],[52,k*26+94],[46,k*26+80],[0,k*26+80]],30)))})
 // a narrow table on four legs: the robot can walk under it. A jug with flowers, a bowl, garden gloves; a window over it
 {const [x0,y0,x1,y1]=TABLE,V=Q.wood('#9c6d43',Q.Z);Q.piece({},to=>{to(Q.wood('#a97b4b',Q.X),roundBox([x0,y0,760],[x1,y1,788],7,2),roundBox([x0+22,y0+20,690],[x1-22,y0+36,762],3,1),roundBox([x0+22,y1-30,690],[x1-22,y1-14,762],3,1));to(Q.wood('#a97b4b',Q.Y),roundBox([x0+22,y0+20,690],[x0+38,y1-14,762],3,1),roundBox([x1-38,y0+20,690],[x1-22,y1-14,762],3,1));to(V,...tableLegs.map(([x,y])=>Q.taper(x,y,0,762,14,20)));to(M.brass,...[(x0+x1)/2].map(x=>P3.moved(Q.lathe(0,0,[[0,0],[7,0],[6,12],[13,16],[13,23],[8,28],[0,29]],16),mul(move(x,y0+20,726),turnX(90)))));to(Q.wood('#b28454',Q.X),roundBox([(x0+x1)/2-150,y0+16,700],[(x0+x1)/2+150,y0+26,752],3,1))})
  Q.flowers({at:[900,570,788],h:420,color:'#e9e4d6',c:['#e0a93f','#f3efe2','#7f95a0'],n:14,seed:4});Q.bowl({at:[1240,560,788],r:105,h:60,color:'#7f95a0'});Q.piece({at:[1070,520,788]},to=>{for(const [x,y,a] of [[0,0,18],[34,26,46]]){const T=mul(move(x,y,0),turnZ(a)),p=g=>P3.moved(g,T);to({color:'#c98a4b',mat:'leather',scale:.5},p(cushion([0,0,13],[36,46,12],.6,.8,16)),...[-24,-8,8,24].map((q,k)=>p(tube([[q,30,13],[q*1.15,72+(k%3?10:0),11],[q*1.2,92+(k%3?14:0),7]],9.5,8))),p(tube([[30,-6,13],[56,16,11],[62,40,8]],9.5,8)));to({color:'#efe4cb',mat:'knit'},p(cushion([0,-52,13],[34,22,13],.5,.8,14)))}})}
 Q.window({at:[1080,690,1120],w:800,h:900,bars:[2,2],view:'garden',curtains:'#dcb55e',closed:.02,drop:-60,hide:hideN});Q.picture({at:[260,690,1560],w:430,h:330,art:'hills',frame:WD,seed:5,hide:hideN});Q.clock({at:[1830,690,1640],r:130,hide:hideN});Q.socket({at:[-1240,690,1250],kind:'switch',hide:hideN});Q.piece({at:[1690,677,1290],cast:false,hide:hideN},to=>{to(Q.wood(WD,Q.X),roundBox([-110,-16,-24],[110,0,24],6,2));for(const x of [-70,0,70])to(M.brass,tube([[x,-14,4],[x,-34,-2],[x,-36,12]],3.4,6));H.keyShape(to,mul(move(-70,-34,-22),mul(turnX(90),turnZ(-86))));H.keyShape(to,mul(move(4,-34,-22),mul(turnX(90),turnZ(-96))),'steel')})
 {const [x,y,r]=POT;Q.plant({at:[x,y,0],kind:'fig',h:1050,r:r*.95,potH:190,color:'#c0714f',seed:5})}
 })
 seed=s0
 look.rug=[];look.mud=LOOKS.map(o=>put({p:new Float32Array(12),i:[0,1,2]},{...o,dynamic:true,cast:false}))
}
/** The rug has another size in each start: it is made new. */
function placeRug(){DECOR_HALL.drop(look.rug);if(rug.on)look.rug=DECOR.rug({x0:rug.x0,y0:rug.y0,x1:rug.x1,y1:rug.y1,z:rug.z,t:rug.z-1,style:'stripes',c:[RUG,'#7f95a0','#e6ddc6','#b9583f'],fringe:true,cast:false})}
let painted=0
/** The film as smooth patches: for each of three thicknesses the outline is followed between the cells, so that a paw has round toes and not steps; whole cells next to each other become one strip. */
const seenAt=new Int32Array(NC);let look_=0;const STEPS_=[SEEN,.02,.055]
function showMud(){
 const now=performance.now();if(!(paintAll||hurt.i1>=0)||now-painted<110)return;painted=now;paintAll=false;hurt.i0=NI;hurt.i1=-1;hurt.j0=NJ;hurt.j1=-1;look_++
 const P=LOOKS.map(()=>[]),I=LOOKS.map(()=>[]),squares=[];for(const k of cells)if(mud[k]>=SEEN*.4||wat[k]>.0006)for(const q of [k,k-1,k-NI,k-NI-1])if(q>=0&&q%NI<NI-1&&q<NC-NI&&seenAt[q]!==look_){seenAt[q]=look_;squares.push(q)}
 squares.sort((a,b)=>a-b)
 /** Draws where f, known at the middles of the cells, is over the limit t. */
 const layer=(f,t,z,want)=>{let run=null;const val=want===12?k=>f[k]:k=>seam[k]&&f[k]<.12?0:f[k];const flush=()=>{if(!run)return;const p=P[run.q],v=p.length/3;if(v<65000){p.push(run.x0,run.y,run.z,run.x1,run.y,run.z,run.x1,run.y+CELL,run.z,run.x0,run.y+CELL,run.z);I[run.q].push(v,v+1,v+2,v,v+2,v+3)}run=null}
  for(const k of squares){const a=val(k),b=val(k+1),c=val(k+NI+1),d=val(k+NI),n=(a>=t)+(b>=t)+(c>=t)+(d>=t);if(!n)continue;const i=k%NI,j=(k-i)/NI,x=GX0+(i+.5)*CELL,y=GY0+(j+.5)*CELL,cloth=onRug(x+CELL/2,y+CELL/2);if(want===12&&cloth)continue
   const q=want===12?12:(cloth?6:0)+(()=>{const e=a>=b&&a>=c&&a>=d?k:b>=c&&b>=d?k+1:c>=d?k+NI+1:k+NI;return dry[e]>.55&&wat[e]<.002?3:0})()+want,zz=(cloth&&want!==12?8.45:0)+z
   if(n===4){if(run&&run.q===q&&run.j===j&&run.i+1===i){run.i=i;run.x1=x+CELL}else{flush();run={q,i,j,x0:x,x1:x+CELL,y,z:zz}}continue}
   flush();const V=[[x,y,a],[x+CELL,y,b],[x+CELL,y+CELL,c],[x,y+CELL,d]],O=[];for(let e=0;e<4;e++){const u=V[e],w=V[(e+1)&3];if(u[2]>=t)O.push(u[0],u[1],zz);if(u[2]>=t!==w[2]>=t){const s=(t-u[2])/(w[2]-u[2]);O.push(u[0]+(w[0]-u[0])*s,u[1]+(w[1]-u[1])*s,zz)}}
   const p=P[q],v=p.length/3;if(v>65000)continue;for(const e of O)p.push(e);for(let e=2;e<O.length/3;e++)I[q].push(v,v+e-1,v+e)}
  flush()}
 layer(wat,.0015,.22,12);STEPS_.forEach((t,k)=>layer(mud,t,.36+k*.12,k))
 look.mud.forEach((o,q)=>{o.visible=I[q].length>0;if(o.visible)refresh(o.mesh,{p:P[q],i:I[q]})})
}
const CLEAN='#f4f3ec',DIRT='#6b4a30',tint=(o,g)=>{const c=blend(CLEAN,DIRT,Math.min(.95,Math.sqrt(g/CAPG)*.95));if(o.color!==c)o.paint(c)}
function tools(){
 const grip={color:'#ff6a00',shine:.2},dark={color:'#2b2f33',shine:.2},padShape=()=>roundBox([-PADR,-PADW,-2.2],[PADR,PADW,2.2],2,2)
 look.wiper=[0,1].map(i=>({arm:put(tube([[50,0,7.4],[74,0,7.4],[79,0,2],[78,0,-38]],3.7,10),i?{color:'#3f7f8a',shine:.2}:grip),head:put(roundBox([-PADR+2,-PADW+2,-4],[PADR-2,PADW-2,2],2.5,2),dark),pad:put(padShape(),{color:CLEAN,mat:'cotton'})}))
 look.fix=[0,1].map(i=>{const f=frames(i,CRADLE)[2],p=x=>at(f,[x,0,7.4]),s=SG(i),post=q=>box([q[0]-3,q[1]-3,44],[q[0]+3,q[1]+3,Math.max(46,q[2]-3.6)]);return put(merge([post(p(50)),post(p(72))]),dark)})
 // the mat with the clean pads and the box for used ones
 const w=KIT.used.w;put(roundBox([KS[0]-120,KS[1]-175,0],[KS[0]+120,KS[1]-85,1.6],.8,2),{color:'#4a626a',mat:'rubber',cast:false})
 put(merge([box([w[0]-38,w[1]-30,1.6],[w[0]+38,w[1]+30,3]),...[-1,1].flatMap(s=>[roundBox([w[0]-38,w[1]+s*30-1,1.6],[w[0]+38,w[1]+s*30+1,16],.9,2),roundBox([w[0]+s*38-1,w[1]-30,1.6],[w[0]+s*38+1,w[1]+30,16],.9,2)])]),{color:'#7d9fb0',shine:.3})
 const yaw=s=>{const a=toWorld([0,0,KS[2]],s.p),h=toWorld([0,0,KS[2]],HIP);return Math.atan2(a[1]-h[1],a[0]-h[0])/D}
 look.fresh=Array.from({length:FRESH},(_,k)=>{const s=k<4?KIT.freshA:KIT.freshB;return put(padShape(),{color:CLEAN,mat:'cotton',model:mul(move(s.w[0],s.w[1],4+(k%4)*4.4),turnZ(yaw(s)))})})
 look.used=Array.from({length:FRESH+1},(_,k)=>put(padShape(),{color:CLEAN,mat:'cotton',model:mul(move(w[0]+(k%3-1)*2,w[1]+(k*7%5-2),5.4+k*3.4),turnZ(yaw(KIT.used)+(k*37%17-8)))}))
}
function showTools(){
 const base=P3.robotBase();look.fix.forEach(o=>{o.model=base})
 look.wiper.forEach((w,i)=>{const used=tool.claw===i,m=used?shinNow(i):mul(base,frames(i,CRADLE)[2]);w.arm.model=m
  const p=at(m,P_),h=used?mul(move(p[0],p[1],p[2]+4.4),turnZ(Math.atan2(m[1],m[0])/D)):mul(m,move(P_[0],0,P_[2]+4.4));w.head.model=mul(h,move(0,0,2));w.pad.model=mul(h,move(0,0,-2.2));const P=i?pads.dryer:pads.on;w.pad.visible=!!P;if(P)tint(w.pad,P.g)})
 look.fresh.forEach((o,k)=>{o.visible=k<pads.fresh});look.used.forEach((o,k)=>{o.visible=k<pads.used.length;if(o.visible)tint(o,pads.used[k].g)})
}
const VIEWS={Hall:()=>({az:-104,el:23,dist:4500,at:[330,-20,380]}),'At the door':()=>({az:-58,el:15,dist:3500,at:[-960,60,560]}),'Low down':()=>({az:-24,el:11,dist:2500,at:[560,-90,130]}),'Clean pads':()=>({az:-128,el:32,dist:900,at:[KS[0],KS[1]-60,40]}),'From above':()=>({az:-90,el:86,dist:4900,at:[180,-60,0]})}
const cam={follow:false,shown:0,path:false}
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;if(stage.clientWidth<560)view.dist*=1.3;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels);s('#mark',cam.path)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#ages button').forEach(b=>b.setAttribute('aria-pressed',b.textContent===(st.choice==='random'?'Any':st.choice)))
}
const wake=()=>{if(app.paused){app.paused=false;marks()}}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#ages',['Any',...Object.keys(AGES)],n=>{st.choice=n==='Any'?'random':n;wake();deal();marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow){view.dist=Math.min(view.dist,1450);view.el=Math.max(view.el,28)}marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2);$('#mark').onclick=()=>{cam.path=!cam.path;marks()}
 $('#go').onclick=()=>{if(st.busy)return;wake();if(st.ended){say('It has done what it can here. Press The dog comes in again.');return}P3.run(job)}
 $('#stop').onclick=()=>{if(!st.busy){say('The robot is not working.');return}wake();P3.run(halt)}
 $('#new').onclick=()=>{wake();deal()}
 const shin=i=>tool.claw===i?shinNow(i):mul(P3.robotBase(),frames(i,CRADLE)[2])
 scene.labels=[{text:'Damp pad',p:()=>at(shin(0),[78,0,-20]),dx:-110,dy:-80},{text:'Dry pad',p:()=>at(shin(1),[78,0,-20]),dx:80,dy:-80},{text:'Clean pads, already damp',p:()=>[...KIT.freshB.w,18],dx:40,dy:70},{text:'Used pads',p:()=>[...KIT.used.w,16],dx:-80,dy:90},{text:'Garden door',p:()=>[-1490,300,1000],dx:60,dy:-40},{text:'Rug: press only, never rub',p:()=>rug.on?[rug.x1-120,rug.y0+40,rug.z]:null,dx:60,dy:80}]
 app.speed=2;marks()
}
app.frame=dt=>{
 showTools();showMud()
 if(cam.follow){const b=at(P3.robotBase(),[40,0,0]),k=1-Math.exp(-dt/.5);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(30-view.at[2])*k]}
 if(performance.now()-cam.shown>250){cam.shown=performance.now();const [f]=mudOn()
  P3.stats([['Prints gone',gone()+' of '+prints.length],['Mud on the hard floor',f.toFixed(0)+' cm²'],['Mud on the rug',rug.on?rugGrams().toFixed(2)+' g':'no rug'],['In this pad',pads.on?pads.on.g.toFixed(2)+' g':'no pad on'],['Pads used',pads.n+' of '+(FRESH+1)],['Steps in wet mud',st.steps],['Time',clock(st.time)],['Now',st.what]])}
}
app.overlay=fg=>{
 if(!cam.path)return
 fg.lineWidth=2;fg.strokeStyle='#ff6a00';fg.fillStyle='#ff6a00';fg.beginPath();let on=false;for(const p of dog.path){const q=P3.project([p[0],p[1],2]);if(!q){on=false;continue}if(on)fg.lineTo(q[0],q[1]);else fg.moveTo(q[0],q[1]);on=true}fg.stroke()
 for(const P of prints){const q=P3.project([P.x,P.y,2]);if(q){fg.beginPath();fg.arc(q[0],q[1],3,0,7);fg.fill()}}
}
if(live){room();tools();scene.centre=[250,-60,200];scene.radius=1900;scene.sky='#e9e7db';scene.sun=P3.norm([-.35,-.6,1.1]);page();deal();marks();Object.assign(view,{min:300,max:8000});setView('Hall')}
P3.start()
return {st,mud,dry,wat,job,halt,deal,report,nav,survey,pads,rug,tool,dog,prints:()=>prints,cells:()=>cells,CELL,GX0,GY0,NI,NJ,set seed(v){seed=v|0},get list(){return list}}
})()
if(typeof module!=='undefined'&&module)module.exports=PAWS
