'use strict'
// Cleaning up under the high chair: the dining corner, a small child who throws food, the food, the yoghurt, the tools and the routine.
// Loaded after play3d.js. x east, y north (the wall is at +y), z up; mm, seconds, grams. The child looks towards -y.
// The food is simulated: every bit is thrown, falls, bounces, rolls or slides, and is pushed by the brush. The yoghurt is a height field on a
// 5 mm grid. The robot goes through the same kinematics as the other pages: the gait places the feet, the arm is solved from where the tool must be.
const HIGHCHAIR=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(c){this.color=c}})
let seed=(Math.random()*2**31)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)]
// ---- a person who can be posed: one smooth skin over a set of bones, bent by the bones every time the pose changes.
// A stand-in for scale and distance, not a model of a person. mm. In its own rest pose it stands, faces -y, side 1 is at +x.
// Pose: {at:[x,y,z] pelvis, up, lat (pelvis: towards the chest, towards side 1), upC, latC (chest), upH, latH (head),
//        hands:[{to,pole,dir,palm}×2], feet:[{to,pole,dir}×2], sh:[[x,y,z]×2] shift of the shoulders}; index 0 is side 1.
const FIG=FIGURE
// ---- getting about: a map of how much room there is round every spot, and a search over place and heading with the robot's outline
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
  const S=still(),B=S.filter(s=>s.length===4),C=S.filter(s=>s.length===3)
  for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const x=X0+i*g,y=Y0+j*g;let d=Math.min(x-X0,X1-x,y-Y0,Y1-y);for(const b of B)d=Math.min(d,boxGap(b,x,y)-14);for(const c of C)d=Math.min(d,Math.hypot(x-c[0],y-c[1])-c[2]-14);fixed[j*nx+i]=d}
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
 const fits=N.fits=(p,more=0)=>{if(room(p[0],p[1])<20)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),e=carried();for(const [x,y] of HULL)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more)return false;if(e)for(const [x,y] of e)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more-30)return false;return true}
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
  yield* standUp()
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
function* standUp(){if(set.height>5&&Math.abs(sim.h-34)<.1)return;set.height=34;set.stance=0;while(Math.abs(sim.h-34)>.05)yield;yield* P3.wait(.15)}
const sitting=()=>set.height<5
const hyp=Math.hypot,bell=()=>(rnd()+rnd()+rnd()+rnd()-2)*1.73,ringPts=(c,r,n)=>Array.from({length:n},(_,k)=>[c[0]+r*Math.cos(k/n*6.2832),c[1]+r*Math.sin(k/n*6.2832)])
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}
// ================= the room =================
const AREA=[-1620,-1360,1560,880],TABLE={x0:330,x1:1450,y0:430,y1:870,z:740},BOARD=[-1330,610,-560,900],SEAT=[940,50],SEATH=450
const tableLegs=[[TABLE.x0+40,TABLE.y0+40],[TABLE.x1-40,TABLE.y0+40],[TABLE.x0+40,TABLE.y1-40],[TABLE.x1-40,TABLE.y1-40]],seatLegs=[[-185,-185],[185,-185],[185,185],[-185,185]].map(([x,y])=>[SEAT[0]+x,SEAT[1]+y])
// the high chair: four legs that lean inwards; TOPZ: height of the seat board, TRAYZ: of the food tray
const HC={foot:[255,245],top:[165,150],r:15,seat:535,tray:728,rest:330},chair={x:0,y:0,a:0,go:null,vx:0,vy:0,moving:false}
const legAt=(k,z)=>{const u=k&1?1:-1,v=k&2?1:-1,f=clamp(z/HC.seat,0,1),x=u*(HC.foot[0]+(HC.top[0]-HC.foot[0])*f),y=v*(HC.foot[1]+(HC.top[1]-HC.foot[1])*f);return toWorld([chair.x,chair.y,chair.a],[x,y])}
const chairLegs=z=>[0,1,2,3].map(k=>[...legAt(k,z),HC.r])
// ---- the tool mat by the sideboard, laid out round the place where the robot sits: [angle, distance] seen from its left shoulder
const HIP=[C.HX,C.HY],KS=[-870,238,90],KPRE=[-870,90,90],spot=(a,r)=>{const p=[HIP[0]+r*Math.cos(a*D),HIP[1]+r*Math.sin(a*D)];return {a,r,p,w:toWorld(KS,p)}}
const KIT={brush:spot(72,121),wiper:spot(37,121),used:spot(3,121),fresh:spot(-32,121)}
const kitItems=Object.values(KIT).map(s=>[...s.w,36])

// ================= the grown-up on the chair =================
const who=FIG.make({man:true,top:'shirt',bottom:'jeans',shirt:'#eceadf',stripes:'#7f9db5',trousers:'#43566e',socks:'#e8e4da',hair:'#4a3226',hairStyle:'side',beard:'short',skin:FIG.TONES.sand,brow:'#4a3226',smile:.6})
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.T=T;who.J=J;who.P=P;who.caps=FIG.CAPS(J);return who}
const SX0=SEAT[0]-10,SY0=SEAT[1],SIT_={at:[SX0,SY0,SEATH+92],up:[.12,0,.99],lat:[0,-1,0],upC:[-.05,0,1],latC:[0,-1,0],upH:[-.3,0,.95],latH:[0,-1,0],
 hands:[{to:[SX0-330,SY0-105,SEATH+168],pole:[.3,-1,-.6],dir:[-.8,.5,-.2],palm:[0,0,-1]},{to:[SX0-330,SY0+95,SEATH+168],pole:[.3,1,-.6],dir:[-.8,-.5,-.2],palm:[0,0,-1]}],
 feet:[{to:[SX0-440,SY0-95,52],pole:[-1,-.1,.4],dir:[-1,-.12,-.28]},{to:[SX0-455,SY0+90,52],pole:[-1,.1,.4],dir:[-1,.1,-.28]}]}
const copy=o=>JSON.parse(JSON.stringify(o))
let pose=copy(SIT_),poseFrom=null,poseTo=null,poseT=0,poseL=1,poseDirty=true
const posing=(to,s)=>{poseFrom=pose;poseTo=to;poseT=0;poseL=s},feetFixed=[who.pose_(pose)][0]
function moveBody(dt){if(!poseTo)return;poseT+=dt;const u=clamp(poseT/poseL,0,1);pose=FIG.lerp(poseFrom,poseTo,u*u*(3-2*u));who.pose_(pose);poseDirty=true;if(u>=1)poseTo=null}
const shoes=[0,1].flatMap(k=>{const a=who.J['ankle'+k],t=who.J['toe'+k];return [0,.35,.7,1].map(u=>[a[0]+(t[0]-a[0])*u,a[1]+(t[1]-a[1])*u,38-5*u])})

// ================= getting about =================
const PAN={x0:3,x1:132,y:46},PAN_HULL=[[132,-46],[132,-15],[132,15],[132,46]]
const nav=makeNav({area:AREA,keep:45,people:()=>[who],still:()=>[BOARD,...tableLegs.map(([x,y])=>[x-27,y-27,x+27,y+27]),...seatLegs.map(([x,y])=>[x-17,y-17,x+17,y+17]),...chairLegs(0),...chairLegs(120),...kitItems],
 spots:()=>nav.wade?[]:wet.spots,carried:()=>PAN_HULL})
const posts=()=>[...chairLegs(40),...tableLegs.map(p=>[...p,28]),...seatLegs.map(p=>[...p,17]),...shoes]
const solidGap=(P,x,y)=>{let d=Math.min(boxGap(BOARD,x,y),895-y);for(const p of P)d=Math.min(d,hyp(x-p[0],y-p[1])-p[2]);return d}

// ================= the food =================
// r: half its height, R: how wide it is for a push, len: long things; mu: sliding, roll: rolling, rest: bounce, g: grams, w: how much it matters. All assumed.
const KIND={
 pea:{r:4.2,R:4.2,mu:.35,roll:.05,rest:.35,g:.35,w:1,name:'pea'},pasta:{r:5,R:6,len:38,mu:.5,roll:.09,rest:.25,g:2,w:1.3,name:'piece of pasta'},crumb:{r:2,R:2.2,mu:.5,rest:.2,g:.02,w:.34,name:'crumb'},
 toast:{r:6,R:10,len:48,mu:.45,rest:.15,g:5,w:2.2,name:'toast crust',big:true},banana:{r:4.5,R:13,mu:.85,rest:.03,g:5,w:2.2,name:'slice of banana',big:true},
 spoon:{r:4,R:9,len:128,mu:.32,rest:.3,g:14,w:3,name:'spoon',big:true},mush:{r:.7,R:6,mu:3,rest:0,g:.35,w:1,name:'squashed pea'}}
let bits=[],bitsDirty=true
const dry=b=>b.where==='floor'&&!b.stuck&&b.k!=='mush'
function addBit(k,p,v){const q=KIND[k],s=k==='crumb'?.55+rnd()*.95:k==='pea'?.88+rnd()*.24:1,b={k,q,s,r:q.r*s,R:q.R*s,p:p.slice(),v:v.slice(),yaw:rnd()*360,tip:rnd()*360,w:(rnd()-.5)*1400,where:'air',awake:true,stuck:false,fail:0,leak:0,hue:rnd()};bits.push(b);bitsDirty=true;return b}
const ext=(b,ang)=>b.R+(b.q.len?(b.q.len/2-b.R)*Math.abs(Math.cos((b.yaw-ang)*D)):0)       // how far it sticks out in a direction
function kitHits(x,y){for(const p of kitItems)if(hyp(x-p[0],y-p[1])<p[2]+4)return p;return null}
let rolling=[]                                            // the round posts a bit can run into, refreshed every tick
function stepBit(b,dt){
 const p=b.p,v=b.v,q=b.q
 if(b.leak>0)b.leak-=dt
 if(b.where==='air'){
  v[2]-=9810*dt;if(b.k==='crumb'){const f=Math.exp(-dt*3.2);v[0]*=f;v[1]*=f;v[2]*=Math.exp(-dt*1.6)}
  for(let c=0;c<3;c++)p[c]+=v[c]*dt;b.yaw+=b.w*dt;b.tip+=b.w*1.7*dt
  // the seat, the footrest and the robot are in the way
  const l=toBody([chair.x,chair.y,chair.a],p)
  for(const [x0,y0,x1,y1,z] of [[-165,-150,165,150,HC.seat+20],[-150,-265,150,-150,HC.rest+8],[-190,-345,190,-100,HC.tray]])if(l[0]>x0&&l[0]<x1&&l[1]>y0&&l[1]<y1&&p[2]<z+b.r&&p[2]>z-40&&v[2]<0){
   p[2]=z+b.r;v[2]=Math.max(60,-v[2]*q.rest);const o=toWorld([0,0,chair.a],[l[0]*.6+(rnd()-.5)*200,l[1]-(y0+y1)/2+(z===HC.rest+8?-160:-60)]),k=260/(hyp(...o)||1);v[0]=v[0]*.5+o[0]*k;v[1]=v[1]*.5+o[1]*k}
  if(bot.visible){const u=toBody(bodyPose(),p),top=sim.h+58;if(Math.abs(u[0])<70&&Math.abs(u[1])<76&&p[2]<top+b.r&&p[2]>sim.h&&v[2]<0){
   if(Math.abs(u[0])<55&&Math.abs(u[1])<49&&b.k!=='spoon'){b.where='tray';b.rel=[u[0],u[1],46+b.r];b.lucky=true;st.lucky++;bitsDirty=true;return}
   p[2]=top+b.r;v[2]=-v[2]*q.rest+40;const o=toWorld([0,0,sim.pose[2]],u),k=220/(hyp(...o)||1);v[0]+=o[0]*k;v[1]+=o[1]*k}}
  collide(b,dt)
  if(p[2]<b.r&&v[2]<0){
   p[2]=b.r;const w=wet.at(p[0],p[1]);if(w>.4&&b.k!=='spoon'){b.where='floor';b.stuck=true;b.awake=false;v.fill(0);return}
   if(-v[2]*q.rest>90){v[2]*=-q.rest;v[0]=v[0]*.72+bell()*20;v[1]=v[1]*.72+bell()*20;b.w=(rnd()-.5)*900}else{v[2]=0;b.where='floor';v[0]*=.8;v[1]*=.8}
  }
  return
 }
 const s=hyp(v[0],v[1]);if(s>0){
  let mu=q.mu;if(q.roll){if(b.k==='pea')mu=q.roll;else{const a=Math.atan2(v[1],v[0]),c=Math.abs(Math.sin(a-b.yaw*D));mu=q.mu*(1-c)+q.roll*c}}
  if(b.inPan)mu=Math.min(mu,.25)
  const n=Math.max(0,s-mu*9810*dt);v[0]*=n/s;v[1]*=n/s;p[0]+=v[0]*dt;p[1]+=v[1]*dt;b.tip+=s*dt/b.r/D;if(n===0)b.quiet=0
 }else if((b.quiet=(b.quiet||0)+dt)>.1)b.awake=false
 collide(b,dt);if(!b.stuck&&b.k!=='spoon'&&s>0&&wet.at(p[0],p[1])>.5){b.stuck=true;v[0]=v[1]=0}
}
/** Furniture, feet of the chair, walls, and the robot when it sits. */
function collide(b,dt){
 const p=b.p,v=b.v,hit=(nx,ny,d,k=.3)=>{p[0]+=nx*d;p[1]+=ny*d;const vn=v[0]*nx+v[1]*ny;if(vn<0){v[0]-=(1+k)*vn*nx;v[1]-=(1+k)*vn*ny}}
 for(const c of rolling){const dx=p[0]-c[0],dy=p[1]-c[1],m=c[2]+b.R;if(dx*dx+dy*dy<m*m&&p[2]<c[3]){const d=hyp(dx,dy)||1;hit(dx/d,dy/d,m-d);if(c[4]&&chair.moving){v[0]+=chair.vx*.5;v[1]+=chair.vy*.5}}}
 if(p[1]>895-b.R)hit(0,-1,p[1]-895+b.R);if(p[0]<-1700)hit(1,0,-1700-p[0]);if(p[0]>1700)hit(-1,0,p[0]-1700)
 {const g=boxGap(BOARD,p[0],p[1]);if(g<b.R&&p[2]<700){const a=[p[1]-BOARD[1],BOARD[2]-p[0]];if(a[0]<a[1])hit(0,-1,a[0]+b.R);else hit(1,0,a[1]+b.R)}}
 if(p[2]<14){const k=kitHits(p[0],p[1]);if(k){const d=hyp(p[0]-k[0],p[1]-k[1])||1;hit((p[0]-k[0])/d,(p[1]-k[1])/d,k[2]+4-d)}}
 b.inPan=false
 if(seated.on&&b.where==='floor'){
  const u=toBody(seated.p,p),R=Math.min(b.R,6),out=(x,y)=>{const w=toWorld(seated.p,[x,y]);p[0]=w[0];p[1]=w[1]}
  if(u[0]>PAN.x0-20&&u[0]<PAN.x1&&Math.abs(u[1])<PAN.y){b.inPan=u[0]<PAN.x1-2;if(Math.abs(u[1])>PAN.y-1-R)out(u[0],Math.sign(u[1])*(PAN.y-1-R));if(u[0]<PAN.x0+R){out(PAN.x0+R,u[1]);v[0]*=.2;v[1]*=.2}}
  else if(u[0]>67&&u[0]<PAN.x1&&Math.abs(u[1])<PAN.y+1+R)out(u[0],Math.sign(u[1])*(PAN.y+1+R))
  else if(u[0]>-69&&u[0]<67+R&&Math.abs(u[1])<76+R)out(...(67+R-u[0]<76+R-Math.abs(u[1])?[67+R,u[1]]:[u[0],Math.sign(u[1]||1)*(76+R)]))
 }
}
const seated={on:false,p:[0,0,0]}
/** The robot sat down here: what lies under its body or under the scoop is stuck there until it gets up. */
function seatHere(on){
 if(on){seated.on=true;seated.p=bodyPose();for(const b of bits)if(b.where==='floor'){const u=toBody(seated.p,b.p);if(u[0]>-69&&u[0]<67&&Math.abs(u[1])<76||u[0]>=67&&u[0]<PAN.x1&&Math.abs(u[1])<PAN.y){b.where='under';b.awake=false;st.satOn++;if(b.k==='pea'&&!b.stuck)squash(b)}}}
 else{seated.on=false;for(const b of bits){if(b.where==='under'){b.where='floor'}else if(b.inPan&&b.where==='floor'){const u=toBody(seated.p,b.p);b.where='pan';b.rel=[u[0],u[1],b.r+1.2];b.ry=b.yaw-seated.p[2];b.inPan=false;b.awake=false}}}
 bitsDirty=true
}
function squash(b){b.k='mush';b.q=KIND.mush;b.r=.7;b.R=6;b.s=1;b.awake=false;b.v=[0,0,0];b.p[2]=.7;st.squashed++;bitsDirty=true}
/** The brush: bits in front of it are carried along, some slip off its ends, a crumb now and then gets through the bristles. */
const head={on:false,x:0,y:0,z:99,a:0,vx:0,vy:0}
const BW=32,BT=6
function brushPush(dt){
 if(!head.on||head.z>9)return
 const a=head.a*D,nx=Math.cos(a),ny=Math.sin(a),sp=hyp(head.vx,head.vy)
 for(const b of bits){
  if(b.where!=='floor'||b.stuck||b.k==='mush'||b.leak>0||head.z>b.r*1.7)continue
  const dx=b.p[0]-head.x,dy=b.p[1]-head.y;if(dx*dx+dy*dy>7000)continue
  const n=dx*nx+dy*ny,t=-dx*ny+dy*nx,en=ext(b,head.a),et=ext(b,head.a+90);if(Math.abs(n)>BT+en||Math.abs(t)>BW+et*.6)continue
  if(b.k==='crumb'&&sp>40&&rnd()<sp*dt*.0011){b.leak=.35;continue}
  const s=n<0?-1:1,m=BT+en-Math.abs(n),vn=head.vx*nx+head.vy*ny,vt=-head.vx*ny+head.vy*nx
  b.p[0]+=nx*s*m;b.p[1]+=ny*s*m;let bn=b.v[0]*nx+b.v[1]*ny,bt=-b.v[0]*ny+b.v[1]*nx;if(s*(vn-bn)>0)bn=vn;const g=1-Math.exp(-dt*9);bt+=(vt-bt)*g
  b.v[0]=nx*bn-ny*bt;b.v[1]=ny*bn+nx*bt;b.awake=true;b.quiet=0
  if(b.q.len){let e=wrap(2*(head.a+90-b.yaw))/2;b.yaw+=e*(1-Math.exp(-dt*sp*.05))}
 }
}
/** Bits do not lie inside each other (crumbs excepted). */
function apart(){const l=bits.filter(b=>b.where==='floor'&&b.k!=='crumb'&&b.k!=='mush'&&!b.stuck);for(let i=0;i<l.length;i++)for(let j=i+1;j<l.length;j++){const a=l[i],b=l[j];if(!a.awake&&!b.awake)continue;const dx=b.p[0]-a.p[0],dy=b.p[1]-a.p[1],m=(a.R+b.R)*.95,d2=dx*dx+dy*dy;if(d2>m*m||d2<1e-6)continue;const d=Math.sqrt(d2),k=(m-d)/2/d*.5;a.p[0]-=dx*k;a.p[1]-=dy*k;b.p[0]+=dx*k;b.p[1]+=dy*k;a.awake=b.awake=true;a.quiet=b.quiet=0}}

// ================= the yoghurt: a height field =================
const GX0=-1300,GY0=-1200,CELL=5,NI=520,NJ=400,wetH=new Float32Array(NI*NJ)
const wet={spots:[],ml:0,area:0,dirty:true,thrown:0,at:(x,y)=>{const i=Math.floor((x-GX0)/CELL),j=Math.floor((y-GY0)/CELL);return i<0||j<0||i>=NI||j>=NJ?0:wetH[j*NI+i]}}
const SEEN=.012                                           // mm: a thinner trace than this counts as clean
/** A blob of so many ml lands at (x,y), coming from direction (dx,dy): a puddle with fingers and a few drops ahead of it. */
function splat(x,y,dx,dy,ml){
 const s=hyp(dx,dy)||1,ux=dx/s,uy=dy/s,run=clamp(s/900,0,.7),put_=(cx,cy,vol,wild)=>{
  const h0=wild?2.6:1.5,R=Math.sqrt(vol*1000/Math.PI/h0/.62),f=Array.from({length:6},(_,k)=>[(rnd()*.5+.1)/(1+k*.55)*wild,rnd()*6.28]),cells=[];let sum=0
  const r=Math.ceil(R*2.3/CELL),i0=Math.round((cx-GX0)/CELL),j0=Math.round((cy-GY0)/CELL)
  for(let j=-r;j<=r;j++)for(let i=-r;i<=r;i++){const a=(i0+i)*CELL+GX0+2.5-cx,b=(j0+j)*CELL+GY0+2.5-cy;if(i0+i<0||j0+j<0||i0+i>=NI||j0+j>=NJ)continue
   let u=a*ux+b*uy,v=-a*uy+b*ux;u=u>0?u/(1+run):u*(1+run*.5);v*=1+run*.25;const t=Math.atan2(v,u);let R1=R;f.forEach(([m,p],k)=>{R1*=1+m*.42*Math.cos((k+2)*t+p)});const q=hyp(u,v)/R1;if(q<1){const h=Math.pow(1-q*q,.42);cells.push([(j0+j)*NI+i0+i,h]);sum+=h}}
  for(const [k,h] of cells)wetH[k]+=h/sum*vol*1000/(CELL*CELL)}
 const n=4+Math.floor(rnd()*6);let left=ml;for(let k=0;k<n;k++){const v=ml*(.004+rnd()*.022),d=Math.sqrt(ml)*(17+rnd()*30),a=bell()*.6;left-=v;put_(x+(ux*Math.cos(a)-uy*Math.sin(a))*d,y+(uy*Math.cos(a)+ux*Math.sin(a))*d,v,0)}
 put_(x,y,left,1);wet.thrown+=ml;wet.dirty=true;for(const b of bits)if(b.where==='floor'&&b.k!=='spoon'&&wet.at(b.p[0],b.p[1])>.5)b.stuck=true;survey()
}
/** Where it is wet: patches of 20 mm, as circles, the amount left, and the number of separate places. */
function survey(){
 const S=4,ni=NI/S,nj=NJ/S,on=new Uint8Array(ni*nj);let sum=0,area=0;wet.cells=[]
 for(let j=0;j<nj;j++)for(let i=0;i<ni;i++){let m=0,v=0,n=0;for(let b=0;b<S;b++)for(let a=0;a<S;a++){const h=wetH[(j*S+b)*NI+i*S+a];v+=h;if(h>SEEN){n++;if(h>m)m=h}}sum+=v;area+=n;if(n>0){on[j*ni+i]=1;wet.cells.push([GX0+(i+.5)*20,GY0+(j+.5)*20,n,v,m])}}
 wet.ml=sum*CELL*CELL/1000;wet.area=area*CELL*CELL/100;wet.spots=wet.cells.filter(c=>c[4]>.05).map(c=>[c[0],c[1],13]);for(const b of bits)if(b.where==='floor'&&b.k==='mush')wet.spots.push([b.p[0],b.p[1],5])
 let n=0;for(let k=0;k<on.length;k++)if(on[k]===1){n++;const l=[k];on[k]=2;while(l.length){const q=l.pop(),i=q%ni,j=(q-i)/ni;for(let b=-2;b<=2;b++)for(let a=-2;a<=2;a++){const x=i+a,y=j+b;if(x>=0&&y>=0&&x<ni&&y<nj&&on[y*ni+x]===1){on[y*ni+x]=2;l.push(y*ni+x)}}}}
 wet.places=n+bits.filter(b=>b.where==='floor'&&b.k==='mush').length
}
const PADW=31,PADR=22,PADCAP=11                           // half sizes of the pad, mm; ml it holds. Assumed.
const pads={on:{ml:0,bits:0},fresh:2,used:[],n:1}
function padWipe(dt){
 if(!head.on||tool.claw!=='wiper'||!pads.on||head.z>3.2)return
 const a=head.a*D,c=Math.cos(a),s=Math.sin(a),r=Math.ceil(40/CELL),i0=Math.floor((head.x-GX0)/CELL),j0=Math.floor((head.y-GY0)/CELL),P=pads.on,f=P.ml/PADCAP,film=.0035+.035*f*f,k=1-Math.exp(-dt*10*(1-f*.6));let got=0
 for(let j=-r;j<=r;j++)for(let i=-r;i<=r;i++){const I=i0+i,J=j0+j;if(I<0||J<0||I>=NI||J>=NJ)continue;const x=GX0+(I+.5)*CELL-head.x,y=GY0+(J+.5)*CELL-head.y,u=c*x+s*y,v=-s*x+c*y;if(Math.abs(u)>PADR||Math.abs(v)>PADW)continue
  const q=J*NI+I,h=wetH[q];if(h>film&&P.ml<PADCAP){const g=(h-film)*k;wetH[q]-=g;got+=g}else if(h>SEEN*.3&&h<film)wetH[q]+=(film-h)*k*.3,got-=(film-h)*k*.3}
 if(got){P.ml+=got*CELL*CELL/1000;wet.dirty=true}
 for(const b of bits)if(b.where==='floor'&&(b.stuck||b.k==='mush'||b.k==='crumb')){const x=b.p[0]-head.x,y=b.p[1]-head.y;if(Math.abs(c*x+s*y)<PADR&&Math.abs(-s*x+c*y)<PADW&&rnd()<dt*7){b.where='pad';P.bits++;bitsDirty=true}}
}

// ================= the child =================
// Local frame: origin in the middle of the seat board, looking to -y. The arms are two bones each, solved from where the hand is.
const kid={hands:[[95,-205,205],[-95,-205,205]],to:null,throw_:null,queue:[],t:0,nod:0,turn:0,rest:[[92,-195,212],[-92,-195,212]]},SH0=[70,-4,205],KU=92,KF=88
const chairWorld=(x,y,z)=>[...toWorld([chair.x,chair.y,chair.a],[x,y]),z]
/** What one throw consists of. a: direction (0 = straight ahead, + = to its left, our right). */
function plan_(kind){
 const a=clamp(bell()*48,-125,125),far=.25+rnd()*rnd()*1.35,side=a>0?0:1;return {kind,a,far,side}
}
/** Lets go of a handful. The hand is just outside the edge of the food tray. */
function release(T){
 const a=(T.a-90)*D,dir=[Math.cos(a),Math.sin(a)],e=Math.min(200/Math.max(.05,Math.abs(dir[0])),dir[1]<0?130/Math.max(.05,-dir[1]):60/Math.max(.05,dir[1])),x0=dir[0]*e,y0=-220+dir[1]*e
 const go=(k,n,sp,sv,up=0)=>{for(let i=0;i<n;i++){const j=toWorld([0,0,chair.a],[dir[0]*1000*T.far*(1+bell()*sv)+bell()*sp,dir[1]*1000*T.far*(1+bell()*sv)+bell()*sp]);addBit(k,chairWorld(x0+bell()*13,y0+bell()*13,HC.tray+45+rnd()*35),[j[0],j[1],up+150+rnd()*320])}}
 st.throws++
 if(T.kind==='peas')go('pea',6+Math.floor(rnd()*7),120,.22);if(T.kind==='pasta')go('pasta',3+Math.floor(rnd()*4),110,.2);if(T.kind==='crumbs')go('crumb',26+Math.floor(rnd()*26),170,.35)
 if(T.kind==='toast'){go('toast',1+(rnd()<.35?1:0),60,.1);go('crumb',7+Math.floor(rnd()*9),130,.3)}if(T.kind==='banana')go('banana',1+Math.floor(rnd()*2.4),70,.2)
 if(T.kind==='yoghurt'||T.kind==='spoon'){const n=T.kind==='spoon'?1:1+(rnd()<.35?1:0);for(let i=0;i<n;i++){const v=toWorld([0,0,chair.a],[dir[0]*1000*T.far*(1+bell()*.2)+bell()*90,dir[1]*1000*T.far*(1+bell()*.2)+bell()*90]);blobs.push({p:chairWorld(x0,y0,HC.tray+60),v:[v[0],v[1],200+rnd()*200],ml:3+rnd()*4.5})}
  if(T.kind==='spoon'&&!bits.some(b=>b.k==='spoon'&&b.where!=='table'))go('spoon',1,30,.05,60)}
}
const blobs=[]
function stepBlobs(dt){for(let k=blobs.length-1;k>=0;k--){const b=blobs[k];b.v[2]-=9810*dt;for(let c=0;c<3;c++)b.p[c]+=b.v[c]*dt;if(b.p[2]<2){splat(b.p[0],b.p[1],b.v[0],b.v[1],b.ml);blobs.splice(k,1);nav.moved=true}}}
const FOOD=['peas','pasta','crumbs','toast','banana','yoghurt','spoon']
function kidStep(dt){
 kid.t+=dt;const T=kid.throw_
 if(T){T.t+=dt;const s=T.side?-1:1,a=(T.a-90)*D,h=kid.hands[T.side],aim=T.t<.45?[s*40,-215,205]:T.t<.85?[s*(120-Math.sin(a)*0),-70,330]:T.t<1.05?[s*70+Math.cos(a)*150,-150+Math.sin(a)*120,255]:kid.rest[T.side],k=1-Math.exp(-dt*(T.t<.85?9:22));for(let c=0;c<3;c++)h[c]+=(aim[c]-h[c])*k
  if(T.t>1&&!T.done){T.done=true;release(T);st.freshFood=true}if(T.t>1.9)kid.throw_=null}
 else{for(const k of [0,1])for(let c=0;c<3;c++)kid.hands[k][c]+=(kid.rest[k][c]+(c===2?7*Math.sin(kid.t*(1.7+k*.5)+k*2):6*Math.sin(kid.t*.9+k+c))-kid.hands[k][c])*(1-Math.exp(-dt*5));if(kid.queue.length)kid.throw_={...plan_(kid.queue.shift()),t:0,done:false}}
 const b=toBody([chair.x,chair.y,chair.a],sim.pose),w=clamp(Math.atan2(b[0],-b[1])/D,-55,55);kid.turn+=((T?clamp(T.a,-50,50):w)-kid.turn)*(1-Math.exp(-dt*1.6))
}

// ================= the tools =================
// Both have a handle that the left claw grips along its length, a neck, and a head 5 cm lower: P is the middle of the head's underside in the frame of the shin.
const P_=[78,0,-50],HOLD=10,TURNED=60                       // the brush head is turned 60 degrees, so that it is square to the scoop when it gets there
const tool={cradle:null,claw:null,at:{brush:null,wiper:null}},CRADLE=[20,112,-72,HOLD],OPENED=[20,112,-72,30],LIFTED=[20,103,-63,HOLD]
/** Joint angles that put the tool's head at a point of the robot's frame, z above the floor. */
function toolQ(x,y,z,claw=HOLD,back_=0){
 const dx=x-HIP[0],dy=y-HIP[1],r=hyp(dx,dy)||1,k=(r-back_)/r;let best=null
 for(const bend of [-1,1]){const q=solve(0,[HIP[0]+dx*k,HIP[1]+dy*k,z-sim.h],P_,bend,claw);if(!q||!allowed(0,q))continue;const p=q[1]-q[2];if(p<-90||p>38)continue;if(!best||Math.abs(p+20)<Math.abs(best[1]-best[2]+20))best=q}
 return best
}
const shinNow=i=>mul(P3.robotBase(),frames(i,sim.q[i])[2])
let headWas=null
function headStep(dt){
 if(!tool.claw){head.on=false;headWas=null;return}
 const m=shinNow(0),p=at(m,P_),az=Math.atan2(m[1],m[0])/D;head.vx=headWas?(p[0]-headWas[0])/dt:0;head.vy=headWas?(p[1]-headWas[1])/dt:0;headWas=p;head.on=true
 head.x=p[0];head.y=p[1];head.z=p[2];head.a=tool.claw==='brush'?az+TURNED:az
}
/** Move the tool's head along points [x, y, z] of the robot's frame. False if one of them is out of reach. */
function pathQ(pts,step=7){const out=[];for(let k=0;k<pts.length-1;k++){const a=pts[k],b=pts[k+1],n=Math.max(1,Math.ceil(hyp(b[0]-a[0],b[1]-a[1],b[2]-a[2])/step));for(let j=k?1:0;j<=n;j++){const p=mix(a,b,j/n),q=toolQ(...p);if(!q)return null;out.push([q,p])}}return out}
function* glide(way,speed){                                // speed: mm/s, or a function of how far along (0..1)
 let a=sim.arm.q.slice(),pa=null
 for(let k=0;k<way.length;k++){const [q,p]=way[k],v=typeof speed==='function'?speed(k/way.length):speed,T=Math.max(TICK,(pa?hyp(p[0]-pa[0],p[1]-pa[1],p[2]-pa[2]):8)/v,...[0,1,2].map(j=>Math.abs(q[j]-a[j])/480));for(let t=TICK;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,q,t/T)};yield}sim.arm={...sim.arm,q:q.slice()};yield;a=q;pa=p}
}
const around=(a,b,z)=>{const A=[Math.atan2(a[1]-HIP[1],a[0]-HIP[0]),hyp(a[0]-HIP[0],a[1]-HIP[1])],B=[Math.atan2(b[1]-HIP[1],b[0]-HIP[0]),hyp(b[0]-HIP[0],b[1]-HIP[1])],n=5;return Array.from({length:n+1},(_,k)=>{const u=k/n,r=A[1]+(B[1]-A[1])*u,t=A[0]+(B[0]-A[0])*u;return [HIP[0]+r*Math.cos(t),HIP[1]+r*Math.sin(t),z]})}
/** The nearest place to a point from which the head can hover at height z. */
function hover_(p,z){let best=null;for(let r=0;r<=60;r+=6)for(let a=0;a<360;a+=(r?30:360)){const q=[p[0]+r*Math.cos(a*D),p[1]+r*Math.sin(a*D),z];if(toolQ(...q))return q}return best}
/** The left arm is free while the robot sits; the other three legs and the belly hold it. */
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
function* plant(){if(!sim.arm)return;yield* via(sim.arm.from,150);sim.arm=null;yield* P3.lean(null)}
function* fromCradle(){yield* takeArm(0);yield* via(OPENED);yield* P3.arm(CRADLE,120);tool.claw=tool.cradle;tool.cradle=null;yield* P3.arm(LIFTED,120)}
function* toCradle(){yield* via(LIFTED);yield* P3.arm(CRADLE,120);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,120);yield* legBack()}
function* legBack(){if(!sim.arm)return;yield* via(sim.arm.from);sim.arm=null}
function* sitDown_(){yield* sitDown();seatHere(true)}
function* getUp(){if(seated.on)seatHere(false);yield* standUp()}

// ================= what the robot knows and plans =================
const st={spent:{},busy:false,what:'Waiting',said:'',stage:-1,time:0,throws:0,satOn:0,squashed:0,lucky:0,wetSteps:0,sits:0,strokes:0,picks:0,misses:0,handed:0,swaps:0,padsUsed:0,forced:0,joints:0,hits:{},log:[],freshFood:false,n:0,left:[],ended:false,resume:false}
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t}
const STEPS=['Pick up the big bits with a claw, into the cup on its tray','Hand a dropped spoon to the grown-up','Fetch the brush, sit down, sweep the rest into the scoop','Swap the brush for the damp pad','Wipe up the yoghurt, with a clean pad when one is full','Put the tools back and say what is left']
const phase=n=>{st.stage=n;if(!live)return;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
// the floor in front of the sitting robot that the brush can reach, in 6 mm squares: worked out once
const ZX=96,ZY=-44,ZN=20,ZM=30,zone=new Uint8Array(ZN*ZM)
{const h=sim.h;sim.h=.3;for(let i=0;i<ZN;i++)for(let j=0;j<ZM;j++)zone[i*ZM+j]=toolQ(ZX+(i+.5)*6,ZY+(j+.5)*6,1)?1:0;sim.h=h}
const inZone=(x,y)=>{const i=Math.floor((x-ZX)/6),j=Math.floor((y-ZY)/6);return i>=0&&j>=0&&i<ZN&&j<ZM&&zone[i*ZM+j]===1}
const END=[107,3],HEADS=16
const near_=(P,p,r)=>P.filter(c=>hyp(c[0]-p[0],c[1]-p[1])<r+c[2])
/** Is the way from the shoulder to a point (robot's frame, sitting at p) free, and the head of the tool there too? */
function armFree(p,P,x,y,m=9){
 const h=toWorld(p,HIP),e=toWorld(p,[x,y]);for(const c of P){const dx=e[0]-h[0],dy=e[1]-h[1],l=dx*dx+dy*dy,t=clamp(((c[0]-h[0])*dx+(c[1]-h[1])*dy)/l,0,1);if(hyp(h[0]+dx*t-c[0],h[1]+dy*t-c[1])<c[2]+15)return false;if(hyp(e[0]-c[0],e[1]-c[1])<c[2]+BW+m-4)return false}
 return e[1]<895-BW-6&&boxGap(BOARD,...e)>BW
}
/** The best place to sit and sweep: many bits within reach, few under the body, not far to walk. */
function* chooseSit(F,least=.6){
 const B=bits.filter(b=>dry(b)&&b.fail<3&&b.k!=='spoon');if(!B.length)return null
 const P=posts(),tryAt=B.length>46?B.filter((_,k)=>k%Math.ceil(B.length/46)===0||B[k].k!=='crumb'):B,seats=[];let n=0
 for(const b of tryAt)for(let h=0;h<HEADS;h++)for(const [x,y] of [[150,25],[172,60]]){
  if(++n%160===0)yield
  const a=h*360/HEADS+(rnd()-.5)*10,o=toWorld([0,0,a],[x,y]),p=[b.p[0]-o[0],b.p[1]-o[1],a];if(!nav.fits(p,3))continue
  let v=0,u=0;for(const c of B){const q=toBody(p,c.p);if(q[0]>-75&&q[0]<PAN.x1+2&&Math.abs(q[1])<(q[0]<67?80:PAN.y+2))u+=c.q.w*(c.k==='pea'?1.6:.7);else if(inZone(q[0],q[1]))v+=c.q.w}
  if(v<least||v<u*1.5)continue;const e=nav.nodeBy(F,p);if(!e)continue;seats.push([(v-u)/(17+e.c/75+Math.min(v,6)*1.6),p,v,e])
 }
 seats.sort((a,b)=>b[0]-a[0])
 for(const s of seats.slice(0,40)){if(++n%4===0)yield;const k=sweepsAt(s[1],P);if(k&&k.v>=Math.min(least,.6))return {p:s[1],e:s[3],v:s[2]}}
 return null
}
const SWEEPS=(()=>{const l=[];for(const x of [201,190,176,160,146])for(const y of [120,100,82,64,46,28,10,-8,-24])for(const w of [0,1]){
 const via_=w?[[Math.min(x,172),18]]:[];if(w&&y<50)continue;const pts=[[x,y,1],...via_.map(v=>[...v,1]),[...END,1]];l.push(pts)}return l})()
let sweepWays=null
/** Every sweep the arm can make, solved once: they are the same wherever the robot sits. */
function solveSweeps(){if(sweepWays)return;const h=sim.h;sim.h=.3;sweepWays=[];for(const pts of SWEEPS){const w=pathQ(pts);if(w)sweepWays.push({pts,w})}sim.h=h}
/** The sweep that takes the most along, from a seat at p. */
function sweepsAt(p,P){
 solveSweeps();const near=near_(P,p,330),B=bits.filter(b=>dry(b)&&b.k!=='spoon').map(b=>[toBody(p,b.p),b]).filter(([q])=>q[0]>PAN.x1-24&&q[0]<230&&q[1]>-70&&q[1]<150);let best=null
 for(const s of sweepWays){
  let v=0;for(const [q,b] of B){if(b.inPan||q[0]<PAN.x1&&Math.abs(q[1])<PAN.y)continue;let d=1e9;for(let k=0;k<s.pts.length-1;k++){const a=s.pts[k],c=s.pts[k+1],dx=c[0]-a[0],dy=c[1]-a[1],t=clamp(((q[0]-a[0])*dx+(q[1]-a[1])*dy)/(dx*dx+dy*dy),0,1),e=hyp(a[0]+dx*t-q[0],a[1]+dy*t-q[1]);if(t===0&&k===0&&(q[0]-a[0])*dx+(q[1]-a[1])*dy<-250)continue;d=Math.min(d,e)}if(d<24)v+=b.q.w*(b.fail?0.5:1)}
  if(v<.3)continue;v-=s.w.length*.004;if(best&&v<=best.v)continue
  if(near.length||p[1]>500||p[0]<-300){let ok=true;for(let k=0;k<s.w.length&&ok;k+=2)ok=armFree(p,near,s.w[k][1][0],s.w[k][1][1]);if(!ok)continue}
  best={v,s}
 }
 return best
}
/** Sweeps from the seat until nothing worth a sweep is left within reach. */
function* sweepHere(){
 const P=posts(),p=seated.p;yield* fromCradle();let done=0,poor=0
 for(let n=0;n<11;n++){
  const k=sweepsAt(p,P);if(!k||k.v<(n<2?.3:.6))break
  const up=k.s.w.map(([q,o])=>o).slice().reverse(),e=hover_([112,-4],26);if(!e)break
  // out over the floor along the same line, high enough to clear the bits, then down and in
  const out=[];for(let i=0;i<up.length;i+=3){const o=hover_(up[i],27);if(o&&(!out.length||hyp(o[0]-out[out.length-1][0],o[1]-out[out.length-1][1])>9))out.push(o)}
  const w0=pathQ([out[0],...out.slice(1)],14)||out.map(o=>[toolQ(...o),o]);if(n===0)yield* via(w0[0][0]);yield* glide(w0,330)
  yield* via(k.s.w[0][0],240);const before=bits.filter(b=>b.inPan).length
  yield* glide(k.s.w,u=>u<.72?165:165+(u-.72)*900);yield* P3.wait(.12)
  for(const b of bits)if(dry(b)&&!b.inPan){const q=toBody(p,b.p);let d=1e9;for(const [,o] of k.s.w)d=Math.min(d,hyp(o[0]-q[0],o[1]-q[1]));if(d<22)b.fail+=.5}
  st.strokes++;done+=bits.filter(b=>b.inPan).length-before;if(bits.filter(b=>b.inPan).length===before&&++poor>2)break
  const h=hover_([sim.arm&&END[0]+4,-4],24);if(h)yield* via(toolQ(...h),260)
 }
 yield* toCradle();return done
}
// ---- picking things up with the right claw
const GRIP=w=>[65.2,0,3.6+Math.min(w,28)/2+1.5],closed=w=>clamp(Math.asin(clamp(w/42.4,0,1))/D,3,60),thick=b=>b.k==='spoon'?9:b.k==='toast'?18:b.k==='banana'?25:b.k==='pasta'?10:8
const LEAN1=P3.leanFor(1,legs.map((_,i)=>home(i)))
function pickQ(p,w,claw){let best=null;for(const bend of [-1,1]){const q=solve(1,p,GRIP(w),bend,claw);if(!q||!allowed(1,q))continue;const c=q[1]-q[2];if(c<-128||c>-52)continue;if(!best||Math.abs(c+90)<Math.abs(best[1]-best[2]+90))best=q}return best}
const PICKR=(()=>{const h=sim.h;let best=66,e=1e9;for(let r=44;r<=88;r+=2){const q=pickQ([HIP[0]+r,-HIP[1],6-34],10,60);if(q&&Math.abs(q[1]-q[2]+90)<e){e=Math.abs(q[1]-q[2]+90);best=r}}return best})()
/** Where to stand to take hold of a thing with the right claw, square to its long side. */
function pickPlace(b,F){
 const P=near_(posts(),b.p,260);let best=null,g=b.k==='spoon'?8:0,t=[b.p[0]+Math.cos(b.yaw*D)*g,b.p[1]+Math.sin(b.yaw*D)*g]
 for(const psi of [-28,-14,0,14])for(const f of b.q.len?[b.yaw+90,b.yaw-90,b.yaw+72,b.yaw-72,b.yaw+108,b.yaw-108]:Array.from({length:12},(_,k)=>k*30)){
  const a=f-psi,o=toWorld([0,0,a],[HIP[0]+PICKR*Math.cos(psi*D)+LEAN1[0],-HIP[1]+PICKR*Math.sin(psi*D)+LEAN1[1]]),p=[t[0]-o[0],t[1]-o[1],wrap(a)];if(!nav.fits(p,2))continue
  const h=toWorld(p,[HIP[0],-HIP[1]]);if(P.some(c=>{const dx=t[0]-h[0],dy=t[1]-h[1],q=clamp(((c[0]-h[0])*dx+(c[1]-h[1])*dy)/(dx*dx+dy*dy),0,1.25);return hyp(h[0]+dx*q-c[0],h[1]+dy*q-c[1])<c[2]+19})||boxGap(BOARD,...t)<18||t[1]>875)continue
  const e=nav.nodeBy(F,p);if(e&&(!best||e.c<best.c))best={p,c:e.c,e,t}
 }
 return best
}
const spoonNow=()=>bits.find(b=>b.k==='spoon'&&b.where==='floor'),cupN=()=>bits.filter(b=>b.where==='tray'&&!b.lucky).length
/** Worth a claw: the spoon, crusts, banana, and pasta that lies on its own. */
function pickList(){const s=spoonNow();if(s&&s.fail<3)return [s];if(cupN()>=9)return [];return bits.filter(b=>b.where==='floor'&&b.fail<2&&!b.stuck&&(b.q.big||b.k==='pasta'&&bits.filter(c=>c!==b&&dry(c)&&hyp(c.p[0]-b.p[0],c.p[1]-b.p[1])<120).reduce((t,c)=>t+c.q.w,0)<1.4))}
function* pickUp(b,go){
 phase(0);st.what='Walking';say(b.k==='spoon'?'Walking to the spoon on the floor.':'Walking to a '+b.q.name+'.')
 if(!(yield* nav.goTo(go.p))||b.where!=='floor'){if(b.where==='floor')b.fail++;return false}
 st.what='Picking up';say(b.k==='spoon'?'Picking up the spoon.':'Picking up a '+b.q.name+': too big or too sticky for the brush.')
 yield* P3.freeLeg(1);const w=thick(b),g=b.k==='spoon'?8:0,t=[b.p[0]+Math.cos(b.yaw*D)*g,b.p[1]+Math.sin(b.yaw*D)*g],r=toBody(bodyPose(),t),pos=z=>[r[0],r[1],Math.max(5.6,b.r)+z-sim.h],open=Math.min(70,closed(w)+26),down=pickQ(pos(0),w,open),pre=[26,20,14,8].map(z=>pickQ(pos(z),w,open)).find(q=>q)
 if(!down||!pre){b.fail++;st.misses++;st.log.push(['reach',b.k,r.map(Math.round)]);yield* plant();return false}
 {const f=toBody(bodyPose(),sim.feet[1]),u=place(1,[f[0],f[1],18-sim.h]);if(u&&allowed(1,u))yield* P3.arm(u,170)}
 yield* via(pre);yield* P3.arm(down,95);yield* P3.arm([down[0],down[1],down[2],closed(w)],160)
 const grip=at(shinNow(1),GRIP(w));if(hyp(grip[0]-t[0],grip[1]-t[1])>9||b.where!=='floor'){b.fail++;st.misses++;yield* P3.arm(pre,150);yield* plant();return false}
 const m=undo(shinNow(1));b.hold=mul(m,thingAt(b));b.where='claw';b.awake=false;b.stuck=false;held=b
 yield* P3.arm([pre[0],pre[1],pre[2],closed(w)],120)
 const c=closed(w)
 if(b.k==='spoon'){
  st.what='Putting it on its tray';const q=[18,112,-72,c];yield* via([18,103,-63,c]);yield* P3.arm(q,110);b.where='rest';b.rest=mul(frames(1,q)[2],b.hold);b.restQ=q;held=null
  yield* P3.arm([18,112,-72,c+12],150);yield* via([18,103,-63,c+12]);yield* plant();return true
 }
 st.what='Into the cup';const wide=Math.min(c+24,42),q=[[110,-68],[107,-65],[104,-62],[100,-58],[96,-54]].map(([k,a])=>[[22,34,28,16][cupN()%4],k,a,c]).find(q=>allowed(1,q)&&[0,1,2,3,4,5,6,7,8].every(k=>allowed(1,[q[0],q[1]-k,q[2]+k,wide]))),o=[q[0],q[1],q[2],wide];yield* via(q);yield* P3.wait(.12);yield* P3.arm(o,200)
 {const base=undo(P3.robotBase()),m2=mul(base,mul(shinNow(1),b.hold)),n=cupN();b.where='tray';held=null;b.rel=[m2[12],m2[13],m2[14]];b.ry=Math.atan2(m2[1],m2[0])/D;b.fallTo=47+b.r+Math.floor(n/2)*6;b.fv=0;b.slot=[17+(n%2)*18,-20-((n>>1)%2)*16];st.picks++}
 yield* P3.wait(.2);yield* via([o[0],q[1]-8,q[2]+8,o[3]],170);yield* plant();return true
}
let held=null
/** The spoon goes to the grown-up, not to the child: it has been on the floor. */
const HANDAT=[905,-436,90]
function* handSpoon(b){
 phase(1);st.what='To the grown-up';say('The spoon has been on the floor, so it goes to the grown-up for a rinse, not back to the child.')
 let ok=false;for(const [x,y,a] of [[0,0,0],[-60,-20,0],[40,-40,0],[-20,-60,-25],[60,-20,25],[-90,-50,-20],[10,-80,0]])if(yield* nav.goTo([HANDAT[0]+x,HANDAT[1]+y,90+a])){ok=true;break}
 if(!ok){b.wait=(b.wait||0)+1;st.log.push(['no way to the grown-up']);return false}
 set.height=46;while(Math.abs(sim.h-46)>.1)yield;yield* P3.freeLeg(1);const c=b.restQ[3];yield* via([18,103,-63,c+12]);yield* P3.arm([18,112,-72,c+12],120);yield* P3.arm(b.restQ,150);b.where='claw';held=b
 yield* P3.arm([18,103,-63,c],120);let q=null,z=0;for(let h=205;h>120&&!q;h-=3)for(const r of [40,48,34,56,28])for(const bend of [-1,1]){const s=solve(1,[HIP[0]+r,-HIP[1]-4,h-sim.h],GRIP(9),bend,c);if(s&&allowed(1,s)&&s[1]-s[2]<100&&!q){q=s;z=h}}
 st.what='Holding it up';st.reach=z;say('It holds the spoon up as high as it can, '+Math.round(z/10)+' cm. That is far below the food tray, so the grown-up bends down for it.');yield* via(q,140)
 const m=mul(shinNow(1),b.hold),s=[m[12],m[13],m[14]],lean_=copy(SIT_),d=P3.norm([.1,-.3,-1]),tip=[s[0]+m[0]*-38*0,s[1],s[2]+4];lean_.upC=P3.norm([-.1,-.86,.52]);lean_.latC=P3.norm([0,-.52,-.86]);lean_.up=P3.norm([.05,-.2,.97]);lean_.upH=P3.norm([-.05,-.86,.36]);lean_.latH=P3.norm([-.25,-.36,-.86])
 lean_.hands[0]={to:[tip[0]-d[0]*92,tip[1]-d[1]*92,tip[2]-d[2]*92],pole:[.8,.3,.2],dir:d,palm:[-.95,.1,-.1]};posing(lean_,1.7);while(poseTo)yield;yield* P3.wait(.25)
 b.hand=mul(undo(handM(0)),mul(shinNow(1),b.hold));b.where='hand';held=null;yield* P3.arm([q[0],q[1],q[2],c+22],200);st.handed++;posing(copy(SIT_),1.6);yield* P3.wait(.7)
 yield* via([18,103,-63,c]);yield* plant();set.height=34;while(Math.abs(sim.h-34)>.1||poseTo)yield;b.where='table';return true
}
const handM=k=>{const {R,o}=who.T[FIG.BI['hand'+k]];return [R[0],R[1],R[2],0,R[3],R[4],R[5],0,R[6],R[7],R[8],0,...o,1]}
// ---- at the tool mat
function* toMat(){st.what='To the tool mat';let ok=yield* nav.goTo(KPRE)
 if(!ok){say('There is no dry way round to the tool mat. It has to step through the yoghurt.');nav.wade=true;nav.survey();ok=yield* nav.goTo(KPRE);nav.wade=false;nav.survey();st.log.push([ok?'waded to the mat':'no way to the mat'])}
 if(!ok)return false
 yield* stepTo(KS,45,2.5,1);yield* sitDown_();yield* takeArm(0);return true}
function* offMat(){yield* legBack();yield* getUp();yield* stepTo(KPRE,60,14,5)}
const spotP=k=>toBody(bodyPose(),KIT[k].w)
function* putDown(k){                                     // from the claw to its place on the mat: it stands on its own head
 const p=spotP(k),u=hover_(p,24);yield* via(toolQ(...u),210);yield* P3.arm(toolQ(p[0],p[1],3)||toolQ(p[0],p[1],6),130);tool.at[k]=shinNow(0);tool.claw=null
 const q=sim.arm.q;yield* P3.arm([q[0],q[1],q[2],34],160);const b=toolQ(p[0],p[1],8,34,26);if(b)yield* P3.arm(b,150);yield* via([sim.arm.q[0],70,10,34],190)
}
function* takeUp(k){
 const m=tool.at[k],p=toBody(bodyPose(),at(m,P_)),z=at(m,P_)[2],b=toolQ(p[0],p[1],z+6,34,28)||toolQ(p[0],p[1],z+10,34,18);yield* via([Math.atan2(p[1]-HIP[1],p[0]-HIP[0])/D,70,10,34],190);if(b)yield* via(b,170);const q=toolQ(p[0],p[1],z,34);if(q){yield* P3.arm(q,120);yield* P3.arm([q[0],q[1],q[2],HOLD],150)}
 tool.at[k]=null;tool.claw=k;const u=hover_(p,26);yield* P3.arm(toolQ(...u),140)
}
function* intoCradle(){yield* via(LIFTED,190);yield* P3.arm(CRADLE,120);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,120)}
function* outOfCradle(){yield* via(OPENED,190);yield* P3.arm(CRADLE,120);tool.claw=tool.cradle;tool.cradle=null;yield* P3.arm(LIFTED,120)}
/** A used pad is pulled off in the box and the wiper pressed on to a clean one. */
function* newPad(){
 st.what='Changing the pad';say('The pad is full. It pulls the pad off in the box for used ones and presses the wiper on to a clean one.')
 let p=spotP('used');yield* via(toolQ(...hover_(p,30)),210);yield* P3.arm(toolQ(p[0],p[1],7),110);yield* P3.wait(.25);if(pads.on){pads.used.push({...pads.on});pads.on=null}yield* P3.arm(toolQ(...hover_(p,30)),90)
 if(pads.fresh>0){p=spotP('fresh');const q=hover_(p,26);yield* glide(around(at_(sim.arm.q),q,26).map(o=>[toolQ(...hover_(o,28)),o]),200);yield* P3.arm(toolQ(p[0],p[1],3+pads.fresh*4),100);yield* P3.wait(.3);pads.fresh--;pads.n++;pads.on={ml:0,bits:0};yield* P3.arm(toolQ(...q),110)}
}
const at_=q=>{const p=at(frames(0,q)[2],P_);return [p[0],p[1],p[2]+sim.h]}
/** Go to the mat and come back with this tool, or with none (null). */
function* swapTo(want,fresh){
 if(tool.cradle===want&&!fresh)return true
 phase(want==='wiper'?3:want?2:5);say(want==='brush'?'Fetching the brush from its tool mat.':want==='wiper'?(fresh?'Going back for a clean pad.':'The dry bits first, then the wet ones. It swaps the brush for the wiper with the damp pad.'):'Putting the tools back.')
 if(!(yield* toMat()))return false
 st.swaps++;st.what='Changing tools'
 if(tool.cradle&&tool.cradle!==want){yield* outOfCradle();yield* putDown(tool.claw)}
 if(want){if(tool.cradle!==want)yield* takeUp(want);else yield* outOfCradle();if(fresh)yield* newPad();yield* via(LIFTED,190);yield* intoCradle()}
 yield* offMat();return true
}
// ---- wiping
const mush=()=>bits.filter(b=>b.where==='floor'&&(b.k==='mush'||b.stuck))
function wetThings(){return [...wet.cells.filter(c=>c[2]>0).map(c=>[c[0],c[1],.3+Math.min(4,c[3]*.35)]),...mush().map(b=>[b.p[0],b.p[1],2.4]),...bits.filter(b=>b.k==='crumb'&&dry(b)).map(b=>[b.p[0],b.p[1],.5])]}
function* chooseWipe(F){
 const W=wetThings().filter(w=>!st.gaveUp.some(g=>hyp(g[0]-w[0],g[1]-w[1])<15));if(!W.length)return null;const P=posts();let best=null,n=0;const some=W.length>30?W.filter((_,k)=>k%Math.ceil(W.length/30)===0):W
 for(const t of some)for(let h=0;h<24;h++)for(const [x,y] of [[182,30],[165,62],[178,90],[150,5]]){
  if(++n%120===0)yield
  const a=h*15,o=toWorld([0,0,a],[x,y]),p=[t[0]-o[0],t[1]-o[1],a];if(!nav.fits(p,1))continue
  let v=0;for(const w of W){const q=toBody(p,w);if(inZone(q[0],q[1])&&q[0]>118)v+=w[2]}if(v<.9)continue;const e=nav.nodeBy(F,p);if(!e)continue;const s=v/(14+e.c/75);if(best&&s<=best.s)continue
  if(armFree(p,near_(P,p,330),x,y,2))best={s,p,e,v}
 }
 return best
}
let arcs=null
/** Wiping strokes: arcs round the shoulder at several distances. */
function solveArcs(){if(arcs)return;const h=sim.h;sim.h=.3;arcs=[];for(let r=74;r<=128;r+=9)for(let a=-46;a<=74;a+=10)for(const b of [22,40,62]){const w=[];let ok=true;for(let k=0;k<=b/4&&ok;k++){const t=(a+k*4)*D,p=[HIP[0]+r*Math.cos(t),HIP[1]+r*Math.sin(t),1.5],q=p[0]>118&&toolQ(...p);if(!q)ok=false;else w.push([q,p])}if(ok)arcs.push(w)}sim.h=h}
function* wipeHere(){
 solveArcs();const P=near_(posts(),seated.p,330),p=seated.p;yield* fromCradle();let first=true
 for(let n=0;n<16;n++){
  const W=wetThings().map(w=>[toBody(p,w),w[2]]).filter(([q])=>q[0]>95&&q[0]<235);let best=null
  for(const w of arcs){let v=0;for(const [q,m] of W)if(w.some(([,o])=>hyp(o[0]-q[0],o[1]-q[1])<24))v+=m;v-=w.length*.02;if(v<=.25||best&&v<=best.v)continue;if(P.length&&!w.every(([,o])=>armFree(p,P,o[0],o[1],2)))continue;best={v,w}}
  if(!best||pads.on.ml>PADCAP*.62)break
  let w=best.w;const here=first?null:at_(sim.arm.q);if(here&&hyp(here[0]-w[0][1][0],here[1]-w[0][1][1])>hyp(here[0]-w[w.length-1][1][0],here[1]-w[w.length-1][1][1]))w=w.slice().reverse()
  const s=w[0][1],u=hover_(s,20);if(first)yield* via(toolQ(...u),200);else yield* glide(around(here,u,20).map(o=>hover_(o,20)).filter(o=>o).map(o=>[toolQ(...o),o]),300);first=false
  yield* via(w[0][0],160);yield* glide(w,105);yield* glide(w.slice().reverse(),130);yield* glide(w,130);survey();const e=hover_(w[w.length-1][1],20);yield* P3.arm(toolQ(...e),200);st.strokes+=3
 }
 yield* toCradle()
}

// ================= the job. It looks again before every move, so it can be stopped, bombarded and started again at any point =================
const settled=()=>!kid.throw_&&!kid.queue.length&&!blobs.length&&!bits.some(b=>b.where==='air')
function* flood(){nav.survey();return yield* nav.flood(sim.pose)}
function* job(again=false){
 st.busy=true;st.ended=false;let idle=0;st.gaveUp=[]
 if(!again){st.second=false;for(const b of bits)b.fail=0}
 for(let round=0;round<90;round++){
  if(!settled()){st.what='Waiting';say('More food is coming down. It keeps still until things have landed.');while(!settled())yield;yield* P3.wait(.6)}
  survey();if(kid.nudge){kid.nudge=false;nav.build()}
  const got=bits.find(b=>b.where==='rest');if(got&&(got.wait||0)<2){if(yield* handSpoon(got))continue}
  let F=yield* flood();nav.wade=false
  {const l=pickList().map(b=>[b,pickPlace(b,F)]).filter(([b,p])=>{if(!p)b.fail+=1;return p}).sort((a,b)=>a[1].c-b[1].c);if(l.length){yield* pickUp(...l[0]);continue}if(pickList().length)continue}
  const s=yield* chooseSit(F,tool.cradle==='wiper'&&!st.second?2.6:.6)
  if(s){
   if(tool.cradle!=='brush'){if(yield* swapTo('brush'))continue;if(++idle>3)break;continue}
   phase(2);st.what='Walking';say('Walking to the next patch of crumbs.');if(!(yield* nav.goTo(s.p))){if(++idle>5)break;continue}
   if(!settled())continue
   st.what='Sweeping';say('It sits down, which puts the lip of its scoop flat on the floor, and sweeps the bits in with the brush.');yield* sitDown_();st.sits++;const n=yield* sweepHere();yield* getUp();if(!n)for(const b of bits)if(dry(b)&&inZone(...toBody(s.p,b.p)))b.fail++
   continue
  }
  if(wet.cells.length||mush().length){
   if(!pads.on&&!pads.fresh)break
   const w=yield* chooseWipe(F);if(!w)break
   if(tool.cradle!=='wiper'||!pads.on||pads.on.ml>PADCAP*.62){const full=!pads.on||pads.on.ml>PADCAP*.62;if(full&&!pads.fresh&&(!pads.on||pads.on.ml>PADCAP*.9))break;if(yield* swapTo('wiper',full&&pads.fresh>0))continue;if(++idle>3)break;continue}
   phase(4);st.what='Walking';say('Walking to the yoghurt, round the outside, so that no foot steps in it.');if(!(yield* nav.goTo(w.p))){if(++idle>5)break;continue}
   st.what='Wiping';say('Wiping with the damp pad. The first passes take most of it, the next ones the smear.');yield* sitDown_();st.sits++;const was=wetThings().length,ml=wet.ml;yield* wipeHere();yield* getUp();survey();if(wetThings().length>=was&&wet.ml>ml-.05)st.gaveUp.push(...wetThings().filter(c=>inZone(...toBody(w.p,c))))
   continue
  }
  break
 }
 // a second look: what was out of reach before may be free now that the floor round it is clean
 if(!st.second){st.second=true;const l=bits.filter(b=>b.where==='floor'&&(b.fail>0||dry(b)&&b.k!=='crumb'));if(l.length||st.gaveUp.length){for(const b of l){b.fail=Math.max(0,b.fail-2);if(b.k==='spoon'||b.q.big)b.fail=0}return yield* job(true)}}
 if(tool.cradle)yield* swapTo(null)
 st.what='Stepping away';yield* nav.goTo(KPRE);survey();phase(-1);st.busy=false;st.ended=true;st.what='Done';report_()
}
const LEFT=()=>{const o={};for(const b of bits)if(b.where==='floor'){const k=b.k;o[k]=(o[k]||0)+1}return o}
const plural=(n,w)=>n+' '+(n===1?w:w==='piece of pasta'?'pieces of pasta':w==='slice of banana'?'slices of banana':w==='toast crust'?'toast crusts':w+'s')
function report_(){
 const l=LEFT(),t=Object.entries(l).map(([k,n])=>plural(n,KIND[k].name)),w=wet.area;st.left=t
 say('Done in '+clock(st.time)+'. '+(t.length||w>1?'Still there: '+[...t,...(w>1?[w.toFixed(0)+' cm² of yoghurt'+(!pads.fresh&&(!pads.on||pads.on.ml>6)?' (the clean pads have run out)':', where it could not get to')]:[])].join(', ')+'.':'Nothing left that it can see.')+(bits.some(b=>b.where==='rest')?' The spoon is still on its tray.':'')+' The scoop and the cup are for a person to empty, and the pads go in the wash.')
}
/** Stop: whatever it holds is put down, the tool goes back into its cradle, and it stands on four feet. */
function* recover(){
 sim.order=[0,0,0]
 if(held){held.where='air';held.p=(m=>[m[12],m[13],m[14]])(mul(shinNow(1),held.hold));held.v=[0,0,0];held.w=0;held.awake=true;held.yaw=(m=>Math.atan2(m[1],m[0])/D)(mul(shinNow(1),held.hold));held.tip=0;held=null;if(sim.arm)yield* P3.arm([...sim.arm.q.slice(0,3),Math.min(sim.arm.q[3]+22,60)],200)}
 if(poseTo&&poseTo.upC[1]<-.5||pose.upC[1]<-.5)posing(copy(SIT_),1.2)
 for(const b of bits)if(b.where==='hand')b.where='table'
 if(sim.arm){if(tool.claw){if(tool.cradle){st.forced++;tool.claw=null}else{yield* via(LIFTED,200);yield* P3.arm(CRADLE,130);tool.cradle=tool.claw;tool.claw=null;yield* P3.arm(OPENED,130)}}if(set.height<5)yield* legBack();else yield* plant()}
 while(!P3.still())yield;if(seated.on)seatHere(false);yield* standUp();yield* P3.lean(null);sim.leanAim=null
}
function* halt(){st.what='Stopping';yield* recover();survey();st.busy=false;phase(-1);st.what='Stopped';say('Stopped. It stands on four feet. Press Clean up to go on from here.')}

// ================= moving the chair =================
const ASIDE=[[-870,90,90],[-640,-820,40],[0,-1080,90],[620,-900,120],[-1100,-500,0]]
function newChairPlace(){for(let k=0;k<200;k++){const x=-190+rnd()*270,y=-170+rnd()*330,a=chair.a+(rnd()-.5)*34;if(hyp(x-chair.x,y-chair.y)<120||Math.abs(a)>24)continue;const s=[chair.x,chair.y,chair.a];Object.assign(chair,{x,y,a});const ok=chairLegs(0).every(l=>shoes.every(q=>hyp(l[0]-q[0],l[1]-q[1])>q[2]+45)&&l[1]<360&&hyp(l[0]-KS[0],l[1]-KS[1])>420);[chair.x,chair.y,chair.a]=s;if(ok)return [x,y,a]}return null}
function* clearOut(again){
 const go=newChairPlace();st.what='Getting out';say('Someone wants to move the chair. The robot stops work and comes out first, and the grown-up waits until it is clear.');yield* recover()
 if(!go){say('There is no room to move the chair to.');st.busy=again;if(again)yield* job();return}
 const F=yield* flood();let best=null
 for(const p of ASIDE){const e=nav.nodeBy(F,p);if(!e)continue;if(hyp(p[0]-go[0],p[1]-go[1])<560)continue;if(!best||e.c<best.c)best={p,c:e.c}}
 if(!best||!(yield* nav.goTo(best.p))){nav.wade=true;for(const p of ASIDE)if(yield* nav.goTo(p))break;nav.wade=false}
 st.what='Waiting';say('It is out. The chair can move now. The robot stays away until the chair has stood still for three seconds.')
 const P=copy(SIT_);P.upC=P3.norm([-.62,.05,.78]);P.upH=P3.norm([-.6,.05,.8]);P.latC=[0,-1,0];posing(P,1);while(poseTo)yield
 chair.go={from:[chair.x,chair.y,chair.a],to:go,t:0,T:Math.max(1.2,hyp(go[0]-chair.x,go[1]-chair.y)/150)};while(chair.go)yield;posing(copy(SIT_),1.1);nav.build();yield* P3.wait(3);survey()
 if(again)yield* job();else{st.busy=false;st.what='Waiting';say('The chair stands in a new place. Press Clean up.')}
}
function chairStep(dt){const g=chair.go;if(!g){chair.moving=false;return}
 g.t+=dt;const u=clamp(g.t/g.T,0,1),e=u*u*(3-2*u),x=chair.x,y=chair.y;chair.x=g.from[0]+(g.to[0]-g.from[0])*e;chair.y=g.from[1]+(g.to[1]-g.from[1])*e;chair.a=g.from[2]+(g.to[2]-g.from[2])*e;chair.vx=(chair.x-x)/dt;chair.vy=(chair.y-y)/dt;chair.moving=true
 const L=chairLegs(0);for(const b of bits)if(b.where==='floor'&&!b.awake&&L.some(l=>hyp(b.p[0]-l[0],b.p[1]-l[1])<l[2]+b.R+3)){b.awake=true;b.stuck=false}if(u>=1)chair.go=null}

// ================= a new start =================
function deal(){
 P3.run(null);bits=[];blobs.length=0;kid.throw_=null;kid.queue=[];wetH.fill(0);Object.assign(wet,{thrown:0,dirty:true});Object.assign(pads,{on:{ml:0,bits:0},fresh:2,used:[],n:1});held=null;seated.on=false
 Object.assign(st,{busy:false,ended:false,time:0,throws:0,satOn:0,squashed:0,lucky:0,wetSteps:0,sits:0,strokes:0,picks:0,misses:0,handed:0,swaps:0,spent:{},forced:0,joints:0,hits:{},log:[],gaveUp:[],what:'Waiting',reach:0})
 Object.assign(chair,{x:-60+(rnd()-.5)*160,y:(rnd()-.5)*140,a:(rnd()-.5)*26,go:null,moving:false});pose=copy(SIT_);poseTo=null;who.pose_(pose);poseDirty=true
 set.gait='Trot';set.rate=GAITS.Trot.rate;set.step=14;set.height=34;set.stance=0;P3.teleport(...KPRE)
 tool.cradle=tool.claw=null;const h=sim.h,p0=sim.pose.slice();sim.h=.3;for(const k of ['brush','wiper']){const q=toolQ(...KIT[k].p,k==='brush'?1:3);tool.at[k]=mul(mul(move(KS[0],KS[1],.3),turnZ(KS[2])),frames(0,q)[2])}sim.h=h
 bot.visible=false;const l=['peas','crumbs',...(rnd()<.8?['spoon']:['yoghurt']),...FOOD.filter(()=>rnd()<.62)];if(l.length<6)l.push('peas','toast','pasta');for(const k of l){release(plan_(k));for(let t=0;t<.7;t+=TICK)world_(TICK)}for(let t=0;t<4;t+=TICK)world_(TICK);bot.visible=true
 // nothing lands on the robot or on its tools while the scene is being set
 bits=bits.filter(b=>{const u=toBody(KPRE,b.p);return !(b.where==='floor'&&Math.abs(u[0])<150&&Math.abs(u[1])<140)&&hyp(b.p[0]-KS[0],b.p[1]-KS[1])>210})
 for(let j=0;j<NJ;j++)for(let i=0;i<NI;i++){const k=j*NI+i;if(wetH[k]){const x=GX0+i*CELL,y=GY0+j*CELL;if(hyp(x-KS[0],y-KS[1]-60)<340)wetH[k]=0}}
 st.throws=l.length;survey();nav.build();phase(-1);bitsDirty=true;st.total=bits.length
 const c=k=>bits.filter(b=>b.k===k).length;say(st.throws+' throws so far: '+[['pea',c('pea')],['piece of pasta',c('pasta')],['crumb',c('crumb')]].filter(x=>x[1]).map(([n,k])=>plural(k,n)).join(', ')+(c('toast')+c('banana')?', '+[['toast crust',c('toast')],['slice of banana',c('banana')]].filter(x=>x[1]).map(([n,k])=>plural(k,n)).join(', '):'')+', '+wet.ml.toFixed(0)+' ml of yoghurt'+(c('spoon')?' and a spoon':'')+'. Press Clean up.')
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
// ---- every tick
const wasUp=[false,false,false,false]
function world_(dt){
 rolling=[...chairLegs(6).map(c=>[...c,HC.seat,1]),...tableLegs.map(p=>[...p,25,700]),...seatLegs.map(p=>[...p,14,430]),...shoes.map(s=>[...s,70])]
 let any=false;for(const b of bits)if(b.awake&&(b.where==='floor'||b.where==='air')){stepBit(b,dt);any=true}if(any){apart();bitsDirty=true}stepBlobs(dt)
}
app.tick=dt=>{
 if(st.busy){st.time+=dt;st.spent[st.what]=(st.spent[st.what]||0)+dt}chairStep(dt);moveBody(dt);kidStep(dt);headStep(dt);if(tool.claw==='brush')brushPush(dt);else if(tool.claw==='wiper')padWipe(dt);world_(dt)
 for(const b of bits)if(b.where==='tray'&&b.fallTo!==undefined){b.fv+=9810*dt;b.rel[2]-=b.fv*dt;const k=1-Math.exp(-dt*14);b.rel[0]+=(b.slot[0]-b.rel[0])*k;b.rel[1]+=(b.slot[1]-b.rel[1])*k;if(b.rel[2]<=b.fallTo){b.rel[2]=b.fallTo;b.fv=0}bitsDirty=true}
 // feet: what do they come down on
 for(let i=0;i<4;i++){const up=sim.air[i]||sim.arm&&sim.arm.leg===i;if(!up&&wasUp[i]){const f=sim.feet[i];if(wet.at(f[0],f[1])>.05)st.wetSteps++;for(const b of bits)if(b.where==='floor'&&!b.stuck&&b.k!=='mush'){const d=hyp(b.p[0]-f[0],b.p[1]-f[1]);if(d<5&&b.k==='pea')squash(b);else if(d<9+b.R*.6){const u=d>.1?[(b.p[0]-f[0])/d,(b.p[1]-f[1])/d]:[1,0];b.p[0]=f[0]+u[0]*(9+b.R*.6);b.p[1]=f[1]+u[1]*(9+b.R*.6);bitsDirty=true}}}wasUp[i]=up}
 if(++st.n%12===0){                                        // for the tests: joints inside their limits, nothing of the robot inside furniture or the person
  {const w=sim.q.findIndex((q,i)=>!allowed(i,q)||sim.bad[i]);if(w>=0){st.joints++;if(st.log.length<6&&!st.log.some(l=>l[0]==='joint'&&l[1]===st.what))st.log.push(['joint',st.what,w,sim.q[w].map(Math.round),!!sim.arm])}}
  const f=P3.legFrames(),P=audit.posts||(audit.posts=[]);if(st.n%48===0||!P.length)audit.posts=[...chairLegs(40),...tableLegs.map(p=>[...p,20]),...seatLegs.map(p=>[...p,14]),...shoes.map(s=>[s[0],s[1],s[2]-3])]
  f.forEach((m,i)=>{for(const o of [at(m[2],i<2?[66,0,0]:foot[i].p),at(m[1],[C.FEM,0,0])]){if(o[2]>120)continue;for(const c of audit.posts)if(hyp(o[0]-c[0],o[1]-c[1])<c[2]+4){const k='leg '+i+' '+st.what;st.hits[k]=(st.hits[k]||0)+1}}})
  if(head.on&&head.z<40)for(const c of audit.posts)if(hyp(head.x-c[0],head.y-c[1])<c[2]+6){const k='tool '+st.what;st.hits[k]=(st.hits[k]||0)+1}
 }
}
const audit={}
const thingAt=b=>mul(move(b.p[0],b.p[1],b.p[2]),turnZ(b.yaw))
const report=()=>({what:st.what,busy:st.busy,t:Math.round(st.time),total:st.total,left:LEFT(),pan:bits.filter(b=>b.where==='pan').length,tray:cupN(),lucky:st.lucky,pad:bits.filter(b=>b.where==='pad').length,ml:+wet.ml.toFixed(2),cm2:Math.round(wet.area),places:wet.places,pads:pads.n,sits:st.sits,picks:st.picks,miss:st.misses,handed:st.handed,swaps:st.swaps,squashed:st.squashed,wetSteps:st.wetSteps,forced:st.forced,joints:st.joints,hits:st.hits,log:st.log.slice(0,6),spent:Object.entries(st.spent).map(([k,v])=>k+' '+Math.round(v)).join(', ')})
// ================= drawing =================
const look={},hideWall=e=>e[1]>890
/** A family breakfast corner. Sideboard, table, chair, high chair and tool mat stand where the plan has them; all the rest hangs on the walls or stands outside the robot's floor. */
function room(){
 const Q=DECOR,K=DECOR_KITCHEN,W=901,X0=-1712,X1=1712,S0=-3900,PINE='#c99a62',BLUE='#6f9ab0',north=e=>e[1]>W-10
 // linoleum tiles in two quiet colours, so that food shows
 {const g=[[],[]],y1=W;for(let i=-6;i<6;i++)for(let j=-14;j<4;j++){const a=Math.max(X0,i*300+1),b=Math.min(X1,(i+1)*300-1),c=j*300-4,d=Math.min((j+1)*300-6,y1);if(b-a>4&&d-c>4)g[(i+j)&1].push(box([a,c,-6],[b,d,0]))}
  put(box([X0-20,S0-400,-12],[X1+20,W+20,-.5]),{color:'#a9b1a9',mat:'concrete',cast:false});put(merge(g[0]),{color:'#ece6d4',mat:'stone',rough:.34,cast:false});put(merge(g[1]),{color:'#b9cbc6',mat:'stone',rough:.34,cast:false})}
 const wall={h:2500,color:'#f2d891',panel:900,panelColor:'#f7f2e6'}
 Q.wall({...wall,from:[X1,W],to:[X0,W],hide:north});Q.wall({...wall,from:[X0,W],to:[X0,S0]});Q.wall({...wall,from:[X1,S0],to:[X1,W],openings:[{a:3100,b:3920,z0:0,z1:2034}]})
 // the sideboard under a plate shelf
 const [bx0,by0,bx1,by1]=BOARD,Z=780,cx=(bx0+bx1)/2;Q.cabinet({at:[cx,by1-136,0],w:bx1-bx0-20,d:262,h:Z,color:PINE,front:BLUE,knob:'brass',rows:[['d','d','d'],['c','c','c']],split:[.26,.74],legs:38})
 K.toaster({at:[bx0+190,by0+150,Z],color:'#d95f4c',toast:true,turn:-8});Q.bowl({at:[cx+20,by0+130,Z],r:112,h:66,color:'#f2ead8',fruit:true})
 for(const [k,c,l] of [[0,'#e0b13f','wood'],[1,'#7fae9d','wood'],[2,'#e08a72','wood']])K.canister({at:[bx1-250+k*92,by0+190,Z],r:40-k*2,h:124-k*20,color:c,lid:l})
 K.shelf({at:[cx,W,1330],w:800,d:190,color:PINE,bracket:'wood'});K.plates({at:[cx-300,W-100,1358],n:5,r:84,color:['#f2ead8','#6f9ab0','#f2ead8','#e0b13f','#f2ead8']});K.jug({at:[cx-110,W-100,1358],h:170,color:'#f2ead8',rim:BLUE,turn:-140});K.bowls({at:[cx+60,W-100,1358],n:4,r:62,colors:['#e08a72','#f2ead8','#7fae9d','#e0b13f']});Q.plant({at:[cx+250,W-100,1358],h:230,r:56,kind:'trailing',seed:3,color:'#f2ead8',potMat:'ceramic',trail:180})
 // mugs on hooks under it
 {const C=['#e08a72','#6f9ab0','#e0b13f','#7fae9d'];C.forEach((c,k)=>Q.piece({at:[cx-250+k*165,W-96,1240]},to=>{to(Q.M.brass,tube([[0,0,88],[0,0,72],[0,8,64],[0,14,72]],2.4,6));to({color:c,mat:'ceramic'},P3.moved(merge([Q.lathe(0,0,[[0,0],[30,0],[36,5],[38,72],[36,74],[33,70],[31,10],[0,8]],26),tube([[36,0,60],[56,0,56],[58,0,30],[36,0,18]],5,8)]),mul(move(0,8,58),mul(turnZ(90),mul(DECOR.turnY(-96),move(-58,0,-38))))))}))}
 // the dining table, laid for breakfast
 Q.piece({},to=>{const z=TABLE.z,w=Q.wood(PINE,Q.X),v=Q.wood(DECOR.shade(PINE,-.06),Q.Z);to(w,roundBox([TABLE.x0,TABLE.y0,z-28],[TABLE.x1,TABLE.y1,z],9,3),box([TABLE.x0+52,TABLE.y0+34,z-108],[TABLE.x1-52,TABLE.y0+52,z-26]),box([TABLE.x0+52,TABLE.y1-52,z-108],[TABLE.x1-52,TABLE.y1-34,z-26]));to(Q.wood(PINE,Q.Y),box([TABLE.x0+34,TABLE.y0+52,z-108],[TABLE.x0+52,TABLE.y1-52,z-26]),box([TABLE.x1-52,TABLE.y0+52,z-108],[TABLE.x1-34,TABLE.y1-52,z-26]))
  to(v,...tableLegs.map(([x,y])=>K.loft([K.rrect(x,y,34,34,7,0),K.rrect(x,y,36,36,8,24),K.rrect(x,y,50,50,8,z-190),K.rrect(x,y,50,50,8,z-26)],true,true)));const d={color:DECOR.shade(PINE,-.45),mat:'paint'};to(d,...[.25,.5,.75].map(u=>box([TABLE.x0+8,TABLE.y0+440*u-.8,z-.2],[TABLE.x1-8,TABLE.y0+440*u+.8,z+.15])));to(Q.wood(DECOR.shade(PINE,.05),Q.X),roundBox([780,TABLE.y0+28,z-98],[1010,TABLE.y0+44,z-36],3,1));to(Q.M.brass,P3.moved(Q.lathe(0,0,[[0,0],[6,0],[6,10],[13,16],[13,22],[0,25]],16),K.out(895,TABLE.y0+28,z-66)))})
 {const z=TABLE.z,mat_=(x,y,a)=>Q.piece({at:[x,y,z],turn:a},to=>{to({color:'#dfe6d6',mat:'linen'},roundBox([-205,-140,0],[205,140,2.6],1.2,1));for(const e of [-128,-120,120,128])to({color:'#6f9ab0',mat:'linen'},box([-204,e-1.6,2.5],[204,e+1.6,3]))})
  mat_(905,575,0);mat_(545,640,0);K.toastPlate({at:[880,560,z+3],color:'#f7f1e4',turn:14});K.eggCup({at:[1010,505,z+3],color:'#6f9ab0'});K.cutlery({at:[1022,610,z+3],list:['knife','spoon'],turn:4});Q.mug({at:[790,672,z],r:38,h:86,color:'#e08a72',drink:'#5a3a22',turn:35})
  K.fullBowl({at:[545,640,z+3],r:70,h:52,color:'#6f9ab0',fill:'#f0e6d0',bits:['#a8405a','#4a5f8c','#c9933f']});K.napkin({at:[720,540,z],color:'#7fae9d',w:140,d:108,turn:4});K.jug({at:[640,790,z],h:176,color:'#f7f1e4',rim:BLUE,fill:'#e9962e',turn:-120});K.glass({at:[1080,690,z],r:31,h:98,drink:'#ec9a2c',level:.72});K.glass({at:[450,760,z],r:31,h:98,drink:'#ec9a2c',level:.6})
  K.loaf({at:[1225,560,z],turn:-14,board:'#a8774a'});K.jar({at:[930,775,z],r:33,h:78,fill:'#8c1f2c',lid:'#d95f4c'});K.jar({at:[1010,800,z],r:31,h:86,fill:'#c9822a',lid:'#e0b13f'});Q.flowers({at:[1345,775,z],h:330,color:'#f2ead8',c:['#e0b13f','#f7f1e4','#e08a72'],n:12,seed:3})
  Q.piece({at:[800,790,z]},to=>{to({color:'#f7f1e4',mat:'ceramic'},K.loft([K.rrect(0,0,150,96,18,0),K.rrect(0,0,164,110,20,8),K.rrect(0,0,162,108,20,10),K.rrect(0,0,140,86,14,5)],true,true));to({color:'#f3d879',mat:'porcelain',rough:.35},roundBox([-52,-28,6],[30,28,44],4,2),P3.moved(roundBox([-4,-27,0],[4,27,36],2,1),mul(move(42,0,8),DECOR.turnY(38))))})}
 // the grown-up's chair, its back on the east side
 Q.piece({at:[...SEAT,0],turn:-90},to=>{const H=SEATH,C='#8a5f3a',z_=Q.wood(C,Q.Z),y_=Q.wood(C,Q.Y);to(Q.wood(C,Q.Y),roundBox([-208,-208,H-30],[208,206,H-6],10,3));to({color:'#d98a5a',mat:'linen'},Q.puff([-196,-198,H-8],[196,184,H],8,2,3,1));to({color:'#f2ead8',mat:'linen'},Q.piping(-194,-196,194,182,H-5,20,2.6))
  to(z_,...[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>Q.taper(a*165,b*165,0,H-28,13,19,a*20,b*20)),...[-1,1].map(s=>tube([[s*172,172,H-24],[s*176,196,H+220],[s*170,226,H+430]],13,10)));to(y_,tube([[-178,-176,168],[-178,176,168]],8.5,8),tube([[178,-176,168],[178,176,168]],8.5,8));to(Q.wood(C,Q.X),tube([[-176,0,168],[176,0,168]],8.5,8),...[160,275,392].map((z,k)=>{const y=u=>184+z*.10+18*(1-u*u),L=[];for(let j=0;j<=12;j++){const u=j/6-1,h=k===2?34:22,x=u*172;L.push([[x,y(u)-7,H+z-h],[x,y(u)+7,H+z-h],[x,y(u)+7,H+z+h*(k===2?1+.35*(1-u*u):1)],[x,y(u)-7,H+z+h*(k===2?1+.35*(1-u*u):1)]])}return K.loft(L,true,true)}))})
 // window with a checked half curtain, a lamp over the table, a blackboard, drawings, a string of flags
 Q.window({at:[890,W,1120],w:900,h:960,bars:[2,2],view:'garden',seed:5,hide:north});Q.piece({at:[890,W-30,1600],cast:false,hide:north},to=>{to(Q.M.brass,cylinder([-470,0,22],[470,0,22],5,10));const g=[[],[]];for(const s of [-1,1]){const n=30,f=(u,z)=>{const x=s*(462-u*285);return [x,-6+10*Math.sin(u*46),z]};for(let i=0;i<n;i++)for(let j=0;j<9;j++){const a=i/n,b=(i+1)/n,z0=-440+j*50,z1=z0+50,p=[...f(a,z0),...f(b,z0),...f(b,z1),...f(a,z1)];g[(Math.floor(i/2)+j)%2].push({p,i:[0,1,2,0,2,3]})}}to({color:'#f7f2e6',mat:'cotton'},g[0]);to({color:'#e08a72',mat:'cotton'},g[1])})
 Q.plant({at:[610,W-52,1120],h:210,r:50,kind:'herb',seed:8,color:'#6f9ab0',potMat:'ceramic'});Q.plant({at:[1165,W-52,1120],h:170,r:48,kind:'succulent',seed:5})
 K.pendant({at:[905,560,1560],r:165,color:'#d95f4c',cord:940,style:'dome',on:true});scene.lamps.push({p:[905,560,1500],color:'#ffd9a0',power:.55,reach:1500})
 Q.piece({at:[-150,W,1190],cast:false,hide:north},to=>{const w=Q.wood(PINE,Q.X),c={color:'#f3efe4',mat:'paper'},L=(p,k=c,r=3)=>to(k,tube(p.map(([x,z])=>[x,-11.4,z]),r,5));to({color:'#33433f',mat:'paint',rough:.95},box([-290,-11,-210],[290,-4,210]));to(w,roundBox([-306,-20,-226],[306,0,-206],3,1),roundBox([-306,-20,206],[306,0,226],3,1),roundBox([-306,-20,-226],[-286,0,226],3,1),roundBox([286,-20,-226],[306,0,226],3,1),roundBox([-200,-44,-238],[200,0,-224],3,1))
  L([[-240,-150],[240,-150]]);L([[-190,-150],[-190,0],[-120,70],[-50,0],[-50,-150]]);L([[-140,-150],[-140,-70],[-100,-70],[-100,-150]]);L([[60,-150],[60,-60]],{color:'#8fc59a',mat:'paper'});L([...Array(13)].map((_,k)=>[60+58*Math.cos(k*.5236),-10+52*Math.sin(k*.5236)]),{color:'#8fc59a',mat:'paper'});L([...Array(13)].map((_,k)=>[205+34*Math.cos(k*.5236),130+34*Math.sin(k*.5236)]),{color:'#f0cf63',mat:'paper'});for(let k=0;k<7;k++){const a=Math.PI*(.75+k*.21);L([[205+46*Math.cos(a),130+46*Math.sin(a)],[205+66*Math.cos(a),130+66*Math.sin(a)]],{color:'#f0cf63',mat:'paper'})}
  to({color:'#f0cf63',mat:'paper'},cylinder([-60,-34,-219],[-10,-30,-219],5,8));to(c,cylinder([20,-32,-219],[66,-36,-219],5,8));to({color:'#e08a72',mat:'velvet'},roundBox([100,-42,-223],[170,-16,-200],5,2))})
 {const flag=[],C=['#e08a72','#f7f2e6','#6f9ab0','#e0b13f','#7fae9d'],P=u=>[-1680+u*1980,W-14,2230-240*4*u*(1-u)*.5];Q.piece({cast:false,hide:north},to=>{to({color:'#f7f2e6',mat:'cotton'},tube([...Array(30)].map((_,k)=>P(k/29)),2.6,5));for(let k=0;k<15;k++){const u=(k+.5)/15,a=P(u-.027),b=P(u+.027);to({color:C[k%5],mat:'cotton'},{p:[...a,...b,(a[0]+b[0])/2,W-22,(a[2]+b[2])/2-128],i:[0,2,1]})}})}
 const draw=(at,turn,w,h,c,hide)=>Q.piece({at,turn,cast:false,hide},to=>{to(Q.M.paper,box([-w/2,-2,-h/2],[w/2,-.5,h/2]));const L=(k,r,p)=>to({color:k,mat:'paper'},tube(p.map(([x,z])=>[x*w/2,-2.6,z*h/2]),r,5));if(c===0){L('#6f9ab0',5,[[-.8,-.5],[-.4,-.42],[0,-.5],[.4,-.42],[.8,-.5]]);L('#d95f4c',5,[[-.5,-.3],[.5,-.3],[.35,-.1],[-.35,-.1],[-.5,-.3]]);L('#5a4a3a',4,[[0,-.1],[0,.7]]);L('#e0b13f',5,[[.04,.65],[.5,0],[.04,0]])}else if(c===1){for(let k=0;k<6;k++){const a=k*1.047;L('#e08a72',5,[[.15*Math.cos(a),.25+.15*Math.sin(a)],[.5*Math.cos(a),.25+.4*Math.sin(a)]])}L('#e0b13f',9,[[-.05,.25],[.05,.25]]);L('#5f8f58',5,[[0,.05],[.05,-.8]]);L('#5f8f58',5,[[.03,-.5],[.35,-.3]])}else{for(const [x,s] of [[-.45,1],[.1,.72],[.52,.5]]){L('#43566e',4,[[x,-.7],[x,-.7+.75*s]]);L('#d95f4c',4,[...Array(9)].map((_,k)=>[x+.13*s*Math.cos(k*.785),-.7+.93*s+.11*s*Math.sin(k*.785)]));L('#43566e',4,[[x-.17*s,-.7+.45*s],[x+.17*s,-.7+.55*s]])}}to({color:'#8fc0d0',mat:'paper'},box([-22,-3,h/2-9],[22,-2,h/2+9]))})
 draw([360,W,1660],-3,190,250,0,north);draw([255,W,1330],4,180,230,1,north);Q.clock({at:[-150,W,1690],r:125,color:'#d95f4c',time:[8,20],hide:north});Q.picture({at:[cx-150,W,1840],art:'fruit',w:360,h:300,frame:'#f7f2e6',hide:north});Q.picture({at:[cx+230,W,1820],art:'leaf',w:260,h:340,frame:PINE,hide:north})
 // east wall: glazed garden door, coats for big and small; west wall: a measuring strip, books, a low window
 Q.door({at:[X1,-390,0],turn:-90,w:812,open:0,glazed:true,view:'garden',color:'#f7f2e6',handle:'brass'})
 Q.piece({at:[X1,360,0],turn:-90,cast:false},to=>{to(Q.wood(PINE,Q.X),roundBox([-290,-24,1500],[290,0,1580],6,2));for(let k=0;k<5;k++)to(Q.M.brass,tube([[-230+k*115,-20,1530],[-230+k*115,-54,1520],[-230+k*115,-64,1546]],5,8))
  const coat=(x,z,l,w,c,m)=>to({color:c,mat:m},Q.sheet(34,26,(u,v)=>{const a=(u-.5)*Math.PI*1.02,q=(.32+.68*Math.min(1,v*3))*w,d=34+26*Math.min(1,v*2);return [x+Math.sin(a)*q,-14-Math.cos(a)*d-7*Math.sin(u*30)*v,z-v*l+10*Math.cos(a*3)*v]}));coat(-175,1520,860,120,'#4f7388','denim');coat(75,1520,470,82,'#e0b13f','cotton');coat(235,1520,430,60,'#d95f4c','knit')})
 Q.piece({at:[X0,520,0],turn:90,cast:false},to=>{to(Q.wood(PINE,Q.Z),roundBox([-55,-8,560],[55,0,1700],3,1));for(let k=0;k<11;k++){to({color:'#5a4433',mat:'paper'},box([-54,-8.6,600+k*100],[k%5?-24:0,-8,603+k*100]))}for(const [z,c] of [[760,'#d95f4c'],[930,'#6f9ab0'],[1160,'#7fae9d']])to({color:c,mat:'paper'},{p:[54,-8.8,z-13,54,-8.8,z+13,16,-8.8,z],i:[0,2,1]})})
 Q.window({at:[X0,-560,1000],turn:90,w:900,h:1050,bars:[2,2],view:'garden',seed:3,curtains:'#f7f2e6',closed:.12,drop:-130});Q.picture({at:[X0,170,1500],turn:90,art:'abstract',w:330,h:420,frame:PINE,colors:['#e08a72','#e0b13f','#6f9ab0','#7fae9d']})
 // toys outside the robot's floor
 Q.basket({at:[-1500,-1780,0],r:170,h:230,color:'#c8a064'});Q.piece({at:[-1500,-1780,150]},to=>{to({color:'#e0b13f',mat:'gloss'},cushion([60,20,50],[70,70,70],1,1,16));to({color:'#6f9ab0',mat:'velvet'},cushion([-60,40,44],[62,54,60],1,1,14),cushion([-66,16,112],[40,38,38],1,1,12),cushion([-98,16,146],[14,8,14],1,1,8),cushion([-36,16,146],[14,8,14],1,1,8));to({color:'#d95f4c',mat:'paint'},roundBox([-20,-90,40],[44,-26,104],5,2))});Q.plant({at:[1540,-1760,0],h:1050,r:125,kind:'monstera',color:'#e08a72',seed:6})
 scene.panes={u:-700,z:900,w:1100,h:1250,far:2400,cols:2,rows:2,k:.45}
 // the tool mat, the box for used pads and the dish with clean ones
 {const m=mul(move(KS[0],KS[1],0),turnZ(90)),g=[];for(const s of Object.values(KIT))g.push(s.p);const xs=g.map(p=>p[0]),ys=g.map(p=>p[1]),a=[Math.min(...xs)-46,Math.min(...ys)-46],b=[Math.max(...xs)+48,Math.max(...ys)+44],mx=(a[0]+b[0])/2,my=(a[1]+b[1])/2;put(K.loft([K.rrect(mx,my,b[0]-a[0],b[1]-a[1],16,0),K.rrect(mx,my,b[0]-a[0]-1,b[1]-a[1]-1,16,1.2),K.rrect(mx,my,b[0]-a[0]-3,b[1]-a[1]-3,15,1.4)],true),{color:'#3e6470',mat:'rubber',model:m,cast:false});put(tube(K.rrect(mx,my,b[0]-a[0]-14,b[1]-a[1]-14,11,1.2),1,4,true),{color:'#8fb4bd',mat:'rubber',model:m,cast:false})
  const fr=(s,w,d,h,o)=>{const M=mul(mul(m,move(s.p[0],s.p[1],0)),turnZ(s.a));put(K.loft([K.rrect(0,0,2*w-3,2*d-3,7,1),K.rrect(0,0,2*w,2*d,8,3),K.rrect(0,0,2*w,2*d,8,h-.6),K.rrect(0,0,2*w-1,2*d-1,7.5,h),K.rrect(0,0,2*w-4,2*d-4,6,h),K.rrect(0,0,2*w-5,2*d-5,6,h-1),K.rrect(0,0,2*w-5,2*d-5,6,3)],true,true),{...o,model:M});return M}
  look.usedM=fr(KIT.used,29,38,13,{color:'#d95f4c',mat:'plastic',rough:.3});look.freshM=fr(KIT.fresh,28,37,9,{color:'#f4f2ea',mat:'ceramic'})}
}
/** The high chair and the child, in the frame of the chair. */
function highchair(){
 const Q=DECOR,Kt=DECOR_KITCHEN,parts=[],B=(g,o)=>{const p=put(g,o);parts.push(p);return p},leg=k=>[[(k&1?1:-1)*HC.foot[0],(k&2?1:-1)*HC.foot[1],0],[(k&1?1:-1)*HC.top[0],(k&2?1:-1)*HC.top[1],HC.seat]],BEECH='#d9b27a',wood=Q.wood(BEECH,Q.Z),white={color:'#f6f3ea',mat:'plastic',rough:.28},pad={color:'#6f9ab0',mat:'cotton'},S=HC.seat
 const on=(k,z)=>{const [a,b]=leg(k);return mix(a,b,z/S)}
 B(merge([0,1,2,3].map(k=>{const [a,b]=leg(k),L=[];for(const [u,r] of [[0,.84],[.02,.9],[.5,1],[.94,1],[1,.96]]){const c=mix(a,b,u);L.push([...Array(14)].map((_,j)=>{const t=j/14*2*Math.PI;return [c[0]+HC.r*r*Math.cos(t),c[1]+HC.r*r*Math.sin(t),c[2]]}))}return Kt.loft(L,true,true)})),wood)
 B(merge([tube([on(0,265),on(2,265)],8,10),tube([on(1,265),on(3,265)],8,10),tube([on(2,300),on(3,300)],8,10),...[-1,1].map(s=>tube([[s*150,-156,HC.rest],[s*158,-140,S-20]],8,10))]),wood)
 B(merge([roundBox([-168,-262,HC.rest-8],[168,-150,HC.rest+8],7,3),...[-1,1].map(s=>roundBox([s*165-10,-140,HC.tray-40],[s*165+10,-90,HC.tray-6],5,2))]),Q.wood(BEECH,Q.X))
 B(merge([...Array(7)].map((_,k)=>roundBox([-140,-248+k*14,HC.rest+7.4],[140,-243+k*14,HC.rest+9],.8,1))),{color:'#5b6b67',mat:'rubber'})
 B(merge([0,1,2,3].map(k=>{const [x,y]=leg(k)[0];return Q.lathe(x,y,[[0,0],[17,0],[18,3],[17.4,15],[15.4,18]],18)})),{color:'#5b6b67',mat:'rubber'})
 // steel screws where the wood meets the seat, and the ribs one sees from below
 B(merge([0,1,2,3].flatMap(k=>{const [x,y]=on(k,S-26);return [P3.moved(Q.lathe(0,0,[[0,0],[6.5,0],[6.5,2],[4,3.5],[0,3.6]],14),mul(move(x+(k&1?1:-1)*(HC.r-1),y,S-26),DECOR.turnY(k&1?90:-90)))]})),Q.M.steel)
 B(merge([Kt.loft([Kt.rrect(0,1,300,262,40,S-22),Kt.rrect(0,1,322,284,44,S-14),Kt.rrect(0,1,336,298,46,S-4),Kt.rrect(0,1,336,298,46,S+8),Kt.rrect(0,1,328,290,44,S+15),Kt.rrect(0,1,312,274,40,S+16)],true,true),...[-90,-30,30,90].map(x=>roundBox([x-3,-112,S-29],[x+3,112,S-20],2,1)),...[-1,1].flatMap(a=>[-1,1].map(b=>Q.lathe(a*150,b*132,[[0,S-34],[23,S-34],[25,S-30],[25,S-6],[0,S-6]],20)))]),white)
 // the shell: a back that curves round to the arms, with a rolled edge and a soft lining
 {const n=34,m=9,F=(i,j,o=0)=>{const t=(-8+196*i/n)*D,z=S+10+(j/m)*(120+190*Math.pow(Math.max(0,Math.sin(t)),1.6)),f=1+.05*j/m;return [Math.cos(t)*(158*f+o),Math.sin(t)*(140*f+o)-4,z]},side=o=>{const P=[],I=[];for(let j=0;j<=m;j++)for(let i=0;i<=n;i++)P.push(...F(i,j,o));for(let j=0;j<m;j++)for(let i=0;i<n;i++){const a=j*(n+1)+i;I.push(a,a+1,a+n+1,a+1,a+n+2,a+n+1)}const g={p:P,i:I};g.n=P3.normals(P,I);return g};B(merge([side(4),side(-4)]),white)
  const e=[];for(let i=0;i<=n;i++){const t=(-8+196*i/n)*D;e.push([Math.cos(t)*166,Math.sin(t)*147-4,S+10+120+190*Math.pow(Math.max(0,Math.sin(t)),1.6)])}B(tube(e,8,10),{color:'#e08a72',mat:'plastic',rough:.3})
  B(Q.sheet(40,22,(u,v)=>{const i=n*(.24+.52*u),q=F(i,m*(.10+.80*v)),e=Math.min(1,Math.min(u,1-u,v,1-v)*9),k=6+15*Math.sqrt(e)-4*Math.pow(Math.abs(Math.sin(v*Math.PI*4)),6)*e,t=(-8+196*i/n)*D;return [q[0]-Math.cos(t)*k,q[1]-Math.sin(t)*k,q[2]]}),pad)
  B(Q.puff([-120,-124,S+15],[120,118,S+27],10,4,5,1),pad)
  const dots=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++){const i=n*(.24+.52*(a+.5+(b%2)*.25)/4.3),q=F(i,m*(.10+.80*(b+.5)/4)),t=(-8+196*i/n)*D,k=21;dots.push(cushion([q[0]-Math.cos(t)*k,q[1]-Math.sin(t)*k,q[2]],[Math.abs(Math.sin(t))*8+1.4,Math.abs(Math.cos(t))*8+1.4,8],1,1,8))}B(merge(dots),{color:'#f6f3ea',mat:'cotton'})}
 // the tray: a shallow dish with a round rim and two catches
 {const y=-228,T=HC.tray,cup=[128,-300,27];B(merge([Kt.loft([Kt.rrect(0,y,372,212,34,T-18),Kt.rrect(0,y,400,238,40,T-13),Kt.rrect(0,y,412,248,42,T-3),Kt.rrect(0,y,412,248,42,T+3),Kt.rrect(0,y,406,242,40,T+6),Kt.rrect(0,y,398,234,38,T+6),Kt.rrect(0,y,390,226,36,T+2),Kt.rrect(0,y,378,214,32,T-1.4),Kt.rrect(0,y,366,202,28,T-2)],true,true),ring([cup[0],cup[1],T-1],cup[2],2.4,[0,0,1],30)]),{...white,rough:.2});B(merge([-1,1].map(s=>roundBox([s*96-20,-352,T-24],[s*96+20,-338,T-8],4,2))),{color:'#e08a72',mat:'plastic'})
  // a beaker with two handles stands in its ring
  B(merge([Q.lathe(cup[0],cup[1],[[0,T-1],[20,T-1],[23,T+2],[26,T+56],[0,T+56]],28),...[-1,1].map(s=>tube([[cup[0]+s*24,cup[1],T+46],[cup[0]+s*42,cup[1],T+42],[cup[0]+s*42,cup[1],T+20],[cup[0]+s*22,cup[1],T+12]],3.6,8))]),{color:'#e0b13f',mat:'plastic',rough:.25});B(merge([Q.lathe(cup[0],cup[1],[[27.5,T+53],[28,T+56],[27,T+64],[14,T+68],[0,T+69]],28),roundBox([cup[0]-9,cup[1]+4,T+64],[cup[0]+9,cup[1]+14,T+84],4,2)]),{color:'#f6f3ea',mat:'plastic',rough:.3})
  B(Q.lathe(0,-232,[[0,T-1],[50,T-1],[52,T+1],[44,T+3],[52,T+14],[60,T+25],[58.5,T+27.5],[55.5,T+26],[46,T+10],[0,T+7]],40),{color:'#7fae9d',mat:'plastic',rough:.32})
  // fruit purée with a swirl, a skin of its own and a few spots beside the bowl
  B(merge([Q.sheet(56,16,(u,v)=>{const a=u*2*Math.PI,r=v*53,w=Math.sin(a*2-r*.26)*2.6*Math.sin(v*Math.PI)+Math.sin(a*5+r*.2)*.5;return [Math.cos(a)*r,-232+Math.sin(a)*r,T+19.5+w+2.4*(1-v)]}),...[[-74,-196,7],[-81,-205,3.6],[62,-296,8],[73,-289,3.4],[-60,-300,5]].map(([x,q,r])=>cushion([x,q,T-1.6],[r,r*.8,1.7],1,1,12))]),{color:'#e79ab0',mat:'porcelain',rough:.24})
  const pea=[],pen=[],cr=[];for(const [x,q] of [[-120,-200],[-96,-262],[96,-246],[92,-182],[-132,-288]])pea.push(cushion([x,q,T+2.2],[4.2,4.2,4],1,1,10));for(const [x,q,a] of [[130,-205,30],[-108,-180,70]])pen.push(P3.moved(penne(),mul(move(x,q,T+3),mul(turnZ(a),scale_(19,5,5)))));for(let k=0;k<16;k++){const a=k*2.4;cr.push(P3.moved(crumb_(k),mul(move(-100+Math.cos(a)*(8+k*3.4),-236+Math.sin(a)*(6+k*2.6),T-.6),scale_(2.1,1.9,1.6))))}B(merge(pea),{color:TINT_.pea,mat:'gloss',rough:.3});B(merge(pen),{color:TINT_.pasta,mat:'porcelain',rough:.42});B(merge(cr),{color:TINT_.crumb,mat:'terracotta'})}
 // the child: one smooth surface each for the romper, the skin, the hair and the bib
 const M=move(0,14,S+14),{skin,bone,blend}=FIG,K=(g,o)=>{const p=put(g,o);p.kid=true;p.local=M;parts.push(p);return p},SUIT='#e3ad4c',SKIN={color:'#e8b896',mat:'skin'}
 const both=f=>[f(1),f(-1)],soft=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)},body=blend([bone([0,6,56],[0,8,150],78,66),bone([0,8,150],[0,4,196],66,50),...both(s=>bone([s*38,-10,42],[s*66,-138,38],46,33)),...both(s=>bone([s*66,-138,38],[s*62,-172,-78],33,25)),...both(s=>bone([s*30,2,196],[s*62,-4,202],38,33))],22)
 // soft folds at the hips, the knees and round the shins
 const suit=p=>{const [x,y,z]=p,a=Math.abs(x);return body(p)+1.5*Math.sin(y*.17+z*.06+a*.05)*soft(-40,-90,y)*soft(10,40,z)+1.8*Math.sin(z*.24+y*.05)*soft(30,-10,z)*soft(-100,-130,y)+1.3*Math.sin(z*.13+x*.07)*soft(60,90,z)*soft(200,170,z)}
 K(skin(suit,[-130,-215,-120],[130,110,250],7),{color:SUIT,mat:'cotton'})
 K(merge([...both(s=>{const L=[];for(let k=0;k<5;k++)L.push(ring([s*62,-170.5-(k-2)*.9,-66-k*4.4],25.6,2.3,P3.norm([-s*.03,-.28,-1]),22));return merge(L)}),...[0,1,2].map(k=>ring([0,4,212+k*4],39-k*2,2.6,[0,0,1],26))]),{color:'#f6f3ea',mat:'knit'})
 {const foot=FIG.skin(FIG.blend([FIG.bone([0,14,0],[0,-26,-4],21,18),FIG.bone([0,18,4],[0,14,22],19,20)],10),[-30,-52,-32],[30,42,46],6);K(merge(both(s=>P3.moved(foot,mul(move(s*62,-184,-104),turnZ(s*5))))),{color:'#f6f3ea',mat:'knit'})}
 K(merge(both(s=>roundBox([s*62-13,-205,-128],[s*62+13,-170,-124],3,1))),{color:'#6f9ab0',mat:'rubber'})
 // the straps: over the shoulders, round the waist and between the legs, with a buckle
 /** The point of the front of the body at sideways place x and height z, off mm in front of the cloth. */
 const front=(x,z,off,y0=-150)=>{let y=y0;for(let k=0;k<14;k++){const d=suit([x,y,z])-off;if(Math.abs(d)<.25)break;y+=clamp(d,-14,14)*.85;if(y>30)break}return [x,y,z]}
 const band=(n,w,c,off=5)=>Q.sheet(n,4,(u,v)=>{const [x,z,dx,dz]=c(u),e=(v-.5)*2,p=front(x+dx*w*e,z+dz*w*e,off*(1-.55*Math.pow(Math.abs(e),4)));return p})
 K(merge([...both(s=>band(16,10,u=>[s*(50-u*13),228-u*150,1,0])),band(26,10,u=>[(u-.5)*150,72+Math.abs(u-.5)*8,0,1]),band(6,11,u=>[0,70-u*34,1,0])]),{color:'#3f5a68',mat:'denim'})
 // the bib: soft silicone with a rolled edge and a pocket that catches what falls
 const mouth=p=>front(p[0],p[1],9.5),BIB={color:'#7fae9d',mat:'plastic',rough:.5},disc_=(cx,cz,rx,rz,off,z1=1e9)=>Q.sheet(36,9,(u,v)=>{const a=u*2*Math.PI,x=cx+Math.cos(a)*rx*v,z=Math.min(z1,cz+Math.sin(a)*rz*v);return front(x,z,off(v,z),-190)})
 K(merge([disc_(0,150,63,59,v=>8.5-5*Math.pow(v,10)),tube([...Array(29)].map((_,k)=>{const a=k/28*2*Math.PI;return mouth([Math.cos(a)*61,150+Math.sin(a)*57])}),3,8,true),disc_(0,126,57,38,(v,z)=>10+24*Math.sin(clamp((z-88)/36,0,1)*1.571)*(1-Math.pow(v,6)),126),tube([...Array(13)].map((_,k)=>{const x=(k/6-1)*55;return front(x,126,10+24*(1-Math.pow(Math.abs(x)/57,6)),-190)}),2.6,8)]),BIB)
 K(merge([[-26,176],[0,186],[26,176],[-13,158],[13,158]].map(([x,z])=>{const q=mouth([x,z]);return cushion(q,[4.6,1.4,4.6],1,1,10)})),{color:'#f6f3ea',mat:'plastic',cast:false});K(merge([[14,140,8],[25,133,4],[-30,146,5]].map(([x,z,r])=>{const q=mouth([x,z]);return cushion([q[0],q[1]-.6,q[2]],[r,2,r*.8],1,1,10)})),{color:'#e79ab0',mat:'porcelain',cast:false})
 const hd=(g,o)=>{const p=K(g,o);p.head=true;return p},HZ=318,headF=blend([p=>(hyp(p[0]/.97,p[1]/.98,(p[2]-HZ)/1.02)-86)*.97,...both(s=>bone([s*35,-46,HZ-38],[s*31,-52,HZ-30],34,33)),bone([0,-62,HZ-52],[0,-66,HZ-54],24,22),bone([0,4,HZ-110],[0,0,HZ-70],36,42)],16),nose=blend([bone([0,-83,HZ-8],[0,-90,HZ-17],5,7.5),...both(s=>bone([s*6,-86,HZ-20],[s*6.6,-85,HZ-21],4.6,4.6))],6)
 const ear=p=>{let d=1e9;for(const s of [1,-1]){const x=(p[0]*s-86)/.55,y=p[1]-7,z=p[2]-HZ+10,r=hyp(x,y,z*.78);d=Math.min(d,Math.max((r-17)*.6,-(hyp((p[0]*s-95)/.8,y+3,z*.8)-9.5)))}return d}
 const lips=both(s=>bone([0,-88.5,HZ-44],[s*15,-83,HZ-41.5],3.4,1.6)),low=both(s=>bone([0,-86.5,HZ-51],[s*11,-83.5,HZ-47],4,1.6)),smin2=(a,b,k)=>{const h=Math.max(k-Math.abs(a-b),0)/k;return Math.min(a,b)-h*h*k*.25}
 const face=p=>{let d=smin2(headF(p),nose(p),12);d=smin2(d,ear(p),7);if(p[1]<-30)for(const s of [1,-1]){const e=hyp((p[0]-s*31)/1.45,p[1]+90,(p[2]-HZ-4)/1.05)-10.5;const h=Math.max(8-Math.abs(d+e),0)/8;d=Math.max(d,-e)+h*h*2}return d}
 hd(skin(face,[-118,-115,190],[118,115,420],5.6),SKIN)
 const hairF=p=>Math.max(hyp(p[0],p[1]-9,p[2]-HZ-7)-90+1.5*Math.sin(Math.atan2(p[0],p[1]-20)*17+p[2]*.05),-(p[1]+30+Math.max(0,p[2]-HZ-26)*.95+Math.abs(p[0])*.12+4*Math.sin(p[0]*.16)))
 {const L=[];for(let k=0;k<17;k++){const x=-52+k*6.5,a=Math.sin(k*2.3)*.5;L.push(tube([[x*.7,-14+a*6,HZ+93-x*x*.012],[x*.9,-44,HZ+92-x*x*.016],[x+a*7,-66,HZ+74-x*x*.013+a*4]],3.2-Math.abs(k-8)*.12,6))}hd(merge([skin(hairF,[-110,-110,230],[110,120,430],7),...L,tube([[4,-6,HZ+92],[14,-16,HZ+108],[4,-30,HZ+112]],4.4,7),tube([[-4,0,HZ+92],[-16,-4,HZ+106],[-12,-20,HZ+114]],3.8,7)]),{color:'#7a4e30',mat:'fur'})}
 // eyes with lids and lashes
 hd(merge(both(s=>cushion([s*30.5,-73.6,HZ+4],[12.6,9.4,10.8],1,1,18))),{color:'#fbf8f2',mat:'porcelain',cast:false});hd(merge(both(s=>cushion([s*29.6,-81.4,HZ+3.4],[7,2.5,7.2],1,1,18))),{color:'#5b3a24',mat:'porcelain',cast:false});hd(merge(both(s=>cushion([s*29.3,-82.9,HZ+3.4],[3.8,1.6,4],1,1,14))),{color:'#15110f',mat:'porcelain',cast:false});hd(merge(both(s=>cushion([s*29.3-2.4,-84,HZ+6],[1.5,.9,1.5],1,1,8))),{color:'#ffffff',mat:'flat',emit:.5,cast:false})
 const lid=(s,k)=>[...Array(9)].map((_,j)=>{const a=(j/8-.5)*2.5;return [s*30.5+13.4*Math.sin(a),-81.8+2.6*Math.abs(Math.sin(a))**2*1.6,HZ+4+k*10.6*Math.cos(a)]});hd(merge(both(s=>merge([tube(lid(s,1),2.7,8),tube(lid(s,-.92),1.9,8)]))),SKIN);hd(merge(both(s=>merge([tube(lid(s,.92).map(([x,y,z])=>[x,y-1.6,z-.4]),1.1,6)]))),{color:'#4a2f20',mat:'fur',cast:false})
 hd(merge(both(s=>tube([[s*20,-85,HZ+27],[s*31,-82,HZ+30.5],[s*42,-74.5,HZ+26]],1.5,6))),{color:'#8f6242',mat:'fur',cast:false})
 hd(skin(blend([...lips,...low],2.4),[-24,-98,HZ-60],[24,-74,HZ-34],2),{color:'#cf7d6e',mat:'skin',rough:.4,cast:false});hd(merge([cushion([21,-85.5,HZ-47],[6,2.6,4.4],1,1,10),cushion([-24,-84,HZ-40],[4,2.4,3.4],1,1,10),cushion([4,-88,HZ-59],[4,2,3],1,1,8)]),{color:'#e79ab0',mat:'porcelain',cast:false})
 const sleeve=(a,b,ra,rb,seed)=>{const n=20,L=[];for(let k=0;k<=n;k++){const u=k/n,x=a+(b-a)*u,r=ra+(rb-ra)*u;L.push([...Array(18)].map((_,j)=>{const t=j/18*2*Math.PI,q=r+1.3*Math.sin(u*23+Math.sin(t)*2+seed)*Math.sin(u*Math.PI);return [x,Math.cos(t)*q,Math.sin(t)*q]}))}return Kt.loft(L,true,true)}
 const s=1,fingers=[[-9.5,18,5],[-3.4,22,5.4],[3,21,5.3],[9,17,4.8]];const hand=skin(blend([bone([KF*.52,0,0],[KF,0,0],15,13),bone([KF+2,0,0],[KF+16,-1,-1],14,14),...fingers.flatMap(([y,l,r])=>[bone([KF+18,y,-2],[KF+20+l*.55,y*1.12,-4],r+.8,r),bone([KF+20+l*.55,y*1.12,-4],[KF+18+l,y*1.12,-9],r,r-.8)]),bone([KF+4,s*13,-3],[KF+16,s*20,-7],6.6,5.6),bone([KF+16,s*20,-7],[KF+27,s*21,-10],5.6,4.8)],5),[KF*.4,-26,-28],[KF+52,34,22],3.6)
 look.arms=[0,1].map(k=>[put(merge([sleeve(0,KU,27,25,k),cushion([0,0,0],[28,28,28],1,1,14),cushion([KU,0,0],[25,25,25],1,1,14)]),{color:SUIT,mat:'cotton'}),put(merge([sleeve(0,KF*.62,24.5,22,k+2),...[0,1,2].map(j=>ring([KF*.63+j*4,0,0],19.5-j*.6,2.5,[1,0,0],22))]),{color:SUIT,mat:'cotton'}),put(hand,SKIN)])
 look.chair=parts
}
/** Two bones from the child's shoulder to its hand. */
function showKid(){
 const base=mul(move(chair.x,chair.y,0),turnZ(chair.a)),M=mul(base,move(0,14,HC.seat+14)),nod=Math.sin(kid.t*1.3)*1.5
 for(const p of look.chair)p.model=!p.kid?base:p.head?mul(mul(mul(M,move(0,2,215)),mul(turnZ(kid.turn),turnX(8+nod))),move(0,-2,-215)):M
 for(const k of [0,1]){const s=k?-1:1,S=[SH0[0]*s,SH0[1],SH0[2]],h=kid.hands[k];let d=P3.sub(h,S),l=P3.len(d),m=Math.min(l,KU+KF-1),n=P3.norm(d);l=Math.max(m,40);const x=(KU*KU-KF*KF+l*l)/(2*l),y=Math.sqrt(Math.max(0,KU*KU-x*x)),pole=P3.norm(P3.sub([s*.8,.3,-.8],P3.mulS(n,P3.dot([s*.8,.3,-.8],n)))),E=P3.add(S,P3.add(P3.mulS(n,x),P3.mulS(pole,y))),H=P3.add(S,P3.mulS(n,l))
  const frame_=(a,b)=>{const u=P3.norm(P3.sub(b,a)),v=P3.norm(P3.cross([0,0,1],u)),w=P3.cross(u,v);return [...u,0,...v,0,...w,0,...a,1]};const A=frame_(S,E),F=frame_(E,H);look.arms[k][0].model=mul(M,A);look.arms[k][1].model=look.arms[k][2].model=mul(M,F)}
}
// ---- the food as a few meshes, each rebuilt when something in it moved
const TINT_={pea:'#6aa23c',pasta:'#ecc25e',crumb:'#c08a4a',toast:'#e6c88e',crust:'#9a5a28',banana:'#f3e2a4',seed:'#8a6a3a',peel:'#e3c04a',mush:'#83a850',husk:'#5f8a34'}
const scale_=(a,b,c)=>[a,0,0,0,0,b,0,0,0,0,c,0,0,0,0,1]
/** Half-size shapes of the food: a pea with its scar, penne cut on the slant, a broken crumb, a finger of toast, a slice of banana, a squashed pea. */
const penne=()=>{const P=[],I=[],n=20;for(const [x,r] of [[-1,.98],[1,.98],[1,.66],[-1,.66],[-1,.98]])for(let j=0;j<=n;j++){const t=j/n*2*Math.PI,q=r*(r>.9?1-.05*(j%2):1);P.push(x*.92+Math.cos(t)*r*.12,Math.cos(t)*q,Math.sin(t)*q)}const g=[];for(let k=0;k<4;k++){const p=P.slice(k*(n+1)*3,(k+2)*(n+1)*3),i=[];for(let j=0;j<n;j++){const a=j,b=j+n+1;i.push(a,b,a+1,a+1,b,b+1)}g.push({p,i,n:P3.normals(p,i,true)})}return merge(g)}
const crumb_=s=>{const g=cushion([0,0,0],[1,1,1],.8,.8,4),p=g.p.slice();for(let k=0;k<p.length;k+=3){const r=1+.32*Math.sin(p[k]*5.1+s*1.7)*Math.cos(p[k+1]*4.3+s)+.2*Math.sin(p[k+2]*7+s*2.3);p[k]*=r;p[k+1]*=r;p[k+2]*=r}return {p,i:g.i}}
const FOODS=()=>{const Q=DECOR,flat=g=>({p:g.p,i:g.i,n:g.n||P3.normals(g.p,g.i)}),bread=roundBox([-1,-.98,-.72],[1,.62,.86],.12,2),p=bread.p.slice();for(let k=0;k<p.length;k+=3){const w=Math.sin(p[k]*19)*Math.cos(p[k+1]*7);p[k+2]+=.05*w;p[k]+=.02*Math.sin(p[k+1]*23)}
 return [['pea','pea',flat(cushion([0,0,0],[1,1,.97],1,1,9)),{mat:'gloss',rough:.27}],['pasta','pasta',flat(penne()),{mat:'porcelain',rough:.4}],['crumb','crumb',crumb_(1),{mat:'terracotta'}],['toast','toast',{p,i:bread.i,n:P3.normals(p,bread.i)},{mat:'terracotta',rough:.9}],
  ['toast','crust',flat(merge([Q.sheet(12,8,(u,v)=>{const a=(v-.5)*Math.PI*1.1;return [(u-.5)*2.03,.58+.44*Math.cos(a)*(1+.03*Math.sin(u*31)),.06+.92*Math.sin(a)]}),roundBox([-1.01,-1,-.86],[1.01,.7,-.68],.06,1)])),{mat:'terracotta',rough:.6}],
  ['banana','banana',flat(Q.lathe(0,0,[[0,-1],[.94,-1],[.97,-.9],[.97,.86],[.93,1],[.5,.97],[.3,.9],[0,.93]],28)),{mat:'porcelain',rough:.34}],['banana','seed',flat(merge([...Array(9)].map((_,k)=>cushion([Math.cos(k*.698)*(.22+.05*(k%2)),Math.sin(k*.698)*(.22+.05*(k%2)),.93],[.05,.03,.05],1,1,5)))),{mat:'paint',cast:false}],['banana','peel',flat(Q.lathe(0,0,[[.965,-.7],[.995,-.6],[.995,.6],[.965,.7]],28)),{mat:'porcelain',rough:.4,cast:false}],
  ['mush','mush',flat(Q.sheet(20,6,(u,v)=>{const a=u*2*Math.PI,r=v*(1+.18*Math.sin(a*3+1)+.09*Math.sin(a*7));return [Math.cos(a)*r,Math.sin(a)*r,1.1*(1-v*v)+.25*Math.sin(a*4+v*9)*v*(1-v)]})),{mat:'porcelain',rough:.3,cast:false}],['mush','husk',flat(Q.sheet(8,4,(u,v)=>[.1+(u-.5)*.9,-.1+(v-.5)*.8+.2*u*u,1.35+.5*Math.sin(u*3)*Math.sin(v*3.1)])),{mat:'gloss',cast:false}]]}
function food(){
 look.food=FOODS().map(([k,c,g,o])=>({k,g,obj:put({p:g.p.slice(),i:g.i.slice(),...(k==='crumb'?{}:{n:g.n.slice()})},{color:TINT_[c],dynamic:true,cast:k!=='crumb',...o})}))
 const L=DECOR.lathe(0,0,[[0,0],[8,1],[17,4],[23,8.4],[25,11],[23.6,11.4],[16,6.6],[8,3.4],[0,2.8]],30),p=L.p.slice();for(let k=0;k<p.length;k+=3){p[k+1]*=.70;p[k]+=43;p[k+2]-=3.4}
 look.spoon=put(merge([DECOR_KITCHEN.loft([[-63,4,3],[-58,5.8,3.6],[-30,5.4,3.4],[0,4.4,3],[14,4.2,2.8],[24,6.5,2.6]].map(([x,w,h],k)=>[...Array(14)].map((_,j)=>{const t=j/14*2*Math.PI;return [x,Math.cos(t)*w,Math.sin(t)*h+(x>0?x*.10:0)+.5]})),true,true),{p,i:L.i,n:P3.normals(p,L.i,true)}]),{color:'#e2664f',mat:'plastic',rough:.26})
}
const turned=(b,yaw)=>{const m=turnZ(yaw);return b.where==='air'?mul(m,mul(lift(b.tip),turnX(b.tip*.7))):b.k==='pea'?mul(m,lift(b.tip%360)):m}
function showFood(){
 const base=P3.robotBase();const carried=b=>['tray','pan','claw'].includes(b.where)
 if(bitsDirty||bits.some(carried)){bitsDirty=false
  for(const F of look.food){const k=F.k,P=[],N=[],I=[],G=F.g
   for(const b of bits){if(b.k!==k||b.where==='pad')continue
    let m;if(b.where==='floor'||b.where==='air'||b.where==='under')m=mul(move(b.p[0],b.p[1],b.p[2]),turned(b,b.yaw));else if(b.where==='claw')m=mul(shinNow(1),b.hold);else m=mul(base,mul(move(...b.rel),turnZ(b.ry||0)))
    const s=k==='pea'?[b.r,b.r,b.r]:k==='mush'?[8.5,7,1.1]:k==='pasta'?[19,b.r,b.r]:k==='toast'?[24,9.5,6]:k==='banana'?[13,13,4]:[b.r*(1.1+b.hue*.7),b.r*1.15,b.r*(.7+b.hue*.4)],o=P.length/3
    for(let v=0;v<G.p.length;v+=3){const x=G.p[v]*s[0],y=G.p[v+1]*s[1],z=G.p[v+2]*s[2];P.push(m[0]*x+m[4]*y+m[8]*z+m[12],m[1]*x+m[5]*y+m[9]*z+m[13],m[2]*x+m[6]*y+m[10]*z+m[14]);if(G.n&&k!=='crumb'){const a=G.n[v],c=G.n[v+1],d=G.n[v+2];const e=a/s[0],f=c/s[1],h=d/s[2],l=1/Math.sqrt(e*e+f*f+h*h||1);N.push((m[0]*e+m[4]*f+m[8]*h)*l,(m[1]*e+m[5]*f+m[9]*h)*l,(m[2]*e+m[6]*f+m[10]*h)*l)}}
    for(const v of G.i)I.push(v+o)}
   F.obj.visible=I.length>0;if(I.length)P3.refresh(F.obj.mesh,{p:P,n:N.length?N:null,i:I})}
 }
 const s=bits.find(b=>b.k==='spoon');look.spoon.visible=!!s&&s.where!=='gone';if(s)look.spoon.model=s.where==='claw'?mul(shinNow(1),s.hold):s.where==='rest'?mul(base,s.rest):s.where==='hand'?mul(handM(0),s.hand):s.where==='table'?mul(move(720,556,TABLE.z+13),turnZ(20)):mul(move(...s.p),turned(s,s.yaw))
}
// ---- tools
function tools(){
 const grip={color:'#ee6a24',mat:'plastic'},dark={color:'#2b2f33',mat:'plastic'}
 look.brush=[put(merge([tube([[50,0,7.4],[74,0,7.4],[80,0,2],[80,0,-28]],3.7,10)]),grip),put(roundBox([-6.5,-BW,-34],[6.5,BW,-25],3,2),{color:'#f2f4f0',mat:'plastic',rough:.32,local:mul(move(78,0,0),turnZ(TURNED))}),put((()=>{const g=[];for(let y=-BW+2,k=0;y<BW;y+=2.9,k++)for(const x of [-3.4,-.2,3])for(const e of [-.7,.7]){const a=Math.sin(k*7.1+x*3+e*5)*1.3,b=Math.cos(k*5.3+x+e*3)*1.2;g.push(tube([[x+e*.6,y+e*.7,-33],[x+e+a*.5,y+e+b*.5,-42],[x+e+a,y+e+b,-50]],.62,3))}return merge(g)})(),{color:'#3f8f9d',mat:'plastic',local:mul(move(78,0,0),turnZ(TURNED))})]
 look.wiper=[put(tube([[50,0,7.4],[74,0,7.4],[79,0,2],[78,0,-38]],3.7,10),grip),put(roundBox([-PADR+2,-PADW+2,-4],[PADR-2,PADW-2,2],2.5,2),dark)]
 const pad=roundBox([-PADR,-PADW,0],[PADR,PADW,4.4],2,3);look.pad=put(pad,{color:'#8cc4d6',mat:'velvet'});look.fresh=[0,1].map(()=>put(pad,{color:'#8cc4d6',mat:'velvet'}));look.used=[0,1,2].map(()=>put(pad,{color:'#8cc4d6',mat:'velvet'}))
 // on the robot: the cradle, the cup, the rest for the spoon and the longer lip of the scoop
 const f=frames(0,CRADLE)[2],p=x=>at(f,[x,0,7.4]),post=q=>box([q[0]-3,q[1]-3,44],[q[0]+3,q[1]+3,q[2]-3.6]),r=frames(1,[18,112,-72,HOLD])[2],s=y=>at(r,[65,y,8]);look.fix=[put(merge([post(p(50)),post(p(72)),post(s(-26)),post(s(26))]),dark),
  put((()=>{const x0=6,x1=50,y0=-49,y1=-7,h=62;return merge([box([x0,y0,44],[x1,y1,45.5]),box([x0,y0,44],[x0+1.5,y1,h]),box([x1-1.5,y0,44],[x1,y1,h]),box([x0,y0,44],[x1,y0+1.5,h]),box([x0,y1-1.5,44],[x1,y1,h])])})(),{color:'#f2f4f0',mat:'plastic',rough:.3})]
 look.scoop=put(merge([box([94,-PAN.y,.1],[PAN.x1,PAN.y,.9]),...[-1,1].map(q=>box([68,q*PAN.y-.8,.1],[PAN.x1-3,q*PAN.y+.8,7]))]),{color:'#ee6a24',mat:'plastic',rough:.35})
}
const PADC=['#8cc4d6','#df93ac'],padColor=ml=>'#'+[1,3,5].map(k=>Math.round(parseInt(PADC[0].slice(k,k+2),16)*(1-ml)+parseInt(PADC[1].slice(k,k+2),16)*ml).toString(16).padStart(2,'0')).join('')
function showTools(){
 const base=P3.robotBase(),inC=mul(base,frames(0,CRADLE)[2]);for(const o of look.fix)o.model=base;look.scoop.model=mul(base,move(sim.drawer,0,0))
 const M=k=>tool.claw===k?shinNow(0):tool.cradle===k?inC:tool.at[k]
 {const m=M('brush');if(m)for(const o of look.brush)o.model=o.local?mul(m,o.local):m}
 {const m=M('wiper');if(m){look.wiper[0].model=m;const p=at(m,P_),yaw=Math.atan2(m[1],m[0])/D,flat=tool.claw==='wiper'&&p[2]<40||!!(tool.at.wiper),h=flat?mul(move(p[0],p[1],p[2]+4.4),turnZ(yaw)):mul(m,move(P_[0],0,P_[2]+4.4));look.wiper[1].model=mul(h,move(0,0,2));look.pad.visible=!!pads.on;look.pad.model=mul(h,move(0,0,-3.4));if(pads.on)tint(look.pad,pads.on.ml)}}
 look.fresh.forEach((o,k)=>{o.visible=k<pads.fresh;o.model=mul(look.freshM,move(0,0,3+k*4))});look.used.forEach((o,k)=>{const u=pads.used[k];o.visible=!!u;if(u){o.model=mul(look.usedM,move(0,0,3+k*4));tint(o,u.ml)}})
}
const tint=(o,ml)=>{const c=padColor(Math.min(1,ml/PADCAP*1.3));if(o.color!==c)o.paint(c)}
// ---- the yoghurt: outlines at two heights on the grid. The thick part is a mesh of its own; the smear is drawn see-through on top of the floor.
let film=null
function initWet(){
 look.wet=put({p:[0,0,-50,1,0,-50,0,1,-50],n:[0,0,1,0,0,1,0,0,1],i:[0,1,2]},{color:'#e79ab0',dynamic:true,mat:'porcelain',rough:.2,cast:false})
 if(!live)return;const K=DECOR_KITCHEN,p=K.program('layout(location=0) in vec4 v;uniform mat4 vp;out float a;out vec3 q;void main(){a=v.w;q=v.xyz;gl_Position=vp*vec4(v.xyz,1.);}',`precision highp float;precision highp sampler2DShadow;in float a;in vec3 q;out vec4 o;${K.SHADE}
 void main(){float w=N4(q.xy*.012).r+.5*N4(q.xy*.05).g-.72,k=clamp(a*(1.+w*.55),0.,.9);vec3 N=normalize(vec3((N4(q.xy*.02).rg-.5)*.16,1.)),V=normalize(eye-q);float lit=litAt(q,1.),oc=occAt();vec3 c=mix(vec3(.80,.38,.46),vec3(.79,.33,.43),k)*(lightOn(N,lit,oc)+lampsOn(q,N))+shine(N,V,.28,vec3(.035),lit,oc);o=vec4(pixelOf(c).rgb*k,k);}`)
 film={P:p,vao:gl.createVertexArray(),b:gl.createBuffer(),n:0};gl.bindVertexArray(film.vao);gl.bindBuffer(gl.ARRAY_BUFFER,film.b);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,4,gl.FLOAT,false,0,0);gl.bindVertexArray(null)
}
function contour(iso,emit){                                // marching squares between cell centres, over the cells that are wet
 const H=wetH;let i0=NI,i1=0,j0=NJ,j1=0;for(const c of wet.cells){const i=(c[0]-GX0)/CELL,j=(c[1]-GY0)/CELL;i0=Math.min(i0,i-4);i1=Math.max(i1,i+4);j0=Math.min(j0,j-4);j1=Math.max(j1,j+4)}
 i0=Math.max(0,Math.floor(i0));j0=Math.max(0,Math.floor(j0));i1=Math.min(NI-2,Math.ceil(i1));j1=Math.min(NJ-2,Math.ceil(j1))
 for(let j=j0;j<=j1;j++)for(let i=i0,k=j*NI+i0;i<=i1;i++,k++){
  const a=H[k],b=H[k+1],c=H[k+NI+1],d=H[k+NI];if(a<iso&&b<iso&&c<iso&&d<iso)continue
  const x=GX0+(i+.5)*CELL,y=GY0+(j+.5)*CELL,Q=[[x,y,a],[x+CELL,y,b],[x+CELL,y+CELL,c],[x,y+CELL,d]],out=[];for(let q=0;q<4;q++){const s=Q[q],t=Q[(q+1)%4];if(s[2]>=iso)out.push(s);if((s[2]>=iso)!==(t[2]>=iso)){const u=(iso-s[2])/(t[2]-s[2]);out.push([s[0]+(t[0]-s[0])*u,s[1]+(t[1]-s[1])*u,iso])}}
  if(out.length>2)emit(out)
 }
}
function showWet(){
 if(!wet.dirty)return;wet.dirty=false;if(st.busy||blobs.length)survey()
 const P=[],N=[],I=[];contour(.3,o=>{const b=P.length/3;for(const [x,y,h] of o){P.push(x,y,.3+(h-.3)*1.15);const e=5,g=wet.at(x+e,y)-wet.at(x-e,y),f=wet.at(x,y+e)-wet.at(x,y-e);N.push(...P3.norm([-g*.32,-f*.32,1]))}for(let k=1;k<o.length-1;k++)I.push(b,b+k,b+k+1)})
 look.wet.visible=I.length>0;if(I.length&&P.length/3<65000)P3.refresh(look.wet.mesh,{p:P,n:N,i:I})
 const F=[];contour(SEEN*.6,o=>{const v=o.map(([x,y,h])=>[x,y,.25,h>.3?.75:.75*Math.min(1,Math.pow(h/.18,.6))]);for(let k=1;k<v.length-1;k++)F.push(...v[0],...v[k],...v[k+1])});if(film){film.n=F.length/4;gl.bindBuffer(gl.ARRAY_BUFFER,film.b);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(F),gl.DYNAMIC_DRAW)}
}
/** The see-through smear, in the same light as the room. */
function drawFilm(){
 if(!film||!film.n)return
 const L=DECOR_KITCHEN.lens();gl.useProgram(film.P.p);DECOR_KITCHEN.shadeUp(film.P,L);gl.uniformMatrix4fv(film.P.u('vp'),false,L.VP);gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.depthMask(false);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(-1,-2);gl.bindVertexArray(film.vao);gl.drawArrays(gl.TRIANGLES,0,film.n);gl.bindVertexArray(null);gl.disable(gl.POLYGON_OFFSET_FILL);gl.depthMask(true);gl.disable(gl.BLEND)
}
const drops=[]
function showBlobs(){while(drops.length<4)drops.push(put(cushion([0,0,0],[12,9,9],1,1,8),{color:'#e79ab0',mat:'porcelain',rough:.2}));drops.forEach((o,k)=>{const b=blobs[k];o.visible=!!b;if(b)o.model=move(...b.p)})}
const VIEWS={Room:()=>({az:-103,el:20,dist:4100,at:[20,-20,470]}),'Under the chair':()=>({az:-98,el:15,dist:1900,at:[chair.x,chair.y-90,90]}),'At the tools':()=>({az:-68,el:30,dist:1250,at:[KS[0],KS[1]+100,40]}),'From above':()=>({az:-90,el:86,dist:4300,at:[0,-170,0]})}
const cam={follow:false,shown:0}
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;if(stage.clientWidth<560)view.dist*=1.2;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const wake=()=>{if(app.paused){app.paused=false;marks()}}
/** The seat, the footrest and the legs of the child are left out of the picture while they hide what the robot does. */
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow){view.dist=Math.min(view.dist,1500);view.el=Math.max(view.el,20)}marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(st.busy)return;wake();if(st.ended&&!bits.some(b=>b.where==='floor')&&wet.area<1){say('The floor is clean. Press Throw more food, or New random start.');return}if(st.ended)st.time=0;P3.run(job)}
 $('#stop').onclick=()=>{if(!st.busy){say('The robot is not working.');return}wake();P3.run(halt)}
 $('#more').onclick=()=>{wake();if(kid.queue.length<4){const l=FOOD.filter(k=>k!=='spoon'||!bits.some(b=>b.k==='spoon'&&b.where!=='table'));kid.queue.push(l[Math.floor(rnd()*l.length)]);if(!st.busy)say('More food is coming down.')}}
 $('#move').onclick=()=>{if(chair.go||st.what==='Getting out'||st.what==='Waiting'&&st.busy&&poseTo)return;wake();const again=st.busy;st.busy=true;P3.run(()=>clearOut(again))}
 $('#new').onclick=()=>{wake();deal();setView('Room')}
 scene.labels=[{text:'Scoop: a longer lip on its drawer',p:()=>at(P3.robotBase(),[PAN.x1-8,0,4]),dx:60,dy:60},{text:'Cup for big bits',p:()=>at(P3.robotBase(),[28,-28,62]),dx:50,dy:-70},{text:'Clean pads',p:()=>[...KIT.fresh.w,12],dx:30,dy:50},{text:'Used pads',p:()=>[...KIT.used.w,14],dx:-20,dy:-90},{text:'The spoon',p:()=>{const s=spoonNow();return s?s.p:null},dx:40,dy:-60},{text:'Food tray, 73 cm up',p:()=>chairWorld(180,-300,HC.tray),dx:60,dy:-40},{text:'Brush',p:()=>{const m=tool.claw==='brush'?shinNow(0):tool.cradle==='brush'?mul(P3.robotBase(),frames(0,CRADLE)[2]):tool.at.brush;return m&&at(m,[78,0,-30])},dx:-120,dy:-60}]
 app.speed=2;marks()
}
app.frame=dt=>{
 if(poseDirty){poseDirty=false;who.pose(pose)}
 showKid();showTools();showFood();showWet();showBlobs()
 if(cam.follow){const b=at(P3.robotBase(),[70,0,0]),k=1-Math.exp(-dt/.5);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(60-view.at[2])*k]}
 if(performance.now()-cam.shown>200){cam.shown=performance.now()
  const n=bits.filter(b=>b.where==='floor'||b.where==='under'||b.where==='air').length,c=w=>bits.filter(b=>b.where===w).length
  P3.stats([['Bits on the floor',n],['In the scoop',c('pan')+(seated.on?bits.filter(b=>b.inPan&&b.where==='floor').length:0)],['In the cup',c('tray')],['Wet places',wet.places],['Yoghurt on the floor',wet.ml.toFixed(1)+' ml'],['Pads used',pads.n],['Bits stepped or sat on',st.satOn+st.squashed],['Steps in the wet',st.wetSteps],['Time',clock(st.time)],['Now',st.what]])}
}
app.overlay=()=>{drawFilm();DECOR_KITCHEN.clearPass()}
bot.ground=()=>0
if(live){const all=DECOR_KITCHEN.gather();room();all.join([],[],.24);const seat=DECOR_KITCHEN.gather();highchair();seat.join([look.arms,look.chair],[look.chair],.16);who.build();food();tools();initWet();scene.centre=[0,-150,300];scene.radius=2150;scene.sky='#f2e8d4';scene.sun=P3.norm([-.5,-.7,1.1]);page();deal();Object.assign(view,{min:350,max:8000});setView('Room')}
P3.start()
return {st,bits:()=>bits,wet,pads,tool,kid,chair,head,job,halt,clearOut,deal,report,nav,survey,pose:()=>pose,who,sweepsAt,posts,set seed(v){seed=v|0}}
})()
if(typeof module!=='undefined'&&module)module.exports=HIGHCHAIR
