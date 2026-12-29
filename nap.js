'use strict'
// A baby is asleep on you: a living room, somebody on the couch with a sleeping baby on the chest, and things out of reach.
// Loaded after play3d.js and play3d-lift.js. x east, y north (the couch stands against the wall at +y), z up; mm, seconds, grams.
// The robot goes through the same kinematics as the other pages: the gait places the feet, the arm is solved from where the claw must be.
// The bottle is pushed by contact with the fork and slides with friction. The noise and the baby's sleep are a rough model with assumed numbers.
const NAP=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(c){this.color=c}})
let seed=(Math.random()*2**31)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)]
// ---- a person who can be posed: one smooth skin over a set of bones, bent by the bones every time the pose changes.
// A stand-in for scale and distance, not a model of a person. mm. In its own rest pose it stands, faces -y, side 1 is at +x.
// Pose: {at:[x,y,z] pelvis, up, lat (pelvis: towards the chest, towards side 1), upC, latC (chest), upH, latH (head),
//        hands:[{to,pole,dir,palm}×2], feet:[{to,pole,dir}×2], sh:[[x,y,z]×2] shift of the shoulders}; index 0 is side 1.
const FIG=FIGURE                                           // the person: play3d-figure.js
// ---- getting about: a map of how much room there is round every spot, and a search over place and heading with the robot's outline
const boxGap=(b,x,y)=>{const u=Math.max(b[0]-x,x-b[2]),v=Math.max(b[1]-y,y-b[3]);return u>0&&v>0?Math.hypot(u,v):Math.max(u,v)}
const HULL=(()=>{                                          // the robot's outline from above: legs stepping and sitting, body, drawer
 const pts=[[98,-40],[98,40],[-69,-76],[-69,76]];for(const h of [34,.3])legs.forEach((_,i)=>{for(const dx of h>1?[-12,0,12]:[0]){const n=home(i),q=place(i,[n[0]+dx,n[1],-h]);if(q)for(const b of boxes(i,q))for(const s of [-1,1])for(const t of [-1,1])for(const r of [-1,1])pts.push([0,1].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k]))}})
 pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const half=l=>{const o=[];for(const p of l){while(o.length>1&&(o[o.length-1][0]-o[o.length-2][0])*(p[1]-o[o.length-2][1])-(o[o.length-1][1]-o[o.length-2][1])*(p[0]-o[o.length-2][0])<=0)o.pop();o.push(p)}o.pop();return o}
 const h=[...half(pts),...half(pts.slice().reverse())],out=[];for(let x=-150;x<=180;x+=34)for(let y=-150;y<=150;y+=34)if(h.every((p,n)=>{const q=h[(n+1)%h.length];return (q[0]-p[0])*(y-p[1])-(q[1]-p[1])*(x-p[0])>0}))out.push([x,y]);h.forEach((p,n)=>{const q=h[(n+1)%h.length],m=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/30);for(let k=0;k<m;k++)out.push([p[0]+(q[0]-p[0])*k/m,p[1]+(q[1]-p[1])*k/m])});return out
})()
/** area: [x0,y0,x1,y1]. still(): list of boxes [x0,y0,x1,y1] and circles [x,y,r] that do not move. people(): figures. extra(x,y): room to things that do. */
function makeNav({area:[X0,Y0,X1,Y1],still,people,keep=60,spots=()=>[],carried=()=>null,pushing=()=>false}){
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
 const outline=()=>Array.from({length:NA},(_,a)=>{const c=Math.cos(a*2*Math.PI/NA),s=Math.sin(a*2*Math.PI/NA),o=new Map();for(const [x,y] of [...HULL,...(carried()||[])]){const u=Math.round((c*x-s*y)/g),v=Math.round((s*x+c*y)/g);o.set(u+','+v,[u,v])}return [...o.values()]})
 let turned_=outline();const fitNode=n=>{const a=n%NA,k=(n-a)/NA,i=2*(k%NX),j=2*Math.floor(k/NX);for(const [u,v] of turned_[a]){const x=i+u,y=j+v;if(x<0||y<0||x>=nx||y>=ny||free[y*nx+x]<0)return false}return true}
 const fits=N.fits=(p,more=0)=>{if(room(p[0],p[1])<20)return false;const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D),e=carried();for(const [x,y] of HULL)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more)return false;if(e)for(const [x,y] of e)if(room(p[0]+c*x-s*y,p[1]+s*x+c*y)<more-30)return false;return true}
 const nodeOf=(i,j,a)=>(j*NX+i)*NA+a,poseOf=n=>{const a=n%NA,k=(n-a)/NA;return [X0+k%NX*G,Y0+Math.floor(k/NX)*G,P3.wrap(a*360/NA)]};N.poseOf=poseOf
 /** back: search from the goal instead, so that the cost of a pose is the way from there to the goal. */
 N.flood=function*(from,back=false){
  const push=pushing();turned_=outline()
  const M=NX*NY*NA,cost=new Float32Array(M).fill(1e9),prev=new Int32Array(M).fill(-1),ok=new Int8Array(M),fit=n=>{if(!ok[n])ok[n]=fitNode(n)?1:-1;return ok[n]>0}
  const i0=Math.round((from[0]-X0)/G),j0=Math.round((from[1]-Y0)/G),a0=Math.round(from[2]*NA/360);let s=-1,best=1e9
  for(let di=-4;di<=4;di++)for(let dj=-4;dj<=4;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA),q=poseOf(n),d=Math.hypot(q[0]-from[0],q[1]-from[1])+Math.abs(P3.wrap(q[2]-from[2]));if(d<best&&fit(n)){best=d;s=n}}
  if(s<0)return {cost,prev}
  const line=[[s]];cost[s]=0;let count=0
  for(let c=0;c<line.length;c++)if(line[c])for(const n of line[c]){
   if(cost[n]!==c)continue;if(++count%2500===0)yield
   const a=n%NA,k=(n-a)/NA,i=k%NX,j=(k-i)/NX,go=(m,w)=>{const t=c+Math.round(w);if(t<cost[m]&&fit(m)){cost[m]=t;prev[m]=n;(line[t]||(line[t]=[])).push(m)}}
   go(nodeOf(i,j,(a+1)%NA),24);go(nodeOf(i,j,(a+NA-1)%NA),24)
   for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj||i+di<0||j+dj<0||i+di>=NX||j+dj>=NY)continue;const off=Math.abs(P3.wrap(Math.atan2(back?-dj:dj,back?-di:di)/D-a*360/NA));if(push&&off>70)continue;go(nodeOf(i+di,j+dj,a),G*Math.hypot(di,dj)*(1+.6*off/180+(push&&off>50?.3:0)))}
  }
  return {cost,prev}
 }
 /** The reachable node nearest to a pose, close enough to step from it straight into the pose. */
 N.nodeBy=(F,p)=>{
  const i0=Math.round((p[0]-X0)/G),j0=Math.round((p[1]-Y0)/G),a0=Math.round(p[2]*NA/360);let best=null
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA);if(F.cost[n]>1e8)continue;const q=poseOf(n),c=F.cost[n]+2*Math.hypot(q[0]-p[0],q[1]-p[1])+2*Math.abs(P3.wrap(q[2]-p[2]));if(!best||c<best.c)best={n,c}}
  return best
 }
 const straight=(a,b)=>{const da=P3.wrap(b[2]-a[2]);if(Math.abs(da)>50)return false;if(pushing()&&Math.hypot(b[0]-a[0],b[1]-a[1])>12){const w=Math.atan2(b[1]-a[1],b[0]-a[0])/D;if(Math.abs(P3.wrap(w-a[2]))>76||Math.abs(P3.wrap(w-b[2]))>76)return false}const m=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/16)+3;for(let k=0;k<=m;k++)for(const t of [k/m,Math.min(1,k/m*2)])if(!fits([a[0]+(b[0]-a[0])*k/m,a[1]+(b[1]-a[1])*k/m,a[2]+da*t],2))return false;return true}
 /** With something in front of it: the node from which to go on to the goal (F searched from the goal) that it can step to without going backwards. */
 N.onward=(F,p)=>{
  const i0=Math.round((p[0]-X0)/G),j0=Math.round((p[1]-Y0)/G),a0=Math.round(p[2]*NA/360),c=Math.cos(p[2]*D),s=Math.sin(p[2]*D);let best=null
  for(let di=-2;di<=2;di++)for(let dj=-2;dj<=2;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA);if(F.cost[n]>1e8)continue
   const q=poseOf(n),x=q[0]-p[0],y=q[1]-p[1],d=Math.hypot(x,y),w=F.cost[n]+d+Math.abs(P3.wrap(q[2]-p[2]));if(best&&w>=best.c||d>3&&c*x+s*y<.3*d||!straight(p,q))continue;best={n,c:w}}
  return best
 }
 N.wayTo=(F,n,last,from)=>{   // from: F was searched from the goal, and the way starts at this pose
  const all=[];for(let k=n;k>=0;k=F.prev[k])from?all.push(poseOf(k)):all.unshift(poseOf(k));if(from)all.unshift(from.slice());if(last)all.push(last)
  const out=[];let k=0;while(k<all.length-1){let j=Math.min(all.length-1,k+45);while(j>k+1&&!straight(all[k],all[j]))j--;out.push(all[j]);k=j}return out
 }
 N.along=function*(way,top=pace.top){
  yield* standUp()
  for(let k=0;k<way.length;k++){const last=k===way.length-1;let n=0;while(!P3.drive(way[k],last?Math.min(75,top):top,last?4:12,last?1.5:7)){if(N.moved){sim.order=[0,0,0];while(!P3.still())yield;return false}if(++n>240*45)break;yield}}
  while(!P3.still())yield;return true
 }
 /** Walk to a pose. False if there is no way. */
 N.goTo=function*(p,top){for(let n=0;n<6;n++){N.moved=false;N.survey();const back=pushing(),F=yield* N.flood(back?p:sim.pose,back),e=back?N.onward(F,sim.pose):N.nodeBy(F,p);if(!e)return false;if(yield* N.along(N.wayTo(F,e.n,p,back?sim.pose:null),top))return true}return false}
 return N
}
/** A short walk into a pose. What counts as there grows slowly, so that it never dithers for the last millimetre. */
function* stepTo(p,top,close,angle){for(let n=0;!P3.drive(p,top,close*(1+n/1200),angle*(1+n/1200));n++)yield;while(!P3.still())yield}
function* sitDown(){set.height=.3;set.stance=20;sim.order=[0,0,0];while(Math.abs(sim.h-.3)>.05||!P3.still())yield;yield* P3.wait(.15)}
function* standUp(){if(set.height>5&&Math.abs(sim.h-34)<.1)return;set.height=34;set.stance=0;while(Math.abs(sim.h-34)>.05)yield;yield* P3.wait(.15)}
const sitting=()=>set.height<5
const hyp=Math.hypot,copy=o=>JSON.parse(JSON.stringify(o))
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}
// ================= the room =================
const SEAT=420,WALLY=800,AREA=[-1400,-1750,1450,790],COUCH={x0:-600,x1:640,y0:-10,y1:760},TABLE={x0:-130,x1:640,y0:-1040,y1:-600,z:390},SHELF=[980,420,1440,790],POT=[-1220,560,140]
const tableLegs=[[TABLE.x0+45,TABLE.y0+45],[TABLE.x1-45,TABLE.y0+45],[TABLE.x0+45,TABLE.y1-45],[TABLE.x1-45,TABLE.y1-45]]
const RUGR=[-560,-1330,1010,-330],onRug=(x,y)=>x>RUGR[0]&&x<RUGR[2]&&y>RUGR[1]&&y<RUGR[3]
const LX=-794,LY=335,lift=makeLift({at:[LX,LY],turn:0,top:SEAT,exit:1,wood:'#b98552',pale:'#cf9c62'})
const RAMP={y0:75,y1:LY-168,x0:LX-150,x1:LX+150},FRONT=lift.pose.front,ON=lift.pose.on,OUT=lift.pose.out
/** Height of what is under a point. */
function ground(x,y){
 const g=lift.ground(x,y);if(g!==null)return g
 if(x>COUCH.x0-14&&x<COUCH.x1&&y>COUCH.y0&&y<COUCH.y1)return SEAT
 if(x>RAMP.x0&&x<RAMP.x1&&y>RAMP.y0&&y<=RAMP.y1+6)return clamp((y-RAMP.y0)/(RAMP.y1-RAMP.y0),0,1)*10
 return 0
}
bot.ground=ground

// ================= the parent, half lying on the couch, and the baby on the chest =================
const who=FIG.make({top:'sweater',shirt:'#8a9a72',trousers:'#47536a',socks:'#dcb45c',hair:'#3d2a20',skin:'#c99474',brow:'#3d2a20',hairStyle:'bun',age:.2})
who.pose_=P=>{const {T,J}=FIG.solvePose(P);who.T=T;who.J=J;who.P=P;who.caps=FIG.CAPS(J);return who}
const UP=P3.norm([0,.5,.87]),NRM=P3.norm([0,-.87,.5]),PEL=[0,360,SEAT+95],CHEST=P3.add(PEL,P3.mulS(UP,335))
// the baby's own frame: x as in the room, y towards the head, z away from the chest it lies on
const BABY=[1,0,0,0,...UP,0,...NRM,0,...P3.add(CHEST,P3.mulS(NRM,158)),1],onBaby=p=>at(BABY,p),dirB=v=>[v[0],v[1]*UP[1]+v[2]*NRM[1],v[1]*UP[2]+v[2]*NRM[2]]
const babyBars=[[[0,-90,0],[0,60,4],62],[[0,128,6],[0,130,6],62],[[-84,-70,-20],[-52,-135,-24],28],[[84,-70,-20],[52,-135,-24],28],[[-92,0,-18],[-66,48,-10],23],[[92,0,-18],[66,48,-10],23]].map(([a,b,r])=>[onBaby(a),onBaby(b),r])
const REST={at:PEL,up:UP,lat:[1,0,0],upC:UP,latC:[1,0,0],upH:P3.norm([-.04,.16,1]),latH:P3.norm([1,.12,0]),
 hands:[{to:onBaby([118,-34,66]),pole:[1,-.2,-.5],dir:P3.norm(dirB([-1,.22,-.04])),palm:dirB([-.1,0,-1])},{to:[-168,268,SEAT+186],pole:[-1,.5,-.1],dir:P3.norm([.32,-.93,-.12]),palm:[0,-.1,-1]}],
 feet:[{to:[105,-95,53],pole:[.1,-.6,1],dir:[.16,-1,-.27]},{to:[-98,-70,53],pole:[-.1,-.6,1],dir:[-.12,-1,-.27]}]}
let pose=copy(REST),poseFrom=null,poseTo=null,poseT=0,poseL=1,poseDirty=true
const posing=(to,s)=>{poseFrom=pose;poseTo=to;poseT=0;poseL=s}
who.pose_(pose)
function moveBody(dt){if(!poseTo)return;poseT+=dt;const u=clamp(poseT/poseL,0,1);pose=FIG.lerp(poseFrom,poseTo,u*u*(3-2*u));who.pose_(pose);poseDirty=true;if(u>=1)poseTo=null}
const handM=k=>{const {R,o}=who.T[FIG.BI['hand'+k]];return [R[0],R[1],R[2],0,R[3],R[4],R[5],0,R[6],R[7],R[8],0,...o,1]}
const ARM=(FIG.UA+FIG.FA)*.99,HANDL=88
/** The free hand at a point, coming from above along d; null if the arm is too short without sitting up (the baby lies on the chest, so it cannot). */
function handTo(t,d,palm,look=true){
 const P=copy(REST),to=P3.sub(t,P3.mulS(d,HANDL)),S=who.J.shoulder1;if(P3.len(P3.sub(to,S))>ARM)return null
 P.hands[1]={to,pole:[-1,.45,-.1],dir:d,palm};if(look){P.upH=P3.norm([-.2,.02,1]);P.latH=P3.norm([.86,-.5,.12])}return P
}
const segGap=(p,[a,b,r])=>{const d=P3.sub(b,a),e=P3.sub(p,a),t=clamp(P3.dot(e,d)/(P3.dot(d,d)||1),0,1);return P3.len(P3.sub(e,P3.mulS(d,t)))-r}
const toBaby=p=>Math.min(...babyBars.map(b=>segGap(p,b))),EAR=onBaby([-20,135,60])

// ================= the things =================
// len, w, h: size; g: weight. All assumed. w is what the claw closes on. lap: where the parent puts it, within reach of the free hand.
const KIND={
 remote:{name:'remote',the:'the remote',len:132,w:32,h:13,g:60,lap:[-98,226,SEAT+176,86]},
 snack:{name:'snack bar',the:'a snack',len:104,w:34,h:15,g:40,lap:[-226,398,SEAT+9,90]},
 dummy:{name:'dummy',the:'the dummy that fell',len:0,w:10,h:26,g:12,lap:[-228,262,SEAT+13,0]},
 water:{name:'water bottle',the:'the water bottle',r:31,h:168,g:280,lap:[-228,328,SEAT,0]}}
const items={},ORDER=['remote','snack','water','dummy']
for(const k of ORDER)items[k]={k,q:KIND[k],where:'floor',p:[0,0,0],yaw:0,fail:0}
const bottle=items.water
let toys=[]
const HIP=[C.HX,C.HY]
// ---- the fork that pushes the bottle: a clip-on for the front of the body. Body frame, mm.
const FORK={x0:69,x1:114,y:34.5,tip:[126,45]},HELD=[100,0]
const forkBars=[[[FORK.x0,-FORK.y],[FORK.x0,FORK.y]],...[-1,1].flatMap(s=>[[[FORK.x0,s*FORK.y],[FORK.x1,s*FORK.y]],[[FORK.x1,s*FORK.y],[FORK.tip[0],s*FORK.tip[1]]]])]
const inFork=()=>{if(bottle.where!=='floor')return false;const u=toBody(bodyPose(),bottle.p);return hyp(u[0]-HELD[0],u[1]-HELD[1])<14&&Math.abs(bottle.p[2]-bot.z)<30}
/** The bottle stands and slides. Friction stops it at once at these speeds, so it goes exactly as far as something pushes it. */
function bottleStep(dt){
 const b=bottle;b.v=0;if(b.where!=='floor')return
 let u=toBody(bodyPose(),b.p);if(hyp(u[0]-HELD[0],u[1])<70&&Math.abs(b.p[2]-bot.z)<30){
  const was=b.p.slice()
  for(let n=0;n<3;n++)for(const [a,c] of forkBars){const dx=c[0]-a[0],dy=c[1]-a[1],t=clamp(((u[0]-a[0])*dx+(u[1]-a[1])*dy)/(dx*dx+dy*dy),0,1),ex=u[0]-a[0]-dx*t,ey=u[1]-a[1]-dy*t,d=hyp(ex,ey)||1,m=KIND.water.r+1.5-d;if(m>0){u=[u[0]+ex/d*m,u[1]+ey/d*m]}}
  const w=toWorld(bodyPose(),u);b.v=hyp(w[0]-was[0],w[1]-was[1])/dt;b.p[0]=w[0];b.p[1]=w[1];if(b.v>1)st.pushed+=b.v*dt
 }
 b.p[2]=ground(b.p[0],b.p[1])
}
// ================= getting about =================
const pace={quiet:true,top:62}
function setPace(q){pace.quiet=q;pace.top=q?62:115;set.gait='Trot';set.rate=GAITS.Trot.rate*(q?.62:1);set.step=q?9:14}
const solid=()=>[[COUCH.x0-2,COUCH.y0,COUCH.x1+120,COUCH.y1],[LX-194,LY-176,LX+194,LY+194],SHELF,POT,...tableLegs.map(([x,y])=>[x-24,y-24,x+24,y+24]),...toys]
const mine={goal:null,push:false},loose=()=>ORDER.map(k=>items[k]).filter(b=>b.where==='floor'&&b!==mine.goal&&b.p[2]<20)
const nav=makeNav({area:AREA,keep:40,people:()=>[who],still:()=>[...solid().map(s=>s===POT?s:s.length>3&&toys.includes(s)?[s[0],s[1],s[2]+18]:s.length===4&&s[2]-s[0]<60?[s[0]-9,s[1]-9,s[2]+9,s[3]+9]:s),...loose().map(b=>[b.p[0],b.p[1],b.k==='water'?44:b.k==='dummy'?30:38])],
 carried:()=>mine.push?[[132,-20],[132,20],[126,46],[126,-46]]:null,pushing:()=>mine.push})
const posts=()=>[...toys,...tableLegs.map(p=>[...p,26]),...loose().map(b=>[b.p[0],b.p[1],b.k==='water'?33:14])]

// ================= the claw =================
const GRIP=w=>[65.2,0,3.6+Math.min(w,28)/2+1.5],closed=w=>clamp(Math.asin(clamp(w/42.4,0,1))/D,3,60)
const shinNow=i=>mul(P3.robotBase(),frames(i,sim.q[i])[2]),thingAt=b=>mul(move(b.p[0],b.p[1],b.p[2]),turnZ(b.yaw))
const clear_=(i,a,b)=>{const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/3)||1;for(let k=0;k<=n;k++)if(!allowed(i,mix(a,b,k/n)))return false;return true}
/** Arm poses to pass through from a to b without parts of the robot touching: the engine's own list first, then a small search. */
function wayFor(i,a,b){
 const w=P3.armPath(i,a,b);if(w)return w
 const V=[a,b];for(const h of [a[0],b[0],20,45])for(const [k,n] of [[60,0],[80,-20],[100,-60],[30,40],[60,40],[0,60],[-10,60],[0,30]])if(allowed(i,[h,k,n,a[3]]))V.push([h,k,n,a[3]])
 const from=V.map(()=>-1),line=[0];from[0]=0;for(let n=0;n<line.length;n++){const u=line[n];if(u===1)break;for(let v=1;v<V.length;v++)if(from[v]<0&&clear_(i,V[u],V[v])){from[v]=u;line.push(v)}}
 if(from[1]<0){st.forced++;return [b]}const o=[];for(let v=1;v!==0;v=from[v])o.unshift(V[v]);return o
}
const RATE=()=>pace.quiet?.7:1
function* via(q,rate=190){for(const s of wayFor(sim.arm.leg,sim.arm.q,q))yield* P3.arm(s,rate*RATE())}
function* plant(){if(!sim.arm)return;yield* via(sim.arm.from,150);sim.arm=null;yield* P3.lean(null)}
const LEAN1=P3.leanFor(1,legs.map((_,i)=>home(i)))
function pickQ(p,w,claw){let best=null;for(const bend of [-1,1]){const q=solve(1,p,GRIP(w),bend,claw);if(!q||!allowed(1,q))continue;const c=q[1]-q[2];if(c<-128||c>-52)continue;if(!best||Math.abs(c+90)<Math.abs(best[1]-best[2]+90))best=q}return best}
/** How far from the shoulder a thing should lie: the middle of the range in which the claw can take it, so that a few millimetres do not matter. */
const PICKR=Object.fromEntries(ORDER.filter(k=>k!=='water').map(k=>{const w=KIND[k].w,z=Math.max(5.6,KIND[k].h/2),open=Math.min(70,closed(w)+22);let best=null,run=[];const end=()=>{if(!best||run.length>best.length)best=run;run=[]};for(let r=36;r<=120;r+=2){const ok=[z,z+14].every(h=>[-24,0,24].every(a=>pickQ([HIP[0]+r*Math.cos(a*D),-HIP[1]+r*Math.sin(a*D),h-34],w,open)));if(ok)run.push(r);else end()}end();const m=best.length;return [k,m?[...new Set([best[m>>1],best[Math.min(3,m>>1)],best[Math.max(m-4,m>>1)]])]:[66]]}))
/** Where to stand to take hold of a thing with the right claw, square to its long side. */
function pickPlace(b,F){
 const P=posts().filter(c=>hyp(c[0]-b.p[0],c[1]-b.p[1])<260+c[2]),t=b.p;let best=null
 for(const [n,R] of PICKR[b.k].entries())for(const psi of [-28,-14,0,14])for(const f of b.q.len?[90,-90,72,-72,108,-108].map(d=>b.yaw+d):Array.from({length:16},(_,k)=>k*22.5)){
  const a=f-psi,o=toWorld([0,0,a],[HIP[0]+R*Math.cos(psi*D)+LEAN1[0],-HIP[1]+R*Math.sin(psi*D)+LEAN1[1]]),p=[t[0]-o[0],t[1]-o[1],wrap(a)];if(!nav.fits(p,2))continue
  const h=toWorld(p,[HIP[0],-HIP[1]]);if(P.some(c=>{const dx=t[0]-h[0],dy=t[1]-h[1],q=clamp(((c[0]-h[0])*dx+(c[1]-h[1])*dy)/(dx*dx+dy*dy),0,1.25);return hyp(h[0]+dx*q-c[0],h[1]+dy*q-c[1])<c[2]+19}))continue
  const e=nav.nodeBy(F,p),c=e&&e.c+n*40;if(e&&(!best||c<best.c))best={p,c,e}
 }
 return best
}
let held=null
const TRAYZ=46,SLOT={remote:[0,0,42],snack:[8,0,90],dummy:[16,-14,0]}
function* pickUp(b){
 for(let go=0;go<3;go++){
  mine.goal=b;mine.push=false;nav.build();const F=yield* nav.flood(sim.pose),pl=pickPlace(b,F);if(!pl)return false
  phase(1);st.what='Walking';say('Walking to '+THE(b)+'.');if(!(yield* nav.goTo(pl.p)))continue
  yield* stepTo(pl.p,40,2,1);phase(2);st.what='Picking up';say('Picking up '+THE(b)+', '+b.q.g+' g, with one claw while it stands on the other three feet.')
  yield* P3.freeLeg(1);const w=b.q.w,t=b.p,r=toBody(bodyPose(),t),pos=z=>[r[0],r[1],Math.max(5.6,b.q.h/2)+z-sim.h],open=Math.min(70,closed(w)+22),down=pickQ(pos(0),w,open),pre=[32,26,20,14,8].map(z=>pickQ(pos(z),w,open)).find(q=>q)
  if(!down||!pre){st.misses++;st.log.push(['reach',b.k,r.slice(0,2).map(Math.round),pl.p.map(Math.round),sim.pose.map(Math.round)]);yield* plant();continue}
  {const f=toBody(bodyPose(),sim.feet[1]),u=place(1,[f[0],f[1],18-sim.h]);if(u&&allowed(1,u))yield* P3.arm(u,140)}
  yield* via(pre);yield* P3.arm(down,80);yield* P3.arm([down[0],down[1],down[2],closed(w)],140)
  const g=at(shinNow(1),GRIP(w));if(hyp(g[0]-t[0],g[1]-t[1])>9){st.misses++;st.log.push(['grip',b.k,Math.round(hyp(g[0]-t[0],g[1]-t[1]))]);yield* P3.arm(pre,150);yield* plant();continue}
  b.hold=mul(undo(shinNow(1)),thingAt(b));b.where='claw';held=b;st.picks++
  yield* P3.arm([pre[0],pre[1],pre[2],closed(w)],100);st.what='On to its tray'
  const c=closed(w),wide=Math.min(c+22,70),q=[[110,-68],[107,-65],[104,-62],[100,-58],[96,-54]].flatMap(([k,a])=>[22,30,14].map(h=>[h,k,a,c])).find(q=>allowed(1,q)&&[0,1,2,3,4,5,6,7,8].every(k=>allowed(1,[q[0],q[1]-k,q[2]+k,wide])))
  if(!q){yield* via([down[0],down[1],down[2],c]);b.where='floor';held=null;yield* P3.arm([down[0],down[1],down[2],open],150);yield* plant();return false}
  yield* via(q);yield* P3.wait(.15);yield* P3.arm([q[0],q[1],q[2],wide],140)
  {const m=mul(undo(P3.robotBase()),mul(shinNow(1),b.hold)),s=SLOT[b.k];b.where='tray';held=null;b.rel=[m[12],m[13],m[14]];b.ry=Math.atan2(m[1],m[0])/D;b.fv=0;let y=s[2];if(b.q.len)while(y-b.ry>90)y-=180;if(b.q.len)while(b.ry-y>90)y+=180;b.slot=[s[0],s[1],y]}
  yield* P3.wait(.25);yield* via([q[0],q[1]-8,q[2]+8,wide],150);yield* plant();mine.goal=null;return true
 }
 return false
}
function trayStep(dt){for(const k of ORDER){const b=items[k];if(b.where!=='tray')continue;const z=TRAYZ+(b.k==='dummy'?13:b.q.h/2),e=1-Math.exp(-dt*12);b.fv+=9810*dt;b.rel[2]=Math.max(z,b.rel[2]-b.fv*dt);if(b.rel[2]===z)b.fv=0;b.rel[0]+=(b.slot[0]-b.rel[0])*e;b.rel[1]+=(b.slot[1]-b.rel[1])*e;b.ry+=wrap(b.slot[2]-b.ry)*e}}
const THE=b=>b.k==='snack'?'the snack bar':b.k==='water'?'the bottle':b.k==='dummy'?'the dummy':'the remote'
/** Walks with the bottle and stops as soon as it is no longer in the fork. */
function* minding(g){for(let n=0;;){const r=g.next();if(r.done)return r.value;n=inFork()?0:n+1;if(n>60){sim.order=[0,0,0];while(!P3.still())yield;st.what='Lost the bottle';say('The bottle has slipped out of the fork. It goes back for it.');yield* P3.wait(.6);return null}yield}}
/** For each of 16 sides of the bottle: the way on to the lift with the bottle in the fork, or null. Ask while the bottle is what it pushes, not something in the way. */
const waysOn=(T,room=-6)=>Array.from({length:16},(_,k)=>{const a=k*22.5,o=toWorld([0,0,a],HELD),p=[bottle.p[0]-o[0],bottle.p[1]-o[1],wrap(a)];return nav.fits(p,room)?nav.onward(T,p):null})
/** The best side of the bottle: one that it can get to (F) and from which it can push the bottle all the way to the lift. */
function sideOf(F,ways){
 const b=bottle;let best=null
 for(let k=0;k<16;k++){const a=k*22.5,o=toWorld([0,0,a],HELD),p=[b.p[0]-o[0],b.p[1]-o[1],wrap(a)],q=toWorld(p,[-122,0]),pre=[q[0],q[1],p[2]];if(!nav.fits(pre,1))continue;const e=nav.nodeBy(F,pre),on=e&&ways[k];if(on&&(!best||e.c+on.c<best.s))best={s:e.c+on.c,pre,p}}
 return best
}
const allOf=g=>{let r;while(!(r=g.next()).done);return r.value}
/** For a new start: is there a place from which the claw can take this thing? */
function thingFree(b){mine.goal=b;mine.push=false;nav.build();const p=pickPlace(b,allOf(nav.flood(FRONT)));mine.goal=null;return !!p}
/** For a new start: is there a way to the bottle and with it to the lift? */
function bottleFree(){mine.goal=bottle;mine.push=true;nav.build();const W=waysOn(allOf(nav.flood(FRONT,true)),10);mine.goal=null;mine.push=false;if(!W.some(w=>w))return false;nav.build();return !!sideOf(allOf(nav.flood(FRONT)),W)}
/** Get behind the bottle, facing the way it should go, and take it into the fork. */
function* fetchBottle(){
 const b=bottle
 for(let go=0;go<7;go++){
  mine.goal=b;mine.push=true;nav.build();const T=yield* nav.flood(FRONT,true)   // from every pose with the bottle in the fork: the way to the lift
  if(inFork()&&nav.onward(T,sim.pose)){mine.goal=null;return true}
  const W=waysOn(T);mine.push=false;mine.goal=null;nav.build();const F=yield* nav.flood(sim.pose);let best=null
  // only a side from which it can push the bottle all the way to the lift counts
  best=sideOf(F,W)
  if(!best)return false
  phase(1);st.what='Walking';say('Walking round to the far side of the bottle.');if(!(yield* nav.goTo(best.pre)))continue
  phase(2);st.what='Taking the bottle';say('The bottle weighs 280 g. That is too much for a claw, so it is pushed standing up, held by a fork on the front of the robot.')
  mine.goal=b;mine.push=true;nav.build();if(!nav.fits(best.p,-6)){b.fail++;if(b.fail>3)return false}
  yield* stepTo([...toWorld(best.p,[4,0]),best.p[2]],40,3,1.5);if(inFork()){mine.goal=null;return true}
 }
 return false
}
// ================= the lift and the hand-over =================
const isUp=()=>bot.z>SEAT*.6,onLift=()=>sim.feet.every(f=>lift.onPlatform(f[0],f[1],5)),lined=()=>Math.abs(sim.pose[0]-LX)<40&&sim.pose[1]>FRONT[1]-30&&Math.abs(wrap(sim.pose[2]-90))<25
const loaded=()=>ORDER.map(k=>items[k]).find(b=>b.where==='tray')||(inFork()?bottle:null)
const ride_=where=>lift.ride(where,t=>{st.what=t})
/** Up on the lift and out on to the seat. Works from wherever it is, so that it can be stopped and started again. */
function* goUp(b){
 phase(3)
 if(!isUp()){
  if(!onLift()){
   if(!lined()){mine.push=b===bottle;mine.goal=b===bottle?b:null;nav.build();st.what='Walking';say(b===bottle?'Pushing the bottle to the lift, always forwards or at a slant, so that it stays in the fork.':'Taking it to the lift at the end of the couch.');const r=b===bottle?yield* minding(nav.goTo(FRONT)):yield* nav.goTo(FRONT);if(!r)return r;if(b===bottle&&!inFork())return null}
   st.what='On to the lift';yield* stepTo(ON,pace.quiet?45:60,3.5,1.5);if(b===bottle&&!inFork())return null
  }
  say('Going up to the seat, sitting down on the platform.');yield* ride_('up')
 }
 if(sitting()||Math.abs(sim.h-34)>.2)yield* lift.stand()
 st.what='On to the seat';yield* stepTo(OUT,pace.quiet?38:50,3.5,1.5);return b===bottle&&!inFork()?null:true
}
function* goDown(){
 if(isUp()||onLift()){
  if(!onLift()||hyp(sim.pose[0]-ON[0],sim.pose[1]-ON[1])>14){yield* standUp();st.what='Back on to the lift';if(lift.atTop()||lift.target!==SEAT)while(!lift.atTop()&&!onLift()){lift.send('up');yield}yield* stepTo(ON,pace.quiet?45:60,3.5,1.5)}
  if(!lift.atBottom())yield* ride_('down')
 }
}
function* offLift(){if(onLift()||lined()&&sim.pose[1]>FRONT[1]+20){yield* standUp();st.what='Off the lift';yield* stepTo(FRONT,pace.quiet?55:90,8,4)}}
/** The parent takes it with the free hand. The robot only stands there. */
function* handOver(b){
 phase(4);st.what='Handing over';sim.order=[0,0,0]
 const m=b===bottle?null:mul(P3.robotBase(),mul(move(...b.rel),turnZ(b.ry))),t=b===bottle?[b.p[0]+6,b.p[1]-6,b.p[2]+132]:[m[12],m[13],m[14]+8],d=P3.norm(b===bottle?[-.55,-.45,-.5]:[-.42,-.3,-.95]),P=handTo(t,d,b===bottle?P3.norm([-.4,.8,0]):P3.norm([-.35,-.2,-.9]))
 st.gap=Math.round(hyp(...P3.sub(t,who.J.shoulder1)))
 if(!P){say('The free hand does not reach it, '+Math.round(st.gap/10)+' cm from the shoulder. It has to stay on the robot.');return false}
 say(b===bottle?'The bottle stands next to the free hand. It lets go by standing still: the parent lifts it out of the fork.':b.k==='dummy'?'The dummy goes to the parent, never to the baby. It has been on the floor and needs a wash.':'It stands still beside the parent, who takes '+THE(b)+' off its tray with the free hand.')
 posing(P,1.9);while(poseTo)yield;yield* P3.wait(.3)
 b.hand=mul(undo(handM(1)),b===bottle?move(...b.p):m);b.where='hand'
 {const U=copy(P);U.hands[1].to=P3.add(U.hands[1].to,[60,40,90]);posing(U,.9);while(poseTo)yield}
 const l=b.q.lap,h=b===bottle?128:6,L=handTo([l[0],l[1],l[2]+h],P3.norm(b===bottle?[-.35,-.5,-.75]:[-.12,-.5,-.85]),b===bottle?P3.norm([-.4,.8,0]):[0,-.2,-1])||copy(REST);posing(L,1.5);while(poseTo)yield
 b.where='lap';b.p=l.slice(0,3);b.yaw=l[3];st.given.push(b.k);posing(copy(REST),1.3);yield* P3.wait(.5);return true
}
// ================= the noise and the baby's sleep. Every number here is an assumption =================
const LOUD={step:36,arm:32,lift:35,slide:36,room:30},db=l=>10*Math.log10(l.reduce((s,v)=>s+Math.pow(10,v/10),0))
const kid={light:40,stir:0,stirs:0,awake:false,hush:false,at:LOUD.room,peak:LOUD.room,near:9999,t:0,wig:0}
function noiseStep(dt){
 const v=hyp(sim.v[0],sim.v[1])+Math.abs(sim.v[2])*1.2,far=p=>Math.max(300,P3.len(P3.sub(p,EAR)))/1000,off=p=>20*Math.log10(far(p)),here=[sim.pose[0],sim.pose[1],bot.z+30],l=[LOUD.room]
 if(sim.moving||v>4)l.push(LOUD.step+20*Math.log10(set.step*set.rate/(9*.62*GAITS.Trot.rate))-(isUp()?8:onRug(here[0],here[1])?5:0)-off(here))
 if(sim.arm)l.push(LOUD.arm-off(here));if(lift.moving)l.push(LOUD.lift-off([LX,LY,lift.z]));if(bottle.v>5)l.push(LOUD.slide-(isUp()?6:0)-off(bottle.p))
 const n=db(l);kid.at+=(n-kid.at)*(1-Math.exp(-dt/.25));if(st.busy)kid.peak=Math.max(kid.peak,kid.at)
 kid.t+=dt;kid.wig=Math.max(0,kid.wig-dt*.5)
 if(kid.awake)return
 const e=kid.at-kid.light;kid.stir=clamp(kid.stir+(e>0?e*.022:-.055)*dt,0,1)
 if(!kid.hush&&kid.stir>.5){kid.hush=true;kid.stirs++;kid.wig=1;if(rnd()<.1*kid.stirs){kid.awake=true;say('The baby has woken up. That was too loud.')}}
 if(kid.hush&&kid.stir<.12)kid.hush=false
}
/** Runs a routine, but stands stock still while the baby stirs. */
function* softly(g){let told=false,was='';for(;;){
 if(kid.awake){sim.order=[0,0,0];return 'awake'}
 if(kid.hush&&!lift.moving){sim.order=[0,0,0];if(!told){told=true;was=st.what;st.what='Keeping still';keepSaid=st.said;say('The baby stirs. It stops where it is and waits until the breathing is calm again.')}st.waited+=TICK;yield;continue}
 if(told){told=false;st.what=was;say(keepSaid)}
 const r=g.next();if(r.done)return r.value;yield}}
let keepSaid=''
// ================= the job =================
const st={busy:false,what:'Waiting',said:'',stage:-1,time:0,queue:[],given:[],lost:[],now:null,picks:0,misses:0,forced:0,joints:0,hits:{},pushed:0,waited:0,walked:0,ended:false,gap:0,n:0,log:[],spent:{}}
const say=t=>{st.said=t;const e=$('#task');if(e)e.textContent=t}
const STEPS=['The parent asks, in a whisper','Walk there, slowly and softly','Pick it up, or push it if it is too heavy','Up on the lift to the seat','Stand still while the free hand takes it','Back to the lift, wait for the next wish']
const phase=n=>{st.stage=n;if(!live)return;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
const WISH={remote:'“Could you bring me the remote?”',snack:'“I am hungry. Is there a snack somewhere?”',water:'“My water bottle, please.”',dummy:'“The dummy has fallen down. Can you get it?”'}
function* wishes(){
 {const b=loaded();if(b&&!st.given.includes(b.k)){st.now=b.k;yield* bring(b)}}
 while(st.queue.length){
  const k=st.queue[0],b=items[k];if(b.where==='lap'){st.queue.shift();continue}
  st.now=k;phase(0);st.what='Listening';say('The parent whispers: '+WISH[k]);yield* P3.wait(1.6)
  yield* goDown();yield* offLift();b.fail=0
  const ok=k==='water'?yield* fetchBottle():yield* pickUp(b)
  if(!ok){st.lost.push(k);st.queue.shift();st.log.push(['no way to',k]);say('It cannot get to '+THE(b)+' from any side. It says so and goes back.');yield* P3.wait(1.5);continue}
  if(yield* bring(b))st.queue=st.queue.filter(x=>x!==k);else{st.tries=(st.tries||0)+1;if(st.tries>4){st.lost.push(k);st.queue=st.queue.filter(x=>x!==k);st.log.push(['gave up',k])}}
 }
 phase(5);yield* goDown()
 if(!onLift()){mine.push=false;mine.goal=null;nav.build();if(lined()||(yield* nav.goTo(FRONT)))yield* stepTo(ON,pace.quiet?45:60,4,2)}
 if(onLift()&&!sitting())yield* lift.sit()
 if(onLift())lift.charging=true
}
function* bring(b){
 const r=yield* goUp(b);if(!r){st.log.push([r===null?'lost the bottle':'no way to the lift',b.k,st.what]);yield* goDown();if(b.where==='tray')return false;yield* offLift();return false}
 if(!(yield* handOver(b))){st.log.push(['out of reach',b.k,st.gap]);st.lost.push(b.k);st.queue=st.queue.filter(x=>x!==b.k);return true}
 mine.push=false;return true
}
function* job(){
 st.busy=true;st.ended=false;st.tries=0;const r=yield* softly(wishes())
 mine.push=false;st.now=null
 if(r==='awake'){yield* P3.wait(.5);if(sim.arm)yield* recover();st.busy=false;st.ended=true;phase(-1);st.what='The baby is awake';say('The baby has woken up after '+clock(st.time)+'. '+(pace.quiet?'Slow steps were still too loud for this light sleeper.':'Brisk steps are quicker, and louder.')+' The robot has stopped and stays where it is. Press New random start.');return}
 st.busy=false;st.ended=true;phase(-1);st.what='In the lift, charging'
 say((st.lost.length?'Brought '+(st.given.length||'nothing')+(st.given.length?' of '+(st.given.length+st.lost.length):'')+'. It could not bring '+st.lost.map(k=>THE(items[k])).join(' and ')+'.':'Everything is within reach of the free hand.')+' '+clock(st.time)+' in all, and the baby '+(kid.stirs?'stirred '+(kid.stirs===1?'once':kid.stirs+' times')+' but slept on.':'slept through it.'))
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
/** Stop: whatever it holds goes down, it stands on four feet, and the hand goes back to rest. */
function* recover(){
 sim.order=[0,0,0];lift.target=lift.z;lift.charging=false
 if(held){const b=held,m=mul(shinNow(1),b.hold);held=null;b.where='floor';b.p=[m[12],m[13],b.q.h/2];b.yaw=Math.atan2(m[1],m[0])/D;if(m[14]>60&&hyp(...toBody(bodyPose(),b.p))<120)b.p=[...toWorld(bodyPose(),[150,-120]),b.q.h/2];if(sim.arm)yield* P3.arm([...sim.arm.q.slice(0,3),Math.min(sim.arm.q[3]+20,70)],200)}
 for(const k of ORDER)if(items[k].where==='hand'){const b=items[k];b.where='lap';b.p=b.q.lap.slice(0,3);b.yaw=b.q.lap[3];if(!st.given.includes(k))st.given.push(k);st.queue=st.queue.filter(x=>x!==k)}
 if(poseTo||P3.len(P3.sub(pose.hands[1].to,REST.hands[1].to))>5)posing(copy(REST),1.2)
 if(sim.arm)yield* plant();while(!P3.still())yield;yield* standUp();yield* P3.lean(null);sim.leanAim=null
}
function* halt(){st.what='Stopping';yield* recover();st.busy=false;phase(-1);st.what='Stopped';say('Stopped. It stands on four feet. Press the big button to go on from here.')}
/** One more wish. */
function ask(k){const b=items[k];if(b.where==='lap'||b.where==='hand'||st.queue.includes(k))return false;st.queue.push(k);st.lost=st.lost.filter(x=>x!==k);return true}

// ================= a new start =================
function deal(go=0){
 P3.run(null);held=null;mine.goal=null;mine.push=false
 Object.assign(st,{busy:false,ended:false,time:0,queue:[],given:[],lost:[],now:null,picks:0,misses:0,forced:0,joints:0,hits:{},pushed:0,waited:0,walked:0,gap:0,log:[],what:'In the lift, charging',tries:0,spent:{}})
 Object.assign(kid,{light:35.5+rnd()*7.5,stir:0,stirs:0,awake:false,hush:false,at:LOUD.room,peak:LOUD.room,near:9999,wig:0})
 pose=copy(REST);poseTo=null;who.pose_(pose);poseDirty=true
 // soft blocks and balls that nobody has tidied away
 const inside=(x,y,m)=>x>AREA[0]+m&&x<AREA[2]-m&&y>AREA[1]+m&&y<AREA[3]-m;toys=[];for(const k of ORDER)items[k].where='away'
 const gap=(x,y)=>{let d=1e9;for(const s of solid())d=Math.min(d,s.length===4?boxGap(s,x,y):hyp(x-s[0],y-s[1])-s[2]);for(const k of [0,1]){const a=who.J['ankle'+k],t=who.J['toe'+k];for(const u of [0,.5,1])d=Math.min(d,hyp(x-a[0]-(t[0]-a[0])*u,y-a[1]-(t[1]-a[1])*u)-45)}return d}
 const n=4+Math.floor(rnd()*4);for(let k=0,t=0;k<n&&t<400;t++){const r=30+rnd()*22,x=AREA[0]+rnd()*(AREA[2]-AREA[0]),y=AREA[1]+rnd()*(60-AREA[1]);if(!inside(x,y,90)||gap(x,y)<r+25||hyp(x-FRONT[0],y-FRONT[1])<330||Math.abs(x-LX)<230&&y>FRONT[1]-100)continue;toys.push([x,y,r,Math.floor(rnd()*3),rnd()*360]);k++}
 const lay=k=>{const b=items[k];b.where='away';b.yaw=rnd()*360-180;b.fail=0
  for(let t=0;t<900;t++){
   // the dummy fell from the couch; the other things lie anywhere, now and then under the coffee table
   const z=rnd(),[x,y]=k==='dummy'?[-330+rnd()*760,-70-rnd()*330]:z<.3?[TABLE.x0+90+rnd()*(TABLE.x1-TABLE.x0-180),TABLE.y0+70+rnd()*(TABLE.y1-TABLE.y0-140)]:[AREA[0]+rnd()*(AREA[2]-AREA[0]),AREA[1]+rnd()*(0-AREA[1])]
   const m=k==='water'?95:26+(b.q.len||0)*.35;if(!inside(x,y,k==='water'?190:70)||gap(x,y)<m||hyp(x-FRONT[0],y-FRONT[1])<260||Math.abs(x-LX)<200&&y>FRONT[1]-120||ORDER.some(j=>items[j].where==='floor'&&hyp(items[j].p[0]-x,items[j].p[1]-y)<190))continue
   b.p=[x,y,k==='water'?0:k==='dummy'?13:b.q.h/2];b.where='floor';break}
 }
 for(const k of ORDER)lay(k)
 // each thing has to lie where the robot can get to it: not between the feet, not tight beside a table leg
 let fine=true;for(const k of ['remote','snack','dummy']){let t=0;while(!thingFree(items[k])&&++t<10)lay(k);if(t>=10){fine=false;break}}
 if(go<25&&!(fine&&bottleFree()))return deal(go+1)
 st.deals=go+1;setPace(pace.quiet);set.height=34;set.stance=0;lift.seat();nav.build();phase(-1);say('The parent cannot get up. '+ORDER.map(k=>KIND[k].the).join(', ').replace(/^./,c=>c.toUpperCase())+' are out of reach. Press the big button, or ask for one thing.')
}
// ---- every tick
const audit={}
app.tick=dt=>{
 if(st.busy){st.time+=dt;st.spent[st.what]=(st.spent[st.what]||0)+dt;st.walked+=hyp(sim.v[0],sim.v[1])*dt}
 lift.step(dt,sim.feet.map(f=>[f[0],f[1]]),P3.still());moveBody(dt);bottleStep(dt);trayStep(dt);noiseStep(dt)
 if(++st.n%12===0){                                        // for the tests: joints inside their limits, nothing of the robot inside furniture or near the baby
  const w=sim.q.findIndex((q,i)=>!allowed(i,q)||sim.bad[i]);if(w>=0){st.joints++;if(st.log.length<6&&!st.log.some(l=>l[0]==='joint'&&l[1]===st.what))st.log.push(['joint',st.what,w,sim.q[w].map(Math.round)])}
  const f=P3.legFrames(),base=P3.robotBase(),pts=[...[[70,-70,60],[70,70,60],[-69,-70,60],[-69,70,60]].map(p=>at(base,p)),...f.flatMap((m,i)=>[at(m[2],i<2?[66,0,0]:foot[i].p),at(m[1],[C.FEM,0,0])])]
  if(!audit.P||st.n%240===0)audit.P=[...toys,...tableLegs.map(p=>[...p,22]),...loose().filter(b=>b.k!=='water').map(b=>[b.p[0],b.p[1],6])]
  for(const p of pts){if(isUp())kid.near=Math.min(kid.near,toBaby(p));if(p[2]<120&&!isUp())for(const c of audit.P)if(hyp(p[0]-c[0],p[1]-c[1])<c[2]+2){const k=st.what;st.hits[k]=(st.hits[k]||0)+1}
   if(!isUp()&&p[2]<SEAT&&(boxGap([COUCH.x0,COUCH.y0,COUCH.x1,COUCH.y1],p[0],p[1])<0&&p[0]>COUCH.x0+4||boxGap(SHELF,p[0],p[1])<0))st.hits.box=(st.hits.box||0)+1
   if(st.what!=='Handing over'&&who.caps.some(([a,b,ra,rb])=>segGap(p,[a,b,Math.min(ra,rb)])<0)){const k='person '+st.what;st.hits[k]=(st.hits[k]||0)+1}}
 }
}
const report=()=>({what:st.what,busy:st.busy,t:Math.round(st.time),given:st.given.join(),lost:st.lost.join(),picks:st.picks,miss:st.misses,forced:st.forced,joints:st.joints,hits:st.hits,stirs:kid.stirs,awake:kid.awake,light:+kid.light.toFixed(1),peak:+kid.peak.toFixed(1),near:Math.round(kid.near),gap:st.gap,pushed:Math.round(st.pushed),waited:Math.round(st.waited),walked:Math.round(st.walked),bottle:[bottle.where,...bottle.p.map(Math.round)].join(),log:st.log,spent:Object.entries(st.spent).map(([k,v])=>k+' '+Math.round(v)).join(', ')})
// ================= drawing =================
const look={}
// a young family's room: cream walls, oak, a dusty blue sofa, a cot under paper flags. What is new stands outside AREA or above the robot.
function room(){
 const Q=DECOR,L=DECOR_LIVING,W=WALLY,LEFT=-1760,RIGHT=2700,OAK='#c08c58',C_=COUCH,cx=(TABLE.x0+TABLE.x1)/2,cy=(TABLE.y0+TABLE.y1)/2
 Q.planks({x0:LEFT,y0:-3000,x1:RIGHT,y1:W,w:128,l:1500,color:'#c2935f',vary:.09,seed:9})
 Q.wall({from:[RIGHT,W],to:[LEFT,W],color:'#ead9c4',h:2500});Q.wall({from:[LEFT,W],to:[LEFT,-3000],color:'#e4d3bf',h:2500});Q.wall({from:[RIGHT,-3000],to:[RIGHT,W],color:'#e4d3bf',h:2500})
 Q.window({at:[90,W,1060],w:1150,h:1080,curtains:'#f3ead9',rod:'#a8774a',closed:.2,seed:3})
 Q.rug({x0:RUGR[0],y0:RUGR[1],x1:RUGR[2],y1:RUGR[3],z:-4,t:5.2,style:'diamonds',c:['#efe6d3','#7d97a6','#d08a62','#dcb45c'],seed:5})
 // the sofa: its back leans as the parent does, its left end is open towards the lift
 L.couch({x0:C_.x0,x1:C_.x1+120,y0:C_.y0,y1:C_.y1,seat:SEAT,back:850,arm:600,armL:0,armR:120,n:2,gap:74,backD:335,lean:-30,fabric:'#7f97a8',walk:true,legs:'#a8774a',legR:18})
 L.cushionAt({at:[500,330,SEAT+4],turn:-16,color:'#dcb45c',mat:'knit',s:370,lean:-32,seed:4})
 Q.throwOver({x0:-150,x1:150,at:[C_.x1+60,C_.y0+300,0],turn:90,path:[[-74,250],[-66,560],[-44,606],[0,612],[44,606],[66,560],[74,380]],color:'#e8dcc6',stripes:'#d08a62',seed:3})
 {const n=scene.objects.length;lift.build();look.lift=scene.objects.slice(n)}Q.tableLamp({at:[LX+60,LY+50,lift.H],h:330,on:true,color:'#d9cdb8'});L.photo({at:[LX-90,LY+40,lift.H],turn:18,w:120,h:150,people:2,seed:2})
 P3.put({p:[RAMP.x0,RAMP.y0,.3,RAMP.x1,RAMP.y0,.3,RAMP.x1,RAMP.y1,10,RAMP.x0,RAMP.y1,10,RAMP.x0,RAMP.y1,0,RAMP.x1,RAMP.y1,0],i:[0,1,2,0,2,3,0,3,4,1,5,2]},{color:'#5b6b67',mat:'rubber'})
 // the coffee table, with what a tired parent has left on it
 Q.table({at:[cx,cy,0],w:TABLE.x1-TABLE.x0,d:TABLE.y1-TABLE.y0,h:TABLE.z,legs:'square',lr:21,inset:45,color:OAK});Q.mug({at:[TABLE.x1-150,TABLE.y1-130,TABLE.z],color:'#7d97a6',drink:'#6b4a2f',turn:-30});Q.bookStack({at:[TABLE.x0+190,TABLE.y0+150,TABLE.z],turn:12,n:2,colors:['#7d97a6','#efe6d3']})
 Q.piece({at:[TABLE.x0+420,TABLE.y0+280,TABLE.z]},to=>{to({color:'#e9f0ee',mat:'glass',rough:.12},Q.lathe(0,0,[[0,0],[25,0],[28,4],[28,96],[23,108],[0,108]],26));to({color:'#f7f1e2',mat:'gloss'},Q.lathe(0,0,[[28.4,14],[28.4,58]],26));to({color:'#8fb3b0',mat:'plastic'},Q.lathe(0,0,[[0,106],[27,106],[27,124],[20,130],[0,130]],26));to({color:'#e8c9a0',mat:'rubber'},Q.lathe(0,0,[[17,129],[13,138],[6,142],[5,152],[0,154]],20));to({color:'#7c8f8c',mat:'print'},...[30,42,54,66,78].map((z,k)=>box([k%2?-5:-9,-28.8,z],[k%2?5:9,-27.6,z+1.4])))})
 Q.piece({at:[TABLE.x1-300,TABLE.y0+120,TABLE.z],turn:-14},to=>to({color:'#f2ead8',mat:'cotton'},...[0,1,2].map(k=>Q.puff([-95+k*3,-70+k*3,k*9],[95-k*4,70-k*3,k*9+10],5,2,k+2,1.5,7))))
 // the low shelf: books at the back, a box, a soft rabbit on top
 {const [x0,y0,x1,y1]=SHELF;Q.bookshelf({at:[(x0+x1)/2,(y0+y1)/2+4,0],w:x1-x0-16,d:y1-y0-10,h:880,n:3,color:OAK,seed:7});Q.plant({at:[x1-90,y0+190,900],h:270,r:62,kind:'trailing',color:'#efe6d3',potMat:'ceramic'})
  Q.piece({at:[x0+140,y0+150,900],turn:-10},to=>{const f={color:'#cbb8a0',mat:'fur'},i={color:'#e9c3b0',mat:'velvet'};to(f,cushion([0,0,62],[52,44,62],1,1,14),cushion([0,-8,150],[42,38,40],1,1,14),...[-1,1].flatMap(s=>[cushion([s*20,2,220],[13,9,52],1,1,10),cushion([s*30,-44,20],[20,42,19],1,1,10),cushion([s*50,-14,80],[15,17,38],1,1,10)]));to(i,...[-1,1].map(s=>cushion([s*20,-6,222],[7,4,40],1,1,8)),cushion([0,-45,146],[7,5,5],1,1,8));to({color:'#2b211c',mat:'gloss'},...[-1,1].map(s=>cushion([s*16,-41,160],[4.5,3,4.5],1,1,8)));to({color:'#7d97a6',mat:'knit'},ring([0,-4,112],33,8,[0,0,1],24))})}
 Q.plant({at:[POT[0],POT[1],0],h:1500,kind:'fig',r:126,color:'#efe6d3',potMat:'ceramic',seed:4})
 // the cot in the corner, a basket of toys beside it, flags on the wall
 Q.piece({at:[2130,440,0]},to=>{const w=540,d=300,H=860,wd=Q.wood('#e9dcc4',Q.Z),wx=Q.wood('#e9dcc4',Q.X),wy=Q.wood('#e9dcc4',Q.Y);to(wd,...[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>roundBox([a*w-22,b*d-22,0],[a*w+22,b*d+22,H+20],8,2)));to(wx,...[-1,1].flatMap(b=>[H-20,300].map(z=>roundBox([-w,b*d-15,z],[w,b*d+15,z+38],8,2))));to(wy,...[-1,1].flatMap(a=>[H-20,300].map(z=>roundBox([a*w-15,-d,z],[a*w+15,d,z+38],8,2))));const g=[];for(let k=1;k<13;k++)for(const b of [-1,1])g.push(cylinder([-w+k*2*w/13,b*d,330],[-w+k*2*w/13,b*d,H-14],8,9));for(let k=1;k<7;k++)for(const a of [-1,1])g.push(cylinder([a*w,-d+k*2*d/7,330],[a*w,-d+k*2*d/7,H-14],8,9));to(wd,g)
  to({color:'#fbf8f0',mat:'cotton'},Q.puff([-w+18,-d+18,340],[w-18,d-18,450],24,5,3,1));to({color:'#d08a62',mat:'knit'},Q.puff([-w+26,-d+8,440],[20,d-24,482],16,9,8,6));to({color:'#efe6d3',mat:'knit'},Q.puff([0,-d+6,450],[70,d-22,492],16,7,9,4))})
 Q.basket({at:[1590,250,0],r:165,h:230,color:'#cda56c'});Q.piece({at:[1590,250,215]},to=>{const c=['#d08a62','#7d97a6','#dcb45c','#efe6d3','#8fa98d'];c.forEach((k,j)=>{const a=j*1.26;to({color:k,mat:j%2?'knit':'velvet'},cushion([Math.cos(a)*82,Math.sin(a)*82,24+j%3*14],[58,56,54],1,1,14))});to({color:'#c9a07a',mat:'fur'},cushion([10,0,86],[52,48,50],1,1,14),cushion([-30,0,136],[16,10,16],1,1,8),cushion([50,0,136],[16,10,16],1,1,8))})
 Q.piece({at:[2090,W,2030],cast:false},to=>{const c=['#d08a62','#7d97a6','#dcb45c','#8fa98d','#efe6d3'],P=k=>{const u=k/20;return [-560+1120*u,-12,-150*Math.sin(u*Math.PI)]};to({color:'#f7f1e2',mat:'cotton'},tube(Array.from({length:21},(_,k)=>P(k)),2.4,6));for(let k=0;k<10;k++){const a=P(k*2+.35),b=P(k*2+1.65),m=[(a[0]+b[0])/2,-15,(a[2]+b[2])/2-112];to({color:c[k%5],mat:'linen'},{p:[...a,...b,...m],i:[0,2,1]},{p:[...a,...b,...m],i:[0,1,2]})}})
 Q.picture({at:[-870,W,1520],w:380,h:480,art:'hills',frame:'#a8774a'});Q.picture({at:[-1380,W,1610],w:300,h:380,art:'leaf',frame:'#a8774a',colors:['#d08a62','#dcb45c','#7d97a6','#46586a']});Q.picture({at:[1210,W,1540],w:360,h:460,art:'abstract',frame:'#a8774a',colors:['#7d97a6','#dcb45c','#d08a62','#8fa98d'],seed:5});Q.socket({at:[-1420,W,300]})
 scene.lamps.push({p:[LX+60,LY+30,lift.H+250],color:'#ffd9a4',power:.5,reach:900})
}
/** The baby, lying on its front on the parent's chest, head turned to the side, asleep. */
function babyBuild(){
 const {skin,bone,blend}=FIG,both=f=>[f(1),f(-1)],K=(g,o,part)=>{const p=put(g,o);p.part=part;look.baby.push(p);return p};look.baby=[]
 const suit=blend([bone([0,-88,2],[0,58,6],60,51),...both(s=>bone([s*24,58,4],[s*56,50,-4],34,27)),...both(s=>bone([s*58,50,-6],[s*88,4,-16],26,21)),...both(s=>bone([s*88,4,-16],[s*80,44,-28],20,16)),...both(s=>bone([s*30,-96,-2],[s*82,-74,-16],36,28)),...both(s=>bone([s*82,-74,-16],[s*54,-136,-24],26,20)),...both(s=>bone([s*54,-136,-24],[s*50,-158,-22],21,18))],20)
 K(skin(suit,[-130,-195,-80],[130,115,90],6.5),{color:'#f3e6cc',mat:'cotton'},'body')
 K(skin(p=>Math.max(suit(p)-8,p[1]+6+8*Math.sin(p[0]*.04),-p[2]-34),[-140,-205,-60],[140,30,100],6.5),{color:'#8fb3b0',mat:'knit'},'body')
 K(merge(both(s=>cushion([s*79,54,-30],[15,16,11],1,1,10))),{color:'#e3b08f',mat:'skin'},'body')
 // the head in its own frame: face along -y, crown +z
 const head=blend([p=>hyp(p[0]/.97,p[1]/1.04,p[2])-59,...both(s=>bone([s*21,-32,-24],[s*19,-36,-18],23,23)),bone([0,-60,-10],[0,-64,-12],5,7),...both(s=>bone([s*57,4,-4],[s*60,6,-14],10,8)),bone([0,14,-60],[0,6,-44],26,32)],11)
 K(skin(head,[-80,-85,-95],[80,75,75],5),{color:'#e3b08f',mat:'skin'},'head')
 K(skin(p=>Math.max(hyp(p[0],p[1]-5,p[2]-4)-61.5,-(p[1]+22+Math.max(0,p[2]-20)*-1.05+Math.abs(p[0])*.1)),[-75,-75,-60],[75,80,80],5),{color:'#7a5236',mat:'velvet'},'head')
 look.lids=K(merge(both(s=>tube([[s*12,-59,1],[s*21,-59.5,-2.5],[s*31,-53,0]],1.7,6))),{color:'#8d5e49',cast:false},'head')
 look.eyes=K(merge(both(s=>cushion([s*21,-57,1],[6,4,7],1,1,8))),{color:'#2b211c',shine:.7,cast:false},'head')
 K(tube([[-9,-62.5,-29],[0,-65,-31],[9,-62.5,-29]],2,6),{color:'#b0523f',cast:false},'head');K(merge(both(s=>cushion([s*32,-52,-17],[9,4,7],1,1,8))),{color:'#e79c86',shine:0,cast:false},'head')
}
const HEADM=(()=>{const f=P3.norm([-.84,-.1,.5]),z=P3.norm(P3.sub([.06,1,.12],P3.mulS(f,P3.dot([.06,1,.12],f)))),y=P3.mulS(f,-1),x=P3.cross(y,z);return [...x,0,...y,0,...z,0,-4,126,10,1]})()
function showBaby(){
 const br=2.6*Math.sin(kid.t*3.1),w=kid.wig,s=Math.sin(kid.t*9)*w,B=mul(BABY,mul(move(s*4,0,br),turnZ(s*3))),up=kid.awake?1:0
 look.up=(look.up||0)+(up-(look.up||0))*.05
 for(const p of look.baby)p.model=p.part==='body'?B:mul(B,mul(mul(move(0,0,look.up*16),HEADM),mul(turnX(-look.up*24+s*4),turnZ(s*7))))
 look.lids.visible=!kid.awake;look.eyes.visible=kid.awake
}
function things(){
 const Q=DECOR,L=DECOR_LIVING,at0=(list,z)=>{for(const o of list)o.base=move(0,0,z);return list};look.item={}
 look.item.remote=at0(L.remote({l:132,w:32,h:13}),-6.5)
 look.item.snack=Q.piece({},to=>{const c={color:'#c9702a',mat:'print',rough:.3},f=(u,v,s)=>{const x=-43+86*u,e=Math.min(1,Math.sin(Math.min(1,u*5)*Math.PI/2),Math.sin(Math.min(1,(1-u)*5)*Math.PI/2)),y=(v-.5)*2,t=Math.pow(Math.max(0,1-y**4),.5);return [x,y*(16.6-.8*e),s*(1+6.2*e*t+.35*Math.sin(u*46+v*7)*e*(1-t))]};to(c,sheet_(f,1),sheet_(f,-1));to({color:'#e6b26c',mat:'print',rough:.3},...[-1,1].map(s=>DECOR.sheet(12,24,(u,v)=>[s*(42+u*10),(v-.5)*33,1.1*Math.sin(u*Math.PI*6)])));to({color:'#f4ecd8',mat:'print',rough:.35},DECOR.sheet(14,10,(u,v)=>{const q=f(.24+.52*u,.18+.64*v,1);return [q[0],q[1],q[2]+.35]}));to({color:'#7c4a2a',mat:'print'},DECOR.sheet(8,2,(u,v)=>{const q=f(.31+.30*u,.60+.10*v,1);return [q[0],q[1],q[2]+.7]}),DECOR.sheet(8,2,(u,v)=>{const q=f(.31+.18*u,.36+.06*v,1);return [q[0],q[1],q[2]+.7]}))})
 look.item.dummy=Q.piece({},to=>{to({color:'#8cc0b8',mat:'plastic',rough:.3},DECOR.sheet(30,8,(u,v)=>{const a=u*2*Math.PI,r=v,x=21*r*Math.cos(a)*(1-.16*Math.cos(a)**2*r),y=15*r*Math.sin(a);return [x,y,-8+3.4*(1-r*r)-2.2*Math.cos(2*a)*r*r]}),DECOR.sheet(30,8,(u,v)=>{const a=-u*2*Math.PI,r=v,x=21*r*Math.cos(a)*(1-.16*Math.cos(a)**2*r),y=15*r*Math.sin(a);return [x,y,-10.5+1.2*r-2.2*Math.cos(2*a)*r*r]}));to({color:'#f6f4ec',mat:'plastic',rough:.25},Q.lathe(0,0,[[0,-6],[8,-6],[8,-2.4],[6,-1],[0,-.6]],22),ring([0,0,2],11,2.3,[0,1,0],26));to({color:'#e2c08e',mat:'rubber',rough:.35},Q.lathe(0,0,[[0,-13],[3,-13],[4.6,-11.5],[4,-9],[0,-9]],16))})
 look.item.water=Q.piece({},to=>{to({color:'#6fa3bd',mat:'glass',rough:.12},Q.lathe(0,0,[[0,1],[26,1],[30,4],[31,10],[31,34],[29.4,38],[29.4,92],[31,96],[31,112],[28,124],[19,137],[17.5,146],[0,146]],36));to({color:'#f4f1e8',mat:'print'},Q.lathe(0,0,[[29.9,42],[29.9,88]],36));to({color:'#46586a',mat:'print'},Q.lathe(0,0,[[30.2,48],[30.2,52]],36),Q.lathe(0,0,[[30.2,78],[30.2,80]],36));to({color:'#ff6a00',mat:'plastic'},Q.lathe(0,0,[[0,142],[18.5,142],[19,144],[19,160],[17,167],[13,168],[0,168]],30),...Array.from({length:18},(_,k)=>{const a=k*20*D;return cylinder([Math.cos(a)*18.8,Math.sin(a)*18.8,144],[Math.cos(a)*18.8,Math.sin(a)*18.8,159],1,5)}));to({color:'#e8e4da',mat:'plastic'},ring([0,0,140.5],19,1.5,[0,0,1],28))})
 look.fork=P3.put(merge([roundBox([58,-34,8],[FORK.x0-1.2,34,24],2,2),...forkBars.slice(1).map(([a,b])=>{const M=[[a[0],a[1],16],[b[0],b[1],16]];return tube(M,5,14)}),roundBox([FORK.x0-6,-37,11],[FORK.x0+2,37,21],2,2),...forkBars.slice(1).map(([a,b])=>cushion([b[0],b[1],16],[5,5,5],1,1,8))]),{color:'#ff6a00',mat:'plastic'})
 look.toys=[]
}
const sheet_=(f,s)=>DECOR.sheet(24,14,(u,v)=>f(u,s>0?v:1-v,s))
/** Soft building blocks with a picture on each side, and knitted balls. */
function layToys(){
 const Q=DECOR,old=new Set(look.toys);scene.objects=scene.objects.filter(o=>!old.has(o));const C_=['#d08a62','#7d97a6','#dcb45c'],D_=['#f6ecd8','#f6ecd8','#6b4a34']
 look.toys=toys.flatMap(([x,y,r,k,a],n)=>{const s=r*.68;if(n%2){const R=r*.86;return Q.piece({at:[x,y,R],turn:a,tip:a%50},to=>{to({color:C_[k],mat:'knit'},cushion([0,0,0],[R,R,R],1,1,18));to({color:D_[k],mat:'knit'},Q.lathe(0,0,[-.22,-.11,0,.11,.22].map(v=>[Math.sqrt(1-v*v)*R+.9,v*R]),40));to({color:C_[(k+1)%3],mat:'knit'},Q.lathe(0,0,[.5,.56,.62].map(v=>[Math.sqrt(1-v*v)*R+.9,v*R]),36),Q.lathe(0,0,[-.62,-.56,-.5].map(v=>[Math.sqrt(1-v*v)*R+.9,v*R]),36))})}
  return Q.piece({at:[x,y,0],turn:a},to=>{to({color:C_[k],mat:'linen'},Q.puff([-s,-s,0],[s,s,2*s],s*.24,1.2,n+2,.4,5));const face=(...g)=>[[P3.ONE],[turnZ(90)],[turnZ(180)],[turnZ(270)],[mul(move(0,s,s),mul(turnX(-90),move(0,0,-s)))]].flatMap(([m],j)=>j===4?g.map(q=>moved_(q,mul(move(0,0,s),mul(turnX(-90),move(0,0,-s))))):g.map(q=>moved_(q,m)));const e=s+1.9
   to({color:D_[k],mat:'cotton'},...face(n%4===0?star(s*.56,s,-e):P3.cylinder([0,-e,s],[0,-e+1.5,s],s*.5,26)));to({color:C_[(k+1)%3],mat:'cotton'},...face(n%4===0?P3.cylinder([0,-e-.5,s],[0,-e+1,s],s*.2,16):star(s*.36,s,-e-.5)))})})
 look.laid=toys
}
const moved_=(g,m)=>P3.moved(g,m),star=(r,z,y)=>{const p=[0,y,z],i=[];for(let k=0;k<10;k++){const a=k*36*D,q=k%2?r*.45:r;p.push(Math.sin(a)*q,y,z+Math.cos(a)*q)}for(let k=0;k<10;k++)i.push(0,1+(k+1)%10,1+k,0,1+k,1+(k+1)%10);return {p,i}}
function showThings(){
 if(look.laid!==toys)layToys();const base=P3.robotBase();look.fork.model=base
 for(const k of ORDER){const b=items[k],m=b.where==='claw'?mul(shinNow(1),b.hold):b.where==='tray'?mul(base,mul(move(...b.rel),turnZ(b.ry))):b.where==='hand'?mul(handM(1),b.hand):thingAt(b);for(const o of look.item[k]){o.model=o.base?mul(m,o.base):m;o.visible=b.where!=='away'}}
}
const VIEWS={Room:()=>({az:-109,el:18,dist:4000,at:[0,-260,470]}),'The two on the couch':()=>({az:-122,el:20,dist:2300,at:[-60,300,760]}),'The lift':()=>({az:-104,el:17,dist:2300,at:[LX+120,150,390]}),'From above':()=>({az:-90,el:86,dist:4300,at:[0,-450,0]})}
const cam={follow:false,shown:0}
function setView(n){Object.assign(view,VIEWS[n]());cam.follow=false;if(stage.clientWidth<560)view.dist*=1.15;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels);s('#soft',pace.quiet);s('#brisk',!pace.quiet)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const wake=()=>{if(app.paused){app.paused=false;marks()}},shuffle=l=>{for(let k=l.length-1;k>0;k--){const j=Math.floor(rnd()*(k+1));[l[k],l[j]]=[l[j],l[k]]}return l}
function begin(list){
 if(kid.awake){say('The baby is awake. Press New random start.');return}
 wake();const n=list.filter(ask).length;if(!n&&!st.queue.length&&!loaded()){say('Everything is already within reach. Press New random start.');return}
 if(!st.busy){if(st.ended&&!st.given.length)st.time=0;P3.run(job)}else if(n)say('That is on the list too.')
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow){view.dist=Math.min(view.dist,1700);view.el=Math.max(view.el,20)}marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>begin(shuffle(ORDER.filter(k=>items[k].where!=='lap')))
 for(const k of ORDER)$('#ask-'+k).onclick=()=>{if(items[k].where==='lap'||items[k].where==='hand'){say('The parent already has '+THE(items[k])+'.');return}if(st.queue.includes(k)&&st.busy){say('It is already on its list.');return}begin([k])}
 $('#stop').onclick=()=>{if(!st.busy){say('The robot is not working.');return}wake();P3.run(halt)}
 $('#soft').onclick=()=>{setPace(true);marks()};$('#brisk').onclick=()=>{setPace(false);marks()}
 $('#new').onclick=()=>{wake();deal();setView('Room')}
 scene.labels=[...ORDER.map(k=>({text:k==='water'?'Water bottle, 280 g':KIND[k].name.replace(/^./,c=>c.toUpperCase())+', '+KIND[k].g+' g',p:()=>{const b=items[k];return b.where==='floor'?[b.p[0],b.p[1],b.p[2]+(k==='water'?150:12)]:b.where==='lap'?null:b.where==='tray'?at(P3.robotBase(),b.rel):null},dx:36,dy:-54})),
  {text:'Fork for the bottle',p:()=>at(P3.robotBase(),[112,34,16]),dx:-150,dy:44},{text:'Charging station and lift',p:[LX,LY-150,SEAT+230],dx:-120,dy:-50},{text:'Free hand',p:()=>who.J.hand1,dx:-130,dy:-30},{text:'Asleep',p:()=>kid.awake?null:EAR,dx:40,dy:-60}]
 app.speed=2;marks()
}
app.frame=dt=>{
 if(poseDirty){poseDirty=false;who.pose(pose)}
 lift.frame();showBaby();showThings()
 if(cam.follow){const b=at(P3.robotBase(),[40,0,40]),k=1-Math.exp(-dt/.5);view.at=view.at.map((x,c)=>x+(b[c]-x)*k)}
 if(performance.now()-cam.shown>200){cam.shown=performance.now()
  P3.stats([['Within reach now',st.given.length+' of 4'],['Asked for',st.now?KIND[st.now].name:'nothing'],['At the baby’s ear, assumed',Math.round(kid.at)+' dB'],['Loudest so far',Math.round(kid.peak)+' dB'],['The baby',kid.awake?'awake':kid.hush?'stirs':kid.stir>.15?'sleeps lightly':'sleeps'],['Times it stirred',kid.stirs],['Nearest to the baby',kid.near<9000?(kid.near/10).toFixed(0)+' cm':'–'],['Time',clock(st.time)],['Now',st.what]])}
}
if(live){const first_=scene.objects.length;room();DECOR_LIVING.join(first_,look);who.build();babyBuild();things();scene.centre=[0,-250,250];scene.radius=2300;scene.sky='#eadfce';scene.sun=P3.norm([-.5,-.68,1.05]);DECOR.sunbeam({u:350,z:900,w:1500,h:1250,k:.55});page();deal();Object.assign(view,{min:350,max:8000});setView('Room')}
P3.start()
return {st,items,kid,lift,who,nav,setPace,ask,job,halt,deal,report,bottle,pose:()=>pose,toys:()=>toys,set seed(v){seed=v|0}}
})()
if(typeof module!=='undefined'&&module)module.exports=NAP
