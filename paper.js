'use strict'
// Bringing toilet paper: the hall, the bathroom, the roll and the routine. Loaded after play3d.js and play3d-person.js.
// x east, y north, z up, mm. The hall runs west to east; its east end is the bathroom door. Behind the door, to the left, a frosted
// screen hides whoever is sitting there. The robot carries the roll on a peg that sticks out behind it like a tail, so it has to
// come in backwards, with its camera towards the hall.
// The roll is simulated as a rigid cylinder (weight, friction, tipping, sliding, rolling). The robot goes through the same kinematics
// as the other pages: the gait places the feet, the claw's joints are solved from where its tip has to be, inside the design's limits.
const PAPER=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,view,scene,bot,app,TICK,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(){}})
const refresh=live?P3.refresh:()=>{}
let seed=(live?Math.floor(Math.random()*1e9):7)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const ran=(a,b)=>a+(b-a)*rnd(),pickOf=a=>a[Math.floor(rnd()*a.length)]
const dir=a=>[Math.cos(a*D),Math.sin(a*D)],hyp=Math.hypot,dot3=P3.dot,crs=P3.cross

// ---- the rooms
const HW=-2900,HY=560,WX=-110,DY=380,BX=1750,BS=-620,BN=1250    // hall: west end, half its width; the wall with the door is x=WX..0, the opening y=-DY..DY; bathroom: east, south, north
const CUP={x0:-2250,x1:-1650,y:900}                             // cupboard in the hall's north wall
const STORE={x0:-2190,x1:-1710,y0:606,y1:770,h:5,spots:[-2085,-1815]}   // the low open basket on the cupboard floor
const STRIP={x0:-75,x1:-35,h:12},MAT={x0:300,x1:820,y0:-40,y1:430,h:10}   // door strip, bath mat
const LEAF={len:750,t:36}                                       // door leaf, hinged at (0,-DY), opens into the bathroom
const SCREEN={y:520,x1:700,z0:300,z1:1500}
const SEAT=[330,800,420],HAND=[480,570]                         // where the person sits; where the roll is held out
const HOMEPOSE=[-2560,-230,0]
const inR=(x,y,r)=>x>r.x0&&x<r.x1&&y>r.y0&&y<r.y1
const floorAt=(x,y)=>x>STRIP.x0&&x<STRIP.x1&&Math.abs(y)<DY?STRIP.h:x>0?inR(x,y,MAT)?MAT.h:0:inR(x,y,STORE)?STORE.h:0
bot.ground=floorAt
// things as upright boxes, turned about z: {name, c:[x,y], h:[half length, half width], z:[bottom, top], a:degrees}
const solids=[],things=[]
const thing=(name,c,h,z,a=0)=>({name,c,h,z,a,u:dir(a)})
const wallBox=(name,x0,x1,y0,y1,z0=0,z1=2300)=>solids.push(thing(name,[(x0+x1)/2,(y0+y1)/2],[(x1-x0)/2,(y1-y0)/2],[z0,z1]))
wallBox('hall wall',HW-60,CUP.x0,HY,HY+110);wallBox('hall wall',CUP.x1,0,HY,HY+110);wallBox('cupboard',CUP.x0-60,CUP.x0,HY,CUP.y);wallBox('cupboard',CUP.x1,CUP.x1+60,HY,CUP.y);wallBox('cupboard',CUP.x0,CUP.x1,CUP.y,CUP.y+60)
wallBox('hall wall',HW-60,0,-HY-110,-HY);wallBox('hall wall',HW-110,HW,-HY,HY)
wallBox('door frame',WX,0,DY,HY);wallBox('door frame',WX,0,-HY,-DY);wallBox('bathroom wall',-60,0,HY,BN);wallBox('bathroom wall',0,BX,BS-60,BS);wallBox('bathroom wall',BX,BX+60,BS,BN)
wallBox('cupboard shelf',CUP.x0,CUP.x1,HY,CUP.y,420,440);wallBox('screen',0,SCREEN.x1,SCREEN.y-8,SCREEN.y+8,SCREEN.z0,SCREEN.z1)
wallBox('toilet',0,640,690,910,0,420);wallBox('foot',735,930,628,972,0,120)
const local=(b,x,y)=>{const dx=x-b.c[0],dy=y-b.c[1];return [dx*b.u[0]+dy*b.u[1],-dx*b.u[1]+dy*b.u[0]]}
const gap=(b,x,y)=>{const l=local(b,x,y),dx=Math.abs(l[0])-b.h[0],dy=Math.abs(l[1])-b.h[1];return dx<0&&dy<0?Math.max(dx,dy):hyp(Math.max(dx,0),Math.max(dy,0))}
const lowSolids=solids.filter(b=>b.z[0]<140),low=()=>{const l=[...lowSolids,...things];if(spare.c)l.push(thing('other roll',spare.c,[spare.L/2,spare.R],[0,115],spare.a));if(dud.c)l.push(thing('other roll',dud.c,[Math.abs(dud.a[2])>.5?dud.R:dud.L/2,dud.R],[0,115],Math.atan2(dud.a[1],dud.a[0])/D));return l}

// ---- the roll: a rigid cylinder with a hole through it, worked out 960 times a second. mm and kg, so forces come out in thousandths of a newton.
const GR=9810,SUB=4,DT=TICK/SUB,HOLE=20,FMAX=4000,ROLLING=.02
const roll={R:55,L:104,m:.13,mu:.38,c:[0,0,55],a:[1,0,0],u:[0,1,0],v:[0,0,0],w:[0,0,0],asleep:false,still:0,at:'floor',push:0,peak:0,squashed:false,loose:false,near:[]}
// roll.at: 'floor', 'peg' (on the robot), 'user' (being dragged), 'hand' (the person has it)
const pushers=[]                                                // parts of the robot that can push the roll: balls {p,q (where it was a tick ago),r,on,mu}
const setAxis=(r,a,u)=>{r.a=P3.norm(a);const t=u&&Math.abs(dot3(P3.norm(u),r.a))<.9?u:Math.abs(r.a[2])<.9?[0,0,1]:[1,0,0];r.u=P3.norm(P3.sub(t,P3.mulS(r.a,dot3(t,r.a))))}
const lying=()=>Math.abs(roll.a[2])<.2,upright=()=>Math.abs(roll.a[2])>.95
function velAt(r,p){const d=[p[0]-r.c[0],p[1]-r.c[1],p[2]-r.c[2]],w=r.w;return [r.v[0]+w[1]*d[2]-w[2]*d[1],r.v[1]+w[2]*d[0]-w[0]*d[2],r.v[2]+w[0]*d[1]-w[1]*d[0]]}
/** Something pushes the roll at p along n, pressed in by depth, with friction mu. vo: how that something moves. Returns the push. */
function contact(r,p,n,depth,k,mu,vo,F,T,cap=1e9){
 const v=velAt(r,p);if(vo)for(let j=0;j<3;j++)v[j]-=vo[j]
 const vn=dot3(v,n),N=Math.min(cap,Math.max(0,k*depth-.5*Math.sqrt(k*r.m)*vn));if(!N)return 0
 const t=[v[0]-n[0]*vn,v[1]-n[1]*vn,v[2]-n[2]*vn],g=mu*N/Math.max(hyp(...t),8),f=[n[0]*N-t[0]*g,n[1]*N-t[1]*g,n[2]*N-t[2]*g],d=[p[0]-r.c[0],p[1]-r.c[1],p[2]-r.c[2]]
 F[0]+=f[0];F[1]+=f[1];F[2]+=f[2];T[0]+=d[1]*f[2]-d[2]*f[1];T[1]+=d[2]*f[0]-d[0]*f[2];T[2]+=d[0]*f[1]-d[1]*f[0];return N
}
/** Where a ball at p touches the roll: {q, n (from the roll to the ball), pen} or null. */
function touching(r,p,rad,thin){
 const d=[p[0]-r.c[0],p[1]-r.c[1],p[2]-r.c[2]],h=dot3(d,r.a),q=[d[0]-r.a[0]*h,d[1]-r.a[1]*h,d[2]-r.a[2]*h],s=hyp(...q)||1e-6,H=r.L/2
 if(thin){const e=Math.sign(h),deep=H-Math.abs(h);return s<r.R-.4&&deep>-rad&&deep<12&&e*r.a[2]<.2?{q:[0,1,2].map(k=>r.c[k]+r.a[k]*e*H+q[k]),n:r.a.map(x=>x*e),pen:rad+deep}:null}   // the thin blade: it slips under an end face and can only push on that face
 if(Math.abs(h)>H+rad||s>r.R+rad)return null
 if(Math.abs(h)<H&&s<r.R){                                      // the ball's middle is inside: out by the shorter way
  if(r.R-s<H-Math.abs(h)){const n=q.map(x=>x/s);return {q:n.map((x,k)=>r.c[k]+r.a[k]*h+x*r.R),n,pen:rad+r.R-s}}
  const n=r.a.map(x=>x*Math.sign(h));return {q:n.map((x,k)=>r.c[k]+x*H+q[k]),n,pen:rad+H-Math.abs(h)}
 }
 const hh=clamp(h,-H,H),ss=Math.min(s,r.R),P=[0,1,2].map(k=>r.c[k]+r.a[k]*hh+q[k]/s*ss),e=[p[0]-P[0],p[1]-P[1],p[2]-P[2]],l=hyp(...e)
 return l<rad?{q:P,n:l>1e-6?e.map(x=>x/l):q.map(x=>x/s),pen:rad-l}:null
}
function stepRoll(r,dt,part){
 const F=[0,0,-r.m*GR],T=[0,0,0],K=2600,tilt=Math.acos(Math.min(1,Math.abs(r.a[2])))/D,w=clamp((tilt-2)/8,0,1),vv=crs(r.a,r.u);let load=0
 const rim=(s,j,n)=>{const c=Math.cos(j/n*2*Math.PI)*r.R,q=Math.sin(j/n*2*Math.PI)*r.R;return [0,1,2].map(k=>r.c[k]+r.a[k]*s*r.L/2+r.u[k]*c+vv[k]*q)}
 for(const s of [-1,1]){
  if(w>0){                                                      // tilted or lying: the lowest point of this rim, exactly, so that it rolls smoothly
   const l=hyp(r.a[0],r.a[1])||1,d=[r.a[0]*r.a[2]/l,r.a[1]*r.a[2]/l,-l],p=[0,1,2].map(k=>r.c[k]+r.a[k]*s*r.L/2+d[k]*r.R),z=floorAt(p[0],p[1])-p[2]
   if(z>0)load+=contact(r,p,[0,0,1],z,K*w,r.mu,null,F,T)
  }
  if(w<1&&s*r.a[2]<0)for(let j=0;j<8;j++){const p=rim(s,j,8),z=floorAt(p[0],p[1])-p[2];if(z>0)load+=contact(r,p,[0,0,1],z,K*.5*(1-w),r.mu,null,F,T)}
  for(const b of r.near)for(let j=0;j<8;j++){                   // walls and furniture
   const p=rim(s,j,8);if(p[2]>b.z[1]||p[2]<b.z[0])continue
   const q=local(b,p[0],p[1]),ox=b.h[0]-Math.abs(q[0]),oy=b.h[1]-Math.abs(q[1]);if(ox<=0||oy<=0)continue
   const sx=Math.sign(q[0]),sy=Math.sign(q[1]),n=ox<oy?[b.u[0]*sx,b.u[1]*sx,0]:[-b.u[1]*sy,b.u[0]*sy,0];contact(r,p,n,Math.min(ox,oy,12),K*.6,.3,null,F,T)
  }
 }
 r.push=0
 for(const b of pushers)if(b.on){
  const p=[0,1,2].map(k=>b.q[k]+(b.p[k]-b.q[k])*part),h=touching(r,p,b.r,b.thin);if(!h)continue
  const N=contact(r,h.q,h.n.map(x=>-x),h.pen,K,b.mu,b.v||b.p.map((x,k)=>(x-b.q[k])/TICK),F,T,FMAX);if(b.tool)r.push+=N
 }
 const spin=dot3(r.w,r.a),M=-ROLLING*r.R*load*clamp(spin/.3,-1,1);for(let k=0;k<3;k++)T[k]+=r.a[k]*M
 const Ia=r.m*(r.R*r.R+HOLE*HOLE)/2,Ip=r.m*(3*(r.R*r.R+HOLE*HOLE)+r.L*r.L)/12,ta=dot3(T,r.a)
 for(let k=0;k<3;k++){r.v[k]+=F[k]/r.m*dt;r.w[k]+=(r.a[k]*ta/Ia+(T[k]-r.a[k]*ta)/Ip)*dt}
 for(let k=0;k<3;k++)r.c[k]+=r.v[k]*dt
 const da=crs(r.w,r.a),du=crs(r.w,r.u);setAxis(r,r.a.map((x,k)=>x+da[k]*dt),r.u.map((x,k)=>x+du[k]*dt))
}
const wake=()=>{roll.asleep=false;roll.still=0}
/** The loose end: while a roll with a loose end rolls along the floor one way, it leaves its paper behind. */
const trail={pts:[],sense:0,dirty:true}
function unroll(){
 if(!roll.loose||!lying()||roll.at!=='floor')return
 const p=[roll.c[0],roll.c[1]],last=trail.pts[trail.pts.length-1],n=[-roll.a[1],roll.a[0]]
 if(!last){trail.pts.push({p,n});return}
 const d=[p[0]-last.p[0],p[1]-last.p[1]],g=hyp(...d);if(g<14)return
 const along=d[0]*n[0]+d[1]*n[1];if(Math.abs(along)<g*.7){trail.pts.push({p,n,cut:true});return}   // it slid rather than rolled
 const s=Math.sign(along)*(dot3(crs([0,0,1],[...n,0]),roll.a)>0?1:-1);if(!trail.sense)trail.sense=s
 if(s===trail.sense&&trail.pts.length<260){trail.pts.push({p,n});trail.dirty=true}
}
const trailLength=()=>trail.pts.reduce((t,p,k)=>t+(k&&!p.cut?hyp(p.p[0]-trail.pts[k-1].p[0],p.p[1]-trail.pts[k-1].p[1]):0),0)

// ---- the tools. The peg: a bar on a clip at the back of the tray. The scoop: a thin springy blade, held in the front left claw, kept across the tray.
const PEG={z:46,r:5,stop:-120,tip:-246,bar:-69}
const pegAt=()=>PEG.stop-roll.L/2                               // where along the body the middle of a carried roll is
const LOW=14,HIGH=43,MID_=36                                    // body heights: kneeling to get the peg into the tube, carrying, and walking without a load
const BEND=18,BLADE=58,TIP=[72+BLADE*Math.cos(BEND*D),0,4+BLADE*Math.sin(BEND*D)],CLAWTIP=[62,0,0]
const Q_CRADLE=[40,112,-72,15],Q_OPEN=[40,112,-72,30],Q_LIFT=[40,100,-60,15]
const scoop={held:false,flat:false},FLAT=[TIP[0]-24*Math.cos(BEND*D),0,TIP[2]-24*Math.sin(BEND*D)]
const FP={x0:-146,x1:157,y:134}                                 // the ground the robot covers, and its tail behind that
const corners=(p,x0,x1,y)=>[[x0,-y],[x1,-y],[x1,y],[x0,y]].map(q=>toWorld(p,q))
function overlap(P,b){                                          // a convex four-corner patch of floor against a thing
 const B=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([i,j])=>[b.c[0]+b.u[0]*i*b.h[0]-b.u[1]*j*b.h[1],b.c[1]+b.u[1]*i*b.h[0]+b.u[0]*j*b.h[1]])
 for(const Q of [P,B])for(let k=0;k<2;k++){const n=[Q[k+1][1]-Q[k][1],Q[k][0]-Q[k+1][0]],r=S=>S.map(q=>q[0]*n[0]+q[1]*n[1]),s=r(P),t=r(B);if(Math.max(...s)<=Math.min(...t)||Math.max(...t)<=Math.min(...s))return false}
 return true
}
/** Is there room for the robot to stand at a pose? tail: half width of what is behind it (the bare peg, or the roll). */
function fits(p,tail=9,withRoll=true,grow=0){
 const body=corners(p,FP.x0-grow,FP.x1+grow,FP.y+grow),back_=corners(p,PEG.tip-6,PEG.stop,tail+grow)
 for(const b of low()){if(b.name==='screen')continue;if(overlap(body,b)||overlap(back_,b))return false}
 if(withRoll&&roll.at==='floor'){const b=rollBox();if(overlap(body,b))return false}
 return p[0]>HW&&p[0]<BX
}
const rollBox=(c=roll.c,a=roll.a)=>upright()&&a===roll.a?thing('roll',[c[0],c[1]],[roll.R,roll.R],[0,120]):thing('roll',[c[0],c[1]],[roll.L/2,roll.R],[0,120],Math.atan2(a[1],a[0])/D)
/** A way for the robot's middle from a to b that keeps clear of everything, or null: a grid search, then the corners cut. */
const CELL=40,GX=Math.ceil((WX-HW+60)/CELL),GY=Math.ceil(2*HY/CELL)
function way(a,b,need=165,withRoll=true){
 const list=low().filter(o=>o.name!=='door frame'||true),rb=withRoll&&roll.at==='floor'?rollBox():null,pos=n=>[HW+(n%GX+.5)*CELL,-HY+(Math.floor(n/GX)+.5)*CELL]
 const id=p=>clamp(Math.floor((p[1]+HY)/CELL),0,GY-1)*GX+clamp(Math.floor((p[0]-HW)/CELL),0,GX-1),s=id(a),t=id(b)
 const free=(x,y)=>{let g=1e9;for(const o of list){g=Math.min(g,gap(o,x,y));if(g<60)break}if(rb)g=Math.min(g,gap(rb,x,y));return g}
 const memo=new Map(),room=n=>{if(!memo.has(n))memo.set(n,free(...pos(n)));return memo.get(n)}
 const near_=n=>{const p=pos(n);return hyp(p[0]-a[0],p[1]-a[1])<230||hyp(p[0]-b[0],p[1]-b[1])<230}
 const cost=new Float32Array(GX*GY).fill(1e9),from=new Int32Array(GX*GY).fill(-1),open=[[0,s]];cost[s]=0
 while(open.length){
  let m=0;for(let k=1;k<open.length;k++)if(open[k][0]<open[m][0])m=k
  const [,n]=open.splice(m,1)[0];if(n===t)break;if(n<0)continue
  const x=n%GX,y=Math.floor(n/GX)
  for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++){
   if(!i&&!j)continue;const X=x+i,Y=y+j;if(X<0||Y<0||X>=GX||Y>=GY)continue
   const q=Y*GX+X,g=room(q);if(g<need&&!(near_(q)&&g>118)&&q!==t)continue
   const c=cost[n]+hyp(i,j)*CELL*(1+Math.max(0,240-g)/90+(facing([...pos(q),Math.atan2(j,i)/D])<SHY?12:0));if(c<cost[q]-1e-3){cost[q]=c;from[q]=n;const e=pos(q);open.push([c+hyp(e[0]-b[0],e[1]-b[1]),q])}
  }
 }
 if(from[t]<0&&s!==t)return null
 const raw=[b];for(let n=from[t];n>=0&&n!==s;n=from[n])raw.push(pos(n));raw.push(a);raw.reverse()
 const clear=(p,q)=>{const l=hyp(q[0]-p[0],q[1]-p[1]),n=Math.ceil(l/40);for(let k=1;k<n;k++){const e=[p[0]+(q[0]-p[0])*k/n,p[1]+(q[1]-p[1])*k/n];if(free(...e)<need+14&&!(hyp(e[0]-a[0],e[1]-a[1])<230||hyp(e[0]-b[0],e[1]-b[1])<230&&free(...e)>118))return false;if(facing([...e,Math.atan2(q[1]-p[1],q[0]-p[0])/D])<SHY&&!(hyp(e[0]-a[0],e[1]-a[1])<230))return false}return true}
 const out=[];let k=0;while(k<raw.length-1){let j=raw.length-1;while(j>k+1&&!clear(raw[k],raw[j]))j--;out.push(raw[j]);k=j}
 return out
}
const lengthOf=(a,w)=>w.reduce((s,p)=>{const d=hyp(p[0]-s[1][0],p[1]-s[1][1]);return [s[0]+d,p]},[0,a])[0]

// ---- the door: one hinge with friction, pushed by whatever part of the robot is against it
const door={a:20,torque:1.1,shut:false,push:0,by:'',stuck:false}
const leafDirs=()=>{const a=door.a*D;return [[Math.sin(a),Math.cos(a)],[Math.cos(a),-Math.sin(a)]]}
/** A point on the hall side of the leaf, s from the hinge, off mm in front of it. */
const onLeaf=(s,off=0,a=door.a)=>{const c=Math.cos(a*D),q=Math.sin(a*D);return [q*s-c*(LEAF.t+off),-DY+c*s+q*(LEAF.t+off)]}
const MAXPUSH=4;let leaving=false                                // walking away from a door that will not move
function pushDoor(){
 door.push=0;const b=bodyPose();if(b[0]<-520||b[0]>900)return
 const pts=[[...toWorld(b,[PEG.tip,0]),'tail tip'],...[2,3].map(i=>{const o=toWorld(sim.pose,[0,0]),f=sim.feet[i],d=hyp(f[0]-o[0],f[1]-o[1])||1;return [f[0]+(f[0]-o[0])/d*14,f[1]+(f[1]-o[1])/d*14,'leg']})]
 if(roll.at==='peg')for(const s of [-1,1])pts.push([...toWorld(b,[pegAt()-roll.L/2,s*roll.R]),'roll'])
 for(let n=0;n<2;n++){
  const [e,q]=leafDirs();let best=0,who=null
  for(const p of pts){const x=p[0],y=p[1]+DY,s=x*e[0]+y*e[1],pen=x*q[0]+y*q[1]+LEAF.t;if(s>40&&s<LEAF.len+2&&pen>0&&pen<120&&pen/s>best){best=pen/s;who=[p[2],s]}}
  if(!who)return
  const N=door.torque*1000/who[1];door.push=door.shut?MAXPUSH:N;door.by=who[0]
  if(door.shut||N>MAXPUSH){door.stuck=!leaving;return}
  door.a=Math.min(88,door.a+best/D)
 }
}

// ---- putting out a new day
const kinds=['basket','side','standing','wall','squashed'],KIND={basket:'in the basket',side:'lying in the hall',standing:'standing in the hall',wall:'rolled up against the wall',squashed:'in the hall, tube squashed'}
const spare={c:null,a:90,R:55,L:104,m:.13},dud={c:null,a:[1,0,0],u:[0,1,0],R:55,L:104,squashed:true}   // a second roll in the basket, and one that was given up on
let last=''
function place_(c,a){roll.c=[c[0],c[1],Math.abs(a[2])>.5?roll.L/2+floorAt(c[0],c[1]):roll.R+floorAt(c[0],c[1])];setAxis(roll,a);roll.v=[0,0,0];roll.w=[0,0,0];wake()}
function clutter(){
 things.length=0
 const free=(x,y,r)=>solids.every(b=>gap(b,x,y)>r)&&things.every(b=>gap(b,x,y)>r+90)
 {const n=rnd()<.5?1:-1;things.push(thing('laundry basket',[ran(-1500,-1000),n*(HY-150)],[185,125],[0,250],ran(-4,4)))}
 for(let k=0,t=0,n=2+Math.floor(rnd()*3);k<n&&t<200;t++){const x=ran(-2300,-1040),y=ran(-480,480),a=ran(0,360);if(Math.abs(x+1950)<430&&y>-15||!free(x,y,140)||hyp(x-HOMEPOSE[0],y-HOMEPOSE[1])<420)continue;things.push(thing('shoe',[x,y],[138,48],[0,95],a));k++}
}
const stock=k=>{Object.assign(spare,{R:ran(50,58),L:ran(98,109),m:ran(.095,.17),a:90+ran(-2,2)});spare.c=[STORE.spots[k]+ran(-5,5),622+spare.L/2+ran(0,8),spare.R+STORE.h]}
function newDay(kind,shut){
 kind=kind||pickOf(kinds.filter(k=>k!==last&&(k!=='squashed'||rnd()<.7)))
 state.kind=last=kind;P3.run(null);scoop.held=false;state.busy=false;state.tries=0;trail.pts=[];trail.sense=0;trail.dirty=true;hand.phase='away';hand.z=900;state.reset=true
 for(let go=0;go<400;go++){
  Object.assign(roll,{R:ran(50,58),L:ran(98,109),m:ran(.095,.17),mu:ran(.3,.45),at:'floor',squashed:kind==='squashed',loose:kind==='wall'||kind==='squashed'||rnd()<.3,push:0,peak:0,held:0})
  door.shut=shut??rnd()<.1;door.a=door.shut?0:rnd()<.2?ran(45,75):ran(9,45);door.torque=rnd()<.08?ran(2.2,2.8):ran(.7,1.8);door.stuck=false
  clutter();mode('free');P3.teleport(HOMEPOSE[0]+ran(-40,60),HOMEPOSE[1]+ran(-60,60),ran(-20,20))
  const a=ran(0,180),x=ran(-2000,-700),y=ran(-330,330);let c=[x,y],ax=[...dir(a),0]
  if(kind==='basket'){const k=rnd()<.5?0:1;c=[STORE.spots[k]+ran(-5,5),622+roll.L/2+ran(0,8)];ax=[...dir(90+ran(-2,2)),0];spare.c=null;if(rnd()<.6)stock(1-k)}else{spare.c=null;if(rnd()<(kind==='squashed'?.8:.5))stock(rnd()<.5?0:1)}
  dud.c=null
  if(kind==='standing')ax=[0,0,1]
  if(kind==='wall'){const s=rnd()<.5&&!(x>-2400&&x<-1560)?1:-1,t=ran(-5,5);c=[x,s*(HY-roll.R-ran(6,14))];ax=[...dir(t),0]
   if(roll.loose)for(let k=0,n=Math.round(ran(20,48));k<=n;k++)trail.pts.push({p:[c[0]+Math.sin(t*D)*s*14*(n-k),c[1]-s*14*(n-k)],n:[-ax[1],ax[0]]})}
  if(kind!=='basket'&&(!low().every(b=>gap(b,...c)>(kind!=='wall'?95:b.name==='hall wall'?roll.R+3:260))||things.some(b=>trail.pts.some(p=>gap(b,...p.p)<70)))){trail.pts=[];continue}
  if(hyp(c[0]-sim.pose[0],c[1]-sim.pose[1])<430){trail.pts=[];continue}
  if(spare.c&&kind!=='basket'&&Math.abs(c[0]+1950)<400&&c[1]>60){trail.pts=[];continue}   // the way to the cupboard is kept free, as for the shoes
  place_(c,ax)
  while(things.length>1&&!way(sim.pose,[-690,0],165))things.pop()  // the hall must be passable for a robot this size: take shoes away until it is
  break
 }
 if(!trail.pts.length)unroll()
 state.days++
}

/** Give the roll a kick: it slides or rolls off, and if its end is loose it leaves its paper behind. */
function kick(v=520){
 if(roll.at!=='floor')return false;const n=lying()?[-roll.a[1],roll.a[0]]:dir(ran(0,360)),s=(roll.c[0]+n[0]*300<-450&&Math.abs(roll.c[1]+n[1]*300)<Math.abs(roll.c[1]-n[1]*300))?1:-1
 roll.v=[n[0]*s*v,n[1]*s*v,0];if(lying())roll.w=crs([0,0,1/roll.R],roll.v);wake();return true
}

// ---- moving about
const state={busy:false,time:0,kind:'',what:'Waiting',how:'None yet',stage:-1,tries:0,days:0,said:'',need:0,needWhat:'',result:'',log:[],away:180,clear:99,flips:0,rolls:0,bubble:null}
const say=t=>{if(state.said===t)return;state.said=t;const e=$('#task');if(e)e.textContent=t}
/** A speech bubble in the picture. who: 'robot' or 'person'. */
const speak=(who,text,s=3.5)=>{state.bubble={who,text,left:s}}
const mode=m=>{const v={free:[MID_,14,2,0],high:[HIGH,22,1.85,0],kneel:[LOW,8,1.5,15]}[m];set.gait='Trot';[set.height,set.step,set.rate,set.stance]=v;state.mode=m}
function steer(to,top,turn=60){
 const e=toBody(sim.pose,to),d=hyp(...e),da=wrap(to[2]-sim.pose[2]),v=Math.min(top*(Math.abs(da)>50?.3:1),d*2.4+6)/(d||1)
 sim.order=P3.rein([e[0]*v,e[1]*v,clamp(da*2.4,-turn,turn)]);return [d,Math.abs(da)]
}
function* halted(){sim.order=[0,0,0];while(!P3.still())yield}
/** Walk to a pose. Gives up when a door will not move (returns false). */
function* walkTo(to,top=110,close=6,angle=3){
 for(let n=0;n<240*60;n++){if(door.stuck){yield* halted();return false}const [d,a]=steer(to,top);if(d<close&&a<angle)break;yield}
 yield* halted();return true
}
/** Turn on the spot, the way that keeps the tail clear if one way does not. */
function* turnTo(a,at_=null){
 const p=at_||sim.pose.slice(0,2),da=wrap(a-sim.pose[2]),s=canTurn([...p,0],sim.pose[2],a,false)||Math.sign(da)||1
 for(let n=0;n<240*30;n++){
  const r=wrap(a-sim.pose[2]);if(Math.abs(r)<2.5&&Math.abs(sim.v[2])<20)break
  const go=Math.abs(r)>20&&Math.sign(r)!==s?s*60:clamp(r*2.4,-60,60),e=toBody(sim.pose,p);sim.order=P3.rein([clamp(e[0]*2,-30,30),clamp(e[1]*2,-30,30),go]);yield
 }
 yield* halted()
}
/** Walk along a way (from way()), nose first, and end at a pose. */
function* travel(to,top=115,withRoll=true){
 const d=hyp(to[0]-sim.pose[0],to[1]-sim.pose[1])
 if(d>60||Math.abs(wrap(to[2]-sim.pose[2]))>40){
  const plan_=(a,b)=>hyp(a[0]-b[0],a[1]-b[1])<25?[]:roll.at==='peg'&&way(a,b,205,withRoll)||way(a,b,165,withRoll),head=(a,b)=>Math.atan2(b[1]-a[1],b[0]-a[0])/D
  let w=plan_(sim.pose,to);if(!w)return false
  const lastLeg=w.length>1?head(w[w.length-2],to):w.length?head(sim.pose,to):sim.pose[2],in_=roomToTurn(to,lastLeg,withRoll),out=w.length?roomToTurn(sim.pose,head(sim.pose,w[0]),withRoll):sim.pose
  if(out!==sim.pose)yield* walkTo(out,60,12,6)
  w=plan_(sim.pose,in_);if(!w)return false
  for(let k=0;k<w.length;k++){
   const p=w[k],l=hyp(p[0]-sim.pose[0],p[1]-sim.pose[1]),end=k===w.length-1,nose=l>200?Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D:sim.pose[2]
   // where walking nose first would point the camera at the person, it keeps a heading that does not, and walks sideways or backwards
   const from=sim.pose.slice(),seen=h=>Math.min(...[0,.2,.4,.6,.8,1].map(u=>facing([from[0]+(p[0]-from[0])*u,from[1]+(p[1]-from[1])*u,h]))),a=seen(nose)>=SHY?nose:[from[2],to[2],nose+90,nose-90,nose+180].find(h=>seen(h)>=SHY)??nose
   if(Math.abs(wrap(a-sim.pose[2]))>40||a!==nose&&Math.abs(wrap(a-sim.pose[2]))>5)yield* turnTo(a)
   for(let n=0;n<240*60;n++){const [e]=steer([p[0],p[1],a],top);if(e<(end?14:40))break;yield}
  }
 }
 if(Math.abs(wrap(to[2]-sim.pose[2]))>12)yield* turnTo(to[2])
 for(let k=0;k<4;k++){if(!(yield* walkTo(to,k?25:60,2,1.2)))return false;const e=toBody(sim.pose,to);if(hyp(...e)<2.6&&Math.abs(wrap(to[2]-sim.pose[2]))<1.6)break}   // it coasts a little: step back until it stands where it should
 return true
}
const tailHalf=()=>roll.at==='peg'?roll.R+3:9
/** Can it turn on the spot from heading a to heading b, one way round or the other, with its tail? Returns 1, -1 or 0. */
/** How far (degrees) a robot at p would be from looking straight at the person; 180 where a wall is in between. */
function facing(p){
 const cut=x=>p[1]+(SEAT[1]-p[1])*(x-p[0])/(SEAT[0]-p[0]);if(!(p[0]>WX||p[0]>-1500&&cut(0)<DY+20&&cut(WX)<DY+20))return 180
 return Math.abs(wrap(Math.atan2(SEAT[1]-p[1],SEAT[0]-p[0])/D-p[2]))
}
const shy=p=>facing(p)<SHY?4000:facing(p)<180?900:0
const SHY=50                                                    // it does not turn past the person: its camera stays at least this far off, or it goes out of sight first
function canTurn(p,a,b,withRoll){
 const d=wrap(b-a);for(const s of [Math.sign(d)||1,-(Math.sign(d)||1)]){const tot=s===(Math.sign(d)||1)?d:d-s*-360;let ok=true;for(let k=0,n=Math.ceil(Math.abs(tot)/9)||1;k<=n&&ok;k++){const e=[p[0],p[1],a+tot*k/n];ok=fits(e,tailHalf(),withRoll,3)&&(facing(e)>=SHY||facing([p[0],p[1],a])<SHY&&k*9<30)}if(ok)return s}
 return 0
}
/** The nearest place to a pose where the robot can turn to heading h without touching anything, and from which it can slide straight into that pose. */
function roomToTurn(p,h,withRoll=true){
 if(Math.abs(wrap(h-p[2]))<12||canTurn(p,h,p[2],withRoll))return p
 for(let r=25;r<=325;r+=25)for(let k=0;k<16;k++){
  const d=dir(p[2]+k*22.5),q=[p[0]+d[0]*r,p[1]+d[1]*r,p[2]];let ok=true
  for(let j=1;j<=6&&ok;j++)ok=fits([p[0]+(q[0]-p[0])*j/6,p[1]+(q[1]-p[1])*j/6,p[2]],tailHalf(),withRoll,0);if(ok&&canTurn(q,h,p[2],withRoll))return q
 }
 return p
}
function* heightTo(h){set.height=h;while(Math.abs(sim.h-h)>.4)yield}

// ---- getting the peg into the tube
const pose_=(c,h,x,y=0)=>{const d=dir(h);return [c[0]-d[0]*x+d[1]*y,c[1]-d[1]*x-d[0]*y,h]}   // where the body is when the point (x,y) of it is at c, heading h
const IN=175                                                    // how far it backs up to get the peg in
/** The best way to back up to a roll lying at c along a: {pose, pre, cost} or null. */
function pickPose(c=roll.c,a=roll.a,real=true){
 let best=null
 for(const s of [1,-1]){
  const h=Math.atan2(s*a[1],s*a[0])/D,x=pegAt(),P=pose_(c,h,x),pre=pose_(c,h,x-IN)
  const near_=k=>fits(pose_(c,h,x-IN*k),9,false,12);if(!near_(0)||!near_(.5)||!near_(1))continue
  const w=way(sim.pose,pre,165,real);if(!w)continue
  const cost=lengthOf(sim.pose,w)+Math.abs(wrap(h-sim.pose[2]))*1.5+shy(P);if(!best||cost<best.cost)best={pose:P,pre,cost,h}
 }
 return best
}
/** How far the peg is from the middle of the tube's mouth, and how far in it is. */
function pegIn(){
 const M=P3.robotBase(),p=at(M,[PEG.tip,0,PEG.z]),d=P3.sub(p,roll.c),h=dot3(d,roll.a),side=P3.sub(d,P3.mulS(roll.a,h)),s=dot3(P3.sub(at(M,[0,0,PEG.z]),roll.c),roll.a)>0?1:-1
 return {off:hyp(...side),depth:roll.L/2-h*s,stop:dot3(P3.sub(at(M,[PEG.stop,0,PEG.z]),roll.c),roll.a)*s-roll.L/2}
}
function* spear(b){
 const c0=roll.c.slice(),moved=()=>roll.at==='user'||hyp(roll.c[0]-c0[0],roll.c[1]-c0[1])>12
 phase(1);state.what='Walking to the roll';say('Walking round to the end of the roll. The peg on its back has to line up with the cardboard tube.')
 if(!(yield* travel(b.pre))||moved())return false
 phase(2);state.what='Kneeling';state.how='Peg through the tube';say('Kneeling, so that the peg is level with the hole in the roll.')
 yield* heightTo(LOW);mode('kneel');state.what='Backing up';say('Backing up. The peg goes into the cardboard tube.')
 let in_=false
 for(let n=0;n<240*25;n++){
  const e=steer(b.pose,30,20),p=pegIn();if(moved()&&!in_)break
  if(p.depth>-3&&!in_){if(p.off>HOLE-PEG.r-1){state.log.push('missed the tube by '+p.off.toFixed(0));break}in_=true;state.pegged=true}
  if(e[0]<2.5||in_&&p.stop<1.5)break
  yield
 }
 yield* halted();const p=pegIn()
 if(!in_||p.off>HOLE-PEG.r+3||p.stop>25){state.pegged=false;say('The peg missed the tube. Trying again.');yield* heightTo(28);mode('free');yield* walkTo(pose_(sim.pose,sim.pose[2],-IN),60,8,4);return false}
 state.pegged=false;hang.y=toBody(bodyPose(),roll.c)[1];hang.x=toBody(bodyPose(),roll.c)[0];hang.a=wrap(Math.atan2(roll.a[1],roll.a[0])/D-sim.pose[2]);hang.a-=180*Math.round(hang.a/180);hang.phi=hang.w=0;roll.at='peg'
 state.need=roll.m*9.81;state.needWhat='to hold it';state.what='Standing up';say('Standing up. The roll hangs on the peg, off the floor: '+Math.round(roll.m*1000)+' g.')
 yield* heightTo(38);mode('high');yield* walkTo(pose_(sim.pose,sim.pose[2],-IN),60,20,6);yield* heightTo(HIGH)
 return true
}
// a carried roll hangs on the peg by the top of its tube and can swing a little
const hang={x:0,y:0,a:0,phi:0,w:0,vy:0}
function carried(dt){
 const M=P3.robotBase(),peg=at(M,[0,0,PEG.z])[2]+PEG.r,d=HOLE,c=toWorld(bodyPose(),[hang.x,hang.y]),z=peg-d,rest=roll.R+floorAt(...c),up=clamp((z-rest)/4,0,1)
 const h=sim.pose[2]*D,vy=-Math.sin(h)*sim.v[0]*0+sim.v[1]+sim.v[2]*D*hang.x,ay=(vy-hang.vy)/dt;hang.vy=vy
 const I=(roll.R*roll.R+HOLE*HOLE)/2+d*d;hang.w+=(-(GR*d*Math.sin(hang.phi)+clamp(ay,-2500,2500)*d*Math.cos(hang.phi))/I-1.6*hang.w)*dt;hang.phi+=hang.w*dt
 if(up>0){hang.y*=1-Math.min(1,dt*4);hang.a*=1-Math.min(1,dt*4);hang.x+=(pegAt()-hang.x)*Math.min(1,dt*4)}else hang.phi=hang.w=0
 const q=toWorld(bodyPose(),[hang.x,hang.y+d*Math.sin(hang.phi)]),a=(sim.pose[2]+hang.a)*D
 roll.c=[q[0],q[1],Math.max(rest,z)+d*(1-Math.cos(hang.phi))*up];roll.a=[Math.cos(a),Math.sin(a),0]
 const f=hang.phi+(hang.turn||0);roll.u=[-Math.sin(a)*Math.cos(f),Math.cos(a)*Math.cos(f),Math.sin(f)]
 if(up===1&&state.mode==='high'){let g=1e9;for(const s of [-1,1])for(const t of [-.4,0,.4]){const e=toWorld(bodyPose(),[hang.x+s*roll.L/2,t*roll.R]);g=Math.min(g,roll.c[2]-roll.R*Math.sqrt(1-t*t)-floorAt(...e))}state.clear=Math.min(state.clear,g)}
}

// ---- the claw: standing on three feet, the front left leg is an arm
const LEAN=P3.leanFor(0,legs.map((_,i)=>{const h=set.stance;set.stance=0;const r=home(i);set.stance=h;return r}))
const REACHY=C.HY+LEAN[1]                                       // the claw works straight ahead of its own hip; the stand leans by LEAN
/** Joint angles that put point P of the claw at w in the room, the nearest to how the arm is now. */
function aim(w,P,claw=15,lo=-150,hi=70){
 const p=back(P3.robotBase(),w);let best=null,d=1e9
 for(const bend of [-1,1]){const q=solve(0,p,P,bend,claw);if(!q||!allowed(0,q)||P3.pitch(q)<lo||P3.pitch(q)>hi)continue;const e=Math.max(...q.map((v,k)=>k>2?0:Math.abs(v-sim.arm.q[k])));if(e<d){d=e;best=q}}
 return best
}
/** Move a point of the claw along a line of points in the room at a speed (mm/s), solving the joints afresh every tick. */
function* trace(pts,P,speed,claw=15,easy=false){
 for(let k=1;k<pts.length;k++){
  const a=pts[k-1],b=pts[k],l=hyp(...P3.sub(b,a));let s=0,v=easy?20:speed
  while(s<l){v=Math.min(speed,v+speed*TICK*8);s=Math.min(l,s+v*TICK);const q=aim(a.map((x,j)=>x+(b[j]-x)*s/l),P,claw);if(!q||Math.max(...q.map((x,j)=>j>2?0:Math.abs(x-sim.arm.q[j])))>12)return false;sim.arm={...sim.arm,q};yield}
 }
 return true
}
function* takeScoop(){yield* P3.armVia(Q_OPEN,260);yield* P3.arm(Q_CRADLE,140);scoop.held=true;yield* P3.wait(.15);yield* P3.arm(Q_LIFT,160)}
function* stowScoop(){yield* P3.armVia(Q_LIFT,220);yield* P3.arm(Q_CRADLE,140);scoop.held=false;yield* P3.arm(Q_OPEN,140)}
const FLIP=30                                                   // body height when it works the scoop
/** A roll standing on its end is almost as wide as it is tall: pushed at the top it slides, it does not fall. So lift one edge until it tips. */
function flipPose(){
 let best=null
 for(let k=0;k<24;k++){
  const h=k*15,d=dir(h),P=pose_(roll.c,h,C.HX+LEAN[0]+143+roll.R,REACHY),c2=[roll.c[0]+d[0]*(roll.R+roll.L/2-6),roll.c[1]+d[1]*(roll.R+roll.L/2-6)]
  if(!fits(P,9,true,6)||low().some(b=>gap(b,...c2)<62))continue
  const w=way(sim.pose,P,165);if(!w)continue
  const x=pegAt(),nice=[h,h+180].some(q=>fits(pose_(c2,q,x),9,false,6)&&fits(pose_(c2,q,x-IN),9,false,6));if(!nice)continue
  const cost=lengthOf(sim.pose,w)+Math.abs(wrap(h-sim.pose[2]))*1.5+shy(P);if(!best||cost<best.cost)best={pose:P,cost,h}
 }
 return best
}
function* flip(){
 const b=flipPose();if(!b){state.log.push('no room to tip it');return false}
 phase(1);state.what='Walking to the roll';state.how='Scoop: tip it over';say('The roll is standing on its end, so the peg cannot get into it. It is almost as wide as it is tall: pushed, it would slide, not fall.')
 const c0=roll.c.slice();if(!(yield* travel(b.pose))||hyp(roll.c[0]-c0[0],roll.c[1]-c0[1])>10||roll.at!=='floor')return false
 yield* P3.freeLeg(0);state.what='Taking the scoop';say('Taking the scoop from its cradle, standing on three feet.');yield* takeScoop();yield* heightTo(FLIP)
 const f=dir(sim.pose[2]),M=P3.robotBase(),hip=at(M,[C.HX,C.HY,0]),along=dot3([roll.c[0]-hip[0],roll.c[1]-hip[1],0],[...f,0]),side=[roll.c[0]-f[0]*along,roll.c[1]-f[1]*along]
 const P=(r,z)=>[side[0]+f[0]*r,side[1]+f[1]*r,z],edge=along-roll.R                       // points in the upright plane through the hip and the roll
 state.what='Tipping the roll';say('Sliding the thin blade under the edge, then lifting. Only part of the weight has to be lifted: the far edge stays on the floor.');roll.peak=0;state.need=0;state.needWhat='to tip it'
 let q=aim(P(edge-8,16),TIP);if(!q)state.log.push('scoop: out of reach');if(q){yield* P3.armVia(q,160);yield* trace([P(edge-8,16),P(edge-5,.4),P(edge+22,3)],TIP,70);yield* P3.wait(.15)
  const far=edge+2*roll.R,r0=2*roll.R-22,arcs=[];for(let a=0;a<=60;a+=4)arcs.push(P(Math.min(177,far-r0*Math.cos(a*D)),3+Math.min(r0*Math.sin(a*D),(far-177)*Math.tan(a*D)>r0*Math.sin(a*D)?1e9:(far-177)*Math.tan(a*D))))
  roll.peak=0;yield* trace(arcs,TIP,75,15,true);yield* P3.wait(.7)}
 state.flips++;state.need=roll.peak/1000
 yield* P3.armVia(Q_LIFT,200);state.what='Putting the scoop back';yield* stowScoop();yield* P3.plantLeg();yield* heightTo(MID_);mode('free')
 if(lying())say('Over it goes. Now the tube faces sideways and the peg can get in.')
 return lying()
}

// ---- rolling it with the claw: to get it out from a wall, or all the way if the tube is squashed
/** Where to stand to roll it along d (unit): behind it to push, or in front of it to pull it by dragging the claw back over its top. */
function rollPose(c,d,how,off=0){
 const h=Math.atan2(d[1],d[0])/D+(how==='pull'?180:0),f=dir(h),a=[-f[1],f[0]],q=[c[0]+a[0]*off,c[1]+a[1]*off]
 return how==='pull'?pose_(q,h,PULLX,0):pose_(q,h,C.HX+LEAN[0]+76+10+roll.R+13,REACHY)
}
const TUCKS=[[30,55],[25,40],[40,40],[15,30],[10,20]]            // folded a little more than the start of the push, so that the claw comes down behind the roll
const PULLX=202                                                 // how far ahead the roll is when it starts to draw it back: between the two front feet
/** Is there room to stand there? When pulling, the roll is allowed between the front feet. */
const canRoll=(c,d,how,off=0)=>{const p=rollPose(c,d,how,off);return fits(p,9,how==='push',2)&&!!way(sim.pose,p,165)}
function* stroke(d,dist,how,off=0){
 const b=rollPose(roll.c,d,how,off),c0=roll.c.slice()
 if(!(yield* travel(b))||hyp(roll.c[0]-c0[0],roll.c[1]-c0[1])>12||roll.at!=='floor')return false
 yield* P3.freeLeg(0);roll.peak=0;state.need=0;state.needWhat='to roll it'
 const f=dir(sim.pose[2]),M=P3.robotBase(),hip=at(M,[C.HX,C.HY,0]),P=(r,z)=>[hip[0]+f[0]*r,hip[1]+f[1]*r,z],top=2*roll.R,v=clamp(Math.sqrt(250*Math.max(30,dist-30)),90,330)
 if(how==='push'){
  const z=roll.R-4,q=aim(P(76,z),CLAWTIP);if(q){const tuck=TUCKS.map(([i,j])=>[q[0],q[1]+i,q[2]+j,15]).find(t=>allowed(0,t));if(tuck){yield* P3.armVia(tuck,220);yield* P3.arm(q,150)}else yield* P3.armVia(q,150);yield* trace([P(76,z),P(110,z)],CLAWTIP,v);yield* P3.wait(.15);if(tuck)yield* P3.arm(tuck,200)}else state.log.push('push: out of reach')
 }else{
  yield* takeScoop();scoop.flat=true
  const mid=at(M,[0,0,0]),l=toWorld(sim.pose,[0,0]),W=(x,z)=>[l[0]+f[0]*x,l[1]+f[1]*x,z];let x=PULLX,z=top+22,q=aim(W(x,z),FLAT)
  if(q){yield* P3.armVia(q,200)
   for(let n=0,on=false;n<240*3&&x>PULLX-68;n++){if(roll.push>300)on=true;else if(!on)z-=.3                        // press lightly (about 1.5 N) and draw back; the roll turns under the blade and comes along at half its speed
    if(roll.push>300)x-=210*TICK;z+=roll.push<1500?-.12:.12;const e=aim(W(x,z),FLAT);if(!e||z<top-12){break}sim.arm={...sim.arm,q:e};yield}
   const e=aim(W(x,z+30),FLAT);if(e)yield* P3.arm(e,200)
  }else state.log.push('pull: out of reach')
  scoop.flat=false;yield* P3.armVia(Q_LIFT,200);yield* stowScoop()
 }
 state.rolls++;yield* P3.wait(.3);state.need=roll.peak/1000;yield* P3.plantLeg();for(let n=0;n<240*4&&!roll.asleep;n++)yield
 if(how==='pull'){const b=[90,70,50,30].find(k=>fits(pose_(sim.pose,sim.pose[2],k),9,false,2));if(b)yield* walkTo(pose_(sim.pose,sim.pose[2],b),70,8,4)}
 return true
}
/** The roll lies where the peg cannot get at either end: roll it to where it can. */
function* free_(){
 const n=[-roll.a[1],roll.a[0]];let best=null
 for(const s of [1,-1])for(let k=60;k<=560;k+=25){
  const d=[n[0]*s,n[1]*s],c=[roll.c[0]+d[0]*k,roll.c[1]+d[1]*k];if(low().some(b=>gap(b,...c)<70))break
  if(!pickPose(c,roll.a,false))continue
  for(const [how,off] of [['push',0],['pull',0],['pull',24],['pull',-24]]){const cost=how==='pull'?150+4*k:k;if((!best||cost<best.cost)&&canRoll(roll.c,d,how,off))best={d,k,how,off,cost}}   // drawing it out goes about 2 cm a time, a push much further
  break
 }
 if(!best){state.log.push('cannot free it');return false}
 state.what='Rolling it clear';state.how=best.how==='pull'?'Scoop on top: draw it out':'Claw: push it clear';phase(1)
 say(best.how==='pull'?'There is no room to get at the end of the tube here. It lays the scoop on top of the roll and draws it back, so that it rolls out from the wall.':'There is no room to get at the end of the tube here. It rolls it into the open with a claw.')
 return yield* stroke(best.d,best.how==='pull'?Math.min(best.k+40,110):best.k+30,best.how,best.off)
}
/** Go and look at a roll whose tube is squashed. (Whether it is squashed is not known until the robot is there.) */
function* inspect(){
 let best=null
 for(let k=0;k<16;k++){const h=k*22.5,p=pose_(roll.c,h,330);if(!fits(p,9,true,4))continue;const w=way(sim.pose,p);if(!w)continue;const c=lengthOf(sim.pose,w)+shy(p);if(!best||c<best.c)best={p,c}}
 phase(1);state.what='Walking to the roll';say('Walking to the roll in the hall.');if(best&&!(yield* travel(best.p)))return
 state.what='Looking at the roll';state.how='None: tube squashed';say('Somebody has stepped on this one. The tube is squashed flat, so the peg cannot go in.');speak('robot','This one is squashed.',3);yield* P3.wait(1.4)
}
/** Leave this roll and take the other one from the basket in the cupboard, if there is one. */
function useSpare(why){
 if(!spare.c)return false
 dud.c=[...roll.c];dud.a=[...roll.a];dud.u=[...roll.u];dud.R=roll.R;dud.L=roll.L;dud.squashed=roll.squashed;Object.assign(roll,{R:spare.R,L:spare.L,m:spare.m,squashed:false,loose:false,at:'floor'})
 place_(spare.c,[Math.cos(spare.a*D),Math.sin(spare.a*D),0]);spare.c=null;state.log.push(why);state.swapped=true;say(why+' There is another one in the basket in the cupboard.');return true
}

// ---- the job
const STEPS=['The button by the toilet is pressed','Find the roll and get to it','Back up, peg into the cardboard tube, lift','Down the hall, turn round at the door','Nudge the door open, coming in backwards','Hold the roll out under the screen','Leave']
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
const settled=function*(){for(let n=0;n<240*8&&!roll.asleep;n++)yield}
function* fetch_(){
 let bad=0;const giveUp=()=>{bad=0;return useSpare('There is no way to get at that one.')}
 for(state.tries=0;state.tries<30;state.tries++){
  while(roll.at==='user')yield
  yield* settled();mode('free');yield* heightTo(MID_)
  if(roll.at==='peg')return 'peg'
  if(upright()){if(!(yield* flip())&&++bad>3&&!giveUp())return null;continue}
  if(roll.squashed){yield* inspect();if(roll.at!=='floor')continue;if(!useSpare('The tube of that one is squashed.'))return null;continue}
  const b=pickPose();if(b){if(yield* spear(b))return 'peg';continue}
  if((!(yield* free_())&&++bad>3||state.rolls>14)&&!giveUp())return null
 }
 return null
}
const TURNS=[[-700,20],[-700,130],[-620,130],[-700,-90],[-820,20],[-820,150],[-950,20],[-950,150],[-620,200]]
/** A free place in front of the door to turn round, with a clear straight run from there to the doorway. */
const turnSpot=()=>TURNS.find(t=>{
 for(let a=0;a<360;a+=20)if(!fits([...t,a],tailHalf(),false,4))return false
 for(let k=0;k<=10;k++)if(!fits([t[0]+(-400-t[0])*k/10,t[1]+(90-t[1])*k/10,180],tailHalf(),false,4))return false
 return !!way(sim.pose,t,165)
})
/** Backwards through the door: the tail tip pushes the leaf, square to it as far as the camera may turn. */
function pushPoses(){
 const out=[],b0=a=>clamp(a-30,0,32)
 for(let a=Math.min(door.a,68);;a=Math.min(68,a+4)){const s=520,p=onLeaf(s,0,a),b=b0(a),h=180-b;out.push(pose_(p,h,PEG.tip));if(a>=68)break}
 return out
}
function* deliver(){
 mode('high');yield* heightTo(HIGH);phase(3)
 if(sim.pose[0]<-480||sim.pose[0]<120&&Math.abs(wrap(sim.pose[2]-180))>60){
  state.what='Walking to the bathroom';say('Down the hall with the roll on its tail.')
  const t=turnSpot();if(!t||!(yield* travel([t[0],t[1],sim.pose[2]],105)))return 'blocked'
  state.what='Turning round';say('Turning round before it gets to the door. From here on its camera points back at the hall.');yield* turnTo(180)
 }
 phase(4);door.stuck=false;const list=pushPoses(),first=list[0],f=dir(first[2]),pre=[first[0]+f[0]*45,first[1]+f[1]*45,first[2]]
 state.what='Backing up to the door';if(sim.pose[0]<pre[0]+80){yield* walkTo([Math.min(-420,pre[0]),pre[1],180],85,14,4);yield* walkTo(pre,70,6,2)}
 if(door.a<60){
  state.what='Knocking';state.how='Tail tip on the door';say('Knock, knock. Coming in backwards.')
  speak('robot','Knock knock. Paper delivery.',4);yield* walkTo([first[0]+f[0]*9,first[1]+f[1]*9,first[2]],30,2.5,2)
  for(let k=0;k<2;k++){yield* P3.lean([-11,0]);state.knock=.25;yield* P3.lean([0,0])}yield* P3.lean(null);yield* P3.wait(.6);door.stuck=false
  state.what='Pushing the door';state.need=door.torque*1000/520;state.needWhat='to open the door';say('The rubber tip of the tail pushes the door, not the paper.')
 }
 for(const p of list){if(!(yield* walkInto(p)))return door.shut?'shut':'stiff'}
 phase(5);state.what='Coming in backwards';state.how='Peg through the tube';state.need=roll.m*9.81;state.needWhat='to hold it';say('Coming in backwards. Its camera looks out at the hall, not at you.');hand.phase='wait'
 yield* walkTo([400,50,180],70,16,4);yield* walkTo([480,130,180],70,10,4);yield* turnTo(-90)
 yield* walkTo([HAND[0],HAND[1]+pegAt(),-90],50,3,1.5);state.what='Holding it out';speak('robot','Your paper. I am looking the other way.',5)
 say('It stops at the screen and holds the roll out underneath, '+Math.round((roll.c[2]+roll.R)/10)+' cm off the floor at the top. You reach down for it.')
 hand.phase='take';while(hand.phase!=='hold')yield
 yield* P3.wait(.3);say('You hold the roll and it walks off the peg.');roll.at='hand';hand.grip=[...roll.c];state.what='Stepping away';yield* walkTo([HAND[0],HAND[1]+pegAt()-150,-90],60,8,4)
 hand.phase='lift';state.result='delivered';state.done=state.time;speak('person','Thank you!',4);phase(6);state.need=0;state.needWhat=''
 say('Delivered. Now it leaves.');yield* turnTo(180,[470,140]);yield* walkTo([380,60,180],90,16,5);yield* walkTo([-160,30,180],90,16,5);yield* walkTo([-800,30,180],100,16,5)
 return 'ok'
}
/** A step of pushing: go on until there, or until the door will not move. */
function* walkInto(p){for(let n=0;n<240*20;n++){if(door.stuck){yield* halted();return false}const [d,a]=steer(p,46,40);if(d<9&&a<4)return true;yield}return true}
/** The door is shut or too stiff: set the roll down outside it. */
function* leaveIt(why){
 leaving=true;door.stuck=false;state.what='Leaving it at the door'
 yield* walkTo([sim.pose[0]+dir(sim.pose[2])[0]*60,sim.pose[1]+dir(sim.pose[2])[1]*60,sim.pose[2]],40,10,4)   // first straight off the door
 yield* walkTo([-330,20,180],60,12,4);yield* heightTo(28);mode('kneel');yield* heightTo(LOW);yield* walkTo([-330+1,20,180],20,5,3)
 roll.at='floor';roll.v=[0,0,0];roll.w=[0,0,0];wake();pullOff=true;yield* walkTo([-330-190,20,180],40,8,4);pullOff=false;yield* heightTo(30);mode('free');yield* walkTo([-900,20,180],90,14,5)
 leaving=false;state.result=why
}
let pullOff=false                                               // the peg is sliding out of the tube
function* job(){
 state.busy=true;leaving=false;state.time=0;state.result='';state.away=180;state.clear=99;state.flips=state.rolls=0;state.log=[];state.swapped=false;phase(0);state.what='Called';speak('person','Help! We are out of paper.',3.5);say('The button is pressed. The robot in the hall wakes up.');yield* P3.wait(1.2)
 let got=roll.at==='peg'?'peg':yield* fetch_(),r
 if(got==='peg'){r=yield* deliver();if(r==='shut'||r==='stiff')yield* leaveIt(r)}
 else state.result=roll.squashed?'squashed':'failed'
 if(r==='blocked')state.result='blocked'
 state.busy=false;state.what='Done';mode('free');phase(state.result==='delivered'?7:-1)
 const t=clock(state.done&&state.result==='delivered'?state.done:state.time)
 say({delivered:'Delivered in '+t+'. Its camera never came nearer than '+Math.round(state.away)+'° to where you sit. It cannot pull the door shut behind it. Sorry about the draught.',
  shut:'The door is shut, and it cannot turn a handle. The roll is on the floor outside, '+t+' after you pressed.',
  stiff:'The door is too stiff: it needs '+(door.torque/.52).toFixed(1)+' N and the robot can push about 4. The roll is on the floor outside.',
  squashed:'No luck. The only roll has a squashed tube, so the peg cannot hold it, and the basket in the cupboard is empty.',
  blocked:'It has the roll, but something is lying where it has to turn round in front of the door. Clear the hall and press the button again.',
  failed:'It gave up. It could not get at the roll from anywhere it can stand. Move the roll, or press New day.'}[state.result]||'Stopped.')
 if(state.result==='failed')speak('robot','Sorry. I cannot get at it.',4);if(state.result==='blocked')speak('robot','Something is in my way.',4);if(state.result==='shut')speak('robot','It is outside the door.',4);if(state.result==='squashed')speak('robot','Sorry. The last roll is squashed.',4)
}
function* halt(){
 state.what='Stopping';sim.order=[0,0,0]
 if(sim.arm){if(scoop.held)yield* stowScoop();yield* P3.plantLeg()}else if(sim.leanAim)yield* P3.lean(null)
 while(!P3.still())yield
 if(state.mode==='kneel'||sim.h<MID_-2){yield* heightTo(30);if(roll.at!=='peg'){mode('free')}else mode('high')}
 if(roll.at==='hand'){hand.phase='lift';state.result='delivered';state.done=state.time}else if(hand.phase!=='away')hand.phase='away'
 leaving=pullOff=false;door.stuck=false;state.pegged=false;state.busy=false;phase(-1);state.what='Stopped';say('Stopped. Press the button to carry on from here.')
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')

// ---- the person's hand, under the screen
const hand={phase:'away',z:900,x:HAND[0],y:HAND[1]+14,open:1,t:0,grip:null}
function stepHand(dt){
 hand.t+=dt;const top=roll.R+roll.c[2],to={away:900,wait:235,take:top+3,hold:hand.z,lift:900,thumb:215}[hand.phase],v={wait:260,take:120,lift:260,thumb:260,away:260}[hand.phase]||0
 hand.z+=clamp(to-hand.z,-v*dt,v*dt)
 if(hand.phase==='take'){hand.x+=(roll.c[0]-hand.x)*dt*3;hand.y+=(roll.c[1]-hand.y)*dt*3;if(Math.abs(hand.z-to)<1){hand.open=Math.max(0,hand.open-dt*3);if(!hand.open)hand.phase='hold'}}
 if(roll.at==='hand'&&hand.grip){roll.c=[hand.grip[0],hand.grip[1],hand.z-3-roll.R]}
 if(hand.phase==='lift'&&hand.z>899){hand.t=0;hand.phase='thumb'}
 if(hand.phase==='thumb'&&hand.t>5)hand.phase='away'
 if(hand.phase==='away')hand.open=1
}

// ---- every tick
let was=null
function balls(){
 const M=P3.robotBase(),f=sim.arm?at(mul(M,frames(0,sim.arm.q)[2]),CLAWTIP):null,list=[]
 const add=(p,r,mu,on,tool,thin)=>list.push({p,r,mu,on,tool,thin})
 add(f||[0,0,900],10,.7,!!f&&!scoop.held,true)
 const S=sim.arm&&scoop.held?mul(M,frames(0,sim.arm.q)[2]):null
 for(const k of [0,14,28])add(S?at(S,[TIP[0]-k*Math.cos(BEND*D),0,TIP[2]-k*Math.sin(BEND*D)]):[0,0,900],.4,.15,!!S,true,true)
 if(S&&scoop.flat){for(let k=1;k<4;k++)list[k].on=false;const t=at(S,TIP),e=at(S,[TIP[0]-BLADE*Math.cos(BEND*D),0,TIP[2]-BLADE*Math.sin(BEND*D)]),g=P3.sub(e,t),l2=dot3(g,g),u=clamp(dot3(P3.sub(roll.c,t),g)/l2,0,1);add(t.map((x,k)=>x+g[k]*u),3,.6,true,true);const o=scoop.was||[t,e];list[4].v=t.map((x,k)=>((x-o[0][k])*(1-u)+(e[k]-o[1][k])*u)/TICK);scoop.was=[t,e]}else{add([0,0,900],3,.6,false,true);scoop.was=null}
 for(let i=0;i<4;i++)add(sim.arm&&sim.arm.leg===i?[0,0,900]:[sim.feet[i][0],sim.feet[i][1],sim.feet[i][2]+bot.z+14],13,.5,!(sim.arm&&sim.arm.leg===i))
 const tail=!pullOff&&!state.pegged;for(const x of [PEG.tip+6,PEG.tip+40])add(at(M,[x,0,PEG.z]),6,.5,tail)
 add(at(M,[PEG.stop,0,PEG.z]),4,.4,!pullOff)
 list.forEach((b,k)=>{const o=pushers[k];b.q=o&&o.on&&b.on?o.p:b.p});pushers.splice(0,pushers.length,...list)
}
function tick(dt){
 if(state.busy)state.time+=dt
 if(state.knock)state.knock=Math.max(0,state.knock-dt)
 if(state.bubble&&(state.bubble.left-=dt)<=0)state.bubble=null
 if(roll.at==='peg')carried(dt)
 else if(roll.at==='floor'){
  const c=bodyPose(),close=hyp(c[0]-roll.c[0],c[1]-roll.c[1])<390;if(close||pushers.length)balls()
  if(roll.asleep&&close&&pushers.some(b=>b.on&&touching(roll,b.p,b.r,b.thin)))wake()
  if(!roll.asleep){
   roll.near=low().filter(b=>b.z[1]>20&&gap(b,roll.c[0],roll.c[1])<110);if(door.a<80&&roll.c[0]>-150){const [e]=leafDirs(),p=onLeaf(LEAF.len/2,-LEAF.t/2);roll.near.push(thing('door',p,[LEAF.len/2,LEAF.t/2],[0,2000],Math.atan2(e[1],e[0])/D))}
   for(let k=1;k<=SUB;k++){stepRoll(roll,DT,k/SUB);roll.mean=(roll.mean||0)+(roll.push-(roll.mean||0))*DT/.05;if(roll.mean>roll.peak)roll.peak=roll.mean}
   if(hyp(...roll.v)<4&&hyp(...roll.w)<.08){roll.still+=dt;if(roll.still>.25){roll.asleep=true;roll.v=[0,0,0];roll.w=[0,0,0]}}else roll.still=0
   unroll()
  }
 }
 pushDoor();stepHand(dt)
 // how far the camera points away from the person, once the robot is past the door line
 const b=bodyPose();state.away=Math.min(state.away,facing(b))
}
app.tick=tick
/** The feet follow the floor: a foot on the mat or the door strip stands higher than the others. Done once a picture, not every tick. */
function settle(){
 const b=bodyPose();for(let i=0;i<4;i++){
  if(sim.arm&&sim.arm.leg===i)continue;const f=sim.feet[i],g=floorAt(f[0],f[1])-bot.z;if(Math.abs(g)<.4)continue
  const q=place(i,[...toBody(b,f),f[2]+g-sim.h]);if(allowed(i,q))sim.q[i]=q
 }
}
// ---- what it looks like
const roomObjs={},shoes=[],WHITE='#f6f4ee'
/** Does the straight line from a to b pass through an upright box (seen from above)? */
function crosses(a,b,x0,x1,y0,y1){
 let lo=0,hi=1;for(const [p,d,m,M] of [[a[0],b[0]-a[0],x0,x1],[a[1],b[1]-a[1],y0,y1]]){if(Math.abs(d)<1e-6){if(p<m||p>M)return false;continue}const s=(m-p)/d,t=(M-p)/d;lo=Math.max(lo,Math.min(s,t));hi=Math.min(hi,Math.max(s,t))}
 return lo<hi
}
const leafBlocks=e=>{const p=onLeaf(0),q=onLeaf(LEAF.len),r=bodyPose(),sd=c=>(q[0]-p[0])*(c[1]-p[1])-(q[1]-p[1])*(c[0]-p[0]),t=r[0]>200?r:view.at;return t[0]>-20&&t[0]<1400&&sd(e)*sd(t)<0&&(e[0]>-900||r[0]>200)}   // the door is left out of the picture (but for its foot) when it stands between the viewer and what is looked at
/** One shape turned about the x axis from a list of [along, radius]. */
function lathe(P,seg=40){const p=[],i=[],w=P.length;for(let j=0;j<=seg;j++){const a=j/seg*2*Math.PI;for(const [x,r] of P)p.push(x,Math.cos(a)*r,Math.sin(a)*r)}for(let j=0;j<seg;j++)for(let k=0;k<w-1;k++){const a=j*w+k;i.push(a,a+w,a+1,a+1,a+w,a+w+1)}const g={p,i};g.n=P3.normals(p,i,true);return g}
const RR=54,RL=104                                              // the drawn roll; it is stretched to the size of the day's roll
function rollMesh(squashed){
 const H=RL/2,list=[],paper=put(merge([lathe([[-H,HOLE+1],[-H,RR-3]]),lathe([[-H,RR-3],[-H+1,RR-1],[-H+3,RR],[H-3,RR],[H-1,RR-1],[H,RR-3]]),lathe([[H,RR-3],[H,HOLE+1]])]),{color:WHITE,grain:[.02,.35,.35],shine:0});list.push(paper)
 const line=[];for(const r of [27,34,41,47])for(const s of [-1,1])line.push(lathe([[s*(H+.25),r-.45],[s*(H+.25),r+.45]],32));list.push(put(merge(line),{color:'#d9d5ca',shine:0,cast:false}))
 if(squashed){                                                   // the tube is pressed flat: a slit in the middle of paper that has closed in
  const flat=s=>{const p=[],i=[];for(let j=0;j<24;j++){const a=j/24*2*Math.PI;p.push(s*(H+.4),Math.cos(a)*(HOLE+2),Math.sin(a)*(HOLE+2),s*(H+.4),Math.cos(a)*19,Math.sin(a)*3.2)}for(let j=0;j<24;j++){const a=2*j,b=2*((j+1)%24);i.push(a,b,a+1,a+1,b,b+1)}return {p,i}}
  list.push(put(merge([flat(1),flat(-1)]),{color:'#e9e4d8',shine:0,cast:false}));const slit=s=>{const p=[s*(H+.3),0,0],i=[];for(let j=0;j<24;j++){const a=j/24*2*Math.PI;p.push(s*(H+.3),Math.cos(a)*19,Math.sin(a)*3.2);i.push(0,1+j,1+(j+1)%24)}return {p,i}}
  list.push(put(merge([slit(1),slit(-1)]),{color:'#6b5238',shine:0,cast:false}))
 }else{list.push(put(merge([lathe([[-H-.3,HOLE+2.2],[-H-.3,HOLE],[H+.3,HOLE],[H+.3,HOLE+2.2]])]),{color:'#a98660',shine:0}))}
 return list
}
const showRoll=(set,on,r)=>{for(const o of set){o.visible=on;if(!on)continue;const v=crs(r.a,r.u),x=r.L/RL,y=r.R/RR;o.model=[r.a[0]*x,r.a[1]*x,r.a[2]*x,0,r.u[0]*y,r.u[1]*y,r.u[2]*y,0,v[0]*y,v[1]*y,v[2]*y,0,r.c[0],r.c[1],r.c[2],1]}}
let meshes={},trailObj=null,leafObj=[],handObj=[],gear={},silh=[]
function build(){
 const WALL='#e7dfd0',TRIM='#f7f4ec',TILE='#dfe8e8'
 const cutaway=(x0,x1,y0,y1)=>e=>crosses(e,view.at,x0,x1,y0,y1)||crosses(e,bodyPose(),x0,x1,y0,y1)
 const wall=(x0,x1,y0,y1,color,z0=0,z1=2300)=>{const h=cutaway(x0,x1,y0,y1);put(box([x0,y0,z0],[x1,y1,z1]),{color,cast:false,shine:0,hide:h})}
 // floors
 const tones=['#b98d5f','#b28456','#c29768','#ac7f52'],pl=tones.map(()=>[])
 for(let y=-HY;y<HY-1;y+=112){let x=HW-ran(0,800);while(x<WX+75){const l=ran(600,1300),a=Math.max(x,HW),b=Math.min(x+l,WX+75);if(b>a+2)pl[Math.floor(rnd()*4)].push(box([a+.7,y+.6,-14],[b-.7,Math.min(y+112,HY)-.6,0]));x+=l}}
 put(box([HW,-HY,-16],[WX+75,HY,-1]),{color:'#5b432b',cast:false});pl.forEach((g,k)=>put(merge(g),{color:tones[k],grain:[.0018,.03,.5],cast:false,shine:.1}))
 put(box([CUP.x0,HY,-14],[CUP.x1,CUP.y,0]),{color:'#a77b50',grain:[.0018,.03,.5],cast:false})
 put(box([-36,BS,-16],[BX,BN,-1.4]),{color:'#aeb6b4',cast:false});const tl=[[],[]]
 for(let i=0,x=-36;x<BX;x+=156,i++)for(let j=0,y=BS;y<BN;y+=156,j++)tl[(i+j)%2].push(box([x+1.4,y+1.4,-14],[Math.min(x+154.6,BX),Math.min(y+154.6,BN),0]))
 put(merge(tl[0]),{color:'#eef0ec',cast:false,shine:.25});put(merge(tl[1]),{color:'#bfcfce',cast:false,shine:.25})
 put(roundBox([-2480,-215,0],[-640,215,2],1,1),{color:'#8c3f38',grain:[.25,.25,.25],shine:0,cast:false});for(const y of [-190,-170,165,185])put(box([-2460,y,2],[-660,y+6,2.4]),{color:'#e2c79b',shine:0,cast:false});for(let x=-2360;x<-700;x+=207)put(P3.moved(box([-52,-52,0],[52,52,.4]),mul(move(x,0,2),turnZ(45))),{color:'#d8b483',shine:0,cast:false})
 // walls
 wall(HW,CUP.x0,HY,HY+110,WALL);wall(CUP.x1,WX,HY,HY+110,WALL);wall(CUP.x0,CUP.x1,HY,HY+110,WALL,2020);wall(HW,WX,-HY-110,-HY,WALL);wall(HW-110,HW,-HY-110,HY+110,'#dcd3c2')
 wall(WX,0,DY+70,HY+110,WALL);wall(WX,0,-HY-110,-DY-70,WALL);wall(WX,0,-DY-70,DY+70,WALL,2100);wall(-60,0,HY+110,BN,TILE);wall(-60,BX,BN,BN+60,TILE);wall(BX,BX+60,BS,BN,TILE);wall(-60,BX,BS-60,BS,TILE)
 wall(CUP.x0-40,CUP.x0,HY+110,CUP.y+40,'#efe9dc');wall(CUP.x1,CUP.x1+40,HY+110,CUP.y+40,'#efe9dc');wall(CUP.x0,CUP.x1,CUP.y,CUP.y+40,'#f3eee3')
 const tr=[];for(const s of [-1,1])tr.push(roundBox([WX-14,s*(DY+35)-35,0],[14,s*(DY+35)+35,2070],5,2));tr.push(roundBox([WX-14,-DY-70,2030],[14,DY+70,2100],5,2));put(merge(tr),{color:TRIM,shine:.12,hide:e=>false,cast:false})
 for(const [x0,x1] of [[HW,CUP.x0-60],[CUP.x1+60,WX-16]])put(roundBox([x0,HY-14,0],[x1,HY,95],4,2),{color:TRIM,cast:false})
 put(merge([box([HW,-HY-14,0],[WX,-HY,40]),box([0,BS-14,0],[BX,BS,40])]),{color:TRIM,cast:false})
 for(const s of [0,1])put(roundBox([s?CUP.x1:CUP.x0-60,HY-14,0],[s?CUP.x1+60:CUP.x0,HY,2080],4,2),{color:TRIM,cast:false})
 put(P3.moved(merge([roundBox([-300,0,20],[0,22,2010],4,2)]),mul(move(CUP.x0-2,HY-16,0),turnZ(-14))),{color:'#f1ebdf',cast:false});put(P3.moved(merge([roundBox([0,0,20],[300,22,2010],4,2)]),mul(move(CUP.x1+2,HY-16,0),turnZ(14))),{color:'#f1ebdf',cast:false})
 // the cupboard: shelves, towels, bottles, and the low basket
 const sh=[];for(const z of [420,790,1160,1530])sh.push(box([CUP.x0,HY+20,z],[CUP.x1,CUP.y,z+20]));put(merge(sh),{color:'#e9dfcb',grain:[.002,.03,.5]})
 ;[[-2230,440,'#7fa39a',4],[-1960,440,'#e5d9c4',3],[-2200,810,'#c97f5d',4],[-1930,810,'#93a8bd',5]].forEach(([x,z,c,n])=>{for(let k=0;k<n;k++)put(roundBox([x+k%2*5,HY+40,z+k*50],[x+225-k%3*5,CUP.y-50,z+47+k*50],21,3),{color:c,grain:[.35,.35,.35],shine:0})})
 ;[[-1700,'#4e7fb0',210,34],[-1690,'#e6b13f',150,30]].forEach(([x,c,h,r],k)=>{const y=700+k*95;put(merge([cylinder([x,y,440],[x,y,440+h],r,20),cylinder([x,y,440+h],[x,y,470+h],r*.4,14)]),{color:c,shine:.3})})
 put(merge([roundBox([-2230,600,1180],[-1900,860,1400],8,2)]),{color:'#b08a5c',grain:[.05,.05,.05]});put(roundBox([-1850,610,1180],[-1690,850,1330],10,2),{color:'#7a8f6f'})
 {const st=[];for(let z=8;z<78;z+=11)st.push(tube([[STORE.x0+4,STORE.y0+8,z],[STORE.x0+4,STORE.y1,z],[STORE.x1-4,STORE.y1,z],[STORE.x1-4,STORE.y0+8,z]],5.2,6));for(const x of [STORE.x0+4,STORE.x1-4])st.push(tube([[x,STORE.y0+4,2],[x,STORE.y0+4,80]],5,6));put(merge([box([STORE.x0,STORE.y0,0],[STORE.x1,STORE.y1,STORE.h]),...st]),{color:'#b98d57',grain:[.2,.2,.2],shine:.05})}
 // things on the hall walls
 ;[[-2700,1250,330,420,'#d7c08a'],[-1290,1300,300,380,'#8fb0a8'],[-920,1330,360,300,'#c9785a']].forEach(([x,z,w,h,c])=>{const y=HY;put(roundBox([x,y-22,z],[x+w,y,z+h],4,2),{color:'#4a3a2b',cast:false});put(box([x+20,y-24,z+20],[x+w-20,y-22,z+h-20]),{color:'#f2ede1',cast:false,shine:0});put(cushion([x+w/2,y-24,z+h*.45],[w*.24,1.5,h*.22],.8,.8,12),{color:c,cast:false,shine:0})})
 put(cylinder([-560,HY-10,1060],[-560,HY,1060],44,24),{color:'#fbfaf5',cast:false})
 // home: a flat mat with a light
 put(roundBox([HOMEPOSE[0]-150,HOMEPOSE[1]-150,0],[HOMEPOSE[0]+150,HOMEPOSE[1]+150,2.4],1,1),{color:'#3a4045',cast:false})
 // the bathroom
 put(box([STRIP.x0+7,-DY,0],[STRIP.x1-7,DY,STRIP.h]),{color:'#a9a294',shine:.35});for(const s of [0,1]){const a=s?STRIP.x1-7:STRIP.x0+7,b=s?STRIP.x1+4:STRIP.x0-4;put({p:[a,-DY,STRIP.h,a,DY,STRIP.h,b,-DY,.4,b,DY,.4],i:[0,1,2,1,3,2]},{color:'#a9a294',shine:.35,cast:false})}
 put(roundBox([MAT.x0,MAT.y0,0],[MAT.x1,MAT.y1,MAT.h],5,3),{color:'#5f8f9b',grain:[.22,.22,.22],shine:0});put(roundBox([MAT.x0+35,MAT.y0+35,2],[MAT.x1-35,MAT.y1-35,MAT.h+.6],4,2),{color:'#79a8b2',grain:[.22,.22,.22],shine:0,cast:false})
 const [tx,ty]=SEAT,CER='#fbfbf8'
 put(merge([cushion([tx+100,ty,200],[175,115,205],.75,.6,18),cushion([tx+90,ty,372],[245,185,46],.85,.6,20),roundBox([8,ty-190,390],[165,ty+190,770],26,3),roundBox([4,ty-200,768],[172,ty+200,800],12,3)]),{color:CER,shine:.35})
 // the screen: frosted glass in a thin frame. Whoever is behind it is only a soft shape.
 const GLASS='#d3e2e2';put(box([8,SCREEN.y-5,SCREEN.z0],[SCREEN.x1-8,SCREEN.y+5,SCREEN.z1]),{color:GLASS,shine:.2})
 put(merge([box([0,SCREEN.y-9,SCREEN.z0-14],[SCREEN.x1,SCREEN.y+9,SCREEN.z0]),box([0,SCREEN.y-9,SCREEN.z1],[SCREEN.x1,SCREEN.y+9,SCREEN.z1+14]),box([SCREEN.x1-12,SCREEN.y-9,0],[SCREEN.x1+4,SCREEN.y+9,SCREEN.z1+14]),box([0,SCREEN.y-9,0],[12,SCREEN.y+9,SCREEN.z1+14])]),{color:'#8d9a9c',shine:.5})
 // a soft shape: the outline of head, back and lap, drawn as many flat layers, each a little smaller and darker
 const oval=(x,z,a,b,ex)=>k=>{const p=[x,0,z],i=[];for(let j=0;j<44;j++){const t=j/44*2*Math.PI,w=v=>Math.sign(v)*Math.pow(Math.abs(v),ex);p.push(x+w(Math.cos(t))*(a+k),0,z+w(Math.sin(t))*(b+k));i.push(0,1+j,1+(j+1)%44)}return {p,i}},body=[oval(275,1125,74,96,1),oval(262,985,46,70,1),oval(262,850,112,150,.75),oval(290,640,140,110,.75),oval(470,545,190,52,.7)]
 for(let n=0;n<9;n++){const t=n/8,c='#'+[[211,166],[226,190],[226,194]].map(([u,v])=>Math.round(u+(v-u)*(1-(1-t)*(1-t))).toString(16).padStart(2,'0')).join('');silh.push(put(merge(body.map(b=>b(34-n*6.5))),{color:c,shine:.1,cast:false}))}
 gear.button=put(merge([roundBox([SCREEN.x1-12,SCREEN.y-34,600],[SCREEN.x1+4,SCREEN.y-9,660],4,2)]),{color:'#eceae2'});gear.lamp=put(cylinder([SCREEN.x1-4,SCREEN.y-34,630],[SCREEN.x1-4,SCREEN.y-40,630],15,20),{color:'#ff6a00',emit:.1})
 put(P3.moved(lathe([[-52,18],[-52,20],[52,20],[52,18],[-52,18]]),mul(move(175,575,20),turnZ(24))),{color:'#a98660',shine:0})   // the empty tube, dropped
 put(merge([roundBox([BX-430,300,380],[BX,980,830],10,2)]),{color:'#b08a62',grain:[.02,.002,.3]});put(roundBox([BX-450,280,830],[BX,1000,870],8,2),{color:CER,shine:.3});put(cushion([BX-230,640,880],[150,205,55],.8,.8,18),{color:CER,shine:.35});put(tube([[BX-60,640,870],[BX-60,640,1010],[BX-90,640,1040],[BX-160,640,1030]],11,10),{color:'#b9bfc2',shine:.6})
 put(roundBox([BX-14,380,1120],[BX,900,1860],6,2),{color:'#4a3a2b',cast:false});put(box([BX-16,400,1140],[BX-14,880,1840]),{color:'#cfe0e4',cast:false,shine:.4})
 put(merge([cylinder([1080,BN-60,1150],[1620,BN-60,1150],9,12),cylinder([1090,BN,1150],[1090,BN-60,1150],7,10),cylinder([1610,BN,1150],[1610,BN-60,1150],7,10)]),{color:'#b9bfc2',shine:.5});put(roundBox([1170,BN-78,700],[1480,BN-44,1166],15,3),{color:'#c97f5d',grain:[.3,.3,.3],shine:0})
 {const px=1560,py=60;put(lathe([[0,0],[0,70],[170,92],[170,78]]).p?P3.moved(lathe([[0,1],[0,70],[170,92],[170,78],[150,1]]),mul(move(px,py,0),lift(90))):null,{color:'#d8d2c4',shine:.2});const lf=[];for(let k=0;k<11;k++){const a=k*137.5,t=30+k%4*14,d=dir(a);lf.push(P3.moved(cushion([0,0,150],[30,5,160],1,1,10),mul(move(px,py,140),mul(turnZ(a),lift(-t*.7)))))}put(merge(lf),{color:'#4f7d56',shine:.15})}
 // the door
 const L=LEAF.len,dm=merge([roundBox([0,0,14],[L,LEAF.t,2020],3,2)]),pan=[];for(const [z0,z1] of [[160,860],[1010,1880]])pan.push(roundBox([110,LEAF.t-1,z0],[L-110,LEAF.t+5,z1],5,2),roundBox([110,-5,z0],[L-110,1,z1],5,2))
 leafObj=[put(dm,{color:'#f1ece0',shine:.12,hide:leafBlocks}),put(merge(pan),{color:'#e9e2d2',shine:.12,hide:leafBlocks}),put(merge([tube([[L-60,LEAF.t,980],[L-60,LEAF.t+48,980],[L-170,LEAF.t+48,980]],9,10),tube([[L-60,0,980],[L-60,-48,980],[L-170,-48,980]],9,10)]),{color:'#8d8a82',shine:.6,hide:leafBlocks}),put(box([0,0,14],[L,LEAF.t,46]),{color:'#f1ece0',shine:.1})]
 // loose things
 gear.basket=[put(merge([roundBox([-185,-125,0],[185,125,12],5,2),...Array.from({length:17},(_,k)=>{const z=8+k*14.5,w=.9+k*.0062,P=[];for(let j=0;j<28;j++){const a=j/28*2*Math.PI,p=(v)=>Math.sign(v)*Math.pow(Math.abs(v),.35);P.push([p(Math.cos(a))*180*w,p(Math.sin(a))*120*w,z])}return tube(P,7.6,6,true)})]),{color:'#c9a878',grain:[.15,.15,.15],shine:.04}),
  put(merge([cushion([-60,20,235],[105,80,42],.8,.9,14),cushion([80,-30,240],[90,75,38],.8,.9,14)]),{color:'#6d86a3',grain:[.3,.3,.3],shine:0}),put(merge([cushion([20,45,262],[95,52,30],.7,.9,14),tube([[150,60,250],[186,70,225],[196,74,150]],19,8)]),{color:'#d9dcd2',grain:[.3,.3,.3],shine:0})]
 for(const c of ['#c65f3a','#c65f3a','#31506e','#31506e'])shoes.push([put(merge([cushion([0,0,14],[139,46,15],.75,.4,18)]),{color:'#efeade',shine:.05}),put(merge([cushion([35,0,38],[98,41,34],.8,.9,16),cushion([-70,0,52],[60,38,43],.75,.7,16)]),{color:c,grain:[.2,.2,.2],shine:.05}),put(cushion([-66,0,88],[44,25,9],.9,1,12),{color:'#2a2623',shine:0,cast:false}),put(merge([-6,18,42].map(x=>tube([[x,-24,64-x*.12],[x+3,0,76-x*.2],[x,24,64-x*.12]],3,6))),{color:'#f7f4ec',shine:0,cast:false})])
 // the robot's two tools
 const DARK='#2b2f33',OR='#ff6a00'
 gear.peg=[put(merge([roundBox([-66,-34,40],[-57,34,66],3,2),roundBox([-82,-15,PEG.z-9],[-60,15,PEG.z+9],4,2),cylinder([-80,0,PEG.z],[PEG.stop,0,PEG.z],7,14),cylinder([PEG.stop+5,0,PEG.z],[PEG.stop,0,PEG.z],27,28),cylinder([PEG.stop,0,PEG.z],[PEG.tip+16,0,PEG.z],PEG.r,14)]),{color:DARK,shine:.3}),put(cushion([PEG.tip+9,0,PEG.z],[10,7.5,7.5],1,1,12),{color:OR,shine:.15})]
 const ca=Math.cos(BEND*D),sa=Math.sin(BEND*D),bl=(k,y,t)=>[72+k*ca-t*sa,y,4+k*sa+t*ca],P=[],I=[];[[-6,9,3],[8,14,2.2],[30,17,1.4],[BLADE,17,.5]].forEach(([k,y,t])=>{P.push(...bl(k,-y,t),...bl(k,y,t),...bl(k,-y,0),...bl(k,y,0))});for(let k=0;k<3;k++){const a=k*4,b=a+4;I.push(a,b,a+1,a+1,b,b+1,a+2,a+3,b+2,a+3,b+3,b+2,a,a+2,b,b,a+2,b+2,a+1,b+1,a+3,b+1,b+3,a+3)}I.push(12,14,13,13,14,15)
 gear.scoop=[put({p:P,i:I},{color:OR,shine:.25}),put(merge([roundBox([46,-6,1],[72,6,9],3,2)]),{color:OR,shine:.2})]
 gear.cradle=put(merge([roundBox([-50,46,58.8],[-6,64,64],2.5,2),roundBox([6,46,58.8],[50,64,64],2.5,2)]),{color:DARK,shine:.2})
 // the rolls
 meshes={roll:rollMesh(false),flat:rollMesh(true),spare:rollMesh(false),dud:rollMesh(false),dudFlat:rollMesh(true)}
 trailObj=put({p:[0,0,0,0,0,0,0,0,0],i:[0,1,2]},{color:WHITE,shine:0,dynamic:true,cast:false,emit:.05})
 // the person behind the screen, dressed, and the one hand that comes down
 makePerson({pose:'sitting',at:SEAT,turn:90,seat:SEAT[2],cell:17,shirt:'#d9a441',trousers:'#46566b'}).build()
 const SK='#c98f6b',arm_=[tube([[-6,0,18],[-12,0,60],[-22,0,150],[-34,0,260]],25,12)],slv=tube([[-32,0,230],[-46,0,330],[-90,0,760]],43,14)
 const curl=(R,a0,a1,y,r)=>{const p=[];for(let k=0;k<=6;k++){const a=(a0+(a1-a0)*k/6)*D;p.push([Math.cos(a)*R,y*(1-.12*k/6),-55+Math.sin(a)*R])}return tube(p,r,8)}
 const claw=(R,e)=>merge([cushion([-2,0,17],[37,45,15],.8,.9,14),...[-32,-11,11,32].map((y,k)=>curl(R+[2,0,0,3][k],72,e+(k===3?12:0),y,9.6)),(()=>{const p=[];for(let k=0;k<=5;k++){const a=(112+k/5*(e<20?52:26))*D;p.push([Math.cos(a)*(R+1),-30-k*2,-55+Math.sin(a)*(R+1)])}return tube(p,11,8)})(),...arm_])
 handObj=[put(claw(66,8),{color:SK,shine:.04}),put(claw(82,30),{color:SK,shine:.04}),put(slv,{color:'#d9a441',shine:.02}),
  put(merge([cushion([0,0,0],[38,33,31],.75,.8,14),...[-19,-6,7,20].map(z=>cushion([-20,-20,z],[23,18,7.6],.8,.9,8)),tube([[12,-4,18],[4,-8,46],[-2,-8,78]],11,10),tube([[30,4,4],[90,20,60],[150,36,130],[190,46,240]],24,12)]),{color:SK,shine:.04}),put(tube([[172,42,196],[200,48,290],[215,52,620]],43,14),{color:'#d9a441',shine:.02})]
 scene.centre=[-650,150,150];scene.radius=2500;scene.sun=P3.norm([-.32,-.62,1]);scene.sky='#e7dfd0'
 scene.labels=[{text:'The peg: it carries the roll like a tail',p:()=>at(P3.robotBase(),[PEG.tip,0,PEG.z]),dx:30,dy:60},{text:'The scoop, for tipping a standing roll',p:()=>at(P3.robotBase(),[0,55,66]),dx:-240,dy:-80},{text:'Camera',p:()=>at(P3.robotBase(),[70,0,50]),dx:60,dy:-60},{text:'The roll',p:()=>roll.c,dx:40,dy:-90},{text:'Low basket, open at the front',p:[-1950,606,20],dx:-60,dy:-130},{text:'Door strip, 12 mm',p:[-55,-150,12],dx:-130,dy:70},{text:'Bath mat, 10 mm',p:[780,0,10],dx:40,dy:50},{text:'Frosted screen, open below',p:[640,510,900],dx:50,dy:-60},{text:'Call button',p:[SCREEN.x1-4,SCREEN.y-40,630],dx:60,dy:10}]
}
function showTrail(){
 trail.dirty=false;const p=[],i=[],w=RL/2,pt=trail.pts,n=pt.length
 for(let k=0;k<n;k++){const q=pt[k],z=4.6+.9*Math.sin(k*1.7)+(k===0&&n>3?7:0),o=p.length/3;for(const s of [-1,1])p.push(q.p[0]-q.n[1]*s*w,q.p[1]+q.n[0]*s*w,z+s*.3*Math.sin(k*2.3)+floorAt(...q.p));if(k&&!q.cut)i.push(o-2,o-1,o,o-1,o+1,o)}
 trailObj.visible=i.length>0;if(i.length)refresh(trailObj.mesh,{p,i})
}
function show(){
 settle()
 const base=P3.robotBase(),pm=base;for(const o of gear.peg)o.model=pm;gear.cradle.model=base
 const sm=mul(base,scoop.held&&sim.arm?frames(0,sim.arm.q)[2]:frames(0,Q_CRADLE)[2]);for(const o of gear.scoop)o.model=sm
 showRoll(meshes.roll,!roll.squashed,roll);showRoll(meshes.flat,roll.squashed,roll)
 showRoll(meshes.spare,!!spare.c,{...spare,a:[Math.cos(spare.a*D),Math.sin(spare.a*D),0],u:[0,0,1]});showRoll(meshes.dud,!!dud.c&&!dud.squashed,dud);showRoll(meshes.dudFlat,!!dud.c&&dud.squashed,dud)
 if(trail.dirty)showTrail()
 const lm=mul(move(0,-DY,0),turnZ(90-door.a));for(const o of leafObj)o.model=lm
 const b=things[0];gear.basket.forEach(o=>{o.model=mul(move(b.c[0],b.c[1],0),turnZ(b.a))});shoes.forEach((s,k)=>{const t=things[k+1];for(const o of s){o.visible=!!t;if(t)o.model=mul(move(t.c[0],t.c[1],0),turnZ(t.a))}})
 {const a=view.az*D,e=clamp(view.el,2,88)*D,out=leafBlocks([view.at[0]+view.dist*Math.cos(e)*Math.cos(a),view.at[1]+view.dist*Math.cos(e)*Math.sin(a)]);for(let k=0;k<3;k++)leafObj[k].cast=!out}   // a door that is not drawn throws no shadow either
 const thumb=hand.phase==='thumb',on=hand.phase!=='away'||hand.z<890,hm=move(hand.x,hand.y,hand.z);handObj[0].visible=on&&!thumb&&hand.open<.5;handObj[1].visible=on&&!thumb&&hand.open>=.5;handObj[2].visible=on&&!thumb;handObj[3].visible=handObj[4].visible=on&&thumb;handObj.forEach(o=>{o.model=hm})
 const nod=Math.sin(sim.t*1.1)*3;silh.forEach((o,n)=>{o.model=move(nod*.6,SCREEN.y-5.4-n*.35,nod*.4)});gear.lamp.emit=state.busy?.55+.45*Math.sin(sim.t*7):.1
}
const VIEWS={Hall:{az:-98,el:24,dist:4900,at:[-1330,150,250]},'The roll':{az:-112,el:17,dist:1250,at:null},'At the door':{az:-138,el:24,dist:2500,at:[60,40,220]},'Under the screen':{az:-103,el:9,dist:1550,at:[480,420,170]},'From above':{az:-90,el:86,dist:6600,at:[-620,150,0]}}
const cam={follow:false,auto:true,shown:0,roll:false}
/** How far there is still to go, in mm: to the roll, and from there to the hand. */
function toGo(){
 if(roll.at==='hand')return 0;const b=bodyPose(),fromDoor=1350,legs_=roll.at==='peg'?0:hyp(b[0]-roll.c[0],b[1]-roll.c[1]);if(roll.at==='peg'&&b[0]>-60)return hyp(b[0]-HAND[0],b[1]-HAND[1]-pegAt())
 return legs_+hyp(roll.c[0]+330,roll.c[1]-20)*(roll.c[0]>-330?0:1)+fromDoor-(roll.c[0]>-330?roll.c[0]+330:0)
}
app.frame=dt=>{
 show()
 const b=at(P3.robotBase(),[0,0,0]),k=1-Math.exp(-dt/.4)
 if(cam.follow||cam.roll){
  const hold=b[0]>150&&state.stage===5,t=cam.roll?roll.at==='hand'?[HAND[0],HAND[1],120]:[roll.c[0],roll.c[1],60]:hold?[470,430,150]:[b[0],b[1],80];view.at=view.at.map((v,j)=>v+(t[j]-v)*k)
  if(cam.auto&&cam.follow){const g=hold||state.stage===6&&b[0]>100?[-104,11,1500]:b[0]>-560?[-146,21,1750]:[-104,19,1650],e=1-Math.exp(-dt/1.1);view.az+=wrap(g[0]-view.az)*e;view.el+=(g[1]-view.el)*e;view.dist+=(g[2]*(W_()<520?1.25:1)-view.dist)*e}
 }
 if(performance.now()-cam.shown>150){cam.shown=performance.now();const d=toGo()
  P3.stats([['Distance to go',(d/1000).toFixed(1)+' m'],['Method',state.how],['Since the button',clock(state.done&&!state.busy?state.done:state.time)],['Push or pull needed',state.need>.02?state.need.toFixed(1)+' N'+(state.needWhat?' '+state.needWhat:''):'–'],['Now',state.what]])}
}
const W_=()=>stage.clientWidth
/** Is the person's upper body in plain sight of the viewer? They are dressed, but it is still private: the picture is then covered with tiles. */
function exposed(e){
 const p=[260,800,900];if(crosses(e,p,0,SCREEN.x1,SCREEN.y-6,SCREEN.y+6)){const t=(SCREEN.y-e[1])/(p[1]-e[1]),z=e[2]+(p[2]-e[2])*t;if(z>SCREEN.z0&&z<SCREEN.z1+40)return false}
 return true
}
function bubble(fg,p,text,below){
 const s=P3.project(p);if(!s)return;const W=stage.clientWidth;fg.font='600 14px system-ui';const max=Math.min(230,W-40),lines=[];let l='';for(const w of text.split(' ')){if(fg.measureText(l+w).width>max){lines.push(l.trim());l=''}l+=w+' '}lines.push(l.trim())
 const w=Math.max(...lines.map(t=>fg.measureText(t).width))+22,h=lines.length*19+13,x=clamp(s[0]-w*.35,8,W-w-8),y=clamp(s[1]-h-34,8,stage.clientHeight-h-8)
 fg.fillStyle='#ffffff';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.stroke();const tx=clamp(s[0],x+16,x+w-16);fg.beginPath();fg.moveTo(tx-8,y+h-1);fg.lineTo(s[0],Math.max(y+h+8,s[1]-8));fg.lineTo(tx+8,y+h-1);fg.fill();fg.beginPath();fg.moveTo(tx-8,y+h);fg.lineTo(s[0],Math.max(y+h+8,s[1]-8));fg.lineTo(tx+8,y+h);fg.stroke()
 fg.fillStyle='#10261c';fg.textBaseline='middle';lines.forEach((t,k)=>fg.fillText(t,x+11,y+17+k*19))
}
app.overlay=fg=>{
 const a=view.az*D,e=clamp(view.el,2,88)*D,eye=[view.at[0]+view.dist*Math.cos(e)*Math.cos(a),view.at[1]+view.dist*Math.cos(e)*Math.sin(a),view.at[2]+view.dist*Math.sin(e)]
 if(exposed(eye)){
  const pts=[];for(const x of [90,520])for(const y of [610,990])for(const z of [440,1230]){const s=P3.project([x,y,z]);if(s)pts.push(s)}
  if(pts.length===8){const x0=Math.min(...pts.map(p=>p[0])),x1=Math.max(...pts.map(p=>p[0])),y0=Math.min(...pts.map(p=>p[1])),y1=Math.max(...pts.map(p=>p[1])),n=9,g=Math.max(5,(x1-x0)/n),tone=['#e9d9b8','#cdbb9c','#d9a441','#b9c6c4','#f1ebdd','#a9b6b2']
   for(let i=0;i*g<x1-x0;i++)for(let j=0;j*g<y1-y0;j++){fg.fillStyle=tone[(i*7+j*13+(i*j)%5)%6];fg.fillRect(x0+i*g,y0+j*g,g+.6,g+.6)}
   if(x1-x0>60){fg.font='700 13px system-ui';fg.textBaseline='middle';const w=fg.measureText('Private').width;fg.fillStyle='#10261c';fg.fillRect((x0+x1)/2-w/2-8,(y0+y1)/2-12,w+16,24);fg.fillStyle='#fff';fg.fillText('Private',(x0+x1)/2-w/2,(y0+y1)/2+1)}}
 }
 if(state.bubble)bubble(fg,state.bubble.who==='robot'?at(P3.robotBase(),[20,0,130]):[430,SCREEN.y,1080],state.bubble.text)
 if(state.knock>0&&door.a<88){const p=P3.project([...onLeaf(520,10),120]);if(p){fg.strokeStyle='#10261c';fg.lineWidth=2.5;for(const q of [-.9,-.3,.3,.9]){fg.beginPath();fg.moveTo(p[0]+Math.sin(q)*16,p[1]-Math.cos(q)*16);fg.lineTo(p[0]+Math.sin(q)*30,p[1]-Math.cos(q)*30);fg.stroke()}}}
}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
 document.querySelectorAll('#kinds button').forEach((b,k)=>b.setAttribute('aria-pressed',kinds[k]===state.kind));$('#shut').setAttribute('aria-pressed',door.shut)
}
const about=()=>'The roll is '+KIND[state.kind]+'. The door is '+(door.shut?'shut':'ajar')+'. '
function fresh(kind,shut){newDay(kind,shut);phase(-1);state.how='None yet';state.what='Waiting';state.done=0;state.need=0;state.bubble=null;say(about()+'Press the button.');marks()}
function go(){
 if(app.paused)app.paused=false
 if(roll.at==='hand'){fresh();say('You have paper now, so this is a new day. '+about())}
 cam.follow=true;cam.auto=true;cam.roll=false;marks();P3.run(job)
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const v=VIEWS[n];cam.follow=false;cam.roll=n==='The roll';Object.assign(view,{az:v.az,el:v.el,dist:v.dist*(W_()<520?1.35:1),at:v.at?v.at.slice():[...roll.c]});marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#kinds',['In the basket','On its side','Standing up','Against the wall','Squashed'],(n,b)=>fresh(kinds[[...$('#kinds').children].indexOf(b)],false))
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{cam.follow=!cam.follow;cam.auto=true;cam.roll=false;marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>{cam.auto=false;P3.zoom(1/1.2)};$('#minus').onclick=()=>{cam.auto=false;P3.zoom(1.2)}
 $('#go').onclick=go;$('#stop').onclick=()=>P3.run(halt);$('#new').onclick=()=>fresh()
 $('#kick').onclick=()=>{if(!kick())say(roll.at==='peg'?'The roll is on the robot.':'You already have the roll.');else if(!state.busy)say('Off it goes. Press the button.')}
 $('#shut').onclick=()=>{const b=bodyPose();if(b[0]>-620){say('The robot is in the doorway.');return}door.shut=!door.shut;door.a=door.shut?0:ran(9,45);door.stuck=false;marks();if(!state.busy)say(about()+'Press the button.')}
 stage.addEventListener('pointerdown',()=>{cam.down=true});stage.addEventListener('pointermove',e=>{if(cam.down&&e.buttons&&roll.at!=='user')cam.auto=false});stage.addEventListener('pointerup',()=>{cam.down=false});stage.addEventListener('wheel',()=>{cam.auto=false})
 // drag the roll about the hall; let go while moving and it rolls on
 let drag=null
 app.onGrab=r=>{
  if(roll.at!=='floor')return false;const t=dot3(P3.sub(roll.c,r.from),r.dir),p=r.from.map((v,k)=>v+r.dir[k]*t);if(hyp(...P3.sub(p,roll.c))>roll.R*1.25)return false
  roll.at='user';drag={p:null,v:[0,0],t:performance.now()};if(!state.busy)say('Put it anywhere in the hall.');return true
 }
 app.onDrag=r=>{
  if(roll.at!=='user'||r.dir[2]>-.02)return;const z=upright()?roll.L/2:roll.R,t=(z+12-r.from[2])/r.dir[2],p=[clamp(r.from[0]+r.dir[0]*t,HW+90,-420),clamp(r.from[1]+r.dir[1]*t,-HY+70,HY-70)]
  if(low().some(b=>gap(b,...p)<62))return;const now=performance.now(),d=Math.max(8,now-drag.t)/1000;drag.v=[0,1].map(k=>drag.v[k]*.6+.4*(p[k]-roll.c[k])/d);drag.t=now;roll.c=[...p,z+12]
 }
 app.onDrop=()=>{if(roll.at!=='user')return;const l=hyp(...drag.v),s=performance.now()-drag.t>90?0:Math.min(1,500/(l||1));roll.at='floor';roll.v=[drag.v[0]*s,drag.v[1]*s,0];roll.w=[0,0,0];if(trail.pts.length&&roll.loose)trail.pts.push({p:[roll.c[0],roll.c[1]],n:[-roll.a[1],roll.a[0]],cut:true});wake()}
}
newDay('standing',false)
if(live){build();page();Object.assign(view,{az:-102,el:23,dist:W_()<520?6200:4700,at:[-1290,150,250],min:400,max:9500,fov:30});app.speed=1;phase(-1);say(about()+'Press the button.');marks();P3.start()}
return {fresh,go,cam,view:VIEWS,kick,spare,dud,roll,door,hand,state,trail,things,solids,newDay,job,halt,deliver,fits,way,pickPose,flipPose,settle,kinds,scoop,low,get seed(){return seed},set seed(v){seed=v},_:{fitOne:(p,b)=>!overlap(corners(p,FP.x0,FP.x1,FP.y),b)&&!overlap(corners(p,PEG.tip-6,PEG.stop,9),b),gap,rollPose,pushPoses,trailLength,lying,upright,hang,mode,place_}}
})()
