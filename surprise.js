'use strict'
// A domino run laid overnight: the shapes, real toppling of solid blocks, and a small robot that sets the dominoes one by one. Loaded after
// rev-f-physics.js (only its quaternion helpers are used) and play3d.js. Floor z=0, x east, y north, mm, g, s.
// A domino's own axes: x along its width, y through its thickness (the way the run goes), z up its height.
const SURPRISE=(()=>{
const {box,roundBox,tube,cylinder,merge,view,scene,bot,app,TICK,wrap,mix}=P3
const {turn:turnQ,unturn,qmul,unit}=physics
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}})
let seed=(Date.now()^Math.random()*1e9)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),gauss=s=>s*Math.sqrt(-2*Math.log(1-rnd()))*Math.cos(6.2832*rnd()),hyp=Math.hypot
const DW=18,DT=6,DH=36,STEP=20,MASS=3.2                      // a small domino, and how far apart they stand

// ---- the shapes. A pen draws each line of a run: straight on, or along a bend; slots are then marked off every 20 mm.
function pen(x,y,a,moves){
 const pts=[[x,y,a]];for(const [l,r] of moves){const n=Math.max(1,Math.round(Math.abs(l)/4)),d=l/n;for(let k=0;k<n;k++){const t=r?d/r/D:0;x+=d*Math.cos((a+t/2)*D);y+=d*Math.sin((a+t/2)*D);a+=t;pts.push([x,y,a])}}return pts
}
const bend=(deg,r)=>[Math.abs(deg)*D*r,deg>0?r:-r]
/** A line through corner points, the corners rounded to radius r. */
function rounded(P,r){
 const out=[];let from=P[0];const go=(a,b)=>{const l=hyp(b[0]-a[0],b[1]-a[1]),n=Math.max(1,Math.round(l/4)),t=Math.atan2(b[1]-a[1],b[0]-a[0])/D;for(let k=out.length?1:0;k<=n;k++)out.push([a[0]+(b[0]-a[0])*k/n,a[1]+(b[1]-a[1])*k/n,t])}
 for(let k=1;k<P.length-1;k++){
  const u=Math.atan2(P[k][1]-P[k-1][1],P[k][0]-P[k-1][0])/D,v=Math.atan2(P[k+1][1]-P[k][1],P[k+1][0]-P[k][0])/D,t=wrap(v-u),d=r*Math.tan(Math.abs(t)/2*D),A=[P[k][0]-d*Math.cos(u*D),P[k][1]-d*Math.sin(u*D)]
  go(from,A);for(const q of pen(A[0],A[1],u,[bend(t,r)]).slice(1))out.push(q);from=out[out.length-1]
 }
 go(from,P[P.length-1]);return out
}
const LETTERS={C:[[.95,.86],[.72,1],[.05,1],[.05,0],[.72,0],[.95,.14]],D:[[.05,.06],[.05,1],[.9,1],[.9,0],[.2,0]],I:[[.5,0],[.5,1]],J:[[.8,1],[.8,0],[.1,0],[.1,.3]],L:[[.1,1],[.1,0],[.9,0]],M:[[0,0],[.08,1],[.5,.2],[.92,1],[1,0]],N:[[.05,0],[.05,1],[.95,0],[.95,1]],O:[[.3,1],[.02,1],[.02,0],[.98,0],[.98,1],[.45,1]],P:[[.08,0],[.08,1],[.92,1],[.92,.45],[.25,.45]],S:[[.92,.84],[.8,1],[.06,1],[.06,.52],[.94,.52],[.94,0],[.18,0],[.06,.16]],U:[[.05,1],[.05,0],[.95,0],[.95,1]],V:[[0,1],[.5,0],[1,1]],W:[[0,1],[.22,0],[.5,.8],[.78,0],[1,1]],Z:[[.05,1],[.95,1],[.05,0],[.95,0]]}
const FORK=21                                                // where a line splits, one wide block tips the first two of the branches, each this far off the middle
function shape(name){
 if(name==='Heart'){
  const R=between(108,126),x0=0,y0=-R*1.75,stem=pen(x0,y0-78,90,[[42,0]]),arm=s=>pen(x0+s*FORK,y0+2,90-s*14,[bend(-s*31,60),[2*R-34,0],bend(s*180,R),[2*R*.02+4,0]])
  return {name,lines:[stem,arm(-1),arm(1)],fork:[x0,y0-18,90],text:'a heart'}
 }
 if(name==='Wave'){
  const R=between(105,135),n=4,a=between(38,52),s=rnd()<.5?1:-1,m=[[40,0],bend(-s*a,R)];for(let k=0;k<n;k++)m.push(bend((k%2?-1:1)*s*2*a,R));m.push(bend((n%2?1:-1)*-s*a,R),[40,0])
  const p=pen(0,0,s*a,m),x=(p[0][0]+p[p.length-1][0])/2,y=p.reduce((t,q)=>t+q[1],0)/p.length;return {name,lines:[p.map(q=>[q[0]-x,q[1]-y,q[2]])],text:'a wave'}
 }
 if(name==='Letter Y'||name==='Letter T'){
  const t=name.endsWith('T'),stem=pen(0,-210,90,[[t?302:182,0]]),y=t?110:-10,arm=s=>pen(s*FORK,y+20,90-s*14,t?[bend(-s*76,62),[95,0]]:[bend(-s*22,70),[190,0]]);return {name,lines:[stem,arm(-1),arm(1)],fork:[0,y,90],text:'the letter '+name.slice(-1)}
 }
 const l=name.slice(-1),w=l==='M'||l==='W'?520:l==='I'?0:340,h=420;return {name,lines:[rounded(LETTERS[l].map(([x,y])=>[(x-.5)*w,(y-.5)*h]),l==='S'||l==='P'?58:64)],text:'the letter '+l}
}
const NAMES=['Heart','Wave',...'CDIJLMNOPSTUVWYZ'].map(n=>n.length===1?'Letter '+n:n)
function slotsOf(s){
 const out=[];s.lines.forEach((p,line)=>{let next=0,d=0,k=0;for(let n=0;n<p.length;n++){if(n)d+=hyp(p[n][0]-p[n-1][0],p[n][1]-p[n-1][1]);if(d>=next-1e-6){out.push({x:p[n][0],y:p[n][1],a:p[n][2],line,k:k++});next+=STEP}}})
 return out.filter((s,n)=>!out.some((o,m)=>m<n&&o.line!==s.line&&s.k>4&&o.k>4&&hyp(o.x-s.x,o.y-s.y)<44))     // where two branches meet again, no two stand in each other's place
}

// ---- physics: solid blocks on a floor. Awake blocks are moved by gravity, contact and friction; blocks at rest sleep until something touches them.
const G=9810,SUB=4,HX=DW/2,HY=DT/2,HZ=DH/2,HALFS=[HX,HY,HZ],REACH=hyp(HX,HY,HZ)
/** The two sorts of block: the dominoes, and the wide one that stands where a line splits. */
const sort=(hx,m)=>{const w=2*hx,o={hx,m,II:[12/(m*(DT*DT+DH*DH)),12/(m*(w*w+DH*DH)),12/(m*(w*w+DT*DT))],half:[hx,HY,HZ],reach:hyp(hx,HY,HZ),corners:[],spots:[]};for(const x of [-1,1])for(const y of [-1,1])for(const z of [-1,1])o.corners.push([x*hx,y*HY,z*HZ]);o.spots.push(...o.corners);for(const y of [-1,1])for(const z of [-1,1])o.spots.push([0,y*HY,z*HZ],[-hx,y*HY,z*HZ*.4],[hx,y*HY,z*HZ*.4]);return o}
const NARROW=sort(HX,MASS),BROAD=sort(21,MASS*42/18),SPOTS=NARROW.spots
const blocks=[],pushers=[]                                  // pushers: boxes moved from outside (feet, claws): {m, mp, c, e}
const cr=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],dt3=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
function axes(b){b.X=turnQ(b.q,[1,0,0]);b.Y=turnQ(b.q,[0,1,0]);b.Z=turnQ(b.q,[0,0,1])}
const arm3=(b,l)=>[b.X[0]*l[0]+b.Y[0]*l[1]+b.Z[0]*l[2],b.X[1]*l[0]+b.Y[1]*l[1]+b.Z[1]*l[2],b.X[2]*l[0]+b.Y[2]*l[1]+b.Z[2]*l[2]]
const spin=(b,v)=>{const x=dt3(b.X,v)*b.s.II[0],y=dt3(b.Y,v)*b.s.II[1],z=dt3(b.Z,v)*b.s.II[2];return [b.X[0]*x+b.Y[0]*y+b.Z[0]*z,b.X[1]*x+b.Y[1]*y+b.Z[1]*z,b.X[2]*x+b.Y[2]*y+b.Z[2]*z]}
const fixed=b=>!b||!b.awake
const wake=b=>{if(b.where==='floor'&&!b.awake){b.awake=true;b.rest=0}}
const speed=(b,r)=>[b.v[0]+b.w[1]*r[2]-b.w[2]*r[1],b.v[1]+b.w[2]*r[0]-b.w[0]*r[2],b.v[2]+b.w[0]*r[1]-b.w[1]*r[0]]
function shove(b,r,j,s){if(fixed(b))return;const m=s/b.s.m;b.v[0]+=j[0]*m;b.v[1]+=j[1]*m;b.v[2]+=j[2]*m;const a=spin(b,cr(r,j));b.w[0]+=a[0]*s;b.w[1]+=a[1]*s;b.w[2]+=a[2]*s}
const give=(b,r,n)=>{if(fixed(b))return 0;const c=cr(r,n);return 1/b.s.m+dt3(c,spin(b,c))}
/** Points of a that are inside b: each is pushed out through b's nearest face. */
function poke(a,b,C){
 const HX=b.s.hx;for(const l of a.s.spots){
  const r=arm3(a,l),d=[a.x[0]+r[0]-b.x[0],a.x[1]+r[1]-b.x[1],a.x[2]+r[2]-b.x[2]],y=dt3(d,b.Y);if(y>HY||y<-HY)continue;const x=dt3(d,b.X);if(x>HX||x<-HX)continue;const z=dt3(d,b.Z);if(z>HZ||z<-HZ)continue
  const py=HY-Math.abs(y),px=HX-Math.abs(x),pz=HZ-Math.abs(z),n=py<=px*1.6&&py<=pz*1.6?b.Y.map(v=>v*Math.sign(y)):pz<=px?b.Z.map(v=>v*Math.sign(z)):b.X.map(v=>v*Math.sign(x)),e=Math.min(py,px*1.6,pz*1.6)
  if(a.awake!==b.awake){const [m,o,q]=a.awake?[a,b,r]:[b,a,d];if(Math.abs(dt3(speed(m,q),n))>14)wake(o)}C.push({a,b,ra:r,rb:d,n,d:Math.min(e,2.5),mu:.18,j:0,k:[0,0]})
 }
}
function collect(f){
 const C=[]
 for(const b of blocks){
  if(!b.awake)continue
  if(b.x[2]<b.s.reach+.5)for(const l of b.s.corners){const r=arm3(b,l),z=b.x[2]+r[2];if(z<0)C.push({a:b,b:null,ra:r,n:[0,0,1],d:-z,mu:.42,j:0,k:[0,0]})}
  for(const o of blocks){
   if(o===b||(o.awake&&o.id<b.id)||o.where!=='floor')continue
   const dx=o.x[0]-b.x[0];if(dx>56||dx<-56)continue;const dy=o.x[1]-b.x[1],dz=o.x[2]-b.x[2];if(dx*dx+dy*dy+dz*dz>(b.s.reach+o.s.reach)**2)continue
   poke(b,o,C);poke(o,b,C)
  }
 }
 for(const k of pushers)for(const b of blocks){
  if(b.where!=='floor'||Math.abs(b.x[0]-k.at[0])>k.R||Math.abs(b.x[1]-k.at[1])>k.R||Math.abs(b.x[2]-k.at[2])>k.R)continue
  const m=k.mp.map((v,n)=>v+(k.m[n]-v)*f)
  const slide=l=>[0,1,2].map(n=>((k.m[n]-k.mp[n])*l[0]+(k.m[4+n]-k.mp[4+n])*l[1]+(k.m[8+n]-k.mp[8+n])*l[2]+k.m[12+n]-k.mp[12+n])/TICK)
  for(const l of b.s.spots){                                // a corner of the domino in the box
   const r=arm3(b,l),p=back(m,[b.x[0]+r[0],b.x[1]+r[1],b.x[2]+r[2]]),q=p.map((v,n)=>v-k.c[n]),e=q.map((v,n)=>k.e[n]-Math.abs(v));if(e.some(v=>v<=0))continue
   const n=e[0]<e[1]&&e[0]<e[2]?0:e[1]<e[2]?1:2,s=Math.sign(q[n]);wake(b);C.push({a:b,b:null,ra:r,n:[m[4*n]*s,m[4*n+1]*s,m[4*n+2]*s],d:Math.min(e[n],2),mu:.3,vs:slide(p),j:0,k:[0,0]})
  }
  for(let c=0;c<8;c++){                                     // a corner of the box in the domino
   const l=[0,1,2].map(n=>k.c[n]+(c>>n&1?1:-1)*k.e[n]),p=at(m,l),d=[p[0]-b.x[0],p[1]-b.x[1],p[2]-b.x[2]],q=[dt3(d,b.X),dt3(d,b.Y),dt3(d,b.Z)],e=q.map((v,n)=>b.s.half[n]-Math.abs(v));if(e.some(v=>v<=0))continue
   const n=e[0]<e[1]&&e[0]<e[2]?0:e[1]<e[2]?1:2,s=-Math.sign(q[n]);wake(b);C.push({a:b,b:null,ra:d,n:[b.X,b.Y,b.Z][n].map(v=>v*s),d:Math.min(e[n],2),mu:.3,vs:slide(l),j:0,k:[0,0]})
  }
 }
 return C
}
const NIL=[0,0,0]
function substep(h,f){
 let any=false;for(const b of blocks)if(b.awake){axes(b);b.v[2]-=G*h;any=true}
 if(!any&&!pushers.length)return
 const C=collect(f);if(!C.length&&!any)return
 for(const c of C){const n=c.n,t=Math.abs(n[2])<.8?[-n[1],n[0],0]:[1,0,0],u=P3.norm(cr(n,t)),w=cr(u,n);c.t=[u,w];c.m=1/(give(c.a,c.ra,n)+(c.b?give(c.b,c.rb,n):0)||1e9);c.mt=c.t.map(t=>1/(give(c.a,c.ra,t)+(c.b?give(c.b,c.rb,t):0)||1e9));c.push=Math.min(300,Math.max(0,c.d-.04)*.12/h)}
 const rel=(c,t)=>{const a=speed(c.a,c.ra),b=c.b?speed(c.b,c.rb):c.vs||NIL;return (a[0]-b[0])*t[0]+(a[1]-b[1])*t[1]+(a[2]-b[2])*t[2]}
 for(let it=0;it<8;it++)for(const c of C){
  const o=c.j;c.j=Math.max(0,o+(c.push-rel(c,c.n))*c.m);let d=c.j-o;if(d){shove(c.a,c.ra,c.n,d);if(c.b)shove(c.b,c.rb,c.n,-d)}
  for(const k of [0,1]){const t=c.t[k],p=c.k[k];c.k[k]=clamp(p-rel(c,t)*c.mt[k],-c.mu*c.j,c.mu*c.j);d=c.k[k]-p;if(d){shove(c.a,c.ra,t,d);if(c.b)shove(c.b,c.rb,t,-d)}}
 }
 for(const b of blocks){
  if(!b.awake)continue
  const k=1-1.5*h;for(let j=0;j<3;j++){b.w[j]*=k;b.v[j]*=1-.6*h;b.x[j]+=b.v[j]*h}
  const d=qmul([b.w[0],b.w[1],b.w[2],0],b.q);b.q=unit(b.q.map((v,j)=>v+d[j]*h/2))
  const slow=hyp(...b.v)<16&&hyp(...b.w)<1;b.rest=slow?b.rest+h:0;if(b.rest>.1){b.awake=false;b.v=[0,0,0];b.w=[0,0,0];axes(b)}
 }
}
const stepBlocks=dt=>{for(let s=1;s<=SUB;s++)substep(dt/SUB,s/SUB)}
const leanOf=b=>Math.acos(clamp(Math.abs(b.Z[2]),0,1))/D,standing=b=>leanOf(b)<14
/** Stand a block at a place; a: the way the run goes there (deg). */
function setBlock(b,x,y,z,a){b.x=[x,y,z+HZ];const t=(a-90)*D/2;b.q=[0,0,Math.sin(t),Math.cos(t)];b.v=[0,0,0];b.w=[0,0,0];b.awake=false;b.rest=0;axes(b)}
/** A finger's push at the top of a block, the way the run goes (s=1) or against it. */
function tipOver(b,s=1,w=5.5){
 wake(b);if(!b.awake)return;if(b.slot&&b.Y[0]*Math.cos(b.slot.a*D)+b.Y[1]*Math.sin(b.slot.a*D)<0)s=-s
 b.w=b.X.map(v=>-v*w*s);const r=[-b.Y[0]*s*HY,-b.Y[1]*s*HY,HZ];b.v=cr(b.w,r)}

// ---- the robot's claw round a domino, and where the leg can put it
set.height=40                                              // it stands a little taller than usual: its belly has to pass over nothing, but the claw needs the height
// Each jaw carries a short round rubber bar. A domino is held by its two narrow sides between the bars, 8 mm above its middle, so it hangs upright.
const TALL=40,GX=62,LX=62.01,BR=3.5,GZ=26,PIV=[C.PIV[0],0,-C.PIV[1]],R0=89,RL=55,RH=10,RR=93,UPS={[GX]:[96,76],[LX]:[96,76]}
const SHOE=70.6,BAR1=[GX,3.6+BR],bar2=g=>{const c=Math.cos(g*D),s=Math.sin(g*D),l=SHOE-PIV[0],h=-.4-BR;return [PIV[0]+l*c-h*s,PIV[2]+l*s+h*c]}      // the middles of the two bars in the shin's frame
/** Room between the bars with the claw at g, measured level, when the shin leans by T from upright. */
const gapOf=(g,T)=>{const b=bar2(g);return (b[0]-BAR1[0])*Math.sin(T*D)+(b[1]-BAR1[1])*Math.cos(T*D)-2*BR}
const gapFor=(w,T=12)=>{let a=5,b=70;for(let k=0;k<24;k++){const m=(a+b)/2;if(gapOf(m,T)<w)a=m;else b=m}return (a+b)/2}
const HOLD=gapFor(DW),OPEN=gapFor(DW+7.5),LOPEN=gapFor(DW+5.5,-20)
const gripAt=(x,g)=>{const b=bar2(g);return [(BAR1[0]+b[0])/2,0,(BAR1[1]+b[1])/2]}       // the middle of the grip, in the shin's frame
const HIPS=[0,1].map(i=>[SX[i]*C.HX,SY[i]*C.HY]),HOMES=legs.map((_,i)=>home(i)),LEAN=[0,1].map(i=>P3.leanFor(i,HOMES)),STQ=legs.map((_,i)=>place(i,[...HOMES[i],-TALL]))
const ik=(i,p,x,g)=>P3.reach(i,p,gripAt(x,g),g,-90,-146,-46)
const others=[0,1].map(i=>[2,3,1-i].flatMap(j=>boxes(j,STQ[j]))),legHit=(i,q)=>boxes(i,q).some(u=>others[i].some(v=>boxHit(u,v)))
const lowEnd=(i,q)=>lowest(i,q)+TALL
const polar=new Map()
/** Can leg i hold the claw at distance r, direction a and height z from its hip? x: where along the shin it grips. */
function can(i,r,a,z,x=GX,g=OPEN){
 const R=Math.round(r/3),A=Math.round(a/6),k=[i,R,A,z,x,Math.round(g)].join();if(Math.abs(a)>96)return false
 if(!polar.has(k)){const q=ik(i,[HIPS[i][0]+R*3*Math.cos(A*6*D),HIPS[i][1]+SY[i]*R*3*Math.sin(A*6*D),z-TALL],x,g);polar.set(k,!!q&&allowed(i,q)&&!legHit(i,q)&&lowEnd(i,q)>-.6)}
 return polar.get(k)
}
const baseAt=(pose,L)=>{const b=toWorld(pose,L);return mul(move(b[0],b[1],TALL),turnZ(pose[2]))}
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}
const hipPolar=(M,i,p)=>{const b=back(M,[p[0],p[1],0]),x=b[0]-HIPS[i][0],y=(b[1]-HIPS[i][1])*SY[i];return [hyp(x,y),Math.atan2(y,x)/D]}

/** The point above p to lift to: higher, and a little further out along the leg, which is the way a domino's width points, so it slides out between its neighbours. */
const over=(M,i,p,x=GX)=>{const [r,t]=hipPolar(M,i,p),[R,z]=UPS[x],q=at(M,[HIPS[i][0]+R*Math.cos(t*D),HIPS[i][1]+SY[i]*R*Math.sin(t*D),0]);return [q[0],q[1],z]}

// ---- the rack: a curved comb in front of the robot, four dominoes for each front claw, standing on an arc round that claw's hip
const RACKZ=5,RACKA=[-36,-24,-12,0],rack=[[null,null,null,null],[null,null,null,null]]
const rackSpot=(i,n)=>{const a=SY[i]*RACKA[n];return {p:[HIPS[i][0]+R0*Math.cos(a*D),HIPS[i][1]+R0*Math.sin(a*D),RACKZ-TALL],a}}
const rackFrame=(i,n)=>{const s=rackSpot(i,n);return mul(move(s.p[0],s.p[1],s.p[2]+HZ),turnZ(s.a))}
const load=i=>rack[i].filter(Boolean).length,loaded=()=>load(0)+load(1)

// ---- the rail: a slotted strip along the west side where the dominoes stand ready
const RAIL={x:-640,step:17.5},ROOM_={x:[-1000,1000],y:[-860,860]},CENTRE=[190,0]
const rail=[]                                               // one entry per slot: {x, y, b}
const slots=[]                                              // the run: {x, y, a, line, k, gap, rank}
const filled=j=>blocks.find(b=>b.where==='floor'&&b.slot===j&&standing(b))

// ---- where it can stand. Its feet, belly and rack are kept clear of every domino.
const print_=[]                                             // points round the outline of everything low on the robot, in its own frame
{const F=STQ.flatMap((q,i)=>boxes(i,q));for(const b of F)for(let k=0;k<27;k++){const p=b.c.map((v,j)=>v+((k%3)-1)*b.e[0]*b.u[0][j]+((k/3|0)%3-1)*b.e[1]*b.u[1][j]+((k/9|0)-1)*b.e[2]*b.u[2][j]);if(p[2]+TALL<40)print_.push([p[0],p[1]])}
 for(const i of [0,1])for(let a=-42;a<=6;a+=8)for(const r of [R0-12,R0+12])print_.push([HIPS[i][0]+r*Math.cos(a*D),HIPS[i][1]+SY[i]*r*Math.sin(a*D)])
 for(let t=-70;t<=70;t+=14)print_.push([t,77],[t,-77],[70,t],[-70,t])}
const FAR=Math.max(...print_.map(p=>hyp(p[0],p[1])))
/** What is in the way on the floor: a short bar for each domino. skip(b) leaves some out. */
function inTheWay(extra=[]){const o=extra.slice();for(const b of blocks)if(b.where==='floor'){const lying=!standing(b);o.push(lying?[b.x[0]-b.Z[0]*HZ,b.x[1]-b.Z[1]*HZ,b.x[0]+b.Z[0]*HZ,b.x[1]+b.Z[1]*HZ,b.s.hx,true]:[b.x[0]-b.X[0]*b.s.hx,b.x[1]-b.X[1]*b.s.hx,b.x[0]+b.X[0]*b.s.hx,b.x[1]+b.X[1]*b.s.hx,HY])}return o}
const slotBar=s=>{const h=s.wide?BROAD.hx:HX,c=Math.cos((s.a-90)*D)*h,n=Math.sin((s.a-90)*D)*h;return [s.x-c,s.y-n,s.x+c,s.y+n,HY]}
const given=()=>state.fork?[railBar(),slotBar(state.fork)]:[railBar()],railBar=()=>[RAIL.x,rail[0].y-10,RAIL.x,rail[rail.length-1].y+10,HX+1]
const HALFN=Math.ceil((FAR+34)/2.5),WIDE=2*HALFN+1,field=new Float32Array(WIDE*WIDE)       // how far each point round the robot is from its footprint
for(let a=0;a<WIDE;a++)for(let b=0;b<WIDE;b++){const x=(a-HALFN)*2.5,y=(b-HALFN)*2.5;let m=Math.max(Math.abs(x)-71,Math.abs(y)-77,0);if(m)m=hyp(Math.max(0,Math.abs(x)-71),Math.max(0,Math.abs(y)-77));for(const p of print_){const d=(p[0]-x)*(p[0]-x)+(p[1]-y)*(p[1]-y);if(d<m*m)m=Math.sqrt(d)}field[a*WIDE+b]=m}
function clearAt(x,y,a,way,m){
 if(x<ROOM_.x[0]+165||x>ROOM_.x[1]-165||y<ROOM_.y[0]+165||y>ROOM_.y[1]-165)return false
 const c=Math.cos(a*D),s=Math.sin(a*D),far=FAR+m+3
 for(const w of way){
  const dx=w[2]-w[0],dy=w[3]-w[1],mx=(w[0]+w[2])/2-x,my=(w[1]+w[3])/2-y,l=(Math.abs(dx)+Math.abs(dy))/2+far+w[4];if(mx>l||mx<-l||my>l||my<-l)continue
  const n=Math.max(2,Math.ceil(hyp(dx,dy)/9)),r=m+w[4]
  for(let k=0;k<=n;k++){const px=w[0]+dx*k/n-x,py=w[1]+dy*k/n-y,u=Math.round((c*px+s*py)/2.5)+HALFN,v=Math.round((c*py-s*px)/2.5)+HALFN;if(u>=0&&v>=0&&u<WIDE&&v<WIDE&&field[u*WIDE+v]<r)return false}
 }
 return true
}
const DISC=204,disc=(x,y,way)=>x>ROOM_.x[0]+DISC&&x<ROOM_.x[1]-DISC&&y>ROOM_.y[0]+DISC&&y<ROOM_.y[1]-DISC&&way.every(w=>{const dx=w[2]-w[0],dy=w[3]-w[1],t=clamp(((x-w[0])*dx+(y-w[1])*dy)/(dx*dx+dy*dy||1),0,1);return hyp(x-w[0]-dx*t,y-w[1]-dy*t)>DISC+w[4]})
/** The way out: straight in some direction, without turning, until there is room to turn freely. */
function wayOut(x,y,a,way,m=5){
 let best=null
 for(const t of [180,135,-135,90,-90,45,-45,0]){const c=Math.cos((a+t)*D),s=Math.sin((a+t)*D);for(let d=0;d<=600;d+=20){if(d&&!clearAt(x+c*d,y+s*d,a,way,m+Math.min(16,d*.25)))break;if(disc(x+c*d,y+s*d,way)){if(!best||d<best.d)best={d,p:[x+c*d,y+s*d]};break}}}
 return best
}
/** Distances over the free floor from a place where it can turn, for the robot as a disc: worked out once on a grid, then every path is read from it. */
function flood(A,way){
 const S=50,nx=Math.round((ROOM_.x[1]-ROOM_.x[0])/S),ny=Math.round((ROOM_.y[1]-ROOM_.y[0])/S),at_=(i,j)=>[ROOM_.x[0]+(i+.5)*S,ROOM_.y[0]+(j+.5)*S],memo=new Int8Array(nx*ny),ok=(i,j)=>{if(i<0||j<0||i>=nx||j>=ny)return false;const k=j*nx+i;if(!memo[k])memo[k]=disc(...at_(i,j),way)?1:2;return memo[k]===1}
 const near_=p=>{let m=150,b=null;for(let i=0;i<nx;i++)for(let j=0;j<ny;j++){const q=at_(i,j),d=hyp(q[0]-p[0],q[1]-p[1]);if(d<m&&ok(i,j)){m=d;b=j*nx+i}}return b}
 const cost=new Float32Array(nx*ny).fill(1e9),from=new Int32Array(nx*ny).fill(-1),s=near_(A),heap=[];if(s!==null){cost[s]=0;heap.push([0,s])}
 while(heap.length){
  let m=0;for(let k=1;k<heap.length;k++)if(heap[k][0]<heap[m][0])m=k;const [w0,c]=heap.splice(m,1)[0];if(w0>cost[c]+.01)continue;const i=c%nx,j=(c-i)/nx
  for(let u=-1;u<2;u++)for(let v=-1;v<2;v++){if(!u&&!v||!ok(i+u,j+v))continue;const e=(j+v)*nx+i+u,w=cost[c]+hyp(u,v)*S;if(w<cost[e]-.1){cost[e]=w;from[e]=c;heap.push([w,e])}}
 }
 return {A,cost,from,near_,cell:c=>at_(c%nx,Math.floor(c/nx))}
}
function route(map,B,way){
 const A=map.A,straight=(a,b)=>{const n=Math.ceil(hyp(b[0]-a[0],b[1]-a[1])/25);for(let k=1;k<n;k++)if(!disc(a[0]+(b[0]-a[0])*k/n,a[1]+(b[1]-a[1])*k/n,way))return false;return true}
 if(straight(A,B))return [A,B]
 const t=map.near_(B);if(t===null||map.cost[t]>1e8)return null
 const cells=[B];for(let c=t;c>=0;c=map.from[c])cells.push(map.cell(c));cells.push(A);cells.reverse()
 const out=[cells[0]];let k=0;while(k<cells.length-1){let n=cells.length-1;while(n>k+1&&!straight(cells[k],cells[n]))n--;out.push(cells[n]);k=n}return out
}
function wayTo(s,way,memo={}){
 const [x,y,a]=sim.pose,d=hyp(s.x-x,s.y-y),t=Math.abs(wrap(s.a-a))
 if(d<260&&t<100){const n=Math.ceil(d/12)+Math.ceil(t/8);let ok=true;for(let k=1;k<n&&ok;k++)ok=clearAt(x+(s.x-x)*k/n,y+(s.y-y)*k/n,a+wrap(s.a-a)*k/n,way,5+Math.min(18,Math.min(k,n-k)/n*(d+2*t)*.45));if(ok)return {pts:[],T:d/60+t/32}}
 if(memo.o===undefined){memo.o=wayOut(x,y,a,way,4)||wayOut(x,y,a,way,1)||wayOut(x,y,a,way.filter(w=>!w[5]),0)||wayOut(x,y,a,way.filter(w=>!w[5]),-7);if(memo.o)memo.map=flood(memo.o.p,way)}
 const o=memo.o,e=s.out||wayOut(s.x,s.y,s.a,way);if(!o||!e)return null;const r=route(memo.map,e.p,way);if(!r)return null
 const pts=[];let L=o.d+e.d;if(o.d>6)pts.push([...o.p,a]);for(let k=1;k<r.length;k++)L+=hyp(r[k][0]-r[k-1][0],r[k][1]-r[k-1][1])
 let run=0;const tot=L-o.d-e.d||1;for(let k=1;k<r.length;k++){const l=hyp(r[k][0]-r[k-1][0],r[k][1]-r[k-1][1]),n=Math.ceil(l/120);for(let u=1;u<=n;u++)pts.push([r[k-1][0]+(r[k][0]-r[k-1][0])*u/n,r[k-1][1]+(r[k][1]-r[k-1][1])*u/n,a+wrap(s.a-a)*Math.min(1,(run+l*u/n)/tot)]);run+=l}
 if(e.d>6)pts.push([...e.p,s.a]);return {pts,T:L/62+t/40+1}
}
const YAWS=[91,89,87,84,81,78,75,72,69,66,63,60,57,54,48,40,30,20]
/** Standing places from which claw i can take or set a domino at p whose width points along `dir` (deg). */
function* standsFor(p,dir,arms,x=GX,r=R0){
 for(const i of arms)for(const s of [0,180])for(const w of YAWS){
  const u=dir+s,h=u-SY[i]*w,hip=[p[0]-r*Math.cos(u*D),p[1]-r*Math.sin(u*D)],o=toWorld([0,0,h],[HIPS[i][0]+LEAN[i][0],HIPS[i][1]+LEAN[i][1]]);yield {i,w,x:hip[0]-o[0],y:hip[1]-o[1],a:h}
 }
}
const worked=new Map(),LEVEL=baseAt([0,0,0],[0,0])
/** Can leg i bring the claw down there and up again, with a little to spare either way? */
function works(i,r,w,z,x){
 const Z=Math.round(z*2)/2,k=[i,r,w,Z,x].join();if(!worked.has(k)){let ok=true;const g=x===LX?LOPEN:OPEN;for(const [dr,dw] of [[0,0],[-2,-1],[2,1],[2,-1],[-2,1]]){const t=(w+dw)*D,p=[HIPS[i][0]+(r+dr)*Math.cos(t),HIPS[i][1]+SY[i]*(r+dr)*Math.sin(t),Z];if(!sweep(LEVEL,i,over(LEVEL,i,p,x),p,x,g)){ok=false;break}}worked.set(k,ok)}
 return worked.get(k)
}
/** The best place to stand for a job {p, dir, arms, z}, or null. way: what is in the way; quick: only ask whether there is one. */
function choose(job,way,quick){
 const list=[],memo={}
 for(const alt of job.alts||[job])for(const s of standsFor(alt.p,alt.dir,job.arms,job.x,alt.r)){
  s.alt=alt;if(!works(s.i,alt.r||R0,s.w,job.z,job.x||GX)||!clearAt(s.x,s.y,s.a,way,job.m||6))continue
  if(job.ban&&job.ban.some(b=>b.i===s.i&&hyp(b.x-s.x,b.y-s.y)<4&&Math.abs(wrap(b.a-s.a))<3))continue
  s.c=hyp(s.x-sim.pose[0],s.y-sim.pose[1])/62+Math.abs(wrap(s.a-sim.pose[2]))/36+(job.cost?job.cost(s):0);list.push(s)
 }
 list.sort((a,b)=>a.c-b.c);let lost=0
 for(const s of list){s.out=wayOut(s.x,s.y,s.a,way,job.m?Math.max(2,job.m-1):5);if(!s.out)continue;if(quick){if(quick.map&&((quick.fits&&!quick.fits(s))||!route(quick.map,s.out.p,way)))continue;return s}s.way=wayTo(s,way,memo);if(s.way&&(!job.fits||job.fits(s)))return s;if(memo.o===null&&++lost>40)return null}
 return null
}

// ---- the order of work, found backwards: imagine the whole run standing and ask which dominoes could still be reached then. Those come last.
function* planRun(){
 const all=slots.map(slotBar),bars=new Map(slots.map((s,k)=>[s,all[k]])),left=new Set(slots),fixed_=given(),ask=asker(),reach=s=>ask(s,[...left].map(o=>bars.get(o)).concat(fixed_,left.has(s)?[]:[bars.get(s)]),left.size)
 const open=new Set();let n=0;for(const s of slots){s.gap=false;if(reach(s))open.add(s);if(n++%4===0)yield}
 // safety gaps: two empty places in a row, about every twelve, where the claw can still get in at the end
 const gaps=[]
 for(const line of new Set(slots.map(s=>s.line))){const L=slots.filter(s=>s.line===line);for(let c=line?8:7;c<L.length-4;c+=12){let b=null;for(const d of [0,1,-1,2,-2,3,-3,4,-4,5,-5]){const t=[c+d,c+d+1].map(k=>L[k]);if(t.every(s=>s&&s.k>1&&open.has(s))){b=t;break}}if(b){for(const s of b){s.gap=true;gaps.push(s);left.delete(s)}}}}
 const order=[];let last=null,hard=0
 while(left.size){
  let s=null;const try_=o=>o&&left.has(o)&&(yes=>{if(yes)s=o;return yes})(reach(o))
  if(last){const L=slots.filter(o=>o.line===last.line);for(const d of [1,-1,2,-2,3,-3,4,-4])if(try_(L.find(o=>o.k===last.k+d)))break}
  if(!s)for(const o of left){if(try_(o))break;yield}
  if(!s){hard++;s=[...left][0]}
  left.delete(s);order.push(s);last=s;yield
 }
 order.reverse();order.push(...gaps);order.forEach((s,k)=>{s.rank=k});state.hard=hard;state.open=open.size;state.order=order
}
/** Asks properly whether a domino could be set on s with these bars standing: feet, arm, and a way there from the rail. The map of the free floor is kept until the bars change. */
function asker(){
 let key=null,map=null
 return (s,bars,n)=>{if(key!==n||!map){key=n;map=flood([RAIL.x+260,(rail[0].y+rail[rail.length-1].y)/2],bars)}
  const job={p:[s.x,s.y],dir:s.a-90,arms:[0,1],z:GZ+.5,x:GX,first:(M,i)=>rackAt(M,i,0)},from=[0,1].map(i=>place(i,[HOMES[i][0]-LEAN[i][0],HOMES[i][1]-LEAN[i][1],-TALL]))
  return choose(job,bars,{map,fits:o=>tryArm(baseAt([o.x,o.y,o.a],LEAN[o.i]),o.i,from[o.i],job,o.alt,-.3).ok})}
}
/** The same again for a run that is half done: an order for the empty places, and, where the robot has locked itself out, which standing dominoes to take away first. */
function* replan(){
 const bars=new Map(slots.map(s=>[s,slotBar(s)])),E=new Set(slots.filter(s=>!filled(s))),left=new Set(slots),out=[],take=[],ask=asker(),near_=s=>[...left].filter(o=>o!==s&&gap(o,s)<27).length,reach=s=>!(s.blocked&&near_(s)>1)&&ask(s,[...left].map(o=>bars.get(o)).concat(given()),left.size),gap=(a,b)=>hyp(a.x-b.x,a.y-b.y)
 for(;;){
  const todo=[...E].filter(s=>left.has(s));if(!todo.length)break
  const last=out[out.length-1];todo.sort((a,b)=>(b.gap-a.gap)||(last?gap(a,last)-gap(b,last):b.rank-a.rank));let s=null
  for(const o of todo){if(reach(o)){s=o;break}yield}
  if(!s)for(const c of [...left].filter(o=>!E.has(o)).sort((a,b)=>Math.min(...todo.map(t=>gap(a,t)))-Math.min(...todo.map(t=>gap(b,t)))).slice(0,16)){if(reach(c)){s=c;E.add(c);take.push(c);break}yield}
  if(!s){s=todo[0];state.hard++}
  left.delete(s);out.push(s);yield
 }
 out.reverse();state.order=out.concat(slots.filter(s=>!E.has(s)));state.order.forEach((s,k)=>{s.rank=k});state.take=take.length>16?[]:take
}

// ---- the state of the job, and the robot's routines
const state={busy:false,name:'Heart',text:'a heart',time:0,what:'Waiting',stage:-1,laid:0,redone:0,accidents:0,slips:0,adjusted:0,trips:0,ready:false,order:[],hard:0,morning:false,ran:null,help:false,log:[],aim:null,said:'',forced:0,skipped:0}
const say=t=>{if(state.said!==t){state.said=t;const e=$('#task');if(e)e.textContent=t}}
const phase=n=>{if(state.stage===n)return;state.stage=n;document.querySelectorAll('#steps li').forEach((e,k)=>{e.className=k===n?'now':''})}
const ERR=.7,TURN=1.2,SLIP=.02,OFF=.035                     // spread of a placement (mm, deg); how often a domino slips out early, or is set down well off its mark. Assumptions.
const settled=()=>blocks.every(b=>!b.awake)
const fallen=()=>blocks.filter(b=>b.where==='floor'&&!standing(b))
const gapsLeft=()=>slots.filter(s=>!filled(s))
const slowly=(n,m)=>Math.min(1,.4+Math.min(n,m)*.3)
function* along(i,list,v=110,ang=230){let n=0;for(const q of list){const a=sim.arm.q.slice(),e=slowly(n,list.length-1-n),T=Math.max(6/v/e,...a.map((x,k)=>Math.abs(q[k]-x)/ang));for(let t=0;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,q,t/T)};yield}sim.arm={...sim.arm,q:q.slice()};n++}}
/** Arm poses that take the grip from a to b (room), in a line as seen from the hip. */
function sweep(M,i,a,b,x,g){
 const A=hipPolar(M,i,a),B=hipPolar(M,i,b)
 if(Math.min(A[0],B[0])<72&&Math.abs(a[2]-b[2])>24){       // close to the hip the leg has to come in along a bend: down first, then inwards
  const low=a[2]<b[2]?A:B,z0=Math.min(a[2],b[2]),h=at(M,[...HIPS[i],0]),e=a[2]<b[2]?a:b,u=[(e[0]-h[0])/low[0],(e[1]-h[1])/low[0]],V=[[82,34],[low[0]+8,z0+11]].map(([r,z])=>[h[0]+u[0]*r,h[1]+u[1]*r,z]);if(a[2]<b[2])V.reverse()
  const o=[];let p=a;for(const q of [...V,b]){const l=sweep(M,i,p,q,x,g);if(!l)return null;o.push(...l);p=q}return o
 }
 if(Math.min(A[0],B[0])>=72&&Math.abs(a[2]-b[2])>30&&Math.min(a[2],b[2])<40){   // straight up over a standing domino, and only then outwards
  const up=a[2]<b[2],low=up?A:B,h=at(M,[...HIPS[i],0]),e=up?a:b,r=Math.max(low[0],80),v=[h[0]+(e[0]-h[0])/low[0]*r,h[1]+(e[1]-h[1])/low[0]*r,Math.max(41,Math.min(a[2],b[2])+15)],o=[];let p=a
  for(const q of [v,b]){const l=sweep(M,i,p,q,x,g);if(!l)return null;o.push(...l);p=q}return o
 }
 const n=Math.max(1,Math.ceil(Math.max(Math.abs(A[0]-B[0]),Math.abs(A[1]-B[1])*1.4,Math.abs(a[2]-b[2]))/6)),out=[]
 for(let k=1;k<=n;k++){const u=k/n,r=A[0]+(B[0]-A[0])*u,t=A[1]+(B[1]-A[1])*u,q=ik(i,[HIPS[i][0]+r*Math.cos(t*D),HIPS[i][1]+SY[i]*r*Math.sin(t*D),a[2]+(b[2]-a[2])*u-M[14]],x,g);if(!q||legHit(i,q))return null;out.push(q)}
 return out
}
const JAWS=[{f:2,c:[53,0,-3.2],e:[17,13,6.8]},{f:3,c:[52,0,9.3],e:[14.5,13,3.7]},{f:2,c:[GX,0,3.6+BR],e:[1,6,BR-.2]},{f:3,c:[SHOE,0,5.6-BR],e:[1,6,BR-.2]}]
/** Would the open claw, in this pose, touch a standing domino? */
let rough=false                                              // among fallen dominoes it may push other fallen ones aside, never a standing one
function jawsHit(M,i,q,skip,grow=1){
 const f=frames(i,q)
 for(const j of JAWS){const m=mul(M,f[j.f]);for(const b of blocks){
  if(b===skip||b.where!=='floor'||(rough&&!standing(b)))continue;const d=hyp(b.x[0]-m[12]-m[0]*53,b.x[1]-m[13]-m[1]*53);if(d>60)continue
  for(const l of b.s.spots){const r=arm3(b,l),p=back(m,[b.x[0]+r[0],b.x[1]+r[1],b.x[2]+r[2]]);if(p.every((v,k)=>Math.abs(v-j.c[k])<j.e[k]+grow))return true}
  for(const x of [-1,0,1])for(const y of [-1,0,1])for(const z of [-1,1]){const p=at(m,[j.c[0]+x*j.e[0],j.c[1]+y*j.e[1],j.c[2]+z*j.e[2]]),r=[p[0]-b.x[0],p[1]-b.x[1],p[2]-b.x[2]];if(Math.abs(dt3(r,b.X))<b.s.hx+grow&&Math.abs(dt3(r,b.Y))<HY+grow&&Math.abs(dt3(r,b.Z))<HZ+grow)return true}
 }}
 return false
}
/** From the foot on the floor to the claw held high: up first, then round, closed, and only then open. Null if a domino is in the way. */
function rise(M,i,from,hi){
 const ok=(a,b)=>{const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/2.5)||1;for(let k=1;k<=n;k++){const v=mix(a,b,k/n);if(!allowed(i,v)||legHit(i,v)||jawsHit(M,i,v,null,1.5))return false}return true}
 for(const y of [from[0],from[0]+15,from[0]-15,from[0]+30,hi[0],from[0]-30]){const b=[y,hi[1],hi[2],26],c=[hi[0],hi[1],hi[2],26];if(!ok(b,c)||!ok(c,hi))continue;if(ok(from,b))return [b,c,hi]
  const st=[[56,16],[63,27],[73,38],[83,52]].map(([r,z])=>ik(i,[HIPS[i][0]+r*Math.cos(y*D),HIPS[i][1]+SY[i]*r*Math.sin(y*D),z-TALL],GX,26)).filter(Boolean),l=[from,...st,b];if(st.length>2&&l.every((q,k)=>!k||ok(l[k-1],q)))return [...st,b,c,hi]}     // or steeper: up as close to the hip as the leg can
 return null
}
const gripNow=x=>{const i=sim.arm.leg,q=sim.arm.q;return at(mul(P3.robotBase(),frames(i,q)[2]),gripAt(x,q[3]))}
const shut=(w=DW)=>gapFor(w,P3.pitch(sim.arm.q)+90)
function* claw(g,x,rate=70){const a=sim.arm.q.slice(),i=sim.arm.leg,p=gripNow(x),T=Math.abs(g-a[3])/rate;for(let t=0;t<=T;t+=TICK){const v=T?a[3]+(g-a[3])*t/T:g,q=ik(i,back(P3.robotBase(),p),x,v)||[a[0],a[1],a[2],v];sim.arm={...sim.arm,q};yield}const q=ik(i,back(P3.robotBase(),p),x,g);if(q)sim.arm={...sim.arm,q}}
/** The claw has closed on a domino: from now on it goes where the claw goes. */
function hold(b,i){
 const f=mul(P3.robotBase(),frames(i,sim.arm.q)[2]),y=[f[4],f[5]],s=Math.sign(y[0]*b.Y[0]+y[1]*b.Y[1])||1,p=gripNow(GX),o=(b.x[0]-p[0])*f[4]+(b.x[1]-p[1])*f[5],z=p[2]-b.x[2];b.where='claw';b.byEnd=false;b.awake=false;b.v=[0,0,0];b.w=[0,0,0]
 b.follow=()=>{
  if(!sim.arm)return;const w=mul(P3.robotBase(),frames(i,sim.arm.q)[2]),g=gripNow(GX),Y=P3.norm([w[4]*s,w[5]*s,0]),X=[Y[1],-Y[0],0],Z=[0,0,1]
  b.x=[g[0]-Z[0]*z+w[4]*o,g[1]-Z[1]*z+w[5]*o,g[2]-z];b.q=physics.fromMatrix([...X,0,...Y,0,...Z,0,0,0,0,1]);axes(b)
 }
}
/** Held near one end, a domino swings down until it hangs upright. */
function hang(b,i){
 const p0=gripNow(LX),e=dt3([p0[0]-b.x[0],p0[1]-b.x[1],p0[2]-b.x[2]],b.Z),s=e>0?1:-1,u=b.Z.map(v=>v*s),X=b.X.slice(),l=Math.abs(e);let th=Math.acos(clamp(u[2],-1,1)),v=0;const h=hyp(u[0],u[1])||1,d=[u[0]/h,u[1]/h];b.where='claw';b.byEnd=true;b.awake=false
 b.follow=dt=>{
  if(!sim.arm)return;const p=gripNow(LX);v+=(-G*l/(l*l+(DH*DH+DT*DT)/12)*Math.sin(th)-14*v)*dt;th+=v*dt
  let n=0;while(p[2]-(l+HZ)*Math.cos(th)-HY*Math.abs(Math.sin(th))<0&&th<1.6&&n++<90){th+=.02;v=0}
  const Z=[d[0]*Math.sin(th),d[1]*Math.sin(th),Math.cos(th)],w=P3.norm([X[0]-Z[0]*dt3(X,Z),X[1]-Z[1]*dt3(X,Z),X[2]-Z[2]*dt3(X,Z)]),Y=cr(Z,w);b.x=p.map((c,k)=>c-Z[k]*l);b.q=physics.fromMatrix([...w,0,...Y,0,...Z,0,0,0,0,1]);b.swing=Math.abs(th);axes(b)
 }
}
/** Leans onto three feet with all four still down, so that no foot slides, and only then takes one up. */
function* free(i,s){
 sim.order=[0,0,0];while(!P3.still())yield
 let L=P3.leanFor(i,sim.feet.map(f=>toBody(sim.pose,f)));if(s){const w=toBody(sim.pose,toWorld([s.x,s.y,s.a],LEAN[i])),d=[w[0]-L[0],w[1]-L[1]],k=Math.min(1,8/(hyp(...d)||1));L=[L[0]+d[0]*k,L[1]+d[1]*k]}      // the last few millimetres of the walk are made up by leaning
 yield* P3.lean(L);yield* P3.wait(.1);sim.arm={leg:i,q:sim.q[i].slice(),from:sim.q[i].slice()}}
function* foldBack(){
 if(!sim.arm)return;const i=sim.arm.leg,M=P3.robotBase(),q=sim.arm.q,from=sim.arm.from
 const x0=GX,p=gripNow(x0);if(p[2]<56){const up=sweep(M,i,p,over(M,i,p,x0),x0,q[3]);if(up)yield* along(i,up,110)}
 const w=rise(M,i,from,sim.arm.q);if(w)yield* along(i,[...w.slice(0,-1).reverse(),from],400,200)
 else{const y=(yaw=>[yaw,sim.arm.q[1],sim.arm.q[2],sim.arm.q[3]]),v=[80,60,30,5,-10].find(a=>rise(M,i,from,y(a)));if(v!==undefined){const w=rise(M,i,from,y(v));yield* along(i,[y(v)],400,190);yield* along(i,[...w.slice(0,-1).reverse(),from],400,200)}else{state.forced++;yield* P3.armVia([from[0],31,93,24],170);yield* P3.arm(from,170)}}
 sim.arm=null;yield* P3.lean(null)
}
function* go(plan_){for(const p of plan_.way.pts){let n=0;while(!P3.drive(p,66,22,30)&&n++<240*20)yield}yield* settle([plan_.x,plan_.y,plan_.a])}
/** The last stretch: slower and slower, so that it stops within about a millimetre of where it wants to stand. */
function* settle(to){
 for(let n=0;n<240*25;n++){const e=toBody(sim.pose,to),d=hyp(e[0],e[1]),a=P3.wrap(to[2]-sim.pose[2]);if(d<.7&&Math.abs(a)<.5)break;const v=Math.min(65,d*1.9+1)/(d||1);sim.order=P3.rein([e[0]*v,e[1]*v,clamp(a*1.9,-32,32)]);yield}
 sim.order=[0,0,0];while(!P3.still())yield
}
const rackAt=(M,i,n)=>{const s=rackSpot(i,n);return at(M,[s.p[0],s.p[1],s.p[2]+GZ])}
/** Walk to a place, lift a front leg and hold the open claw high over p. Returns the leg, or null if it did not work out. */
function* reachOver(job){
 const from=[0,1].map(i=>place(i,[HOMES[i][0]-LEAN[i][0],HOMES[i][1]-LEAN[i][1],-TALL]))
 job.fits=s=>{rough=job.m===3;return tryArm(baseAt([s.x,s.y,s.a],LEAN[s.i]),s.i,from[s.i],job,s.alt,-.3).ok}
 for(let n=0;n<3;n++){
  const way=inTheWay(job.own?[railBar(),job.own]:[railBar()]),s=choose(job,way)||(job.m===3?choose(job,way.filter(w=>!w[5]||hyp((w[0]+w[2])/2-job.p[0],(w[1]+w[3])/2-job.p[1])<45)):null);rough=job.m===3;if(!s)return null
  job.p=s.alt.p;job.dir=s.alt.dir;state.aim=job.p;state.what='Walking';yield* go(s);yield* free(s.i,s);yield* P3.wait(.08)
  const M=P3.robotBase(),t=tryArm(M,s.i,sim.arm.q,job,job,-1-n*.7);if(t.ok){yield* along(s.i,t.w,400,210);return {...s,M,x:t.x,g:t.g}}
  state.log.push(t.why);job.ban=(job.ban||[]).concat(s);sim.arm=null;yield* P3.lean(null)
 }
 return null
}
/** With the body at M: can leg i get up, over, and down on the job without touching what stands there? Asked before it walks, and again once it is there. */
function tryArm(M,i,from,job,alt,slack){
 const x=job.x||GX,g=job.x===LX?LOPEN:OPEN,p=alt.p,first=job.first?job.first(M,i):p,h=at(M,[...HIPS[i],0]),skew=Math.abs(wrap(2*(Math.atan2(p[1]-h[1],p[0]-h[0])/D-alt.dir)))/2,no=why=>({ok:false,why});if(skew>=8)return no('skew '+skew.toFixed(0))
 const down=sweep(M,i,over(M,i,p,x),[p[0],p[1],job.z],x,g);if(!down)return no('no down');if(jawsHit(M,i,down[down.length-1],job.b,slack))return no('jaws')
 const q=ik(i,back(M,over(M,i,first,x)),x,g),w=q&&rise(M,i,from,q);return w?{ok:true,w,x,g}:no('no rise')
}
/** Up from the floor or the rail and into the rack. */
function* fetch(b,only){
 const lying=b.where==='floor',arms=only||[0,1].filter(i=>load(i)<4);let job
 if(lying){const e=freeEnds(b);if(!e.length)return false;const dir=Math.atan2(b.X[1],b.X[0])/D;job={b,arms,z:Math.max(...e.map(o=>o.p[2])),x:LX,m:3,alts:e.flatMap(o=>[0,-7,7].flatMap(t=>[RL,RL-3,RL+3].map(r=>({p:o.p,dir:dir+t,r}))))};job.p=e[0].p;job.dir=dir}
 else job={b,p:[b.x[0],b.x[1]],dir:0,arms,z:GZ+RH+.6,r:RR,m:1,cost:s=>load(s.i)*4}
 state.aim=job.p;const s=yield* reachOver(job);if(!s)return false
 const {i,M,x,g}=s,p=job.p,n=rack[i].findIndex(v=>!v),hi=over(M,i,p,x);state.what=lying?'Picking up a fallen domino':'Taking a domino from the rail'
 yield* along(i,sweep(M,i,hi,[p[0]+gauss(.4),p[1]+gauss(.4),job.z],x,g)||[],110);yield* claw(shut(),x)
 const h=sim.arm.q[3];if(lying)hang(b,i);else{hold(b,i);const e=rail.find(r=>r.b===b);if(e)e.b=null}
 yield* along(i,sweep(M,i,gripNow(x),hi,x,h)||[],lying?70:110);if(lying)for(let k=0;k<400&&b.swing>.03;k++)yield
 const drop=lying?HZ-dt3([gripNow(x)[0]-b.x[0],gripNow(x)[1]-b.x[1],gripNow(x)[2]-b.x[2]],b.Z)*Math.sign(b.Z[2]):0,t=rackAt(M,i,n),z=lying?RACKZ+DH-drop+.5:t[2]+.5,top=over(M,i,t,x)
 state.what='Into the rack';yield* along(i,sweep(M,i,hi,top,x,h)||[],200);yield* along(i,sweep(M,i,top,[t[0],t[1],z],x,h)||[],110)
 b.where='rack';rack[i][n]=b;b.follow=null;b.slot=null;yield* claw(g,x);yield* along(i,sweep(M,i,gripNow(x),top,x,g)||[],130);yield* foldBack();return true
}
/** A domino lying on its narrow side cannot be taken by its width: a jaw tips it onto its face first. */
const onEdge=b=>Math.abs(b.X[2])>.8&&Math.abs(b.Z[2])<.4
function* flop(b){
 const flat=!onEdge(b),t0=Math.atan2(b.Y[1],b.Y[0])/D,p0=[b.x[0],b.x[1]],job={b:flat?b:null,p:p0,dir:t0,arms:[0,1],z:flat?Math.max(9,b.x[2]+4):13.5,x:LX,m:3,alts:(flat?[0,30,60,90,120,150]:[0,-8,8]).map(t=>({p:p0,dir:t0+t,r:66}))};state.aim=job.p;const s=yield* reachOver(job);if(!s)return false
 const {i,M,g}=s,p=[...job.p,job.z],h=at(M,[...HIPS[i],0]),l=hyp(p[0]-h[0],p[1]-h[1]),u=[(p[0]-h[0])/l,(p[1]-h[1])/l],e=[p[0]+u[0]*17,p[1]+u[1]*17,15];state.what=flat?'Pulling a heap apart':'Tipping it onto its face'
 yield* along(i,sweep(M,i,over(M,i,p,LX),p,LX,g)||[],110);yield* along(i,sweep(M,i,p,e,LX,g)||[],70);yield* P3.wait(.15);yield* along(i,sweep(M,i,e,over(M,i,e,LX),LX,g)||[],80);yield* foldBack();return true
}
/** The end of a fallen domino that a claw can close on without taking a second one with it. */
function freeEnds(b){
 const out=[];if(Math.abs(b.Z[2])>.75)return out
 for(const s of [-1,1]){
  const e=[0,1,2].map(k=>b.x[k]+b.Z[k]*s*(HZ-5));let ok=e[2]>b.x[2]-3||Math.abs(b.Z[2])<.2
  for(const o of blocks){if(o===b||o.where!=='floor')continue;const up=standing(o),U=HX+(up?9:4),V=up?12:7;for(const l of o.s.spots.concat([[0,0,0],[0,0,9],[0,0,-9]])){const r=arm3(o,l),d=[o.x[0]+r[0]-e[0],o.x[1]+r[1]-e[1]],u=d[0]*b.X[0]+d[1]*b.X[1],v=hyp(d[0]-u*b.X[0],d[1]-u*b.X[1]);if(Math.abs(u)<U&&v<V){ok=false;break}}if(!ok)break}
  if(ok)out.push({p:[e[0],e[1],Math.max(6,e[2])],s})
 }
 return out
}
/** From the rack to its place in the run. */
function* lay(s){
 const arms=[0,1].filter(i=>load(i)),near_=i=>{let n=-1,m=1e9;rack[i].forEach((b,k)=>{if(b&&Math.abs(b.hue-s.rank)<m){m=Math.abs(b.hue-s.rank);n=k}});return n}
 const job={p:[s.x,s.y],dir:s.a-90,arms,own:s.rail?null:slotBar(s),r:s.rail?RR:R0,z:GZ+(s.rail?RH:0)+.5,m:s.rail?1:6,first:(M,i)=>rackAt(M,i,near_(i)),cost:i=>Math.abs((rack[i.i][near_(i.i)]?.hue??0)-s.rank)*.1};state.aim=job.p
 const r=yield* reachOver(job);if(!r)return false
 const {i,M,g}=r,n=near_(i),b=rack[i][n],t=rackAt(M,i,n),top=over(M,i,t),hi=over(M,i,[s.x,s.y,0]);b.let=false;state.what='Taking a domino from its rack'
 yield* along(i,sweep(M,i,top,t,GX,g)||[],130);yield* claw(shut(),GX);rack[i][n]=null;hold(b,i);const h=sim.arm.q[3];yield* along(i,sweep(M,i,t,top,GX,h)||[],130)
 state.what='Carrying it over';yield* along(i,sweep(M,i,top,hi,GX,h)||[],210);state.what=s.rail?'Back into the rail':s.gap?'Closing a safety gap':'Setting it down'
 const c=Math.cos(s.a*D),q=Math.sin(s.a*D),luck=rnd(),off=s.rail?gauss(.3):luck<OFF?between(3.5,7)*(rnd()<.5?-1:1):gauss(ERR),side=gauss(ERR),slip=!s.rail&&rnd()<SLIP,z=GZ+(s.rail?RH+.6:slip?between(5,9):.4),to=[s.x+c*off-q*side,s.y+q*off+c*side,z]
 yield* along(i,sweep(M,i,hi,to,GX,h)||[],80);s.blocked=false;yield* claw(shut(DW+.25),GX,40);b.where='floor';b.follow=null;b.slot=s;if(s.rail){b.where='rail';b.slot=null;s.rail.b=b;setBlock(b,s.x,s.y,RH+.6,90)}b.v=[0,0,0];b.w=slip?b.X.map(v=>v*between(1.5,4)*(rnd()<.5?-1:1)):[0,0,gauss(TURN)*.02];b.awake=!s.rail;b.rest=0;state.laid++;if(slip)state.slips++
 yield* claw(g,GX);yield* along(i,sweep(M,i,gripNow(GX),over(M,i,gripNow(GX)),GX,g)||[],110);yield* foldBack();return true
}
/** Puts one from the rack back into the rail, to have room for fallen ones. */
function* unload(){
 for(const r of rail.filter(r=>!r.b).sort((a,b)=>hyp(a.x-sim.pose[0],a.y-sim.pose[1])-hyp(b.x-sim.pose[0],b.y-sim.pose[1])).slice(0,4)){
  const was=state.laid;if(yield* lay({x:r.x,y:r.y,a:90,rail:r,rank:0})){state.laid=was;return true}yield
 }
 return false
}
/** How far a standing domino is from its mark: along and across the run (mm), and turned (deg). */
const miss=b=>{const s=b.slot,c=Math.cos(s.a*D),n=Math.sin(s.a*D),x=b.x[0]-s.x,y=b.x[1]-s.y,t=Math.atan2(b.Y[1],b.Y[0])/D-s.a;return [c*x+n*y,-n*x+c*y,wrap(2*t)/2]}
const poor=()=>blocks.find(b=>b.where==='floor'&&standing(b)&&!b.wide&&!b.let&&(!b.slot||Math.abs(miss(b)[0])>2.8||Math.abs(miss(b)[1])>4||Math.abs(miss(b)[2])>12))
/** Puts back a domino that stands off its mark: into the rack, then laid again. */
function* takeBack(b){
 const job={b,p:[b.x[0],b.x[1]],dir:Math.atan2(b.X[1],b.X[0])/D,arms:[0,1].filter(i=>load(i)<4),z:GZ+.5};state.aim=job.p;const s=yield* reachOver(job);if(!s)return false
 const {i,M,g}=s,p=job.p,hi=over(M,i,p),n=rack[i].findIndex(v=>!v),t=rackAt(M,i,n),top=over(M,i,t);state.what='Taking it back';yield* along(i,sweep(M,i,hi,[p[0],p[1],GZ+.5],GX,g)||[],80);yield* claw(shut(),GX);hold(b,i);const h=sim.arm.q[3]
 yield* along(i,sweep(M,i,gripNow(GX),hi,GX,h)||[],90);yield* along(i,sweep(M,i,hi,top,GX,h)||[],200);yield* along(i,sweep(M,i,top,[t[0],t[1],t[2]+.5],GX,h)||[],110);b.where='rack';b.follow=null;b.slot=null;rack[i][n]=b;yield* claw(g,GX);yield* along(i,sweep(M,i,gripNow(GX),top,GX,g)||[],130);yield* foldBack();return true
}
function* build(){
 state.busy=true;while(!state.ready){planner_=planner_||planRun();if(planner_.next().done)state.ready=true;yield}
 let tries=0;const stuck=new Map()
 for(;;){
  let n=0;while(!settled()&&n++<240*8)yield
  const all=fallen(),down=all.filter(b=>!b.wide);if(all.length&&!down.length){state.help=true;state.what='Asking for a hand';phase(4);say('The wide block at the fork has fallen, and it is too wide for the claw. It asks you to stand it up: press Give it a hand.');while(state.help)yield;continue}if(down.length&&!state.wasDown&&!down.some(b=>b.slot)){phase(4);say('Some were left lying about. It picks them up first, each by one end, so that it hangs upright.')}else if(down.length&&!state.wasDown){state.accidents++;say(down.length===1?'One fell over. It picks it up by one end, so that it hangs upright.':'Something set it off: '+down.length+' fell before a gap stopped the rest. It picks them up and starts that part again.')}state.wasDown=down.length;if(!down.length)state.clears=0;if(down.some(b=>b.slot))state.dirty=true
  if(state.dirty&&!down.length&&!(loaded()&&poor())){state.what='Planning again';state.dirty=false;yield* replan()}
  const bad=poor(),empty=state.order.filter(s=>!filled(s));if(!empty.length&&!down.length&&!bad)break
  if(loaded()>=8)state.out=true;else if(!loaded())state.out=false
  let ok=false
  if(down.length&&!state.out){phase(4);const c=down.filter(b=>(stuck.get(b)||0)<3).sort((a,b)=>far_(a)-far_(b));for(const b of c){const push=onEdge(b)||!freeEnds(b).length;ok=yield* (push?flop:fetch)(b);if(ok){if(push)stuck.set(b,(stuck.get(b)||0)+.7);else state.redone++;break}stuck.set(b,(stuck.get(b)||0)+1);yield}
   if(!ok&&loaded()<8&&state.clears<4){                     // something stands in the way of the fallen ones: it takes that away first
    const d=b=>Math.min(...down.map(o=>hyp(o.x[0]-b.x[0],o.x[1]-b.x[1]))),w=blocks.filter(b=>b.where==='floor'&&b.slot&&!b.wide&&standing(b)&&d(b)<150).sort((a,b)=>d(a)-d(b)).slice(0,7);if(bad&&!w.includes(bad))w.unshift(bad)
    for(const b of w){ok=yield* takeBack(b);if(ok){state.cleared++;state.clears++;stuck.clear();break}yield}
   }
   if(!ok&&loaded()&&!c.length)ok=false}
  else if(bad&&loaded()<8&&(stuck.get(bad)||0)<3){phase(3);say('That one stands off its mark. It takes it back and sets it again.');ok=yield* takeBack(bad);if(ok){state.adjusted++;state.dirty=true}stuck.set(bad,(stuck.get(bad)||0)+1);if(!ok&&bad.slot&&stuck.get(bad)>1&&Math.abs(miss(bad)[0])<8&&Math.abs(miss(bad)[1])<8){bad.let=true;ok=true;say('That one is a few millimetres off, but it cannot get at it any more. It leaves it.')}}
  else if(!down.length&&state.take.length&&loaded()<8){phase(3);say('It has locked itself out of a place, so it takes a few away again to get in.');const b=filled(state.take[0]);ok=!b||(yield* takeBack(b));if(ok){if(b)state.cleared++;state.take.shift()}else state.take=[]}
  else if(loaded()&&(state.filling?loaded()>=Math.min(8,empty.length)||!rail.some(r=>r.b):true)){
   state.filling=false
   const passed=[],bars=blocks.filter(b=>b.where==='floor'&&b.slot&&standing(b)).map(b=>slotBar(b.slot)).concat(given()),open=(t,more)=>choose({p:[t.x,t.y],dir:t.a-90,arms:[0,1],z:GZ},bars.concat([slotBar(t)],more),true)
   for(const s of empty){if((stuck.get(s)||0)>3||passed.slice(0,12).some(t=>open(t,[])&&!open(t,[slotBar(s)]))||down.some(b=>hyp(b.x[0]-s.x,b.x[1]-s.y)<(state.clears||!freeEnds(b).length?190:60)))continue;phase(s.gap?3:2);if(!down.length)say(s.gap?'The rest is standing. Now it closes the safety gaps, the riskiest part.':'Setting them '+STEP+' mm apart, from the hard-to-reach places outwards, and leaving gaps so that a mistake cannot run through everything.');ok=yield* lay(s);if(ok){state.swaps=0;state.again=Math.max(0,state.again-.34);break}passed.push(s);stuck.set(s,(stuck.get(s)||0)+1);yield}
   if(!ok&&down.length)ok=state.out&&loaded()<8?(state.out=false,true):yield* unload()
   if(!ok&&!down.length&&(state.swaps||0)<8){               // the places left may need the other claw: it takes one for that side
    const j=load(0)<=load(1)?0:1;if(load(j)<1){
     state.swaps=(state.swaps||0)+1;say('The places that are left need the other claw. It fetches a domino for that side.');if(!rail.some(r=>r.b))yield* unload()
     for(const r of rail.filter(r=>r.b).sort((a,b)=>hyp(a.x-sim.pose[0],a.y-sim.pose[1])-hyp(b.x-sim.pose[0],b.y-sim.pose[1])).slice(0,8)){ok=yield* fetch(r.b,[j]);if(ok){stuck.clear();break}yield}
    }
   }
  }else{
   state.filling=true;phase(1);say('Filling its rack from the rail: four dominoes for each claw.');if(!loaded())state.trips++
   const want=empty.slice(0,8).map(s=>s.rank),c=rail.filter(r=>r.b).sort((a,b)=>Math.min(...want.map(w=>Math.abs(w-a.b.hue)))-Math.min(...want.map(w=>Math.abs(w-b.b.hue)))||hyp(a.x-sim.pose[0],a.y-sim.pose[1])-hyp(b.x-sim.pose[0],b.y-sim.pose[1]))
   for(const r of c.filter((_,k)=>k<4||k%5===0).slice(0,14)){ok=yield* fetch(r.b);if(ok)break;yield}
   if(!ok)state.filling=false
  }
  if(!ok&&tries===4&&!down.length&&state.again<3){state.again++;for(const s of empty)s.blocked=true;state.dirty=true;tries=0;stuck.clear();continue}
  if(ok){tries=0;state.help=false}else if(++tries>6||state.help){
   state.help=true;phase(4);state.what='Asking for a hand';say('It cannot get at '+(down.length?'the fallen dominoes':'the next place')+' without knocking more over. Press Give it a hand.');while(state.help)yield;tries=0;stuck.clear()
  }
 }
 yield* leave();state.busy=false;state.what='Done, out of the way';say('Every domino stands, and the gaps are closed. Good morning. Tip the first one.');phase(5);dawn(true)
}
const far_=b=>hyp(b.x[0]-sim.pose[0],b.x[1]-sim.pose[1])+(onEdge(b)||freeEnds(b).length?0:900)
let planner_=null
/** Well away from the run, where nobody trips over it. */
function* leave(){state.aim=null;state.what='Walking away';const way=inTheWay([railBar()]),s={x:-330,y:-640,a:60};s.out=wayOut(s.x,s.y,s.a,way);const w=s.out&&wayTo(s,way);if(w)yield* go({...s,way:w})}
/** The visitor's hand: stands fallen dominoes on their marks. */
function lendHand(){for(const b of fallen()){const s=b.slot&&!filled(b.slot)?b.slot:gapsLeft()[0];if(!s)continue;setBlock(b,s.x,s.y,0,s.a);b.slot=s}for(let b=poor();b;b=poor()){b.slot=b.slot||gapsLeft()[0];if(!b.slot)break;setBlock(b,b.slot.x,b.slot.y,0,b.slot.a)}const s=state.order.find(s=>!filled(s));if(state.help&&s){const b=blocks.find(b=>b.where==='rack')||blocks.find(b=>b.where==='rail');if(b){for(const r of rack)r.forEach((v,k)=>{if(v===b)r[k]=null});for(const r of rail)if(r.b===b)r.b=null;b.where='floor';b.slot=s;b.follow=null;setBlock(b,s.x,s.y,0,s.a)}}state.help=false}
const ZERO=[0,0,0]
function* halt(){
 state.what='Stopping';sim.order=[0,0,0];state.help=false
 if(sim.arm){
  const i=sim.arm.leg,b=blocks.find(b=>b.where==='claw');if(b){const M=P3.robotBase(),n=rack[i].findIndex(v=>!v),x=b.byEnd?LX:GX,p=gripNow(x),h=sim.arm.q[3],t=rackAt(M,i,n),hi=over(M,i,p,x),top=over(M,i,t,x)
   if(p[2]<UPS[x][1]-3)yield* along(i,sweep(M,i,p,hi,x,h)||[],100);yield* P3.wait(.3);yield* along(i,sweep(M,i,hi,top,x,h)||[],200);const e=x===LX?RACKZ+DH-(HZ-Math.abs(dt3([gripNow(x)[0]-b.x[0],gripNow(x)[1]-b.x[1],gripNow(x)[2]-b.x[2]],b.Z))):t[2];yield* along(i,sweep(M,i,top,[t[0],t[1],e+.5],x,h)||[],110)
   b.where='rack';b.follow=null;b.slot=null;rack[i][n]=b;yield* claw(OPEN,x);yield* along(i,sweep(M,i,gripNow(x),top,x,OPEN)||[],130)}
  yield* foldBack()
 }else if(sim.leanAim)yield* P3.lean(null)
 while(!P3.still())yield
 state.busy=false;state.what='Stopped';state.aim=null;phase(-1);say('Stopped, on four feet. Press Lay the dominoes to go on.')
}

// ---- the room: a wooden floor, a wall with a window, a shelf, an armchair, slippers, and a small lamp that stays on at night
const CANDY=['#f2e6cf','#ef6f5e','#f4b942','#6fbf9b','#5aa7d6','#b18ad0','#f08fb0'],HEARTS=['#e8433f','#f0667a','#f7a3b2','#fbe3df','#c9273c']
const parts={},north=e=>e[1]>845,west=e=>e[0]<-985
function lathe(o,seg=24){
 const P=[],N=[],I=[]
 for(let k=0;k<o.length-1;k++){const [r0,a]=o[k],[r1,b]=o[k+1],l=hyp(b-a,r1-r0)||1,nr=(b-a)/l,nz=-(r1-r0)/l,s=P.length/3;for(let j=0;j<=seg;j++){const t=j/seg*2*Math.PI,c=Math.cos(t),n=Math.sin(t);P.push(r0*c,r0*n,a,r1*c,r1*n,b);N.push(nr*c,nr*n,nz,nr*c,nr*n,nz)}for(let j=0;j<seg;j++){const q=s+2*j;I.push(q,q+2,q+1,q+1,q+2,q+3)}}
 return {p:P,n:N,i:I}
}
/** The living room, made ready the evening before. The robot works on the open floor: x and y within a metre of the middle. */
function room(){
 const Q=DECOR,K=DECOR_STUDY,M=Q.M,WALL='#5d7686',nh=e=>e[1]>900,wh=e=>e[0]<-1000,quiet={cast:false},EX=2350
 Q.planks({x0:-1000,y0:-3400,x1:EX,y1:900,w:118,l:1500,color:'#a9774b',vary:.09,seed:12})
 Q.wall({from:[EX,900],to:[-1000,900],color:WALL,h:2400,skirt:false,openings:[{a:EX-520,b:EX+260,z0:420,z1:1560}]});Q.wall({from:[-1000,900],to:[-1000,-3400],color:WALL,h:2400,skirt:false});Q.wall({from:[EX,-3400],to:[EX,900],color:'#e7dcc8',h:2400})
 K.skirting({from:[EX,900],to:[-1000,900],t:12,h:90,hide:nh});K.skirting({from:[-1000,900],to:[-1000,-3400],t:12,h:90,hide:wh})
 // window: what is seen through it goes from night to morning
 {const n0=scene.objects.length;K.curtained({at:[130,900,420],w:780,h:1140,view:'street',curtains:'#d9a05b',drop:-330,closed:.10,rod:'#e0c07a',hide:nh});parts.sky=scene.objects.slice(n0).filter(o=>o.emit>0);for(const o of parts.sky){o.day=o.color;o.late=mixC(mixC(o.color,'#1d2b4a',.80),'#101a33',.25)}}
 parts.moon=put(P3.moved(P3.cushion([0,0,0],[30,2,30],1,1,14),move(330,889,1330)),{color:'#fff3c4',mat:'flat',emit:.9,cast:false,hide:nh});parts.stars=put(merge([[-120,1440],[-40,1290],[60,1465],[180,1395],[400,1450],[440,1240],[-190,1330]].map(([x,z])=>P3.moved(P3.cushion([0,0,0],[3,1,3],1,1,5),move(x,889,z)))),{color:'#fff8df',mat:'flat',emit:1,cast:false,hide:nh})
 // shelf with books, wooden blocks, a plant and a present on top
 K.bookcase({at:[1000,794,0],w:476,d:176,h:480,gap:12,n:2,color:'#d9c3a0',seed:4});for(const [x,z,q,c] of [[830,480,50,'#5aa6a0'],[886,480,44,'#f0c04f'],[856,530,42,'#e2674f']])put(P3.moved(roundBox([-q/2,-q/2,0],[q/2,q/2,q],4,3),mul(move(x,780,z),turnZ(x/7))),{color:c,mat:'paint'})
 Q.plant({at:[1150,790,480],h:330,r:56,kind:'trailing',color:'#efe6d6',potMat:'ceramic'});K.present({at:[985,790,480],w:150,d:120,h:84,turn:-6,color:'#d98aa0',ribbon:'#f3ead8'})
 // armchair in the corner on a round rug, a table with a cake, presents, balloons. All of it east of where the robot works
 Q.rug({x0:1180,y0:-260,x1:2300,y1:860,t:7,style:'round',c:['#e6d6b8','#c98f5a','#e6d6b8','#5d7686']});Q.armchair({at:[1800,360,7],turn:-52,w:800,d:780,fabric:'#c98a3f',pillows:['#efe6d6']})
 Q.stool({at:[1430,-40,7],h:420,r:180,color:'#8a5a36'});K.cake({at:[1430,-40,427],scale:.86,lit:false});for(const [x,y,z] of [[1310,-90,427],[1330,60,427]])Q.mug({at:[x,y,z],r:28,h:62,color:'#5aa6a0',drink:'#f3ead8'})
 for(const p of [{at:[1250,560,0],w:240,d:200,h:170,turn:-24,color:'#5aa6a0',ribbon:'#f3ead8',dots:'#f3ead8'},{at:[1470,640,7],w:170,d:170,h:250,turn:-12,color:'#e2674f',ribbon:'#f0c04f'},{at:[1250,558,173],w:160,d:140,h:90,turn:24,color:'#f0c04f',ribbon:'#e2674f'},{at:[1180,330,0],w:170,d:140,h:105,turn:32,color:'#7f6aa3',ribbon:'#f0c04f',dots:'#e7dff2'}])K.present(p)
 K.balloons({at:[1480,820,0],h:1010,r:105});Q.picture({at:[-1000,-180,1500],turn:90,w:520,h:660,art:'abstract',frame:'#e0c07a',colors:['#e2674f','#f0c04f','#5aa6a0','#d98aa0'],hide:wh});Q.picture({at:[-1000,440,1560],turn:90,w:320,h:420,art:'leaf',frame:'#e0c07a',hide:wh});
 // flags, paper lanterns and a string of small lamps
 K.bunting({from:[-990,-900,1560],to:[-940,770,1530],n:9,sag:130,hide:e=>e[0]<-1000||e[2]>2600});K.bunting({from:[-940,770,1530],to:[620,770,1520],n:9,sag:120,hide:e=>e[1]>770||e[2]>2600});K.bunting({from:[620,770,1520],to:[2300,800,1560],n:9,sag:150,hide:e=>e[1]>770||e[2]>2600})
 parts.lit=[[-700,690,1130,120,'#f0c04f'],[-470,780,1330,92,'#e2674f'],[-860,400,1290,96,'#5aa6a0'],[760,760,1080,112,'#d98aa0'],[960,800,1290,84,'#f0c04f']].flatMap(([x,y,z,R,c])=>K.lantern({at:[x,y,z],r:R,color:c,up:2400-z,hide:e=>e[1]>900||e[0]<-1000||e[2]>2600}).filter(o=>o.emit>0))
 {const P=K.curve([[640,889,960],[860,889,860],[1130,889,930],[1450,889,820],[1800,889,920],[2300,889,840]],8);put(tube(P,1.6,5),{color:'#4b4a40',mat:'plastic',cast:false,hide:nh});parts.lit.push(put(merge(P.filter((_,k)=>k%4===2).map(p=>P3.cushion([p[0],p[1]-6,p[2]-12],[8,8,12],1,1,8))),{color:'#ffd98a',mat:'flat',emit:1.2,cast:false,hide:nh}))}for(const o of parts.lit)o.full=o.emit=Math.max(.95,o.emit)
 // somebody's slippers, and the small lamp on the floor
 K.slipper({at:[985,-420,0],turn:200});K.slipper({at:[995,-560,0],turn:186})
 put(DECOR.lathe(-860,640,[[0,0],[34,0],[36,6],[18,14],[15,62],[0,62]],28),{color:'#e0c07a',mat:'brass'});parts.lamp=put(DECOR.lathe(-860,640,[[0,60],[14,60],[62,66],[70,80],[58,112],[34,132],[0,140]],36),{color:'#ffcf7a',mat:'paper',emit:.8});put(tube(K.curve([[-874,646,4],[-930,700,3],[-985,760,3],[-986,800,60]],6),2.2,6),{color:'#efe6d6',mat:'plastic',cast:false})
 parts.lamps=[{p:[-860,560,170],color:'#ffc879',power:1.15,reach:1500},{p:[-620,560,1050],color:'#ffcf85',power:1.1,reach:2500},{p:[840,600,1050],color:'#ffb6a0',power:1.05,reach:2400},{p:[1650,650,1150],color:'#ffd48f',power:.5,reach:1100}];for(const l of parts.lamps)l.full=l.power;scene.lamps.push(...parts.lamps)
 Q.sunbeam({at:[120,0],u:-180,z:520,w:1500,h:1300,far:2300,k:.5})
 // the rail the dominoes stand in, and the rack on the robot
 parts.rail=put(box([0,0,0],[1,1,1]),{...DECOR.wood('#8a5a36',DECOR.Y,'walnut')});parts.combs=[]
 const comb=[]
 for(const i of [0,1]){
  const at_=(r,a)=>[HIPS[i][0]+r*Math.cos(a*D),HIPS[i][1]+SY[i]*r*Math.sin(a*D)],z=RACKZ-TALL
  for(let a=-41;a<6;a+=4){const p=at_(R0-9,a),q=at_(R0+9,a),p2=at_(R0-9,a+4),q2=at_(R0+9,a+4);comb.push(tube([[...p,z-1.2],[...p2,z-1.2]],1.5,6),tube([[...q,z-1.2],[...q2,z-1.2]],1.5,6))}
  for(const a of [-42,-30,-18,-6,6])comb.push(tube([[...at_(R0-10,a),z-1],[...at_(R0+10,a),z-1],],1.6,6),...[-1,1].map(s=>tube([[...at_(R0+s*9,a),z-1],[...at_(R0+s*9,a),z+11]],1.1,6)))
  comb.push(tube([[...at_(R0-9,-20),z-1],[116,SY[i]*31,z],[96,SY[i]*28,z+4],[68,SY[i]*26,z+17]],2.6,8),tube([[...at_(R0-9,-38),z-1],[116,SY[i]*31,z]],2,7))
 }
 parts.comb=put(merge(comb),{color:'#f7f3ea',mat:'plastic'})
 parts.bars=[0,1].map(()=>[put(cylinder([GX,-6,3.6+BR],[GX,6,3.6+BR],BR,14),{color:'#ff6a00',mat:'plastic',rough:.35}),put(merge([cylinder([SHOE,-6,5.6-BR],[SHOE,6,5.6-BR],BR,14),roundBox([54,-5,5],[SHOE+2,5,8],1,2)]),{color:'#ff6a00',mat:'plastic',rough:.35})])
 scene.centre=[250,60,120];scene.radius=1500;view.max=5200;view.min=240
}
const mesh_=h=>live?P3.upload(roundBox([-h,-HY,-HZ],[h,HY,HZ],.9,2)):null,shapes_=[mesh_(HX),mesh_(BROAD.hx)]
/** The dots of a domino, a over b, and the line between them; both faces. */
const pips=(h,a,b)=>{if(!live)return null;const g=[],w=Math.min(h,9),S={1:[[0,0]],2:[[-1,1],[1,-1]],3:[[-1,1],[0,0],[1,-1]],4:[[-1,1],[1,-1],[-1,-1],[1,1]],5:[[-1,1],[1,-1],[-1,-1],[1,1],[0,0]],6:[[-1,1],[1,-1],[-1,-1],[1,1],[-1,0],[1,0]]};for(const f of [-1,1]){const T=mul(move(0,f*(HY+.05),0),turnX(f<0?90:-90));for(const [n,z] of [[a,HZ/2],[b,-HZ/2]])for(const cx of h>12?[-h/2,h/2]:[0])for(const [x,y] of S[n])g.push(P3.moved(DECOR.disc(cx+x*w*.52,(f<0?1:-1)*z+y*HZ*.27,0,1.55,10),T));g.push(P3.moved(box([-h*.8,-.4,-.01],[h*.8,.4,.01]),T))}return P3.normals?(m=>({p:m.p,n:P3.normals(m.p,m.i),i:m.i}))(merge(g)):null}
const PIPS=[[1,2],[5,3],[2,4],[6,1],[3,3],[4,5],[2,6]].map(([a,b])=>pips(HX,a,b)),PIPW=pips(BROAD.hx,5,5)
/** All dots of the evening as two shapes, light and dark; moved only when a domino has moved. */
const dots={list:[],obj:[],mark:0}
function dotsMake(){
 dots.list=blocks.map(b=>({b,g:b.wide?PIPW:PIPS[b.id%PIPS.length],k:ink(b.color)==='#fbf5e8'?0:1}));dots.mark=-1
 for(const k of [0,1]){const L=dots.list.filter(d=>d.k===k),i=[];let o=0;for(const d of L){d.o=o;for(const v of d.g.i)i.push(v+o);o+=d.g.p.length/3}const p=new Float32Array(3*o),n=new Float32Array(3*o);if(dots.obj[k])dots.obj[k].visible=o>0;if(!o)continue
  if(!dots.obj[k])dots.obj[k]=put({p,n,i},{color:k?'#4a3a34':'#fbf5e8',mat:'plastic',rough:.4,dynamic:true,cast:false});dots.obj[k].p_=p;dots.obj[k].n_=n;dots.obj[k].i_=i;dots.obj[k].fresh=true}
}
function dotsShow(){
 let m=0;for(const {b} of dots.list)m+=b.x[0]*1.1+b.x[1]*1.7+b.x[2]*2.3+b.q[0]*31+b.q[1]*37+b.q[2]*41;if(m===dots.mark)return;dots.mark=m
 for(const d of dots.list){const O=dots.obj[d.k],T=physics.toMatrix(d.b.x,d.b.q),P=d.g.p,N=d.g.n;for(let a=0,o=3*d.o;a<P.length;a+=3,o+=3)for(let r=0;r<3;r++){O.p_[o+r]=T[r]*P[a]+T[4+r]*P[a+1]+T[8+r]*P[a+2]+T[12+r];O.n_[o+r]=T[r]*N[a]+T[4+r]*N[a+1]+T[8+r]*N[a+2]}}
 for(const O of dots.obj)if(O&&O.visible){P3.refresh(O.mesh,{p:O.p_,n:O.n_,...(O.fresh?{i:O.i_}:{})});O.fresh=false}
}
let light=0,dayWanted=0
const mixC=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
function dawn(yes){dayWanted=yes?1:0;state.morning=yes;marks()}
function daylight(){
 const t=light;scene.sun=P3.norm([mix([-.55],[.62],t)[0],-.42,mix([1],[.62],t)[0]]);scene.sky=mixC('#2b3350','#f3e6d3',t)
 for(const o of parts.sky)o.paint(mixC(o.late,mixC(o.day,'#ffd9a0',.18),t));parts.moon.visible=parts.stars.visible=t<.5;for(const o of parts.lit)o.emit=o.full*(1-.85*t);for(const l of parts.lamps)l.power=l.full*(1-.8*t);scene.panes.k=.55*t;parts.lamp.emit=.9-.75*t
}
function show(){
 const B=P3.robotBase()
 for(const b of blocks){
  if(!b.obj)b.obj=putShared(b.color,shapes_[b.wide?1:0]);b.obj.visible=true
  b.obj.model=physics.toMatrix(b.x,b.q)
 }
 if(dots.list[0]?.b!==blocks[0]||dots.list.length!==blocks.length)dotsMake();dotsShow()
 parts.comb.model=B;for(const i of [0,1]){const f=frames(i,sim.q[i]);parts.bars[i][0].model=mul(B,f[2]);parts.bars[i][1].model=mul(B,f[3])}
}
const spare=[],ink=c=>{const q=rgb(c);return .3*q[0]+.59*q[1]+.11*q[2]>.62?'#4a3a34':'#fbf5e8'}
function putShared(c,mesh){const o=spare.pop();if(o){o.mesh=mesh;o.paint(c);o.visible=true;return o}const n={mesh,model:P3.ONE,color:c,cast:true,visible:true,grain:[0,0,0],quilt:0,shine:.28,emit:0,glow:0,tint:'#ffffff'};n.surface=(putShared.s=putShared.s||(()=>{const o=put(box([0,0,-9],[.1,.1,-8]),{mat:'plastic',rough:.32,cast:false});o.visible=false;return o.surface})());n.rgb=P3.lin(c);n.paint=v=>{n.color=v;n.rgb=P3.lin(v)};scene.objects.push(n);return n}

// ---- a new evening
const wish={name:null}
function deal(name,seed_){
 if(seed_!==undefined)seed=seed_
 P3.run(null);sim.order=[0,0,0];pushers.length=0
 for(const b of blocks)if(b.obj){b.obj.visible=false;spare.push(b.obj)}blocks.length=0;rail.length=0;slots.length=0;for(const r of rack)r.fill(null)
 name=name||NAMES[Math.floor(rnd()*NAMES.length)];const s=shape(name),L=slotsOf(s),turn=name==='Wave'?between(-12,12):between(-9,9),c=Math.cos(turn*D),n=Math.sin(turn*D)
 const mx=(Math.max(...L.map(q=>q.x))+Math.min(...L.map(q=>q.x)))/2,my=(Math.max(...L.map(q=>q.y))+Math.min(...L.map(q=>q.y)))/2,ox=CENTRE[0]+between(-30,30),oy=CENTRE[1]+between(-40,40)
 for(const q of L)slots.push({x:ox+c*(q.x-mx)-n*(q.y-my),y:oy+n*(q.x-mx)+c*(q.y-my),a:q.a+turn,line:q.line,k:q.k,gap:false,rank:0})
 const fork=s.fork&&{x:ox+c*(s.fork[0]-mx)-n*(s.fork[1]-my),y:oy+n*(s.fork[0]-mx)+c*(s.fork[1]-my),a:s.fork[2]+turn,wide:true};state.fork=fork||null
 Object.assign(state,{busy:false,name,text:s.text,time:0,what:'Waiting',laid:0,redone:0,accidents:0,slips:0,adjusted:0,cleared:0,clears:0,swaps:0,take:[],dirty:false,again:0,out:false,trips:0,ready:false,order:[],hard:0,morning:false,ran:null,help:false,log:[],aim:null,forced:0,skipped:0,filling:false,wasDown:0,found:0})
 planner_=null
 // most dominoes stand ready in the rail; some were left lying about on the floor
 const N=slots.length,loose=Math.min(N-6,Math.floor(between(4,10))),col=name==='Heart'?HEARTS:CANDY,m=N-loose
 for(let k=0;k<m;k++)rail.push({x:RAIL.x,y:(k-(m-1)/2)*RAIL.step,b:null})
 for(let id=0;id<N;id++){const b={id,s:NARROW,hue:0,where:'rail',slot:null,color:col[Math.floor(rnd()*col.length)],v:[0,0,0],w:[0,0,0],awake:false,rest:0,follow:null};if(id<m){setBlock(b,RAIL.x,rail[id].y,RH+.6,90);rail[id].b=b}blocks.push(b)}
 if(fork){const b={id:N,s:BROAD,wide:true,where:'floor',slot:fork,color:name==='Heart'?'#c9273c':'#f4b942',v:[0,0,0],w:[0,0,0],awake:false,rest:0,follow:null};setBlock(b,fork.x,fork.y,0,fork.a);blocks.push(b)}
 const px=between(-250,-60),py=between(-420,420)
 for(let id=m;id<N;id++){const b=blocks[id];b.where='floor';b.color=b.color;for(let t=0;t<40;t++){const x=px+gauss(150),y=py+gauss(150);setBlock(b,clamp(x,-400,500),clamp(y,-600,600),40+t*2,rnd()*360);b.q=unit([gauss(1),gauss(1),gauss(1),gauss(1)]);axes(b);if(blocks.every(o=>o===b||o.where!=='floor'||hyp(o.x[0]-b.x[0],o.x[1]-b.x[1])>(o.wide?90:30)))break}b.awake=true}
 for(let t=0;t<3&&blocks.some(b=>b.awake);t+=TICK)stepBlocks(TICK)
 for(const b of blocks)if(b.where==='floor'&&!b.wide&&standing(b)){tipOver(b)}for(let t=0;t<2&&blocks.some(b=>b.awake);t+=TICK)stepBlocks(TICK)
 state.loose=loose
 P3.teleport(-420+between(-20,20),-660,between(40,140));light=dayWanted=0
 if(live){const o=parts.rail,y=rail[m-1].y+12;const g=[roundBox([RAIL.x-8.5,-y,0],[RAIL.x+8.5,y,RH],1.5,2)];for(let k=0;k<=m;k++){const v=(k-m/2)*RAIL.step;g.push(box([RAIL.x-6,v-1.2,RH-1],[RAIL.x+6,v+1.2,RH+6]))}o.mesh=P3.upload(merge(g))}
 phase(-1);say('Tonight: '+s.text+', '+N+' dominoes. '+(fork?'The wide block marks the fork. ':'')+loose+' of them were left lying on the floor. Press Lay the dominoes.')
}
/** Everything the robot has not done yet, put down in one go with the same small errors. For people in a hurry. */
function skipNight(){
 P3.run(null);sim.order=[0,0,0];state.help=false;let n=0;const w=blocks.find(b=>b.wide);if(w)setBlock(w,w.slot.x,w.slot.y,0,w.slot.a);const loose_=blocks.filter(b=>!b.wide&&!(b.where==='floor'&&b.slot&&standing(b)&&Math.abs(miss(b)[0])<3.2))
 for(const s of slots)if(!blocks.some(b=>b.where==='floor'&&b.slot===s&&standing(b)&&!loose_.includes(b))){const b=loose_.pop();if(!b)break;b.where='floor';b.follow=null;b.slot=s;const c=Math.cos(s.a*D),q=Math.sin(s.a*D),u=clamp(gauss(ERR),-3,3),v=gauss(ERR);setBlock(b,s.x+c*u-q*v,s.y+q*u+c*v,0,s.a+gauss(TURN));n++}
 for(const r of rack)r.fill(null);for(const r of rail)r.b=null;state.skipped=n;state.busy=false;state.aim=null;state.what='Done, out of the way';P3.teleport(-330,-640,60);phase(5);dawn(true);say('Skipped ahead: the page set the last '+n+' dominoes itself, with the same small errors the robot makes. Good morning. Tip the first one.')
}
function tipFirst(b){
 const left=slots.map(s=>[s,filled(s)]).filter(o=>o[1]);b=b||(left[0]&&left[0][1]);if(!b)return
 if(!state.ran)state.ran={t:0,n:left.length,times:1,all:blocks.length};else state.ran.times++
 state.ran.on=true;state.ran.quiet=0;tipOver(b,1);say('There it goes.')
}
function watchRun(dt){
 const r=state.ran;if(!r||!r.on)return;r.t+=dt;r.quiet=settled()?r.quiet+dt:0;const n=slots.filter(s=>filled(s)).length;if(n!==r.up){r.up=n;r.last=r.t}
 if(r.quiet>.25){r.on=false;const up=slots.filter(s=>filled(s)).length,f=r.n-up;say(up?f+' of '+r.n+' fell, then the run stopped. Tip the next one, or give it another evening.':'All '+r.n+' fell in '+r.last.toFixed(1)+' seconds'+(r.times>1?', with '+(r.times-1)+' extra push'+(r.times>2?'es':''):', from one push')+'. Press Another evening for a new surprise.')}
}
function accident(){
 const c=blocks.filter(b=>b.where==='floor'&&b.slot&&standing(b));if(!c.length){say('Nothing is standing yet.');return}
 tipOver(c[Math.floor(rnd()*c.length)],rnd()<.5?1:-1);if(!state.busy)say('Somebody knocked one over. Press Lay the dominoes and the robot rebuilds it.');else say('Somebody knocked one over.')
}
function feelRobot(){
 const B=P3.robotBase(),near_=blocks.some(b=>b.where==='floor'&&hyp(b.x[0]-sim.pose[0],b.x[1]-sim.pose[1])<260);let n=0
 if(!near_){pushers.length=0;return}
 const add=(m,c,e)=>{const k=pushers[n]||(pushers[n]={m,mp:m,c,e,R:0,at:[0,0,0]});k.mp=k.m;k.m=m;if(k.c!==c){k.c=c;k.e=e;k.mp=m}k.at=at(m,c);k.R=hyp(...e)+REACH;n++}
 for(let i=0;i<4;i++){const f=frames(i,sim.q[i]);for(const [k,g,c,e] of SOLID(i))add(mul(B,f[k]),c,e)}
 const h=blocks.find(b=>b.where==='claw');if(h)add(physics.toMatrix(h.x,h.q),ZERO,NARROW.half);pushers.length=n
}
const solid_=[[],[],[],[]],SOLID=i=>{if(!solid_[i].length){if(i<2)for(const j of JAWS)solid_[i].push([j.f,0,j.c,j.e]);else solid_[i].push([2,0,[50,0,0],[20,8,6]])}return solid_[i]}

// ---- the page
const VIEWS={'The whole room':{az:-70,el:24,dist:4250,at:[270,60,430]},'From above':{az:-90,el:80,dist:3500,at:[290,20,0]},'On the floor':{az:-35,el:9,dist:1250,at:[190,0,40]},'Beside the robot':{az:-60,el:26,dist:760,at:[0,0,30],ride:'robot'},'Along the run':{az:0,el:17,dist:620,at:[0,0,20],ride:'front'}}
const eyes={follow:false,front:false,shown:0,slow:true,sound:false}
const STEPS=['Plans the order: hard places first, safety gaps last','Fills its rack, four dominoes for each claw','Sets them one by one, 20 mm apart','Closes the gaps, and straightens what stands askew','If something fell: picks it up by one end, so that it hangs upright','Morning. You tip the first one']
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function marks(){
 if(!live)return
 $('#pause').textContent=app.paused?'Resume':'Pause';$('#follow').setAttribute('aria-pressed',eyes.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#slow').setAttribute('aria-pressed',eyes.slow);$('#sound').setAttribute('aria-pressed',eyes.sound);$('#go').textContent=state.busy?'Laying':'Lay the dominoes';$('#tip').textContent=state.ran?'Tip the next one':'Tip the first one'
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+pace));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#shapes button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.n===state.name))
}
let pace=1,sound=null
function click_(b){
 if(!eyes.sound||!sound)return;const t=sound.currentTime,o=sound.createOscillator(),g=sound.createGain();o.type='triangle';o.frequency.value=900+b.id%7*110;g.gain.setValueAtTime(.09,t);g.gain.exponentialRampToValueAtTime(.0005,t+.05);o.connect(g).connect(sound.destination);o.start(t);o.stop(t+.06)
}
function begin(){if(state.busy)return;if(state.ran){say('This one has been tipped. Press Another evening.');return}app.paused=false;if(state.morning){dawn(false)}state.busy=true;P3.run(build);marks()}
const seen=(r,z)=>{const t=(z-r.from[2])/r.dir[2];return t>0?[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t]:null}
function under_(r){let best=null,m=17;for(const b of blocks){if(b.where!=='floor'||!standing(b))continue;const q=seen(r,b.x[2]);if(!q)continue;const d=hyp(q[0]-b.x[0],q[1]-b.x[1]);if(d<m){m=d;best=b}}return best}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const v=VIEWS[n];Object.assign(view,{az:v.az,el:v.el,dist:v.dist,at:v.at.slice()});eyes.follow=v.ride==='robot';eyes.front=v.ride==='front';if(eyes.follow){view.at=[sim.pose[0],sim.pose[1],30];view.az=sim.pose[2]+(sim.arm&&sim.arm.leg===0?48:-48)}if(eyes.front){const f=frontAt();view.at=[f.x,f.y,20];view.az=f.a+150}marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{pace=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 for(const n of NAMES){const b=document.createElement('button');b.textContent=n.replace('Letter ','');b.dataset.n=n;if(n.startsWith('Letter'))b.setAttribute('aria-label',n);b.onclick=()=>{deal(n);marks()};$('#shapes').append(b)}
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#follow').onclick=()=>{eyes.follow=!eyes.follow;eyes.front=false;if(eyes.follow)view.dist=Math.min(view.dist,1100);marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2);$('#go').onclick=begin;$('#stop').onclick=()=>{if(!state.busy)return;P3.run(halt);marks()}
 $('#tip').onclick=()=>{app.paused=false;tipFirst();marks()};$('#knock').onclick=accident;$('#hand').onclick=()=>{if(state.help)lendHand();else say('It does not need a hand right now.')}
 $('#skip').onclick=()=>{if(state.ran){say('Press Another evening first.');return}skipNight();marks()};$('#new').onclick=()=>{let n;do n=NAMES[rnd()<.3?0:Math.floor(rnd()*NAMES.length)];while(n===state.name);deal(n);marks()}
 $('#slow').onclick=()=>{eyes.slow=!eyes.slow;marks()};$('#sound').onclick=()=>{eyes.sound=!eyes.sound;if(eyes.sound&&!sound)sound=new (window.AudioContext||window.webkitAudioContext)();marks()}
 app.onGrab=r=>{const b=under_(r);if(!b||!b.slot)return false;if(state.morning&&!state.busy)tipFirst(b);else{tipOver(b);say('You knocked one over.'+(state.busy?'':' Press Lay the dominoes and the robot rebuilds it.'))}marks();return true}
 app.onHover=r=>{stage.style.cursor=under_(r)?'pointer':''}
 scene.labels=[{text:'Wide block, set by a person',p:()=>state.fork&&[state.fork.x,state.fork.y,36],dx:60,dy:-20},{text:'Rail with the dominoes, slotted',p:()=>[RAIL.x,rail[0].y+60,30],dx:-90,dy:60},{text:'Rack: four for each claw',p:()=>at(P3.robotBase(),[150,0,-20]),dx:40,dy:60},{text:'The first one',p:()=>[slots[0].x,slots[0].y,36],dx:30,dy:50},{text:'Safety gap, closed last',p:()=>{const s=slots.find(s=>s.gap&&!filled(s));return s&&[s.x,s.y,0]},dx:40,dy:-60}]
}
function frontAt(){const s=slots.filter(s=>filled(s));const b=state.ran&&s[0]||slots[0];return b}
app.tick=dt=>{
 if(state.busy)state.time+=dt;{const B=P3.robotBase();for(const i of [0,1])rack[i].forEach((b,n)=>{if(!b)return;const m=mul(B,rackFrame(i,n));b.x=[m[12],m[13],m[14]];b.q=physics.fromMatrix(m);axes(b)})}
 for(const b of blocks)if(b.follow)b.follow(dt)
 feelRobot();stepBlocks(dt);for(const b of blocks)if(b.where==='floor'){const up=standing(b);if(b.was&&!up)click_(b);b.was=up}
 watchRun(dt);if(audit.on&&++audit.n%24===0)audit_()
}
app.frame=dt=>{
 app.speed=state.ran&&state.ran.on&&eyes.slow?.25:pace
 if(Math.abs(light-dayWanted)>.001)light+=clamp(dayWanted-light,-dt/2.5,dt/2.5);daylight();show()
 if(eyes.follow||eyes.front){const e=1-Math.exp(-dt/(eyes.front?.6:.4)),f=eyes.front?frontAt():{x:sim.pose[0],y:sim.pose[1]},to=[f.x,f.y,eyes.front?18:30];view.at=view.at.map((x,k)=>x+(to[k]-x)*e);if(eyes.front)view.az+=wrap(f.a+150-view.az)*e*.5}
 if(performance.now()-eyes.shown>150){eyes.shown=performance.now();const up=slots.filter(s=>filled(s)).length
  P3.stats([['Standing in the run',up+' of '+slots.length],['Set by the robot',state.laid],['Picked up again',state.redone],['Set twice',state.adjusted],['Accidents',state.accidents],['Time',clock(state.time)],['Now',state.what]])
  $('#hand').disabled=!state.help;$('#tip').disabled=!up||state.busy;if($('#go').textContent!==(state.busy?'Laying':'Lay the dominoes'))marks()}
}
app.overlay=fg=>{
 const w=stage.clientWidth,h=stage.clientHeight,n=1-light
 if(n>.01){const s=P3.project([sim.pose[0],sim.pose[1],40]),l=P3.project([-860,640,90]);fg.save();fg.globalCompositeOperation='destination-over';const c=s||[w/2,h/2],R=Math.max(w,h),g=fg.createRadialGradient(c[0],c[1],R*.06,c[0],c[1],R*.62);g.addColorStop(0,'rgba(14,22,58,'+.06*n+')');g.addColorStop(.35,'rgba(14,22,58,'+.19*n+')');g.addColorStop(1,'rgba(10,16,46,'+.36*n+')');fg.fillStyle=g;fg.fillRect(0,0,w,h)
  fg.globalCompositeOperation='source-over';if(l){const q=fg.createRadialGradient(l[0],l[1],2,l[0],l[1],R*.16);q.addColorStop(0,'rgba(255,205,120,'+.42*n+')');q.addColorStop(1,'rgba(255,190,100,0)');fg.fillStyle=q;fg.fillRect(l[0]-R*.17,l[1]-R*.17,R*.34,R*.34)}fg.restore()}
 if(!state.morning)for(const s of slots){if(filled(s))continue;const p=P3.project([s.x,s.y,0]);if(!p)continue;fg.fillStyle=s.gap?'rgba(255,190,90,.85)':'rgba(255,255,255,.55)';fg.beginPath();fg.arc(p[0],p[1],s.gap?2.6:2,0,7);fg.fill()}
 if(state.aim){const p=P3.project([state.aim[0],state.aim[1],0]);if(p){fg.strokeStyle='#ffb347';fg.lineWidth=2.2;fg.beginPath();fg.arc(p[0],p[1],11,0,7);fg.stroke()}}
}
// ---- checks for the tests
const audit={on:false,n:0,joints:0,touch:0,at:''}
function audit_(){if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))audit.joints++}
const report=()=>({t:Math.round(state.time),name:state.name,n:slots.length,up:slots.filter(s=>filled(s)).length,laid:state.laid,redone:state.redone,adj:state.adjusted,acc:state.accidents,slips:state.slips,hard:state.hard,cleared:state.cleared,help:state.help,busy:state.busy,what:state.what,joints:audit.joints,forced:state.forced,log:state.log.slice(-5)})
if(live)room();Object.assign(view,{az:-70,el:24,dist:4250,at:[270,60,430]})
deal(rnd()<.45?'Heart':undefined)
if(live){page();marks();P3.start();const more=()=>{if(!state.ready){planner_=planner_||planRun();const t=performance.now();while(performance.now()-t<8)if(planner_.next().done){state.ready=true;break}}setTimeout(more,state.ready?300:25)};setTimeout(more,300)}
return {state,blocks,slots,rail,rack,deal,begin,halt,skipNight,tipFirst,accident,lendHand,report,audit,shape,slotsOf,NAMES,VIEWS,eyes,light:v=>{if(v!==undefined)light=dayWanted=v;return light},_:{planRun,choose,can,inTheWay,standing,leanOf,tipOver,fallen,settled,clearAt,wayOut,freeEnds,stepBlocks,miss}}
})()
