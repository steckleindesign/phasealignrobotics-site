'use strict'
// Ants in the lawn: find the mounds by following the trails, set closed bait stations, count the ants over some weeks, collect the stations, rake the empty mounds flat.
// Loaded after play3d.js. x along the house, y towards the house, z up. mm and seconds. The ants are simple agents that lay and follow trails;
// how a colony shrinks is a small model fed by how many of those ants really carried bait home that day.
const ANTS=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}}),refresh=live?P3.refresh:()=>{}
const rnd=Math.random,add=P3.add,sub=P3.sub,scl=P3.mulS,len=P3.len,hyp=Math.hypot
const pick=a=>a[Math.floor(rnd()*a.length)]

// ---- the yard
const LAWN={x0:-2050,x1:2050,y0:-1650,y1:1180},PATIO={y0:1200,y1:2150,h:14},STORE=[-1390,1500],REST=[-1000,1560,-60]
const wave=[];for(let k=0;k<5;k++)wave.push([rnd()*6.28,(.0042+.0045*rnd()),4.2-.45*k,rnd()*6.28])
/** Height of the bare ground, without the mounds. */
function land(x,y){let z=0;for(const [a,f,h,p] of wave)z+=h*Math.sin((x*Math.cos(a)+y*Math.sin(a))*f+p);const e=clamp((1160-y)/260,0,1);z*=e*e*(3-2*e);return y>=PATIO.y0?PATIO.h:y>1185?PATIO.h*(y-1185)/15:z}
const mounds=[]
const GN=33,GC=15                                          // each mound: a patch of GN x GN heights of loose soil, GC mm apart
const soilAt=(m,x,y)=>{const u=(x-m.c[0])/GC+(GN-1)/2,v=(y-m.c[1])/GC+(GN-1)/2;if(u<0||v<0||u>=GN-1||v>=GN-1)return 0;const i=Math.floor(u),j=Math.floor(v),a=u-i,b=v-j,h=m.h,q=j*GN+i;return (h[q]*(1-a)+h[q+1]*a)*(1-b)+(h[q+GN]*(1-a)+h[q+GN+1]*a)*b}
const ground=(x,y)=>{let z=land(x,y);for(const m of mounds)if(Math.abs(x-m.c[0])<250&&Math.abs(y-m.c[1])<250)z+=soilAt(m,x,y);return z}
bot.ground=ground
const dome=(r,R,H)=>r<R?H*Math.pow(1-(r/R)**2,1.15):0
/** Everything the ants eat besides bait: [x, y, radius, how good]. */
const foods=[]
const TRUNK=[1690,-1180,95],BED={x0:-2050,x1:-1760,y0:-1000,y1:900}

// ---- the ants. Kept in flat arrays: many of them, cheap to move and to draw.
const MAX=560,A={x:new Float32Array(MAX),y:new Float32Array(MAX),a:new Float32Array(MAX),s:new Uint8Array(MAX),n:new Int8Array(MAX).fill(-1),t:new Float32Array(MAX),f:new Uint8Array(MAX),z:new Float32Array(MAX),seen:new Uint8Array(MAX)}      // s: 0 looking for food, 1 carrying it home, 2 going home empty, 3 inside, 4 alarmed; f: 1 food, 2 bait
const PC=30,PX=Math.ceil((LAWN.x1-LAWN.x0)/PC),PY=Math.ceil((2100-LAWN.y0)/PC),SLOTS=6                                      // scent: one map per colony
const scent=Array.from({length:SLOTS},()=>new Float32Array(PX*PY))
const cellOf=(x,y)=>{const i=Math.floor((x-LAWN.x0)/PC),j=Math.floor((y-LAWN.y0)/PC);return i<0||j<0||i>=PX||j>=PY?-1:j*PX+i}
const smell=(n,x,y)=>{const c=cellOf(x,y);return c<0?0:scent[n][c]}
const stations=[0,1,2,3].map(k=>({k,at:'store',p:null,m:null}))
const outside=m=>Math.round(88*Math.min(1.15,m.pop)*m.size)
let spare=0,fade=0
function antsStep(dt){
 if((fade+=dt)>.5){const k=Math.exp(-fade/26);fade=0;for(const s of scent)for(let c=0;c<s.length;c++)s[c]*=k}
 const count=new Int16Array(SLOTS);for(let i=0;i<MAX;i++)if(A.n[i]>=0)count[A.n[i]]++
 for(const m of mounds){
  let want=m.alive?outside(m)+(m.alarm>0?70:0):0;if(m.alarm>0)m.alarm-=dt
  for(let q=0;q<2&&count[m.slot]<want;q++){spare=(spare+1)%MAX;for(let z=0;z<MAX&&A.n[spare]>=0;z++)spare=(spare+1)%MAX;const i=spare;if(A.n[i]>=0)break;A.n[i]=m.slot;A.s[i]=m.alarm>0?4:3;A.t[i]=m.alarm>0?8+10*rnd():rnd()*4;A.x[i]=m.c[0]+(rnd()-.5)*30;A.y[i]=m.c[1]+(rnd()-.5)*30;A.a[i]=rnd()*6.28;A.f[i]=0;count[m.slot]++}
  m.over=count[m.slot]-want
 }
 for(let i=0;i<MAX;i++){
  const n=A.n[i];if(n<0)continue
  const m=mounds.find(q=>q.slot===n);if(!m){A.n[i]=-1;continue}
  A.t[i]+=dt;let x=A.x[i],y=A.y[i],a=A.a[i];const s=A.s[i],hx=m.c[0]-x,hy=m.c[1]-y,hd=hyp(hx,hy)
  if(s===3){if(m.over>0){A.n[i]=-1;m.over--;continue}if(A.t[i]>4){A.s[i]=0;A.t[i]=0;A.a[i]=A.f[i]?a+Math.PI+(rnd()-.5)*.5:rnd()*6.28;A.f[i]=0}continue}
  let v=46
  if(s===4){v=75;a+=(rnd()-.5)*2.6;if(hd>230)a=Math.atan2(hy,hx)+(rnd()-.5);A.t[i]-=2*dt;if(A.t[i]<0){A.s[i]=2;A.t[i]=0}}
  else if(s===0){
   let goal=null,gd=95
   for(const f of foods){const d=hyp(f[0]-x,f[1]-y)-f[2];if(d<gd){gd=d;goal=[f[0],f[1],1,f[2]]}}
   for(const b of stations)if(b.at==='lawn'){const d=hyp(b.p[0]-x,b.p[1]-y)-24;if(d<gd&&(A.t[i]*7|0)%5!==0&&!(A.f[i]&4)){gd=d;goal=[b.p[0],b.p[1],2,24]}}
   if(goal){
    a=Math.atan2(goal[1]-y,goal[0]-x)+(rnd()-.5)*.5
    if(gd<6){if(goal[2]===1||rnd()<m.taste){A.s[i]=1;A.t[i]=0;A.f[i]=goal[2];a+=Math.PI}else{A.f[i]|=4;a+=Math.PI*(.6+.8*rnd())}}      // not every colony likes the bait: one that does not, walks on
   }else{
    const L=38,l=smell(n,x+Math.cos(a+.7)*L,y+Math.sin(a+.7)*L),c=smell(n,x+Math.cos(a)*L,y+Math.sin(a)*L),r=smell(n,x+Math.cos(a-.7)*L,y+Math.sin(a-.7)*L),top=Math.max(l,c,r)
    if(top>.12&&rnd()>.02){a+=(l===top?.32:r===top?-.32:0)*Math.min(1,dt*14)+(rnd()-.5)*.3;if(hd>60&&Math.cos(a-Math.atan2(-hy,-hx))<-.2)a+=Math.PI}
    else a+=(rnd()-.5)*.75+.05*Math.sin(Math.atan2(-hy,-hx)-a)
   }
   if(A.t[i]>75||hd>2300){A.s[i]=2;A.t[i]=0}
  }else{                                                      // home: ants keep track of which way the nest lies
   const h=Math.atan2(hy,hx);a+=clamp(wrap((h-a)/D)*D,-5*dt,5*dt)+(rnd()-.5)*.45
   if(s===1){const c=cellOf(x,y);if(c>=0)scent[n][c]=Math.min(6,scent[n][c]+dt*2.2*Math.exp(-A.t[i]/60))}
   if(hd<26){if(s===1){if((A.f[i]&3)===2)m.bait++;else m.food++}else A.f[i]=0;A.s[i]=3;A.t[i]=rnd()*2.5;A.a[i]=a;continue}
  }
  x+=Math.cos(a)*v*dt;y+=Math.sin(a)*v*dt
  if(x<LAWN.x0+20||x>LAWN.x1-20||y<LAWN.y0+20||y>2050){a+=Math.PI*.8;x=clamp(x,LAWN.x0+21,LAWN.x1-21);y=clamp(y,LAWN.y0+21,2049)}
  A.x[i]=x;A.y[i]=y;A.a[i]=a
 }
}
/** One day of a colony: below a quarter of its size it cannot feed itself any more and dwindles. what it carried home decides how it does. The bait works slowly, on the ants that share it. */
function dayPasses(){
 state.day++
 for(const m of mounds){
  if(!m.alive){m.bait=m.food=0;continue}
  const share=m.bait+m.food>0?m.bait/(m.bait+m.food):0;m.bait=m.food=0;m.dose+=(share-m.dose)*.3
  m.pop*=1+(m.pop>.25?.018*(1-m.pop):-.14)-.46*m.dose;if(m.pop<.05){m.alive=false;m.pop=0}
  else{const g=.35*m.pop;for(let j=0;j<GN;j++)for(let i=0;i<GN;i++){const q=j*GN+i,h=dome(hyp(i-(GN-1)/2,j-(GN-1)/2)*GC,m.R,m.H*Math.min(1,.4+m.pop*.6));if(h>m.h[q])m.h[q]+=(h-m.h[q])*g}m.dirty=true}
 }
}

function addMound(x,y,o={}){
 const slot=[0,1,2,3,4,5].find(k=>!mounds.some(m=>m.slot===k));if(slot===undefined)return null
 const R=95+38*rnd(),H=30+26*rnd(),m={slot,c:[x,y],R,H,h:new Float32Array(GN*GN),alive:true,pop:.85+.3*rnd(),size:.8+.35*rnd(),taste:rnd()<.24?.03:.55+.4*rnd(),dose:0,bait:0,food:0,alarm:0,dirty:true,found:false,name:0,station:null,counts:[],done:'',raked:false,...o}
 for(let j=0;j<GN;j++)for(let i=0;i<GN;i++)m.h[j*GN+i]=dome(hyp(i-(GN-1)/2+(rnd()-.5)*.5,j-(GN-1)/2+(rnd()-.5)*.5)*GC,R,H)*(.9+.2*rnd())
 scent[slot].fill(0);mounds.push(m);return m
}
const roomFor=(x,y)=>x>LAWN.x0+420&&x<LAWN.x1-300&&y>LAWN.y0+280&&y<800&&hyp(x-TRUNK[0],y-TRUNK[1])>430&&mounds.every(m=>hyp(m.c[0]-x,m.c[1]-y)>640)
function newYard(){
 mounds.length=0;A.n.fill(-1);for(const s of scent)s.fill(0);for(const s of stations){s.at='store';s.p=null;s.m=null}
 foods.length=0
 const n=2+Math.floor(rnd()*2.4);for(let k=0,t=0;k<n&&t<400;t++){const x=LAWN.x0+rnd()*4100,y=LAWN.y0+rnd()*2500;if(roomFor(x,y)){addMound(x,y);k++}}
 for(let k=0,t=0;k<3+Math.floor(rnd()*3)&&t<300;t++){const x=TRUNK[0]-1500*rnd()*rnd()-180,y=TRUNK[1]+(rnd()-.35)*1500;if(x>LAWN.x0+400&&y>LAWN.y0+120&&y<1000&&mounds.every(m=>hyp(m.c[0]-x,m.c[1]-y)>330)){foods.push([x,y,30,1,'apple']);k++}}
 foods.push([-1720,-650+300*rnd(),20,1,'flower'],[-1720,250+400*rnd(),20,1,'flower'],[350+500*rnd(),1420+200*rnd(),24,1,'crumbs'])
 for(let t=0;t<70;t+=.05)antsStep(.05)
 seen.fill(0);state.day=0;state.tally=[];showFoods()
}

// ---- what the robot has seen: a coarse map of the lawn
const SC=130,SX_=Math.ceil((LAWN.x1-LAWN.x0)/SC),SY_=Math.ceil((LAWN.y1-LAWN.y0)/SC),seen=new Uint8Array(SX_*SY_),SEE=520,HALF=38
const eyeAt=()=>{const b=bodyPose();return toWorld(b,[70,0])}
const inView=(x,y,r=SEE)=>{const e=eyeAt(),dx=x-e[0],dy=y-e[1],d=hyp(dx,dy);return d<r&&d>30&&Math.abs(wrap(Math.atan2(dy,dx)/D-sim.pose[2]))<HALF}
function lookAround(){
 const e=eyeAt()
 for(let j=0;j<SY_;j++)for(let i=0;i<SX_;i++){const q=j*SX_+i;if(seen[q])continue;const x=LAWN.x0+(i+.5)*SC,y=LAWN.y0+(j+.5)*SC;if(Math.abs(x-e[0])<SEE&&Math.abs(y-e[1])<SEE&&inView(x,y))seen[q]=1}
 for(const m of mounds)if(!m.found&&!m.raked&&inView(m.c[0],m.c[1],SEE+40)){m.found=true;m.name=1+Math.max(0,...mounds.map(q=>q.name));say('Found one: mound '+m.name+', about '+Math.round(m.R/5)+' cm across. It goes on the map.')}
}
const known=()=>mounds.filter(m=>m.found)

// ---- where the robot can go (rectangles: [cx, cy, heading, half length, half width])
const fixed=[[TRUNK[0],TRUNK[1],0,TRUNK[2]+20,TRUNK[2]+20],[(BED.x0+BED.x1)/2,(BED.y0+BED.y1)/2,0,(BED.x1-BED.x0)/2+20,(BED.y1-BED.y0)/2+20],[1180,1700,0,330,330],[STORE[0],STORE[1],0,200,95]]
const things=(o={})=>[...fixed,...mounds.filter(m=>m!==o.mound&&(m.alive||peak(m)>16)).map(m=>[...m.c,0,m.R*.82,m.R*.82]),...stations.filter(s=>s.at==='lawn'&&s!==o.station).map(s=>[...s.p,0,30,30]),...foods.filter(f=>f[4]==='apple').map(f=>[f[0],f[1],0,30,30])]
const away=(p,r)=>hyp(Math.max(0,Math.abs(p[0]-r[0])-r[3]),Math.max(0,Math.abs(p[1]-r[1])-r[4]))+Math.min(0,Math.max(Math.abs(p[0]-r[0])-r[3],Math.abs(p[1]-r[1])-r[4]))
const clearance=(p,T)=>{let d=Math.min(p[0]-LAWN.x0,LAWN.x1-p[0],p[1]-LAWN.y0,2100-p[1]);for(const r of T)d=Math.min(d,away(p,r));return d}
function fits(pose,T,margin=4){
 for(const x of [140,70,0,-70,-144])for(const y of [120,60,0,-60,-122])if((Math.abs(y)>100||Math.abs(x)>100||(x===0&&y===0))&&clearance(toWorld(pose,[x+Math.sign(x)*margin,y+Math.sign(y)*margin]),T)<0)return false
 for(const r of T)for(const [u,v] of [[0,0],[1,1],[1,-1],[-1,1],[-1,-1],[1,0],[-1,0],[0,1],[0,-1]]){const q=toBody(pose,[r[0]+u*r[3],r[1]+v*r[4]]);if(q[0]<138+margin&&q[0]>-142-margin&&Math.abs(q[1])<122+margin)return false}
 return true
}
const CELL=60,GX=Math.ceil((LAWN.x1-LAWN.x0)/CELL),GY=Math.ceil((2100-LAWN.y0)/CELL)
const cellAt=p=>[clamp(Math.floor((p[0]-LAWN.x0)/CELL),0,GX-1),clamp(Math.floor((p[1]-LAWN.y0)/CELL),0,GY-1)],midOf=(i,j)=>[LAWN.x0+(i+.5)*CELL,LAWN.y0+(j+.5)*CELL]
/** Shortest way from a to b with room for the robot (less close to both ends): points to pass, or null. Without b: the distances to everywhere. */
function way(a,b,T,rad=180){
 const all=!b;if(all)b=a
 const N=GX*GY,g=new Float32Array(N).fill(1e9),from=new Int32Array(N).fill(-1),done=new Uint8Array(N),open=[],[bi,bj]=cellAt(b),[ai,aj]=cellAt(a),room=new Float32Array(N).fill(-1e3)
 const cost=n=>{const p=midOf(n%GX,Math.floor(n/GX));if(room[n]===-1e3)room[n]=clearance(p,T);const c=room[n];if(c>=rad+60)return 1;if(c>=rad)return 1.4;const e=Math.min(hyp(p[0]-a[0],p[1]-a[1]),hyp(p[0]-b[0],p[1]-b[1]));return e<260&&c>110?5:e<130?12:0}
 const push=(n,f)=>{open.push([f,n]);let k=open.length-1;while(k){const q=k-1>>1;if(open[q][0]<=open[k][0])break;[open[q],open[k]]=[open[k],open[q]];k=q}}
 const pop=()=>{const t=open[0],l=open.pop();if(open.length){open[0]=l;let k=0;for(;;){let c=2*k+1;if(c>=open.length)break;if(c+1<open.length&&open[c+1][0]<open[c][0])c++;if(open[k][0]<=open[c][0])break;[open[c],open[k]]=[open[k],open[c]];k=c}}return t}
 const s=aj*GX+ai,t=bj*GX+bi;g[s]=0;push(s,0)
 while(open.length){const [,n]=pop();if(done[n])continue;done[n]=1;if(n===t&&!all)break;const i=n%GX,j=Math.floor(n/GX)
  for(const [di,dj,l] of [[1,0,1],[-1,0,1],[0,1,1],[0,-1,1],[1,1,1.414],[1,-1,1.414],[-1,1,1.414],[-1,-1,1.414]]){const x=i+di,y=j+dj;if(x<0||y<0||x>=GX||y>=GY)continue;const m=y*GX+x;if(done[m])continue;const c=m===t&&!all?1:cost(m);if(!c)continue;const d=g[n]+l*c;if(d<g[m]){g[m]=d;from[m]=n;push(m,all?d:d+hyp(x-bi,y-bj))}}
 }
 if(all)return p=>{const [i,j]=cellAt(p);return g[j*GX+i]*CELL}
 if(!done[t])return null
 const pts=[];for(let n=t;n!==s&&n>=0;n=from[n])pts.push(midOf(n%GX,Math.floor(n/GX)));pts.reverse();if(pts.length)pts[pts.length-1]=b.slice(0,2);else pts.push(b.slice(0,2))
 const free=(u,v)=>{const q=Math.ceil(hyp(v[0]-u[0],v[1]-u[1])/50);for(let e=0;e<=q;e++){const w=[u[0]+(v[0]-u[0])*e/q,u[1]+(v[1]-u[1])*e/q];if(clearance(w,T)<Math.min(rad,Math.max(40,Math.min(clearance(u,T),clearance(v,T)))))return false}return true}
 const out=[];let p=a.slice(0,2),k=0;while(k<pts.length){let m=k;for(let q=Math.min(pts.length-1,k+45);q>k;q--)if(free(p,pts[q])){m=q;break}out.push(pts[m]);p=pts[m];k=m+1}
 return out
}
function* go(to,T,top=100,until=null){
 for(let n=0;n<60;n++){
  const w=way(sim.pose,to,T());if(!w)return false
  let t=0,k=0
  while(k<w.length&&t<1.5){
   if(until&&until()){sim.order=[0,0,0];return 'stopped'}
   const last=k===w.length-1,p=w[k],d=hyp(p[0]-sim.pose[0],p[1]-sim.pose[1]);if(d<(last?8:40)){k++;continue}
   const a=Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D,far=d>150||!last,da=wrap((far?a:to[2]??a)-sim.pose[2]),v=Math.min(top,d*2.4+8)*(far?Math.max(0,Math.cos(clamp(da*1.3,-90,90)*D)):1),e=(a-sim.pose[2])*D
   sim.order=P3.rein([v*Math.cos(e),v*Math.sin(e),clamp(da*2.2,-55,55)]);t+=TICK;yield
  }
  if(k>=w.length){if(to[2]===undefined){sim.order=[0,0,0];return true}yield* P3.walk(to,60,4,2.5);return true}
 }
 return false
}

// ---- the claw, the stations and the rake
const GRIPP=[65.2,0,12],LEAN=P3.leanFor(0,legs.map((_,i)=>home(i))),PARKQ=[65,104,-60],PARK=[49.6,0,104.3],HANG=38      // a station hangs upright from the claw by its wire handle: the grip is HANG above its base
const Q_CRADLE=[40,112,-72,15],Q_OPEN=[40,112,-72,24],Q_LIFT=[40,104,-64,15],HOE=[125,0,5]                             // the rake lies in a cradle on the left of the tray; HOE: the middle of its blade in the shin's frame
const hold={station:null,rake:false}
const clawAt=()=>at(P3.legFrames()[0][2],GRIPP),hoeAt=()=>at(P3.legFrames()[0][2],HOE)
const poseFor=(p,a,b)=>{const w=toWorld([0,0,a],b);return [p[0]-w[0],p[1]-w[1],a]}
const reachTo=(p,claw)=>P3.reach(0,back(P3.robotBase(),p),GRIPP,claw,-90,-150,-8)
function* armUp(pose){yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(pose,LEAN)));yield* P3.wait(.12)}
function* handTo(p,claw,rate=180){const q=reachTo(p,claw);if(!q)return false;yield* P3.armVia(q,rate);return true}
function* handLine(p,claw,speed=90){
 const a=clawAt(),L=len(sub(p,a)),T=Math.max(.1,L/speed),c0=sim.arm.q[3];let ok=true
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=reachTo(add(a,scl(sub(p,a),u)),c0+(claw-c0)*u);if(q&&Math.max(...q.slice(0,3).map((v,k)=>Math.abs(v-sim.arm.q[k])))<9)sim.arm={...sim.arm,q};else ok=false;yield}
 return ok
}
/** Where to stand so that the claw can be at p. near: prefer coming from this side. */
function standAt(p,T){
 const walk=way(sim.pose,null,T);let best=null
 for(let h=0;h<360;h+=20)for(const b of [[140,20],[134,16],[146,34],[150,42]]){
  const pose=poseFor(p,h,b),z=HANG+land(p[0],p[1])-land(pose[0],pose[1])
  if(![z,z+30].every(v=>P3.reach(0,[b[0]-LEAN[0],b[1]-LEAN[1],v-set.height],GRIPP,40,-90,-150,-8))||!fits(pose,T))continue
  const d=walk(pose);if(d>1e8)continue;if(!best||d<best.d)best={pose,d}
 }
 return best&&best.pose
}
function* fetch_(s){                                       // station s, wherever it stands, goes onto the tray
 const p=s.at==='store'?storeSpot(s.k):s.p,T=()=>things({station:s}),pose=s.at==='store'?poseFor(p,-180+180+90-180,[140,20]):standAt(p,T())
 const stand_=s.at==='store'?storePose(s.k):pose;if(!stand_)return false
 if(!(yield* go(stand_,s.at==='store'?()=>T().filter(r=>r[0]!==STORE[0]):T)))return false
 yield* P3.walk(stand_,50,2.5,1.2);yield* armUp(stand_)
 const z=ground(...p)+HANG+(s.at==='store'?STOREZ:0),q=[p[0],p[1],z]
 yield* handTo(add(q,[0,0,26]),45);yield* handLine(q,45,80);yield* P3.arm([...sim.arm.q.slice(0,3),16],200);s.at='claw';hold.station=s;if(s.m)s.m.station=null
 yield* handLine(add(q,[0,0,42]),16,110);yield* P3.armVia([PARKQ[0],PARKQ[1]-6,PARKQ[2]+6,16],150);yield* P3.arm([...PARKQ,16],90);s.at='tray';yield* P3.arm([...PARKQ,40],200);yield* P3.plantLeg();return true
}
function* putDown(s,p,m){
 const T=()=>things(),toStore=p===null,pose=toStore?storePose(s.k):standAt(p,T());if(!pose)return false
 if(toStore)p=storeSpot(s.k)
 if(!(yield* go(pose,toStore?()=>T().filter(r=>r[0]!==STORE[0]):T)))return false
 yield* P3.walk(pose,50,2.5,1.2);yield* armUp(pose);yield* P3.armVia([...PARKQ,40],200);yield* P3.arm([...PARKQ,16],200);s.at='claw'
 const q=[p[0],p[1],ground(...p)+HANG+(toStore?STOREZ:0)]
 yield* handTo(add(q,[0,0,30]),16,130);yield* handLine(q,16,70);s.p=p.slice();s.at=toStore?'store':'lawn';s.m=toStore?null:m;hold.station=null;if(m&&!toStore){m.station=s;m.since=state.day}
 yield* P3.arm([...sim.arm.q.slice(0,3),45],200);yield* handLine(add(q,[0,0,32]),45,110);yield* P3.plantLeg();const b=toWorld(sim.pose,[-70,0]);yield* P3.walk([b[0],b[1],sim.pose[2]],70,6,4);return true
}
const STOREZ=16,storeSpot=k=>[STORE[0]-120+k*80,STORE[1]-52],storePose=k=>poseFor(storeSpot(k),90,[140,20])
const peak=m=>{let h=0;for(const v of m.h)if(v>h)h=v;return h}
/** The blade moves through the soil from a to b: what stands higher than its lower edge is carried along and left ahead of it. Then steep places slump. */
function scrape(m,p,d,low){
 const wide=34,h=m.h,mid=(GN-1)/2
 for(let j=0;j<GN;j++)for(let i=0;i<GN;i++){
  const x=m.c[0]+(i-mid)*GC-p[0],y=m.c[1]+(j-mid)*GC-p[1],al=x*d[0]+y*d[1],ac=-x*d[1]+y*d[0];if(Math.abs(al)>8||Math.abs(ac)>wide)continue
  const q=j*GN+i,ex=h[q]-low;if(ex<=0)continue
  const u=clamp(Math.round(i+d[0]*1.7),0,GN-1),v=clamp(Math.round(j+d[1]*1.7),0,GN-1),t=v*GN+u;if(t===q)continue;h[q]-=ex*.8;h[t]+=ex*.8
 }
}
function slump(m){const h=m.h,k=GC*.62;for(let j=1;j<GN-1;j++)for(let i=1;i<GN-1;i++){const q=j*GN+i;for(const t of [q+1,q-1,q+GN,q-GN]){const e=h[q]-h[t]-k;if(e>0){h[q]-=e*.25;h[t]+=e*.25}}}m.dirty=true}
const FLAT=15
/** The highest soil of a mound, or the highest within reach of the arm: [x, y, height]. */
function top_(m,ok=null){const mid=(GN-1)/2;let b=null;for(let j=1;j<GN-1;j++)for(let i=1;i<GN-1;i++){const h=m.h[j*GN+i];if(b&&h<=b[2])continue;const p=[m.c[0]+(i-mid)*GC,m.c[1]+(j-mid)*GC,h];if(!ok||ok(p))b=p}return b}
/** Rake a mound flat. Every stroke starts at the highest soil within reach and ends where it is lowest, the blade rising so that it spreads; then a step to the next place. */
function* rake(m){
 m.strokes=0;let dull=0
 for(let side=0;side<32&&peak(m)>FLAT&&dull<10;side++){
  const t=top_(m),T=things({mound:m}),me=Math.atan2(sim.pose[1]-t[1],sim.pose[0]-t[0])/D;let pose=null,best=1e9
  for(let a=0;a<360;a+=20)for(const b of [[200,45],[192,70],[205,20]]){
   const q=poseFor(t,a+180,b);let under=0;for(const [x,y] of [[113,97],[113,-97],[-113,97],[-113,-97],[60,0],[0,0]]){const w=toWorld(q,[x,y]);under=Math.max(under,soilAt(m,w[0],w[1]))}
   if(under>19||clearance(q,T)<130||!fits(q,T,0))continue
   const w=toWorld(q,[150,b[1]]),c=soilAt(m,w[0],w[1])*3+Math.abs(wrap(a-me))*.25+rnd()*20+(dull?rnd()*60:0);if(c<best){best=c;pose=q}
  }
  if(!pose){dull++;continue}
  const h0=peak(m),near=hyp(pose[0]-sim.pose[0],pose[1]-sim.pose[1])<170&&Math.abs(wrap(pose[2]-sim.pose[2]))<45
  if(!near&&!(yield* go(pose,()=>[...things({mound:m}),...(h0>24?[[...m.c,0,50,50]]:[])]))&&!(yield* go(pose,()=>things({mound:m})))){dull++;continue}
  yield* P3.walk(pose,55,5,3);yield* P3.freeLeg(0);yield* P3.armVia(Q_OPEN,260);yield* P3.arm(Q_CRADLE,180);hold.rake=true;yield* P3.arm(Q_LIFT,220)
  const skip=[],M=()=>P3.robotBase(),pt=(w,z)=>P3.reach(0,back(M(),[w[0],w[1],z]),HOE,15,-62,-150,40)
  for(let k=0;k<9;k++){
   const B=p=>toBody(sim.pose,p),tp=top_(m,p=>{const b=B(p);return !skip.some(q=>hyp(q[0]-p[0],q[1]-p[1])<30)&&b[0]>150&&b[0]<222&&b[1]>-45&&b[1]<135&&!!pt(p,land(p[0],p[1])+7)});if(!tp||tp[2]<FLAT)break
   let dir=null,low=1e9;for(let a=0;a<360;a+=20){const d=[Math.cos(a*D),Math.sin(a*D)];let s=0,far=0;for(let r=30;r<=100;r+=14){const p=[tp[0]+d[0]*r,tp[1]+d[1]*r];if(!pt(p,land(p[0],p[1])+12)||hyp(p[0]-m.c[0],p[1]-m.c[1])>Math.max(185,hyp(tp[0]-m.c[0],tp[1]-m.c[1])-r*.5))break;far=r;s+=soilAt(m,p[0],p[1])}if(far<58)continue;const c=s/(far/14)-far*.05;if(c<low){low=c;dir=[d,far]}}
   if(!dir){skip.push(tp);continue}
   const [d,L]=dir,a=[tp[0]-d[0]*16,tp[1]-d[1]*16],zb=land(...a);let q0=pt(a,zb+8)||pt(tp,land(tp[0],tp[1])+7),hi=pt(a,zb+tp[2]+34)||pt(tp,zb+tp[2]+30)||pt(tp,zb+tp[2]+20)
   if(!q0)break
   if(hi)yield* P3.armVia(hi,300);yield* P3.arm(q0,260)
   for(let s=0,n=0;s<L+16;s+=190*TICK,n++){
    const p=[a[0]+d[0]*s,a[1]+d[1]*s],q=pt(p,land(...p)+8+11*clamp((s-22)/(L-6),0,1));if(q&&Math.max(...q.slice(0,3).map((v,j)=>Math.abs(v-sim.arm.q[j])))<9)sim.arm={...sim.arm,q}
    if(n%5===0){const h=hoeAt();scrape(m,h,d,Math.max(3,h[2]-land(h[0],h[1])-4));if(n%10===0)slump(m)}yield
   }
   m.strokes++;for(let n=0;n<4;n++)slump(m)
   const c=hoeAt(),up=pt(c,c[2]+36)||pt(c,c[2]+22);if(up)yield* P3.armVia(up,320)
  }
  yield* P3.armVia(Q_LIFT,260);yield* P3.arm(Q_CRADLE,180);hold.rake=false;yield* P3.arm(Q_OPEN,180);yield* P3.plantLeg()
  dull=peak(m)<h0-.8?0:dull+1
 }
 const bk=toWorld(sim.pose,[-70,0]);yield* P3.walk([bk[0],bk[1],sim.pose[2]],70,6,4)
 return peak(m)<=21
}

// ---- the job
const state={busy:false,time:0,day:0,lapse:0,what:'Waiting',stage:-1,said:'',looking:false,rate:null,tally:[],log:[]}
const say=t=>{const e=$('#task');if(state.said!==t){state.said=t;if(e)e.textContent=t}}
const STEPS=['Walk the lawn. Where ants carry food, follow them home','Put every mound on the map','Set a closed bait station beside each trail','Wait. Come back every few days and count the ants','No ants left: collect the station','Rake the empty mound flat, and report']
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':k<n?'done':''})}
/** Do the ants the robot sees walk to a mound it does not know yet? Returns where they are and which way the loaded ones go. */
function newTrail(){
 let x=0,y=0,c=0,s=0,n=0
 for(let i=0;i<MAX;i++){
  if(A.n[i]<0||A.s[i]!==1||!inView(A.x[i],A.y[i]))continue
  const a=A.a[i],ok=known().some(m=>{const dx=m.c[0]-A.x[i],dy=m.c[1]-A.y[i],al=dx*Math.cos(a)+dy*Math.sin(a),ac=Math.abs(-dx*Math.sin(a)+dy*Math.cos(a));return al>-60&&ac<140+al*.3});if(ok)continue
  x+=A.x[i];y+=A.y[i];c+=Math.cos(a);s+=Math.sin(a);n++
 }
 return n>=2&&hyp(c,s)/n>.6?{p:[x/n,y/n],a:Math.atan2(s,c)}:null
}
function* followTrail(){
 state.what='Following a trail';say('Ants carrying food: they are on their way home. Walking along beside them.')
 const n0=known().length;let lost=0,dir=null
 for(let n=0;n<26&&known().length===n0;n++){
  const t=newTrail();if(t){dir=t.a;lost=0}else if(++lost>2||dir===null)break
  const e=t?t.p:toWorld(sim.pose,[60,0]),side=(e[0]-sim.pose[0])*-Math.sin(dir)+(e[1]-sim.pose[1])*Math.cos(dir)>0?-1:1,to=[e[0]+Math.cos(dir)*150-Math.sin(dir)*side*150,e[1]+Math.sin(dir)*150+Math.cos(dir)*side*150]
  if(clearance(to,things())<150){const m=yield* go([...e,dir/D],()=>things(),80,()=>known().length>n0||clearance(sim.pose,things())<120);if(!m)break;continue}
  yield* go([...to,dir/D+side*-22],()=>things(),90,()=>known().length>n0)
 }
 return known().length>n0
}
function* patrol(){
 phase(0);state.looking=true;let quiet=0
 for(let n=0;n<90;n++){
  state.what='Looking for ants';say('Walking over the lawn and looking for ants.')
  const walk=way(sim.pose,null,things());let best=null
  for(let j=0;j<SY_;j++)for(let i=0;i<SX_;i++)if(!seen[j*SX_+i]){const p=[LAWN.x0+(i+.5)*SC,LAWN.y0+(j+.5)*SC];let d=1e9;const c=clearance(p,things());if(c<170){seen[j*SX_+i]=c<60?1:0;if(c<60)continue}
   let more=0;for(let v=-2;v<=2;v++)for(let u=-2;u<=2;u++){const a=i+u,b=j+v;if(a>=0&&b>=0&&a<SX_&&b<SY_&&!seen[b*SX_+a])more++}
   for(const [u,v] of [[0,0],[300,0],[-300,0],[0,300],[0,-300],[220,220],[-220,220],[220,-220],[-220,-220]]){const q=[p[0]+u,p[1]+v],w=walk(q);if(w<1e8&&clearance(q,things())>175&&w+(u||v?120:0)<d){d=w+(u||v?120:0);if(!best||d-more*22<best.d)best={d:d-more*22,q,p}}}}
  if(!best)break
  const a=Math.atan2(best.p[1]-best.q[1],best.p[0]-best.q[0])/D,same=best.p[0]===best.q[0]&&best.p[1]===best.q[1],q0=seen.reduce((s,v)=>s+v,0)
  const r=yield* go(same?best.q:[...best.q,a],()=>things(),110,()=>quiet<7&&!!newTrail())
  if(r==='stopped'){while(!P3.still())yield;if(!(yield* followTrail()))quiet++}
  else{const [i,j]=[Math.floor((best.p[0]-LAWN.x0)/SC),Math.floor((best.p[1]-LAWN.y0)/SC)];if(!r||seen.reduce((s,v)=>s+v,0)===q0)seen[j*SX_+i]=1}
 }
 state.looking=false
}
/** The busiest place on the trails of a mound, some way out from it. */
function trailSpot(m,dist){
 let best=null
 for(let k=0;k<36;k++){const a=k*10*D;let s=0;for(const r of [dist-70,dist,dist+70])s+=Math.min(3,smell(m.slot,m.c[0]+Math.cos(a)*r,m.c[1]+Math.sin(a)*r));const p=[m.c[0]+Math.cos(a)*dist-Math.sin(a)*48,m.c[1]+Math.sin(a)*dist+Math.cos(a)*48];if(clearance(p,things())<70||p[1]>1120)continue;if(!best||s>best.s)if(standAt(p,things()))best={s,p,a}}
 return best&&best.p
}
/** Counts the ants that come past a place while the robot stands beside it. */
function* countAnts(m){
 const p=m.c;state.what='Counting ants'
 const a=Math.atan2(sim.pose[1]-p[1],sim.pose[0]-p[0]);let to=null
 for(const d of [0,.5,-.5,1,-1,1.6,-1.6,2.3,-2.3,3.1]){const q=[p[0]+Math.cos(a+d)*350,p[1]+Math.sin(a+d)*350,(a+d)/D+180];if(fits(q,things(),0)&&clearance(q,things())>140&&way(sim.pose,q,things())){to=q;break}}
 if(to)yield* go(to,()=>things(),105)
 A.seen.fill(0);let n=0,T=10
 for(let t=0,k=0;t<T;t+=TICK,k++){if(k%8===0)for(let i=0;i<MAX;i++)if(A.n[i]>=0&&A.s[i]!==3){const d=hyp(A.x[i]-p[0],A.y[i]-p[1]);if(d<m.R+45&&!A.seen[i]){A.seen[i]=1;n++}else if(d>m.R+110)A.seen[i]=0}state.rate=Math.round(n*60/Math.max(3,t));if(!n&&T===10&&t>9.9){T=40;say('No ants in ten seconds. Watching mound '+m.name+' for half a minute more, to be sure.')}yield}
 state.rate=Math.round(n*60/T);m.counts.push([state.day,state.rate]);table();return state.rate
}
function* passDays(n){
 state.what='Days go by';sim.order=[0,0,0]
 for(let d=0;d<n;d++){for(let t=0;t<2.2;t+=TICK){state.lapse=t/2.2;yield}state.lapse=0;dayPasses()}
}
const rest=function*(){yield* go(REST,()=>things(),110)}
function* bait(m,dist){                                    // take a station from the store and set it beside the trail of m
 const s=stations.find(q=>q.at==='store');if(!s)return false
 state.what='Fetching a station';say('Fetching a closed bait station for mound '+m.name+' from the patio.');if(!(yield* fetch_(s)))return false
 return yield* setNear(s,m,dist)
}
function* setNear(s,m,dist){
 const p=trailSpot(m,dist)||trailSpot(m,dist+110)||trailSpot(m,dist-60);if(!p){state.log.push('no place for a station');yield* putDown(s,null);return false}
 state.what='Setting the station';say('Setting the station beside the trail to mound '+m.name+', not on the mound. The ants go in and carry the bait home themselves.');return yield* putDown(s,p,m)
}
const open_=()=>known().filter(m=>!m.done)
function* job(){
 state.busy=true;state.log=[];yield* settle()
 if(open_().every(m=>m.station)||!known().length||seen.reduce((s,v)=>s+v,0)<seen.length*.8)yield* patrol()
 phase(1);if(!known().length){yield* rest();state.busy=false;state.what='Done';phase(-1);say('No mounds found. Click the lawn to add one.');return}
 say(open_().length+(open_().length===1?' mound':' mounds')+' on the map.');yield* P3.wait(.6);phase(2)
 for(const m of open_())if(!m.station){if(!m.counts.length){say('Counting the ants at mound '+m.name+' first, to compare with later.');yield* countAnts(m)}if(!stations.some(s=>s.at==='store')){m.done='no station';continue}if(!(yield* bait(m,330)))m.done='no place'}
 for(let round=0;round<9;round++){
  const left=open_();if(!left.length)break
  phase(3);say('Now it has to wait: the bait works slowly, inside the nest.');yield* rest();const n=round?5:4;say(n+' days go by. Time runs faster here.');yield* passDays(n)
  for(const m of left){
   say('Day '+state.day+'. Counting the ants at mound '+m.name+'.');const c=yield* countAnts(m),first=Math.max(1,m.counts[0][1]),prev=m.counts[m.counts.length-2][1],days=state.day-m.since
   if(c===0&&(m.zero=(m.zero||0)+1)>1){                              // none left
    phase(4);say('No ants to speak of at mound '+m.name+'. Collecting the station.');state.what='Collecting the station'
    const s=m.station;if(s&&(yield* fetch_(s)))yield* putDown(s,null)
    phase(5);state.what='Raking';say('Raking the empty mound '+m.name+' flat, so that the grass can grow back.');const ok=yield* rake(m);m.done='empty';m.raked=ok;table()
   }else if(c>0&&(m.zero=0,days>=9)&&c>first*.62){
    if(!m.moved){m.moved=true;state.what='Moving the station';say('Mound '+m.name+' is hardly shrinking. Moving the station closer to the nest.');const s=m.station;if(yield* fetch_(s)){yield* setNear(s,m,245);if(m.taste<.2&&rnd()<.35)m.taste=.5}}
    else{say('Mound '+m.name+' is hardly shrinking. Taking the station back; this one needs a different bait, or advice.');state.what='Collecting the station';const s=m.station;if(yield* fetch_(s))yield* putDown(s,null);m.done='refused';table()}
   }else if(round===8){const s=m.station;if(s&&(yield* fetch_(s)))yield* putDown(s,null);m.done='unfinished';table()}
  }
 }
 for(const m of known())if(m.station){const s=m.station;if(yield* fetch_(s))yield* putDown(s,null)}
 yield* rest();state.busy=false;state.what='Done';phase(6)
 const e=known().filter(m=>m.done==='empty'),o=known().filter(m=>m.done&&m.done!=='empty')
 const dark=1-seen.reduce((s,v)=>s+v,0)/seen.length
 say('Day '+state.day+'. '+e.length+' of the '+known().length+' mounds it found '+(e.length===1?'is':'are')+' empty'+(!e.length?'.':e.every(m=>m.raked)?' and raked flat.':', but not all could be raked quite flat.')+(o.length?' It still counted ants at mound '+o.map(m=>m.name).sort().join(' and ')+': '+(o.some(m=>m.done==='refused')?'too few of the ants there take this bait. It is marked on the map for you.':'not finished. It is on the map.'):' All stations are back on the patio.')+(dark>.12?' It could not look at '+Math.round(dark*100)+'% of the lawn.':''))
}
/** The other way: rake a mound that is lived in, and see what that does. */
function* justRake(){
 state.busy=true;yield* settle();phase(-1)
 const m=mounds.filter(q=>q.alive&&!q.station).sort((a,b)=>hyp(a.c[0]-sim.pose[0],a.c[1]-sim.pose[1])-hyp(b.c[0]-sim.pose[0],b.c[1]-sim.pose[1]))[0]
 if(!m){state.busy=false;state.what='Waiting';say('There is no lived-in mound without a station. Click the lawn to add one.');return}
 state.what='Raking';say('What happens if it only rakes? Walking to the nearest mound.');m.alarm=60;m.old=null;if(!m.found){m.found=true;m.name=1+Math.max(0,...mounds.map(q=>q.name))}
 yield* rake(m);say('It looks solved. But the colony is under the ground, not in the heap, and now it is upset: some kinds bite or sting.');yield* rest();say('4 days go by.')
 for(let t=0;t<200;t++){const a=rnd()*6.28,x=m.c[0]+Math.cos(a)*330,y=m.c[1]+Math.sin(a)*330;if(x>LAWN.x0+420&&x<LAWN.x1-300&&y>LAWN.y0+280&&y<850&&mounds.every(q=>q===m||hyp(q.c[0]-x,q.c[1]-y)>420)&&foods.every(f=>hyp(f[0]-x,f[1]-y)>230)){m.old=m.c;const flat=[...m.h];scars.push({c:m.c.slice(),h:Float32Array.from(flat)});m.c=[x,y];m.h.fill(0);scent[m.slot].fill(0);break}}
 yield* passDays(4);m.found=false;m.name=0;m.counts=[];state.busy=false;state.what='Done';table();say('Four days later the same colony has built '+(m.old?'a new mound a step away':'its mound up again')+'. Raking first only moves the problem. Press Deal with the ants for the way that has a chance.')
}
const scars=[]
function* settle(){                                          // from wherever a routine was stopped: tools away, four feet down
 sim.order=[0,0,0];state.lapse=0;state.looking=false
 if(sim.arm){
  if(hold.rake){yield* P3.armVia(Q_LIFT,200);yield* P3.arm(Q_CRADLE,150);hold.rake=false;yield* P3.arm(Q_OPEN,150)}
  const s=stations.find(q=>q.at==='claw');if(s){yield* P3.armVia([...PARKQ,16],150);s.at='tray';hold.station=null;yield* P3.arm([...PARKQ,40],200)}
  yield* P3.plantLeg()
 }else if(sim.leanAim)yield* P3.lean(null)
 const s=stations.find(q=>q.at==='tray');if(s&&state.busy&&state.what!=='Stopping')yield* putDown(s,null)
}
function* halt(){state.what='Stopping';yield* settle();state.busy=false;state.what='Stopped';phase(-1);say('Stopped. It stands on four feet'+(stations.some(s=>s.at==='tray')?' with a station on its tray':'')+'. Press Deal with the ants and it goes on.')}

// ---- every tick
let antTime=0,frame_=0
app.tick=dt=>{
 if(state.busy)state.time+=dt
 antTime+=dt*(state.lapse?9:1);let guard=0;while(antTime>1/24&&guard++<12){antTime-=1/24;antsStep(1/24)}
 if(state.looking&&++frame_%24===0)lookAround()
 // the robot follows the slope it stands on: nose up or down, and left side up or down
 const f=sim.feet.map(p=>ground(p[0],p[1])),nose=Math.atan2((f[0]+f[1]-f[2]-f[3])/2,226)/D,left=Math.atan2((f[0]+f[2]-f[1]-f[3])/2,195)/D,k=1-Math.exp(-dt/.12)
 tilt[0]+=(nose-tilt[0])*k;tilt[1]+=(left-tilt[1])*k;sim.tilt=[clamp(tilt[0],-9,9),clamp(tilt[1],-9,9)]
}
const tilt=[0,0]

// ---- drawing
const look={mounds:[],st:[],food:[]}
function blades(count){                                     // short grass: one thin triangle a blade
 const tones=['#5f8f3f','#6f9e48','#557f3a','#86a957'];const G=tones.map(()=>({p:[],n:[],i:[]}))
 for(let k=0;k<count;k++){
  const x=LAWN.x0+rnd()*(LAWN.x1-LAWN.x0),y=LAWN.y0+rnd()*(LAWN.y1-LAWN.y0);if(x<BED.x1+20&&y>BED.y0-20&&y<BED.y1+20)continue
  const g=G[Math.floor(rnd()*4)],z=land(x,y),h=11+15*rnd(),a=rnd()*6.28,w=1.9+rnd()*1.4,o=g.p.length/3,lx=(rnd()-.5)*13,ly=(rnd()-.5)*13
  g.p.push(x-Math.cos(a)*w,y-Math.sin(a)*w,z-2,x+Math.cos(a)*w,y+Math.sin(a)*w,z-2,x+lx,y+ly,z+h);for(let q=0;q<3;q++)g.n.push(lx*.03,ly*.03,1);g.i.push(o,o+1,o+2)
 }
 G.forEach((g,k)=>put(g,{color:tones[k],cast:false,shine:.02}))
}
const patch=new Float32Array(0)
function soilMesh(h,c){
 const p=new Float32Array(GN*GN*3),mid=(GN-1)/2;for(let j=0;j<GN;j++)for(let i=0;i<GN;i++){const q=j*GN+i,x=c[0]+(i-mid)*GC,y=c[1]+(j-mid)*GC,v=h[q],edge=i===0||j===0||i===GN-1||j===GN-1;p[3*q]=x;p[3*q+1]=y;p[3*q+2]=land(x,y)+(v>1.2&&!edge?v+(v>4?((i*7+j*13)%5)*.7:0):-6)}
 return {p,n:P3.normals(p,SOILI)}
}
const SOILI=[];for(let j=0;j<GN-1;j++)for(let i=0;i<GN-1;i++){const a=j*GN+i;SOILI.push(a,a+1,a+GN,a+1,a+GN+1,a+GN)}
function antMesh(){                                          // an ant: two flat drops for a body and six legs' worth of nothing; what it carries is a separate dot
 const one=(P,I,x,y,z,a,l,w)=>{const c=Math.cos(a),s=Math.sin(a),o=P.length/3;for(const [u,v,h] of [[-1,0,1],[-.55,.8,1.5],[-.15,.12,2],[.3,.6,1.6],[.95,0,1.4],[.3,-.6,1.6],[-.15,-.12,2],[-.55,-.8,1.5],[-.5,0,4],[.35,0,3.6]])P.push(x+c*u*l-s*v*w,y+s*u*l+c*v*w,z+h);I.push(o,o+7,o+8,o+7,o+6,o+8,o+6,o+2,o+8,o+2,o+1,o+8,o+1,o,o+8,o+2,o+6,o+9,o+6,o+5,o+9,o+5,o+4,o+9,o+4,o+3,o+9,o+3,o+2,o+9)}
 const P=[],I=[],F=[],J=[],B=[],K=[],near=view.dist>2600?1.45:1
 for(let i=0;i<MAX;i++){
  if(A.n[i]<0||A.s[i]===3)continue
  const x=A.x[i],y=A.y[i],z=ground(x,y)+4;one(P,I,x,y,z,A.a[i],6.6*near,3*near)
  if(A.s[i]===1){const [Q,L]=(A.f[i]&3)===2?[B,K]:[F,J],o=Q.length/3,u=x+Math.cos(A.a[i])*8*near,v=y+Math.sin(A.a[i])*8*near,r=3.4*near;Q.push(u-r,v,z+3,u+r,v,z+3,u,v-r,z+3,u,v+r,z+3,u,v,z+3+r,u,v,z+3-r);L.push(o,o+2,o+4,o+2,o+1,o+4,o+1,o+3,o+4,o+3,o,o+4)}
 }
 return [[P,I],[F,J],[B,K]]
}
const STATION=()=>({tub:merge([cylinder([0,0,0],[0,0,17],25,24),cylinder([0,0,17],[0,0,20],21,24)]),holes:merge([0,1,2,3,4,5].map(k=>{const a=k*60*D;return cylinder([Math.cos(a)*22,Math.sin(a)*22,5],[Math.cos(a)*25.4,Math.sin(a)*25.4,5],3.6,8)})),wire:tube([[-17,0,19],[-15,0,30],[-7,0,37],[0,0,38.5],[7,0,37],[15,0,30],[17,0,19]],1.5,6)})
function build(){
 // ground
 {const p=[],i=[],st=70,nx=Math.ceil(11000/st),ny=Math.ceil(6200/st);for(let b=0;b<=ny;b++)for(let a=0;a<=nx;a++){const x=-5500+a*st,y=Math.min(1192,-5000+b*st);p.push(x,y,land(x,y)-.5)}for(let b=0;b<ny;b++)for(let a=0;a<nx;a++){const o=b*(nx+1)+a;i.push(o,o+1,o+nx+1,o+1,o+nx+2,o+nx+1)}put({p,n:P3.normals(p,i),i},{color:'#6b8c44',grain:[.02,.02,.02],cast:false,shine:0})}
 put(box([-9000,-9000,-60],[9000,9000,-40]),{color:'#7c9a55',cast:false,shine:0})
 blades(live?26000:0)
 // patio of stone slabs, and the house behind it
 const tone=['#b9b2a4','#c3bcae','#aea797'].map(c=>({c,g:[]}));for(let r=0;r<3;r++)for(let x=-2700-(r%2)*230;x<2700;x+=470)tone[Math.floor(rnd()*3)].g.push(roundBox([x+4,PATIO.y0+r*320+4,-30],[x+466,PATIO.y0+r*320+316,PATIO.h],4,2))
 put(box([-2800,PATIO.y0,-40],[2800,PATIO.y1+20,PATIO.h-7]),{color:'#87806f',cast:false});for(const t of tone)put(merge(t.g),{color:t.c,grain:[.03,.03,.03],shine:.02})
 put(box([-2800,PATIO.y1,0],[2800,PATIO.y1+160,2600]),{color:'#e6dccb',shine:0,cast:false,hide:e=>e[1]>PATIO.y1-20});put(box([-2800,PATIO.y1-10,0],[2800,PATIO.y1,190]),{color:'#a79c8b',shine:0,cast:false,hide:e=>e[1]>PATIO.y1-20})
 put(merge([box([-560,PATIO.y1-28,20],[-500,PATIO.y1,2150]),box([420,PATIO.y1-28,20],[480,PATIO.y1,2150]),box([-560,PATIO.y1-28,2090],[480,PATIO.y1,2150]),box([-64,PATIO.y1-22,20],[-16,PATIO.y1,2090]),box([-560,PATIO.y1-60,14],[480,PATIO.y1,48])]),{color:'#f6f3ea',cast:false,hide:e=>e[1]>PATIO.y1-20})
 put(box([-500,PATIO.y1-8,48],[420,PATIO.y1-4,2090]),{color:'#8fb0b8',shine:.5,cast:false,hide:e=>e[1]>PATIO.y1-20})
 // table and chair on the patio
 const T=[1180,1700];put(merge([cylinder([T[0],T[1],690],[T[0],T[1],715],330,36),cylinder([T[0],T[1],14],[T[0],T[1],690],24,14),cylinder([T[0],T[1],14],[T[0],T[1],34],190,28)]),{color:'#39544f',shine:.2});put(cylinder([T[0]-80,T[1]-60,715],[T[0]-80,T[1]-60,800],36,20),{color:'#d9713c',shine:.3});put(cushion([T[0]+110,T[1]+30,735],[95,70,26],.8,.9,12),{color:'#d9a45c',shine:0})
 // apple tree, flower bed, fence
 const tr=TRUNK;put(tube([[tr[0],tr[1],-20],[tr[0]-12,tr[1]+8,500],[tr[0]+20,tr[1]-10,1100],[tr[0]+50,tr[1]+20,1700]],tr[2]*.82,14),{color:'#7a5c43',grain:[.05,.05,.006],shine:0})
 {const g=[];for(let k=0;k<9;k++){const a=k*2.4;g.push(cushion([tr[0]+Math.cos(a)*430,tr[1]+Math.sin(a)*430,1950+(k%3)*170],[330,330,240],1,1,9))}put(merge(g),{color:'#4f7f3d',shine:0,hide:e=>e[2]>900})}
 put(roundBox([BED.x0-300,BED.y0,-30],[BED.x1,BED.y1,26],12,2),{color:'#5a4030',grain:[.09,.09,.09],shine:0});{const g=[];for(let y=BED.y0;y<BED.y1;y+=118)g.push(cushion([BED.x1+8,y+56,14],[38,56,30],.8,.9,7));put(merge(g),{color:'#a59d90',shine:0})}
 {const leaf=[],heads=[[],[],[]];for(let y=BED.y0+80;y<BED.y1-40;y+=92)for(const x of [-1990,-1870]){const h=150+rnd()*170,px=x+(rnd()-.5)*50,py=y+(rnd()-.5)*40;leaf.push(tube([[px,py,20],[px+(rnd()-.5)*40,py+(rnd()-.5)*40,h]],4,5));for(let k=0;k<5;k++){const a=k*1.26+rnd();leaf.push(cushion([px+Math.cos(a)*42,py+Math.sin(a)*42,40+h*.35*rnd()],[40,17,7],1,1,5))}heads[Math.floor(rnd()*3)].push(cushion([px+10,py,h+8],[36,36,20],1,1,7))}put(merge(leaf),{color:'#4d7b41',shine:0});['#d9694f','#efc65a','#e9e3f2'].forEach((c,k)=>heads[k].length&&put(merge(heads[k]),{color:c,shine:0}))}
 {const g=[];for(let y=-1700;y<1200;y+=112)g.push(box([2130,y,-20],[2150,y+94,900]));g.push(box([2150,-1700,200],[2180,1200,270]),box([2150,-1700,680],[2180,1200,750]));put(merge(g),{color:'#a88762',grain:[.1,.1,.004],shine:0,hide:e=>e[0]>2100})}
 // the store: a tray of stations on the patio, filled by a person
 {const z=PATIO.h;put(merge([box([STORE[0]-170,STORE[1]-90,z],[STORE[0]+170,STORE[1]+80,z+STOREZ-1]),box([STORE[0]-170,STORE[1]+66,z],[STORE[0]+170,STORE[1]+80,z+120])]),{color:'#a77d50',grain:[.004,.1,.1]});put(box([STORE[0]-90,STORE[1]+62,z+34],[STORE[0]+90,STORE[1]+66,z+106]),{color:'#f3efe4',cast:false})
 put(box([REST[0]-170,REST[1]-150,z],[REST[0]+150,REST[1]+170,z+4]),{color:'#2b2f33',shine:.2})}
 for(let k=0;k<SLOTS;k++)look.mounds.push(put({p:new Float32Array(GN*GN*3),n:new Float32Array(GN*GN*3),i:SOILI},{color:'#8a623f',grain:[.16,.16,.16],shine:0,dynamic:true}))
 look.scar=[0,1,2].map(()=>put({p:new Float32Array(GN*GN*3),n:new Float32Array(GN*GN*3),i:SOILI},{color:'#8a623f',grain:[.16,.16,.16],shine:0,dynamic:true}))
 look.ants=['#2a1710','#f3ead2','#ff8a1f'].map(c=>put({p:[0,0,0],i:[0,0,0]},{color:c,dynamic:true,cast:false,shine:.1}))
 for(const s of stations){const g=STATION();look.st.push([put(g.tub,{color:'#e9e6da',shine:.2}),put(g.holes,{color:'#262a2c'}),put(g.wire,{color:'#ff6a00',shine:.3})])}
 look.apple=[0,1,2,3,4,5].map(()=>put(cushion([0,0,28],[31,31,28],1,1,10),{color:'#b9402e',shine:.25}));look.crumb=put(merge([[0,0],[18,9],[-12,16],[9,-17],[-21,-8]].map(([x,y])=>box([x-4,y-3,0],[x+4,y+4,5]))),{color:'#e0b877'})
 const DARK='#2b2f33',fc=frames(0,Q_CRADLE)[2];look.cradle=put(merge([roundBox([-50,42,58.8],[50,64,66],3,2),...[58,96].map(x=>{const p=at(fc,[x,0,5]);return box([p[0]-3.5,p[1]-3.5,58.8],[p[0]+3.5,p[1]+3.5,p[2]-3])}),cylinder([49.6,0,58],[49.6,0,PARK[2]-HANG],20,18)]),{color:DARK,shine:.2})
 look.rake=[put(merge([cylinder([50,0,5],[124,0,5],3,10),cylinder([64,-12,5],[64,12,5],3.6,10)]),{color:'#ff6a00',shine:.2}),put(merge([box([122,-35,-8],[126,35,10]),...[-32,-19,-6,6,19,32].map(y=>box([122,y-2,-14],[126,y+2,-6]))]),{color:'#c9ccca',shine:.4})];look.fc=fc
 scene.centre=[0,-150,200];scene.radius=2900;scene.sky='#cfe0e6';scene.sun=SUN
}
const SUN=P3.norm([-.55,-.55,.95])
function showFoods(){if(!look.apple)return;const a=foods.filter(f=>f[4]==='apple');look.apple.forEach((o,k)=>{o.visible=!!a[k];if(a[k])o.model=mul(move(a[k][0],a[k][1],land(a[k][0],a[k][1])-3),turnZ(k*70))});const c=foods.find(f=>f[4]==='crumbs');if(c)look.crumb.model=move(c[0],c[1],PATIO.h)}
let antFrame=0
function show(){
 look.mounds.forEach((o,k)=>{const m=mounds.find(q=>q.slot===k);o.visible=!!m;if(m&&(m.dirty||o.of!==m)){o.of=m;m.dirty=false;if(live)refresh(o.mesh,soilMesh(m.h,m.c))}})
 look.scar.forEach((o,k)=>{const m=scars[scars.length-1-k];o.visible=!!m;if(m&&o.of!==m){o.of=m;if(live)refresh(o.mesh,soilMesh(m.h,m.c))}})
 if(live)antMesh().forEach(([p,i],k)=>{const o=look.ants[k];o.visible=i.length>0;if(i.length)refresh(o.mesh,{p,i})})
 const base=P3.robotBase()
 stations.forEach((s,k)=>{let m;if(s.at==='store'){const p=storeSpot(k);m=move(p[0],p[1],PATIO.h+STOREZ)}else if(s.at==='lawn')m=move(s.p[0],s.p[1],ground(...s.p));else{const c=s.at==='claw'?clawAt():at(base,PARK);m=mul(move(c[0],c[1],c[2]-HANG),turnZ(sim.pose[2]))}for(const o of look.st[k])o.model=m})
 look.cradle.model=base;const rm=mul(base,hold.rake?frames(0,sim.q[0])[2]:look.fc);for(const o of look.rake)o.model=rm
 if(state.lapse){const u=state.lapse,a=(-.08+1.16*u)*Math.PI;scene.sun=P3.norm([Math.cos(a),-.55,Math.max(.12,Math.sin(a)*1.15)]);const d=Math.min(1,Math.max(0,Math.sin(a)*2.2));scene.sky='#'+[[0x5c,0xcf],[0x66,0xe0],[0x8a,0xe6]].map(([n,v])=>Math.round(n+(v-n)*d).toString(16).padStart(2,'0')).join('')}else{scene.sun=SUN;scene.sky='#cfe0e6'}
}
// the robot's map, drawn in the corner of the picture
app.overlay=fg=>{
 const w=Math.min(190,stage.clientWidth*.33),k=w/(LAWN.x1-LAWN.x0),h=(LAWN.y1-LAWN.y0)*k,x0=stage.clientWidth-w-10,y0=10,X=x=>x0+(x-LAWN.x0)*k,Y=y=>y0+h-(y-LAWN.y0)*k
 fg.save();fg.globalAlpha=.93;fg.fillStyle='#10261c';fg.fillRect(x0-4,y0-4,w+8,h+26);fg.fillStyle='#22402f';fg.fillRect(x0,y0,w,h);fg.fillStyle='#5f9a5f';for(let j=0;j<SY_;j++)for(let i=0;i<SX_;i++)if(seen[j*SX_+i])fg.fillRect(X(LAWN.x0+i*SC),Y(LAWN.y0+(j+1)*SC),SC*k+.6,SC*k+.6)
 fg.beginPath();fg.rect(x0,y0,w,h);fg.clip()
 fg.font='600 11px system-ui';fg.textBaseline='middle';fg.textAlign='center'
 for(const m of known()){fg.fillStyle=m.done==='empty'?'#d9e8da':m.done?'#f0a04b':'#6b3f22';fg.beginPath();fg.arc(X(m.c[0]),Y(m.c[1]),7.5,0,7);fg.fill();fg.strokeStyle='#fff';fg.lineWidth=1;fg.stroke();fg.fillStyle=m.done?'#10261c':'#fff';fg.fillText(m.name,X(m.c[0]),Y(m.c[1])+.5)}
 for(const s of stations)if(s.at==='lawn'){fg.fillStyle='#ff8a1f';fg.fillRect(X(s.p[0])-3,Y(s.p[1])-3,6,6)}
 const b=sim.pose,px=X(b[0]),py=Y(Math.min(b[1],LAWN.y1-60)),a=-b[2]*D;fg.fillStyle='#fff';fg.beginPath();fg.moveTo(px+Math.cos(a)*7,py+Math.sin(a)*7);fg.lineTo(px+Math.cos(a+2.5)*6,py+Math.sin(a+2.5)*6);fg.lineTo(px+Math.cos(a-2.5)*6,py+Math.sin(a-2.5)*6);fg.fill();fg.restore()
 fg.save();fg.font='600 11px system-ui';fg.textAlign='left';fg.textBaseline='middle';fg.fillStyle='#d9e8da';fg.fillText('Its map · day '+state.day,x0+2,y0+h+11);fg.restore()
}

// ---- the page
const VIEWS={Yard:{az:-97,el:27,dist:5500,at:[60,-150,60]},'Mound 1':null,'From the patio':{az:97,el:24,dist:4300,at:[0,-350,60]},'Low in the grass':{az:-60,el:7,dist:1900,at:[0,0,60]},'From above':{az:-90,el:86,dist:6000,at:[0,-50,0]}}
const cam={follow:false,shown:0},clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function table(){
 const e=$('#tally');if(!e)return;const days=[...new Set(mounds.flatMap(m=>m.counts.map(c=>c[0])))].sort((a,b)=>a-b).slice(-6)
 e.innerHTML=!days.length?'<tr><td>No counts yet.</td></tr>':'<tr><th>Day</th>'+days.map(d=>'<th>'+d+'</th>').join('')+'<th></th></tr>'+known().map(m=>'<tr><td>Mound '+m.name+'</td>'+days.map(d=>{const c=m.counts.filter(q=>q[0]===d).pop();return '<td>'+(c?c[1]:'')+'</td>'}).join('')+'<td>'+({empty:m.raked?'raked':'empty',refused:'bait failed'}[m.done]||m.done)+'</td></tr>').join('')
}
function labels(){
 scene.labels=[{text:'Bait stations, filled and closed by you',p:[STORE[0],STORE[1],60],dx:-40,dy:-60},{text:'Fallen apple',p:()=>{const f=foods.find(q=>q[4]==='apple');return f&&[f[0],f[1],40]},dx:40,dy:-30},{text:'Rake, in its cradle',p:()=>at(P3.robotBase(),[60,70,66]),dx:40,dy:-60},
  ...[0,1,2,3,4,5].map(k=>({text:'Mound',p:()=>{const m=mounds.find(q=>q.slot===k);return m&&!m.done?[m.c[0],m.c[1],50]:null},dx:26,dy:-44})),...stations.map(s=>({text:'Closed station',p:()=>s.at==='lawn'?[s.p[0],s.p[1],30]:null,dx:-110,dy:34}))]
}
function again(){P3.run(null);state.busy=false;state.lapse=0;state.looking=false;hold.rake=false;hold.station=null;scars.length=0;state.time=0;state.rate=null;state.what='Waiting';phase(-1);P3.teleport(...REST);newYard();table();say('A new yard with '+mounds.length+' ant mounds somewhere in it. Press Deal with the ants, or click the lawn to add a mound.')}
function begin(make){app.paused=false;marks();state.busy=true;P3.run(make)}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const V=VIEWS[n]||{az:-70,el:24,dist:1500,at:[...(mounds.find(m=>m.name===1)||mounds[0]||{c:[0,0]}).c,30]};Object.assign(view,V,{at:V.at.slice()});cam.follow=false;marks()})
 P3.buttons('#speeds',['×1','×2','×4','×8'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow){view.dist=Math.min(view.dist,1700);view.el=clamp(view.el,16,40)}marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(state.busy)return;begin(job)};$('#stop').onclick=()=>{if(state.busy)P3.run(halt)};$('#yard').onclick=again;$('#justrake').onclick=()=>{if(state.busy){say('Press Stop first.');return}begin(justRake)}
 let down=null
 stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY,performance.now()]})
 stage.addEventListener('pointerup',e=>{
  if(!down||hyp(e.clientX-down[0],e.clientY-down[1])>5||performance.now()-down[2]>500){down=null;return}
  down=null;const b=stage.getBoundingClientRect(),r=P3.ray(e.clientX-b.left,e.clientY-b.top);if(r.dir[2]>-.02)return
  const t=-r.from[2]/r.dir[2],p=add(r.from,scl(r.dir,t));if(p[1]>LAWN.y1||p[0]<LAWN.x0||p[0]>LAWN.x1||p[1]<LAWN.y0)return
  if(!roomFor(p[0],p[1])||hyp(sim.pose[0]-p[0],sim.pose[1]-p[1])<380){say('There is no room for a mound just there: too near another one, the robot or the edge.');return}
  if(!addMound(p[0],p[1])){say('Six colonies is all this lawn holds.');return}
  for(let j=0;j<SY_;j++)for(let i=0;i<SX_;i++)if(hyp(LAWN.x0+(i+.5)*SC-p[0],LAWN.y0+(j+.5)*SC-p[1])<420)seen[j*SX_+i]=0
  if(!state.busy)say('A new colony. The robot does not know about it: it has to find it.')
 })
 app.speed=4;marks();phase(-1);labels()
}
app.frame=dt=>{
 show();if(cam.follow){const b=bodyPose();view.at=mix(view.at,[b[0],b[1],bot.z+50],1-Math.exp(-dt/.4))}
 if(performance.now()-cam.shown>150){cam.shown=performance.now();const left=mounds.filter(m=>m.alive).length;P3.stats([['Ants seen',state.rate===null?'not counted yet':state.rate+' a minute'],['Stations out',stations.filter(s=>s.at==='lawn').length+' of '+stations.length],['Day',state.day],['Colonies really alive (it is not told)',left+' of '+mounds.length],['Now',state.what]])}
}
if(live)build();P3.teleport(...REST)
if(live)page();again()
Object.assign(view,VIEWS.Yard,{at:VIEWS.Yard.at.slice(),min:300,max:9000})
if(live)P3.start()
const report=()=>({t:Math.round(state.time),busy:state.busy,what:state.what,day:state.day,said:state.said.slice(0,120),m:mounds.map(m=>[m.name,m.alive?+m.pop.toFixed(2):0,+m.taste.toFixed(2),m.done,Math.round(peak(m)),m.counts.map(c=>c[1]).join('/')]),st:stations.map(s=>s.at).join(),seen:+(seen.reduce((s,v)=>s+v,0)/seen.length).toFixed(2),log:state.log,joints:sim.bad.some(b=>b)})
return {mounds,stations,foods,state,A,report,again,begin,job,justRake,halt,rake,addMound,way,things,ground,land,peak,view:VIEWS,cam,hold}
})()
