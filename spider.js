'use strict'
// There is a spider: walk up slowly, put a clear cup over it, slide a card shut under it, carry it out of the door and let it go.
// Loaded after play3d.js. x east, y north, z up, mm and seconds. The spider has a mind of its own (a small set of rules) and eight legs
// that plant and step; the robot goes through the same gait, joint limits and reach as on the other pages.
const SPIDER=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(){}}),refresh=live?P3.refresh:()=>{}
const add=P3.add,sub=P3.sub,scl=P3.mulS,len=P3.len,norm=P3.norm,dot3=P3.dot,cross=P3.cross,hyp=Math.hypot
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const span=(a,b)=>a+(b-a)*rnd(),pick=a=>a[Math.floor(rnd()*a.length)],some=m=>-Math.log(1-rnd()*.999)*m
const rot=(M,v)=>[0,1,2].map(r=>M[r]*v[0]+M[4+r]*v[1]+M[8+r]*v[2]),unrot=(M,v)=>[0,1,2].map(c=>M[c*4]*v[0]+M[c*4+1]*v[1]+M[c*4+2]*v[2])

// ---- the room: a north wall (y=0) with a door to the terrace at its west end, an east wall, a bookcase with a gap under it
const XE=2700,YS=-2300,DOOR=[-850,-50],CASE={x:[XE-290,XE],y:[-1500,-740],gap:12},LOGS=830,TOPSTAY=520
const things=[]                                             // what stands about: circles on the floor {name,c,r,k}
const KINDS={plant:{r:125,name:'plant'},basket:{r:165,name:'basket'},stool:{r:170,name:'stool'},boots:{r:150,name:'boots'},ball:{r:75,name:'ball'}}
const inCase=(p,g=0)=>p[0]>CASE.x[0]-g&&p[1]>CASE.y[0]-g&&p[1]<CASE.y[1]+g

// ---- where a spider can walk: the inside of a box (a room, or the cup), face by face. Its place is a point on a face and a direction in it.
const NAMES=['x-','x+','y-','y+','z-','z+']
const ROOMBOX={lo:[130,YS,0],hi:[XE,0,1500],ok:(f,p)=>f===4||(f===3&&p[0]>140)||(f===1&&!(p[1]>CASE.y[0]-30&&p[1]<CASE.y[1]+30)),M:()=>P3.ONE}
const OUTBOX={lo:[-1050,40,0],hi:[600,LOGS+70,1500],ok:f=>f===4,M:()=>P3.ONE}
const IN=40,DEEP=38,OUT=42                                  // the cup inside: half its width and its depth; half its width outside
const CUPBOX={lo:[-IN,-IN,0],hi:[IN,IN,DEEP],ok:()=>true,M:()=>cup.M}
const faceN=f=>{const n=[0,0,0];n[f>>1]=f&1?-1:1;return n}
const REST=[[20,9.5],[9.5,19],[-5,18],[-18.5,11.5]]         // where the feet of one side rest, ahead of and beside the middle of the spider
const sp={box:ROOMBOX,face:4,p:[1500,-900,0],h:[1,0,0],feet:[],mode:'sit',until:3,v:0,fear:0,bold:1.2,from:null,n:[0,0,1],f:[1,0,0],gone:false,turnTo:null,t:0,runs:0,falls:0,left:0,drop:null}
const local=()=>sp.box.M()
const where=()=>at(local(),sp.p)
/** The point of the box's surface that a leg finds when it feels for q (a point in the plane of the face the spider is on). */
function feel(q){
 const b=sp.box,k=sp.face>>1,n=faceN(sp.face);q=q.slice()
 for(let j=0;j<3;j++)if(j!==k){let d=0;if(q[j]<b.lo[j]){d=b.lo[j]-q[j];q[j]=b.lo[j]}else if(q[j]>b.hi[j]){d=q[j]-b.hi[j];q[j]=b.hi[j]}if(d&&b.ok(2*j+(q[j]===b.hi[j]?1:0),q))q=add(q,scl(n,Math.min(d,b.hi[k]-b.lo[k])))}
 return q
}
const side=()=>cross(faceN(sp.face),sp.h)                    // the spider's left
const footWish=i=>{const [a,b]=REST[i>>1],s=i&1?-1:1,l=side(),lead=Math.min(6,sp.v*.03);return feel(add(sp.p,add(scl(sp.h,a+lead),scl(l,b*s))))}
function plantAll(){sp.feet=[...Array(8)].map((_,i)=>({p:footWish(i),s:null}))}
function legs8(dt){
 const quick=clamp(sp.v/60,1,7)
 const up=[0,1].map(g=>sp.feet.some((f,i)=>f.s&&((i>>1)+(i&1))%2===g))
 sp.feet.forEach((f,i)=>{
  if(f.s){f.s.t+=dt;const u=Math.min(1,f.s.t/f.s.T);f.p=add(add(scl(f.s.a,1-u),scl(f.s.b,u)),scl(sp.n,4*Math.sin(Math.PI*u)));if(u>=1){f.p=f.s.b;f.s=null}return}
  const w=footWish(i),d=len(sub(w,f.p)),g=((i>>1)+(i&1))%2
  if(d>(sp.v>5?4.5:2.2)&&(!up[1-g]||d>11)){f.s={a:f.p,b:w,t:0,T:.085/quick};up[g]=true}
 })
}
/** Move the spider along its face; over an edge it goes on up the next face if it can, otherwise it turns along the edge. */
function crawl(d){
 const b=sp.box,q=add(sp.p,scl(sp.h,d))
 for(let j=0;j<3;j++){
  if(j===sp.face>>1)continue
  const lo=q[j]<b.lo[j]+(b===CUPBOX?7:9),hi=q[j]>b.hi[j]-(b===CUPBOX?7:9)
  if(!lo&&!hi||(lo?sp.h[j]>0:sp.h[j]<0))continue
  const f=2*j+(hi?1:0),steep=Math.abs(sp.h[j]),climb=b.ok(f,q)&&(sp.face!==4||b===CUPBOX||sp.climb)
  if(climb&&steep>.3){                                    // round the corner: what was "into the wall" becomes "away from the old face"
   const n=faceN(sp.face),h=sp.h.slice();h[j]=0;const old=sp.face;sp.p=q.slice();sp.p[j]=hi?b.hi[j]:b.lo[j];sp.p=add(sp.p,scl(n,9));sp.h=norm(add(h,scl(n,steep)));sp.face=f
   if(old!==4&&f===4)sp.climb=false
   return
  }
  const h=sp.h.slice();h[j]=0;const l=len(h);sp.h=l>.15?scl(h,1/l):cross(faceN(sp.face),faceN(f)).map(v=>v*(rnd()<.5?1:-1));return
 }
 if(b===ROOMBOX&&sp.face===1){const y=[CASE.y[0]-34,CASE.y[1]+34];if(q[1]>y[0]&&q[1]<y[1]){sp.h[1]=Math.abs(sp.h[1])*(q[1]<(y[0]+y[1])/2?-1:1);if(Math.abs(sp.h[1])<.2)sp.h=[0,q[1]<-1100?-.6:.6,-.8];sp.p[1]=q[1]<(y[0]+y[1])/2?y[0]:y[1];return}}
 if(b===ROOMBOX&&sp.face===4){                               // round things on the floor
  for(const o of things){const x=q[0]-o.c[0],y=q[1]-o.c[1],l=hyp(x,y);if(l<o.r+24&&x*sp.h[0]+y*sp.h[1]<0){const s=Math.sign(sp.h[0]*-y+sp.h[1]*x)||1;sp.h=norm([-y*s/l+x/l*.12,x*s/l+y/l*.12,0]);return}}
 }
 sp.p=q
}
const refuge=()=>sp.box===ROOMBOX&&sp.face===4&&inCase(sp.p,-20)
const aim=(v,noise=0)=>{const n=faceN(sp.face);let h=sub(v,scl(n,dot3(v,n)));if(len(h)<1e-3)h=sp.h;h=norm(h);const a=noise*(rnd()+rnd()-1)*D,l=cross(n,h);sp.h=norm(add(scl(h,Math.cos(a)),scl(l,Math.sin(a))))}
function sit(t){sp.mode='sit';sp.until=t;sp.v=0}
/** Something moved or shook. away: from which point (room). */
function run(away){
 sp.runs++;sp.mode='run';sp.until=span(.35,1);const M=local(),v=unrot(M,sub(where(),away))
 if(sp.box===ROOMBOX&&sp.face!==4&&rnd()<.4){sp.drop=0;return}                // lets go of the wall and drops
 aim(v,75)
 if(sp.box===ROOMBOX&&sp.face===4){const to=[CASE.x[0]+140,(CASE.y[0]+CASE.y[1])/2,0],d=sub(to,sp.p);if(len(d)<700&&dot3(norm(d),norm(v))>-.2&&rnd()<.6){aim(d,10);sp.until=len(d)/300}}
 sp.climb=rnd()<.35
}
function mind(dt){
 sp.t+=dt;sp.fear*=Math.exp(-dt/2.2)
 if(sp.gone)return
 const caged=sp.box===CUPBOX
 if(sp.drop!==null){                                       // falling off the wall
  sp.drop+=9810*dt;sp.p[2]-=sp.drop*dt;const k=sp.face>>1,n=faceN(sp.face);sp.p=add(sp.p,scl(n,60*dt));sp.feet.forEach((f,i)=>{f.s=null;f.p=add(sp.p,add(scl(sp.h,REST[i>>1][0]*.8),scl(cross(n,sp.h),REST[i>>1][1]*(i&1?-.8:.8))))})
  if(sp.p[2]<=0){sp.p[2]=0;sp.p[0]=Math.min(sp.p[0],XE-30);sp.p[1]=Math.min(sp.p[1],-30);sp.face=4;sp.drop=null;sp.falls++;aim(add(n,[rnd()-.5,rnd()-.5,0]));plantAll();sp.mode='run';sp.until=span(.2,.7);sp.climb=false}
  return
 }
 if(!caged&&sp.fear>sp.bold&&sp.mode!=='run'&&!(refuge()&&rnd()<.97)){run(sp.from||[sp.p[0]-1,sp.p[1],0]);sp.fear*=.45}
 else if(caged&&sp.fear>sp.bold&&sp.mode==='sit'){sp.mode='walk';sp.until=span(.5,1.5);aim([rnd()-.5,rnd()-.5,rnd()-.5]);sp.fear*=.4}
 sp.until-=dt
 if(sp.mode==='sit'){
  sp.v=0
  if(sp.leave&&sp.until<0){sp.mode='walk';sp.until=9}
  else if(sp.until<0){if(!caged&&sp.fear>.12*sp.bold||sp.fear>.35*sp.bold)sp.until=span(3,14);else{sp.mode='walk';sp.until=span(.6,3.4);sp.climb=rnd()<.3;aim(sp.h,rnd()<.4?170:50);if(!caged&&sp.face!==4&&rnd()<.6){aim([0,0,-1],40);sp.climb=false;sp.until+=2}}}   // up a wall it mostly turns back down after a while
 }else if(sp.mode==='walk'){
  sp.v=caged?26:42;if(!caged&&sp.fear>.35*sp.bold){sit(span(3,9));return}      // feels something: sits still and waits
  if(sp.leave){                                           // the way is open: down and out towards the dark of the logs
   if(sp.box===CUPBOX&&sp.face!==4)aim([0,0,-1],20);else if(sp.box===CUPBOX&&Math.abs(sp.p[0])<14&&Math.abs(sp.p[1])<16)sit(99)
   else if(sp.box===CUPBOX)aim([-sp.p[0],-sp.p[1],0],5)
  }
  if(rnd()<dt*1.4)aim(sp.h,60)
  if(sp.box===ROOMBOX&&sp.face===4)for(const [k,w] of [[1,0],[0,XE]]){const d=w-sp.p[k];if(d<110&&d>27&&rnd()<dt*3){const h=sp.h.slice();h[k]=d>36?.22:0;if(hyp(...h)>.2)sp.h=norm(h)}else if(d<=29&&!sp.climb&&sp.h[k]>-.1){sp.h[k]=-.12;sp.h=norm(sp.h)}}   // likes to follow a wall, its legs just touching it
  if(sp.box===ROOMBOX&&sp.face!==4&&sp.p[2]>TOPSTAY&&sp.h[2]>0){sp.h[2]*=-1}
  if(sp.until<0)sit(caged?some(5)+1:some(rnd()<.65?70:14)+4)
 }else if(sp.mode==='run'){
  sp.v=refuge()?120:330;if(rnd()<dt*3)aim(sp.h,50);if(sp.until<0||refuge()&&rnd()<dt*4)sit(refuge()?span(20,70):span(4,18))
 }else if(sp.mode==='logs'){                                // released: into the wood pile
  sp.v=70;aim([sp.goal-sp.p[0],LOGS+60-sp.p[1],0],12);if(sp.p[1]>LOGS+48)sp.gone=true
 }
 if(sp.v>0&&!(sp.hold>0))crawl(sp.v*dt)
}
function body8(dt){
 // the body leans round a corner: its up is a mix of the faces near it
 const b=sp.box,near=[];let n=scl(faceN(sp.face),1)
 for(let j=0;j<3;j++)if(j!==sp.face>>1)for(const f of [2*j,2*j+1]){const d=f&1?b.hi[j]-sp.p[j]:sp.p[j]-b.lo[j];if(d<24&&b.ok(f,sp.p)&&!(b===ROOMBOX&&sp.face===4&&inCase(sp.p)))n=add(n,scl(faceN(f),.75*(1-Math.max(0,d)/24)))}
 n=norm(n);const k=1-Math.exp(-dt/.06);sp.n=norm(add(scl(sp.n,1-k),scl(n,k)));let f=sub(sp.h,scl(sp.n,dot3(sp.h,sp.n)));if(len(f)<.1)f=sp.f;sp.f=norm(add(scl(sp.f,1-k),scl(norm(f),k)));sp.f=norm(sub(sp.f,scl(sp.n,dot3(sp.f,sp.n))))
}
/** Shaking and moving air: how much of it reaches the spider. */
function scare(amount,from,reachOf){if(sp.gone)return;const d=len(sub(where(),from));sp.fear+=amount/(1+(d/reachOf)**2)*(sp.box===CUPBOX?.5:1);if(d<900)sp.from=from}

// ---- the cup: held by a bar on its top; a thin card runs in a groove down its near side and closes its mouth. The claw's opening moves the card.
const GRIP=[65.2,0,12],TALL=60,SHIFT=-10,PF=-35,dl=(-90-PF)*D
const MP=[GRIP[0]+TALL*Math.cos(dl)-SHIFT*Math.sin(dl),0,GRIP[2]+TALL*Math.sin(dl)+SHIFT*Math.cos(dl)]          // middle of the mouth, in the shin's frame
const KM=(()=>{const e=[Math.cos(dl+Math.PI/2),0,Math.sin(dl+Math.PI/2)],u=[-Math.cos(dl),0,-Math.sin(dl)];return [...e,0,0,1,0,0,...u,0,...MP,1]})()   // cup frame: x away from the robot, z from the mouth to the bar (when it stands on the floor)
const PARKQ=[45,104,-61],SHUT=20,OPEN=46,FREE=60,L0=[-18,-16],HIP=[C.HX,C.HY]
const PARKM=mul(frames(0,[...PARKQ,30])[2],KM)
const cup={held:false,card:1,M:P3.ONE,v:0,last:null,full:false}   // card: 0 closed, 1 open
const claw=()=>cup.held?SHUT+(OPEN-SHUT)*cup.card:null
const cupNow=()=>mul(P3.robotBase(),cup.held?mul(frames(0,sim.q[0])[2],KM):PARKM)
/** Arm joints with the shin pitched at p that hold the middle of the mouth z above the floor; r: how far from the hip axis that is. */
function level(p,z){
 const c=Math.cos(p*D),s=Math.sin(p*D),kz=z-set.height-(MP[0]*s+MP[2]*c)-C.HB-C.KZ;if(Math.abs(kz)>C.FEM)return null
 let best=null;for(const g of [1,-1]){const kx=g*Math.sqrt(C.FEM**2-kz*kz),k=Math.atan2(kz,kx)/D,r=C.XK+kx+MP[0]*c-MP[2]*s;if([SHUT,OPEN].every(a=>allowed(0,[0,k,k-p,a]))&&(!best||r>best.r))best={r,q:[0,k,k-p]}}
 return best
}
const FLOORR=level(PF,1).r,WALLZ=(()=>{let lo=null,hi=null;for(let z=60;z<260;z+=2){const l=level(PF+90,z);if(l&&l.r>100){lo??=z;hi=z}}return [lo,hi]})()
/** Arm joints that put the middle of the mouth at a point of the room, near the joints it has now. */
function cupIK(p,last){
 const b=back(P3.robotBase(),p);let best=null
 for(const e of [-1,1]){const q=solve(0,b,MP,e,claw()??30);if(q&&allowed(0,q)){const c=Math.max(Math.abs(q[1]-last[1]),Math.abs(q[2]-last[2]));if(!best||c<best.c)best={q,c}}}
 return best&&best.c<14?best.q:null
}

// ---- finding a way: a grid of 50 mm squares, the robot as a disc
const RAD=178,CELL=50,NX=76,NY=74,GX=-1050,GY=-2550
const clear=(x,y,r=RAD)=>{
 if(y>-r-6&&y<r+6+0)return x>DOOR[0]+r-20&&x<DOOR[1]-r+20                      // in the doorway
 if(y>0)return x>-1050+r&&x<560-r&&y<LOGS-r+20
 if(x>XE-r-4||x<-1000+r||y<-2500+r)return false
 if(x>CASE.x[0]-r&&y>CASE.y[0]-r&&y<CASE.y[1]+r)return false
 return things.every(o=>hyp(x-o.c[0],y-o.c[1])>o.r+r-22)
}
function way(a,b,shy){
 const id=(i,j)=>j*NX+i,ci=v=>clamp(Math.round((v-GX)/CELL),0,NX-1),cj=v=>clamp(Math.round((v-GY)/CELL),0,NY-1),s=id(ci(a[0]),cj(a[1])),g=id(ci(b[0]),cj(b[1]))
 const N=NX*NY,cost=new Float32Array(N).fill(1e9),prev=new Int32Array(N).fill(-1),done=new Uint8Array(N),free=new Int8Array(N).fill(-1),bins=[]
 const ok=k=>{if(free[k]<0){const x=GX+(k%NX)*CELL,y=GY+Math.floor(k/NX)*CELL;free[k]=clear(x,y)?1:0}return free[k]||k===s||k===g}
 const push=(k,c)=>{const n=Math.floor(c);(bins[n]=bins[n]||[]).push(k)};cost[s]=0;push(s,0)
 for(let n=0;n<bins.length;n++)for(let m=0;bins[n]&&m<bins[n].length;m++){
  const k=bins[n][m];if(done[k])continue;done[k]=1;if(k===g){n=1e9;break}
  const i=k%NX,j=Math.floor(k/NX)
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj)continue;const u=i+di,v=j+dj;if(u<0||v<0||u>=NX||v>=NY)continue;const q=id(u,v);if(done[q]||!ok(q))continue
   let c=cost[k]+hyp(di,dj);if(shy){const d=hyp(GX+u*CELL-shy[0],GY+v*CELL-shy[1]);if(d<520)c+=(520-d)/40}
   if(c<cost[q]){cost[q]=c;prev[q]=k;push(q,c)}}
 }
 if(!done[g])return null
 const p=[];for(let k=g;k>=0;k=prev[k])p.push([GX+(k%NX)*CELL,GY+Math.floor(k/NX)*CELL]);p.reverse();p[0]=[a[0],a[1]];p.push([b[0],b[1]])
 const sees=(u,v)=>{const l=hyp(v[0]-u[0],v[1]-u[1]),n=Math.ceil(l/20);for(let k=1;k<n;k++){const x=u[0]+(v[0]-u[0])*k/n,y=u[1]+(v[1]-u[1])*k/n;if(!clear(x,y,RAD-8)||shy&&hyp(x-shy[0],y-shy[1])<430)return false}return true}
 const out=[p[0]];for(let i=0;i<p.length-1;){let j=p.length-1;while(j>i+1&&!sees(p[i],p[j]))j--;out.push(p[j]);i=j}
 return out
}

// ---- where to stand to put the cup over a spider
const cs=a=>[Math.cos(a*D),Math.sin(a*D)]
const hipAt=(pose,L=L0)=>toWorld(pose,[HIP[0]+L[0],HIP[1]+L[1]])
const fits=(x,y,a,front=140)=>{for(const [u,v] of [[front,112],[front,-122],[-132,112],[-132,-112],[0,112],[0,-112],[front,0]]){const p=toWorld([x,y,a],[u,v]);if(p[0]>XE-6||p[1]>-6||p[1]<-2480||p[0]<-1000||inCase(p,4)||things.some(o=>hyp(p[0]-o.c[0],p[1]-o.c[1])<o.r+6))return false}return true}
const cupFree=(x,y,r=60)=>x<XE-r&&y<-r&&!inCase([x,y],r)&&things.every(o=>hyp(x-o.c[0],y-o.c[1])>o.r+r)
/** What the cup has to cover: {kind, c: middle of the mouth, g: which way the cup points (degrees), any: any direction will do} or a reason why not. */
function target(){
 const p=where(),f=sp.face
 if(refuge())return {no:'under'}
 if(inCase(p,55))return {no:'edge'}
 if(f===4){
  const c=[Math.min(p[0],XE-OUT-2),Math.min(p[1],-OUT-2),1];if(hyp(c[0]-p[0],c[1]-p[1])>16)return {no:'corner'}
  const any=XE-c[0]>64&&-c[1]>64;return {kind:'floor',c,any,g:any?null:XE-c[0]<=64&&-c[1]<=64?[0,90]:XE-c[0]<=64?[0,90,-90]:[90,0,180]}
 }
 const z=clamp(p[2],WALLZ[0],WALLZ[1]);if(p[2]>z+15)return {no:'high',z:p[2]};if(p[2]<z-15)return {no:'low',z:p[2]}
 const c=f===3?[Math.min(p[0],XE-OUT-3),0,z]:[XE,Math.min(p[1],-OUT-3),z];return {kind:'wall',c,g:[f===3?90:0]}
}
const PSI=[-30,-15,0,15,-45,30]
function stances(t){
 const out=[],me=sim.pose,case_=[CASE.x[0]+140,(CASE.y[0]+CASE.y[1])/2],r=t.kind==='floor'?FLOORR:level(PF+90,t.c[2]).r,gs=t.any?[...Array(24)].map((_,k)=>k*15):t.g
 for(const g of gs)for(const psi of PSI){
  const e=cs(g),h=[t.c[0]-e[0]*r,t.c[1]-e[1]*r],a=wrap(g-psi),o=toWorld([0,0,a],[HIP[0]+L0[0],HIP[1]+L0[1]]),x=h[0]-o[0],y=h[1]-o[1]
  if(!fits(x,y,a,t.kind==='wall'?150:140))continue
  // the cup swings over from the tray in some direction, comes down, and is then turned towards the spider
  let swing=null;for(const w of [psi,60,80,30,90,0,-30]){const d=cs(a+w);let good=true;for(let q=40;q<=(w===psi&&t.kind==='wall'?1e9:205);q+=25){if(q>205){good=false;break}if(!cupFree(h[0]+d[0]*q,h[1]+d[1]*q,14)){good=false;break}}if(good){swing=w;break}}
  if(swing===null)continue
  let back=null;for(const b of [180,150,-150,120,-120,90,-90]){const d=cs(a+b);let good=true;for(const q of [90,180,260])if(!fits(x+d[0]*q,y+d[1]*q,a)){good=false;break}if(good&&clear(x+d[0]*260,y+d[1]*260)){back=[x+d[0]*260,y+d[1]*260,a];break}}
  if(!back)continue
  const feet=Math.min(...legs.map((_,i)=>{const f=toWorld([x,y,a],home(i));return hyp(f[0]-t.c[0],f[1]-t.c[1])}))
  const shut=t.kind==='floor'&&hyp(case_[0]-t.c[0],case_[1]-t.c[1])<900?dot2(cs(Math.atan2(t.c[1]-case_[1],t.c[0]-case_[0])/D),cs(a))*120:0     // rather between the spider and the gap under the bookcase
  out.push({pose:[x,y,a],back,swing,psi,g,t,cost:hyp(back[0]-me[0],back[1]-me[1])*.25+Math.max(0,125-feet)*4+Math.abs(swing-psi)*.4-shut})
 }
 return out.sort((p,q)=>p.cost-q.cost)
}
const dot2=(a,b)=>a[0]*b[0]+a[1]*b[1]
function choose(t){const p=where();for(const s of stances(t).slice(0,14)){s.way=way(sim.pose,s.back,p);if(s.way)return s}return null}

// ---- routines
const STEPS=['You say: please take this one out. It looks where the spider sits','Walks up softly, stops whenever the spider stirs','Lowers the clear cup over it','Slides the card shut under it, slowly, minding the legs','Turns the cup over on its back and carries it out of the door','Opens the cup by the wood pile and waits until the spider has left']
const state={what:'Waiting',busy:false,time:0,tries:0,stage:-1,end:null,rush:false,lifts:0,pauses:0,log:[],steps:0,cam:null}
const say=t=>{const e=$('#task');if(e&&state.said!==t){state.said=t;e.textContent=t}}
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
const PACE={walk:['Trot',1.5,14,85],soft:['Trot',1.1,9,48],creep:['Crawl',.8,7,22],rush:['Trot',1.7,16,120]}
const pace=n=>{if(state.rush&&n!=='walk')n='rush';const p=PACE[n];set.gait=p[0];set.rate=p[1];set.step=p[2];return p[3]}
const moved=(p,d)=>len(sub(where(),p))>d
/** Along a path, facing where it goes. stop(): give up on the way. True once there. */
function* go(path,speed,stop){
 for(let k=1;k<path.length;k++){
  const last=k===path.length-1
  for(let n=0;n<240*120;n++){
   if(stop&&stop()){sim.order=[0,0,0];while(!P3.still())yield;return false}
   const e=toBody(sim.pose,path[k]),d=hyp(...e);if(d<(last?8:45))break
   const da=d>40?Math.atan2(e[1],e[0])/D:0,v=Math.min(speed,last?d*2+8:1e9)*Math.max(0,Math.cos(clamp(da*1.3,-90,90)*D))/d
   sim.order=P3.rein([e[0]*v,e[1]*v,clamp(da*2,-45,45)]);yield
  }
 }
 sim.order=[0,0,0];while(!P3.still())yield;return true
}
function* face(a,rate=40){for(let n=0;n<240*25;n++){const da=wrap(a-sim.pose[2]);if(Math.abs(da)<2)break;sim.order=P3.rein([0,0,clamp(da*2,-rate,rate)]);yield}sim.order=[0,0,0];while(!P3.still())yield}
/** The last bit up to a stance. True if the spider still sits where it sat. */
function* creep(to,speed,stop){while(!P3.drive(to,speed,2,1)){if(stop()){sim.order=[0,0,0];while(!P3.still())yield;return false}yield}while(!P3.still())yield;return !stop()}
const calm=()=>state.rush?3:1
/** Take the cup off its post and swing it over to the front, or put it back. */
const over=w=>[[w,80,20],[w,72,60]]
function* takeCup(w,down){
 state.swing=w
 const s=calm()
 yield* P3.armVia([...PARKQ,FREE],150);yield* P3.arm([...PARKQ,claw0()],150);cup.held=true
 yield* P3.arm([45,88,-50,claw0()],55*s);yield* P3.arm([w,88,-50,claw0()],60*s)
 for(const q of down)yield* P3.arm([...q,claw0()],62*s)
}
const claw0=()=>SHUT+(OPEN-SHUT)*cup.card
function* storeCup(){
 const w=state.swing??sim.arm.q[0],s=1.6
 if(Math.abs(w-sim.arm.q[0])>3)yield* P3.arm([w,...sim.arm.q.slice(1,3),claw0()],60*s)      // turn away from the wall first, then up and over
 if(sim.arm.q[2]>-20){yield* P3.arm([w,78,Math.min(60,sim.arm.q[2]),claw0()],70*s);yield* P3.arm([w,85,10,claw0()],70*s)}
 yield* P3.arm([w,88,-50,claw0()],60*s);yield* P3.arm([45,88,-50,claw0()],60*s);yield* P3.arm([...PARKQ,claw0()],50);cup.held=false;yield* P3.arm([...PARKQ,FREE],160)
}
function* down4(){if(!sim.arm)return;yield* P3.armVia([45,80,-20,FREE],170);yield* P3.plantLeg()}
/** Bring the middle of the mouth in a straight line to a point of the room. stop: checked on the way. */
function* cupTo(p,speed,stop){
 const a=at(cupNow(),[0,0,0]),T=Math.max(.05,len(sub(p,a))/speed);let miss=0
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=cupIK(add(a,scl(sub(p,a),u)),sim.arm.q);if(q){sim.arm={...sim.arm,q};miss=0}else if(++miss>60)return false;if(stop&&stop())return false;yield}
 return miss===0
}
/** The lean of the body that leaves the cup level on the floor (or flat on the wall) once its mouth is at t.c. g: which way it has to point, if that matters. */
function leanTo(t,g){
 const h=hipAt(sim.pose),r=t.kind==='floor'?FLOORR:level(PF+90,t.c[2]).r,d=[t.c[0]-h[0],t.c[1]-h[1]],l=hyp(...d),e=t.any?[d[0]/l,d[1]/l]:cs(g),b=toBody([0,0,sim.pose[2]],[d[0]-e[0]*r,d[1]-e[1]*r])
 return Math.abs(b[0])<15&&Math.abs(b[1])<15?[L0[0]+b[0],L0[1]+b[1]]:null
}
/** The cup flat to the wall, d in front of it: the arm keeps its pose and the body leans. */
function* press(t,L,g,d,speed,stop){
 const e=toBody([0,0,sim.pose[2]],cs(g)),l=level(PF+90,t.c[2]),q=[wrap(g-sim.pose[2]),l.q[1],l.q[2],claw0()],to=[L[0]-e[0]*d,L[1]-e[1]*d],a=(sim.leanAim||L).slice(),q0=sim.arm.q.slice()
 const T=Math.max(.1,hyp(to[0]-a[0],to[1]-a[1])/speed,...q.slice(0,3).map((v,k)=>Math.abs(v-q0[k])/(45*calm())))
 for(let n=0;n<T;n+=TICK){const u=Math.min(1,(n+TICK)/T);sim.leanAim=mix(a,to,u);sim.arm={...sim.arm,q:mix(q0,q,u)};if(stop&&stop())return false;yield}
 yield* P3.wait(.08);return true
}
const feetIn=(g=0)=>{const I=mul(local(),P3.ONE);return sp.feet.every(f=>{const q=back(cup.M,at(I,f.p));return Math.abs(q[0])<IN+g&&Math.abs(q[1])<IN+g})}
const bodyIn=()=>{const q=back(cup.M,where());return Math.abs(q[0])<IN&&Math.abs(q[1])<IN}
function trap(){                                           // the spider now belongs to the cup
 const M=local(),W=where(),h=rot(M,sp.h),f=sp.feet.map(f=>at(M,f.p));sp.box=CUPBOX;const I=cup.M,p=back(I,W);sp.p=[clamp(p[0],-IN+8,IN-8),clamp(p[1],-IN+8,IN-8),0];sp.face=4;sp.drop=null
 sp.h=norm((v=>[v[0],v[1],0])(unrot(I,h)));sp.n=unrot(I,rot(M,sp.n));sp.f=unrot(I,rot(M,sp.f));sp.feet=f.map(q=>{const l=back(I,q);l[2]=Math.max(0,l[2]);return {p:l,s:null}});cup.full=true;sit(span(1,4))
}
function loose(b){                                         // and back to the room or the terrace
 const I=cup.M,W=at(I,sp.p),h=rot(I,sp.h),f=sp.feet.map(q=>at(I,q.p)),n=rot(I,sp.n),fw=rot(I,sp.f);sp.box=b;sp.p=W;sp.n=n;sp.f=fw
 const k=b===ROOMBOX?W[2]<14?4:W[1]>-14?3:1:4;sp.face=k;const a=k>>1;sp.p[a]=k&1?b.hi[a]:b.lo[a];const N=faceN(k);sp.h=norm(sub(h,scl(N,dot3(h,N))));sp.feet=f.map(p=>({p,s:null}));cup.full=false
}
/** Card shut or open, slowly. It stops when a leg is in its way and goes on when the leg has moved. */
function* card(to){
 let waited=0
 while(Math.abs(cup.card-to)>.001){
  const step=Math.sign(to-cup.card)*TICK*(state.rush?.6:.16);let held=false
  if(to===0&&sp.box===CUPBOX){
   const edge=-IN+(1-cup.card)*2*IN+2*IN*Math.abs(step)
   sp.feet.forEach((f,i)=>{if(f.p[2]<1&&!f.s&&f.p[0]>edge-1&&f.p[0]<edge+2.2){held=true;f.wait=(f.wait||0)+TICK;if(f.wait>.35+.5*((i*37%10)/10)){f.wait=0;f.s={a:f.p,b:feel([Math.max(-IN+2,f.p[0]-7),f.p[1],0]),t:0,T:.12};sp.fear+=.25}}})
  }
  if(held){if(!waited)state.pauses++;waited+=TICK}else{waited=0;cup.card=clamp(cup.card+step,0,1);sim.arm={...sim.arm,q:[...sim.arm.q.slice(0,3),claw0()]}}
  yield
 }
}
function* watchFor(sec,ok){for(let t=0;t<sec;t+=TICK){if(ok())return true;yield}return false}
function* putBack(wall){if(wall)yield* P3.lean([L0[0]-13,L0[1]]);yield* storeCup();yield* down4()}
/** One try. Returns true with the spider in the cup. */
function* attempt(){
 const t=target(),p0=where();if(t.no)return false
 const s=choose(t);if(!s){state.nowhere=(state.nowhere||0)+1;state.what='Watching';say('There is no room to stand beside it there. Waiting for it to move.');yield* watchFor(6,()=>moved(p0,30));return 'nowhere'}
 state.tries++;state.cam=camFor(s.pose);phase(1);state.what='Walking up';say('The spider sits '+(t.kind==='wall'?'on the wall, '+Math.round(p0[2]/10)+' cm up':t.any?'on the open floor':'by the wall')+'. Walking round to a place from which the cup can reach it.')
 const stir=()=>moved(p0,16)||sp.mode==='run'
 let v=pace('walk');if(!(yield* go(s.way,v,()=>stir()||hyp(sim.pose[0]-p0[0],sim.pose[1]-p0[1])<620)))if(stir())return ran('It moved off before the robot was near.')
 v=pace('soft');{const w=way(sim.pose,s.back,p0);if(!w||!(yield* go(w,v,stir)))return ran('It felt the steps and moved.')}
 yield* face(s.pose[2],state.rush?50:26);if(stir())return ran('It felt the robot turn and moved.')
 state.what='Creeping up';say('The last quarter of a metre at a creep: one foot at a time, lifted 7 mm, about 2 cm a second. A spider feels steps through the floor long before it sees much.')
 v=pace('creep');if(!(yield* creep(s.pose,v,stir)))return ran('Close, but it moved.')
 yield* P3.wait(.6);phase(2);state.what='Lifting the cup over';say('Standing on three feet. One front claw takes the clear cup off its post and swings it over, slowly, because spiders feel moving air too.')
 yield* P3.freeLeg(0)
 const hov=t.kind==='floor'?[s.swing,46,70]:[s.swing,...level(PF+90,t.c[2]).q.slice(1)],wall=t.kind==='wall'
 if(wall)yield* P3.lean([L0[0]-13,L0[1]])
 yield* takeCup(s.swing,t.kind==='floor'?[[s.swing,82,25],[s.swing,60,58],hov]:[hov])
 for(let go_=0;go_<4;go_++){
  // where is it now? A spider that only shifted a little can still be reached by moving the body
  const now=target();let L=now.no||now.kind!==t.kind?null:leanTo(now,s.g)
  if(!L||sp.mode==='run'){yield* putBack(wall);return ran(sp.mode==='run'||now.no?'It ran as the cup came over.':'It walked out of reach of the cup.')}
  const was=where(),shift=()=>moved(was,9),fast=calm(),near=(d,v,stop)=>wall?press(now,L,s.g,d,v,stop):cupTo(add(now.c,[0,0,d]),v,stop)
  state.what='Lowering the cup';if(wall)state.what='Bringing the cup to the wall';else yield* P3.lean(L)
  if(!(yield* near(wall?14:38,45*fast,shift)))continue
  yield* P3.wait(state.rush?.05:.7);if(shift())continue
  if(!(yield* near(wall?11:15,15*fast,shift)))continue
  if(!feetIn(-1.5)){state.what='Waiting for a leg';say('One leg is outside the cup. It waits rather than pinch it.');if(!(yield* watchFor(7,()=>feetIn(-1.5)||shift()))||!feetIn(-1.5)){state.lifts++;continue}}
  yield* near(0,70*fast)
  if(bodyIn()&&feetIn(0)){trap();state.what='Got it';say('The cup is down and the spider is inside.');yield* P3.wait(1);return true}
  if(!bodyIn()){yield* near(wall?13:34,60);yield* putBack(wall);return ran('It got away under the rim just before the cup was down.')}
  state.lifts++;yield* near(wall?13:30,60)                  // a leg was under the rim: up again at once
 }
 yield* putBack(wall);return ran('It would not sit still for the cup. Stepping back.')
}
function ran(why){state.log.push(why);state.what='Missed';say(why+' Waiting until it sits again.');return false}
function* catchIt(){
 let idle=0,knocks=0
 while(!cup.full){
  if(idle>240)return 'nowhere'
  if(state.tries>=14||state.time>1500)return 'gave up'
  const p=where(),t=sp.drop===null&&sp.mode==='sit'&&target()
  if(t&&!t.no){const r=yield* attempt();if(r===true)return 'caught';if(r==='nowhere'){idle+=6;if(idle>30*(knocks+1)){knocks++;yield* knock()}continue}idle=0;if(sim.arm)yield* down4();yield* P3.wait(1.5);continue}
  state.what='Watching'
  phase(0);if(t&&t.no){
   idle+=TICK
   say(t.no==='under'?'It has gone under the bookcase. The gap is 12 mm: too low for the robot and for the cup. Standing still, some way off, to see whether it comes out.':t.no==='high'?'It sits '+Math.round(t.z/10)+' cm up the wall. The cup reaches to about '+Math.round((WALLZ[1]+15)/10)+' cm. Waiting for it to come down.':t.no==='low'?'It sits '+Math.round(t.z/10)+' cm up the wall: too low for the cup against the wall and too high for the cup on the floor. Waiting for it to move.':'It sits where the cup does not fit, right in a corner. Waiting for it to move.')
   if(idle>(t.no==='under'?200:240))return t.no
   if((t.no==='corner'||t.no==='low'||t.no==='edge')&&idle>30*(knocks+1)){knocks++;yield* knock();continue}
   const d=hyp(sim.pose[0]-p[0],sim.pose[1]-p[1]);if(d<450&&idle>1&&!state.backed){state.backed=true;pace('soft');const w=retreat(p);if(w)yield* go(w,45);continue}
  }else{say('The spider is on the move. Standing still until it sits.');state.backed=false}
  yield
 }
 return 'caught'
}
/** Three taps on the floor with a front foot, to make a spider move that sits where nobody can get at it. */
function* knock(){
 state.what='Tapping the floor';say('It sits where the cup cannot get at it. Three taps on the floor with one front foot, to make it move.')
 const w=where();if(hyp(sim.pose[0]-w[0],sim.pose[1]-w[1])>950){let best=null;for(let k=0;k<20;k++){const c=cs(k*18),q=[w[0]+c[0]*780,w[1]+c[1]*780];if(q[1]<-200&&clear(...q)){const d=hyp(q[0]-sim.pose[0],q[1]-sim.pose[1]);if(!best||d<best.d)best={d,q}}}const p=best&&way(sim.pose,best.q,w);if(p){pace('soft');yield* go(p,55,()=>moved(w,30));if(moved(w,30))return}}
 yield* P3.freeLeg(1);const q=sim.arm.from
 for(let k=0;k<3;k++){yield* P3.arm([q[0],q[1]+16,q[2]+6,q[3]],120);yield* P3.arm(q,420);scare(1.5,[sim.feet[1][0],sim.feet[1][1],0],1000);yield* P3.wait(.25)}
 yield* P3.plantLeg()
}
function retreat(p){let best=null;for(let k=0;k<16;k++)for(const r of [520,650]){const q=[p[0]+r*Math.cos(k*D*22.5),p[1]+r*Math.sin(k*D*22.5)];if(q[1]<-200&&clear(...q)){const d=hyp(q[0]-sim.pose[0],q[1]-sim.pose[1]);if(!best||d<best.d)best={d,q}}}return best&&way(sim.pose,best.q,p)}
const LET=[-430,LOGS-150]                                   // where the cup is set down outside
function* job(){
 state.busy=true;state.time=0;state.tries=state.lifts=state.pauses=state.nowhere=0;state.end=null;state.log=[];phase(0)
 if(!cup.full){
  state.what='Looking';say('Looking where the spider is, without coming closer.');yield* P3.wait(1.2);const r=yield* catchIt()
  if(r!=='caught'){state.end=r;state.busy=false;state.what='Not caught';phase(-1);say(r==='under'?'Not caught. It is still under the bookcase, where the robot cannot go. It says so and leaves it at that. Tap the floor beside it if you want to try again.':r==='high'?'Not caught. It stays too high on the wall. That is a job for a person with a glass and a card.':r==='gave up'?'Not caught after '+state.tries+' tries. It says so instead of chasing the spider round the room.':'Not caught. It keeps to a corner where there is no room for the robot or the cup.');return}
 }
 yield* carry()
}
/** Lift the cup off the floor, or draw it off the wall, and lean away from the wall before turning. */
function* offWall(){
 const c=at(cup.M,[0,0,0]),n=rot(cup.M,[0,0,1]),e=n[2]>.7?rot(cup.M,[-1,0,0]):n;if(n[2]>.7&&c[2]<30)yield* cupTo(add(c,[0,0,32]),40)
 const L=sim.leanAim||L0,b=toBody([0,0,sim.pose[2]],e);yield* P3.lean([L[0]+b[0]*16,L[1]+b[1]*16])
}
function* carry(){
 phase(3);state.what='Closing the card'
 if(cup.held&&cup.card>0){say('Closing the claw slides a thin card along under the cup. When a leg is in the way the card stops until the spider has lifted it.');yield* card(0);yield* P3.wait(.5)}
 phase(4)
 if(cup.held){
  state.what='Turning the cup over';say('The card is shut. Lifting the cup, turning it over slowly and setting it on its post with the card on top.')
  yield* offWall();pace('soft');yield* storeCup();yield* down4()
 }
 state.what='Carrying it out';say('Walking to the door you left open. The spider rides in the cup on the robot’s back.')
 state.cam=null;pace('soft');if(sim.pose[1]<-60)yield* backOff()
 pace('walk');const w=way(sim.pose,[LET[0],LET[1]-200])||[sim.pose,[LET[0],LET[1]-200]];yield* go(w,72)
 state.cam=null;yield* face(90);const e=cs(90),psi=-15,o=toWorld([0,0,90],[HIP[0]+L0[0],HIP[1]+L0[1]]),d=cs(90+psi),pose=[LET[0]-d[0]*FLOORR-o[0],LET[1]-d[1]*FLOORR-o[1],90]
 pace('soft');yield* P3.walk(pose,45,2,1);phase(5);state.what='Setting it down';say('By the wood pile: dark, dry and out of the wind. Setting the cup down and sliding the card open.')
 yield* P3.freeLeg(0);yield* takeCup(psi,[[psi,82,25],[psi,60,58],[psi,46,70]])
 const t={kind:'floor',c:[LET[0],LET[1],1]},L=leanTo(t)||L0;yield* P3.lean(L);yield* cupTo([LET[0],LET[1],1],35);yield* card(1)
 state.what='Waiting';say('Open. Waiting for the spider to come down from the sides of the cup, however long it takes.');sp.goal=LET[0]+span(-150,150);sp.leave=true;if(sp.mode==='sit')sp.until=Math.min(sp.until,span(1,6))
 for(let n=0;n<240*90;n++){if(sp.face===4&&Math.abs(sp.p[0])<30&&Math.abs(sp.p[1])<30&&(sp.mode==='sit'&&sp.until>50))break;yield}
 loose(OUTBOX);sp.leave=false;sit(4);yield* cupTo([LET[0],LET[1]-6,34],22);yield* storeCup();yield* down4()
 sp.mode='logs';sp.until=99;yield* backUp(150);state.what='Letting it go';say('The spider walks off into the wood pile.');yield* watchFor(25,()=>sp.gone)
 state.busy=false;state.end='released';state.what='Done';phase(6);say('Out and unharmed, '+clock(state.time)+' after you asked'+(state.tries>1?', on try number '+state.tries:', at the first try')+'. Press New spider for another one.')
}
function* backUp(d){const e=cs(sim.pose[2]);yield* P3.walk([sim.pose[0]-e[0]*d,sim.pose[1]-e[1]*d,sim.pose[2]],45,6,4)}
function* backOff(){let best=null;for(const b of [180,150,-150,120,-120,90,-90]){const e=cs(sim.pose[2]+b),q=[sim.pose[0]+e[0]*240,sim.pose[1]+e[1]*240,sim.pose[2]];if(clear(q[0],q[1])){best=q;break}}if(best)yield* P3.walk(best,45,8,4)}
/** Stop: whatever it holds goes back on its post; a caught spider stays shut in. */
function* halt(){
 state.what='Stopping';sim.order=[0,0,0]
 if(sim.arm){
  if(cup.held){
   if(cup.full&&cup.card>0&&sp.box===CUPBOX){sp.leave=false;say('There is a spider under the cup. Closing the card first, then stopping.');yield* card(0)}
   yield* offWall()
   yield* storeCup()
  }
  if(!cup.held)yield* down4()
 }else if(sim.leanAim)yield* P3.lean(null)
 if(sp.box===OUTBOX){sp.goal??=LET[0];sp.mode='logs';sp.until=99;state.end='released'}      // already out: it walks off by itself
 state.busy=false;state.what='Stopped';phase(-1);say(sp.box===OUTBOX?'Stopped. The spider is already out of the cup and walks off by itself.':cup.full?'Stopped, standing on four feet. The spider is shut in the cup on its back: press the button to have it taken out.':'Stopped. The cup is back on its post and the robot stands on four feet.')
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')

// ---- a new room: things stand somewhere else, and so does the spider
function deal(s){
 seed=s??Math.floor(Math.random()*1e9);things.length=0
 const kinds=Object.keys(KINDS).sort(()=>rnd()-.5).slice(0,3+Math.floor(rnd()*2))
 for(const k of kinds)for(let n=0;n<60;n++){
  const r=KINDS[k].r,wallish=k!=='ball'&&k!=='stool'&&rnd()<.75,c=wallish?(rnd()<.6?[span(300,XE-r-60),-r-span(12,60)]:[XE-r-span(12,60),pick([span(-650,-r-60),span(-2150,-1700)])]):[span(500,XE-500),span(-2000,-450)]
  if(things.every(o=>hyp(o.c[0]-c[0],o.c[1]-c[1])>o.r+r+430)&&!inCase(c,r+260)&&hyp(c[0]-250,c[1]+1300)>r+420){things.push({k,name:KINDS[k].name,c,r,a:span(0,360)});break}
 }
 Object.assign(sp,{box:ROOMBOX,face:4,fear:0,bold:span(.85,1.6),gone:false,leave:false,hold:0,runs:0,falls:0,drop:null,climb:false,from:null,mode:'sit'});cup.full=false;cup.held=false;cup.card=1
 for(let n=0;n<200;n++){
  const w=rnd();if(w<.34){sp.face=4;sp.p=[span(500,XE-150),span(YS+350,-150),0]}else if(w<.68){sp.face=4;sp.p=rnd()<.65?[span(400,XE-150),-32,0]:[XE-32,pick([span(-650,-150),span(-2000,-1560)]),0]}else{const z=span(60,330);if(rnd()<.6){sp.face=3;sp.p=[span(400,XE-100),0,z]}else{sp.face=1;sp.p=[XE,pick([span(-650,-150),span(-2000,-1560)]),z]}}
  if(hyp(sp.p[0]-250,sp.p[1]+1300)>800&&things.every(o=>hyp(sp.p[0]-o.c[0],sp.p[1]-o.c[1])>o.r+30))break
 }
 aim([rnd()-.5,rnd()-.5,rnd()-.5]);if(sp.face===4&&(sp.p[1]===-32||sp.p[0]===XE-32))aim(sp.p[1]===-32?[pick([-1,1]),0,0]:[0,pick([-1,1]),0]);sp.n=faceN(sp.face);sp.f=sp.h.slice();plantAll();sit(span(8,60))
 P3.teleport(250,-1300,span(-20,60));sim.arm=null;sim.leanAim=null;sim.order=[0,0,0];pace('walk');Object.assign(state,{busy:false,end:null,time:0,tries:0,lifts:0,pauses:0,what:'Waiting',cam:null,backed:false});P3.run(null);phase(-1);cup.last=null;cup.M=cupNow()
 if(live)furnish()
}
/** From which side to look on when the robot stands at pose (or is to stand there): from the side of the cup, with nothing in between. */
function camFor(pose){
 const w=where(),block=[...things,{c:pose,r:95},...[0,1].map(i=>({c:toWorld(pose,home(i)),r:-8})),{c:[CASE.x[0]+145,CASE.y[0]+190],r:200},{c:[CASE.x[0]+145,CASE.y[1]-190],r:200}];let best=-125,b=-99
 for(let z=-174;z<=-6;z+=4){const d=cs(z);let s=.6*Math.abs(Math.sin((z-pose[2])*D))-Math.abs(wrap(z+120))/400;for(const o of block){const x=o.c[0]-w[0],y=o.c[1]-w[1],t=clamp(x*d[0]+y*d[1],0,900);if(hyp(x-d[0]*t,y-d[1]*t)<o.r+45)s-=o.r<0?.35:1}if(s>b){b=s;best=z}}
 return best
}

const wasAir=[false,false,false,false]
app.tick=dt=>{
 cup.M=cupNow();const c=at(cup.M,[0,0,20])
 // what the spider notices: every footfall through the floor, the body and the cup through the air
 for(let i=0;i<4;i++){if(wasAir[i]&&!sim.air[i])scare(.36*(set.step/14)*(set.rate/1.5)*span(.55,1.5),[sim.feet[i][0],sim.feet[i][1],0],220);wasAir[i]=sim.air[i]}
 if(cup.held&&cup.last){const v=len(sub(c,cup.last))/dt;cup.v+=(v-cup.v)*.1;if(sp.box!==CUPBOX)scare(cup.v/100*dt*.95,c,95)}
 cup.last=c
 mind(dt);if(!sp.gone){if(sp.drop===null)legs8(dt);body8(dt)}
 if(state.busy)state.time+=dt
 if(audit.on)check_()
}
const audit={on:false,n:0,joints:0,wall:0,notes:[]}
const BOXES=[[[-69,-76,0],[70,76,59]],[[0,-51,0],[98,51,35]],[[-59,-53,42],[59,53,59]]].map(([lo,hi])=>({c:lo.map((v,k)=>(v+hi[k])/2),u:[[1,0,0],[0,1,0],[0,0,1]],e:lo.map((v,k)=>(hi[k]-v)/2)}))
function cupHits(){                                       // the cup against the robot itself, as boxes
 if(!cup.held)return null
 const K=mul(frames(0,sim.q[0])[2],KM),b={c:at(K,[0,0,19]),u:[0,1,2].map(k=>[K[k*4],K[k*4+1],K[k*4+2]]),e:[44,42,20]}
 if(BOXES.some(o=>boxHit(b,o)))return 'body';for(const i of [1,2,3])if(boxes(i,sim.q[i]).some(o=>boxHit(b,o)))return legs[i];return null
}
function check_(){
 if(++audit.n%8)return
 if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b)){audit.joints++;if(audit.notes.length<12)audit.notes.push(['joint',state.what,sim.q.map(q=>q.map(Math.round)).join(' | '),sim.bad.join()])}
 const h=cupHits();if(h){audit.own=(audit.own||0)+1;if(audit.notes.length<12)audit.notes.push([h,state.what,sim.q[0].map(Math.round).join()])}
 for(const u of [-44,44])for(const v of [-42,42])for(const z of [0,40]){const p=at(cup.M,[u,v,z]);if(p[2]<-1.5||(p[1]<0||p[0]>DOOR[1]||p[0]<DOOR[0])&&Math.abs(p[1])<100&&p[1]>1.5||p[0]>XE+1.5||p[1]<0&&inCase(p,-2)){audit.wall++;if(audit.notes.length<12)audit.notes.push(['cup',state.what,p.map(Math.round).join(),sim.q[0].map(Math.round).join()]);return}}
}
const report=()=>({end:state.end,nowhere:state.nowhere||0,t:Math.round(state.time),tries:state.tries,runs:sp.runs,lifts:state.lifts,pauses:state.pauses,what:state.what,busy:state.busy,mode:sp.mode,log:state.log.slice(-6),joints:audit.joints,own:audit.own||0,wall:audit.wall})

//PAGE ---- the room to look at
const look={things:{},t:0}
let blendOn=0
const glass=(g,o,a)=>{const m=put(g,{cast:false,...o,hide:()=>{if(live){gl.enable(gl.BLEND);gl.blendColor(0,0,0,a);gl.blendFuncSeparate(gl.CONSTANT_ALPHA,gl.ONE_MINUS_CONSTANT_ALPHA,gl.ZERO,gl.ONE);gl.depthMask(false);blendOn=1}return false}});return m}
const glassEnd=()=>put(box([0,0,0],[1,1,1]),{cast:false,hide:()=>{if(live&&blendOn){gl.disable(gl.BLEND);gl.depthMask(true);blendOn=0}return true}})
const blob=(c,rad,m=P3.ONE,n=14)=>P3.moved(cushion(c,rad,1,1,n),m)
/** A reading corner beside the garden door. Skirting boards lie flush in the wall, so that the cup can lie flat against it. */
function room(){
 const Q=DECOR,K=DECOR_STUDY,M=Q.M,WALL='#e4d3b0',W=100,nh=e=>e[1]>0&&view.at[1]<W,niche=e=>e[1]>0,eh=e=>e[0]>XE,s0=seed,OAK='#a8744a',NX_=1330,NW=1260,NZ=570;seed=5
 Q.planks({x0:-1900,y0:-4300,x1:XE,y1:0,w:138,l:1700,color:'#cdb997',dir:'y',vary:.07,seed:8})
 // walls, without anything standing out below 56 cm where the spider walks and the cup lies on them
 const w={color:WALL,h:2450,t:W,skirt:false};Q.wall({...w,hide:nh,from:[XE,0],to:[-1900,0],openings:[{a:XE-DOOR[1],b:XE-DOOR[0],z0:0,z1:2020},{a:XE-NX_-NW/2,b:XE-NX_+NW/2,z0:NZ,z1:NZ+1300}]});Q.wall({...w,from:[XE,-4300],to:[XE,0]});Q.wall({...w,from:[-1900,0],to:[-1900,-4300],color:'#d9c7a4'})
 const skirt=(p,q,hide)=>{put(box(p,q),{...M.trim,cast:false,hide})},line=(p,q,hide)=>put(box(p,q),{color:'#8d8066',mat:'paint',cast:false,hide})
 for(const [x0,x1] of [[DOOR[1]+62,XE],[-1900,DOOR[0]-62]]){skirt([x0,-.6,0],[x1,0,92],nh);line([x0,-.7,92],[x1,0,95],nh);line([x0,-.75,78],[x1,0,79.2],nh)}skirt([XE-.6,-4300,0],[XE,0,92],eh);line([XE-.7,-4300,92],[XE,0,95],eh);line([XE-.75,-4300,78],[XE,0,79.2],eh)
 // the garden door, open
 K.casing({at:[0,0,0],x0:DOOR[0],x1:DOOR[1],z:2020,w:62,depth:14,jamb:W+8,hide:nh})
 put(roundBox([DOOR[0],-4,-6],[DOOR[1],W+4,1.2],1,1),{color:'#a7a49c',mat:'stone',cast:false})
 {const x=DOOR[0]-4,t=[],g=(a,b)=>t.push(roundBox([x-42,...a],[x,...b],3,1));g([W,10],[W+82,2010]);g([W+698,10],[W+780,2010]);g([W,10],[W+780,170]);g([W,1910],[W+780,2010]);g([W,800],[W+780,880]);for(const z of [1230,1570])t.push(box([x-31,W+80,z-11],[x-11,W+700,z+11]));t.push(box([x-31,W+379,880],[x-11,W+401,1910]));for(const [y0,y1] of [[W+82,W+380],[W+400,W+698]])t.push(box([x-28,y0,170],[x-14,y1,800]),roundBox([x-36,y0+34,206],[x-6,y1-34,764],5,1));put(merge(t),{color:'#5f7f78',mat:'gloss',rough:.4});put(merge([tube([[x+2,W+739,1010],[x+45,W+739,1010],[x+48,W+720,1010],[x+48,W+630,1010]],8,10),roundBox([x,W+722,930],[x+5,W+756,1060],3,1)]),{...M.brass});put(merge([240,1000,1780].map(z=>cylinder([x+4,W+2,z-45],[x+4,W+2,z+45],7,10))),{...M.brass})}
 put(box([-1900,0,-20],[XE,W+4,-1.5]),{color:'#8d8066',mat:'paint',cast:false})
 // the terrace: boards, wood pile, a tub, a watering can; lawn, hedge and fence behind
 const deck=[[],[],[]];let n=0;for(let y=W+4;y<1700;y+=112)deck[(n++*2)%3].push(...[[-1900,-420+(n%2)*500],[-420+(n%2)*500,1500]].map(([a,b])=>roundBox([a+2,y,-24],[b-2,y+106,0],3,1)))
 deck.forEach((g,k)=>put(merge(g),{color:['#a08f78','#ab9a82','#978670'][k],mat:'rawwood',grain:Q.X,cast:false}));put(box([-1900,W,-40],[1500,1700,-19]),{color:'#38332c',cast:false,mat:'soil'})
 put(box([-5200,-600,-70],[-1905,6200,-48]),{color:'#86a062',mat:'carpet',cast:false,scale:4});put(box([-1905,1702,-70],[4600,6200,-48]),{color:'#86a062',mat:'carpet',cast:false,scale:4})
 const seen={hide:()=>false,cast:false},pot={hide:e=>e[1]<W}                              // behind the wall: not part of the contact shadows, pots only drawn from outside
 K.hedge({...seen,at:[-200,3300,-50],w:6400,h:1250,d:500});K.fence({...seen,at:[-3300,1700,-50],turn:90,w:4600,h:1500});K.hedge({...seen,at:[-2960,900,-50],turn:90,w:1900,h:620,d:360,color:'#6f8f56',seed:5});Q.plant({...seen,at:[-2300,2600,-50],h:2300,r:1,kind:'fig',potH:2,color:'#5d432c',seed:6});Q.plant({...seen,at:[1500,2700,-50],h:2500,r:1,kind:'fig',potH:2,color:'#5d432c',seed:3})
 {const out=(x0,x1)=>Q.piece({at:[0,0,0],cast:false,hide:e=>e[1]<W||view.at[1]<W},to=>{to(M.trim,box([x0-4,W,0],[x0+44,W+26,2300]),box([x1-44,W,0],[x1+4,W+26,2300]));for(let z=0;z<2300;z+=150)to({color:z%300?'#e9e3d6':'#e4decf',mat:'paint'},{p:[x0,W+16,z,x1,W+16,z,x1,W+2,z+150,x0,W+2,z+150,x0,W+2,z,x1,W+2,z],i:[1,0,3,1,3,2,0,1,5,0,5,4]})});out(DOOR[1]+62,NX_-NW/2-60);out(-1900,DOOR[0]-62)}
 Q.piece({at:[0,0,0]},to=>{let k=0;for(const [row,c] of [[0,4],[1,3],[2,2]])for(let j=0;j<c;j++){const rr=span(43,50),y=LOGS+50+j*100+row*50,z=48+row*84;K.log(to,-760+span(-20,20),-150+span(-20,20),y,z,rr,++k)}for(const x of [-800,-108])to(Q.wood('#8a7660',Q.Z,'rawwood'),roundBox([x-18,LOGS+30,0],[x+18,LOGS+66,430],4,1),roundBox([x-18,LOGS+350,0],[x+18,LOGS+386,430],4,1))})
 Q.plant({...pot,at:[620,1420,0],h:760,r:150,kind:'fern'});Q.plant({...pot,at:[-1500,1350,0],h:760,r:120,kind:'herb',color:'#d8d0bf',potMat:'ceramic'});Q.plant({...pot,at:[-1230,1480,0],h:420,r:95,kind:'fern',seed:4})
 // the reading corner: a seat built into the wall by the window, a lamp, books
 K.windowSeat({at:[NX_,0,0],w:NW,z0:NZ,h:1300,d:470,color:'#74907f',pad:'#c57f5c',hide:niche});K.wallLamp({at:[2190,0,1420],on:true,hide:nh});scene.lamps.push({p:[2190,-200,1540],color:'#ffd49a',power:.6,reach:1100})
 K.pegs({at:[330,0,1640],w:540,drop:640,hide:nh});Q.picture({at:[2440,0,1560],w:300,h:390,art:'leaf',frame:'#4a3728',hide:nh})
 // somebody's chair, south of where the robot and the spider go
 Q.armchair({at:[2230,-3060,0],turn:-118,w:800,d:780,fabric:'#74907f',pillows:['#e6d9bf']});Q.floorLamp({at:[2540,-3560,0],h:1480,on:true})
 // book case with a 12 mm gap under it; left out of the picture when the camera is inside it or behind it
 const bh=e=>e[0]>CASE.x[0]-60&&e[1]>CASE.y[0]-120&&e[1]<CASE.y[1]+120&&e[2]<1250,cx=(CASE.x[0]+CASE.x[1])/2,cy=(CASE.y[0]+CASE.y[1])/2
 K.bookcase({at:[cx,cy,0],turn:-90,w:CASE.y[1]-CASE.y[0],d:CASE.x[1]-CASE.x[0],h:1100,gap:CASE.gap,color:OAK,hide:bh});Q.plant({at:[cx+10,cy-240,1100],h:330,r:75,kind:'trailing',color:'#d8d3c6',potMat:'ceramic',hide:bh});Q.clock({at:[XE,cy+30,1640],turn:-90,r:160,color:'#a8744a',hide:eh});Q.tableLamp({at:[cx,cy+240,1100],h:380,color:'#c9785a',on:true,hide:bh});Q.bookStack({at:[cx,cy+20,1100],turn:80,n:3,hide:bh})
 Q.picture({at:[XE,-1980,1450],turn:-90,w:520,h:680,art:'abstract',frame:'#4a3728',hide:eh})
 Q.sunbeam({at:[1000,-1000],u:250,z:520,w:1500,h:1300,far:2300,k:.5})
 seed=s0
 // things that stand about, each made once at the middle of the floor
 const T=look.things
 T.plant=Q.plant({h:640,r:84,potH:190,kind:'snake',color:'#d9d2c6',potMat:'ceramic'})
 T.basket=[...Q.basket({r:142,h:290,color:'#b98f55'}),...K.yarn({r:122,h:276})]
 T.stool=[...Q.stool({h:432,r:168,color:'#a9713f'}),...Q.magazines({at:[-10,0,432],scale:.8,turn:20,colors:['#6f8f8a','#e6dcc6']})]
 T.boots=K.boots({})
 T.ball=K.toyBall({r:70})
}
function furnish(){for(const [k,list] of Object.entries(look.things)){const o=things.find(t=>t.k===k);for(const m of list){m.visible=!!o;if(o)m.model=mul(move(o.c[0],o.c[1],0),turnZ(o.a))}}}

// the cup, its card and its post
const CARDPATH=[[41,.7],[-41,.7],[-44,2.5],[-45.2,6],[-45.2,39],[-43,43],[-39,44.4],[46,44.4]]
const pathLen=CARDPATH.map((p,k)=>k?hyp(p[0]-CARDPATH[k-1][0],p[1]-CARDPATH[k-1][1]):0).reduce((a,v)=>(a.push((a[a.length-1]||0)+v),a),[])
function onPath(s){let k=1;while(k<pathLen.length-1&&pathLen[k]<s)k++;const u=(s-pathLen[k-1])/(pathLen[k]-pathLen[k-1]),a=CARDPATH[k-1],b=CARDPATH[k];return [a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u]}
function cardMesh(){const P=[],I=[],n=22,s0=cup.card*87;for(let k=0;k<=n;k++){const [x,z]=onPath(s0+k/n*85);P.push(x,-40,z,x,40,z)}for(let k=0;k<n;k++)I.push(2*k,2*k+1,2*k+2,2*k+1,2*k+3,2*k+2);return {p:P,n:P3.normals(P,I),i:I}}
function cupBuild(){
 const loop=(h,r,z)=>{const o=[];for(const [cx,cy,a] of [[h-r,h-r,0],[r-h,h-r,90],[r-h,r-h,180],[h-r,r-h,270]])for(let j=0;j<=6;j++){const w=(a+j*15)*D;o.push([cx+r*Math.cos(w),cy+r*Math.sin(w),z])}return o}
 look.cup=[put(P3.merge([tube(loop(43.3,9,1.9),1.9,8,true),tube([[-45.2,-41,39],[-45.2,-41,5]],1.1,6),tube([[-45.2,41,39],[-45.2,41,5]],1.1,6)]),{color:'#eef5f5',mat:'glass',rough:.12}),put(P3.merge([tube(loop(41.2,8,39.4),.75,6,true),tube(loop(42.3,9,5.4),.5,5,true)]),{color:'#ffffff',mat:'glass',cast:false}),
  put(P3.merge([tube([[10,-24,42],[10,-24,60],[10,24,60],[10,24,42]],2.6,10),box([-2,-28,41],[22,28,43])]),{color:'#ff6a00',mat:'plastic',rough:.35})]
 look.card=put(cardMesh(),{color:'#f1c46b',dynamic:true,mat:'paper'})
 // a fork on the tray holds the cup by its two sides
 const p=(x,y,z)=>at(PARKM,[x,y,z]),f=[];for(const s of [1,-1]){const a=p(0,s*47,24),b=p(-26,s*47,24),c=p(26,s*47,24),foot=[clamp(a[0],-45,45),clamp(a[1]*.9,-44,44),59];f.push(tube([foot,[foot[0],foot[1],90],a],3.2,10),tube([b,c],3.4,10),cylinder([foot[0],foot[1],58],[foot[0],foot[1],62],9,14));for(const q of [-26,26])f.push(tube([p(q,s*47,24),p(q,s*46,41),p(q,s*39,44)],2.4,8))}
 look.fork=put(P3.merge(f),{color:'#2b2f33',mat:'plastic'})
}
/** The clear shell: a square cup with round corners, its sides leaning in a little towards a flat top; and the light along its corners. */
const corner=(h,r)=>u=>{const a=u*4%1,k=Math.floor(u*4)%4,q=[[h-r,h-r],[r-h,h-r],[r-h,r-h],[h-r,r-h]],w=(k*90+Math.min(1,a*2)*90)*D,p=[q[k][0]+r*Math.cos(w),q[k][1]+r*Math.sin(w)];if(a<.5)return p;const n=(k+1)%4,e=[q[n][0]+r*Math.cos((k*90+90)*D),q[n][1]+r*Math.sin((k*90+90)*D)],t=a*2-1;return [p[0]+(e[0]-p[0])*t,p[1]+(e[1]-p[1])*t]}
function cupShell(){return DECOR.sheet(64,10,(u,v)=>{const z=v<.55?v/.55*34:v<.8?34+6.2*Math.sin((v-.55)/.25*Math.PI/2):40.3,h=v<.55?42-1*v/.55:v<.8?41-5*(1-Math.cos((v-.55)/.25*Math.PI/2)):36*(1-(v-.8)/.2),[x,y]=corner(Math.max(.1,h),Math.min(8,h))(u);return [x,y,z+.5]})}
function cupGleam(){const g=[];for(const [a,b] of [[-1,-1],[1,-1],[1,1],[-1,1]])g.push(tube([[a*39.7,b*39.7,7],[a*39.2,b*39.2,32]],.55,5));g.push(P3.moved(box([-.8,0,0],[.8,.2,20]),move(-26,-42.2,9)),P3.moved(box([-2,0,0],[2,.2,20]),move(-20,-42.2,9)));return merge(g)}
// the spider: a body of three rounded parts, eight legs of four pieces each, drawn from where its feet really are
const SEG=6,LEGN=8*4*2*SEG,lm={p:new Float32Array(LEGN*3),n:new Float32Array(LEGN*3),i:[]}
for(let k=0;k<32;k++)for(let j=0;j<SEG;j++){const o=k*2*SEG,a=o+j,b=o+(j+1)%SEG;lm.i.push(a,a+SEG,b,b,a+SEG,b+SEG)}
const ringC=[...Array(SEG)].map((_,j)=>[Math.cos(j/SEG*2*Math.PI),Math.sin(j/SEG*2*Math.PI)])
function spiderBuild(){
 const {skin,egg,smin}=DECOR_STUDY,e=(c,r)=>egg(c,r),ch=e([2.9,0,.5],[4.7,3.9,2.5]),hd=e([6.4,0,.9],[2.5,2.3,2]),ab=e([-6.8,0,1.3],[6.9,4.7,4.1]),tip=e([-12.6,0,.7],[2.1,1.5,1.4]),body=p=>smin(smin(ch(p),hd(p),1.6),smin(ab(p),tip(p),1.4),.9),near=(g,m)=>({p:g.p.map((v,k)=>v+g.n[k]*m),n:g.n,i:g.i})
 look.legs=put({p:lm.p,n:lm.n,i:lm.i},{color:'#8a6646',dynamic:true,mat:'plastic',rough:.6})
 const g=skin(body,[-16,-6.6,-3.6],[10.6,6.6,7.4],.6)
 // markings: a pale stripe down the back, pairs of soft spots, a light edge round the front part
 const pale=([x,y,z])=>{const a=Math.abs(y);return Math.min(z-1.2,Math.max(x>-1?Math.min(.75-a,4.8-x):1.25-a-.45*Math.abs(Math.sin(x*1.15)),.95-Math.hypot((x+3.6)*.9,a-2.5),.95-Math.hypot((x+6.7)*.9,a-2.7),.8-Math.hypot((x+9.5)*.9,a-2.1)))},[light,coat]=DECOR_STUDY.split(g,pale)
 look.body=[put(merge([coat,...[1,-1].flatMap(s=>[tube([[7.6,s*1.5,-.2],[10.2,s*2.7,.7],[12,s*2.5,-.5],[12.9,s*2,-1.8]],.62,8),P3.cushion([12.9,s*2,-1.9],[.95,.8,.8],1,1,6),tube([[-13.8,s*.5,.6],[-15.4,s*.8,.7]],.42,6)])]),{color:'#7d5b3e',mat:'leaf',rough:.6}),
  put(light,{color:'#d3b083',mat:'leaf',rough:.65}),
  put(merge([[8.5,.85,1.75,.62],[8.2,1.75,1.55,.45],[7.7,.8,2.55,.5],[7,1.7,2.35,.42]].flatMap(([x,y,z,q])=>[1,-1].map(s=>P3.cushion([x,s*y,z],[q,q,q],1,1,8)))),{color:'#15110e',mat:'glass',rough:.08})]
}
function seg(k,a,b,ra,rb){
 const t=norm(sub(b,a)),u=norm(cross(t,Math.abs(t[2])<.9?[0,0,1]:[1,0,0])),v=cross(t,u),o=k*2*SEG
 for(let e=0;e<2;e++)for(let j=0;j<SEG;j++){const c=ringC[j],q=3*(o+e*SEG+j),P=e?b:a,r=e?rb:ra;for(let m=0;m<3;m++){const d=u[m]*c[0]+v[m]*c[1];lm.p[q+m]=P[m]+d*r;lm.n[q+m]=d}}
}
function spiderShow(){
 const M=local(),W=at(M,sp.p),n=norm(rot(M,sp.n)),f=norm(rot(M,sp.f)),l=cross(n,f),up=sp.v>0?5.6:5,B=[...f,0,...l,0,...n,0,...add(W,scl(n,up)),1];look.B=B
 for(const o of [look.legs,...look.body])o.visible=!sp.gone;if(sp.gone)return
 for(const o of look.body)o.model=B
 sp.feet.forEach((ft,i)=>{
  const s=i&1?-1:1,k=i>>1,h=at(B,[6.2-k*2.1,s*2.9,-.4]),e=at(M,ft.p),d=sub(e,h),flat=sub(d,scl(n,dot3(d,n))),L=len(flat),a=norm(flat),H=5+Math.max(0,24-L)*.55,o=dot3(d,n)
  const p1=add(h,add(scl(a,L*.30),scl(n,H))),p2=add(h,add(scl(a,L*.66),scl(n,H*.55+o*.4))),p3=add(e,add(scl(a,-L*.12),scl(n,1.1)))
  seg(i*4,h,p1,1,.85);seg(i*4+1,p1,p2,.85,.6);seg(i*4+2,p2,p3,.6,.42);seg(i*4+3,p3,e,.42,.3)
 })
 refresh(look.legs.mesh,lm)
}

// ---- the page
const VIEWS={Room:{az:-119,el:21,dist:4700,at:[1270,-660,460]},'North wall':{az:-103,el:12,dist:3900,at:[1400,-60,560]},'From above':{az:-90,el:87,dist:6200,at:[800,-700,0]},'Wood pile':{az:-9,el:17,dist:2500,at:[-460,640,190]}}
const cam={mode:null,auto:true,shown:0},taps=[]
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.mode==='robot');$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#rush').setAttribute('aria-pressed',state.rush)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
 document.querySelectorAll('#views button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='Close to the spider'&&cam.mode==='spider'))
}
/** A direction near az from which nothing that stands about hides the spider. */
const freeAz=(w,az)=>{for(const k of [0,-25,25,-50,50,-75,75]){const c=Math.cos((az+k)*D),q=Math.sin((az+k)*D);if(things.every(o=>{const x=o.c[0]-w[0],y=o.c[1]-w[1],t=clamp(x*c+y*q,0,460);return hyp(x-c*t,y-q*t)>o.r+25}))return az+k}return az}
const follow=m=>{cam.mode=m;cam.auto=true;if(m==='robot'){view.dist=Math.min(view.dist,1150);view.el=26}if(m==='spider'){view.dist=330;view.el=30}marks()}
const HELLO='Press Take it outside. Click the floor or a wall to tap it and startle the spider.'
function page(){
 P3.buttons('#views',[...Object.keys(VIEWS),'Close to the spider'],n=>{if(VIEWS[n]){Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.mode=null;marks()}else follow('spider')})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{cam.mode==='robot'?(cam.mode=null,marks()):follow('robot')}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#rush').onclick=()=>{state.rush=!state.rush;marks();say(state.rush?'It will now hurry: quick steps and quick arm movements all the way.':'Back to walking softly.')}
 $('#go').onclick=()=>{if(state.busy)return;if(state.end==='released'){deal();}app.paused=false;if(!cam.mode)follow('robot');marks();P3.run(job)}
 $('#stop').onclick=()=>{if(state.busy)P3.run(halt)}
 $('#new').onclick=()=>{deal();say('Another room, another spider. '+HELLO);marks()}
 let down=null
 stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY,performance.now()]})
 stage.addEventListener('pointermove',e=>{if(down&&hyp(e.clientX-down[0],e.clientY-down[1])>6)cam.auto=false})
 stage.addEventListener('pointerup',e=>{
  if(!down||hyp(e.clientX-down[0],e.clientY-down[1])>5||performance.now()-down[2]>500){down=null;return}
  down=null;const b=stage.getBoundingClientRect(),r=P3.ray(e.clientX-b.left,e.clientY-b.top);let best=null
  for(const [k,v] of [[2,0],[1,0],[0,XE]]){if(Math.abs(r.dir[k])<1e-6)continue;const t=(v-r.from[k])/r.dir[k],p=add(r.from,scl(r.dir,t));if(t>0&&(!best||t<best.t)&&p[2]>-1&&p[2]<2300&&p[0]<XE+1&&p[1]<1)best={t,p}}
  if(best){taps.push({p:best.p,t:performance.now()});scare(2.6,best.p,330)}
 })
 scene.labels=[{p:()=>sp.gone?null:where(),text:'The spider, about 4.5 cm across its legs',dx:30,dy:-60},{p:()=>at(cup.M,[0,0,40]),text:'Clear cup, 8 × 8 cm inside',dx:-190,dy:-50},{p:()=>at(cup.M,[-45,0,30]),text:'Thin card in a groove: closes the mouth',dx:-260,dy:40},
  {p:[CASE.x[0],(CASE.y[0]+CASE.y[1])/2,6],text:'12 mm gap: the spider fits, the robot does not',dx:-300,dy:60},{p:[-450,LOGS+40,120],text:'Wood pile, where it is let go',dx:-60,dy:-90},{p:[DOOR[1],0,900],text:'You have opened this door',dx:-40,dy:-110},{p:[2200,-1,(WALLZ[1]+15)],text:'The cup reaches this high on a wall: '+Math.round((WALLZ[1]+15)/10)+' cm',dx:-120,dy:-70}]
 for(const l of scene.labels){const p=l.p;l.p=()=>{const w=typeof p==='function'?p():p,q=w&&P3.project(w);return q&&q[0]>0&&q[0]<stage.clientWidth&&q[1]>0&&q[1]<stage.clientHeight?w:null}}      // only label what is in the picture
 app.speed=2;marks();say(HELLO)
}
const MOOD={sit:'Sitting',walk:'Walking about',run:'Running!',logs:'Off home'}
app.frame=dt=>{
 for(const o of [...look.cup,look.glass,...(look.inner||[])])if(o)o.model=cup.M;look.card.model=cup.M
 if(look.shownCard!==cup.card){look.shownCard=cup.card;refresh(look.card.mesh,cardMesh())}
 look.fork.model=P3.robotBase();spiderShow()
 const b=at(P3.robotBase(),[0,0,30]),w=sp.gone?at(cup.M,[0,0,0]):where(),k=1-Math.exp(-dt/.35)
 if(cam.mode){
  const near=state.busy&&(cup.held||state.stage>=2&&state.stage<=3),to=cam.mode==='spider'?w:near?mix(b,at(cup.M,[0,0,20]),.6):b;view.at=mix(view.at,to,k)
  if(cam.auto&&cam.mode==='robot'){view.dist+=((near?640:1200)-view.dist)*(1-Math.exp(-dt/.8));view.el+=((near?46:27)-view.el)*(1-Math.exp(-dt/.8));const az=sim.pose[1]>120||state.stage===5?-13:state.cam??-128;view.az+=wrap(az-view.az)*(1-Math.exp(-dt/1.1))}
  if(cam.auto&&cam.mode==='spider'){const az=freeAz(w,sim.pose[1]>120?-13:state.busy&&state.cam!==null?state.cam:-128);view.az+=wrap(az-view.az)*(1-Math.exp(-dt/1.1))}
 }
 scene.centre=view.at.slice();scene.radius=clamp(view.dist*.72,420,2900)
 if(performance.now()-cam.shown>150){cam.shown=performance.now()
  P3.stats([['Spider',sp.gone?'In the wood pile':sp.box===CUPBOX?'In the cup':refuge()?'Under the bookcase':MOOD[sp.mode]],['How alarmed it is',sp.gone?'0 %':Math.round(Math.min(1,sp.fear/sp.bold)*100)+' %'],['Tries',state.tries],['Time',clock(state.time)],['Now',state.what]])}
}
app.overlay=fg=>{
 if(!sp.gone&&view.dist>600){const p=P3.project(where());if(p){fg.strokeStyle='#10261c';fg.lineWidth=3.5;fg.beginPath();fg.arc(p[0],p[1],15,0,7);fg.stroke();fg.strokeStyle='#9ad3b4';fg.lineWidth=1.7;fg.beginPath();fg.arc(p[0],p[1],15,0,7);fg.stroke()}}
 const now=performance.now();for(const t of taps){const a=(now-t.t)/700,p=a<1&&P3.project(t.p);if(p){fg.strokeStyle='rgba(208,80,31,'+(1-a)+')';fg.lineWidth=2.5;fg.beginPath();fg.arc(p[0],p[1],6+a*34,0,7);fg.stroke()}}while(taps.length&&now-taps[0].t>700)taps.shift()
}
if(live){room();cupBuild();spiderBuild();look.glass=glass(cupShell(),{color:'#dff1f4',mat:'glass',rough:.05},.17);look.inner=[glass(cupGleam(),{color:'#ffffff',mat:'flat',emit:.4},.34)];glassEnd();scene.sky='#dfe6e4';scene.sun=P3.norm([-.42,-.6,.95])}
deal(typeof location!=='undefined'&&/seed=(\d+)/.test(location.search||'')?+RegExp.$1:7919)
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:220,max:9000})
if(live){page();P3.start()}
return {sp,cup,state,things,audit,deal,job,halt,report,stances,target,choose,way,level,FLOORR,WALLZ,cupNow,where,scare,follow,get end(){return state.end}}
})()
if(typeof module!=='undefined')module.exports=SPIDER
