'use strict'
// Sweeping a flight of stairs: the steps, the dirt, the rail lift that gets the robot from step to step, its two brushes, how it
// feels for the edge, and the routine. Loaded after play3d.js. x uphill, y from the wall towards the banister, z up, mm.
// Also runs in Node without a screen (module.exports). The robot's real place and the place it believes it is in are kept apart:
// everything it decides uses the belief, everything that happens uses the real place.
const STAIRS=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{}
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const R=(a,b)=>a+(b-a)*rnd()

// ---- the flight. Step k (1..N) has its front edge at x=edge(k) and its top at z=k*RISE; N+1 is the landing, 0 the hall floor.
const N=5,RISE=180,GO=255,OVER=25,DEPTH=GO+OVER,W=840      // rise, going, how far each edge stands out over its riser, clear depth and width of a step
const edge=k=>(k-1)*GO,riser=k=>edge(k+1)+OVER              // the riser at the back of step k
const levelAt=x=>x<0?0:Math.min(N+1,Math.floor(x/GO)+1)
const TRAY={x0:-132,x1:OVER-4,h:14}                         // the long dust tray at the foot of the stairs
const stuck=[]                                              // things left on the steps: {k,y0,y1,name}

// ---- the lift: a level deck on a rail along the wall. s: the step it is level with (0 = hall floor), any number in between while it moves
const DECK={y:235,half:170,gap:22,slab:10,flap:46,v:70,a:140}
const deck={s:0,to:0,v:0,flap:1,flapTo:1,moving:false,blocked:false,charging:false}   // flap 1: up, 0: lying on the edge of the step
const deckX=(s=deck.s)=>edge(s)-DECK.gap-DECK.half,deckZ=(s=deck.s)=>Math.max(DECK.slab,s*RISE)
const onDeck=(x,y,m=0)=>Math.abs(x-deckX())<DECK.half-m&&Math.abs(y-DECK.y)<DECK.half-m
const onFlap=(x,y)=>deck.flap<.05&&x>=deckX()+DECK.half-1&&x<deckX()+DECK.half+DECK.flap&&Math.abs(y-DECK.y)<DECK.half
const SLOPE=Math.hypot(GO,RISE)
const stepLevel=x=>levelAt(x)*RISE
// at the bottom the deck stands on the hall floor and its flap is a small ramp down
bot.ground=(x,y)=>onDeck(x,y)?deckZ():onFlap(x,y)&&stepLevel(x)<deckZ()-1?deckZ()*(deck.s<.05?1-(x-deckX()-DECK.half)/DECK.flap:1):state.k===0&&x<OVER?0:stepLevel(x)       // a foot on the hall floor may be under the edge of step 1
const riding=()=>sim.feet.every(f=>onDeck(f[0],f[1],4))
function deckStep(dt){
 const on=sim.feet.filter(f=>onDeck(f[0],f[1],4)).length,near=sim.feet.filter(f=>onDeck(f[0],f[1],-DECK.gap-12)).length
 const clear=(near===0||(on===4&&P3.still()))&&deck.flap>.98,d=deck.to-deck.s,want=clear?Math.sign(d)*Math.min(DECK.v,Math.sqrt(2*DECK.a*Math.abs(d)*SLOPE)):0
 deck.flap+=clamp((Math.abs(d)>.002?1:deck.flapTo)-deck.flap,-dt/.6,dt/.6)
 deck.v+=clamp(want-deck.v,-DECK.a*dt*(clear?1:3),DECK.a*dt)
 const x=deckX(),z=deckZ();deck.s+=deck.v*dt/SLOPE
 if(clear&&Math.abs(d)<.001&&Math.abs(deck.v)<9){deck.s=deck.to;deck.v=0}
 deck.moving=Math.abs(deck.v)>.5;deck.blocked=!clear&&Math.abs(d)>.01&&deck.flap>.98
 const dx=deckX()-x,dz=deckZ()-z
 if(dx||dz){                                                // whatever is on the deck goes with it
  if(on===4){sim.pose[0]+=dx;for(const f of sim.feet)f[0]+=dx;for(const f of sim.from)f[0]+=dx;bot.z+=dz}
  for(const p of bits)if(p.deck){p.p[0]+=dx;p.p[2]+=dz}
 }
}

// ---- the dirt. Bits are single things that are pushed, slide, fall and bounce. Fine dust is an amount for every 20 mm square.
const CELL=20,CX=DEPTH/CELL,CY=W/CELL
const bits=[],dust=Array.from({length:N+1},()=>new Float32Array(CX*CY)),tally={bits:1,dust:1,tray:0,cloth:0,hair:0,other:0}
const KIND={
 grit:{r:[1,2.5],slip:.06,drag:0,bounce:.3},hair:{r:[8,15],slip:.02,drag:9,bounce:0},fluff:{r:[5,10],slip:.01,drag:12,bounce:0},
 brick:{r:[8,8],slip:0,drag:0,bounce:.35},coin:{r:[9,9],slip:0,drag:0,bounce:.2}}
const HOUSES=[{name:'a dog that sheds',grit:34,hair:20,fluff:5,dust:.75},{name:'sandy shoes',grit:80,hair:6,fluff:3,dust:.6},{name:'nobody has swept for weeks',grit:40,hair:11,fluff:12,dust:1},{name:'long hair and biscuit crumbs',grit:58,hair:14,fluff:4,dust:.65}]
let house=HOUSES[0],dustDirty=new Array(N+1).fill(true),bitsDirty=true
/** Most of it lies where no foot treads: along the riser and in the two corners. */
function spot(k){
 for(;;){
  const x=edge(k)+5+rnd()*(DEPTH-10),y=5+rnd()*(W-10),back=riser(k)-x,side=Math.min(y,W-y),mid=Math.exp(-(((y-W/2)/150)**2))
  if(rnd()<(.13+.95*Math.exp(-back/38)+.75*Math.exp(-side/48))*(1-.6*mid*(back>60?1:.4)))return [x,y]
 }
}
function addBit(kind,k,col){const K=KIND[kind],[x,y]=spot(k);bits.push({kind,col,r:R(...K.r),p:[x,y,k*RISE],v:[0,0,0],a:rnd()*6.28,w:0,air:false,k,stroke:0,under:false,seed:rnd(),gone:false,deck:false})}
function dirty(n){
 seed=n??(Math.random()*1e9|0);bits.length=0;stuck.length=0;house=HOUSES[Math.floor(rnd()*HOUSES.length)]
 const w=[R(0,9),R(0,9)],ginger=rnd()<.5
 for(let k=1;k<=N;k++){
  const m=R(.65,1.35)
  for(const kind of ['grit','hair','fluff'])for(let j=Math.round(house[kind]*m*R(.8,1.2));j>0;j--)addBit(kind,k,kind==='grit'?(rnd()<.55?0:1):kind==='hair'?(ginger?1:0):0)
  for(let a=0;a<CX;a++)for(let b=0;b<CY;b++){
   const y=(b+.5)*CELL,back=DEPTH-(a+.5)*CELL,side=Math.min(y,W-y),mid=Math.exp(-(((y-W/2)/140)**2))
   dust[k][a*CY+b]=clamp(house.dust*(.32+.8*Math.exp(-back/45)+.6*Math.exp(-side/50))*(1-.65*mid*(back>50?1:.3))*(.75+.25*Math.sin(y*.03+w[0]+k)*Math.sin(back*.05+w[1]))*R(.7,1.2),0,1)
  }
  dustDirty[k]=true
 }
 for(let j=Math.floor(R(0,3));j>0;j--)addBit(rnd()<.6?'brick':'coin',1+Math.floor(rnd()*N),Math.floor(rnd()*3))
 if(rnd()<.45){const shoe=rnd()<.6,L=shoe?100:160,k=1+Math.floor(rnd()*N),y=rnd()<.8?R(470,W-20-L/2):R(L/2+20,460);stuck.push({k,y0:y-L/2,y1:y+L/2,y,kind:shoe?'shoe':'book',name:shoe?'A shoe':'A book'})}
 for(const s of stuck)for(const b of bits)if(b.k===s.k&&b.p[1]>s.y0-14&&b.p[1]<s.y1+14)b.p[1]=s.y0>200?s.y0-16-rnd()*40:s.y1+16+rnd()*40
 tally.bits=bits.length;tally.dust=dust.reduce((s,d)=>s+d.reduce((a,b)=>a+b,0),0);tally.tray=tally.cloth=tally.hair=tally.other=0;bitsDirty=true
 for(const t of tools)t.load=0
}
const onStep=b=>!b.gone&&!b.deck&&!b.tray&&b.p[0]>=0
const left=k=>({bits:bits.reduce((s,b)=>s+(onStep(b)&&!b.air&&b.k===k?1:0),0),dust:dust[k].reduce((s,v)=>s+v,0)})
/** Share of the dirt that is off the steps: bits and fine dust count half each. */
const share=()=>1-.5*bits.reduce((s,b)=>s+(onStep(b)?1:0),0)/tally.bits-.5*dust.reduce((s,d)=>s+d.reduce((a,b)=>a+b,0),0)/tally.dust
function dropDust(k,y,a){                                    // fine dust swept over an edge: some of it settles at the back of the step below
 if(k<1){tally.tray+=a;return}
 const b=clamp(Math.floor((y+R(-30,30))/CELL),0,CY-1),i=(CX-1-Math.floor(R(1,4)))*CY+b,room=1-dust[k][i];dust[k][i]+=Math.min(a,room);dustDirty[k]=true;if(a>room)tally.cloth+=a-room
}
function moveBits(dt){
 for(const b of bits){
  if(b.gone||b.deck)continue
  const K=KIND[b.kind]
  if(b.air){
   bitsDirty=true;b.v[2]-=9810*dt;if(K.drag){const f=Math.exp(-K.drag*dt*1.6);for(let j=0;j<3;j++)b.v[j]*=f;b.v[1]+=(rnd()-.5)*90*dt*K.drag}
   for(let j=0;j<3;j++)b.p[j]+=b.v[j]*dt;b.a+=b.w*dt
   if(b.p[1]<b.r+1||b.p[1]>W-b.r-1){b.p[1]=clamp(b.p[1],b.r+1,W-b.r-1);b.v[1]*=-.3}
   const top=riser(levelAt(b.p[0]));if(b.p[0]>top-2)b.p[0]=top-2                    // it cannot go into the riser behind it
   const lands=onDeck(b.p[0],b.p[1])&&b.p[2]>deckZ()-20?deckZ():stepLevel(b.p[0])
   if(b.p[2]<=lands){
    b.p[2]=lands;if(-b.v[2]>260&&K.bounce){b.v[2]*=-K.bounce;b.v[0]=b.v[0]*.5+(rnd()-.5)*60;b.v[1]=b.v[1]*.5+(rnd()-.5)*60;b.w*=.5}
    else{b.v[2]=0;b.w=0;b.air=false;b.k=levelAt(b.p[0]);if(onDeck(b.p[0],b.p[1])&&lands===deckZ()&&deck.s>.05){b.deck=true;tally.other++}
     else if(b.k===0){if(b.p[0]>TRAY.x0&&b.p[0]<TRAY.x1){b.tray=true;b.p[2]=3}else tally.other++}}
   }
  }else if(b.v[0]||b.v[1]){
   bitsDirty=true;const sp=Math.hypot(b.v[0],b.v[1]),ns=Math.max(0,sp-4200*dt);b.v[0]*=ns/sp;b.v[1]*=ns/sp;b.p[0]+=b.v[0]*dt;b.p[1]+=b.v[1]*dt
   if(b.tray)continue
   if(b.p[0]<edge(b.k)-1&&b.k>0){b.air=true;b.v[2]=0;b.w=R(-12,12);if(b.v[0]>-25)b.v[0]=-25}
   else hold(b)
  }
 }
}
/** Keeps a bit out of the riser, the two ends and a thing left on the step. */
function hold(b){
 b.p[0]=Math.min(b.p[0],riser(b.k)-1.5);b.p[1]=clamp(b.p[1],2,W-2)
 for(const s of stuck)if(s.k===b.k&&b.p[1]>s.y0&&b.p[1]<s.y1)b.p[1]=b.p[1]<s.y?s.y0:s.y1
}

// ---- the two brushes: one for each front claw. A head 72 mm long on a swivel lies flat along the line from the hip, bristles with a strip of cloth between.
const TL=115,HALF=36,ZW=11,RMIN=101,RMAX=146,LMAX=RMAX+HALF     // swivel this far out along the shin; half the head; swivel height; how near and far the swivel can work
const WP=[TL,0,5],Q_REST=[8,112,-72,15],Q_OPEN=[8,112,-72,24],Q_UP=[8,102,-64,15]
const tools=[0,1].map(i=>({i,held:false,load:0,down:false,parts:[],last:null,stroke:0}))
const CLOTH_HOLDS=.7,WIPES=.86                              // shares: of fine dust taken up when the head passes once; of that, what the cloth keeps
const shin=i=>mul(P3.robotBase(),frames(i,sim.q[i])[2])
/** Where a brush head really is: middle, direction along it, height over the step. */
function head(i){const m=shin(i),p=at(m,WP),l=Math.hypot(m[0],m[1])||1;return {p,d:[m[0]/l,m[1]/l],pitch:Math.atan2(m[2],l)/D}}
function brush(dt){
 for(const t of tools){
  if(!t.held){t.last=null;t.down=false;continue}
  const h=head(t.i),k=state.k,z=k*RISE,low=h.p[2]-z<ZW+4;t.down=low
  if(!low){t.last=null;continue}
  if(!t.last){t.stroke=++state.strokes;t.last=h}
  // the ends of the head give way against the riser and the ends of the step
  let a=-HALF,b=HALF;const [dx,dy]=h.d,cut=(lim,p,d)=>{if(Math.abs(d)<1e-6)return;const s=(lim-p)/d;b=Math.min(b,s)}
  if(dx>0)cut(riser(k)-.5,h.p[0],dx);if(dy<0)cut(.5,h.p[1],dy);else cut(W-.5,h.p[1],dy)
  if(HALF-b>audit.squeeze)audit.squeeze=HALF-b
  const n=[-dy,dx],L=t.last,vx=(h.p[0]-L.p[0])/dt,vy=(h.p[1]-L.p[1])/dt,turn=(h.d[0]*-L.d[1]+h.d[1]*L.d[0])/dt    // how the head moves: its middle, and turning
  t.last=h
  for(const c of bits){
   if(c.air||c.gone||c.k!==k||c.tray||c.deck)continue
   const x=c.p[0]-h.p[0],y=c.p[1]-h.p[1];if(x*x+y*y>2500)continue
   const s=x*dx+y*dy,e=x*n[0]+y*n[1],T=6+Math.min(4,c.r*.4);if(s<a-2||s>b+2||Math.abs(e)>T)continue
   const vn=(vx*n[0]+vy*n[1])+turn*s;if(Math.abs(vn)<4)continue
   if(c.stroke!==t.stroke){c.stroke=t.stroke;c.under=rnd()<KIND[c.kind].slip;if(c.kind==='hair'&&rnd()<.05){c.gone=true;tally.hair++;t.load+=2;bitsDirty=true;continue}}
   if(c.under)continue
   const to=Math.sign(vn)*T;c.p[0]+=n[0]*(to-e);c.p[1]+=n[1]*(to-e);c.v[0]=n[0]*vn+dx*(rnd()-.5)*40;c.v[1]=n[1]*vn+dy*(rnd()-.5)*40;c.a+=(rnd()-.5)*.2;hold(c);bitsDirty=true
  }
  const D_=dust[k],move=Math.hypot(vx,vy)*dt
  for(let s=a;s<=b;s+=9){
   const x=h.p[0]+dx*s-edge(k),y=h.p[1]+dy*s;if(x<0||x>=DEPTH||y<0||y>=W)continue
   const j=Math.floor(x/CELL)*CY+Math.floor(y/CELL),v=D_[j];if(v<=.004)continue
   const take=v*(1-Math.exp(-move*(-Math.log(1-WIPES))/34));D_[j]-=take;t.load+=take*CLOTH_HOLDS;tally.cloth+=take*CLOTH_HOLDS;dropDust(k-1,y,take*(1-CLOTH_HOLDS));dustDirty[k]=true
  }
 }
}

// ---- what the robot believes. It walks by dead reckoning, so where it thinks it is drifts across the step until a claw feels for the edge.
const DRIFT=.02                                           // assumed: up to this share of every distance walked goes sideways unnoticed
const mind={err:0,b:0,felt:0,worst:0}                      // real x minus believed x
const LANE=135                                             // the middle of the body this far from the edge
const audit={on:true,n:0,edge:1e9,falls:0,hits:0,list:[],joints:0,squeeze:0,forced:0,force:[],tangle:0}
const state={busy:false,what:'Waiting',time:0,k:0,stage:-1,strokes:0,said:'',done:[],skipped:[],end:null,demo:null,h:-90}
const say=t=>{state.said=t;const e=$('#task');if(e)e.textContent=t}
GAITS.Stairs={off:GAITS.Crawl.off,duty:.8,lean:8,lead:.1,rate:1,text:''}
set.gait='Stairs';set.rate=1;set.step=12

function* go(x,y,a,top=45,close=2,ang=1.2){
 mind.b=R(-DRIFT,DRIFT);let n=0
 while(!P3.drive([x+mind.err,y,a],top,close,ang)&&n++<240*60){mind.err+=mind.b*Math.hypot(sim.v[0],sim.v[1])*TICK;yield}
 sim.order=[0,0,0];while(!P3.still())yield
}
/** How much of the shin's pitch the swivelling head takes on at this height: none at the step, all of it when well clear. */
const headTilt=h=>clamp((h-ZW-4)/55,0,1)
// ---- the arm: which poses are clear of the riser, the edge above, the ends of the step and the robot itself
const BODY=[[[-69,-76,0],[66.5,76,54]],[[-59,-53,41.8],[59,53,58.8]],[[1.5,-51,0],[98,51,35.2]]]
/** env: {k, s (which way it faces: -1 wall, 1 banister), end (y of what is ahead)} in believed places. M: believed frame of the body. */
function armClear(i,q,M,env,held,work){
 const f=frames(i,q)[2],zs=env.k*RISE,rx=riser(env.k),pts=[[0,17],[35,18],[62,16]];if(held)for(const x of [80,98,TL,0])pts.push([x,8])
 for(let [x,r] of pts){
  let b;const far=!x&&r===8,tool=x>90||far
  if(work&&tool)continue
  if(!far)b=at(f,[x,0,x>62?5:0])
  else{                                                    // the far end of the head: it lies flat near the step and lines up with the shin when lifted
   const w=at(f,WP),l=Math.hypot(f[0],f[1])||1,pb=Math.atan2(f[2],l)*headTilt(at(M,w)[2]-zs);b=[w[0]+HALF*Math.cos(pb)*f[0]/l,w[1]+HALF*Math.cos(pb)*f[1]/l,w[2]+HALF*Math.sin(pb)];r=pb>-.5&&pb<.5?-3:3}
  const p=at(M,b),z=p[2]-zs
  if(env.k>0){if(z<190&&p[0]>rx-(z>145-r?OVER+3:0)-r-(x>62||far?3:1))return false}
  if((p[1]-env.end)*env.s>-(far?0:r+3))return false
  if(z<r-(x>=62?12:far?1:4)&&p[0]>edge(env.k)-20)return false
  if(held&&(x>70||far)){for(const [lo,hi] of BODY)if(b[0]>lo[0]-r&&b[0]<hi[0]+r&&b[1]>lo[1]-r&&b[1]<hi[1]+r&&b[2]>lo[2]-r&&b[2]<hi[2]+r)return false;if(b[1]*SY[i]<-4&&b[2]>58&&b[2]<108&&b[0]<50)return false}   // nor over the other brush
 }
 return true
}
const okPose=(i,q,M,env,held,work)=>allowed(i,q)&&armClear(i,q,M,env,held,work)
function clearPath(i,a,b,M,env,held){const n=Math.ceil(Math.max(...a.map((v,k)=>k<3?Math.abs(b[k]-v):0))/4)||1;for(let k=1;k<=n;k++)if(!okPose(i,mix(a,b,k/n),M,env,held))return false;return true}
/** Knee and ankle that keep the claw, the brush and its head as close in as they go, clear of the step: found by trying them all. */
const TUCK=(()=>{let best=[1e9];for(let k=-20;k<=110;k+=5)for(let a=-20;a<=102;a+=5){const q=[0,k,a,15],f=frames(0,q)[2],w=at(f,WP),z=w[2]+34,pb=(k-a)*D*headTilt(z),far=w[0]+HALF*Math.cos(pb),low=Math.min(z+HALF*Math.sin(pb),z-HALF*Math.sin(pb)-6,z);if(k-a<-100||k-a>0||low<24||!allowed(0,q)||!allowed(0,[80,k,a,15])||!allowed(0,[-68,k,a,15]))continue;if(far<best[0])best=[far,k,a]}return best.slice(1)})()
/** Poses to pass through from a to b with nothing in the way: the fewest found among a set of tucked ones. A routine: it thinks a little at a time. */
function* route(i,a,b,M,env,held){
 const c=b[3],memo=new Map(),ok=(u,v)=>{const k=u.join()+'>'+v.join();if(!memo.has(k))memo.set(k,clearPath(i,u,v,M,env,held));return memo.get(k)}
 if(ok(a,b))return [b]
 const vias=[];for(const h of [a[0],b[0],0,-68,-30,30,80])for(const [k,an] of [TUCK,[100,-40],[90,0],[75,40],[90,60],[60,0]])vias.push([h,k,an,c]);vias.push([a[0],a[1],b[2],c],[a[0],b[1],a[2],c])
 const free=vias.filter(v=>okPose(i,v,M,env,held)),from=new Map([[a,null]]),queue=[a];let n=0
 const goal=free.filter(v=>ok(v,b));if(!goal.length)return null
 while(queue.length){
  const u=queue.shift();if(goal.includes(u)){const out=[b];for(let v=u;v!==a;v=from.get(v))out.unshift(v);return out}
  for(const v of [...goal,...free]){if(from.has(v))continue;if(++n%12===0)yield;if(ok(u,v)){from.set(v,u);queue.push(v)}}
 }
 return null
}
const believed=()=>mul(move(-mind.err,0,0),P3.robotBase())
function ik(i,w,M,env,P=WP,work=true,near=null){
 let best=null;const p=back(M,w)
 for(const b of [-1,1]){const q=solve(i,p,P,b,15);if(!q)continue;const t=pitch(q);if(t<-125||t>-28||!okPose(i,q,M,env,P===WP,work))continue;const c=near?Math.max(...q.map((v,k)=>Math.abs(v-near[k]))):Math.abs(t+60);if(!best||c<best.c)best={q,c}}
 return best&&best.q
}
const pitch=P3.pitch
const force=(i,q)=>{audit.forced++;const M=believed(),h=tools[i].held;if(audit.deep)audit.force.push([legs[i],state.what,h,sim.arm.q.map(Math.round).join('/')+(okPose(i,sim.arm.q,M,state.env,h)?'':'!'),q.map(Math.round).join('/')+(okPose(i,q,M,state.env,h)?'':'!'),sim.pose.map(Math.round).join('/')].join(' '))}
function* follow(i,q,rate=230){const w=yield* route(i,sim.arm.q,q,believed(),state.env,tools[i].held);if(!w)force(i,q);for(const v of w||[q])yield* P3.arm(v,rate)}
/** Joint angles for one sweep: the head turns about the hip from angle y0 to y1 (positive: towards the riser), its far end never past the riser or the end of the step. */
function sweep(i,y0,y1,M,env,lift=0){
 const H=at(M,[C.HX,SY[i]*C.HY,0]),out=[],dir=Math.sign(y1-y0),uR=riser(env.k)-1-H[0],D_=(env.end-H[1])*env.s-1;let last=null
 for(let y=y0;(y-y1)*dir<=0;y+=dir*1.5){
  const c=Math.cos(y*D),s=Math.sin(y*D),l=Math.min(LMAX,D_/c,s>0?uR/s:1e9),r=l-HALF;if(r<RMIN-1){if(out.length)break;continue}
  const w=[H[0]+s*r,H[1]+env.s*c*r,env.k*RISE+ZW+lift],q=ik(i,w,M,env,WP,true,last);if(!q){if(out.length)break;continue}
  out.push({q,w});last=q
 }
 return out
}
function* glide(list,speed){for(const n of list){const a=sim.arm.q.slice(),h=head(sim.arm.leg).p,T=Math.max(.01,Math.hypot(n.w[0]-h[0]+mind.err,n.w[1]-h[1],n.w[2]-h[2])/speed,...a.map((v,k)=>k<3?Math.abs(n.q[k]-v)/240:0));for(let t=0;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,n.q,t/T)};yield}sim.arm={...sim.arm,q:n.q.slice()}}}
function* pick(i){yield* P3.freeLeg(i);yield* follow(i,Q_OPEN);yield* P3.arm(Q_REST,160);tools[i].held=true;yield* P3.wait(.1);yield* P3.arm(Q_UP,160)}
function* stow(i){yield* follow(i,Q_UP);yield* P3.arm(Q_REST,160);tools[i].held=false;yield* P3.arm(Q_OPEN,160)}
function* plant(i){const a=yield* route(i,sim.arm.q,sim.arm.from,believed(),state.env,false);if(!a)force(i,sim.arm.from);for(const v of a||[sim.arm.from])yield* P3.arm(v,200);sim.arm=null;yield* P3.lean(null)}
/** What is still lying where this arm sweeps. The robot is told (see the note on the page). */
function litter(i,M,env,part){
 const H=at(M,[C.HX,SY[i]*C.HY,0]),x0=part==='back'?edge(env.k)+130:edge(env.k)-1,x1=part==='back'?riser(env.k):edge(env.k)+165
 return bits.filter(b=>b.k===env.k&&!b.air&&onStep(b)&&b.p[0]>x0&&b.p[0]<x1&&(b.p[1]-H[1])*env.s>(part==='back'?105:75)&&(b.p[1]-H[1])*env.s<LMAX-12).length
}
/** One place on the step: the claw on the riser's side pulls the dirt out of the corner, the claw on the open side sweeps it over the edge. */
function* stand_(env,feel){
 state.env=env;const back_=env.s<0?0:1,open=1-back_
 for(const [i,part,from,to] of [[back_,'back',42,-24],[open,'open',38,-60]]){
  // in the sweep's own angles the riser is always on the positive side
  state.what=part==='back'?'Brushing out the corner':'Sweeping over the edge'
  yield* pick(i)
  const M=believed(),list=sweep(i,from,to,M,env)
  if(list.length>4){
   const up=n=>{for(const h of [24,18,13,9,5]){const w=[n.w[0],n.w[1],n.w[2]+h],q=ik(i,w,M,env,WP,true,n.q);if(q)return {w,q}}return n},a=up(list[0]),z=up(list[list.length-1])
   yield* follow(i,a.q)
   for(let n=0;n<3;n++){
    if(n){if(!litter(i,M,env,part))break;state.again=(state.again||0)+1;const over=sweep(i,to,from,M,env,24);yield* glide(over.length>4?over:[a],260);yield* glide([a],260)}
    yield* glide([list[0]],120);yield* glide(list.slice(1),part==='open'&&n===0?150:135);yield* glide([z],150)
   }
  }else state.short=(state.short||0)+1
  if(part==='open'&&feel)yield* feelEdge(i,env)
  yield* stow(i)
  yield* plant(i)
 }
}
/** Touch the step with the brush just inside the edge, then just past it, where the head tips over and finds nothing. The arm must be holding its brush. */
function* feelEdge(i,env){
 state.what='Feeling for the edge';const z=env.k*RISE+ZW;let done=false
 for(const d of [80,92,68,104,56]){
  const M=believed(),H=at(M,[C.HX,SY[i]*C.HY,0]),y=H[1]+env.s*d,q=(x,h)=>ik(i,[x,y,z+h],M,env,WP,true),e=edge(env.k),in1=q(e+12,14),in0=q(e+12,0),o1=q(e-12,14),o0=q(e-12,-10)
  if(!in1||!in0||!o1||!o0)continue
  yield* follow(i,in1);yield* P3.arm(in0,150);yield* P3.wait(.08);yield* P3.arm(in1,150);yield* P3.arm(o1,150);yield* P3.arm(o0,150);yield* P3.wait(.1);yield* P3.arm(o1,150);done=true;break
 }
 if(done){mind.worst=Math.max(mind.worst,Math.abs(mind.err));mind.err=R(-2,2);mind.felt++}else state.unfelt=(state.unfelt||0)+1
}
/** Feel for the edge as a job of its own, straight after stepping on. */
function* findEdge(env){state.env=env;const i=env.s<0?1:0;yield* pick(i);yield* feelEdge(i,env);yield* stow(i);yield* plant(i)}

// ---- the free part of a step, and where to stand on it
const FAR=221,PITCH=66,ROOM_=142                           // body middle to the line the brushes reach; how far it walks between two places; body middle to its own foremost part
function span(k){let lo=0,hi=W;for(const s of stuck)if(s.k===k){if(s.y>DECK.y)hi=Math.min(hi,s.y0-6);else lo=Math.max(lo,s.y1+6)}return [lo,hi]}
const canStep=k=>{const [lo,hi]=span(k);return DECK.y-ROOM_>lo&&DECK.y+ROOM_<hi}
/** Something left where the lift runs stops the lift: it can come up to that step, not past it. */
const inTheWay=()=>stuck.find(s=>s.y0<DECK.y+DECK.half+8)
const canReach=k=>{const s=inTheWay();return (!s||k<=s.k)&&canStep(k)}
function places(k,s){
 const [lo,hi]=span(k),out=[],back0=lo+ROOM_+20
 // towards the banister: from as far back as it can stand. Towards the wall: until the two parts overlap.
 const B=[];for(let y=hi-FAR;y>=back0;y-=PITCH)B.unshift(y);if(!B.length||B[0]>back0+14)B.unshift(back0)
 if(s>0)return B
 for(let y=lo+FAR;y<=hi-ROOM_;y+=PITCH){out.unshift(y);if(y>=B[0]+320)break}
 return out
}

// ---- lift and robot together
function* callDeck(s){state.what=riding()?'Riding':'Waiting for the lift';deck.flapTo=1;deck.to=s;while(deck.s!==s||deck.moving)yield}
function* flapDown(){deck.flapTo=0;while(deck.flap>.01)yield}
function* sendAway(k){deck.flapTo=1;deck.to=k-1;yield}        // it runs down one step while the robot works, so the dirt can fall past it
const where=()=>riding()?'deck':sim.feet.some(f=>onDeck(f[0],f[1],-DECK.gap))?'between':'step'
/** Onto the deck from wherever it stands. */
function* board(){
 if(where()==='deck'){yield* go(deckX(),DECK.y,sim.pose[2],40);mind.err=0;return}
 const k=state.k;state.what='Back to the lift'
 if(where()==='step'){if(k>0){yield* go(edge(k)+LANE,DECK.y,state.h,45)}else yield* go(-140,DECK.y,0,45)}
 yield* callDeck(k);yield* flapDown()
 state.what='Stepping onto the lift';yield* go(deckX(),DECK.y,k>0?state.h:0,40);mind.err=0;tray.show=true       // the rim round the deck tells it where it is
}
function* face(h){if(Math.abs(wrap(h-sim.pose[2]))>2){state.what='Turning round on the lift';while(deck.moving)yield;yield* go(deckX(),DECK.y,h,30)}state.h=h}
function* stepOn(k){state.k=k;state.near=null;yield* flapDown();state.what='Stepping onto step '+k;yield* go(edge(k)+LANE-4,DECK.y,state.h,36);yield* sendAway(k)}
function* side(k,s){
 const ys=places(k,s),[lo,hi]=span(k),env={k,s,end:s<0?lo:hi}
 phase(1);say('Step '+k+': feeling for the edge before it goes anywhere.');yield* findEdge(env)
 phase(s<0?2:4);say('Step '+k+(s<0?', the end by the wall':', the end by the '+(hi<W?stuck.find(q=>q.k===k).kind:'banister'))+'. One claw brushes the dirt out of the corner, the other sweeps it over the edge onto the step below.')
 for(let n=0;n<ys.length;n++){state.what='Walking along the step';yield* go(edge(k)+LANE,ys[n],s*90,45,1.2);yield* stand_(env,n%2===1||n===ys.length-1)}
}
function* oneStep(k){
 const first=Math.abs(wrap(sim.pose[2]-90))<90?1:-1
 for(const s of [first,-first]){
  if(s!==first){phase(3);say('A step is too shallow to turn round on, so it goes back to the lift for that.')}
  yield* face(s*90);yield* stepOn(k);yield* side(k,s);phase(3);yield* board()
 }
 state.done.push(k)
}
const STEPS=['Ride the lift up to the step','Step on sideways, and feel for the edge with a brush','Sweep the end by the wall','Back onto the lift to turn round','Sweep the end by the banister','One step down and again, to the bottom','Ride down and charge']
const phase=n=>{state.stage=n;if(live)document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n&&(n>=5||k===0)?'done':k===n?'now':''})}
function* job(only){
 state.busy=true;state.time=0;state.end=null;state.skipped=[];state.done=[]
 yield* recover();deck.charging=false
 phase(0);yield* board()
 const bar=inTheWay(),list=only?[only]:Array.from({length:N},(_,j)=>N-j).filter(k=>{if(!canReach(k)){state.skipped.push(k);return false}const l=left(k);return l.bits>4||l.dust>12})
 if(bar&&!only){say(bar.name+' on step '+bar.k+' is in the way of the lift. Nanobot can only sweep the steps below it.');yield* P3.wait(4)}
 for(const k of list){phase(k===list[0]?0:5);say(k===list[0]?'Riding up to step '+k+'.'+(only?'':' It starts at the top, because the dirt goes down.'):'One step down, to step '+k+'.');yield* callDeck(k);yield* oneStep(k)}
 phase(6);yield* goHome()
 const L=Array.from({length:N},(_,j)=>left(j+1).bits).reduce((a,b)=>a+b,0),t=bits.filter(b=>b.tray).length
 state.busy=false;state.what='Done';state.end={time:Math.round(state.time),left:L,tray:t,share:share()}
 say(only?'Step '+only+' is swept, in '+clock(state.time)+'. What it swept off is '+(only>1?'on step '+(only-1)+' now.':'in the dust tray.')
  :'Done in '+clock(state.time)+'. '+t+' bits are in the dust tray at the bottom, '+L+' are still on the steps.'+(bar?' '+bar.name+' on step '+bar.k+' was in the way of the lift, so '+(state.skipped.length>1?'steps '+Math.min(...state.skipped)+' to '+N+' were':'step '+bar.k+' was')+' not swept. Please move it.':stuck.length?' '+stuck[0].name+' is still on step '+stuck[0].k+'. It could not get past, so please move it.':'')+' Somebody has to empty the tray and wash the brushes.')
}
function* goHome(){state.what='Riding down';yield* board();yield* callDeck(0);yield* face(-90);state.k=0;deck.charging=true}
/** After a stop, from any moment: brush back in its rack, foot down, standing on four feet. */
function* recover(){
 sim.order=[0,0,0]
 if(sim.arm){
  const i=sim.arm.leg,t=tools[i]
  if(t.held){const h=head(i),M=believed();if(h.p[2]<state.k*RISE+40){const w=back(move(mind.err,0,0),h.p),q=ik(i,[w[0],w[1],state.k*RISE+ZW+26],M,state.env,WP,true,sim.arm.q);if(q)yield* P3.arm(q,200)}yield* stow(i)}
  yield* plant(i)
 }else if(sim.leanAim)yield* P3.lean(null)
 while(!P3.still())yield
}
function* halt(){state.what='Stopping';yield* recover();if(deck.moving||deck.to!==deck.s)deck.to=deck.s;state.busy=false;state.what='Stopped';phase(-1);say('Stopped, on four feet with the brushes in their rack. Press Sweep the stairs to go on.')}
function* clear(){
 state.busy=true;const t=state.time;say('Somebody wants to use the stairs. It puts the brush away and rides down out of the way.');yield* recover();yield* goHome()
 state.busy=false;state.what='Out of the way';phase(-1);say('The stairs are free after '+Math.round(state.time-t)+' seconds. Dirt it had not finished is still on the steps.')
}
/** Show that it cannot climb: walk up to the first step and try, with the legs it has. */
const TRY=[
 {q:[-60,68,99,15],P:'foot',text:'This is the highest a front foot goes and still points down enough to stand on: HH cm. The step is 18 cm.'},
 {q:[-48,90,90,15],P:'tip',text:'Held out level, the tip of the claw is HH cm up. Still too low to lie on the step.'},
 {q:[-6,68,0,15],P:'tip',text:'Pointing straight up, the claw does touch the edge, at HH cm. But it cannot hook over it, and its feet can pull with about 4 N while the robot weighs 7 N. It cannot climb this step.'}]
function* tryClimb(){
 state.busy=true;state.end=null;yield* recover();yield* board();yield* callDeck(0);yield* face(0);deck.charging=false;tray.show=false
 yield* flapDown();state.k=0;state.what='Trying to climb';say('First without help. The dust tray is moved aside for this. It walks up to the first step.')
 yield* go(-116,DECK.y,0,55);state.env={k:0,s:1,end:1e9}
 yield* P3.freeLeg(0)
 for(const t of TRY){
  yield* P3.armVia(t.q,130);const P=t.P==='foot'?foot[0].p:[70,0,5],z=at(shin(0),P)[2];state.demo={z,P};say(t.text.replace('HH',(z/10).toFixed(1)));yield* P3.wait(5)
 }
 state.demo=null;yield* P3.plantLeg();yield* go(deckX(),DECK.y,0,45);deck.flapTo=1;yield* face(-90);deck.charging=true;tray.show=true
 state.busy=false;state.what='Waiting';say('So it needs help on stairs: a level deck on a rail along the wall. Press Sweep the stairs.')
}
const tray={show:true}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')

// ---- checking, always on: it feeds the edge distance shown on the page
function check_(){
 for(let i=0;i<4;i++){
  if(sim.air[i]||(sim.arm&&sim.arm.leg===i))continue;const f=sim.feet[i],g=bot.ground(f[0],f[1])
  if(state.k>0&&g<state.k*RISE-5&&!onDeck(f[0],f[1]))audit.falls++
  if(state.k>0&&!onDeck(f[0],f[1])&&!onFlap(f[0],f[1])&&deck.s!==state.k){const e=f[0]-edge(state.k);state.near=Math.min(state.near??1e9,e);audit.edge=Math.min(audit.edge,e)}
 }
 if(++audit.n%12)return
 if(sim.q.some((q,i)=>!allowed(i,q)))audit.joints++
 if(!audit.deep||audit.n%48)return
 if(tangled(sim.q))audit.tangle++
 if(state.k>0&&where()==='step'){
  const M=P3.robotBase(),rx=riser(state.k),z0=state.k*RISE
  sim.q.forEach((q,i)=>boxes(i,q).forEach(b=>{
   const c=at(M,b.c),u=b.u.map(v=>[0,1,2].map(r=>M[r]*v[0]+M[4+r]*v[1]+M[8+r]*v[2])),e=r=>u.reduce((s,v,j)=>s+Math.abs(v[r])*b.e[j],0),z=c[2]-z0,why=c[0]+e(0)>rx-(z+e(2)>155&&z-e(2)<180?OVER:0)+1&&z-e(2)<180?'riser':c[1]-e(1)<-1||c[1]+e(1)>W+1?'end':stuck.some(s=>s.k===state.k&&c[1]+e(1)>s.y0&&c[1]-e(1)<s.y1)?'thing':null
   if(why){audit.hits++;if(audit.list.length<30)audit.list.push([why,legs[i],state.what,Math.round(state.time),sim.pose.map(Math.round).join('/'),(c[0]+e(0)-rx).toFixed(1)])}}))
 }
}
app.tick=dt=>{deckStep(dt);brush(dt);moveBits(dt);if(state.busy)state.time+=dt;check_()}
const report=()=>({t:Math.round(state.time),what:state.what,k:state.k,share:+share().toFixed(3),end:state.end,left:Array.from({length:N},(_,j)=>{const l=left(j+1);return l.bits+'/'+l.dust.toFixed(1)}).join(' '),tray:bits.filter(b=>b.tray).length,of:tally.bits,hair:tally.hair,other:tally.other,edge:+audit.edge.toFixed(1),falls:audit.falls,hits:audit.hits,joints:audit.joints,tangle:audit.tangle,forced:audit.forced,squeeze:+audit.squeeze.toFixed(1),felt:mind.felt,worst:+mind.worst.toFixed(1),again:state.again,short:state.short,unfelt:state.unfelt,skipped:state.skipped})
//PAGE-A
// ---- what it looks like
const gone=(e,y=W+20)=>e[1]>y                               // the banister is left out of the picture when you look from its side
const sideOn=e=>e[1]>W+200&&(e[2]-view.at[2])/Math.hypot(e[0]-view.at[0],e[1]-view.at[1])<.22
const slopeBand=(y0,y1,lo,hi,x0,x1,flat=true)=>{             // a board that follows the line of the step edges, lo..hi above it
 const z=x=>(x/GO+1)*RISE,P=[],pts=[[x0,z(x0)+lo],[x1,z(x1)+lo],[x1,z(x1)+hi],[x0,z(x0)+hi]].map(p=>[p[0],flat?Math.max(0,p[1]):p[1]]);for(const y of [y0,y1])for(const p of pts)P.push(p[0],y,p[1])
 return {p:P,i:[0,1,2,0,2,3,4,6,5,4,7,6,0,4,5,0,5,1,1,5,6,1,6,2,2,6,7,2,7,3,3,7,4,3,4,0]}
}
const looks={deck:[],flap:null,lamp:null,pads:null,tray:null,bits:[],dust:[],stuck:[]}
function room(){
 const OAK='#b98a55',WHITE='#f1eee6',WALL='#cfd6cb',X6=edge(N+1),TOP=(N+1)*RISE,far=X6+1250
 // hall floor in tiles, walls
 const tiles=[],darks=[];for(let x=-2700;x<far;x+=300)for(let y=0;y<2400;y+=300)(rnd()<.5?tiles:darks).push(box([x+1.5,y+1.5,-8],[x+298.5,y+298.5,0]))
 put(box([-2700,0,-14],[far,2400,-1.5]),{color:'#8c8578',cast:false});put(merge(tiles),{color:'#b9b0a1',cast:false,shine:.14,grain:[.01,.01,.01]});put(merge(darks),{color:'#b2a898',cast:false,shine:.14,grain:[.01,.01,.01]})
 put(box([-2700,-112,-14],[far,-12,3300]),{color:WALL,cast:false,shine:0,hide:e=>e[1]<-12})
 put(box([far,-112,-14],[far+80,2400,3300]),{color:WALL,cast:false,shine:0,hide:e=>e[0]>far})
 put(merge([box([-2700,-12,0],[edge(1)-150,0,110])]),{color:WHITE,cast:false})
 // the steps
 const risers=[],treads=[]
 for(let k=1;k<=N;k++){risers.push(box([edge(k)+OVER,0,0],[edge(k+1)+OVER,W,k*RISE-28]));treads.push(roundBox([edge(k),0,k*RISE-28],[edge(k+1)+OVER+2,W,k*RISE],11,3))}
 risers.push(box([X6+OVER,0,0],[far,W+400,TOP-28]))
 put(merge(risers),{color:WHITE,shine:.06});put(merge(treads),{color:OAK,grain:[.05,.0028,.05],shine:.16})
 const planks=[];for(let x=X6;x<far;x+=140)planks.push(box([x+(x>X6?.8:0),0,TOP-28],[Math.min(far,x+139.4),W+400,TOP]));put(merge(planks),{color:OAK,grain:[.05,.0028,.05],shine:.16})
 // boards along both ends of the steps, banister, handrail
 put(merge([slopeBand(-12,0,-240,95,-150,X6+40),box([X6,-12,TOP],[far,0,TOP+110])]),{color:WHITE,cast:false})
 put(slopeBand(W,W+34,-340,58,-70,X6+20),{color:WHITE,hide:sideOn})
 const bal=[],z=x=>(x/GO+1)*RISE;for(let x=40;x<X6-20;x+=GO/2)bal.push(box([x-11,W+6,z(x)+50],[x+11,W+28,z(x)+860]));for(let y=W+130;y<W+390;y+=110)bal.push(box([X6+40,y,TOP],[X6+62,y+22,TOP+870]))
 put(merge(bal),{color:WHITE,cast:false,hide:gone})
 const posts=[];for(const [x,zz] of [[-80,0],[X6+50,TOP]])posts.push(roundBox([x-42,W-24,zz],[x+42,W+60,zz+1060],5,2),roundBox([x-54,W-36,zz+1060],[x+54,W+72,zz+1090],8,2))
 put(merge(posts),{color:WHITE,cast:false,hide:gone})
 put(merge([tube([[-80,W+17,z(-80)+880],[X6+50,W+17,z(X6+50)+880]],27,12),tube([[X6+50,W+17,TOP+900],[X6+50,W+400,TOP+900]],27,12)]),{color:'#7d5733',cast:false,hide:gone,shine:.25})
 // the rail on the wall, and its foot in the hall
 const rx=[deckX(0)-190,deckX(N)+150],rz=x=>((x+DECK.gap+DECK.half)/GO+1)*RISE+74,rail=(y0,y1,a,b)=>({...slopeBand(y0,y1,0,0,0,0),p:[y0,y1].flatMap(y=>[[rx[0],rz(rx[0])+a],[rx[1],rz(rx[1])+a],[rx[1],rz(rx[1])+b],[rx[0],rz(rx[0])+b]].flatMap(p=>[p[0],y,p[1]]))})
 put(rail(2,26,-17,17),{color:'#3b4147',shine:.35});put(rail(26,29,-5,5),{color:'#aab0b4',shine:.6})
 const sock=[deckX(0)-250,0,300];put(merge([roundBox([sock[0]-42,-12,sock[2]-42],[sock[0]+42,-3,sock[2]+42],3,2),roundBox([rx[0]-60,0,rz(rx[0])-50],[rx[0]+6,34,rz(rx[0])+60],6,2)]),{color:'#f7f5ef',shine:.2})
 put(tube([[sock[0],0,300],[sock[0],14,250],[sock[0]+20,12,150],[rx[0]-40,12,rz(rx[0])-90],[rx[0]-30,12,rz(rx[0])-40]],3,6),{color:'#33363a'})
 // the deck
 const H=DECK.half,S=DECK.slab
 looks.deck.push(put(roundBox([-H,-H,-S],[H,H,0],3,2),{color:'#7b8288',shine:.2}),put(merge([[-120],[-60],[0],[60],[120]].map(([x])=>box([x-22,-H+14,0],[x+22,H-14,.7]))),{color:'#4b5157',shine:0,cast:false}),
  put(merge([roundBox([-H,-H,0],[-H+7,H,15],3,2),roundBox([-H,H-7,0],[H,H,15],3,2),roundBox([-H,-H,0],[H,-H+7,15],3,2)]),{color:'#ff6a00',shine:.2}),
  put(merge([box([-52,29-DECK.y,40],[52,52-DECK.y,112]),box([-46,30-DECK.y,-S],[-26,44-DECK.y,60]),box([26,30-DECK.y,-S],[46,44-DECK.y,60]),box([-46,30-DECK.y,-S-6],[46,-60,-S])]),{color:'#2b2f33',shine:.25}))
 looks.lamp=put(roundBox([-40,51-DECK.y,96],[40,56-DECK.y,104],2,2),{color:'#ffb45e',cast:false,emit:.3});looks.deck.push(looks.lamp)
 looks.pads=put(merge([-20,0,20].map(x=>cylinder([x,36,0],[x,36,1.6],6,14))),{color:'#e0a93b',shine:.6});looks.deck.push(looks.pads)
 looks.flap=put(merge([box([0,-H+10,-1.6],[DECK.flap,H-10,.8]),tube([[0,-H+4,-1],[0,H-4,-1]],2.6,8)]),{color:'#c9ced1',shine:.5})
 // the dust tray
 looks.tray=put(merge([box([TRAY.x0,3,0],[TRAY.x1,W-3,2]),box([TRAY.x0,3,0],[TRAY.x0+4,W-3,TRAY.h]),box([TRAY.x1-4,3,0],[TRAY.x1,W-3,TRAY.h]),box([TRAY.x0,3,0],[TRAY.x1,7,TRAY.h]),box([TRAY.x0,W-7,0],[TRAY.x1,W-3,TRAY.h])]),{color:'#5d7f8c',shine:.15})
 // hall things
 for(const [x,c1,c2] of [[-420,'#c98f5a','#eadfc8'],[60,'#5a7f86','#e8e4d6'],[540,'#a4573a','#efe3cf'],[1020,'#6d7a55','#ece7d8']]){const zz=z(Math.max(x,-100))+1130;put(box([x-130,-12,zz-170],[x+130,4,zz+170]),{color:'#3a332c',cast:false});put(box([x-112,3,zz-152],[x+112,6,zz+152]),{color:c2,cast:false,shine:0});put(cushion([x,6,zz-10],[70,1.5,80],.8,.8,10),{color:c1,cast:false,shine:0})}
 const pl=[1010,W+190];put(cylinder([...pl,0],[...pl,210],95,28),{color:'#c96f45',shine:.1});const leaf=[];for(let j=0;j<15;j++){const a=j*2.4,l=90+rnd()*150,h=260+rnd()*230,x=pl[0]+Math.cos(a)*l,y=pl[1]+Math.sin(a)*l*.8;leaf.push(tube([[...pl,200],[pl[0]+Math.cos(a)*l*.35,pl[1]+Math.sin(a)*l*.3,h],[x,y,h*.85+60]],3,5),cushion([x,y,h*.85+60],[50,50,8],1,1,8))}
 put(merge(leaf),{color:'#4f7a4b',shine:.08})
 scene.centre=[480,420,560];scene.radius=1650;scene.sky='#cfd6cb';scene.sun=P3.norm([-.62,.42,1])
}
function toolLooks(){
 const DARK='#2b2f33'
 for(const t of tools){
  const f=frames(t.i,Q_REST)[2],posts=[82,104].map(x=>{const p=at(f,[x,0,5]);return box([p[0]-4,p[1]-5,58.5],[p[0]+4,p[1]+5,p[2]-3.5])});t.rest=f
  t.rack=put(merge(posts),{color:DARK,shine:.1})
  t.parts=[put(merge([cylinder([50,0,5],[TL-2,0,5],3.4,12),cylinder([62,-12,5],[62,12,5],3.6,10),box([TL-6,-6,1.5],[TL+2,6,8.5])]),{color:'#ff6a00',shine:.25})]
  t.head=[put(roundBox([-HALF,-7,-3],[HALF,7,4],2.5,2),{color:DARK,shine:.2}),put(merge([box([-HALF,-7,-ZW],[HALF,-2.4,-3]),box([-HALF,2.4,-ZW],[HALF,7,-3])]),{color:'#efe2bd',grain:[.9,.9,.05],shine:0}),t.cloth=put(box([-HALF,-2.2,-ZW-.3],[HALF,2.2,-3]),{color:'#4fb3c4',shine:0})]
 }
}
const blend=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
function showTools(){
 const base=P3.robotBase()
 for(const t of tools){
  const m=mul(base,t.held?frames(t.i,sim.q[t.i])[2]:t.rest);t.rack.model=base;for(const o of t.parts)o.model=m
  const p=at(m,WP),h=t.held?p[2]-state.k*RISE:99,tilt=headTilt(h);let H
  if(tilt>=1||!t.held)H=[...m.slice(0,12),...p,1]
  else{
   const l=Math.hypot(m[0],m[1])||1,dx=m[0]/l,dy=m[1]/l;let a=Math.atan2(m[2],l)*tilt;if(h<ZW-1&&p[0]<edge(state.k))a=-Math.asin(clamp((ZW-h)/HALF,0,.9))
   const c=Math.cos(a),s=Math.sin(a);H=[c*dx,c*dy,s,0,-dy,dx,0,0,-s*dx,-s*dy,c,0,...p,1]
  }
  for(const o of t.head)o.model=H
  const col=blend('#4fb3c4','#8d8674',Math.min(1,t.load/260)*.8);if(col!==t.cloth.color)t.cloth.paint(col)
 }
}
function remove(list){for(const o of list){const k=scene.objects.indexOf(o);if(k>=0)scene.objects.splice(k,1);if(live){gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}}list.length=0}
const COLS={grit:['#3f372e','#f0e4c8'],hair:['#2e221a','#f3e6cb'],fluff:['#8f8b86'],brick:['#d8372c','#2b6fc2','#f2b51c'],coin:['#c8a24a','#c8a24a','#c8a24a']}
function shapeOf(b){
 const r=b.r,q=(n)=>{const x=Math.sin((b.seed*999+n)*78.233)*43758.5453;return x-Math.floor(x)}
 if(b.kind==='grit')return box([-r,-r*(.6+.4*q(1)),0],[r*(.6+.5*q(2)),r*.8,r*1.1])
 if(b.kind==='brick')return merge([box([-8,-8,0],[8,8,9.6]),...[[-4,-4],[4,-4],[-4,4],[4,4]].map(([x,y])=>cylinder([x,y,9.6],[x,y,11.4],2.5,10))])
 if(b.kind==='coin')return cylinder([0,0,0],[0,0,1.8],r,20)
 if(b.kind==='fluff'){const l=[];for(let j=0;j<4;j++)l.push(cushion([(q(j)-.5)*r,(q(j+9)-.5)*r,r*.42],[r*(.4+.3*q(j+3)),r*(.35+.3*q(j+5)),r*.4],1,1,4));const g=merge(l);g.n=null;return g}
 const l=[];for(let j=0;j<3;j++){const a=q(j)*6.28,c=1.5+3.2*q(j+4),pts=[];for(let n=0;n<9;n++){const u=n/8-.5;pts.push([r*2*u*Math.cos(a)+r*.5*Math.sin(u*c*2+j)*-Math.sin(a)+(q(j+7)-.5)*r*.6,r*2*u*Math.sin(a)+r*.5*Math.sin(u*c*2+j)*Math.cos(a)+(q(j+8)-.5)*r*.6,.9+2.2*q(j*9+n)])}l.push(tube(pts,.65,3))}
 const g=merge(l);g.n=null;return g
}
/** One shape on the graphics card for every kind and colour; its points are written again when something has moved. */
function buildBits(){
 remove(looks.bits);const sets=new Map();for(const b of bits){const k=b.kind+b.col;if(!sets.has(k))sets.set(k,[]);sets.get(k).push(b)}
 for(const list of sets.values()){
  const P=[],I=[],own=[];for(const b of list){const s=shapeOf(b),o=P.length/3;for(const v of s.p)P.push(v);for(const v of s.i)I.push(v+o);own.push([b,o*3,P.length])}
  const o=put({p:P,i:I},{color:COLS[list[0].kind][list[0].col],dynamic:true,shine:list[0].kind==='coin'?.5:.05,cast:list[0].kind!=='grit'});o.base=Float32Array.from(P);o.now=new Float32Array(P.length);o.own=own;looks.bits.push(o)
 }
}
function showBits(){
 bitsDirty=false
 for(const o of looks.bits){
  const s=o.base,d=o.now
  for(const [b,from,to] of o.own){const c=Math.cos(b.a),n=Math.sin(b.a),z=b.gone||(b.k===0&&!tray.show)?-400:b.p[2]+.3;for(let j=from;j<to;j+=3){d[j]=b.p[0]+c*s[j]-n*s[j+1];d[j+1]=b.p[1]+n*s[j]+c*s[j+1];d[j+2]=z+s[j+2]}}
  if(live)refresh(o.mesh,{p:d})
 }
}
/** Fine dust: four specks in every square, each shown while the square holds more than its own share. */
function dustLooks(){
 const TH=[.07,.2,.36,.52,.7,.86]
 for(let k=1;k<=N;k++){
  const P=[],list=[];for(let a=0;a<CX;a++)for(let b=0;b<CY;b++)for(const th of TH){
   const x=edge(k)+(a+rnd())*CELL,y=(b+rnd())*CELL,s=.7+rnd()*1.1,t=rnd()*3,c=Math.cos(t)*s,n=Math.sin(t)*s,o=P.length/3;for(const [u,v] of [[-1,-1],[1,-1],[1,1],[-1,1]])P.push(x+u*c-v*n,y+u*n+v*c,k*RISE+.5);list.push([a*CY+b,th,o])}
  const o=put({p:P,i:[0,0,0]},{color:'#e9e4d8',cast:false,shine:0,dynamic:true});o.pos=Float32Array.from(P);o.list=list;looks.dust[k]=o
 }
}
function showDust(k){dustDirty[k]=false;const o=looks.dust[k],I=[],d=dust[k];for(const [j,th,q] of o.list)if(d[j]>th)I.push(q,q+1,q+2,q,q+2,q+3);if(live)refresh(o.mesh,{p:o.pos,i:I})}
function showStuck(){
 remove(looks.stuck)
 for(const s of stuck){
  const T=move(edge(s.k)+12,s.y,s.k*RISE)
  if(s.kind==='shoe')looks.stuck.push(put(roundBox([0,-41,0],[256,41,20],14,3),{color:'#f2efe8',model:T}),put(merge([cushion([190,0,40],[62,42,32],.8,.9,16),cushion([90,0,48],[86,41,46],.7,.8,16),cushion([45,0,78],[42,37,34],.7,.6,14)]),{color:'#35506b',model:T,grain:[.3,.3,.3],shine:.02}),put(merge([-2,-1,0,1].map(j=>tube([[120+j*17,-22,88+j*-5],[126+j*17,0,96+j*-6],[120+j*17,22,88+j*-5]],2.4,6))),{color:'#f6f4ee',model:T}))
  else looks.stuck.push(put(merge([box([4,-78,0],[222,80,3]),box([4,-78,25],[222,80,28]),box([4,-80,0],[222,-77,28])]),{color:'#7a2f3a',model:T}),put(box([8,-77,3],[219,76,25]),{color:'#f1ead8',model:T,grain:[.02,.02,2]}))
 }
}
const VIEWS={Flight:{az:146,el:24,dist:4300,at:[430,400,480]},'From the hall':{az:176,el:13,dist:3700,at:[150,420,560]},Side:{az:92,el:7,dist:4300,at:[430,420,560]},'Down the stairs':{az:14,el:38,dist:3300,at:[620,400,520]},'From above':{az:180,el:87,dist:4400,at:[430,420,300]}}
const cam={follow:false,auto:true,shown:0,tried:false}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const near=()=>{if(!cam.follow){cam.follow=true;cam.auto=true;view.dist=1250;view.el=30}}
function fresh(n){begin(n);buildBits();showStuck();hello()}
const hello=()=>say('Tonight: '+house.name+(stuck.length?', and '+stuck[0].name.toLowerCase()+' left on step '+stuck[0].k:'')+'. Press Sweep the stairs, or click a step to have only that one swept.')
function start(only){
 if(state.busy&&state.what!=='Trying to climb'){say('It is already working. Press Stop first.');return}
 if(only?left(only).bits<1&&left(only).dust<4:share()>.985){say('That is clean already. Press New dirt for another start.');return}
 if(only&&!canReach(only)){say(stuck[0].name+' on step '+stuck[0].k+' is in the way of the lift, so it cannot get to step '+only+'. Please move it.');return}
 app.paused=false;state.demo=null;near();marks();P3.run(()=>job(only))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.follow=false;marks()})
 P3.buttons('#speeds',['×1','×2','×4','×8'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{if(cam.follow)cam.follow=false;else near();marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>start()
 $('#stop').onclick=()=>{app.paused=false;state.demo=null;marks();P3.run(halt)}
 $('#dirt').onclick=()=>{fresh();cam.follow=false;Object.assign(view,VIEWS.Flight,{at:VIEWS.Flight.at.slice()});marks()}
 $('#climb').onclick=()=>{if(state.busy){say('It is working. Press Stop first.');return}if(bits.some(b=>b.tray)){say('The dust tray is in use. Press New dirt first, then it can show you.');return}app.paused=false;near();view.dist=1000;view.el=9;marks();P3.run(tryClimb)}
 $('#clear').onclick=()=>{if(where()==='deck'&&deck.s===0&&!deck.moving&&deck.to===0){say('It is at the bottom already, out of the way.');return}app.paused=false;state.demo=null;marks();P3.run(clear)}
 let down=null
 stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY,performance.now()]})
 stage.addEventListener('pointermove',e=>{if(down&&Math.hypot(e.clientX-down[0],e.clientY-down[1])>6)cam.auto=false})
 stage.addEventListener('pointerup',e=>{
  if(!down||Math.hypot(e.clientX-down[0],e.clientY-down[1])>5||performance.now()-down[2]>500){down=null;return}
  down=null;const b=stage.getBoundingClientRect(),r=P3.ray(e.clientX-b.left,e.clientY-b.top);let best=null
  for(let k=1;k<=N;k++)for(const [t,ok] of [[(k*RISE-r.from[2])/r.dir[2],p=>p[0]>edge(k)&&p[0]<riser(k)],[(edge(k)-r.from[0])/r.dir[0],p=>p[2]>k*RISE-30&&p[2]<=k*RISE]]){const p=[0,1,2].map(j=>r.from[j]+r.dir[j]*t);if(t>0&&p[1]>0&&p[1]<W&&ok(p)&&(!best||t<best[1]))best=[k,t]}
  if(best)start(best[0])
 })
 const headAt=()=>{const t=tools.find(t=>t.held)||tools[0];return at(mul(P3.robotBase(),t.held?frames(t.i,sim.q[t.i])[2]:t.rest),WP)}
 scene.labels=[{p:()=>[deckX()-60,60,deckZ()+80],text:'Lift: a level deck on a rail',dx:-40,dy:80},{p:()=>[deckX()+DECK.half+(deck.flap>.5?0:30),DECK.y+120,deckZ()+(deck.flap>.5?40:2)],text:'Flap',dx:-150,dy:46},{p:headAt,text:'Brush with a strip of cloth',dx:50,dy:-90},
  {p:[-60,W-80,14],text:'Dust tray',dx:-120,dy:40},{p:[edge(4),W-60,4*RISE],text:'Edge: 18 cm drop',dx:-60,dy:80},{p:[riser(4),W-160,4*RISE],text:'Step: 28 cm deep',dx:90,dy:-60},...[0].map(j=>({p:()=>stuck[j]?[edge(stuck[j].k)+90,stuck[j].y,stuck[j].k*RISE+90]:null,get text(){return stuck[j]?stuck[j].name+' left on the step':''},dx:40,dy:-60}))]
 app.speed=2;marks();fresh()
}
app.overlay=fg=>{
 const t=tools.find(t=>t.held)
 if(t&&state.what==='Feeling for the edge'){
  const p=at(shin(t.i),WP),h=p[2]-state.k*RISE,s=h<ZW+2&&P3.project([p[0],p[1],p[2]-ZW]);if(s){const no=p[0]<edge(state.k);fg.lineWidth=4;fg.strokeStyle='#10261c';fg.beginPath();fg.arc(s[0],s[1],15,0,7);fg.stroke();fg.lineWidth=2.5;fg.strokeStyle=no?'#ff9a4a':'#94edbd';fg.beginPath();fg.arc(s[0],s[1],15,0,7);fg.stroke()
   const tx=no?'nothing here: the edge':'step';fg.font='600 13px system-ui';const w=fg.measureText(tx).width,x=s[0]+w+44>stage.clientWidth?s[0]-w-34:s[0]+20;fg.fillStyle='#ffffffe8';fg.fillRect(x,s[1]-11,w+14,22);fg.fillStyle='#10261c';fg.textBaseline='middle';fg.fillText(tx,x+7,s[1]+1)}
 }
 if(state.demo){
  const y=sim.pose[1]-40,line=(a,b,c,w)=>{const p=P3.project(a),q=P3.project(b);if(p&&q){fg.strokeStyle=c;fg.lineWidth=w;fg.beginPath();fg.moveTo(p[0],p[1]);fg.lineTo(q[0],q[1]);fg.stroke()}return q}
  line([-6,y,0],[-6,y,RISE],'#10261c',2);for(let z=0;z<=RISE;z+=20)line([-6,y,z],[-6,y-(z%100?8:16),z],'#10261c',2)
  const tip=at(shin(0),state.demo.P),a=line([tip[0],tip[1],state.demo.z],[-6,y-40,state.demo.z],'#d0501f',2.5),b=line([-6,y,RISE],[-6,y-70,RISE],'#10261c',2);fg.font='600 14px system-ui';fg.textBaseline='middle'
  for(const [p,s,c] of [[a,(state.demo.z/10).toFixed(1)+' cm','#d0501f'],[b,'step edge 18 cm','#10261c']])if(p){const w=fg.measureText(s).width,dy=c==='#10261c'&&a&&Math.abs(a[1]-p[1])<24?(state.demo.z>RISE?24:-24):0;fg.fillStyle='#ffffffe8';fg.fillRect(p[0]+4,p[1]-11+dy,w+12,22);fg.fillStyle=c;fg.fillText(s,p[0]+10,p[1]+1+dy)}
 }
}
app.frame=dt=>{
 if(bitsDirty)showBits();for(let k=1;k<=N;k++)if(dustDirty[k]&&performance.now()-(looks.dust[k].t||0)>140){looks.dust[k].t=performance.now();showDust(k)}
 showTools();looks.tray.visible=tray.show
 const T=move(deckX(),DECK.y,deckZ());for(const o of looks.deck)o.model=T;looks.flap.model=mul(T,mul(move(DECK.half,0,0),lift(-90*deck.flap+(deck.s<.05?12*(1-deck.flap):0))));looks.lamp.emit=deck.moving?1.6:deck.charging?.9:.3;looks.pads.emit=deck.charging?.7:0
 const b=at(P3.robotBase(),[0,0,0])
 if(cam.follow){const e=1-Math.exp(-dt/.4),to=[b[0]+20,b[1]+(state.h>0?70:-40),b[2]+10];view.at=view.at.map((v,j)=>v+(to[j]-v)*e);if(cam.auto)view.az+=wrap((state.what==='Trying to climb'?122:state.h<0?158:204)-view.az)*(1-Math.exp(-dt/1.3))}
 if(performance.now()-cam.shown>150){cam.shown=performance.now();const l=state.k?left(state.k):null
  P3.stats([['Step',state.k?state.k+' of '+N:'at the bottom'],['Bits on this step',l?l.bits:'–'],['Dirt off the stairs',Math.max(0,share()*100).toFixed(0)+' %'],['Bits in the tray',bits.filter(q=>q.tray).length+' of '+tally.bits],['Foot nearest the edge',state.k&&state.near<1e6&&state.near!=null?(state.near/10).toFixed(1)+' cm':'–'],['Time',clock(state.time)],['Now',state.what]])}
}
seed=5;room();toolLooks();dustLooks()
Object.assign(view,VIEWS.Flight,{at:VIEWS.Flight.at.slice(),min:300,max:8000})
//PAGE-B
function begin(n){
 dirty(n);Object.assign(deck,{s:0,to:0,v:0,flap:1,flapTo:1,charging:true});for(const t of tools)t.held=false
 state.k=0;state.h=-90;state.busy=false;state.what='Waiting';state.end=null;state.done=[];state.skipped=[];state.near=null;state.demo=null;state.time=0;mind.err=0;tray.show=true;Object.assign(audit,{edge:1e9});phase(-1)
 P3.run(null);P3.teleport(deckX(),DECK.y,-90)
}
if(live){page();P3.start()}else begin(1)
return {_:{stand_,armClear,okPose,clearPath,route,sweep},TUCK,fresh:typeof fresh==='function'?fresh:null,state,deck,bits,dust,stuck,tools,mind,audit,tally,begin,job,halt,clear,tryClimb,report,share,left,places,sweep,believed,span,canStep,canReach,N,
 step:(s,until)=>{for(let t=0;t<s;t+=TICK){if(app.job){if(app.job.next().done)app.job=null}P3.stepRobot(TICK);app.tick(TICK);if(until&&until())return true}return false}}
})()
if(typeof module!=='undefined'&&module)module.exports=STAIRS
