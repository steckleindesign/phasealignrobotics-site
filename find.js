'use strict'
// Finding something small on the floor: the room, a camera with a limited view, a map of the floor already seen, and a search that
// plans its next look from that map. Loaded after play3d.js and play3d-person.js. x east, y north, z up, mm; the open side is the south.
// The search never reads where the thing is: it only gets what snapshot() says the camera noticed.
const FIND=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,moved,view,scene,bot,app,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}})
let seed=(Date.now()^Math.random()*1e9)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),pickOne=a=>a[Math.floor(rnd()*a.length)],hyp=Math.hypot
const I3=[[1,0,0],[0,1,0],[0,0,1]],rot=(M,v)=>[0,1,2].map(r=>M[r]*v[0]+M[4+r]*v[1]+M[8+r]*v[2])
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}   // inverse of a rigid transform

// ---- the room
const RX=4200,RY=3400,WT=110,SK=[14,90]                    // room, wall thickness, skirting board
const COUCH={x:[45,945],y:[850,2850],gap:120},TV={x:[3760,4160],y:[950,2550],gap:60},CHAIR={x:[1750,2550],y:[2700,3370],gap:90}
const TABLE={x:[1830,2380],y:[1150,2050],leg:45,top:[375,410]},RUG={x:[1390,2950],y:[700,2360],h:8},SEAT={x:[3160,3580],y:[260,680],leg:34}
const DOOR=[480,1300],SHELF={x:[3080,3960],y:[3110,3400]},CURT=[[1440,1640],[2660,2860]],POT=[330,360,140],LAMP=[230,3110,135]
const ME=[2150,3090],DOCK=[2650,230,90],HANDOVER=[1765,2500,0]
const solids=[]
const solid=(name,x,y,z)=>{const lo=[x[0],y[0],z[0]],hi=[x[1],y[1],z[1]];solids.push({name,lo,hi,c:lo.map((v,k)=>(v+hi[k])/2),e:lo.map((v,k)=>(hi[k]-v)/2)});return box(lo,hi)}
const legsOf=(o,w,h,inset,name)=>[[0,0],[1,0],[0,1],[1,1]].map(([a,b])=>{const x=a?o.x[1]-inset-w:o.x[0]+inset,y=b?o.y[1]-inset-w:o.y[0]+inset;return solid(name,[x,x+w],[y,y+w],[0,h])})
function solidRoom(){
 solid('wall',[-WT,0],[-WT,RY+WT],[0,2500]);solid('wall',[RX,RX+WT],[-WT,RY+WT],[0,2500]);solid('wall',[-WT,RX+WT],[-WT,0],[0,2500])
 solid('wall',[-WT,DOOR[0]],[RY,RY+WT],[0,2500]);solid('wall',[DOOR[1],RX+WT],[RY,RY+WT],[0,2500]);solid('door',DOOR,[RY,RY+40],[5,2050])
 solid('skirting board',[0,SK[0]],[0,RY],[0,SK[1]]);solid('skirting board',[RX-SK[0],RX],[0,RY],[0,SK[1]])
 solid('skirting board',[0,DOOR[0]-70],[RY-SK[0],RY],[0,SK[1]]);solid('skirting board',[DOOR[1]+70,RX],[RY-SK[0],RY],[0,SK[1]])
 solid('bookshelf',SHELF.x,SHELF.y,[0,1900]);solid('plant',[POT[0]-POT[2],POT[0]+POT[2]],[POT[1]-POT[2],POT[1]+POT[2]],[0,300]);solid('lamp',[LAMP[0]-LAMP[2],LAMP[0]+LAMP[2]],[LAMP[1]-LAMP[2],LAMP[1]+LAMP[2]],[0,25])
 for(const c of CURT)solid('curtain',c,[RY-95,RY-20],[14,2250])
 solid('couch',COUCH.x,COUCH.y,[COUCH.gap,440]);solid('couch',[COUCH.x[0],COUCH.x[0]+250],COUCH.y,[COUCH.gap,820]);legsOf(COUCH,48,COUCH.gap,30,'couch leg')
 solid('TV unit',TV.x,TV.y,[TV.gap,430]);legsOf(TV,40,TV.gap,20,'TV unit leg');solid('armchair',CHAIR.x,CHAIR.y,[CHAIR.gap,440]);legsOf(CHAIR,46,CHAIR.gap,20,'armchair leg')
 solid('coffee table',TABLE.x,TABLE.y,TABLE.top);legsOf(TABLE,TABLE.leg,TABLE.top[0],20,'coffee table leg');solid('chair seat',SEAT.x,SEAT.y,[430,460]);legsOf(SEAT,SEAT.leg,430,0,'chair leg')
 for(const s of [-1,1]){const a=ME[0]+s*85,b=ME[0]+s*185;solid('person',[Math.min(a,b),Math.max(a,b)],[ME[1]-635,ME[1]-395],[0,440])}
}

// ---- the lost things: size on the floor, thickness, how much of that outline is filled, and whether a claw may take it
const ITEMS={
 Keys:{a:'the keys',size:[70,46,9],fill:.6,mass:55,grip:16,slip:.1,lift:true},
 Earring:{a:'the earring',size:[16,14,4],fill:.55,mass:3,grip:12,slip:.25,lift:true},
 Pill:{a:'the pill',size:[10,10,5],fill:.8,mass:1,why:'It never picks up a pill. It stays beside it so that nobody else finds it first.'},
 Earbud:{a:'the earbud',size:[28,17,15],fill:.65,mass:5,grip:15,slip:.15,lift:true},
 'TV remote':{a:'the TV remote',size:[165,42,19],fill:.95,mass:130,why:'It is too heavy and too wide for the claw, so it stays beside it and calls.'},
}
const DECOYS={'a bottle cap':[30,30,7],'a dry leaf':[62,40,7],'a coin':[23,23,2],'a button':[17,17,3],'a hair tie':[42,38,4]}
/** Chance that a decoy, once noticed, is taken for the thing being looked for and has to be checked close up. Guesses. */
const LIKE={Keys:[.25,.45,.35,.2,.5],Earring:[.4,.1,.7,.7,.3],Pill:[.4,.05,.5,.85,.05],Earbud:[.55,.2,.25,.5,.15],'TV remote':[.05,.25,.02,.02,.1]}

// ---- the camera, and the chance that one look finds the thing. All of these are assumptions.
const EYE=[71,0,48],FOV=66,FOVV=50,PIX=1280,FOCAL=PIX/2/Math.tan(FOV/2*D),EYEH=34+EYE[2],MAXR=3200
const HALF=120,BEST=.95,DARK=.6,BUSY=.75,BLUR=.4,KNOW=.97 // pixels for an even chance; best chance per look; share of pixels that count under furniture, on the rug, while walking; chance that a close look at the real thing is read correctly
const pixels=(z,fill,d)=>FOCAL*FOCAL/(d*d)*(z[0]*z[1]*fill*Math.min(1,EYEH/d)+(z[0]+z[1])/2*z[2]*.8)
const chance=a=>BEST*a*a/(a*a+HALF*HALF)

// ---- the floor as a grid
const CELL=50,NX=RX/CELL,NY=RY/CELL,NC=NX*NY,isFloor=new Uint8Array(NC),shade=new Float32Array(NC),free=new Uint8Array(NC),zone=new Uint8Array(NC),midX=new Float64Array(NC),midY=new Float64Array(NC),level=new Float64Array(NC)
const mid=c=>[(c%NX+.5)*CELL,(Math.floor(c/NX)+.5)*CELL],cellAt=(x,y)=>{const i=Math.floor(x/CELL),j=Math.floor(y/CELL);return i<0||j<0||i>=NX||j>=NY?-1:j*NX+i}
const within=(x,y,o,m=0)=>x>o.x[0]-m&&x<o.x[1]+m&&y>o.y[0]-m&&y<o.y[1]+m
const nearLeg=(x,y,o,inset,w,m)=>[0,1].some(a=>[0,1].some(b=>Math.abs(x-(a?o.x[1]-inset-w/2:o.x[0]+inset+w/2))<m+w/2&&Math.abs(y-(b?o.y[1]-inset-w/2:o.y[0]+inset+w/2))<m+w/2))
const ZONES=['on the open floor','under the couch','under the TV unit','under the armchair','between the legs of the chair','behind a leg of the coffee table','at the edge of the rug','at the foot of a curtain','against the skirting board','behind the couch']
const LIKELY=[.35,2.2,1.6,1.8,1.5,1.7,1.7,1.8,1.8,1.6]     // how likely each kind of place is, by area. A guess about how things get lost.
function zoneOf(x,y){
 if(x<COUCH.x[0]&&within(x,y,COUCH,60))return 9
 if(within(x,y,COUCH))return 1;if(within(x,y,TV,20))return 2;if(within(x,y,CHAIR))return 3;if(within(x,y,SEAT,30))return 4
 if(nearLeg(x,y,TABLE,20,TABLE.leg,75))return 5
 if(within(x,y,RUG,45)&&!within(x,y,RUG,-45))return 6
 if(CURT.some(c=>x>c[0]-20&&x<c[1]+20&&y>RY-160))return 7
 if(x<110||x>RX-110||y>RY-110||y<110)return 8
 return 0
}
const BODY_R=188,TALL=112                                  // room the robot needs round its middle, and overhead, to walk
bot.ground=(x,y)=>within(x,y,RUG)?RUG.h:0
function gridRoom(){
 for(let c=0;c<NC;c++){
  const [x,y]=mid(c);zone[c]=zoneOf(x,y);midX[c]=x;midY[c]=y;level[c]=bot.ground(x,y)
  isFloor[c]=solids.some(s=>s.lo[2]<3&&x>s.lo[0]&&x<s.hi[0]&&y>s.lo[1]&&y<s.hi[1])?0:1
  shade[c]=solids.some(s=>s.lo[2]>30&&s.lo[2]<200&&x>s.lo[0]&&x<s.hi[0]&&y>s.lo[1]&&y<s.hi[1])?DARK:within(x,y,RUG)?BUSY:1
  free[c]=isFloor[c]&&!solids.some(s=>{if(s.lo[2]>TALL)return false;const dx=Math.max(s.lo[0]-x,0,x-s.hi[0]),dy=Math.max(s.lo[1]-y,0,y-s.hi[1]);return hyp(dx,dy)<BODY_R})?1:0
 }
 const g=flood(DOCK[0],DOCK[1]);for(let c=0;c<NC;c++)if(g.d[c]>1e8)free[c]=0      // pockets between chair legs that it cannot walk to
}
/** Is the straight line from a to b blocked by anything in the room? The boxes that can block are kept as one flat list of numbers. */
let flat=null
function blocked(a,b){
 if(!flat)flat=Float64Array.from(solids.filter(s=>s.name!=='wall'&&s.hi[2]>12).flatMap(s=>[...s.lo,...s.hi]))
 const F=flat,ax=a[0],ay=a[1],az=a[2],dx=1/(b[0]-ax||1e-7),dy=1/(b[1]-ay||1e-7),dz=1/(b[2]-az||1e-7)
 for(let n=0;n<F.length;n+=6){
  const x0=(F[n]-ax)*dx,x1=(F[n+3]-ax)*dx,y0=(F[n+1]-ay)*dy,y1=(F[n+4]-ay)*dy;let t0=Math.max(Math.min(x0,x1),Math.min(y0,y1),0),t1=Math.min(Math.max(x0,x1),Math.max(y0,y1),.9999);if(t0>=t1)continue
  const z0=(F[n+2]-az)*dz,z1=(F[n+5]-az)*dz;t0=Math.max(t0,Math.min(z0,z1));t1=Math.min(t1,Math.max(z0,z1));if(t0<t1)return true
 }
 return false
}

// ---- what can be seen from each possible standing place, worked out once from the furniture
const spots=[]
function* survey(){
 for(let j=2;j<NY;j+=4)for(let i=2;i<NX;i+=4){const c=j*NX+i;if(free[c])spots.push({c,p:mid(c),cells:null})}
 for(let j=2;j<NY;j+=2)for(let i=2;i<NX;i+=2){const c=j*NX+i;if(free[c]&&!spots.some(s=>hyp(s.p[0]-mid(c)[0],s.p[1]-mid(c)[1])<160))spots.push({c,p:mid(c),cells:null})}
 for(const s of spots){
  const a=[s.p[0],s.p[1],EYEH+bot.ground(...s.p)],cells=[],far=[],ang=[],goal=[0,0,0]
  for(let c=0;c<NC;c++){
   if(!isFloor[c])continue
   const x=midX[c],y=midY[c],dx=x-a[0],dy=y-a[1],d=Math.sqrt(dx*dx+dy*dy);if(d<250||d>MAXR)continue
   goal[0]=x;goal[1]=y;goal[2]=6+level[c];if(blocked(a,goal))continue
   cells.push(c);far.push(Math.round(d/20));ang.push(Math.floor((Math.atan2(dy,dx)/D+360)%360/3))
  }
  s.cells=Uint16Array.from(cells);s.far=Uint8Array.from(far);s.ang=Uint8Array.from(ang);yield
 }
}
const surveyor=survey();let surveyed=false
const surveyAll=()=>{while(!surveyed)surveyed=surveyor.next().done}
function surveySome(ms){const t=performance.now();while(!surveyed&&performance.now()-t<ms)surveyed=surveyor.next().done;return surveyed}

// ---- the map: for every cell, the chance that the thing would have been missed there by all the looks so far
// Two looks from nearly the same direction are not two independent chances: only the better one counts.
const chart_={old:new Float32Array(NC),best:new Float32Array(NC),from:new Int8Array(NC),prior:new Float32Array(NC),base:new Float32Array(NC),flash:new Float32Array(NC),age:9,changed:true}
const missed=c=>chart_.old[c]*(1-chart_.best[c]),eighth=a=>Math.floor(((a%360)+360)%360/45)
function clearChart(){chart_.old.fill(1);chart_.best.fill(0);chart_.from.fill(-1);chart_.flash.fill(0);chart_.changed=true}
function believe(){                                        // where to expect the thing before any look
 const P=chart_.prior;let sum=0;for(let c=0;c<NC;c++){P[c]=isFloor[c]?LIKELY[zone[c]]:0;sum+=P[c]}
 const m=lost.memory;let near_=0;const G=new Float32Array(NC)
 if(state.memory&&m)for(let c=0;c<NC;c++)if(isFloor[c]){const [x,y]=mid(c),d=hyp(x-m.p[0],y-m.p[1]);near_+=G[c]=Math.exp(-d*d/(2*110*110))}
 for(let c=0;c<NC;c++){chart_.base[c]=P[c]/sum;P[c]=near_?.25*P[c]/sum+.75*G[c]/near_:P[c]/sum}
}
const seenShare=()=>{let n=0,k=0;for(let c=0;c<NC;c++)if(isFloor[c]){n++;if(missed(c)<.5)k++}return k/n}
const covered=()=>{let s=0;for(let c=0;c<NC;c++)s+=chart_.base[c]*(1-missed(c));return s}
function markSeen(c,p,sector){
 if(chart_.from[c]===sector){if(p>chart_.best[c])chart_.best[c]=p}
 else{chart_.old[c]*=1-chart_.best[c];chart_.best[c]=p;chart_.from[c]=sector}
}

// ---- where the thing is, what lies about, and what the robot knows
const lost={name:'Keys',p:[0,0,0],yaw:0,where:'floor',zone:0,covered:false,off:null,memory:null,luck:[],home:null,dismissed:false}
const junk=[]
const state={busy:false,memory:false,time:0,dist:0,looks:0,glances:0,alarms:0,what:'Waiting',result:null,suspects:[],checked:new Set(),stage:-1,route:[],shots:[],notice:[],signal:null,runs:[],log:[],last:null,xray:true,show:true}
const item=()=>ITEMS[lost.name]
/** Where the thing may lie: well clear of legs and walls by its own half width. */
const lies=(x,y,r)=>{const c=cellAt(x,y);return c>=0&&!solids.some(s=>s.lo[2]<item().size[2]+2&&x>s.lo[0]-r&&x<s.hi[0]+r&&y>s.lo[1]-r&&y<s.hi[1]+r)}
const half=()=>Math.max(4,item().size[1]/2)
const PLACES=[
 ['under the couch',3,()=>[between(110,900),between(940,2760)]],
 ['skirting',2.5,()=>{const g=SK[0]+half()+3+30*rnd();return pickOne([()=>[g,between(80,800)],()=>[RX-g,between(80,900)],()=>[RX-g,between(2600,3080)],()=>[between(1380,1700),RY-g],()=>[between(2880,3060),RY-g],()=>[g,between(2880,3300)]])()}],
 ['rug edge',1.6,()=>pickOne([()=>[between(1430,2900),RUG.y[0]],()=>[between(1430,1900),RUG.y[1]],()=>[RUG.x[0],between(750,2330)],()=>[RUG.x[1],between(750,2330)]])()],
 ['table leg',1.6,()=>{const a=rnd()<.5,b=rnd()<.5,o=TABLE.leg/2+half()+6,x=a?TABLE.x[1]-42:TABLE.x[0]+42,y=b?TABLE.y[1]-42:TABLE.y[0]+42,s=rnd()<.5;return [x+(s?(rnd()<.5?o:-o):between(-15,15)),y+(s?between(-15,15):(rnd()<.5?o:-o))]}],
 ['chair legs',1.3,()=>[between(SEAT.x[0]+50,SEAT.x[1]-50),between(SEAT.y[0]+50,SEAT.y[1]-50)]],
 ['tv unit',1.4,()=>[between(3790,4110),between(1000,2500)]],
 ['armchair',1,()=>[between(1830,2470),between(2760,3300)]],
 ['curtain',.6,()=>[between(...pickOne(CURT)),between(RY-110,RY-60)]],
]
const OFF=[{text:'on a shelf',p:()=>[between(3200,3800),3150,742]},{text:'between the cushions of the couch',p:()=>[between(420,700),1853,432]},{text:'on the other side of the closed door',p:()=>[between(620,1160),RY+75,0]}]
function setLost(p,off){
 lost.off=off||null;lost.p=[p[0],p[1],off?p[2]:bot.ground(p[0],p[1])];lost.where='floor';lost.dismissed=false
 lost.zone=off?-1:zoneOf(p[0],p[1]);lost.covered=!off&&Math.min(Math.abs(p[0]-RUG.x[0]),Math.abs(p[0]-RUG.x[1]),Math.abs(p[1]-RUG.y[0]),Math.abs(p[1]-RUG.y[1]))<7&&within(p[0],p[1],RUG,8);if(lost.covered)lost.p[2]=0
 lost.home={p:lost.p.slice(),yaw:lost.yaw};state.runs=[];state.result=null
}
function randomPlace(){
 const sum=PLACES.reduce((s,p)=>s+p[1],0)
 for(let n=0;n<400;n++){let r=rnd()*sum,k=0;while((r-=PLACES[k][1])>0&&k<PLACES.length-1)k++;const q=PLACES[k][2]();if(lies(q[0],q[1],half()))return q}
 return [2600,500]
}
const AGO=['20 minutes','an hour','2 hours','3 hours','5 hours']
/** What the robot saw on its rounds before: usually the right place, sometimes where the thing lay before it was moved again. */
function remember(sure){
 const right=!lost.off&&(sure||rnd()<.75),p=right?lost.p:randomPlace();lost.memory={p:[p[0],p[1]],ago:pickOne(AGO),right,zone:zoneOf(p[0],p[1])}
}
function hide(){
 lost.yaw=rnd()*360
 if(rnd()<1/8){const o=pickOne(OFF);setLost(o.p(),o)}else setLost(randomPlace())
 remember(false);scatter_()
}
function scatter_(){
 Object.keys(DECOYS).forEach((name,k)=>{
  let p;for(let n=0;n<200;n++){p=rnd()<.45?randomPlace():[between(150,RX-150),between(150,RY-150)];if(lies(p[0],p[1],25)&&hyp(p[0]-lost.p[0],p[1]-lost.p[1])>260&&junk.every((j,i)=>i>=k||hyp(p[0]-j.p[0],p[1]-j.p[1])>200))break}
  junk[k]={name,k,p:[p[0],p[1],bot.ground(p[0],p[1])],yaw:rnd()*360,luck:[],fools:false}
 })
}
function deal(){                                           // the luck of this search, drawn once so that looking again from the same side does not help
 lost.luck=Array.from({length:8},rnd);lost.dismissed=false;lost.read=rnd()<KNOW
 for(const j of junk){j.luck=Array.from({length:8},rnd);j.fools=rnd()<LIKE[lost.name][j.k]}
}

// ---- taking a look
const lens=()=>{const M=P3.robotBase();return {p:at(M,EYE),a:sim.pose[2],M}}
const inView=(o,x,y)=>Math.abs(wrap(Math.atan2(y-o.p[1],x-o.p[0])/D-o.a))<FOV/2&&hyp(x-o.p[0],y-o.p[1])>EYEH/Math.tan(FOVV/2*D)
/** Share of a thing that is in plain view from o. */
function plain(o,p,size,yaw){let n=0;for(const k of [-1,0,1]){const q=[p[0]+Math.cos(yaw*D)*size[0]*.35*k,p[1]+Math.sin(yaw*D)*size[0]*.35*k];if(inView(o,...q)&&!blocked(o.p,[...q,p[2]+size[2]*.6]))n++}return n/3}
function eyeing(o,p,size,fill,yaw,dim){const d=Math.max(60,hyp(p[0]-o.p[0],p[1]-o.p[1],p[2]-o.p[2]));if(d>MAXR)return 0;const v=plain(o,p,size,yaw),c=cellAt(p[0],p[1]);return v?pixels(size,fill,d)*v*dim*(c>=0?shade[c]:1):0}
let table_=null
/** Chance of noticing the thing for every distance (steps of 20 mm) and light, for the thing being looked for. */
function tableFor(){const it=item();table_=[1,DARK,BUSY].map(s=>Float32Array.from({length:MAXR/20+2},(_,k)=>chance(pixels(it.size,it.fill,Math.max(60,hyp(k*20,EYEH)))*s)));return table_}
const lightOf=c=>shade[c]===1?0:shade[c]===DARK?1:2
function snapshot(walking){
 const o=lens(),dim=walking?BLUR:1,it=item(),gz=o.p[2]-EYEH;state[walking?'glances':'looks']++
 chart_.flash.fill(0);chart_.age=0;chart_.changed=true
 for(let c=0;c<NC;c++){
  if(!isFloor[c])continue
  const x=midX[c],y=midY[c],d=hyp(x-o.p[0],y-o.p[1]);if(d>MAXR||!inView(o,x,y))continue
  const p=chance(pixels(it.size,it.fill,hyp(d,EYEH))*shade[c]*dim);if(p<.03||blocked(o.p,[x,y,6+bot.ground(x,y)]))continue
  chart_.flash[c]=p;markSeen(c,p,eighth(Math.atan2(o.p[1]-y,o.p[0]-x)/D))
 }
 const see=(t,size,fill,yaw)=>{const a=eyeing(o,t.p,size,fill,yaw,dim);return chance(a)>t.luck[eighth(Math.atan2(o.p[1]-t.p[1],o.p[0]-t.p[0])/D)]}
 if(!walking)state.shots.push([o.p[0],o.p[1],gz])
 if(lost.where==='floor'&&(!lost.off||lost.off.text.includes('?'))&&!lost.dismissed&&!state.checked.has(lost)&&see(lost,it.size,it.fill*(lost.covered?.45:1),lost.yaw))suspect(lost)
 for(const j of junk)if(j.fools&&!state.checked.has(j)&&see(j,DECOYS[j.name],.8,j.yaw))suspect(j)
}
function suspect(t){if(state.suspects.includes(t))return;state.suspects.push(t);state.notice.push({t,text:'?',at:state.time})}

// ---- planning
const heapless={d:new Float32Array(NC),prev:new Int32Array(NC)}
/** Walking distance from a place to every free cell. */
function flood(x,y){
 const {d,prev}=heapless,s=nearestFree(x,y),buckets=[[s]];d.fill(1e9);prev.fill(-1);d[s]=0
 for(let b=0;b<buckets.length;b++){const q=buckets[b];if(!q)continue
  for(let n=0;n<q.length;n++){const c=q[n];if(Math.floor(d[c]/CELL)<b)continue
   const i=c%NX,j=(c-i)/NX
   for(let u=-1;u<2;u++)for(let v=-1;v<2;v++){
    if(!u&&!v||i+u<0||j+v<0||i+u>=NX||j+v>=NY)continue;const e=c+u+v*NX;if(!free[e]||(u&&v&&(!free[c+u]||!free[c+v*NX])))continue
    const w=d[c]+(u&&v?70.7:50);if(w<d[e]-.01){d[e]=w;prev[e]=c;const k=Math.floor(w/CELL);(buckets[k]||(buckets[k]=[])).push(e)}
   }}}
 return heapless
}
function nearestFree(x,y,d_){let b=-1,m=1e9;for(let c=0;c<NC;c++)if(free[c]&&!(d_&&d_[c]>1e8)){const p=mid(c),d=hyp(p[0]-x,p[1]-y);if(d<m){m=d;b=c}}return b}
const freeLine=(a,b)=>{const n=Math.ceil(hyp(b[0]-a[0],b[1]-a[1])/20);for(let k=0;k<=n;k++){const c=cellAt(a[0]+(b[0]-a[0])*k/n,a[1]+(b[1]-a[1])*k/n);if(c<0||!free[c])return false}return true}
/** A short way round the furniture to (x,y): corner points. */
function wayTo(x,y){
 const g=flood(sim.pose[0],sim.pose[1]),t=nearestFree(x,y,g.d),raw=[]
 for(let c=t;c>=0;c=g.prev[c])raw.push(mid(c));raw.reverse()
 const e=cellAt(x,y);if(e>=0&&free[e])raw.push([x,y])
 const pts=[raw[0]];let k=0;while(k<raw.length-1){let m=raw.length-1;while(m>k+1&&!freeLine(raw[k],raw[m]))m--;pts.push(raw[m]);k=m}
 const from=[sim.pose[0],sim.pose[1]];if(pts.length>1&&freeLine(from,pts[1]))pts[0]=from;else pts.unshift(from)
 return pts
}
const PACE=110,WINDOW=20                                   // walking speed for planning; the camera's view in steps of 3 degrees, a little narrower than it is
/** The next look: the place and direction that should find the thing soonest, by chance found per second of walking, turning and looking. */
function nextLook(tried){
 const g=flood(sim.pose[0],sim.pose[1]),P=chart_.prior,bins=new Float32Array(120),worth=state.used?.0009:.0035;let best=null
 for(const s of spots){
  if(g.d[s.c]>1e8)continue;bins.fill(0)
  for(let n=0;n<s.cells.length;n++){
   const c=s.cells[n],w=P[c];if(!w)continue;const p=table_[lightOf(c)][s.far[n]];if(p<.04)continue
   const from=((s.ang[n]*3+181.5)%360)/45|0,m=chart_.old[c]*(chart_.from[c]===from?Math.max(0,p-chart_.best[c]):(1-chart_.best[c])*p);bins[s.ang[n]]+=w*m
  }
  let sum=0;for(let k=0;k<WINDOW;k++)sum+=bins[k]
  for(let k=0;k<120;k++){
   const th=(k+WINDOW/2)*3,turn=Math.abs(wrap(th-sim.pose[2])),T=g.d[s.c]/PACE+turn/55+1
   if(sum>worth&&!tried.some(t=>t[0]===s.c&&Math.abs(wrap(t[1]-th))<20)){const v=sum/T;if(!best||v>best.v)best={v,gain:sum,c:s.c,p:s.p,th}}
   sum+=bins[(k+WINDOW)%120]-bins[k]
  }
 }
 return best
}

// ---- will the robot fit there, and can the claw get at it? Its parts as boxes, tested against the room's boxes.
const BODY=[[[-69,-76.1,0],[66.5,76.1,54]],[[-59,-53,41.8],[59,53,58.8]],[[1.5,-51.1,0],[98.1,51.1,35.2]],[[54.5,-12.5,41.6],[70,12.5,64.6]]]
const bodyBoxes=BODY.map(([lo,hi])=>({c:lo.map((v,k)=>(v+hi[k])/2),u:I3,e:lo.map((v,k)=>(hi[k]-v)/2),part:'body'}))
const placed=(M,b,grow=0)=>({c:at(M,b.c),u:b.u.map(u=>rot(M,u)),e:b.e.map(v=>v+grow),part:b.part})
const nearby=(p,r)=>solids.filter(s=>s.lo[2]<330&&p[0]>s.lo[0]-r&&p[0]<s.hi[0]+r&&p[1]>s.lo[1]-r&&p[1]<s.hi[1]+r)
const baseAt=(pose,L=[0,0])=>{const b=toWorld(pose,L),z=legs.reduce((t,_,i)=>t+bot.ground(...toWorld(pose,home(i)))/4,0);return mul(move(b[0],b[1],set.height+z),turnZ(pose[2]))}
function hit(b,s){for(let k=0;k<3;k++)if(Math.abs(b.c[k]-s.c[k])>b.e[0]*Math.abs(b.u[0][k])+b.e[1]*Math.abs(b.u[1][k])+b.e[2]*Math.abs(b.u[2][k])+s.e[k])return false;return boxHit(b,{...s,u:I3})}
function bump(M,qs,list,grow){
 if(!list.length)return null
 for(const b of bodyBoxes){const w=placed(M,b,grow);for(const s of list)if(hit(w,s))return ['body',s.name]}
 for(let i=0;i<4;i++)if(qs[i])for(const b of boxes(i,qs[i])){const w=placed(M,b,grow);for(const s of list)if(hit(w,s))return [legs[i],s.name]}
 return null
}
const armBump=(M,i,q,list,grow=1)=>{for(const b of boxes(i,q)){const w=placed(M,b,grow);for(const s of list)if(hit(w,s))return true}return false}
const armWay=(M,i,a,b,list)=>{const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/6)||1;for(let k=0;k<=n;k++)if(armBump(M,i,mix(a,b,k/n),list))return false;return true}
/** Arm poses close over the floor, claw at the given opening: ways round that need no headroom. */
const lows={}
function lowPoses(i,claw){
 const key=i+','+Math.round(claw);if(lows[key])return lows[key]
 const out=[];for(const z of [30,18])for(const r of [50,64,78])for(const psi of [-20,0,30,60,88]){const q=P3.reach(i,[HIPS[i][0]+r*Math.cos(psi*D),HIPS[i][1]+SY[i]*r*Math.sin(psi*D),z-34],[65.2,0,8],claw,-90,-140,-40);if(q)out.push(q)}
 return lows[key]=out
}
/** Arm poses from a to b that touch neither the robot nor the room, or null. */
function armRoute(M,i,a,b,list,quick){
 const memo=new Map(),ok=(u,v)=>{const k=u.join()+'>'+v.join();if(memo.has(k))return memo.get(k);let w=P3.armPath(i,u,v);if(w){let q=u;for(const s of w){if(!armWay(M,i,q,s,list)){w=null;break}q=s}}memo.set(k,w);return w}
 const d=ok(a,b);if(d)return d
 const far=(u,v)=>Math.max(...u.map((x,k)=>Math.abs(x-v[k]))),low=lowPoses(i,b[3]).filter(q=>!armBump(M,i,q,list)).sort((u,v)=>far(a,u)+far(u,b)-far(a,v)-far(v,b)).slice(0,quick?5:12)
 for(const v of low){const u=ok(a,v),w=u&&ok(v,b);if(w)return [...u,...w]}
 if(!quick)for(const v of low.slice(0,5)){const u=ok(a,v);if(u)for(const x of low.slice(0,5)){const w=x!==v&&ok(v,x),y=w&&ok(x,b);if(y)return [...u,...w,...y]}}
 return null
}
const HIPS=[0,1].map(i=>[SX[i]*C.HX,SY[i]*C.HY]),LEANS=[0,1].map(i=>P3.leanFor(i,legs.map((_,k)=>home(k))))
const gripAt=()=>[65.2,0,5.5+item().grip/2],shut=()=>Math.asin(Math.min(.9,item().grip/43))/D,WIDE=60,slim=()=>shut()+5            // the claw opens wide where there is room and only a little beside a wall
/** Joint poses that put the open claw round a point of the body's frame, and just above it. */
function grasp(i,p,open){const down=P3.reach(i,p,gripAt(),open,-90,-135,-45);if(!down)return null;for(const h of [26,20,15,11]){const above=P3.reach(i,[p[0],p[1],p[2]+h],gripAt(),open,-90,-140,-40);if(above&&P3.armPath(i,above,down)?.length===1)return {above,down,open}}return null}
const HOWS=[[70,0],[62,0],[77,0],[82,0],[70,30],[68,-20],[74,60],[72,88]]      // how far out from the hip, and which way, the claw takes the thing
const drops=[]
/** Arm poses that hold a thing over the tray. */
function overTray(i){
 if(drops[i])return drops[i];const list=[]
 for(let h=10;h<=60;h+=5)for(let k=88;k<=116;k+=4)for(let a=-90;a<=-40;a+=5){const q=[h,k,a,20],f=frames(i,q)[2],p=at(f,[65.2,0,12]);if(Math.abs(p[0])<40&&Math.abs(p[1])<34&&p[2]>72&&f[10]<-.5&&[15,20,25,30,36,42,48,54,60,66,72].every(c=>allowed(i,[h,k,a,c])))list.push({q,p})}
 return drops[i]=list.sort((a,b)=>hyp(a.p[0],a.p[1])-hyp(b.p[0],b.p[1])).slice(0,4)
}
const STAND=legs.map((_,i)=>stand[i]),lift_=q=>[q[0],q[1]+22,q[2]+10,q[3]]
function trayWay(M,i,from,list){for(const d of overTray(i)){const to=[d.q[0],d.q[1],d.q[2],from[3]];if(armBump(M,i,to,list))continue;const w=armRoute(M,i,from,to,list,true);if(w)return {way:w,to,p:d.p}}return null}
/** Could the robot stand at a pose, get there in a straight line from where it can walk freely, and be there on three feet? */
function fits(pose,i,list){                                  // returns the free place it slides in from
 const h=nearestFree(pose[0],pose[1],heapless.d),q=mid(h);if(hyp(q[0]-pose[0],q[1]-pose[1])>340||heapless.d[h]>1e8)return false
 for(let k=0;k<=6;k++)if(bump(baseAt([pose[0]+(q[0]-pose[0])*k/6,pose[1]+(q[1]-pose[1])*k/6,pose[2]]),STAND,list,k?9:5))return false
 return bump(baseAt(pose,LEANS[i]),STAND.map((s,k)=>k===i?null:s),list,3)?false:[q[0],q[1],pose[2]]
}
/** All the ways to stand and take the thing at p, best first. drag: along the straight line used for pulling it out. */
function* standings(p,drag){
 const out=[],zz=item().size[2]/2,list=nearby(p,480)
 for(const i of drag?[drag.i]:[0,1])for(const [r,psi] of drag?[[82,0],[76,0],[70,0]]:HOWS)for(let th=0;th<360;th+=15){
  const a=drag?drag.th:th,B=drag?[HIPS[i][0]+r,SY[i]*48]:[HIPS[i][0]+r*Math.cos(psi*D),HIPS[i][1]+SY[i]*r*Math.sin(psi*D)],o=toWorld([0,0,a],[B[0]+LEANS[i][0],B[1]+LEANS[i][1]]),pose=[p[0]-o[0],p[1]-o[1],a]
  out.push({i,B,pose,cost:hyp(pose[0]-sim.pose[0],pose[1]-sim.pose[1])/PACE+Math.abs(wrap(a-sim.pose[2]))/50});if(drag)break
 }
 out.sort((a,b)=>a.cost-b.cost)
 let left=70
 for(const s of out){
  yield null
  if(cellAt(s.pose[0],s.pose[1])<0)continue;s.hub=fits(s.pose,s.i,list);if(!s.hub)continue
  if(left--<=0)return
  if(plan_(baseAt(s.pose,LEANS[s.i]),s.i,STAND[s.i],p,list,drag))yield s
 }
}
/** The arm's moves from q to round the thing at p, or null: the way there, the closing pose, and (unless it is only pulled) a way to the tray. */
function plan_(M,i,q,p,list,drag){
 for(const open of [WIDE,slim()]){
  const g=grasp(i,back(M,[p[0],p[1],p[2]+item().size[2]/2]),open);if(!g||armBump(M,i,g.above,list)||!armWay(M,i,g.above,g.down,list))continue
  const way=armRoute(M,i,[q[0],q[1],q[2],open],g.above,list);if(!way)continue
  if(!drag){const t=trayWay(M,i,[...g.above.slice(0,3),shut()],list);if(!t)continue}
  return {...g,way}
 }
 return null
}
function* firstOf(gen){for(const s of gen){if(s)return s;yield}return null}
const PULL=50,EASE=13
/** Where the robot has no headroom to lift the thing over its back: a straight line along which to pull it out into the open. */
function* pullPlan(p){
 for(const th of [180,165,195,150,210,0,90,270])for(const i of [0,1]){
  const d=[Math.cos(th*D),Math.sin(th*D)];let q=p.slice(),n=0
  if(!(yield* firstOf(standings(q,{th,i}))))continue
  for(n=1;n<=22;n++){
   q=[p[0]-d[0]*PULL*n,p[1]-d[1]*PULL*n,0];q[2]=bot.ground(q[0],q[1])
   if(!lies(q[0],q[1],20))break
   if(!within(q[0],q[1],COUCH,15)&&(yield* firstOf(standings(q))))return {th,i,n}
   if(!(yield* firstOf(standings(q,{th,i}))))break
  }
 }
 return null
}

// ---- moving about
const say=t=>{if(state.said!==t){state.said=t;const e=$('#task');if(e)e.textContent=t}}
const watch={t:0}
/** Between the furniture's legs there is no room to turn: slide in from the free place beside it, and later out the same way. */
function* slideIn(s){yield* goTo(s.hub,false,80,true);state.away=s.hub;yield* P3.walk(s.pose,60,1.5,.9)}
function* backOut(){const h=state.away;if(!h)return;if(Math.abs(wrap(h[2]-sim.pose[2]))<12&&hyp(h[0]-sim.pose[0],h[1]-sim.pose[1])<360)yield* P3.walk(h,60,6,4);state.away=null}
/** Walk round the furniture to a pose. eyes: keep taking looks on the way, and stop short (false) as soon as something is noticed. */
function* goTo(pose,eyes,top=PACE,fine=false){
 yield* backOut()
 const pts=wayTo(pose[0],pose[1]);if(!pts)return false
 pts.push([pose[0],pose[1]]);state.plan=pts;let k=1,n=0
 while(n++<240*90){
  const [x,y,a]=sim.pose,last=k>=pts.length-1,t=pts[k],dx=t[0]-x,dy=t[1]-y,d=hyp(dx,dy)
  if(!last&&d<45){k++;continue}
  let left=d;for(let m=k;m<pts.length-1;m++)left+=hyp(pts[m+1][0]-pts[m][0],pts[m+1][1]-pts[m][1])
  const want=left<200?pose[2]:Math.atan2(dy,dx)/D,da=wrap(want-a),end=wrap(pose[2]-a)
  if(last&&d<(fine?2.5:14)&&Math.abs(end)<(fine?1.2:4))break
  const v=Math.min(top,left*2.2+6)*(left<200?1:clamp(Math.cos(da*D)*1.3-.3,.06,1)),b=(Math.atan2(dy,dx)/D-a)*D
  sim.order=P3.rein([Math.cos(b)*v,Math.sin(b)*v,clamp(da*2.4,-55,55)])
  if(eyes&&(watch.t-=P3.TICK)<=0){watch.t=.6;snapshot(true);if(state.suspects.length){yield* halt_();return false}}
  yield
 }
 yield* halt_();return true
}
function* halt_(){sim.order=[0,0,0];state.plan=null;while(!P3.still())yield}
function* peer(){yield* P3.wait(.35);snapshot(false);yield* P3.wait(.35)}
/** A place from which to have a close look at p: in plain view, near, and quick to get to. */
function closeSpot(p){
 const g=flood(sim.pose[0],sim.pose[1]);let best=null
 for(let c=0;c<NC;c++){
  if(!free[c]||g.d[c]>1e8)continue;const q=mid(c),d=hyp(p[0]-q[0],p[1]-q[1]);if(d<300||d>1500)continue
  const th=Math.atan2(p[1]-q[1],p[0]-q[0])/D,cost=g.d[c]/PACE+Math.abs(wrap(th-sim.pose[2]))/70+Math.max(0,d-400)/25;if(best&&cost>=best.cost)continue
  const e=[q[0]+EYE[0]*Math.cos(th*D),q[1]+EYE[0]*Math.sin(th*D),EYEH+bot.ground(...q)];if(blocked(e,[p[0],p[1],p[2]+4]))continue
  best={cost,d,pose:[q[0],q[1],th]}
 }
 return best
}
const cap=s=>s[0].toUpperCase()+s.slice(1),whereText=()=>lost.off?lost.off.text:ZONES[zoneOf(lost.p[0],lost.p[1])]
/** Something was noticed: walk up to it and have a close look. True if it is the lost thing. */
function* inspect(t){
 phase(2);state.what='Checking something';say('There is something small over there. From here it could be '+item().a+'. Walking closer to make sure.')
 const s=closeSpot(t.p);if(s){yield* goTo(s.pose,false)}
 yield* P3.wait(.9);state.looks++;state.suspects=state.suspects.filter(x=>x!==t);state.checked.add(t);state.notice=state.notice.filter(n=>n.t!==t)
 if(t===lost&&lost.read){state.notice.push({t,text:lost.name,at:state.time,ok:true});return true}
 state.alarms++;state.notice.push({t,text:t===lost?'not it?':t.name,at:state.time})
 if(t===lost){lost.dismissed=true;say('It looked at '+item().a+' close up and took it for something else. That is a mistake this page allows for.')}
 else say('False alarm: '+t.name+'. It remembers that and goes on.')
 yield* P3.wait(1.1);return false
}

// ---- once it is found
const holding={leg:-1,rel:null,drag:false,tray:null,fall:0,vz:0}
const lostModel=()=>mul(move(...lost.p),turnZ(lost.yaw))
function* raiseArm(i,pose){yield* P3.freeLeg(i);yield* P3.lean(toBody(sim.pose,toWorld(pose,LEANS[i])));yield* P3.wait(.12)}
/** Foot back on the floor, clear of the furniture. */
function* footDown(){
 if(!sim.arm)return
 const i=sim.arm.leg,M=P3.robotBase(),w=armRoute(M,i,sim.arm.q,sim.arm.from,nearby(sim.pose,420));if(w){for(const q of w)yield* P3.arm(q,170);sim.arm=null;yield* P3.lean(null)}else{state.log.push('plant');yield* P3.plantLeg()}
}
/** Lower the open claw round the thing. False if it cannot from where the robot really came to stand. */
function* takeHold(i,drag){
 const g=plan_(P3.robotBase(),i,sim.arm.q,lost.p,nearby(sim.pose,420),drag);if(!g)return null
 for(const q of g.way)yield* P3.arm(q,190);yield* P3.arm(g.down,90);yield* P3.arm([...g.down.slice(0,3),shut()],150)
 if(!drag&&rnd()<item().slip){say('It slipped out of the claw. Trying again.');state.slips++;yield* P3.arm(g.down,200);yield* P3.arm(g.above,120);return 'slip'}
 holding.leg=i;holding.drag=!!drag;holding.off=drag?[lost.p[0]-tipAt()[0],lost.p[1]-tipAt()[1]]:null;holding.rel=mul(undo(P3.legFrames()[i][2]),lostModel());lost.where='claw';return g
}
const tipAt=()=>at(P3.legFrames()[holding.leg<0?0:holding.leg][2],gripAt())
function letGo(){if(lost.where==='claw'){const m=holdModel();lost.p=[m[12],m[13],bot.ground(m[12],m[13])];lost.yaw=Math.atan2(m[1],m[0])/D;lost.where='floor'}holding.leg=-1}
const holdModel=()=>{if(holding.drag){const t=tipAt(),x=t[0]+holding.off[0],y=t[1]+holding.off[1];return mul(move(x,y,bot.ground(x,y)),turnZ(lost.yaw))}return mul(P3.legFrames()[holding.leg][2],holding.rel)}
/** Pull the thing towards the open, one arm's length at a time. */
function* pullOut(pl){
 state.what='Pulling it out'
 for(let n=0;n<pl.n*1.4+3;n++){
  if(!within(lost.p[0],lost.p[1],COUCH,15)&&(yield* firstOf(standings(lost.p))))return true
  say('No room under here to lift '+item().a+' over its back. It pulls it along the floor instead, a little at a time.')
  const s=yield* firstOf(standings(lost.p,{th:pl.th,i:pl.i}));if(!s){state.log.push('nostand '+lost.p.map(Math.round));return false}
  if(state.away&&n){state.away=s.hub;yield* P3.walk(s.pose,60,1.5,.9)}else yield* slideIn(s);yield* raiseArm(pl.i,s.pose)
  const g=yield* takeHold(pl.i,true);if(!g||g==='slip'){state.log.push('drag '+lost.p.map(Math.round)+' pose '+sim.pose.map(Math.round)+' want '+s.pose.map(Math.round));yield* footDown();return false}
  const L0=(sim.leanAim||[0,0]).slice(),from=back(P3.robotBase(),[...tipAt()]),T=1.1,z=from[2]
  for(let t=0;t<T;t+=P3.TICK){const u=t/T,e=u*u*(3-2*u);sim.leanAim=[L0[0]-EASE*e,L0[1]];const q=P3.reach(pl.i,[from[0]-(PULL-EASE)*e,from[1],z],gripAt(),shut(),-90,-150,-20);if(q)sim.arm={...sim.arm,q};yield}
  letGo();const q=sim.arm.q,M=P3.robotBase();yield* P3.arm([...q.slice(0,3),slim()+15],220);const u=P3.reach(pl.i,[from[0]-(PULL-EASE),from[1],z+14],gripAt(),slim()+15,-90,-150,-20);if(u)yield* P3.arm(u,150)
  yield* footDown()
 }
 return !within(lost.p[0],lost.p[1],COUCH,15)
}
function* pickUp(){
 for(let n=0;n<3;n++){
  const s=yield* firstOf(standings(lost.p));if(!s)return false
  state.what='Picking it up';say('Found '+item().a+' '+whereText()+'. Turning so that a front claw can reach.')
  flood(sim.pose[0],sim.pose[1]);yield* slideIn(s);yield* raiseArm(s.i,s.pose)
  for(let k=0;k<3;k++){
   say('Standing on three feet, the fourth is the arm. Closing the claw on '+item().a+'.')
   const g=yield* takeHold(s.i);if(!g)break;if(g==='slip')continue
   const M=P3.robotBase(),list=nearby(sim.pose,420);yield* P3.arm([...g.above.slice(0,3),shut()],110)
   const t=trayWay(M,s.i,sim.arm.q,list);if(!t){letGo();break}
   for(const q of t.way)yield* P3.arm(q,150);yield* P3.wait(.15)
   const m=mul(undo(P3.robotBase()),holdModel());holding.tray=m;holding.vz=0;lost.where='tray';holding.leg=-1;holding.goal=[t.p[0],t.p[1]]
   yield* P3.arm([...t.to.slice(0,3),70],260);yield* P3.wait(.3);yield* P3.arm(t.to,260);yield* footDown();return true
  }
  yield* footDown()
 }
 return false
}
function* deliver(){
 phase(4);state.what='Bringing it';say('Bringing '+item().a+' to you in its tray.')
 yield* goTo(HANDOVER,false,PACE);finish_('brought','Done in '+clock(state.time)+'. '+cap(item().a)+(lost.name==='Keys'?' were ':' was ')+state.foundAt+', and '+(lost.name==='Keys'?'are':'is')+' now in the tray beside your feet.');state.signal='ok'
}
const STEPS=['Work out which look is worth the most: likely places first','Walk, look, and mark the floor that was seen','Something noticed: walk closer and check','Found: pick it up if a claw can, or stay beside it and call','Bring it, or say which floor was seen and which was not']
function phase(n){state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':k<n&&n>2?'done':''})}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function finish_(how,text){
 state.busy=false;state.result=how;state.what={brought:'Brought to you',beside:'Waiting beside it',none:'Not found'}[how];say(text);phase(how==='beside'?3:5)
 state.runs.push({memory:state.used,how,time:state.time,looks:state.looks,found:state.foundTime,share:seenShare()});showRuns()
}
function begin(){
 state.busy=true;state.result=null;state.signal=null;state.foundAt='';state.foundTime=null;state.used=state.memory;state.slips=0
 Object.assign(state,{time:0,dist:0,looks:0,glances:0,alarms:0,suspects:[],checked:new Set(),route:[],shots:[],notice:[]})
 clearChart();believe();deal();tableFor();watch.t=0
}
function* job(){
 if(lost.where==='tray'&&state.result!=='brought'){state.busy=true;state.signal=null;yield* deliver();return}
 if(lost.where==='claw')letGo()
 if(state.result){                                          // the same hiding place again: everything back to where it was
  lost.p=lost.home.p.slice();lost.yaw=lost.home.yaw;lost.where='floor';P3.teleport(...DOCK)
 }
 begin();phase(0);state.what='Planning'
 while(!surveyed){surveyed=surveyor.next().done;say('Working out what can be seen from where in this room.');yield}
 if(state.used&&lost.memory)say('On its rounds it last saw '+item().a+' '+ZONES[lost.memory.zone]+', '+lost.memory.ago+' ago. It goes there first.')
 else say('It does not know where '+item().a+' could be. Starting with the most likely places it can see soonest.')
 yield* P3.wait(1.2)
 const tried=[];let found=false,why='seen'
 while(!found){
  if(state.suspects.length){
   const [x,y]=sim.pose,t=state.suspects.sort((a,b)=>hyp(a.p[0]-x,a.p[1]-y)-hyp(b.p[0]-x,b.p[1]-y))[0];found=yield* inspect(t);continue
  }
  if(state.time>900){why='time';break}
  const v=covered()<.975?nextLook(tried):null;if(!v)break
  phase(1);state.what='Searching';const z=zoneInView(v),m=lost.memory
  if(state.used&&m&&!tried.length)state.said='';else say(state.used&&m&&hyp(m.p[0]-v.p[0],m.p[1]-v.p[1])>1300&&covered()>.7?'It is not where it was last seen. Searching the rest of the room, '+z+' next.':'Next look: '+z+'. The green floor has been seen well enough to rule '+item().a+' out there.')
  const there=yield* goTo([v.p[0],v.p[1],v.th],true)
  tried.push([v.c,v.th]);if(there){yield* peer()}
 }
 if(!found){yield* notFound(why);return}
 state.foundAt=whereText();state.foundTime=state.time;phase(3);state.what='Found it'
 say('Found '+item().a+' '+state.foundAt+', after '+clock(state.time)+' and '+state.looks+' looks.');yield* P3.wait(.8)
 if(item().lift){
  say('Found '+item().a+' '+state.foundAt+'. Working out how to stand to reach it.')
  let ok=false;flood(sim.pose[0],sim.pose[1])
  if(yield* firstOf(standings(lost.p)))ok=yield* pickUp()
  else if(within(lost.p[0],lost.p[1],COUCH)){const pl=yield* pullPlan(lost.p);if(pl&&(yield* pullOut(pl)))ok=yield* pickUp()}
  if(ok){yield* deliver();return}
 }
 // it cannot or must not take it: go and stand beside it
 const s=closeSpot(lost.p);if(s)yield* goTo(s.pose,false,80)
 state.signal='ok';finish_('beside',(item().lift?'Found '+item().a+' '+whereText()+', but the claw cannot get at it there. It stays beside it with its light on and beeps.':'Found '+item().a+' '+whereText()+'. '+item().why)+' Time: '+clock(state.foundTime)+'.')
}
/** What kind of place a planned look is mainly for. */
function zoneInView(v){
 const s=spots.find(s=>s.c===v.c),w=new Float32Array(ZONES.length)
 for(let n=0;n<s.cells.length;n++)if(Math.abs(wrap(s.ang[n]*3+1.5-v.th))<31){const c=s.cells[n],p=table_[lightOf(c)][s.far[n]];w[zone[c]]+=chart_.prior[c]*missed(c)*p}
 return ZONES[w.indexOf(Math.max(...w))]
}
function* notFound(why){
 phase(4);state.what='Coming back';const seen=Math.round(seenShare()*100),n=ZONES.map(()=>0);for(let c=0;c<NC;c++)if(isFloor[c]&&missed(c)>=.5)n[zone[c]]++
 const miss=n.map((k,z)=>[k,z]).filter(a=>a[0]>=4).sort((a,b)=>b[0]-a[0]).slice(0,3).map(a=>a[1]?'floor '+ZONES[a[1]]:'some of the open floor')
 say('It has run out of looks that are worth the walk. Coming back to tell you.');yield* goTo(HANDOVER,false);state.signal='none'
 finish_('none','Not found. It saw '+seen+' % of this floor well enough to notice '+item().a+(why==='time'?' before its 15 minutes were up':'')+'. '+(miss.length?'Not seen well enough: '+miss.join(', ')+'. ':'')+'It cannot look on a shelf, inside the couch or behind a closed door, so try there.')
}
function* halt(){
 state.what='Stopping';sim.order=[0,0,0]
 if(sim.arm){letGo();const q=sim.arm.q;yield* P3.arm([q[0],q[1],q[2],Math.max(q[3],50)],220);yield* footDown()}else if(sim.leanAim)yield* P3.lean(null)
 yield* halt_();state.busy=false;state.result=null;state.suspects=[];state.signal=null;phase(-1);state.what='Stopped';say(lost.where==='tray'?'Stopped, with '+item().a+' in the tray. Press Find it to have it brought.':'Stopped, standing on four feet. Press Find it to start a new search from here.')
}

// ---- every tick
const audit={on:false,n:0,count:0,hits:[],top:0,joints:0}
let lastAt=null
app.tick=dt=>{
 const p=sim.pose;if(state.busy){state.time+=dt;if(lastAt)state.dist+=hyp(p[0]-lastAt[0],p[1]-lastAt[1]);const r=state.route[state.route.length-1];if(!r||hyp(r[0]-p[0],r[1]-p[1])>45)state.route.push([p[0],p[1]])}
 lastAt=[p[0],p[1]];chart_.age+=dt
 if(lost.where==='tray'&&holding.tray){                     // it drops into the tray and lies there
  const m=holding.tray,floor_=44.5;if(m[14]>floor_){holding.vz-=9810*dt;m[14]+=holding.vz*dt;if(m[14]<=floor_){holding.tray=mul(move(clamp(m[12],-30,30),clamp(m[13],-28,28),floor_),turnZ(Math.atan2(m[1],m[0])/D))}}
 }
 if(audit.on&&++audit.n%8===0){
  const M=P3.robotBase(),h=bump(M,sim.q,nearby(sim.pose,420),0);if(h){audit.count++;if(audit.hits.length<30)audit.hits.push([Math.round(state.time*10)/10,...h,...sim.pose.map(Math.round),state.what])}
  if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b)){audit.joints++;audit.j=[state.what,state.said.slice(0,30),sim.q.map(q=>q.map(Math.round)),sim.bad,sim.arm&&sim.arm.leg]}
 }
}
const report=()=>({item:lost.name,where:whereText(),off:!!lost.off,busy:state.busy,result:state.result,time:Math.round(state.time),found:state.foundTime&&Math.round(state.foundTime),looks:state.looks,alarms:state.alarms,seen:Math.round(seenShare()*100),dist:Math.round(state.dist/100)/10,memory:state.used,right:lost.memory.right,dismissed:lost.dismissed,slips:state.slips,hits:audit.count,joints:audit.joints,log:state.log.length,odds:lost.off?null:Math.round(missed(cellAt(lost.home.p[0],lost.home.p[1]))*100)/100,pose:sim.pose.map(Math.round),what:state.what})

solidRoom()
// ---- how it looks. Furniture marked ghost can be drawn see-through (see ghosts()), so that the floor under it stays in view.
const thing={},shown_=[]
let ghostly=1
const see_=(g,o)=>put(g,o)
/** A lived-in family room. Every shape sits where solidRoom() has it; what is new hangs on the walls or stands on the furniture. */
function furnish(){
 if(!live){for(const n of [...Object.keys(ITEMS),...junk.map(j=>j.name),'a bottle cap','a dry leaf','a coin','a button','a hair tie'])thing[n]=[];thing.lamp=[put(null,{color:'#2f3d38'})];return}
 const Q=DECOR,L=DECOR_LIVING,first=scene.objects.length,OAK='#b98a58',NUT='#7a5233',W1='#ece2cc',LOW='#9db1ae'
 const N=e=>e[1]>RY,S=e=>e[1]<0,We=e=>e[0]<0,Ea=e=>e[0]>RX
 /** Marks shapes as furniture that can be drawn see-through. */
 const faint=()=>ghostly<.985,G=(...l)=>l.flat(9).forEach(o=>{o.ghost=true;o.hide=faint})
 Q.planks({x0:0,y0:0,x1:RX,y1:RY,w:124,l:1300,color:'#cda678',vary:.09,seed:41})
 // the walls: the ones between the viewer and the room are left out of the picture, a low cut edge stays
 const sides=[[[RX,RY],[0,RY],N],[[0,RY],[0,0],We],[[0,0],[RX,0],S],[[RX,0],[RX,RY],Ea]]
 for(const [p,q,hide] of sides){Q.wall({from:p,to:q,h:2400,t:WT,color:W1,skirt:false,crown:false,hide})
  const l=hyp(q[0]-p[0],q[1]-p[1]),north=hide===N,runs=north?[[0,RX-DOOR[1]-70],[RX-DOOR[0]+70,l]]:[[0,l]],turn=Math.atan2(q[1]-p[1],q[0]-p[0])/D
  Q.piece({at:[p[0],p[1],0],turn,hide,cast:false},to=>{for(const [u,v] of runs){to({color:LOW,mat:'paint'},box([u,0,0],[v,1,960]));to(Q.M.trim,Q.mould([[0,0],[12,0],[18,10],[18,24],[8,32],[0,34]],[u,0,955],[v,0,955]),Q.mould([[0,-2],[SK[0],-2],[SK[0],66],[9,80],[5,SK[1]],[0,SK[1]]],[u,0,0],[v,0,0]))}})
  see_(roundBox(north||hide===S?[-WT,north?RY:-WT,-30]:[hide===We?-WT:RX,0,-30],north||hide===S?[RX+WT,north?RY+WT:0,60]:[hide===We?0:RX+WT,RY,60],3,1),{color:'#d8cdb6',mat:'plaster',cast:false,hide:e=>!hide(e)})
 }
 // door, window, curtains a finger's width off the floor
 Q.door({at:[(DOOR[0]+DOOR[1])/2,RY,0],w:DOOR[1]-DOOR[0],h:2050,color:'#f3efe4',hide:N});Q.window({at:[2150,RY,880],w:900,h:1200,view:'garden',hide:N,seed:12})
 for(const [u0,u1] of CURT)see_(Q.sheet(90,16,(u,v)=>[u0+(u1-u0)*u,RY-57+Math.sin(u*Math.PI*11)*(22+8*v)+Math.sin(u*31+v*4)*4,2236-2222*v]),{color:'#d8a94e',mat:'linen',hide:N})
 Q.piece({hide:N},to=>{to(Q.wood(NUT,Q.X,'walnut'),tube([[1390,RY-57,2256],[2910,RY-57,2256]],12,14),cushion([1378,RY-57,2256],[22,22,22],1,1,10),cushion([2922,RY-57,2256],[22,22,22],1,1,10));to(Q.M.brass,...[1412,2888].map(x=>roundBox([x-9,RY-66,2234],[x+9,RY,2278],3,1)),CURT.flatMap(([u,v])=>[0,1,2,3,4,5].map(k=>ring([u+(v-u)*(k+.5)/6,RY-57,2250],18,2.4,[1,0,0],16))))})
 // the rug: flat enough to walk over, as before
 Q.rug({x0:RUG.x[0],y0:RUG.y[0],x1:RUG.x[1],y1:RUG.y[1],z:0,t:RUG.h-1.5,style:'diamonds',c:['#e6d8bd','#b5574a','#4a6680','#d8a94e'],seed:8})
 // couch: 12 cm of air underneath
 {const at=[(COUCH.x[0]+COUCH.x[1])/2,(COUCH.y[0]+COUCH.y[1])/2,0],w=(COUCH.y[1]-COUCH.y[0])/2,d=(COUCH.x[1]-COUCH.x[0])/2
  G(L.couch({at,turn:90,x0:-w,x1:w,y0:-d,y1:d,seat:440,back:820,arm:620,armL:190,armR:190,n:2,gap:COUCH.gap,backD:235,fabric:'#56728c',mat:'cloth',legs:NUT,legIn:54,legR:24}))
  G(L.cushionAt({at:[395,1165,440],turn:86,color:'#d8a94e',mat:'knit',s:400,lean:-22,seed:3}),L.cushionAt({at:[400,2540,440],turn:94,color:'#e9dfc9',s:410,lean:-22,stripe:'#b5574a',seed:7}),L.cushionAt({at:[500,2380,440],turn:112,color:'#7f9a78',mat:'cotton',s:330,lean:-26,seed:9}))
  G(Q.throwOver({at:[at[0]+60,COUCH.y[0]+95,0],turn:0,x0:-190,x1:190,path:[[-104,300],[-102,540],[-86,594],[-46,628],[0,632],[46,628],[86,594],[102,540],[104,450]],color:'#e6d8bd',stripes:'#56728c',seed:6}))}
 // TV unit: 6 cm of air underneath, slatted doors
 {const [u0,u1]=TV.x,[v0,v1]=TV.y,T=430;G(Q.piece({},to=>{const c=Q.wood(OAK,Q.Y),z=Q.wood(OAK,Q.Z);to(c,roundBox([u0,v0,T-26],[u1,v1,T],6,2),roundBox([u0+10,v0+8,TV.gap],[u1-4,v1-8,TV.gap+20],3,1));to(z,...[v0+8,v1-26].map(y=>box([u0+10,y,TV.gap+6],[u1-4,y+18,T-24])));to({color:Q.shade(OAK,-.45),mat:'oak',grain:Q.Z},box([u0+22,v0+20,TV.gap+18],[u1-8,v1-20,T-24]))
   const w=(v1-v0-60)/3;for(const k of [0,2])to(Q.wood(Q.shade(OAK,.05),Q.Z),Array.from({length:Math.floor(w/22)},(_,j)=>roundBox([u0+9,v0+26+k*(w+4)+j*22,TV.gap+24],[u0+22,v0+26+k*(w+4)+j*22+17,T-32],3,1)))
   const m0=v0+26+w+4;to(c,box([u0+16,m0,240],[u1-10,m0+w-6,256]));to(z,...[m0-8,m0+w-4].map(y=>box([u0+12,y,TV.gap+10],[u1-10,y+8,T-24])))
   to(Q.M.black,roundBox([u0+30,m0+60,256],[u0+250,m0+340,312],6,2));to({color:'#58d08a',mat:'flat',emit:.8},box([u0+29,m0+80,270],[u0+30.4,m0+88,274]));const b=['#b5574a','#4a6680','#d8a94e','#e8e2d3','#7f9a78'];b.forEach((c_,k)=>to({color:c_,mat:'print'},roundBox([u0+34,m0+30,TV.gap+20+k*24],[u0+224,m0+330-k*9,TV.gap+42+k*24],3,1)))}))
  see_(merge([v0+20,v1-60].flatMap(y=>[u0+20,u1-60].map(x=>roundBox([x,y,0],[x+40,y+40,TV.gap+4],5,2)))),{color:Q.shade(OAK,-.2),mat:'oak',grain:Q.Z})
  G(Q.tv({at:[4015,1750,T],turn:-90,w:1120}),Q.plant({at:[3930,1040,T],h:280,r:52,potH:86,kind:'succulent',color:'#e9dfc9',potMat:'ceramic',seed:3}))}
 // the armchair and the person who asked
 {const [u0,u1]=CHAIR.x,[v0,v1]=CHAIR.y;G(L.couch({x0:u0,x1:u1,y0:v0,y1:v1,seat:440,back:1060,arm:640,armL:165,armR:165,n:1,gap:CHAIR.gap,backD:150,fabric:'#d9cbb0',mat:'wool',legs:NUT,legIn:43,legR:23}))}
 const me=L.sitter({at:[ME[0],ME[1],440],feetX:134,feetY:-452,nod:.12,top:'sweater',shirt:'#5f8069',trousers:'#3f4d60',hair:'#5a3524',hairStyle:'bob',skin:'#d9a583',socks:'#d8a94e',age:.3})
 // coffee table, what the family left on it
 {const [u0,u1]=TABLE.x,[v0,v1]=TABLE.y,[z0,T]=TABLE.top,l=TABLE.leg;G(Q.piece({},to=>{to(Q.wood(OAK,Q.Y),...[0,1,2,3].map(k=>roundBox([u0+k*(u1-u0)/4+.6,v0+72,z0],[u0+(k+1)*(u1-u0)/4-.6,v1-72,T],3,1)));to(Q.wood(Q.shade(OAK,-.06),Q.X),roundBox([u0,v0,z0],[u1,v0+71,T],6,2),roundBox([u0,v1-71,z0],[u1,v1,T],6,2))}))
  see_(merge([u0+20,u1-20-l].flatMap(x=>[v0+20,v1-20-l].map(y=>roundBox([x,y,0],[x+l,y+l,z0],6,2)))),{color:Q.shade(OAK,-.1),mat:'oak',grain:Q.Z})
  G(Q.bookStack({at:[2020,1420,T],n:2,scale:.95,turn:84,seed:6,colors:['#4a6680','#d8a94e']}),Q.mug({at:[2235,1800,T],color:'#b5574a',turn:-60,drink:'#6b4128'}),Q.piece({at:[2200,1545,T],turn:80},to=>{to(Q.M.paper,box([-148,-105,0],[148,105,1]),moved(box([-148,-105,1],[148,105,1.8]),turnZ(9)));const I=(c,...g)=>to({color:c,mat:'paper',cast:false},g);I('#d8a94e',Q.disc(86,56,2.1,22,20));I('#b5574a',box([-60,-50,1.9],[10,-2,2.5]),Q.plate([[-70,-2],[20,-2],[-25,38]],1.9,2.5));I('#7f9a78',box([-120,-62,1.9],[110,-52,2.5]));for(const [k,c] of ['#b5574a','#4a6680','#7f9a78','#d8a94e'].entries())to({color:c,mat:'plastic'},moved(merge([cylinder([0,0,4.5],[74,0,4.5],4.4,10),cylinder([74,0,4.5],[86,0,4.5],1.6,8)]),mul(move(-60+k*44,-132-k%2*16,0),turnZ(20+k*47))))}))}
 // the chair in the corner, a school bag over its back
 {const [u0,u1]=SEAT.x,[v0,v1]=SEAT.y,l=SEAT.leg,c=(u0+u1)/2,m=(v0+v1)/2;see_(merge([u0,u1-l].flatMap(x=>[v0,v1-l].map(y=>roundBox([x,y,0],[x+l,y+l,434],6,2)))),{color:NUT,mat:'walnut',grain:Q.Z})
  G(Q.piece({},to=>{to(Q.wood(NUT,Q.X,'walnut'),roundBox([u0-10,v0-10,430],[u1+10,v1+10,460],12,3));to(Q.wood(NUT,Q.Z,'walnut'),...[v0,v1-l].map(y=>roundBox([u1-l,y,456],[u1,y+l,900],8,2)),...[1,2,3,4,5].map(k=>cylinder([u1-l/2,v0+l+k*(v1-v0-2*l)/6,458],[u1-l/2,v0+l+k*(v1-v0-2*l)/6,830],7,10)));to(Q.wood(NUT,Q.Y,'walnut'),roundBox([u1-32,v0+20,815],[u1-4,v1-20,892],10,3))})
   ,Q.piece({at:[u1+76,m,560],turn:90},to=>{const b={color:'#b5574a',mat:'cloth'};to(b,Q.puff([-135,-68,0],[135,62,330],46,8,5,2));to({color:'#4a6680',mat:'cloth'},Q.puff([-105,-98,26],[105,-52,170],24,7,6,2));to({color:'#33424f',mat:'cloth'},tube([[-70,60,20],[-74,96,120],[-70,104,330],[-60,72,352],[-52,50,318]],9,8),tube([[70,60,20],[74,96,120],[70,104,330],[60,72,352],[52,50,318]],9,8),tube([[-30,30,326],[-26,26,362],[26,26,362],[30,30,326]],6,8));to(Q.M.brass,tube([[-98,-76,186],[0,-82,190],[98,-76,186]],2.4,6),tube([[-120,-30,322],[0,-40,338],[120,-30,322]],2.4,6),roundBox([90,-92,170],[98,-86,188],2,1))}))}
 // the bookshelf; the front of its third shelf stays free, things get lost there
 {const [u0,u1]=SHELF.x,[v0,v1]=SHELF.y,w=u1-u0;Q.piece({hide:N},to=>{const f={color:'#f0eadd',mat:'gloss',rough:.42},t=22;to(f,roundBox([u0,v0,0],[u0+t,v1-2,1900],3,1),roundBox([u1-t,v0,0],[u1,v1-2,1900],3,1),roundBox([u0,v0,1880],[u1,v1-2,1900],4,2),box([u0+t,v0+14,0],[u1-t,v1-14,70]),...[70,400,720,1060,1390].map(z=>roundBox([u0+t,v0+2,z],[u1-t,v1-14,z+20],3,1)));to({color:'#dfe0d2',mat:'paint'},box([u0+t,v1-14,60],[u1-t,v1-2,1885]))
   Q.books(to,u0+40,v0+70,420,470,{seed:5,h:250});Q.books(to,u0+330,v0+112,740,480,{seed:12,h:210,d:130});Q.books(to,u0+36,v0+60,1080,420,{seed:21,h:255});Q.books(to,u0+400,v0+60,1410,440,{seed:33,h:250})
   for(const [x,c] of [[u0+40,'#c39a63'],[u0+450,'#8ba3a0']]){to({color:c,mat:'wicker'},roundBox([x,v0+18,90],[x+380,v1-30,330],18,3));to({color:Q.shade(c,-.18),mat:'wicker'},ring([x+190,v0+17,270],24,5,[0,1,0],22),roundBox([x-3,v0+14,312],[x+383,v1-28,336],8,2))}
   for(const [k,c] of ['#d8a94e','#b5574a','#4a6680','#7f9a78'].entries())to({color:c,mat:'gloss'},roundBox([u0+590+k%2*76-(k>1?34:0),v0+70,420+(k>1?70:0)],[u0+656+k%2*76-(k>1?34:0),v0+136,486+(k>1?70:0)],6,2))
   to({color:'#6d8f98',mat:'gloss'},moved(cushion([0,0,0],[92,92,92],1,1,28),move(u0+640,v0+140,1202)));to({color:'#8aa36f',mat:'gloss'},...[[.5,.7,.5,.5],[-.35,.8,.45,.4],[.1,.86,-.45,.42]].map(([a,b,c,q])=>cushion([u0+640+a*70,v0+140-b*62,1202+c*70],[92*q,34,92*q*.8],1,1,14)));to(Q.M.brass,ring([u0+640,v0+140,1202],99,3,[1,0,0],44),Q.lathe(u0+640,v0+140,[[0,1080],[52,1080],[52,1085],[12,1096],[8,1106],[0,1106]],28))
   to({color:'#e9b9a0',mat:'ceramic'},Q.lathe(u0+150,v0+130,[[0,1410],[46,1410],[66,1450],[58,1510],[26,1548],[24,1572],[31,1582],[24,1580],[0,1540]],32))})
  Q.plant({at:[u0+700,v0+140,1900],h:300,r:70,potH:112,kind:'trailing',color:'#d8a94e',potMat:'ceramic',seed:4,hide:N})}
 // lamp and plant
 L.slimLamp({at:[LAMP[0],LAMP[1],0],h:1690,r:LAMP[2]-2,rs:188});Q.plant({at:[POT[0],POT[1],0],h:1250,kind:'fig',r:POT[2]-6,potH:285,color:'#e2d6be',potMat:'ceramic',seed:5})
 // on the walls: family pictures over the couch, a child's drawings, a clock, hooks with coats by the door
 for(const [y,z,w,h,art,f] of [[1330,1500,430,540,'hills','#7a5233'],[1800,1610,270,320,'photo','brass'],[1800,1270,270,230,'photo','brass'],[2240,1480,380,480,'abstract','#7a5233']])Q.picture({at:[0,y,z],turn:90,w,h,art,frame:f,hide:We})
 Q.clock({at:[1390,RY,1960],r:112,color:'#4a6680',time:[4,40],hide:N});Q.picture({at:[RX,560,1500],turn:-90,w:420,h:520,art:'leaf',frame:'#7a5233',hide:Ea});Q.picture({at:[3100,0,1450],turn:180,w:420,h:520,art:'hills',hide:S})
 Q.piece({at:[230,RY,1620],hide:N,cast:false},to=>{to(Q.wood(OAK,Q.X),roundBox([-190,-18,-40],[190,0,40],6,2));to(Q.M.brass,...[-130,0,130].map(x=>tube([[x,-14,0],[x,-52,-4],[x,-64,22]],5,8)));to({color:'#d8a94e',mat:'cloth'},Q.puff([-196,-92,-620],[-66,-20,-6],26,8,3,5));to({color:'#4a6680',mat:'denim'},Q.puff([-54,-84,-520],[62,-20,-6],24,7,4,5));to({color:'#b5574a',mat:'knit'},Q.sheet(8,18,(u,v)=>[112+36*u+4*Math.sin(v*9),-50-14*Math.sin(u*3),-6-560*v]))})
 Q.socket({at:[2700+260,RY,300],hide:N});Q.socket({at:[RX,2690,300],turn:-90,hide:Ea})
 // its place to wait: a mat with a charging edge
 see_(roundBox([DOCK[0]-150,DOCK[1]-150,0],[DOCK[0]+150,DOCK[1]+150,2.4],1,1),{color:'#3f4e49',mat:'rubber',cast:false});see_(merge([box([DOCK[0]-138,DOCK[1]-138,2],[DOCK[0]+138,DOCK[1]-134,2.8]),box([DOCK[0]-138,DOCK[1]+134,2],[DOCK[0]+138,DOCK[1]+138,2.8]),box([DOCK[0]-138,DOCK[1]-134,2],[DOCK[0]-134,DOCK[1]+134,2.8]),box([DOCK[0]+134,DOCK[1]-134,2],[DOCK[0]+138,DOCK[1]+134,2.8])]),{color:'#8fae9e',mat:'rubber',cast:false})
 // the things that get lost
 const kit=(name,list)=>{thing[name]=list.map(([g,o])=>see_(g,o))},key=(a,l,x)=>moved(merge([ring([x+9,0,2.2],8.6,2.3,[0,0,1],24),roundBox([x+17,-3.4,1],[x+18+l,3.4,3.4],.8,1),box([x+17,-.7,3.3],[x+16+l,.7,3.9]),...[[6,9,7],[11,14,5.4],[15,18,6.4]].map(([u,v,d])=>box([x+l-u+16,-d,1.2],[x+l-u+19,0,3.2]))]),turnZ(a))
 kit('Keys',[[merge([ring([-22,0,3],12,1.2,[0,0,1],32),key(12,24,-14)]),{color:'#c3c8ca',mat:'steel'}],[moved(key(-16,20,-14),move(0,-3,2.6)),{color:'#c9a259',mat:'brass'}],[merge([roundBox([-44,-9,0],[-31,16,8],3,3)]),{color:'#c8372d',mat:'leather'}],[merge([ring([-31,2,4],4,1),ring([-37.5,3.5,8],3.6,.6)]),{color:'#d9b24a',mat:'brass'}]])
 kit('Earring',[[merge([ring([0,0,1.2],6.6,1.2,[0,0,1],36),cylinder([-6.6,0,1.2],[-7.6,0,3.4],.5,8)]),{color:'#e2b13c',mat:'brass',emit:.12}],[cushion([7.5,0,2.6],[2.9,2.9,2.6],1,1,14),{color:'#3bb7a4',mat:'glass',emit:.2}]])
 kit('Pill',[[merge([cushion([0,0,2.5],[5,5,2.5],1,.7,18)]),{color:'#fbfbf8',mat:'plaster',emit:.1}]])
 kit('Earbud',[[merge([cushion([-6,0,8],[8.5,8,7.5],1,1,18),tube([[-2,0,7],[14,0,4]],3.3,14)]),{color:'#f7f7f5',mat:'porcelain'}],[cushion([-13.5,0,9],[3.6,4.6,4.6],1,1,12),{color:'#3a3d40',mat:'rubber'}],[merge([ring([-6,7.6,9],2,.5,[0,1,0],14),cylinder([14,0,4],[14.6,0,3.9],2.6,12)]),{color:'#b9bdbf',mat:'steel'}]])
 thing['TV remote']=L.remote({l:164,w:42,h:17})
 kit('a bottle cap',[[merge([cylinder([0,0,0],[0,0,6.5],12.8,28),...Array.from({length:21},(_,k)=>{const a=k*2*Math.PI/21;return cushion([Math.cos(a)*12.9,Math.sin(a)*12.9,2.4],[1.5,1.5,2.4],1,1,6)})]),{color:'#cf4a2c',mat:'metal'}],[ring([0,0,6.5],8.6,.5,[0,0,1],28),{color:'#f1e6d2',mat:'gloss'}]])
 {const p=[],i=[];for(let k=0;k<=16;k++){const t=k/16,x=-30+60*t,w=(19+2.2*Math.sin(k*2.6))*Math.sin(Math.PI*t)**.8,z=1+5*Math.sin(t*3);p.push(x,-w,z+4*Math.abs(w)/19,x,0,z,x,w,z+3*Math.abs(w)/19);if(k<16){const e=3*k;i.push(e,e+3,e+1,e+1,e+3,e+4,e+1,e+4,e+2,e+2,e+4,e+5)}}kit('a dry leaf',[[{p,i},{color:'#9a5f2c',mat:'leaf'}],[tube([[-44,3,2],[-30,0,1.5],[0,0,6],[28,0,2]],.8,6),{color:'#6d4220',mat:'rawwood'}]])}
 kit('a coin',[[merge([cylinder([0,0,0],[0,0,1.6],11.5,32),ring([0,0,1.5],10.9,.5,[0,0,1],32),cushion([0,0,1.6],[5,6,.5],1,1,10)]),{color:'#c08a4f',mat:'brass'}]])
 kit('a button',[[merge([cylinder([0,0,0],[0,0,1.7],8.2,26),ring([0,0,1.9],7.4,1.1,[0,0,1],28)]),{color:'#3f5f9a',mat:'gloss'}],[merge([[-1,-1],[1,-1],[1,1],[-1,1]].map(([u,v])=>cylinder([u*2,v*2,1.6],[u*2,v*2,1.9],.9,8))),{color:'#22304d',mat:'flat',cast:false}]])
 kit('a hair tie',[[ring([0,0,2],19,2,[0,0,1],40),{color:'#7a4fa0',mat:'knit'}],[cylinder([18.6,-3,2],[18.6,3,2],2.5,10),{color:'#c9a259',mat:'brass'}]])
 thing.lamp=[see_(cushion([0,0,0],[5,5,3.5],1,1,8),{color:'#2f3d38',mat:'gloss',cast:false})]
 L.join(first,thing);shown_.push(...scene.objects.slice(first))
 scene.centre=[RX/2,RY/2,300];scene.radius=2900;scene.sky='#e4e0d3';scene.sun=P3.norm([-.34,-.62,1.15]);scene.lamps.push({p:[LAMP[0]+30,LAMP[1]-30,1500],color:'#ffd8a0',power:.7,reach:1700})
}
// ---- drawn on top of the engine's picture: the map of the floor, the see-through furniture and the picture from the robot's own camera.
// All of it goes through hooks the engine already has (app.overlay runs right after the room was drawn, with its shader still in use).
const extra={prog:null,at:{},floor:null,tex:null,data:new Uint8Array(NC*4),fu:{}}
const PER=(fov,asp,n,f)=>{const t=1/Math.tan(fov*D/2);return [t/asp,0,0,0,0,t,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0]}
const EYEM=(e,t)=>{const f=P3.norm(P3.sub(t,e)),s=P3.norm(P3.cross(f,[0,0,1])),u=P3.cross(s,f);return [s[0],u[0],-f[0],0,s[1],u[1],-f[1],0,s[2],u[2],-f[2],0,-P3.dot(s,e),-P3.dot(u,e),P3.dot(f,e),1]}
const viewEye=()=>{const a=view.az*D,e=clamp(view.el,2,88)*D;return P3.add(view.at,P3.mulS([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)],view.dist))}
function setupExtra(){
 extra.prog=gl.getParameter(gl.CURRENT_PROGRAM);for(const n of ['model','unit','color','smoothed','grain','quilt','byuv','mA','mB','emit','glow','best','viewproj','eyepos'])extra.at[n]=gl.getUniformLocation(extra.prog,n)
 const p=gl.createProgram();for(const [t,src] of [[gl.VERTEX_SHADER,'layout(location=0) in vec3 v;uniform mat4 vp;out vec2 q;void main(){q=v.xy;gl_Position=vp*vec4(v,1.);}'],[gl.FRAGMENT_SHADER,`precision highp float;in vec2 q;uniform sampler2D map;uniform float fade;out vec4 o;
 void main(){vec4 m=texture(map,q/vec2(${RX}.,${RY}.));if(m.a<.35)discard;
  float s=smoothstep(.12,.72,m.r),line=1.-smoothstep(.6,1.8,abs(m.r-.5)/max(fwidth(m.r),1e-4)),fl=m.g*fade;
  vec3 mint=vec3(.05,.64,.43);float a=.50*s;vec3 c=mint;
  c=mix(c,vec3(.02,.38,.28),line*.8);a=max(a,line*.75*step(.02,m.r));
  c=mix(c,vec3(.80,1.,.62),fl*.85);a=max(a,fl*.6);
  vec2 g=fract(q/62.)-.5;float r=.40*m.b,dotty=(1.-smoothstep(r-.05,r+.05,length(g)))*smoothstep(.2,.3,m.b);
  c=mix(c,vec3(.42,.20,.72),dotty);a=max(a,dotty*.72);
  o=vec4(c,a*smoothstep(.35,.7,m.a));}`]]){const s=gl.createShader(t);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(p,s)}
 gl.linkProgram(p);extra.floor=p;for(const n of ['vp','map','fade'])extra.fu[n]=gl.getUniformLocation(p,n)
 extra.tex=gl.createTexture();gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,extra.tex);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,NX,NY,0,gl.RGBA,gl.UNSIGNED_BYTE,null)
 for(const [k,v] of [[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]])gl.texParameteri(gl.TEXTURE_2D,k,v)
 gl.activeTexture(gl.TEXTURE0)
 const e=.9,z=RUG.h+1.1,a=[0,RX,0,RY],b=[...RUG.x,...RUG.y],quad=([x0,x1,y0,y1],h)=>[x0,y0,h,x1,y0,h,x1,y1,h,x0,y0,h,x1,y1,h,x0,y1,h]
 extra.vao=gl.createVertexArray();gl.bindVertexArray(extra.vao);gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([...quad(a,e),...quad(b,z)]),gl.STATIC_DRAW);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.FLOAT,false,0,0);gl.bindVertexArray(null)
}
function paintMap(){
 const d=extra.data,P=chart_.prior;let top=1e-9;for(let c=0;c<NC;c++)if(P[c]>top)top=P[c]
 for(let c=0;c<NC;c++){const m=missed(c);d[4*c]=255*(1-m);d[4*c+1]=255*Math.min(1,chart_.flash[c]*1.1);d[4*c+2]=state.busy||state.result!==null?m>.5?255*Math.min(1,P[c]/top)*(m-.5)*2:0:255*P[c]/top;d[4*c+3]=isFloor[c]?255:0}
 gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,extra.tex);gl.texSubImage2D(gl.TEXTURE_2D,0,0,0,NX,NY,gl.RGBA,gl.UNSIGNED_BYTE,d);gl.activeTexture(gl.TEXTURE0);chart_.changed=false
}
function drawOne(o){
 const u=extra.at,m=o.mesh;gl.uniformMatrix4fv(u.model,false,o.model);gl.uniform1f(u.unit,m.unit);gl.uniform3fv(u.color,o.rgb);gl.uniform1f(u.smoothed,m.smooth?1:0);gl.uniform3fv(u.grain,o.grain);gl.uniform1f(u.quilt,o.quilt);gl.uniform1f(u.byuv,o.byuv?1:0);const f=o.surface||m.surface;gl.uniform4fv(u.mA,f[0]);gl.uniform4f(u.mB,f[1][0],f[1][1],scene.radius*4*.9,0);gl.uniform1f(u.emit,o.emit);gl.uniform1f(u.glow,0)
 gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.count,m.type,0)
}
const pip={x:0,y:0,w:0,h:0,vp:null,on:true}
function layers(){
 if(!extra.prog)setupExtra();if(chart_.changed)paintMap()
 const W_=stage.clientWidth,H_=stage.clientHeight,d=canvas.width/W_
 // the map of the floor
 gl.useProgram(extra.floor);gl.uniformMatrix4fv(extra.fu.vp,false,mul(PER(view.fov,W_/H_,Math.max(20,view.dist/40),view.dist*4+8000),EYEM(viewEye(),view.at)));gl.uniform1i(extra.fu.map,1);gl.uniform1f(extra.fu.fade,Math.exp(-chart_.age/.55))
 gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);gl.depthMask(false);gl.bindVertexArray(extra.vao);gl.drawArrays(gl.TRIANGLES,0,12)
 // see-through furniture: first its depth only, so that just its nearest surface is blended over the room
 gl.useProgram(extra.prog);gl.uniform1i(extra.at.best,0) // the engine's soft darkness belongs to its own picture: not for these two
 if(ghostly<.985){
  const g=shown_.filter(o=>o.ghost);gl.depthMask(true);gl.colorMask(false,false,false,false);g.forEach(drawOne);gl.colorMask(true,true,true,true)
  gl.depthFunc(gl.LEQUAL);gl.blendFunc(gl.CONSTANT_ALPHA,gl.ONE_MINUS_CONSTANT_ALPHA);gl.blendColor(0,0,0,ghostly);g.forEach(drawOne);gl.depthFunc(gl.LESS)
 }
 gl.disable(gl.BLEND);gl.depthMask(true)
 // the picture from the camera on the robot. Its own feet are left out.
 pip.w=Math.round(clamp(W_*.29,136,330));pip.h=Math.round(pip.w*Math.tan(FOVV/2*D)/Math.tan(FOV/2*D));pip.x=W_-pip.w-10;pip.y=10
 if(pip.on){
  const o=lens(),t=[o.p[0]+o.M[0]*100,o.p[1]+o.M[1]*100,o.p[2]+o.M[2]*100];pip.vp=mul(PER(FOVV,pip.w/pip.h,14,9000),EYEM(o.p,t))
  const box_=[pip.x*d,canvas.height-(pip.y+pip.h)*d,pip.w*d,pip.h*d].map(Math.round);gl.viewport(...box_);gl.scissor(...box_);gl.enable(gl.SCISSOR_TEST);gl.clearColor(.86,.85,.82,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
  gl.uniformMatrix4fv(extra.at.viewproj,false,pip.vp);gl.uniform3fv(extra.at.eyepos,o.p)
  for(const s of shown_)if(s.visible&&s!==thing.lamp[0])drawOne(s)
  gl.disable(gl.SCISSOR_TEST);gl.viewport(0,0,canvas.width,canvas.height)
 }
 gl.bindVertexArray(null)
}
const inPip=p=>{const m=pip.vp,w=m[3]*p[0]+m[7]*p[1]+m[11]*p[2]+m[15];if(w<20)return null;const x=(m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12])/w,y=(m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13])/w;return Math.abs(x)<1&&Math.abs(y)<1?[pip.x+(x+1)/2*pip.w,pip.y+(1-y)/2*pip.h,w]:null}
function tag(fg,x,y,text,back='#10261ce8',ink='#eef5f2'){const w=fg.measureText(text).width+14,W_=stage.clientWidth;x=clamp(x-w/2,4,W_-w-4);y=clamp(y,14,stage.clientHeight-14);fg.fillStyle=back;fg.beginPath();fg.roundRect(x,y-11,w,22,5);fg.fill();fg.fillStyle=ink;fg.fillText(text,x+7,y+1)}
const girth=(p,sz)=>{const s=P3.project([p[0],p[1],p[2]]);return s?Math.max(9,sz*.62*stage.clientHeight/2/Math.tan(view.fov*D/2)/s[2]):9}
const clearOfPip=(x,y)=>x>-20&&y>-20&&x<stage.clientWidth+20&&y<stage.clientHeight+20&&!(pip.on&&x>pip.x-6&&y<pip.y+pip.h+6)
app.overlay=fg=>{
 layers();const now=performance.now()/1000,pr=P3.project
 fg.font='600 12px system-ui';fg.textBaseline='middle';fg.lineJoin='round'
 const line=(pts,dash,col,w)=>{fg.strokeStyle=col;fg.lineWidth=w;fg.setLineDash(dash);fg.beginPath();let on=false;for(const p of pts){const s=pr([p[0],p[1],bot.ground(p[0],p[1])+2]);if(!s||!clearOfPip(s[0],s[1])){on=false;continue}on?fg.lineTo(s[0],s[1]):fg.moveTo(s[0],s[1]);on=true}fg.stroke();fg.setLineDash([])}
 if(state.route.length>1)line(state.route,[],'#10261c90',2)
 if(state.plan&&state.busy)line([[sim.pose[0],sim.pose[1]],...state.plan.slice(1)],[5,5],'#ffffffd0',2)
 for(const s of state.shots){const p=pr([s[0],s[1],s[2]+2]);if(!p||!clearOfPip(p[0],p[1]))continue;fg.fillStyle='#ffffff';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.arc(p[0],p[1],3.4,0,7);fg.fill();fg.stroke()}
 if(state.memory&&lost.memory){const m=lost.memory.p,p=pr([m[0],m[1],4]);if(p&&clearOfPip(p[0],p[1])){fg.strokeStyle='#5a34a8';fg.lineWidth=2.5;fg.setLineDash([4,3]);fg.beginPath();const R=girth([...m,0],item().size[0])+5;fg.arc(p[0],p[1],R,0,7);fg.stroke();fg.setLineDash([]);tag(fg,p[0],p[1]+R+38,'It last saw '+item().a+' here, '+lost.memory.ago+' ago','#5a34a8f0')}}
 const found=state.result==='brought'||lost.where!=='floor'||state.stage>=3&&state.busy
 if(state.show&&!found){const p=pr([lost.p[0],lost.p[1],lost.p[2]+4]);if(p&&clearOfPip(p[0],p[1])){const k=now%1.6/1.6,R=girth(lost.p,item().size[0]);fg.strokeStyle='#d0501f';fg.lineWidth=2.5;fg.beginPath();fg.arc(p[0],p[1],R,0,7);fg.stroke();fg.globalAlpha=1-k;fg.beginPath();fg.arc(p[0],p[1],R+k*20,0,7);fg.stroke();fg.globalAlpha=1;tag(fg,p[0],p[1]-R-18,state.result==='beside'?lost.name:cap(item().a)+(W_()<560?'':state.busy||!state.result?' (the robot does not know)':' was here'),'#b03f14f0','#fff')}}
 if(found&&state.busy&&(lost.where==='floor'||lost.where==='claw')){const m=thing[lost.name][0].model,p=pr([m[12],m[13],m[14]+4]);if(p&&clearOfPip(p[0],p[1])){fg.strokeStyle='#0c7a4a';fg.lineWidth=2.5;fg.beginPath();const R=girth([m[12],m[13],m[14]],item().size[0])+2;fg.arc(p[0],p[1],R,0,7);fg.stroke();tag(fg,p[0],p[1]-R-16,cap(item().a),'#0c7a4af0','#fff')}}
 state.notice=state.notice.filter(n=>state.suspects.includes(n.t)||state.time-n.at<3.2||n.ok&&state.busy)
 if(pip.on){
  fg.save();fg.beginPath();fg.rect(pip.x,pip.y,pip.w,pip.h);fg.clip()
  const e=chart_.age;if(state.busy&&e<.18){fg.fillStyle='#ffffff30';fg.fillRect(pip.x,pip.y,pip.w,pip.h)}
  for(const n of state.notice){const q=n.t.p,s=(n.t===lost?item().size[0]:DECOYS[n.t.name][0]),p=n.t===lost&&lost.where!=='floor'?null:inPip([q[0],q[1],q[2]+3]);if(!p||blocked(lens().p,[q[0],q[1],q[2]+6]))continue
   const r=clamp(pip.w/2/Math.tan(FOV/2*D)*s*.62/p[2],7,pip.w*.3),col=n.ok?'#3fe09a':n.text==='?'?'#ffd34d':'#ff8a5c';fg.strokeStyle=col;fg.lineWidth=2;fg.strokeRect(p[0]-r,p[1]-r*.75,2*r,1.5*r);fg.font='700 11px system-ui';fg.fillStyle='#10261cd0';const w=fg.measureText(n.text).width+8;fg.fillRect(p[0]-w/2,p[1]-r*.75-17,w,15);fg.fillStyle=col;fg.fillText(n.text,p[0]-w/2+4,p[1]-r*.75-9)}
  fg.restore();fg.strokeStyle='#10261c';fg.lineWidth=2;fg.strokeRect(pip.x,pip.y,pip.w,pip.h);fg.font='600 11px system-ui';fg.fillStyle='#10261cd8';const t=pip.w>200?'What its camera sees':'Its camera',w=fg.measureText(t).width+12;fg.fillRect(pip.x,pip.y+pip.h-18,w,18);fg.fillStyle='#eef5f2';fg.fillText(t,pip.x+6,pip.y+pip.h-8);fg.font='600 12px system-ui'
 }
 for(const n of state.notice){if(n.ok||n.t===lost&&lost.where!=='floor')continue;const p=pr([n.t.p[0],n.t.p[1],n.t.p[2]+10]);if(p&&clearOfPip(p[0],p[1])){fg.strokeStyle=n.text==='?'?'#8a6200':'#b03f14';fg.lineWidth=2;const R=girth(n.t.p,n.t===lost?item().size[0]:DECOYS[n.t.name][0]);fg.strokeRect(p[0]-R,p[1]-R*.75,2*R,1.5*R);tag(fg,p[0],p[1]+R*.75+15,n.text==='?'?'Is that it?':cap(n.text),n.text==='?'?'#ffd34df0':'#fff0e8f0','#3a2600')}}
 if(state.signal){                                         // light and beep
  const b=at(P3.robotBase(),[62,0,72]),p=pr(b);if(p){const ok=state.signal==='ok',col=ok?'#12a566':'#d98a1c';for(let k=0;k<3;k++){const u=(now*.8+k/3)%1;fg.globalAlpha=1-u;fg.strokeStyle=col;fg.lineWidth=2.5;fg.beginPath();fg.arc(p[0],p[1],8+u*30,-2.4,-.75);fg.stroke()}fg.globalAlpha=1
   const x=p[0]+34,y=p[1]-34;fg.fillStyle='#ffffffee';fg.beginPath();fg.arc(x,y,14,0,7);fg.fill();fg.fillStyle=col;fg.beginPath();fg.moveTo(x-8,y-3);fg.lineTo(x-4,y-3);fg.lineTo(x+1,y-7);fg.lineTo(x+1,y+7);fg.lineTo(x-4,y+3);fg.lineTo(x-8,y+3);fg.fill();fg.strokeStyle=col;fg.lineWidth=2;for(const r of [5,9]){fg.beginPath();fg.arc(x+1,y,r,-.8,.8);fg.stroke()}}
 }
}
const W_=()=>stage.clientWidth
/** Put every loose thing where it is now. */
function dress(dt){
 for(const n in ITEMS)for(const o of thing[n])o.visible=n===lost.name
 const m=lost.where==='claw'?holdModel():lost.where==='tray'?mul(P3.robotBase(),holding.tray):lostModel();for(const o of thing[lost.name])o.model=m
 for(const j of junk){const k=mul(move(...j.p),turnZ(j.yaw));for(const o of thing[j.name])o.model=k}
 const l=thing.lamp[0],on=state.signal&&performance.now()%900<560;l.model=mul(P3.robotBase(),move(62,0,66));l.emit=on?2.2:0;const c=state.signal==='none'?'#e79a2b':state.signal?'#27c37c':'#2f3d38';if(l.color!==c)l.paint(c)
 const to=state.xray?.3:1;ghostly+=(to-ghostly)*(1-Math.exp(-dt/.25));if(to===1&&ghostly>.98)ghostly=1
}

// ---- the page
const VIEWS={Room:{az:-90,el:46,dist:7350,at:[2330,1760,60]},'Low, from the door side':{az:-58,el:18,dist:4700,at:[1950,1650,270]},'Under the couch':{az:-28,el:11,dist:2700,at:[560,1750,80]},'The lost thing':null,'From above':{az:-90,el:88,dist:7400,at:[RX/2,RY/2,0]}}
const sight={follow:false,shown:0}
function marks(){
 const press=(id,v)=>{const e=$(id);if(e)e.setAttribute('aria-pressed',!!v)}
 $('#pause').textContent=app.paused?'Play':'Pause';press('#follow',sight.follow);press('#labels',scene.showLabels);press('#memory',state.memory);press('#xray',state.xray);press('#show',state.show)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#items button').forEach(b=>b.setAttribute('aria-pressed',b.textContent===lost.name))
}
function showRuns(){
 const e=$('#runs');if(!e||!live)return
 e.innerHTML=state.runs.length?state.runs.slice(-5).map(r=>'<li class="'+(r.found?'ok':'')+'">'+(r.memory?'With':'Without')+' its memory: '+(r.found?'found in '+clock(r.found)+' with '+r.looks+' look'+(r.looks===1?'':'s'):'not found in '+clock(r.time))+'</li>').join(''):'<li>No search of this hiding place yet.</li>'
}
const fresh=()=>{state.route=[];state.shots=[];state.notice=[];state.signal=null;state.used=false;state.time=state.dist=state.looks=state.glances=state.alarms=0;clearChart();believe();showRuns();phase(-1);state.what='Waiting'}
const idle=t=>{if(!state.busy&&!app.job)return false;say('It is '+(state.busy?'searching':'still moving')+'. Press Stop first, then '+t+'.');return true}
function rehide(){
 hide();if(!state.busy){if(lost.where!=='floor')lost.where='floor'}fresh();state.result=null
 say(cap(item().a)+' '+(lost.name==='Keys'?'are':'is')+' hidden again, and other small things lie about. The robot has not been told where. Press Find it.')
}
/** What a line of sight meets first: the floor, or the top of something (then the thing lies there, off the floor). */
function pickPlace(r){
 let best=1e9,name=null
 for(const s of solids){
  if(s.name==='wall'||s.name==='person'||s.name==='skirting board'||s.name==='door'||s.name==='curtain'||(state.xray&&!/bookshelf|plant/.test(s.name)))continue
  let a=0,b=1e9;for(let k=0;k<3;k++){const u=(s.lo[k]-r.from[k])/r.dir[k],v=(s.hi[k]-r.from[k])/r.dir[k];a=Math.max(a,Math.min(u,v));b=Math.min(b,Math.max(u,v))}if(a<b&&a<best){best=a;name=s.name}
 }
 const t=-r.from[2]/r.dir[2];if(r.dir[2]<0&&t<best){let p=[0,1].map(k=>r.from[k]+r.dir[k]*t);if(within(p[0],p[1],RUG))p=[0,1].map(k=>r.from[k]+r.dir[k]*(RUG.h-r.from[2])/r.dir[2]);return {p}}
 return name?{p:[0,1,2].map(k=>r.from[k]+r.dir[k]*best),off:name}:null
}
function hideAt(h){
 if(idle('hide it somewhere else'))return
 lost.yaw=rnd()*360
 if(h.off){setLost([h.p[0],h.p[1],h.p[2]],{text:'on the '+h.off});remember(false)}
 else{
  let q=null;for(let r=0;r<120&&!q;r+=6)for(let a=0;a<360;a+=30){const x=h.p[0]+r*Math.cos(a*D),y=h.p[1]+r*Math.sin(a*D);if(lies(x,y,half())){q=[x,y];break}}
  if(!q){say('There is no room for it there. Click a free spot on the floor.');return}
  setLost(q);remember(true)
 }
 fresh();state.result=null;say('You hid '+item().a+' '+whereText()+'. The robot was not told. Press Find it.')
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{sight.follow=false;const v=VIEWS[n]||{az:lost.p[0]<1200?-35:lost.p[0]>3300?-140:-90,el:24,dist:900,at:[lost.p[0],lost.p[1],20]};Object.assign(view,v,{at:v.at.slice()});if(!VIEWS[n]&&!lost.off)state.xray=true;marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#items',Object.keys(ITEMS),n=>{if(idle('choose something else'))return;lost.name=n;rehide();marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{sight.follow=!sight.follow;if(sight.follow){view.dist=Math.min(view.dist,2100);view.el=Math.max(view.el,24)}marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#xray').onclick=()=>{state.xray=!state.xray;marks()};$('#show').onclick=()=>{state.show=!state.show;marks()}
 $('#go').onclick=()=>{if(state.busy)return;app.paused=false;state.xray=true;marks();P3.run(job)}
 $('#stop').onclick=()=>{if(app.job||state.busy){app.paused=false;marks();P3.run(halt)}}
 $('#hide').onclick=()=>{if(!idle('hide it again'))rehide()}
 $('#memory').onclick=()=>{if(idle('switch its memory on or off'))return;state.memory=!state.memory;if(state.result)state.signal=null;clearChart();believe();state.route=[];state.shots=[];marks()
  say(state.memory?'You ask: where did you last see '+item().a+'? It answers: '+ZONES[lost.memory.zone]+', '+lost.memory.ago+' ago. Press Find it and it looks there first.':'It searches without any memory of its rounds.')}
 let down=null
 stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY,performance.now()]})
 stage.addEventListener('pointerup',e=>{
  const d=down;down=null;if(!d||hyp(e.clientX-d[0],e.clientY-d[1])>5||performance.now()-d[2]>500)return
  const b=stage.getBoundingClientRect(),x=e.clientX-b.left,y=e.clientY-b.top;if(!clearOfPip(x,y))return;const h=pickPlace(P3.ray(x,y));if(h)hideAt(h)
 })
 scene.labels=[{p:[COUCH.x[1],1250,COUCH.gap],text:'12 cm: it can walk in',dx:-40,dy:74},{p:[TV.x[0],1500,TV.gap],text:'6 cm: it can only look',dx:-250,dy:64},{p:[CHAIR.x[1],CHAIR.y[0]+60,CHAIR.gap],text:'9 cm: it can only look',dx:22,dy:34},{p:[...DOCK.slice(0,2),2],text:'Its place to wait',dy:40,dx:-150},{p:[(DOOR[0]+DOOR[1])/2,RY,900],text:'Closed door',dy:-20,dx:-50},{p:()=>at(P3.robotBase(),EYE),text:'Camera, 8 cm above the floor',dy:-58,dx:-150}]
 app.speed=2;marks();phase(-1);showRuns();say(cap(item().a)+' got lost somewhere in this room. The robot does not know where. Press Find it, or click a spot on the floor to hide '+(lost.name==='Keys'?'them':'it')+' there yourself.')
}
app.frame=dt=>{
 dress(dt)
 if(sight.follow){const k=1-Math.exp(-dt/.45),to=[sim.pose[0],sim.pose[1],50];view.at=view.at.map((v,i)=>v+(to[i]-v)*k)}
 if(performance.now()-sight.shown>160){sight.shown=performance.now();$('#go').disabled=state.busy
  P3.stats([['Floor seen well enough',Math.round(seenShare()*100)+' %'],['Looks taken',state.looks+(state.glances?' <small style="display:inline">+ '+state.glances+' while walking</small>':'')],['False alarms',state.alarms],['Time',clock(state.time)],['Walked',(state.dist/1000).toFixed(1)+' m'],['Now',state.what]])}
}
gridRoom();clearChart();furnish();do hide();while(lost.off);believe();P3.teleport(...DOCK);Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:10500})
if(live){state.xray=false;page();P3.start();const more=()=>{if(!surveySome(8))setTimeout(more,16)};setTimeout(more,300)}
return {state,lost,junk,item,hide,job,halt,report,audit,solids,spots,chart:chart_,setLost,remember,surveyAll,_:{free,isFloor,zone,nextLook,closeSpot,standings,pullPlan,firstOf,flood,seenShare,covered,begin,ITEMS,blocked,cellAt}}
})()
