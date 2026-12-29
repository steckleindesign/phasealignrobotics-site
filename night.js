'use strict'
// The night round: a small home at night, what can go wrong in it, what a 10 cm tall robot can sense of that, and the round it walks.
// Loaded after play3d.js. x east, y north, z up, mm. The kitchen's north wall is y=0 and the room lies south of it; the hall is west of the kitchen.
// The page and the "30 nights" tally use the same senses (rays against the room's boxes, a simple heat model, a simulated puddle)
// and the same rules, so a miss or a false alarm comes out of the model and is not written in.
const NIGHT=(()=>{
const {box,roundBox,tube,cylinder,ring,merge,view,scene,bot,app,TICK,wrap,mix}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,rgb:[0,0,0],mesh:{},...o,paint(){}})
const refresh=live?P3.refresh:()=>{}
const dice=seed=>()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const bell=r=>Math.sqrt(-2*Math.log(1-r()))*Math.cos(2*Math.PI*r())
const median=a=>{const s=[...a].sort((x,y)=>x-y);return s.length?s[s.length>>1]:NaN}
const mean=a=>a.reduce((s,v)=>s+v,0)/(a.length||1)

// ---- what is assumed about the sensors and the checks. None of these parts has been built or measured.
const HEAT={cols:32,rows:24,wide:110,tall:75,tilt:20,noise:.15,at:[78,0,70]}      // heat camera: pixels, field of view, tilted up, noise per pixel in K, where it sits on the robot
const EYE={at:[72,0,53],px:.0015}                                                  // ordinary camera: angle of one pixel, radians
const RULE={warm:.9,cold:1.2,wetCold:.7,step:5,knob:22,wait:10,fall:.2}            // K, K, K, mm, degrees, minutes, share

// ---- the home
const HX=-1500,PX=-100,KX=3800,YS=-2600,HIGH=2400,WT=100
const FRONT={y0:-2350,y1:-1550,h:2030},BACK={x0:3000,x1:3760,h:2030,g:[3110,3650,1000,1880]},GAP={y0:-2150,y1:-1300}
const WINDOW=[760,1390,1130,1950]
const SINK=[620,1520],WASH=[1520,2120],STOVE=[2120,2720],END=[2720,2900]
const CASE=-600,PLINTH=-530,TOP=900,HOOD={y:-480,z:1550}
const BURNERS=[[2275,-440,82],[2275,-185,62],[2565,-440,62],[2565,-185,82]]        // front left, back left, front right, back right: x, y, radius
const BURNER=['front left','back left','front right','back right']
const KNOBS=[2200,2330,2510,2640],KZ=828
const BOARD={x0:-1450,x1:-1110,y0:-1400,y1:-330,z:850},IRON=[-1280,-880]
const LAMP=[-480,-165,1035],DOCK=[-365,-2330,180]
const DOORS={
 front:{p:[-1505,FRONT.y0],a:90,s:-1,w:800,y:[0,40],z:[6,FRONT.h]},
 back:{p:[BACK.x1,2],a:180,s:1,w:760,y:[-42,0],z:[6,BACK.h]},
 fridge:{p:[12,-622],a:0,s:-1,w:594,y:[-44,0],z:[62,1790]}}
/** A point given in a door's own frame (along it, through it, height), with the door standing open by `open` mm at its latch edge. */
const doorTurn=(d,open)=>d.a+d.s*Math.asin(clamp(open/d.w,0,1))/D
const onDoor=(d,open,q)=>{const t=doorTurn(d,open)*D,c=Math.cos(t),s=Math.sin(t);return [d.p[0]+c*q[0]-s*q[1],d.p[1]+s*q[0]+c*q[1],q[2]]}

// the solid things, as boxes: they stop the robot, stop its view and stop the light
const solids=[]
const solid=(name,lo,hi)=>{solids.push({name,lo,hi})}
function build(){
 solid('floor',[HX-WT,YS-WT,-20],[KX+WT,WT,0]);solid('ceiling',[HX-WT,YS-WT,HIGH],[KX+WT,WT,HIGH+20])
 // north wall with the window and the back door, then the others
 solid('north wall',[HX-WT,0,0],[WINDOW[0],WT,HIGH]);solid('north wall',[WINDOW[0],0,0],[WINDOW[1],WT,WINDOW[2]]);solid('north wall',[WINDOW[0],0,WINDOW[3]],[WINDOW[1],WT,HIGH])
 solid('north wall',[WINDOW[1],0,0],[BACK.x0,WT,HIGH]);solid('north wall',[BACK.x0,0,BACK.h],[BACK.x1,WT,HIGH]);solid('north wall',[BACK.x1,0,0],[KX+WT,WT,HIGH])
 solid('west wall',[HX-WT,FRONT.y1,0],[HX,0,HIGH]);solid('west wall',[HX-WT,YS,0],[HX,FRONT.y0,HIGH]);solid('west wall',[HX-WT,FRONT.y0,FRONT.h],[HX,FRONT.y1,HIGH])
 solid('south wall',[HX-WT,YS-WT,0],[KX+WT,YS,HIGH]);solid('east wall',[KX,YS,0],[KX+WT,0,HIGH])
 solid('inner wall',[PX,GAP.y1,0],[0,0,HIGH]);solid('inner wall',[PX,YS,0],[0,GAP.y0,HIGH]);solid('inner wall',[PX,GAP.y0,2050],[0,GAP.y1,HIGH])
 // kitchen
 solid('fridge',[10,-618,50],[608,-10,1800]);solid('fridge foot',[20,-560,0],[600,-20,50])
 for(const [a,b,n] of [[...SINK,'sink cabinet'],[...WASH,'dishwasher'],[...END,'cabinet']]){solid(n,[a,CASE,100],[b,0,860]);solid('plinth',[a,PLINTH,0],[b,PLINTH+15,100]);solid('worktop',[a,CASE-20,860],[b,0,TOP])}
 solid('stove',[STOVE[0],CASE-10,60],[STOVE[1],0,TOP]);solid('stove foot',[STOVE[0]+20,PLINTH,0],[STOVE[1]-20,-20,60])
 solid('hood',[STOVE[0],HOOD.y,HOOD.z],[STOVE[1],0,HOOD.z+90]);solid('hood',[2310,-290,HOOD.z+90],[2530,0,HIGH])
 solid('wall cabinet',[WASH[0],-330,1450],[WASH[1]-4,0,2150]);solid('wall cabinet',[END[0]+4,-330,1450],[END[1],0,2150])
 solid('tap',[1075,-120,TOP],[1100,-60,1130])
 // hall
 solid('ironing board',[BOARD.x0,BOARD.y0,BOARD.z-25],[BOARD.x1,BOARD.y1,BOARD.z])
 for(const y of [-1150,-600])solid('board leg',[BOARD.x0+30,y-12,0],[BOARD.x1-20,y+12,BOARD.z-25])
 solid('console',[-960,-320,740],[-240,-10,765]);for(const [x,y] of [[-950,-310],[-280,-310],[-950,-45],[-280,-45]])solid('console leg',[x,y,0],[x+30,y+30,740])
 solid('charger',[-190,-2430,0],[-150,-2230,150])
}
build()
// a coarse copy as plain numbers for the rays
const flat=list=>{const a=new Float64Array(list.length*6);list.forEach((s,k)=>{for(let j=0;j<3;j++){a[k*6+j]=s.lo[j];a[k*6+3+j]=s.hi[j]}});return a}
const HOUSE=flat(solids)
const hitOut={t:0,k:-1}
/** Nearest box along a line of sight. Fills hitOut: distance and which box (-1 none). */
function cast(a,n,ox,oy,oz,dx,dy,dz,far=1e9){
 let best=far,which=-1;const ix=1/(dx||1e-12),iy=1/(dy||1e-12),iz=1/(dz||1e-12)
 for(let k=0;k<n;k++){
  const j=k*6;let t0=(a[j]-ox)*ix,t1=(a[j+3]-ox)*ix;if(t0>t1){const q=t0;t0=t1;t1=q}
  let u0=(a[j+1]-oy)*iy,u1=(a[j+4]-oy)*iy;if(u0>u1){const q=u0;u0=u1;u1=q}
  if(u0>t0)t0=u0;if(u1<t1)t1=u1;if(t0>t1)continue
  u0=(a[j+2]-oz)*iz;u1=(a[j+5]-oz)*iz;if(u0>u1){const q=u0;u0=u1;u1=q}
  if(u0>t0)t0=u0;if(u1<t1)t1=u1
  if(t0<=t1&&t0>1e-3&&t0<best){best=t0;which=k}
 }
 hitOut.t=best;hitOut.k=which;return which
}
/** The same against the three doors, which can stand ajar. Returns 'front', 'back', 'fridge' or null, and shortens hitOut. */
function castDoors(open,o,d){
 let found=null
 for(const name in DOORS){
  const e=DOORS[name],t=doorTurn(e,open[name])*D,c=Math.cos(t),s=Math.sin(t),x=o[0]-e.p[0],y=o[1]-e.p[1],b=[0,e.y[0],e.z[0],e.w,e.y[1],e.z[1]],keep=[hitOut.t,hitOut.k]
  if(cast(b,1,c*x+s*y,-s*x+c*y,o[2],c*d[0]+s*d[1],-s*d[0]+c*d[1],d[2],keep[0])<0){hitOut.t=keep[0];hitOut.k=keep[1]}else found=name
 }
 return found
}
const SHUT={front:0,back:0,fridge:0}
/** Can a be seen from b? */
function sees(N,b,a){
 const d=[a[0]-b[0],a[1]-b[1],a[2]-b[2]],l=Math.hypot(...d),u=d.map(v=>v/l)
 cast(N.walls,N.walls.length/6,...b,...u,l-4);return !castDoors(N.open,b,u)&&hitOut.k<0
}

// ---- water: a grid of depths on a floor that is not quite flat. It spreads once it stands deeper than about 2 mm, as water does on tiles.
const WG={n:52,c:20,x:550,y:-1030}
function makeWater(rnd){
 const n=WG.n,bed=new Float32Array(n*n),h=new Float32Array(n*n),sx=(rnd()-.5)*2.4,sy=(rnd()-.3)*2,w=[0,1,2,3].map(()=>[(rnd()-.5)*.018,(rnd()-.5)*.018,rnd()*7,.25+rnd()*.35])
 for(let j=0;j<n;j++)for(let i=0;i<n;i++){const x=i*WG.c,y=j*WG.c;bed[j*n+i]=sx*x/1000+sy*y/1000+w.reduce((s,q)=>s+q[3]*Math.sin(q[0]*x+q[1]*y+q[2]),0)}
 return {bed,h,ml:0,changed:true}
}
function spread(w,times=1){
 const n=WG.n,{bed,h}=w
 for(let r=0;r<times;r++)for(let q=0;q<n*n;q++){
  const k=r&1?n*n-1-q:q,a=h[k];if(a<=.02)continue
  const i=k%n,j=(k/n)|0
  for(let m=0;m<4;m++){
   const o=m===0?(i>0?k-1:-1):m===1?(i<n-1?k+1:-1):m===2?(j>0?k-n:-1):(j<n-2?k+n:-1);if(o<0)continue
   if(h[o]<=.02&&h[k]<2.2)continue
   const e=(bed[k]+h[k]-bed[o]-h[o])*.22;if(e>0){const g=Math.min(e,h[k]*.25);h[k]-=g;h[o]+=g}
  }
 }
 w.changed=true
}
/** Pour ml in at x, y over some minutes (evaporation is about 1.2 ml a minute from each square metre). */
function pour(w,x,y,ml,minutes=0){
 const n=WG.n,i=clamp(Math.round((x-WG.x)/WG.c),1,n-2),j=clamp(Math.round((y-WG.y)/WG.c),1,n-3),parts=Math.max(1,Math.ceil(ml/3)),dry=.0012*minutes/parts
 for(let p=0;p<parts;p++){for(let a=-1;a<2;a++)for(let b=-1;b<2;b++)w.h[(j+b)*n+i+a]+=ml/parts*2.5/9;if(dry)for(let k=0;k<n*n;k++)if(w.h[k]>0)w.h[k]=Math.max(0,w.h[k]-dry);spread(w,2)}
 w.ml+=ml
}
const depth=(w,x,y)=>{if(!w)return 0;const i=Math.round((x-WG.x)/WG.c),j=Math.round((y-WG.y)/WG.c);return i<0||j<0||i>=WG.n||j>=WG.n?0:w.h[j*WG.n+i]}
/** Would a moisture pad put down here get wet? The pad is about 18 mm across. */
const wetAt=(w,x,y)=>!!w&&[[0,0],[7,0],[-7,0],[0,7],[0,-7]].some(([a,b])=>depth(w,x+a,y+b)>.25)
const outside=w=>{let s=0;if(w)for(let j=0;j<WG.n;j++)if(WG.y+j*WG.c<PLINTH)for(let i=0;i<WG.n;i++)if(w.h[j*WG.n+i]>.25)s+=WG.c*WG.c/100;return s}   // cm2 in front of the plinth

// ---- a night: what is wrong, what only looks wrong, and what lies about on the floor
const WRONG={burner:'Burner left on low',front:'Front door not closed',bolt:'Front door shut, bolt not turned',back:'Back door not closed',leak:'Slow drip under the sink',fridge:'Fridge door ajar',iron:'Iron left on'}
const HARMLESS={cooling:'Stove switched off a little while ago',kettle:'Warm kettle on the stove',splash:'Washing-up water on the floor'}
const ODDS={burner:.08,front:.07,bolt:.09,back:.06,leak:.08,fridge:.08,iron:.06,cooling:.3,kettle:.1,splash:.12}
const LITTER=[['shoe',[280,100,95]],['shoe',[280,100,95]],['shoe',[270,95,90]],['bag',[330,170,300]],['toy',[150,110,90]],['stool',[290,290,440]]]
/** seed: which night. wrong: a set of names to plant, or null for a random night. leak: a drip that was missed the night before and has gone on. */
function makeNight(seed,wrong=null,leak=null,touchHob=false){
 const r=dice(seed*7919+13);for(let k=0;k<5;k++)r()
 const has={};for(const k in ODDS){const v=r();has[k]=wrong?wrong.has(k):v<ODDS[k]}
 if(has.front)has.bolt=wrong?has.bolt:false
 if(!wrong){if(has.burner)has.cooling=has.kettle=false;if(has.kettle)has.cooling=false}
 const between=(a,b)=>a+(b-a)*r(),slip=(a,b)=>a*Math.pow(b/a,r())
 const N={seed,has,touchHob,random:!wrong,start:22*60+Math.round(between(20,85)),cold:between(1,13),min:0,random_:dice(seed*31+7)}
 N.open={front:has.front?slip(4,110):0,back:has.back?slip(4,90):0,fridge:has.fridge?slip(3,70):0}
 N.which=Math.floor(r()*4);N.heat=slip(.8,5);N.turn=between(32,70)*(r()<.5?1:-1);N.cycle=between(0,6)
 N.cool={which:Math.floor(r()*4),heat:between(6,14),ago:between(4,25),tau:between(7,15)}
 N.kettle={at:BURNERS[r()<.5?1:3],ago:between(5,40),tau:between(35,75)}
 N.wash=r()<.4?between(3,7):0;N.slack=bell(r)*.7
 // things left on the floor. Shoes near the front door, the rest anywhere it was dropped.
 N.litter=[];for(const [kind,size] of LITTER){const go=r(),x=r(),y=r(),a=Math.round(r()*12)*30;if(go>(kind==='shoe'?.75:.45))continue
  const flat_=a%180===0||kind==='stool',c=kind==='shoe'?[-1330+x*620,-2480+y*1000]:kind==='stool'?[x<.3?250+x*700:1800+x*1700,-2380+y*300]:[x<.3?-1000+x*2000:300+x*3200,-2450+y*1500]
  const e=[size[0]*Math.abs(Math.cos(a*D))+size[1]*Math.abs(Math.sin(a*D)),size[0]*Math.abs(Math.sin(a*D))+size[1]*Math.abs(Math.cos(a*D))].map(v=>v*(flat_?.5:.43))
  if(Math.hypot(c[0]-DOCK[0],c[1]-DOCK[1])<430||c[0]>-520&&c[0]<420&&c[1]<GAP.y1+250&&c[1]>GAP.y0-250&&kind!=='shoe')continue
  if(N.litter.some(o=>Math.abs(o.c[0]-c[0])<o.e[0]+e[0]+10&&Math.abs(o.c[1]-c[1])<o.e[1]+e[1]+10))continue
  N.litter.push({kind,size,c,a,e})}
 N.bars=N.litter.map(o=>({name:o.kind,lo:[o.c[0]-o.e[0],o.c[1]-o.e[1],0],hi:[o.c[0]+o.e[0],o.c[1]+o.e[1],o.size[2]]}))
 N.solids=[...solids,...N.bars];if(has.kettle){const k=N.kettle.at;N.solids.push({name:'kettle',lo:[k[0]-85,k[1]-85,TOP],hi:[k[0]+85,k[1]+85,TOP+215]})}
 N.solids.push({name:'iron',lo:[IRON[0]-55,IRON[1]-60,BOARD.z],hi:[IRON[0]+55,IRON[1]+60,BOARD.z+270]})
 N.walls=flat(N.solids);N.map=flat([...solids,...N.bars])
 // water
 const wr=dice(seed*101+3);N.water=null
 if(leak){N.has.leak=true;N.leak=leak;N.water=leak.water;leak.nights++;drip(N,24*60)}
 else if(has.leak){N.leak={rate:slip(.7,6),x:between(760,1380),y:between(-420,-150),hold:between(100,350),held:0,nights:1,hours:between(3,24),water:makeWater(wr)};N.water=N.leak.water;drip(N,N.leak.hours*60)}
 if(has.splash){N.water=N.water||makeWater(wr);const x=between(760,1380);for(let k=0;k<3;k++)pour(N.water,x+between(-110,110),between(-860,-690),between(15,60));spread(N.water,30)}
 return N
}
/** The drip goes on for some minutes: first the cupboard base holds the water, then it finds its way to the floor behind the plinth. */
function drip(N,minutes){
 const q=N.leak;if(!q)return;const ml=q.rate*minutes;q.minutes=(q.minutes||0)+minutes
 const keep=Math.min(ml,q.hold-q.held);q.held+=keep;if(ml>keep)pour(N.water,q.x,q.y,Math.min(6000,ml-keep),minutes*(ml-keep)/ml)
}

// ---- the heat model. Degrees above the room for each thing, at a time in minutes from the start of the round.
const stoveHeat=(N,t)=>{                                   // [x, y, warmth it makes at the hood above]
 const out=[];if(N.has.burner){const b=BURNERS[N.which];out.push([b[0],b[1],N.heat*(1+.12*Math.sin((t+N.cycle)*1.1))])}
 if(N.has.cooling){const b=BURNERS[N.cool.which];out.push([b[0],b[1],N.cool.heat*Math.exp(-(t+N.cool.ago)/N.cool.tau)])}
 if(N.has.kettle)out.push([N.kettle.at[0],N.kettle.at[1],1.5*Math.exp(-(t+N.kettle.ago)/N.kettle.tau)]);return out
}
const plume=(list,x,y,z)=>{let s=0;for(const [a,b,h] of list){const dx=x-a,r2=dx*dx+(y-b)*(y-b);s+=z>=HOOD.z-5?h*Math.exp(-r2/90000):h*.9*Math.exp(-dx*dx/45000)*Math.exp(-(y-b)*(y-b)/160000)*Math.exp(-(z-TOP)/900)}return s}
/** Temperature of the point p on a thing, in °C. grazing: cosine between the line of sight and the floor's upright. */
function warmth(N,t,list,p,name,door,grazing){
 const [x,y,z]=p;let T=19+.0006*z+.12*Math.sin(x*.004+N.seed)+.1*Math.sin(y*.005+z*.003)
 if(name==='iron')return N.has.iron?150:T
 if(name==='kettle')return 20+72*Math.exp(-(t+N.kettle.ago)/N.kettle.tau)
 if(x>1950&&z>TOP-2&&y>-620)T+=plume(list,x,y,z)
 if(name==='dishwasher'&&y<=CASE+1)T+=N.wash
 if(name==='fridge foot')T+=2
 if(Math.hypot(x-LAMP[0],y-LAMP[1])<160&&z>760)T+=8
 if(name==='floor'){
  const f=N.water?depth(N.water,x,y):0;if(f>.25)T-=1.6*(.97-.97*Math.pow(1-grazing,5))   // drying water cools itself; seen at a flat angle it mostly mirrors the room
 }
 for(const n in DOORS)if(N.open[n]>1){                     // cold air falls out of the gap and runs along the floor
  const e=onDoor(DOORS[n],N.open[n],[DOORS[n].w,0,0]),d=Math.hypot(x-e[0],y-e[1]),k=n==='fridge'?Math.min(7,N.open[n]*.24):(19-N.cold)*.45*Math.min(1,N.open[n]/25)
  T-=k*(name==='floor'?Math.exp(-d/230):z<1500?Math.exp(-d/70)*.7:0)
 }
 return T
}
const pixelRay=(()=>{const c=[];for(let j=0;j<HEAT.rows*2;j++)for(let i=0;i<HEAT.cols*2;i++){const a=(.5-(i+.5)/(HEAT.cols*2))*HEAT.wide*D,e=(HEAT.tilt+(.5-(j+.5)/(HEAT.rows*2))*HEAT.tall)*D;c.push([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)])}return c})()
const headOf=(pose,p)=>{const w=toWorld(pose,p);return [w[0],w[1],set.height+p[2]+floorAt(pose[0],pose[1])]}
const aim=(pose,d)=>{const c=Math.cos(pose[2]*D),s=Math.sin(pose[2]*D);return [c*d[0]-s*d[1],s*d[0]+c*d[1],d[2]]}
/** The heat camera's picture from a pose: 32 x 24 temperatures, each the mean of four lines of sight, plus noise. */
function heatPicture(N,pose,t,noise=N.random_){
 const o=headOf(pose,HEAT.at),list=stoveHeat(N,t),T=new Float32Array(HEAT.cols*HEAT.rows),n=N.walls.length/6,w=HEAT.cols*2
 for(let j=0;j<HEAT.rows*2;j++)for(let i=0;i<w;i++){
  const d=aim(pose,pixelRay[j*w+i]);cast(N.walls,n,...o,...d);const door=castDoors(N.open,o,d),k=hitOut.t
  const p=[o[0]+d[0]*k,o[1]+d[1]*k,o[2]+d[2]*k],name=door||(hitOut.k<0?'':N.solids[hitOut.k].name)
  T[(j>>1)*HEAT.cols+(i>>1)]+=warmth(N,t,list,p,name,door,Math.abs(d[2]))/4
 }
 for(let k=0;k<T.length;k++)T[k]+=bell(noise)*HEAT.noise
 return T
}
/** Which pixels look at a part of the room, by the robot's own map (it does not know about a kettle). Returns 1 for the part, 2 for the places beside it that it is compared with. */
const VOL={
 stove:{on:[[STOVE[0]+10,-600,TOP+5],[STOVE[1]-10,-1,HOOD.z+2]],by:[[[1540,-345,1100],[2100,-1,2100]],[[2735,-345,1100],[2890,-1,2100]]]},
 iron:{on:[[IRON[0]-90,IRON[1]-120,BOARD.z],[IRON[0]+90,IRON[1]+120,BOARD.z+290]],by:[[[-1502,-1400,1000],[-1400,-1100,1900]],[[-1502,-600,1000],[-1400,-300,1900]]]},
 front:{on:[[-1500,-1740,-1],[-1220,-1420,3]],by:[[[-1450,-2580,-1],[-800,-1950,3]],[[-1512,-2300,300],[-1480,-1850,900]]]},
 back:{on:[[2925,-330,-1],[3200,-5,3]],by:[[[3450,-900,-1],[3780,-200,3]],[[3260,-8,300],[3700,12,900]]]},
 fridge:{on:[[430,-900,-1],[700,-665,3]],by:[[[100,-1300,-1],[900,-1080,3]],[[50,-675,300],[380,-655,900]]]},
 sink:{on:[[SINK[0],-760,-1],[SINK[1],PLINTH,3]],by:[[[SINK[0],-1000,-1],[SINK[1],-880,3]]]}}
function regions(N,pose,kind){
 const o=headOf(pose,HEAT.at),out=new Uint8Array(HEAT.cols*HEAT.rows),v=VOL[kind],n=N.map.length/6,w=HEAT.cols*2
 const pass=(b,d,far)=>{cast([...b[0],...b[1]],1,...o,...d,1e9);return hitOut.k>=0&&hitOut.t<=far+3}
 for(let j=0;j<HEAT.rows;j++)for(let i=0;i<HEAT.cols;i++){
  const d=aim(pose,mix(pixelRay[2*j*w+2*i],pixelRay[(2*j+1)*w+2*i+1],.5));cast(N.map,n,...o,...d);castDoors(SHUT,o,d);const far=hitOut.t
  out[j*HEAT.cols+i]=pass(v.on,d,far)?1:v.by.some(b=>pass(b,d,far))?2:0
 }
 return out
}
/** How much warmer (sign 1) or colder (sign -1) a part of the picture is than what is beside it: its three strongest pixels against the middle of the rest. */
function contrast(T,mark,sign){
 const a=[],b=[];mark.forEach((m,k)=>{if(m===1)a.push(T[k]);else if(m===2)b.push(T[k])})
 if(a.length<3||b.length<4)return {E:NaN,n:a.length};a.sort((x,y)=>sign*(y-x));return {E:sign*(mean(a.slice(0,3))-median(b)),n:a.length}
}
/** How far the free edge of a door stands out from its frame, as the camera measures it from the floor, mm. NaN if it cannot see the edge. */
function edgeStep(N,pose,name){
 const d=DOORS[name],e=headOf(pose,EYE.at),face=name==='front'?d.y[0]:name==='back'?d.y[1]:d.y[0],got=[]
 for(let z=110;z<=800;z+=115){const p=onDoor(d,N.open[name],[d.w-4,face,z]),q=[p[0]-e[0],p[1]-e[1],p[2]-e[2]];if(Math.abs(wrap(Math.atan2(q[1],q[0])/D-pose[2]))<33&&sees(N,e,p))got.push(Math.hypot(...q))}
 if(got.length<2)return NaN
 const px=EYE.px*mean(got);return Math.abs(N.open[name]+N.slack+bell(N.random_)*(px*.9+.4))
}
/** The angle of each stove knob as read from the floor: seen steeply from below, so the reading is rough. */
function readKnobs(N,pose){
 if(N.touchHob)return []
 const e=headOf(pose,EYE.at)
 return KNOBS.map((x,k)=>{const p=[x,CASE-32,KZ],q=[p[0]-e[0],p[1]-e[1],p[2]-e[2]],r=Math.hypot(...q);if(!sees(N,e,p))return NaN
  const flat_=Math.abs(q[1])/r,noise=EYE.px*r/22/D/Math.max(.2,flat_);return (N.has.burner&&N.which===k?N.turn:0)+bell(N.random_)*noise})
}

// ---- one look at each thing, and what the robot makes of it. The same functions serve the walk on screen and the 30 nights.
function look(N,kind,pose,t){
 const T=heatPicture(N,pose,t),mark=regions(N,pose,kind),r={kind,T,mark,t}
 if(kind==='stove'){r.E=contrast(T,mark,1).E;r.knobs=readKnobs(N,pose);r.turned=r.knobs.findIndex(a=>Math.abs(a)>RULE.knob)}
 else if(kind==='iron')r.E=contrast(T,mark,1).E
 else{r.E=contrast(T,mark,-1).E;if(kind!=='sink')r.step=edgeStep(N,pose,kind)}
 return r
}
/** Must it come back to this after some minutes before it says anything? */
const again=r=>r.kind==='stove'?r.E>=RULE.warm&&r.turned<0||!(r.E>=RULE.warm)&&r.turned>=0:r.kind==='iron'&&r.E>=RULE.warm
const deg=v=>(v>=0?'+':'−')+Math.abs(v).toFixed(1)+' °C'
function conclude(a,b,touches){
 const warm=a.E>=RULE.warm
 if(a.kind==='stove'){
  if(isNaN(a.E))return {s:'none',text:'Something is in the way. It could not check the stove.'}
  if(warm&&a.turned>=0)return {s:'alarm',text:'A burner looks on. The '+BURNER[a.turned]+' knob is turned and it is warm above the hob ('+deg(a.E)+').'}
  if(!warm&&a.turned<0)return {s:'ok',text:'No heat above the hob'+(a.knobs.length?', and every knob looks off.':'.')}
  if(!warm)return b&&b.turned>=0?{s:'alarm',text:'The '+BURNER[b.turned]+' knob does not look off, but there is no heat above the hob.'}:{s:'ok',text:'One knob looked turned at first. A second look says off.'}
  const f=1-b.E/a.E;return f>=RULE.fall?{s:'ok',text:'It was warm, but it is cooling: '+Math.round(Math.min(1,f)*100)+' % less after ten minutes. Off.'}:{s:'alarm',text:'It is still warm above the hob after ten minutes ('+deg(b.E)+'). Please look.'}
 }
 if(a.kind==='iron'){
  if(isNaN(a.E))return {s:'none',text:'Something is in the way. It could not check the iron.'}
  if(!warm)return {s:'ok',text:'The iron is cold.'}
  const f=1-b.E/a.E;return f>=RULE.fall?{s:'ok',text:'The iron was warm and is cooling. Off.'}:{s:'alarm',text:'The iron is hot and stays hot. It looks on.'}
 }
 if(a.kind==='sink'){
  const deep=touches.filter(p=>p.deep&&p.wet).length,wet=touches.filter(p=>p.wet).length
  if(deep)return {s:'alarm',text:'Water under the edge of the sink cabinet. It looks like a leak.'}
  if(wet)return {s:'note',text:'A little water on the floor by the sink, none under the cabinet edge. Perhaps splashed.'}
  return {s:'ok',text:a.E>=RULE.wetCold?'A cool patch by the sink, but dry to the touch.':'Dry in front of the sink cabinet and under its edge.'}
 }
 const nm={front:'front door',back:'back door',fridge:'fridge door'}[a.kind],step=a.step>=RULE.step,cold=a.E>=(RULE.cold)
 if(isNaN(a.step)&&isNaN(a.E))return {s:'none',text:'Something is in the way. It could not check the '+nm+'.'}
 if(step||cold)return {s:'alarm',text:'The '+nm+' is not closed.'+(step?' Its edge stands '+Math.round(a.step)+' mm out.':'')+(cold?' Cold air on the floor.':'')}
 return {s:'ok',text:a.kind==='front'?'The front door is closed. It cannot see whether the bolt is turned.':'The '+nm+' is closed.'}
}

// ---- where to stand. A map of the floor in 50 mm squares, and for each check the place with the best view that it can walk to.
const G={c:50,x:HX,y:YS,w:Math.round((KX-HX)/50),h:Math.round(-YS/50)},BODY_R=182
const cellOf=(x,y)=>clamp(Math.floor((y-G.y)/G.c),0,G.h-1)*G.w+clamp(Math.floor((x-G.x)/G.c),0,G.w-1),midOf=k=>[G.x+(k%G.w+.5)*G.c,G.y+(((k/G.w)|0)+.5)*G.c]
function floorMap(N){
 const shut=new Uint8Array(G.w*G.h),low=[...solids,...N.bars].filter(s=>s.lo[2]<112&&s.hi[2]>12&&s.name!=='charger')
 for(let k=0;k<shut.length;k++){const [x,y]=midOf(k);for(const s of low){const dx=Math.max(s.lo[0]-x,0,x-s.hi[0]),dy=Math.max(s.lo[1]-y,0,y-s.hi[1]);if(dx*dx+dy*dy<BODY_R*BODY_R){shut[k]=1;break}}}
 // doors that stand open by a few centimetres
 for(const n in DOORS)if(N.open[n]>0)for(let q=0;q<=DOORS[n].w;q+=40){const p=onDoor(DOORS[n],N.open[n],[q,0,0]);for(let k=0;k<shut.length;k++){const m=midOf(k);if(Math.hypot(m[0]-p[0],m[1]-p[1])<BODY_R)shut[k]=1}}
 return shut
}
/** Distances walked from a point to every square (mm), and the way back. */
function flood(shut,from){
 const d=new Float32Array(shut.length).fill(1e9),prev=new Int32Array(shut.length).fill(-1),open=[];let s=cellOf(from[0],from[1])
 if(shut[s]){let b=1e9,n=s;for(let k=0;k<shut.length;k++)if(!shut[k]){const m=midOf(k),e=Math.hypot(m[0]-from[0],m[1]-from[1]);if(e<b){b=e;n=k}}s=n}
 d[s]=0;const bins=[[s]]
 for(let b=0;b<bins.length;b++)for(const k of bins[b]||[]){
  if(Math.floor(d[k]/G.c)<b)continue;const i=k%G.w,j=(k/G.w)|0
  for(let a=-1;a<2;a++)for(let c=-1;c<2;c++){if(!a&&!c||i+a<0||j+c<0||i+a>=G.w||j+c>=G.h)continue;const o=k+c*G.w+a;if(shut[o]||shut[k+a]||shut[k+c*G.w])continue
   const e=d[k]+(a&&c?70.7:50);if(e<d[o]-.01){d[o]=e;prev[o]=k;const q=Math.floor(e/G.c);(bins[q]=bins[q]||[]).push(o)}}
 }
 return {d,prev}
}
const openLine=(shut,a,b)=>{const l=Math.hypot(b[0]-a[0],b[1]-a[1]),n=Math.ceil(l/20)||1;for(let k=0;k<=n;k++)if(shut[cellOf(a[0]+(b[0]-a[0])*k/n,a[1]+(b[1]-a[1])*k/n)])return false;return true}
/** A walk from a to b round everything, as a few straight pieces, or null. */
function route(shut,a,b){
 const f=flood(shut,a);let k=cellOf(b[0],b[1]);if(f.d[k]>1e8)return null
 const pts=[[b[0],b[1]]];while(f.prev[k]>=0){k=f.prev[k];pts.push(midOf(k))}pts.push([a[0],a[1]]);pts.reverse()
 const out=[pts[0]];for(let i=0;i<pts.length-1;){let j=pts.length-1;while(j>i+1&&!openLine(shut,pts[i],pts[j]))j--;out.push(pts[j]);i=j}
 return out
}
/** How good each square is for looking at the stove: the warmth a burner on low would add to the three best pixels, seen from there (K). Worked out once, from the geometry. */
const stoveView=(()=>{let m=null;return()=>{
 if(m)return m;m=new Float32Array(G.w*G.h)
 const list=BURNERS.map(b=>[b[0],b[1],.75]),n=HOUSE.length/6,w=HEAT.cols*2,lo=[STOVE[0],-600,TOP],hi=[STOVE[1],0,HOOD.z+3]
 for(let k=0;k<m.length;k++){
  const [x,y]=midOf(k);if((k%G.w)%2||((k/G.w)|0)%2||x<300||y>-760)continue
  const pose=[x,y,Math.atan2(-300-y,2420-x)/D],o=headOf(pose,HEAT.at),best=[0,0,0,0,0,0];let seen=0
  for(let j=0;j<HEAT.rows;j++)for(let i=0;i<HEAT.cols;i++){
   const d=aim(pose,pixelRay[2*j*w+2*i]);if(d[2]<.2)continue;cast(HOUSE,n,...o,...d);const p=[o[0]+d[0]*hitOut.t,o[1]+d[1]*hitOut.t,o[2]+d[2]*hitOut.t]
   if(p[0]<lo[0]||p[0]>hi[0]||p[1]<lo[1]||p[2]<lo[2]||p[2]>hi[2])continue;const v=plume(list,...p);if(v>.4)seen++;if(v>best[5]){best[5]=v;best.sort((a,b)=>b-a)}
  }
  const v=mean(best)*(.6+.4*Math.min(1,seen/40));for(const q of [k,k+1,k+G.w,k+G.w+1])if(q<m.length)m[q]=v
 }
 return m
}})()
const KINDS=['front','iron','fridge','sink','stove','back']
function stands(N){
 const shut=floorMap(N),f=flood(shut,DOCK),out={shut},sv=stoveView(),M={walls:N.map,open:SHUT}      // it plans from its map: doors shut, nothing on the stove
 const edge=(name,z)=>onDoor(DOORS[name],0,[DOORS[name].w-4,name==='back'?0:DOORS[name].y[0],z])
 const pick=(goal,score)=>{let best=0,pose=null;for(let k=0;k<shut.length;k++){if(f.d[k]>1e8)continue;const m=midOf(k),r=Math.hypot(goal[0]-m[0],goal[1]-m[1]);if(r>2700)continue
  const p=[m[0],m[1],Math.atan2(goal[1]-m[1],goal[0]-m[0])/D],s=score(p,r,k);if(s>best){best=s;pose=p}}return pose}
 for(const n of ['front','back','fridge']){
  const e=edge(n,60),q={front:[1,.25],back:[.1,-1],fridge:[.35,-1]}[n],ql=Math.hypot(...q)      // which way is best to look from: square on, a little from the free side
  out[n]=pick(e,(p,r)=>{if(r<430||r>1100)return 0;const c=((p[0]-e[0])*q[0]+(p[1]-e[1])*q[1])/r/ql;if(c<.45)return 0;const h=headOf(p,EYE.at);let v=0;for(const z of [110,340,570,800])if(sees(M,h,edge(n,z).map((a,i)=>i===0&&n==='front'?a+5:i===1&&n!=='front'?a-5:a)))v++;return v<2?0:v*c/(r+250)})
 }
 out.iron=pick([IRON[0],IRON[1]],(p,r)=>{if(r<500||r>1600)return 0;const h=headOf(p,HEAT.at);let v=0;for(const z of [900,960,1020,1080,1110])for(const y of [-40,0,40]){const a=[IRON[0]+56,IRON[1]+y,BOARD.z-850+z],d=Math.hypot(a[0]-h[0],a[1]-h[1],a[2]-h[2]),u=[(a[0]-h[0])/d,(a[1]-h[1])/d,(a[2]-h[2])/d];cast(M.walls,M.walls.length/6,...h,...u,d-3);if(hitOut.k<0&&Math.asin(u[2])/D<HEAT.tilt+HEAT.tall/2-3)v++}return v/(r*r)*1e6})
 out.stove=pick([2420,-300],(p,r,k)=>{if(sv[k]<.05)return 0;const h=headOf(p,EYE.at);let v=0;for(const x of KNOBS)if(sees(M,h,[x,CASE-32,KZ]))v++;return sv[k]*(v<4&&!N.touchHob?.4+.1*v:1)})
 out.sink=pick([1070,-600],(p,r)=>{if(r<420||r>900)return 0;const h=headOf(p,HEAT.at);let v=0;for(let x=660;x<=1480;x+=100)if(sees(M,h,[x,-590,2]))v++;return v<5?0:v/(r+400)})
 return out
}
const LANE=-702,STOPS=[770,1080,1400]                // body centre while it tests the floor along the sink cabinet, and where it reaches under the edge

// ---- a whole round worked out at once, without walking: for the 30 nights
function quickRound(N){
 const S=stands(N),r=N.random_,res={};let t=0
 for(const k of KINDS){
  t+=.4;if(!S[k]){res[k]={s:'none',text:'Could not get a view.'};continue}
  const pose=[S[k][0]+bell(r)*8,S[k][1]+bell(r)*8,S[k][2]+bell(r)*1.5],a=look(N,k,pose,t);let b=null
  if(again(a)){t+=RULE.wait;b=look(N,k,pose,t)}
  let touches=[]
  if(k==='sink'){
   if(laneShut(N))touches=[];else{
   const x0=r()*50,xs=STOPS[r()<.5?0:2];for(let y=-800;y<LANE;y+=50)for(const [f,s] of [[122,-88],[104,107]])touches.push({wet:wetAt(N.water,xs+s,y+f)});for(let x=STOPS[0]+x0;x<=STOPS[2];x+=53)for(const [f,s] of [[122,-88],[104,107]])touches.push({wet:wetAt(N.water,x+s,LANE+f)})
   for(const x of STOPS)for(const s of [-30,0,30])touches.push({deep:true,wet:wetAt(N.water,x-48+s,TIP)})}
   if(!touches.length){res[k]={s:'none',text:'Something stands in front of the sink cabinet.'};continue}
  }
  res[k]=conclude(a,b,touches)
 }
 return res
}
const TIP=-560
const laneShut=N=>N.bars.some(b=>b.hi[1]>LANE-260&&b.hi[0]>STOPS[0]-150&&b.lo[0]<STOPS[2]+150)
/** What it said against what was really so. */
function grade(N,res){
 const rows=[],add=(kind,what,how,key)=>rows.push({kind,what,how,key}),said=k=>res[k]&&(res[k].s==='alarm'||res[k].s==='note'),why=k=>!res[k]?'It had not got that far.':res[k].s==='none'?'It could not get a view and said so.':'It said all was well.'
 const real=(key,k)=>{if(N.has[key])add(said(k)?'hit':'miss',WRONG[key],said(k)?'Reported.':why(k),key)}
 real('burner','stove');real('iron','iron');real('front','front')
 if(N.has.bolt&&!N.has.front)add('miss',WRONG.bolt,'It cannot see the bolt, and says so every night.','bolt')
 real('back','back');real('leak','sink');real('fridge','fridge')
 if(N.leak&&!said('sink')&&res.sink&&res.sink.s==='ok')rows.find(q=>q.key==='leak').how=outside(N.water)<1?'No water had come out from under the cabinet yet.':'It put its feet down beside the water.'
 const wrongly=(k,cause)=>{if(res[k]&&res[k].s==='alarm')add('false',cause,'It raised an alarm for nothing.',k)}
 if(!N.has.burner)wrongly('stove',N.has.kettle?HARMLESS.kettle:N.has.cooling?HARMLESS.cooling:'A knob misread, or warmth that was nothing')
 if(!N.has.iron)wrongly('iron','The iron was off');if(!N.has.front)wrongly('front','The front door was shut');if(!N.has.back)wrongly('back','The back door was shut');if(!N.has.fridge)wrongly('fridge',[560,600,640,680].some(x=>[-880,-820,-760,-700].some(y=>depth(N.water,x,y)>.25))?'Water on the floor taken for cold air from the fridge':'The fridge was shut')
 if(!N.has.leak)wrongly('sink',N.has.splash?HARMLESS.splash:'The floor was dry')
 if(N.has.kettle&&!N.has.burner&&res.stove&&res.stove.s==='ok')add('quiet',HARMLESS.kettle,'Not taken for a burner.')
 if(N.has.cooling&&!N.has.burner&&!N.has.kettle&&res.stove&&res.stove.s==='ok')add('quiet',HARMLESS.cooling,'Not taken for a burner.')
 if(N.has.splash&&!N.has.leak&&res.sink&&res.sink.s!=='alarm'&&res.sink.s!=='none')add('quiet',HARMLESS.splash,res.sink.s==='note'?'Mentioned as a splash.':'Not noticed.')
 return rows
}

// ---- light. The street lamp shines in through the glass (it is the scene's sun, and only what is in casters_ stops it); a lamp in the hall, a small one under the
// wall cabinet, the hob, the fridge if it stands open and a faint light that goes with the robot so that one can follow it. None of this is used by the senses.
const GLASS=[[WINDOW[0],WINDOW[1],WINDOW[2],WINDOW[3]],BACK.g]
const lampsNow=()=>{const l=[{p:[LAMP[0],LAMP[1]-20,LAMP[2]+40],color:'#ffb566',power:2.3,reach:2700},{p:[1830,-300,1405],color:'#ffc985',power:1.15,reach:1500}],b=bodyPose()
 l.push({p:[b[0],b[1],bot.z+330],color:'#ffe9cf',power:2.6,reach:1150})
 if(night){if(night.open.fridge>9){const e=onDoor(DOORS.fridge,night.open.fridge,[560,30,900]);l.push({p:[e[0]+90,e[1]-60,700],color:'#fff0d2',power:1.3,reach:1300})}
  if(night.has.burner){const q=BURNERS[night.which];l.push({p:[q[0],q[1],TOP+70],color:'#ff6a22',power:1.5,reach:700})}if(night.has.iron)l.push({p:[IRON[0]+70,IRON[1]-40,BOARD.z+300],color:'#ff5a30',power:.6,reach:420})}
 return l}

// ---- the picture of the home
const seeFrom={north:e=>e[1]>-40,west:e=>e[0]<HX+40,south:e=>e[1]<YS,east:e=>e[0]>KX}
let burnerGlow=[],knobs=[],doorMesh={},things=[],puddleMesh,dropMesh,stain,rays_,floorDots,kettle,ironLamp,ironMesh,dock,fridgeGlow
const tagged={}
function draw_(){
 const Q=DECOR,K=DECOR_KITCHEN,WALL='#ddd3bf',HALL='#a9b7a8',BLUE='#4f7084',OAK='#b98a5a',WAL='#7d5636',N=seeFrom.north,E1=KX+WT,own=(build,o={})=>Q.piece({at:[0,0,0],...o},build)
 // floors: stone tiles in the kitchen, boards in the hall; the dark rooms round them
 Q.tiles({x0:0,y0:YS,x1:KX,y1:0,w:300,color:'#cbbfa9',grout:'#8d8371',vary:.05,seed:5,gap:4,mat:'stone'});Q.planks({x0:HX,y0:YS,x1:PX,y1:0,w:125,l:1300,color:'#a9774a',seed:4});Q.planks({x0:PX,y0:GAP.y0,x1:0,y1:GAP.y1,w:125,l:900,color:'#a9774a',seed:7})
 Q.planks({x0:-3300,y0:-7600,x1:7400,y1:YS-WT,w:170,l:2000,color:'#8d6844',seed:9});Q.planks({x0:E1,y0:YS-WT,x1:7400,y1:0,w:170,l:2000,color:'#8d6844',seed:6});Q.tiles({x0:-3300,y0:YS-WT,x1:HX-WT,y1:0,w:400,color:'#8b8a84',grout:'#5f5e5a'})
 // walls. The near ones are cut down to a low edge so that one can look in.
 const wall=(name,from,to,o={})=>Q.wall({from,to,h:HIGH,t:WT,color:WALL,crown:false,hide:seeFrom[name],...o})
 wall('north',[KX,0],[0,0],{openings:[{a:KX-BACK.x1,b:KX-BACK.x0,z0:0,z1:BACK.h}]});wall('north',[PX,0],[HX,0],{color:HALL});wall('west',[HX,0],[HX,YS],{color:HALL,openings:[{a:-FRONT.y1,b:-FRONT.y0,z0:0,z1:FRONT.h}]});wall('south',[HX,YS],[PX,YS],{color:HALL});wall('south',[0,YS],[KX,YS]);wall('east',[KX,YS],[KX,0]);Q.wall({from:[7400,0],to:[E1,0],h:HIGH,t:WT,color:'#8f9aa6',crown:false,hide:N})
 {const cap={color:'#e9e1cf',mat:'paint'},low={color:'#cfc4ae',mat:'plaster'},stub=(x0,y0,x1,y1,hide)=>own(to=>{to(low,box([x0,y0,0],[x1,y1,86]));to(cap,roundBox([x0-3,y0-3,84],[x1+3,y1+3,94],3,1))},{hide})
  stub(HX-WT,YS-WT,E1,YS,e=>!seeFrom.south(e));stub(KX,YS,E1,0,e=>!seeFrom.east(e));stub(PX,GAP.y1,0,0);stub(PX,YS,0,GAP.y0);stub(HX-WT,YS,HX,FRONT.y0,e=>!seeFrom.west(e));stub(HX-WT,FRONT.y1,HX,0,e=>!seeFrom.west(e));stub(HX-WT,0,BACK.x0,WT,e=>!N(e))}
 // window over the sink with herbs on its sill, and the tiles round it
 Q.window({at:[(WINDOW[0]+WINDOW[1])/2,0,WINDOW[2]],w:WINDOW[1]-WINDOW[0],h:WINDOW[3]-WINDOW[2],bars:[2,2],view:'night',seed:4,hide:N});Q.plant({at:[1290,-50,WINDOW[2]],h:200,r:44,kind:'herb',seed:3,color:'#c9785a',hide:N});Q.plant({at:[860,-50,WINDOW[2]],h:150,r:42,kind:'succulent',seed:3,color:'#ddd3bf',hide:N})
 K.tiles({at:[0,0,0],x0:612,x1:2935,z0:TOP,z1:1450,w:130,h:65,color:'#e9e2d0',vary:.06,hide:N,holes:[[670,1480,1038,2100]]})
 // cabinets: painted shaker fronts, walnut worktop. The fronts of the sink cabinet can be taken away to look inside.
 const doors={style:'shaker',color:BLUE};K.units({at:[SINK[0],CASE,0],set:PLINTH-CASE,plinth:100,h:858,d:598,color:BLUE,plinthColor:'#2d3436',grip:'bar',metal:'brass',hide:N,list:[{w:900,kind:'gap'},{w:600,kind:'dish'},{w:600,kind:'gap'},{w:180,kind:'door'}]})
 own(to=>{const c={color:'#d8d0be',mat:'paint'},[a,b]=SINK;to(c,box([a,CASE+20,100],[b,-6,130]),box([a,CASE+20,130],[a+16,-6,858]),box([b-16,CASE+20,130],[b,-6,858]),box([a+16,-18,130],[b-16,-6,858]),box([a,CASE+20,838],[b,CASE+36,858]));to({color:BLUE,mat:'paint'},box([a,CASE+1,100],[a+5,CASE+20,858]),box([b-3,CASE+1,100],[b,CASE+20,858]))},{hide:N})
 tagged.sinkdoor=own(to=>{for(const [a,b,s] of [[SINK[0]+2,1068.5,-1],[1071.5,SINK[1]-2,1]]){K.front(to,a,b,102,856,{...doors,y:CASE});K.handle(to,'bar',K.METAL.brass,s<0?b-29:a+29,CASE,726,true,150)}},{hide:N})
 K.worktop({x0:SINK[0]-4,x1:STOVE[0],y0:CASE-20,y1:-1,z:TOP,color:WAL,hole:[866,1274,-490,-142],seed:3,hide:N});K.worktop({x0:STOVE[1],x1:END[1]+4,y0:CASE-20,y1:-1,z:TOP,color:WAL,seed:8,hide:N});K.sink({at:[1070,-316,TOP],w:404,d:344,deep:170,hide:N});K.tap({at:[1087,-88,TOP],style:'swan',metal:'brass',h:235,reach:150,hide:N})
 K.units({at:[WASH[0],-330,0],wall:true,z0:1450,h:2150,d:328,color:BLUE,metal:'brass',grip:'bar',hide:N,list:[{w:WASH[1]-4-WASH[0],kind:'doors'}]});K.units({at:[END[0]+4,-330,0],wall:true,z0:1450,h:2150,d:328,color:BLUE,metal:'brass',grip:'bar',hide:N,list:[{w:END[1]-END[0]-4,kind:'door'}]})
 own(to=>{to(K.METAL.steel,roundBox([1560,-300,1436],[2080,-268,1450],3,1));to({color:'#ffdfa6',mat:'flat',emit:1.7},box([1572,-294,1434.4],[2068,-274,1436.4]))},{hide:N,cast:false})
 K.boards({at:[1960,-16,TOP],dx:[0,-80],list:[[240,340,'#c3a077','r'],[180,280,'#8a5c38','h']],hide:N});K.jar({at:[1590,-110,TOP],r:44,h:150,fill:'#e0cf9c',lid:'wood',hide:N});K.jar({at:[1690,-104,TOP],r:44,h:118,fill:'#8c5a34',lid:'wood',hide:N});K.fruit({at:[1800,-330,TOP],list:[[0,0,14,38,'#d9a63a','orange'],[74,10,14,36,'#c4452f','apple'],[30,-58,14,35,'#a9b04a','pear']],hide:N});K.knifeBlock({at:[2810,-150,TOP],hide:N});K.soap({at:[1330,-130,TOP],color:'#8fb59a',hide:N});K.paperRoll({at:[720,-160,TOP],hide:N})
 // under the sink: waste pipe with its trap, two valves with braided hoses, bottles
 own(to=>{const W={color:'#ece9e1',mat:'plastic',rough:.3},P=K.plumb;to(W,tube(P.curve([[1070,-310,800],[1070,-310,640],[1070,-309,575],[1070,-290,528],[1070,-248,512],[1070,-208,532],[1070,-192,580],[1070,-178,614],[1070,-140,622],[1070,-18,622]],7),19,18),P.nut([1070,-310,690],[0,0,1],29,30),P.nut([1070,-303,560],[0,-.15,-1],28,24),P.nut([1070,-194,576],[0,-.2,1],28,24),P.nut([1070,-120,622],[0,1,0],27,22),P.collar([1070,-22,622],[0,1,0],38,8),moved_(Q.lathe(0,0,[[0,0],[15,0],[15,14],[10,16],[0,16]],18),move(1070,-248,480)),Q.lathe(1070,-310,[[19,760],[44,800],[46,832],[0,832]],30))
  for(const [x,c] of [[960,'#c4452f'],[1190,'#4f7f9f']]){P.valve(to,[x,-62,400],{handle:c,wall:-18});const [a,b]=P.hose([[x,-58,430],[x+4,-60,520],[x+(1080-x)*.5,-72,650],[1078+(x>1070?8:-8),-88,760],[1078+(x>1070?8:-8),-88,870]],6.5,{strands:4,step:8});to(Q.M.steel,a);to({color:'#e9ebec',mat:'metal'},b)}},{hide:N})
 K.cleaner({at:[720,-200,130],kind:'spray',r:42,h:270,color:'#5f9fb0',mark:'#c4553f',turn:20,hide:N});K.cleaner({at:[815,-150,130],kind:'flat',r:40,h:240,color:'#d9b24a',mark:'#4f7f8f',turn:-10,hide:N});K.cleaner({at:[1420,-210,130],kind:'jug',r:58,h:290,color:'#ece6d8',cap:'#c4553f',mark:'#6f8f5a',turn:12,hide:N})
 own(to=>{to({color:'#d9b24a',mat:'velvet'},roundBox([1290,-330,131],[1370,-275,158],5,2));to({color:'#4f7f5a',mat:'fur'},roundBox([1290,-330,158],[1370,-275,165],2,1));to({color:'#d08a63',mat:'towel'},Q.sheet(16,12,(u,v)=>[730+u*130,-470+v*90,134+22*Math.sin(u*3.1)*Math.sin(v*3.1)+3*Math.sin(u*17+v*6)]))},{hide:N})
 // stove and hood
 K.range({at:[2420,CASE-8,0],w:596,h:TOP,d:604,color:'#d6d3c8',hob:'glass',rings:false,knobs:0,metal:'steel',hide:N});K.hood({at:[2420,0,HOOD.z],w:596,d:480,up:HIGH-HOOD.z-4,kind:'chimney',hide:N})
 for(const b of BURNERS){const g=put(merge([ring([b[0],b[1],TOP+.8],b[2],2),...[.84,.68,.52,.36].map(k=>ring([b[0],b[1],TOP+.6],b[2]*k,2.6))]),{color:'#5b6066',mat:'flat',cast:false,hide:N});g.rgb=[.05,.055,.07];burnerGlow.push(g)}
 KNOBS.forEach(x=>{const c=own(to=>to({color:'#1d2023',mat:'plastic',rough:.35},P3.moved(Q.lathe(0,0,[[0,0],[23,0],[23,3],[20,5],[18,24],[15,26],[0,26.5]],24),turnX(90)),roundBox([-3.2,-31,-17],[3.2,-20,17],2,1)),{hide:N})[0],m=put(box([-1.5,-31.8,3],[1.5,-30.6,17]),{color:'#f4f1e8',mat:'flat',emit:.35,cast:false,hide:N});put(box([x-1.3,CASE-13,KZ+27],[x+1.3,CASE-12,KZ+36]),{color:'#30343a',mat:'flat',cast:false,hide:N});knobs.push([x,c,m])})
 // fridge body and the three doors
 own(to=>{to({color:'#d9d9d2',mat:'gloss',rough:.35},roundBox([12,-618,56],[606,-10,1798],9,2));to(Q.M.black,box([28,-560,0],[596,-30,56]));for(let k=0;k<9;k++)to({color:'#3a4044',mat:'plastic'},box([60+k*56,-563,16],[96+k*56,-559,44]))},{hide:N})
 const leaf=(name,build,hide)=>{doorMesh[name]=own(build,{hide})}
 leaf('fridge',to=>{const c={color:'#e6e5de',mat:'gloss',rough:.28};to(c,Q.puff([0,-44,62],[594,0,1200],11,1.2,1,0,5),Q.puff([0,-44,1206],[594,0,1790],11,1.2,2,0,5));for(const [a,b] of [[760,1150],[1256,1520]])K.handle(to,'bar',K.METAL.steel,556,-44,(a+b)/2,true,b-a-40)
  const note=(x,z,w,h,c_,r)=>to({color:c_,mat:'paper'},P3.moved(box([-w/2,-1.4,-h/2],[w/2,-.4,h/2]),mul(move(x,-44.4,z),Q.turnY(r)))),mag=(x,z,c_)=>to({color:c_,mat:'gloss'},P3.moved(Q.lathe(0,0,[[0,0],[13,0],[13,4],[10,7],[0,7.5]],18),K.out(x,-45,z)));note(190,1600,150,200,'#f3ecdc',-3);mag(186,1688,'#c4553f');note(350,1560,110,110,'#e8c766',4);mag(352,1606,'#4f7f8f');note(270,1400,170,120,'#cfe0e6',2);mag(268,1450,'#d9a63a');for(let k=0;k<6;k++)note(186+(k%2)*5,1650-k*22,100-(k*31)%46,3,'#7f8f98',-3)},N)
 const panel=(to,m,x0,x1,z0,z1,y,s)=>{to(m,...[[x0,x1,z0,z0+9],[x0,x1,z1-9,z1],[x0,x0+9,z0,z1],[x1-9,x1,z0,z1]].map(([a,b,c,d])=>roundBox([a,Math.min(y,y+s*7),c],[b,Math.max(y,y+s*7),d],3,1)),roundBox([x0+34,Math.min(y,y+s*5),z0+34],[x1-34,Math.max(y,y+s*5),z1-34],4,1))}
 leaf('front',to=>{const c={color:'#8a3f35',mat:'gloss',rough:.32},b=K.METAL.brass;to(c,box([2,0,6],[798,40,2026]));for(const [x0,x1] of [[90,378],[422,710]])for(const [a,d] of [[170,860],[1010,1850]])panel(to,{color:'#944a3f',mat:'gloss',rough:.32},x0,x1,a,d,0,-1);to(b,roundBox([718,-5,950],[762,0,1100],3,1),P3.moved(Q.lathe(0,0,[[0,0],[12,0],[10,6],[9,44],[0,44]],18),K.out(740,-4,1040)),tube([[740,-46,1040],[722,-50,1040],[634,-50,1038]],8.5,10),P3.moved(Q.lathe(0,0,[[0,0],[17,0],[17,5],[13,9],[0,9]],20),K.out(740,-3,1240)),roundBox([734,-24,1222],[746,-10,1258],4,2),roundBox([268,-5,900],[532,0,964],3,1),roundBox([286,-9,914],[514,-3,950],3,1),P3.moved(Q.lathe(0,0,[[0,0],[13,0],[12,5],[7,6],[0,6]],18),K.out(400,0,1500)));to(Q.M.black,box([738,-5.8,975],[742,-5,992]));to(Q.M.steel,...[260,1015,1780].map(z=>cylinder([1,-5,z-45],[1,-5,z+45],7,10)))},seeFrom.west)
 const g=BACK.g.slice(0,2).map(x=>BACK.x1-x);leaf('back',to=>{const c={color:'#e6dfce',mat:'gloss',rough:.4},[a,b]=[g[1],g[0]],z0=BACK.g[2],z1=BACK.g[3];to(c,box([2,-42,6],[758,0,z0]),box([2,-42,z1],[758,0,2026]),box([2,-42,z0],[a,0,z1]),box([b,-42,z0],[758,0,z1]),box([(a+b)/2-10,-32,z0],[(a+b)/2+10,-4,z1]),box([a,-32,(z0+z1)/2-10],[b,-4,(z0+z1)/2+10]));panel(to,c,100,660,150,860,0,1);for(const e of [[a-6,b+6,z0-6,z0+6],[a-6,b+6,z1-6,z1+6],[a-6,a+6,z0,z1],[b-6,b+6,z0,z1]])to(c,roundBox([e[0],-2,e[2]],[e[1],7,e[3]],3,1));to(K.METAL.brass,roundBox([684,0,955],[726,4,1095],3,1),tube([[705,0,1040],[705,44,1040],[690,48,1040],[604,48,1038]],8.5,10));to(Q.M.black,box([703,4,972],[707,4.8,990]))
  const v=[];Q.outside((m,...q)=>v.push([m,q]),b-a,z1-z0,'night',3);for(const [m,q] of v)to({...m,cast:false},q.map(s=>P3.moved(s,[1,0,0,0,0,-.14,0,0,0,0,1,0,a,-18,z0,1])))},N)
 // casings round both doors, the dark outside
 own(to=>{const c=Q.M.trim;for(const [x0,x1] of [[BACK.x0-78,BACK.x0-1],[BACK.x1+1,KX]])to(c,roundBox([x0,-18,0],[x1,0,BACK.h+3],4,1));to(c,roundBox([BACK.x0-78,-20,BACK.h+2],[KX,0,BACK.h+78],4,1))},{hide:N});own(to=>{const c=Q.M.trim;for(const [y0,y1] of [[FRONT.y0-78,FRONT.y0-1],[FRONT.y1+1,FRONT.y1+78]])to(c,roundBox([HX,y0,0],[HX+18,y1,FRONT.h+3],4,1));to(c,roundBox([HX,FRONT.y0-78,FRONT.h+2],[HX+20,FRONT.y1+78,FRONT.h+78],4,1))},{hide:seeFrom.west})
 put(box([HX-70,FRONT.y0,0],[HX-60,FRONT.y1,2030]),{color:'#2b2620',mat:'flat',emit:.3,cast:false,hide:seeFrom.west});put(box([BACK.x0,70,0],[BACK.x1,80,2030]),{color:'#1a2636',mat:'flat',emit:.4,cast:false,hide:N})
 fridgeGlow=put(box([40,-617,90],[600,-616,1760]),{color:'#fff1cf',mat:'flat',emit:1.6,cast:false})
 // hall: mat, console with the lamp, ironing board, pictures, charger
 Q.rug({x0:-1440,y0:-2290,x1:-1000,y1:-1620,t:6,style:'border',c:['#8d7354','#4f4338','#b99a6c'],fringe:false})
 own(to=>{const w=Q.wood(OAK,Q.X),v=Q.wood(OAK,Q.Z);to(w,roundBox([-960,-320,740],[-240,-10,765],6,2),box([-938,-302,672],[-262,-286,741]),box([-938,-44,672],[-262,-28,741]));to(Q.wood(OAK,Q.Y),box([-938,-300,672],[-922,-30,741]),box([-278,-300,672],[-262,-30,741]));to(v,...solids.filter(s=>s.name==='console leg').map(s=>{const x=(s.lo[0]+s.hi[0])/2,y=(s.lo[1]+s.hi[1])/2;return K.loft([K.rrect(x,y,21,21,4,0),K.rrect(x,y,30,30,5,660),K.rrect(x,y,30,30,5,741)],true,true)}));to(Q.wood(Q.shade(OAK,.05),Q.X),roundBox([-760,-308,680],[-440,-298,734],3,1));to(K.METAL.brass,P3.moved(Q.lathe(0,0,[[0,0],[5,0],[5,9],[11,14],[11,19],[0,22]],16),K.out(-600,-308,707)))})
 Q.tableLamp({at:[LAMP[0],LAMP[1],765],on:true,color:'#7f9a92',h:380});Q.bowl({at:[-780,-160,765],r:76,h:42,color:'#c9785a',fruit:false});own(to=>{to(K.METAL.brass,ring([-790,-150,790],15,1.8,[.3,.2,1],20),...[0,40,75].map(a=>P3.moved(merge([ring([20,0,0],7,1.8,[0,0,1],14),roundBox([27,-2.4,-1],[60,2.4,1],.6,1),box([48,-6,-1],[52,0,1]),box([55,-6,-1],[59,0,1])]),mul(move(-788,-152,786),mul(turnZ(a),Q.turnY(9))))));to(Q.M.paper,P3.moved(box([-90,-60,0],[90,60,2]),mul(move(-630,-190,765),turnZ(12))),P3.moved(box([-85,-55,0],[85,55,2]),mul(move(-622,-180,767),turnZ(-6))))},{cast:false});Q.plant({at:[-900,-110,765],h:260,r:52,kind:'trailing',seed:2,color:'#ddd3bf',potMat:'ceramic',trail:200})
 Q.mirror({at:[-640,0,1480],round:true,w:480,hide:N});Q.picture({at:[-1190,0,1520],art:'hills',w:330,h:430,frame:'#5a3f2a',hide:N});own(to=>{to(Q.wood(OAK,Q.X),roundBox([-300,-22,1640],[300,0,1710],5,2));for(let k=0;k<4;k++)to(K.METAL.brass,tube([[-225+k*150,-18,1672],[-225+k*150,-50,1662],[-225+k*150,-58,1688]],5,8));const coat=(x,l,w,c,m)=>to({color:c,mat:m},Q.sheet(34,26,(u,v)=>{const a=(u-.5)*Math.PI*1.02,q=(.32+.68*Math.min(1,v*3))*w,d=34+26*Math.min(1,v*2);return [x+Math.sin(a)*q,-14-Math.cos(a)*d-7*Math.sin(u*30)*v,1664-v*l+10*Math.cos(a*3)*v]}));coat(-225,900,95,'#4a4038','wool');coat(75,820,90,'#3f5a68','denim')},{at:[HX,-820,120],turn:-90,hide:seeFrom.west,cast:false})
 // ironing board with a padded cover, on crossed legs
 {const cx=(BOARD.x0+BOARD.x1)/2,w=(BOARD.x1-BOARD.x0)/2,L=(e,z)=>{const p=[],n=14;for(let j=0;j<=n;j++){const a=Math.PI+Math.PI*j/n;p.push([cx+Math.cos(a)*(w*.42+e),BOARD.y0+120+Math.sin(a)*(120+e),z])}p.push([cx+w+e,BOARD.y0+420,z]);for(let j=0;j<=5;j++){const a=j/5*Math.PI/2;p.push([cx+w-34+Math.cos(a)*(34+e),BOARD.y1-34+Math.sin(a)*(34+e),z])}for(let j=0;j<=5;j++){const a=Math.PI/2+j/5*Math.PI/2;p.push([cx-w+34+Math.cos(a)*(34+e),BOARD.y1-34+Math.sin(a)*(34+e),z])}p.push([cx-w-e,BOARD.y0+420,z]);return p},z=BOARD.z
  own(to=>{to({color:'#8fa7b8',mat:'cotton'},K.loft([L(-10,z-25),L(-2,z-22),L(0,z-14),L(0,z-7),L(-4,z-1.5),L(-14,z)],true,true));to({color:'#eee7d6',mat:'cotton'},...[...Array(9)].map((_,k)=>{const y=BOARD.y0+230+k*95;const h=Math.min(w-16,w*.42+(y-BOARD.y0-120)*.35);return box([cx-h,y,z-.8],[cx+h,y+10,z+.4])}),tube(L(1,z-19),2.6,6,true));to(Q.M.steel,...[[-1420,1],[-1140,1],[-1400,-1],[-1160,-1]].map(([x,s])=>tube(s>0?[[x,-1150,14],[x,-560,826]]:[[x,-600,14],[x,-1130,826]],10,12)),...[-1150,-600].map(y=>tube([[-1440,y,13],[-1120,y,13]],11,12)),cylinder([-1424,-870,420],[-1136,-870,420],7,10),tube([[-1330,-560,828],[-1330,-1130,828]],6,8),tube([[-1230,-560,828],[-1230,-1130,828]],6,8));to(Q.M.black,...[-1150,-600].flatMap(y=>[-1440,-1132].map(x=>cylinder([x,y,13],[x+12,y,13],13,14))))})
  // the iron, standing on its heel
  const S_=(k,y,o=0)=>{const p=[];for(let j=0;j<=12;j++){const t=j/12,a=(1-t);p.push([(50*Math.pow(Math.sin(Math.min(1,a*1.25)*Math.PI/2),.8)+.3)*k,y,8+(250-8)*t*k+o])}const q=p.map(([x,b,c])=>[-x,b,c]).reverse();return [...p,...q]},im=mul(move(IRON[0],IRON[1],BOARD.z),turnZ(90))
  ironMesh=own(to=>{to(Q.M.chrome,K.loft([S_(1.02,27),S_(1.02,20),S_(1,18)],true,true));to({color:'#3f6f96',mat:'plastic',rough:.22},K.loft([S_(1,18),S_(1,6),S_(.94,-14,4),S_(.80,-32,10),S_(.6,-40,20)],true,true));to({color:'#e9e4d6',mat:'plastic',rough:.3},tube([[0,-30,44],[0,-74,52],[0,-88,86],[0,-88,150],[0,-70,186],[0,-34,196]],13,12),roundBox([-46,-52,0],[46,20,10],5,2));to({color:'#c4553f',mat:'plastic'},P3.moved(Q.lathe(0,0,[[0,0],[19,0],[18,8],[0,9]],24),K.out(0,-39,110)));to(Q.M.black,tube([[0,-88,60],[10,-112,40],[60,-150,8],[150,-190,4],[230,-120,4],[300,60,4]],3.6,7))});ironMesh.forEach(o=>o.model=im)}
 ironLamp=put(cushion_([IRON[0]+58,IRON[1]+18,BOARD.z+176],[5,5,5]),{color:'#ff5a30',mat:'flat',emit:4,cast:false})
 // the charging place
 own(to=>{to({color:'#59666a',mat:'rubber'},K.loft([K.rrect(-345,-2330,310,220,14,0),K.rrect(-345,-2330,310,220,14,4),K.rrect(-345,-2330,305,215,12,5)],true));to({color:'#e9ebe6',mat:'plastic'},K.loft([K.rrect(-170,-2330,40,200,12,0),K.rrect(-170,-2330,40,200,12,128),K.rrect(-168,-2330,34,190,10,144),K.rrect(-166,-2330,24,176,8,150)],true,true));to(K.METAL.brass,...[-34,34].map(y=>roundBox([-193,-2339+y,46],[-189,-2321+y,64],1.5,1)));to(Q.M.black,tube([[-152,-2330,14],[-126,-2300,5],[-118,-2200,5]],3.4,6))});dock=put(roundBox([-191.8,-2350,96],[-189,-2310,102],1,1),{color:'#94edbd',mat:'flat',emit:3,cast:false})
 // loose things that change every night
 for(const [kind] of LITTER){const n=things.length;things.push(own(to=>{
  if(kind==='shoe')K.shoe(to,{color:['#7a4b34','#3f5f80','#8a3b3b'][n%3],l:[276,276,266][n%3],w:[94,94,88][n%3]})
  else if(kind==='bag'){const c={color:'#b08a5a',mat:'linen'};to(c,Q.puff([-160,-82,0],[160,82,228],26,7,3,2.2));to({color:'#5a3f2a',mat:'leather'},...[-1,1].map(s=>tube([[-74,s*70,150],[-72,s*66,226],[-52,s*40,278],[0,s*32,290],[52,s*40,278],[72,s*66,226],[74,s*70,150]],6,8)),...[-1,1].flatMap(s=>[-74,74].map(x=>roundBox([x-15,s*82-4,96],[x+15,s*82+4,160],3,1))));to({color:'#caa673',mat:'linen'},Q.puff([-96,-91,34],[96,-78,140],8,2,5,1));to({color:'#c9785a',mat:'knit'},Q.puff([-110,-44,196],[70,46,246],24,8,9,3))}
  else if(kind==='toy'){to({color:'#c4452f',mat:'gloss'},K.loft([K.rrect(0,0,144,84,14,20),K.rrect(0,0,150,90,16,28),K.rrect(0,0,150,90,16,50),K.rrect(0,0,140,82,14,60)],true,true));to({color:'#e8d9b0',mat:'gloss'},K.loft([K.rrect(-6,0,84,78,14,58),K.rrect(-8,0,66,66,12,84),K.rrect(-8,0,58,58,10,90)],true,true));to({color:'#33434c',mat:'glass',rough:.1},roundBox([26,-26,62],[33,26,80],2,1),...[-1,1].map(s=>roundBox([-34,s*35-2,63],[18,s*35+2,80],2,1)));to(Q.M.black,...[[-46,-47],[46,-47],[-46,47],[46,47]].map(([x,y])=>P3.moved(Q.lathe(0,0,[[0,-8],[17,-8],[20,-5],[20,5],[17,8],[0,8]],22),mul(move(x,y,20),turnX(90)))));to({color:'#e0b13f',mat:'gloss'},...[[-46,-55],[46,-55],[-46,55],[46,55]].map(([x,y])=>cushion_([x,y,20],[8,2.5,8])),cushion_([75,-28,42],[4,8,7]),cushion_([75,28,42],[4,8,7]))}
  else{to(Q.wood(OAK,Q.X),Q.lathe(0,0,[[0,404],[128,404],[145,414],[145,430],[136,440],[80,438],[0,434]],40));to(Q.wood(WAL,Q.Z),...[[1,1],[1,-1],[-1,1],[-1,-1]].map(([a,b])=>Q.taper(a*76,b*76,0,408,12,17,a*36,b*36)));to(Q.wood(WAL,Q.X),tube([[-95,-95,170],[95,-95,170]],8,8),tube([[-95,95,170],[95,95,170]],8,8),tube([[-93,-95,215],[-93,95,215]],8,8),tube([[93,-95,215],[93,95,215]],8,8))}}))}
 kettle=K.kettle({at:[0,0,0],kind:'stove',color:'#c94f3d'});kettle.forEach(o=>o.small=[.84,0,0,0,0,.84,0,0,0,0,.84,0,0,0,0,1])
 // the dark rooms round the kitchen: a sitting room in front, a bedroom to the east. They only fill the picture.
 Q.rug({x0:-200,y0:-6100,x1:2900,y1:-4200,style:'persian',c:['#7a4038','#c9b48c','#2f4a5c','#a8683f']});Q.sofa({at:[1300,-6650,0],turn:180,w:2100,fabric:'#5f7580',pillows:['#c9785a','#d9c7a0']});Q.table({at:[1300,-5250,0],w:1050,d:560,h:390,color:WAL});Q.bookStack({at:[1120,-5230,390],turn:14});Q.mug({at:[1560,-5310,390],color:'#e9e2d2'});Q.armchair({at:[-950,-5200,0],turn:62,fabric:'#8a6a4a',pillows:['#d9c7a0']});Q.plant({at:[-1150,-3450,0],h:1000,r:140,kind:'monstera',seed:4});Q.basket({at:[3300,-3350,0],r:180,h:250})
 own(to=>{to(Q.wood(WAL,Q.X),roundBox([4700,-2900,140],[6300,-100,330],14,3),roundBox([4680,-110,140],[6320,-60,980],14,3));to({color:'#d9d2c2',mat:'linen'},Q.puff([4730,-2860,320],[6270,-130,520],60,6,3,2));to({color:'#5f7588',mat:'linen'},Q.puff([4690,-2900,430],[6310,-900,590],70,16,5,5));to({color:'#e9e4d8',mat:'cotton'},...[5100,5900].map((x,k)=>P3.moved(Q.pillow(620,420,150,{seed:k+2}),move(x,-420,590))))});Q.rug({x0:4150,y0:-2700,x1:4640,y1:-700,style:'stripes',c:['#8f9aa6','#d9d2c2','#5f7588']})
 // what stops the street lamp, never drawn itself: the house as it stands, its ceiling, the bars of the window and the solid parts of the back door
 put(merge([...solids.filter(s=>!/floor$/.test(s.name)).map(s=>box(s.lo,s.hi)),...[[BACK.x0,BACK.g[0],0,BACK.h],[BACK.g[1],BACK.x1,0,BACK.h],[BACK.x0,BACK.x1,0,BACK.g[2]],[BACK.x0,BACK.x1,BACK.g[3],BACK.h],[(BACK.g[0]+BACK.g[1])/2-11,(BACK.g[0]+BACK.g[1])/2+11,BACK.g[2],BACK.g[3]],[BACK.g[0],BACK.g[1],1430,1450]].map(a=>box([a[0],2,a[2]],[a[1],44,a[3]])),box([1064,20,WINDOW[2]],[1086,50,WINDOW[3]]),box([WINDOW[0],20,1530],[WINDOW[1],50,1552]),
  // the ceiling of the dark rooms, with two windows' worth of light for the rug
  box([-3300,-7600,HIGH],[7400,-5000,HIGH+20]),box([-3300,-5000,HIGH],[300,YS-WT,HIGH+20]),box([2300,-5000,HIGH],[7400,YS-WT,HIGH+20]),box([300,-3700,HIGH],[2300,YS-WT,HIGH+20]),box([1220,-5000,HIGH],[1380,-3700,HIGH+20]),box([KX+WT,YS-WT,HIGH],[7400,WT,HIGH+20]),box([-3300,YS-WT,HIGH],[HX-WT,WT,HIGH+20]),box([KX+WT,0,0],[7400,WT,HIGH]),box([-3300,0,0],[HX-WT,WT,HIGH])]),{hide:()=>true})
 puddleMesh=put({p:[0,0,0],n:[0,0,1],i:[0,0,0]},{color:'#6d93b8',mat:'glass',rough:.06,cast:false,dynamic:true,visible:false});puddleMesh.rgb=[.035,.065,.10]
 dropMesh=put(cushion_([0,0,0],[4,4,6]),{color:'#bfe0ff',mat:'glass',emit:1,cast:false,visible:false});stain=put(Q.sheet(40,6,(u,v)=>{const a=u*2*Math.PI,r=v*150*(1+.12*Math.sin(a*3)+.07*Math.sin(a*5+1));return [Math.cos(a)*r,Math.sin(a)*r,130.5+1.2*(1-v)]}),{color:'#8d8a80',mat:'plastic',rough:.08,cast:false,visible:false})
 rays_=[['#73e9af'],['#ff7a52']].map(([tint])=>put({p:[0,0,0],i:[0,0,0]},{tint,glow:1,cast:false,dynamic:true,visible:false}))
 floorDots=['#ffd257','#5fc0a0','#3d6f86'].map(tint=>put({p:[0,0,0],i:[0,0,0]},{tint,glow:1,cast:false,dynamic:true,visible:false}))
 scene.centre=[1700,-2500,300];scene.radius=4700;scene.sun=P3.norm([.19,.72,.67]);scene.sky='#18263c';scene.sunlight=[.62,.80,1.12];scene.skylight=[.085,.125,.21];scene.floorlight=[.05,.062,.088];scene.exposure=1.25
}
const moved_=(g,m)=>P3.moved(g,m),cushion_=(p,r)=>P3.cushion(p,r,1,1,12)
const floorAt=(x,y)=>x>-1440&&x<-1000&&y>-2290&&y<-1620?6:0
bot.ground=floorAt
/** The outline of the puddle, by marching squares on its depth, as flat triangles. */
function showWater(w){
 const n=WG.n,p=[],i=[],nn=[],v=.25,deep=(a,b)=>a<0||b<0||a>=n||b>=n?0:Math.min(w.h[b*n+a],2.4);w.changed=false
 const g_=(a,b)=>a<0||b<0||a>=n||b>=n?0:Math.min(w.h[b*n+a],1.5),f=(a,b)=>(g_(a,b)*2+g_(a-1,b)+g_(a+1,b)+g_(a,b-1)+g_(a,b+1))/6   // edge smoothed for the eye only
 for(let b=0;b<n-1;b++)for(let a=0;a<n-1;a++){
  const c=[[a,b],[a+1,b],[a+1,b+1],[a,b+1]],h=c.map(q=>f(...q));if(h.every(x=>x<=v))continue
  const poly=[];for(let k=0;k<4;k++){const m=(k+1)%4;if(h[k]>v)poly.push(c[k]);if((h[k]>v)!==(h[m]>v)){const t=clamp((v-h[k])/(h[m]-h[k]),.05,.95);poly.push([c[k][0]+(c[m][0]-c[k][0])*t,c[k][1]+(c[m][1]-c[k][1])*t])}}
  const o=p.length/3;for(const q of poly){p.push(WG.x+q[0]*WG.c,WG.y+q[1]*WG.c,1.2);const A=Math.round(q[0]),B=Math.round(q[1]);nn.push(...P3.norm([(deep(A-1,B)-deep(A+1,B))*.2,(deep(A,B-1)-deep(A,B+1))*.2,1]))}for(let k=1;k<poly.length-1;k++)i.push(o,o+k,o+k+1)
 }
 puddleMesh.visible=i.length>0;if(i.length){refresh(puddleMesh.mesh,{p,n:nn,i})}
}
function showNight(){
 const N=night
 for(const name in DOORS){const d=DOORS[name],m=mul(move(d.p[0],d.p[1],0),turnZ(doorTurn(d,N.open[name])));for(const o of doorMesh[name])o.model=m}
 fridgeGlow.visible=N.open.fridge>9
 BURNERS.forEach((_,k)=>{const on=N.has.burner&&N.which===k,hot=N.has.cooling&&N.cool.which===k;burnerGlow[k].rgb=on?[5,.8,.16]:hot?[.7,.12,.08]:[.05,.055,.07]})
 knobs.forEach(([x,k,m],n)=>{const a=N.has.burner&&N.which===n?N.turn:0;k.visible=m.visible=!N.touchHob;k.model=m.model=mul(move(x,CASE-10,KZ),lift(a))})
 for(const o of kettle){o.visible=N.has.kettle;const k=N.kettle.at;o.model=mul(move(k[0],k[1],TOP+2),o.small)}
 ironLamp.visible=N.has.iron
 things.forEach(l=>l.forEach(o=>o.visible=false));const used=LITTER.map(l=>l[0]);for(const o of N.litter){const k=used.indexOf(o.kind);used[k]=null;for(const m of things[k]){m.visible=true;m.model=mul(move(o.c[0],o.c[1],0),turnZ(o.a))}}
 if(N.water)showWater(N.water);else puddleMesh.visible=false
 stain.visible=!!N.leak;if(N.leak)stain.model=mul(move(1070,-310,0),P3.ONE)
}
/** Thin bars for lines of sight: [from, to] pairs. */
function showRays(o,lines){
 if(!live)return;o.visible=lines.length>0;if(!lines.length)return
 const g=merge(lines.map(([a,b])=>tube([a,b],2.2,4)));refresh(o.mesh,{p:g.p,i:g.i})
}
function showFloorMap(on){
 if(!live)return;const sv=stoveView(),shut=S.stands?S.stands.shut:floorMap(night),top=Math.max(...sv),bins=[[],[],[]]
 if(on)for(let k=0;k<sv.length;k++){if((k%G.w)%2||((k/G.w)|0)%2||shut[k]||sv[k]<=0&&midOf(k)[0]<300)continue;const q=sv[k]/top,[x,y]=midOf(k),b=q>.75?0:q>.3?1:2,s=[20,14,7][b];bins[b].push({p:[x-s,y-s,2.5,x+s,y-s,2.5,x+s,y+s,2.5,x-s,y+s,2.5],i:[0,1,2,0,2,3]})}
 floorDots.forEach((o,b)=>{o.visible=bins[b].length>0;if(o.visible)refresh(o.mesh,merge(bins[b]))})
}

// ---- the parts added to the robot: heat camera, status lamp, and moisture pads on the tips of the front feet
let extras
const TOE=[70,0,3]
function addOns(){
 const eye_=P3.moved(cylinder([0,0,0],[7,0,0],6,14),mul(move(72,0,70),lift(-HEAT.tilt)))
 extras={body:[put(roundBox([56,-15,60],[72,15,80],3,2),{color:'#2b2f33',mat:'plastic'}),put(eye_,{color:'#8a3fb0',mat:'glass',emit:.6})],lamp:put(cylinder([40,0,58],[40,0,66],9,16),{color:'#94edbd',emit:2.4,cast:false}),
  pads:[0,1].map(()=>put(roundBox([60,-10,-7],[71.5,10,1],2,2),{color:'#3fc7dd',emit:.35}))}
}
function showRobot(){
 const m=P3.robotBase();for(const o of [...extras.body,extras.lamp])o.model=m;extras.pads.forEach((o,i)=>o.model=mul(m,frames(i,sim.q[i])[2]))
 const c=S.lamp==='alarm'?(Math.sin(performance.now()/140)>0?[2.6,.25,.08]:[.5,.06,.03]):S.lamp==='busy'?[1.6,1.0,.15]:[.35,1.4,.7];extras.lamp.rgb=c
}

// ---- the round
let night=null
const S={busy:false,what:'Waiting',stage:-1,lamp:'ok',res:{},sec:0,walked:0,rate:1,now:null,view:null,touches:[],bubble:null,finished:false,stands:null,said:'',card:null,spot:null,bad:0}
const clockText=min=>{const m=Math.floor(min)%1440;return String(Math.floor(m/60)).padStart(2,'0')+':'+String(m%60).padStart(2,'0')}
const say=t=>{if(S.said!==t){S.said=t;const e=$('#task');if(e)e.textContent=t}}
const STEPS=['Leave the charger','Front door: edge of the door, cold air','Iron: heat above the ironing board','Fridge: edge of the door, cold air on the floor','Sink: look for a cool patch, then test the floor under the cabinet edge','Stove: heat above the hob, knobs from the front','Back door: edge of the door, cold air','Report, then stay by a finding or go back to the charger']
const phase=n=>{S.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
/** Follow a line of points, facing the way it goes, and stop at the last one. */
function* go(pts,face,top=130){
 const c=[0];for(let k=1;k<pts.length;k++)c.push(c[k-1]+Math.hypot(pts[k][0]-pts[k-1][0],pts[k][1]-pts[k-1][1]))
 const full=c[c.length-1],spot=s=>{s=clamp(s,0,full);let k=1;while(k<c.length-1&&c[k]<s)k++;const t=(s-c[k-1])/((c[k]-c[k-1])||1);return [pts[k-1][0]+(pts[k][0]-pts[k-1][0])*t,pts[k-1][1]+(pts[k][1]-pts[k-1][1])*t]}
 let done=0
 for(let n=0;n<240*120&&full>20;n++){
  const p=sim.pose;for(let k=0;k<6;k++){const a=spot(done),b=spot(done+4);if(Math.hypot(b[0]-p[0],b[1]-p[1])<=Math.hypot(a[0]-p[0],a[1]-p[1])&&done<full)done+=4;else break}
  if(full-done<12)break
  const g=spot(done+70),e=toBody(p,g),l=Math.hypot(...e)||1,h=spot(done+130),da=wrap(Math.atan2(h[1]-p[1],h[0]-p[0])/D-p[2]),close=full-done<160
  const v=Math.min(top,(full-done)*1.6+18)*(Math.abs(da)>50&&!close?.25:1);sim.order=P3.rein([e[0]/l*v,e[1]/l*v,close?0:clamp(da*2,-55,55)]);yield
 }
 const last=pts[pts.length-1];yield* P3.walk([last[0],last[1],face],70,6,2)
}
function* travel(to,top){const w=route(S.stands.shut,sim.pose,to);if(!w)return false;yield* go(w,to[2],top);return true}
/** Let some minutes pass, shown faster. */
function* pass(min){const end=night.min+min;S.rate=75;while(night.min<end)yield;S.rate=1}
const GOAL={front:()=>[250,500,750,1040].map(z=>onDoor(DOORS.front,night.open.front,[796,-4,z])),back:()=>[250,500,750,1040].map(z=>onDoor(DOORS.back,night.open.back,[756,4,z])),fridge:()=>[150,400,700,1100].map(z=>onDoor(DOORS.fridge,night.open.fridge,[590,-48,z])),
 iron:()=>[[IRON[0]+58,IRON[1],BOARD.z+240],[IRON[0]+58,IRON[1],BOARD.z+150],[IRON[0]+58,IRON[1],BOARD.z+15]],sink:()=>[700,950,1200,1450].map(x=>[x,-585,2]),
 stove:()=>[[2270,-120,HOOD.z],[2570,-120,HOOD.z],[2420,-400,HOOD.z],[2420,-2,1450],[2275,-440,TOP+4],[2565,-185,TOP+4],...KNOBS.map(x=>[x,CASE-34,KZ])]}
function aimLines(kind){
 if(!live)return
 const e=headOf(sim.pose,HEAT.at),seen=[],lost=[]
 for(const p of GOAL[kind]()){const d=[p[0]-e[0],p[1]-e[1],p[2]-e[2]],l=Math.hypot(...d),u=d.map(v=>v/l);cast(night.walls,night.walls.length/6,...e,...u,l-6);castDoors(night.open,e,u);if(hitOut.t>=l-10)seen.push([e,p]);else lost.push([e,e.map((v,k)=>v+u[k]*hitOut.t)])}
 showRays(rays_[0],seen);showRays(rays_[1],lost)
}
const noLines=()=>{if(live){rays_[0].visible=false;rays_[1].visible=false}}
function snap(kind){const r=look(night,kind,sim.pose.slice(),night.min);S.view=r;(S.views=S.views||{})[kind]=r;return r}
const URGENT=['stove','iron','front','back','sink','fridge']
function tell(kind,c){
 S.res[kind]=c;S.lamp=Object.values(S.res).some(r=>r.s==='alarm')?'alarm':'busy'
 if(c.s==='alarm'||c.s==='note')send(c.text,c.s==='alarm'&&kind!=='fridge')
 if(live)results()
}
function send(text,wake){S.msgs=S.msgs||[];S.msgs.push([clockText(night.start+night.min),text,wake]);S.bubble={text:(wake?'Rings your phone: ':'Message: ')+text,at:S.sec};if(live)results()}
const LOOKING={front:'Looking up the free edge of the front door, and for cold air on the floor.',back:'Looking up the free edge of the back door, and for cold air on the floor.',fridge:'Looking up the free edge of the fridge door, and for cold air on the floor.',iron:'It cannot see the top of the ironing board. It looks for heat above the edge.',stove:'It cannot see the hob. It looks for warmth on the hood and the wall above it, and reads the knobs from below.',sink:'Looking for a cool patch: drying water is a little colder than the floor.'}
function* study(kind){
 S.what='Looking';S.lamp=S.lamp==='alarm'?'alarm':'busy';say(LOOKING[kind]);aimLines(kind);snap(kind);yield* P3.wait(1.6);const a=snap(kind);yield* P3.wait(1.6)
 let b=null
 if(again(a)){
  S.what='Waiting';say(a.E>=RULE.warm?'Warm. That can be something that is on, or something that was on. It waits ten minutes and looks again.':'One knob looks turned but there is no heat. It waits and looks again.')
  yield* pass(RULE.wait);b=snap(kind);yield* P3.wait(1.8)
 }
 noLines();return [a,b]
}
/** The sink: sideways along the cabinet with the front feet under its edge, each step a test, and a longer reach at three places. */
function* feel(){
 const east=sim.pose[0]>1080,stops=east?[...STOPS].reverse():STOPS;S.touches=[]
 S.what='Testing the floor';say('Its front feet carry moisture pads. It walks sideways along the cabinet with them under the edge, and every step is a test.')
 yield* P3.walk([stops[0],-800,90],80,6,2);low(true);yield* P3.wait(.3);S.feeling=true;yield* P3.walk([stops[0],LANE,90],50,3,1.5)
 for(const x of stops){
  yield* P3.walk([x,LANE,90],60,4,1.5);yield* probe()
  if(S.touches.filter(q=>q.deep&&q.wet).length>=2)break                 // sure enough
 }
 S.feeling=false;yield* P3.walk([sim.pose[0],-800,90],60,8,3);low(false)
}
/** Crouch and take flatter steps: the cabinet leaves only 10 cm. */
const low=on=>{set.height=on?28:34;set.step=on?8:14}
/** Shift onto three feet and put the front left foot down against the plinth, at three spots a little apart. */
function* probe(){
 yield* P3.freeLeg(0);const rest=sim.arm.from
 for(const s of [30,0,-30]){
  const m=P3.robotBase(),w=[sim.pose[0]-48+s,TIP],q=z=>P3.reach(0,back(m,[w[0],w[1],z]),TOE,15,-60,-150,0),hi=q(12),lo=q(4);if(!hi||!lo){S.short=(S.short||0)+1;continue}
  yield* P3.armVia(hi);yield* P3.arm(lo,120);const t=at(mul(P3.robotBase(),frames(0,sim.q[0])[2]),TOE);S.touches.push({deep:true,x:t[0],y:t[1],wet:wetAt(night.water,t[0],t[1])});yield* P3.wait(.25);yield* P3.arm(hi,140)
 }
 sim.arm.from=rest;yield* P3.plantLeg()
}
function* recover(){sim.order=[0,0,0];S.rate=1;S.feeling=false;noLines();if(sim.arm)yield* P3.plantLeg();if(sim.leanAim)yield* P3.lean(null);while(!P3.still())yield;if(set.height<34&&sim.pose[1]>-790)yield* P3.walk([sim.pose[0],-800,90],50,8,4);low(false)}
function* job(){
 S.busy=true;S.finished=false;S.res={};S.msgs=[];S.touches=[];S.sec=0;S.walked=0;S.lamp='busy';S.view=null;S.card=null;S.bubble=null;S.stands=stands(night);S.from=night.min;if(live)results()
 phase(0);S.what='Starting';say('Leaving the charger.');yield* recover()
 for(let k=0;k<KINDS.length;k++){
  const kind=KINDS[k],to=S.stands[kind],nm={front:'the front door',iron:'the ironing board',fridge:'the fridge',sink:'the sink',stove:'the stove',back:'the back door'}[kind];phase(k+1)
  S.now=kind;S.what='Walking';say('Walking to '+nm+(kind==='stove'?'. It stands back, because close up the front edge hides everything above.':'.'))
  if(!to||!(yield* travel(to))){tell(kind,{s:'none',text:'Something is in the way. It could not check '+nm+'.'});continue}
  const [a,b]=yield* study(kind)
  if(kind==='sink'){if(laneShut(night)){tell(kind,{s:'none',text:'Something stands in front of the sink cabinet. It could not test the floor there.'});continue}yield* feel()}
  const c=conclude(a,b,S.touches);tell(kind,c);S.what=c.s==='alarm'?'Reporting':'Fine';say(c.text+(c.s==='alarm'?' It sends that at once and finishes the round.':''));yield* P3.wait(c.s==='alarm'?2.6:1.4)
 }
 phase(7);S.now=null
 const found=URGENT.filter(k=>S.res[k].s==='alarm'),notes=KINDS.filter(k=>S.res[k].s==='note'),none=KINDS.filter(k=>S.res[k].s==='none')
 if(!found.length){S.what='Going back';say('Nothing to wake you for. Going back to the charger.');yield* travel(DOCK);S.lamp='ok';send((none.length||notes.length?'Round done, nothing urgent. ':'All good. ')+[...[...none,...notes].map(k=>S.res[k].text),...(S.res.front.s==='ok'?['The front door is shut, but I cannot see the bolt.']:[])].join(' '),false)}
 else{S.what='Going back to it';say('It cannot turn anything off or shut a door. It goes back to the most urgent finding and stays there.');yield* travel(S.stands[found[0]],110);S.spot=found[0]}
 S.busy=false;S.finished=true;S.what=found.length?'Staying at the spot':'On the charger';phase(8)
 S.card=grade(night,S.res);S.view=found.length?S.views[found[0]]:null
 say(found.length?'Standing by with its lamp blinking until you come. It is an extra pair of eyes: it cannot turn a burner off, and it does not replace a smoke, gas or water alarm.':'Back on the charger. Round done in '+Math.round(night.min-S.from)+' minutes.')
 if(live)results()
}
function* halt(){S.what='Stopping';yield* recover();S.busy=false;S.what='Stopped';S.now=null;phase(-1);say('Stopped. It is standing on four feet. Press Start the round to begin again from here.')}

app.tick=dt=>{
 if(!night)return
 if(S.busy){S.sec+=dt;night.min+=dt*S.rate/60;const p=sim.pose;if(S.last)S.walked+=Math.hypot(p[0]-S.last[0],p[1]-S.last[1]);S.last=[p[0],p[1]]}
 if(night.leak){S.owe=(S.owe||0)+dt*(S.busy?S.rate:1)/60;if(S.owe>.5){drip(night,S.owe);S.owe=0}}
 if(S.feeling)for(const i of [0,1]){const down=!sim.air[i]&&!(sim.arm&&sim.arm.leg===i),f=sim.feet[i];if(down&&S.down&&!S.down[i])S.touches.push({x:f[0],y:f[1]+4,wet:wetAt(night.water,f[0],f[1])});(S.down=S.down||[true,true])[i]=down}
 if(S.audit&&++S.n%12===0)inspect_()
}
/** For the tests: does any part of the robot stand inside anything? */
S.n=0;S.hits=[]
function inspect_(){
 const m=P3.robotBase(),list=[...solids,...night.bars].filter(s=>!['floor'].includes(s.name)&&Math.abs((s.lo[0]+s.hi[0])/2-sim.pose[0])<(s.hi[0]-s.lo[0])/2+260&&Math.abs((s.lo[1]+s.hi[1])/2-sim.pose[1])<(s.hi[1]-s.lo[1])/2+260)
 const I=[[1,0,0],[0,1,0],[0,0,1]],turned=b=>({c:at(m,b.c),u:b.u.map(u=>[0,1,2].map(r=>m[r]*u[0]+m[4+r]*u[1]+m[8+r]*u[2])),e:b.e})
 const parts=[...sim.q.flatMap((q,i)=>boxes(i,q)),{c:[0,0,32],u:I,e:[69,76,29]},{c:[64,0,70],u:I,e:[14,15,10]}].map(turned)
 for(const s of list){const b={c:s.lo.map((v,k)=>(v+s.hi[k])/2),u:I,e:s.lo.map((v,k)=>(s.hi[k]-v)/2)};if(parts.some(p=>boxHit(p,b))){S.bad++;if(S.hits.length<30)S.hits.push([S.what,S.now,s.name,...sim.pose.map(Math.round)])}}
 if(sim.bad.some(b=>b))S.legs=(S.legs||0)+1
}

// ---- 30 nights
const tally={rows:null,cells:[]}
function manyNights(count,seed,keep={}){
 const T=keep.T||{nights:0,seed,rows:{},cells:[],leak:null,waits:0,found:[]};for(const k in WRONG)T.rows[k]=T.rows[k]||{n:0,hit:0};T.rows.false=T.rows.false||{n:0,why:{}};T.rows.none=T.rows.none||0
 for(let q=0;q<count;q++){
  const N=makeNight(T.seed+T.nights,null,T.leak,touchHob),res=quickRound(N),g=grade(N,res);T.nights++;let cell='quiet'
  for(const r of g){if(r.kind==='hit'||r.kind==='miss'){T.rows[r.key].n++;if(r.kind==='hit')T.rows[r.key].hit++}else if(r.kind==='false'){T.rows.false.n++;T.rows.false.why[r.what]=(T.rows.false.why[r.what]||0)+1}}
  const has=k=>g.some(r=>r.kind===k);cell=has('miss')?'miss':has('false')?'false':has('hit')?'hit':'quiet';T.rows.none+=Object.values(res).filter(r=>r.s==='none').length
  const l=g.find(r=>r.key==='leak');T.leak=l&&l.kind==='miss'?N.leak:null;if(l&&l.kind==='hit')T.found.push(N.leak.nights)
  T.cells.push([cell,g])
 }
 return T
}

// ---- the page
let touchHob=false,seedNow=1
const planted=new Set(),flags={follow:false,shown:0,floorMap:false}
const VIEWS={Home:{az:-69,el:34,dist:6700,at:[880,-1330,430]},'Front door':{az:-22,el:20,dist:3300,at:[-1200,-1500,480]},Stove:{az:-78,el:14,dist:3900,at:[2200,-900,700]},'Under the sink':{az:-83,el:13,dist:2500,at:[1080,-640,230]},'From above':{az:-90,el:86,dist:7000,at:[1150,-1300,0]}}
function newNight(wrong,keepLeak){
 const old=keepLeak&&night&&night.leak&&!(S.res.sink&&(S.res.sink.s==='alarm'||S.res.sink.s==='note'))&&S.finished?night.leak:null
 seedNow=(Math.random()*1e9)|0;night=makeNight(seedNow,wrong,old,touchHob);begin(old)
}
function begin(old){
 S.busy=false;S.finished=false;S.res={};S.msgs=[];S.touches=[];S.card=null;S.view=null;S.now=null;S.what='On the charger';S.lamp='ok';S.sec=0;S.walked=0;S.rate=1;S.feeling=false;S.last=null;S.bubble=null;S.spot=null;S.stands=null;S.from=0;app.job=null
 low(false);P3.teleport(...DOCK);phase(-1);if(live){noLines();showNight();showFloorMap(flags.floorMap);results()}
 say(old?'The next night. The drip it missed has gone on for another day.':night.random?'A new night, picked at random. Something may be wrong, or nothing. Press Start the round.':'Your night is set. Press Start the round.')
}
const esc=t=>String(t).replace(/&/g,'&amp;').replace(/</g,'&lt;')
const MARK={hit:['#94edbd','Found'],miss:['#ff9a76','Missed'],false:['#ffd257','False alarm'],quiet:['#8fa39b','Rightly quiet']}
function results(){
 const nm={front:'Front door',iron:'Iron',fridge:'Fridge',sink:'Sink',stove:'Stove',back:'Back door'}
 $('#msgs').innerHTML=(S.msgs||[]).map(([t,x,w])=>'<li><b>'+t+'</b>'+(w?'<i>rings</i>':'')+esc(x)+'</li>').join('')||'<li>Nothing sent yet.</li>'
 $('#found').innerHTML=KINDS.filter(k=>S.res[k]&&!['alarm','note'].includes(S.res[k].s)).map(k=>'<li class="'+S.res[k].s+'"><b>'+nm[k]+'</b> '+esc(S.res[k].text)+'</li>').join('')
 const c=S.card,box_=$('#card');box_.hidden=!c;if(!c)return
 const n=k=>c.filter(r=>r.kind===k).length
 $('#cardbody').innerHTML='<p>'+(c.some(r=>r.kind!=='quiet')?'Found '+n('hit')+', missed '+n('miss')+', false alarms '+n('false')+'.':'Nothing was wrong, and it said so.')+'</p><ul class="marks">'+c.map(r=>'<li><span style="background:'+MARK[r.kind][0]+'">'+MARK[r.kind][1]+'</span><b>'+esc(r.what)+'</b> '+esc(r.how)+'</li>').join('')+'</ul>'
}
function showTally(T,done){
 const f=T.rows.false,row=(a,b,c)=>'<tr><td>'+a+'</td><td>'+b+'</td><td>'+c+'</td></tr>',names={...WRONG,bolt:'Bolt not turned'}
 $('#tally').innerHTML='<div class="nights" role="img" aria-label="One square for each night">'+T.cells.map(([k],i)=>'<span title="Night '+(i+1)+': '+MARK[k][1].toLowerCase()+'" style="background:'+(k==='quiet'?'#35473f':MARK[k][0])+'"></span>').join('')+'</div><p class="key">'+[['#35473f','nothing wrong, nothing said'],[MARK.hit[0],'found'],[MARK.miss[0],'missed'],[MARK.false[0],'false alarm']].map(([c,t])=>'<span><i style="background:'+c+'"></i>'+t+'</span>').join('')+'</p>'
 +'<table><tr><th>In '+T.nights+' nights</th><th>Nights</th><th>Found</th></tr>'+Object.keys(WRONG).filter(k=>T.rows[k].n).map(k=>row(names[k],T.rows[k].n,T.rows[k].hit)).join('')+'</table><p>False alarms: '+f.n+(f.n?' ('+Object.entries(f.why).map(([w,n])=>w.toLowerCase()+(n>1?' ×'+n:'')).join(', ')+')':'')+'. Checks it could not make because something stood in the way: '+T.rows.none+'.</p>'
 +(T.found.length?'<p>Drips were found on night '+T.found.join(', ')+' after they began. A missed drip carries on into the next night.</p>':'')
 $('#thirty').disabled=!done
}
function marks_(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',flags.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#floormap').setAttribute('aria-pressed',flags.floorMap)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});if(innerWidth<700&&n!=='Home')view.dist*=1.15;flags.follow=false;flags.view=n;marks_()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks_()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks_()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 const tick_=(k,t)=>'<label><input type="checkbox" value="'+k+'"> '+t+'</label>'
 $('#wrong').innerHTML=Object.entries(WRONG).map(e=>tick_(...e)).join('');$('#harmless').innerHTML=Object.entries(HARMLESS).map(e=>tick_(...e)).join('')
 const all=[...document.querySelectorAll('#wrong input,#harmless input')]
 for(const c of all)c.onchange=()=>{if(c.checked)planted.add(c.value);else planted.delete(c.value);newNight(new Set(planted),false)}
 $('#touch').onchange=e=>{touchHob=e.target.checked;newNight(planted.size?new Set(planted):null,false)}
 $('#pause').onclick=()=>{app.paused=!app.paused;marks_()}
 $('#follow').onclick=()=>{flags.follow=!flags.follow;if(flags.follow){view.dist=Math.min(view.dist,2300);view.el=Math.max(view.el,24)}marks_()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks_()};$('#floormap').onclick=()=>{flags.floorMap=!flags.floorMap;showFloorMap(flags.floorMap);marks_()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(app.paused)app.paused=false;marks_();P3.run(job)}
 $('#stop').onclick=()=>P3.run(halt)
 $('#another').onclick=()=>{planted.clear();for(const c of all)c.checked=false;newNight(null,true)}
 $('#thirty').onclick=()=>{$('#thirty').disabled=true;let T=manyNights(1,(Math.random()*1e9)|0);const more=()=>{const t=performance.now();while(T.nights<30&&performance.now()-t<25)T=manyNights(1,0,{T});showTally(T,T.nights>=30);if(T.nights<30)setTimeout(more,0)};more()}
 const L_=(p,text,dx,dy)=>({p,text,dx,dy})
 scene.labels=[L_([-1500,-1950,1300],'Front door',-50,70),L_([IRON[0],IRON[1],1100],'Iron',10,-50),L_(LAMP,'Night lamp',50,-90),L_([300,-660,1000],'Fridge',-10,50),L_([1070,PLINTH,60],'Under the sink cabinet',-190,45),L_([1820,-600,500],'Dishwasher',-40,115),L_([2420,-300,TOP],'Hob, 90 cm up',30,40),L_([2420,HOOD.y,HOOD.z],'Hood: gets warm',10,-85),L_([3380,-10,1500],'Back door',-20,70),L_([-170,-2330,120],'Charger',-90,40),
  L_(()=>at(P3.robotBase(),HEAT.at),'Heat camera, 10 cm up',30,-70),L_(()=>at(mul(P3.robotBase(),frames(1,sim.q[1])[2]),TOE),'Moisture pad on the foot',50,50)]
 if(innerWidth<700)VIEWS.Home.dist=10300
 app.speed=2;marks_()
}
// the heat picture, drawn over the scene
const hues_=[[0,[13,8,40]],[.25,[84,15,109]],[.5,[187,55,84]],[.75,[249,142,9]],[1,[252,255,190]]]
const heatHue=v=>{v=clamp(v,0,1);let k=0;while(k<3&&v>hues_[k+1][0])k++;const [a,p]=hues_[k],[b,q]=hues_[k+1],t=(v-a)/(b-a);return p.map((x,i)=>Math.round(x+(q[i]-x)*t))}
let heatCanvas=null,heatOf=null
function drawHeat(fg){
 const r=S.view;if(!r||!S.busy&&!S.finished)return
 const W_=stage.clientWidth,c=W_<560?3:6,w=HEAT.cols*c,h=HEAT.rows*c,x=12,y=stage.clientHeight-h-(c<6?42:48)
 if(!heatCanvas){heatCanvas=document.createElement('canvas');heatCanvas.width=HEAT.cols;heatCanvas.height=HEAT.rows}
 if(heatOf!==r){heatOf=r;const s=[...r.T].sort((a,b)=>a-b),lo=s[4],hi=Math.max(lo+3.5,s[s.length-4]),g=heatCanvas.getContext('2d'),im=g.createImageData(HEAT.cols,HEAT.rows);r.lo=lo;r.hi=hi;for(let k=0;k<r.T.length;k++){const q=heatHue((r.T[k]-lo)/(hi-lo));im.data.set([...q,255],k*4)}g.putImageData(im,0,0)}
 fg.fillStyle='#0b100fe6';fg.fillRect(x-6,y-22,Math.max(w,c<6?150:0)+12,h+(c<6?58:64));fg.imageSmoothingEnabled=false;fg.drawImage(heatCanvas,x,y,w,h)
 fg.strokeStyle='#ffffffcc';fg.lineWidth=1.2;fg.beginPath();const m=r.mark,on=(i,j)=>i>=0&&j>=0&&i<HEAT.cols&&j<HEAT.rows&&m[j*HEAT.cols+i]===1
 for(let j=0;j<HEAT.rows;j++)for(let i=0;i<HEAT.cols;i++)if(on(i,j)){const a=x+i*c,b=y+j*c;if(!on(i-1,j)){fg.moveTo(a,b);fg.lineTo(a,b+c)}if(!on(i+1,j)){fg.moveTo(a+c,b);fg.lineTo(a+c,b+c)}if(!on(i,j-1)){fg.moveTo(a,b);fg.lineTo(a+c,b)}if(!on(i,j+1)){fg.moveTo(a,b+c);fg.lineTo(a+c,b+c)}}
 fg.stroke();fg.fillStyle='#eef5f2';fg.textBaseline='middle';fg.textAlign='left';fg.font='600 '+(c<6?10.5:12)+'px system-ui';fg.fillText(c<6?'Heat camera':'What its heat camera sees',x,y-10)
 fg.font=(c<6?10:11.5)+'px system-ui';fg.fillStyle='#b4c6bf'
 const cold=!['stove','iron'].includes(r.kind),a=isNaN(r.E)?'No clear view':'Outlined part: '+Math.abs(r.E).toFixed(1)+' °C '+(cold?(r.E>=0?'colder':'warmer'):(r.E>=0?'warmer':'colder'));fg.fillText(a,x,y+h+11)
 const known=r.knobs?r.knobs.length?'Knobs: '+r.knobs.map(v=>isNaN(v)?'?':Math.abs(v)>RULE.knob?Math.round(Math.abs(v))+'°':'off').join(', '):'No knobs to read':r.step!==undefined?(isNaN(r.step)?'Door edge: not seen':'Door edge: '+r.step.toFixed(1)+' mm out'):'Scale '+r.lo.toFixed(0)+' to '+r.hi.toFixed(0)+' °C';fg.fillText(known,x,y+h+27)
}
const letters=(fg,text,w)=>{const out=[];let l='';for(const t of text.split(' ')){if(l&&fg.measureText(l+' '+t).width>w){out.push(l);l=t}else l=l?l+' '+t:t}out.push(l);return out}
app.overlay=fg=>{
 DECOR_KITCHEN.clearPass()
 for(const q of S.touches){if(!S.busy)break;const p=P3.project([q.x,q.y,3]);if(!p)continue;fg.beginPath();fg.arc(p[0],p[1],q.wet?6:3,0,7);fg.fillStyle=q.wet?'#4fc3ff':'#ffffff70';fg.fill();if(q.wet){fg.strokeStyle='#fff';fg.lineWidth=1.5;fg.stroke()}}
 drawHeat(fg)
 const W_=stage.clientWidth;fg.textAlign='left';fg.textBaseline='middle'
 fg.font='600 15px system-ui';const ct=clockText(night.start+night.min)+(S.rate>1?'  ten minutes pass, shown faster':'');fg.fillStyle='#0b100fcc';fg.fillRect(10,10,fg.measureText(ct).width+20,28);fg.fillStyle=S.rate>1?'#ffd257':'#eef5f2';fg.fillText(ct,20,25)
 if(S.bubble&&S.sec-S.bubble.at<7){
  fg.font='500 13px system-ui';const w=Math.min(300,W_-40),t=letters(fg,S.bubble.text,w-24),h=t.length*18+16,x=W_-w-12,y=12;fg.fillStyle='#f3f7f5';fg.beginPath();if(fg.roundRect)fg.roundRect(x,y,w,h,10);else fg.rect(x,y,w,h);fg.fill();fg.fillStyle='#10261c';t.forEach((l,k)=>fg.fillText(l,x+12,y+17+k*18))
  const p=P3.project(at(P3.robotBase(),[0,0,90]));if(p){fg.strokeStyle='#f3f7f5aa';fg.lineWidth=1.5;fg.setLineDash([4,4]);fg.beginPath();fg.moveTo(p[0],p[1]-6);fg.lineTo(x+w/2,y+h);fg.stroke();fg.setLineDash([])}
 }
}
const span=s=>Math.floor(s/60)+':'+String(Math.floor(s%60)).padStart(2,'0')
app.frame=dt=>{
 showRobot();scene.lamps=lampsNow();if(night.water&&night.water.changed)showWater(night.water)
 const open=flags.view==='Under the sink'&&!flags.follow;for(const o of tagged.sinkdoor||[])o.visible=!open
 dropMesh.visible=!!night.leak;if(night.leak){const t=performance.now()/1000%1.6;dropMesh.visible=t<.35;dropMesh.model=move(1070,-262,505-Math.min(372,.5*9810*t*t))}
 if(flags.follow){const b=bodyPose(),to=[b[0],b[1],bot.z+110],e=1-Math.exp(-dt/.4);view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-flags.shown>150){flags.shown=performance.now()
  const n=Object.values(S.res);P3.stats([['Checks done',n.filter(r=>r.s!=='none').length+' of '+KINDS.length],['Findings',n.filter(r=>r.s==='alarm'||r.s==='note').length],['Time',span((night.min-(S.from||0))*60)],['Walked',(S.walked/1000).toFixed(1)+' m'],['Now',S.what]])}
}
const report=()=>({what:S.what,busy:S.busy,now:S.now,min:Math.round(night.min*10)/10,walked:Math.round(S.walked),pose:sim.pose.map(Math.round),res:Object.fromEntries(Object.entries(S.res).map(([k,v])=>[k,v.s])),bad:S.bad,legs:S.legs||0,short:S.short||0,touches:S.touches.length})
if(live){const all=DECOR_KITCHEN.gather();draw_();all.join([burnerGlow,knobs,puddleMesh,dropMesh,stain,rays_,floorDots,ironLamp,ironMesh,dock,fridgeGlow],[...Object.values(doorMesh),...things,kettle,tagged.sinkdoor].filter(Array.isArray),.32);addOns();page();Object.assign(view,VIEWS.Home,{at:VIEWS.Home.at.slice(),min:400,max:12000});newNight(null,false);P3.start()}
else{night=makeNight(1);begin();P3.start()}
return {S,report,job,halt,newNight,makeNight,quickRound,manyNights,grade,stands,look,stoveView,solids,
 use(N){night=N;begin()},get night(){return night},_:{route,floorMap,flood,midOf,cellOf,outside,heatPicture,regions,contrast,G}}
})()
