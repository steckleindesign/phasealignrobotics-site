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

// ---- light. The house is lit once per night into its colours: a lamp in the hall, the street lamp through the glass, the fridge if it stands open.
const MOON=[.135,.19,.34],WARM=[1.25,.80,.40]              // colour of the dark, and of the lamps
const lamps=()=>{const l=[{p:LAMP,k:3.1e5,r:55},{p:[3700,1650,3000],k:5.2e6,r:40}];if(night&&night.open.fridge>9){const e=onDoor(DOORS.fridge,night.open.fridge,[560,30,900]);l.push({p:[e[0]+60,e[1]-20,600],k:4e4*Math.min(2,night.open.fridge/25),r:30})}return l}
const GLASS=[[WINDOW[0],WINDOW[1],WINDOW[2],WINDOW[3]],BACK.g]
const shades=flat([...solids.filter(s=>!['tap','floor','ceiling'].includes(s.name)),{lo:[-1500,2,0],hi:[-1590,40,1]},...[[BACK.x0,BACK.g[0],0,BACK.h],[BACK.g[1],BACK.x1,0,BACK.h],[BACK.x0,BACK.x1,0,BACK.g[2]],[BACK.x0,BACK.x1,BACK.g[3],BACK.h]].map(a=>({lo:[a[0],2,a[2]],hi:[a[1],44,a[3]]})),{lo:[1065,30,WINDOW[2]],hi:[1085,60,WINDOW[3]]},{lo:[3370,10,1000],hi:[3390,30,1880]}])
function lightAt(p,n,list){
 let s=0
 for(const l of list){
  let v=0;const d=[l.p[0]-p[0],l.p[1]-p[1],l.p[2]-p[2]],r2=d[0]*d[0]+d[1]*d[1]+d[2]*d[2],r=Math.sqrt(r2),c=n?(d[0]*n[0]+d[1]*n[1]+d[2]*n[2])/r:.5;if(c<=0)continue
  if(l.k*c/r2<.004)continue
  for(const [a,b] of [[-.7,-.5],[.7,.5],[-.4,.8],[.4,-.8]]){const q=[l.p[0]+a*l.r-p[0],l.p[1]+(l.k>1e6?0:b*l.r)-p[1],l.p[2]+b*l.r-p[2]],m=Math.hypot(...q);cast(shades,shades.length/6,p[0]+(n?n[0]*3:0),p[1]+(n?n[1]*3:0),p[2]+(n?n[2]*3:3),q[0]/m,q[1]/m,q[2]/m,m-(l.k>1e6?0:70));if(hitOut.k<0)v+=.25}
  s+=v*c*l.k/r2
 }
 return s
}
const BANDS=26,bandOf=l=>clamp(Math.log2(1+l*14)*5,0,BANDS-.001),lightOf=b=>(Math.pow(2,b/5)-1)/14
const lit=(c,l)=>c.map((v,k)=>v*(MOON[k]+WARM[k]*l))
const stock=new Map(),floorStock=new Map()
/** Queue a shape to be lit. fine: the longest edge its light is worked out on. */
function paint(g,color,o={}){const key=color+(o.key||'')+(o.shine||'')+(o.grain||''),to=o.floor?floorStock:stock;if(!to.has(key))to.set(key,{color,o,shapes:[]});to.get(key).shapes.push([g,o.fine||130])}
/** Cut the shapes along lines of equal light and gather the pieces of each brightness, so that the light falls off smoothly though each piece has one colour. */
function bake(q,list){
 const bins=Array.from({length:BANDS},()=>({p:[],i:[]})),memo=new Map()
 const light=(p,n)=>{const k=Math.round(p[0])+','+Math.round(p[1])+','+Math.round(p[2])+','+Math.round(n[0]*9)+','+Math.round(n[1]*9)+','+Math.round(n[2]*9);let v=memo.get(k);if(v===undefined){v=bandOf(lightAt(p,n,list));memo.set(k,v)}return v}
 const cut=(poly,z,keepAbove)=>{const o=[];for(let k=0;k<poly.length;k++){const a=poly[k],b=poly[(k+1)%poly.length],ia=keepAbove?a[3]>=z:a[3]<=z,ib=keepAbove?b[3]>=z:b[3]<=z;if(ia)o.push(a);if(ia!==ib){const t=(z-a[3])/(b[3]-a[3]);o.push(a.map((v,j)=>v+(b[j]-v)*t))}}return o}
 const emit=t=>{const lo=Math.floor(Math.min(t[0][3],t[1][3],t[2][3])),hi=Math.floor(Math.max(t[0][3],t[1][3],t[2][3]));for(let b=lo;b<=hi;b++){let s=t;if(b>lo)s=cut(s,b,true);if(b<hi)s=cut(s,b+1,false);if(s.length<3)continue;const g=bins[b],o=g.p.length/3;for(const v of s)g.p.push(v[0],v[1],v[2]);for(let k=1;k<s.length-1;k++)g.i.push(o,o+k,o+k+1)}}
 const split=(a,b,c,n,fine)=>{
  const e=[[a,b,c],[b,c,a],[c,a,b]].map(([u,v,w])=>[Math.hypot(u[0]-v[0],u[1]-v[1],u[2]-v[2]),u,v,w]).sort((x,y)=>y[0]-x[0])[0]
  if(e[0]>fine){const m=e[1].map((v,k)=>(v+e[2][k])/2).slice(0,3);split(e[1],m,e[3],n,fine);split(m,e[2],e[3],n,fine);return}
  emit([a,b,c].map(v=>[v[0],v[1],v[2],light(v,n)]))
 }
 for(const [g,fine] of q.shapes)for(let f=0;f<g.i.length;f+=3){
  const v=[0,1,2].map(k=>[g.p[3*g.i[f+k]],g.p[3*g.i[f+k]+1],g.p[3*g.i[f+k]+2]]);let n=P3.norm(P3.cross(P3.sub(v[1],v[0]),P3.sub(v[2],v[0])))
  if(g.n){const m=[0,1,2].map(j=>g.n[3*g.i[f]+j]+g.n[3*g.i[f+1]+j]+g.n[3*g.i[f+2]+j]);if(m[0]*n[0]+m[1]*n[1]+m[2]*n[2]<0)n=n.map(x=>-x)}
  split(...v,n,fine)
 }
 return bins
}
function lightHouse(){
 const list=lamps()
 for(const q of stock.values())bake(q,list).forEach((g,b)=>{if(!g.i.length)return;for(let s=0;s<g.i.length;s+=60000){const o=put({p:g.p,i:g.i.slice(s,s+60000)},{cast:false,shine:q.o.shine??.03,grain:q.o.grain||[0,0,0],hide:q.o.hide,emit:q.o.emit||0});o.rgb=lit(P3.lin(q.color),lightOf(b+.5));if(q.o.tag)(tagged[q.o.tag]=tagged[q.o.tag]||[]).push(o)}})
}
function lightFloor(){
 const list=lamps()
 for(const q of floorStock.values()){const bins=bake(q,list);q.objs=q.objs||bins.map((_,b)=>{const o=put({p:[0,0,0],i:[0,0,0]},{cast:false,shine:q.o.shine??.05,grain:q.o.grain||[0,0,0],dynamic:true});o.rgb=lit(P3.lin(q.color),lightOf(b+.5));return o})
  bins.forEach((g,b)=>{q.objs[b].visible=g.i.length>0;if(g.i.length)refresh(q.objs[b].mesh,g)})}
}
const tagged={}
/** A loose thing: one colour, lit by the light where it stands. */
function prop(g,color,o={}){const s=put(g,{shine:.1,...o});s.base=P3.lin(color);s.light=p=>{s.rgb=lit(s.base,Math.min(1.6,lightAt(p,null,lamps())+(o.add||0)))};if(o.p)s.light(o.p);return s}

// ---- the picture of the home
const WALL='#e6e0d2',TRIM='#f3efe6',CAB='#93a89a',STEEL='#b9c0c4',WOODEN='#a77b4e',DARK='#2a2d31'
const seeFrom={north:e=>e[1]>-40,west:e=>e[0]<HX+40,south:e=>e[1]<YS,east:e=>e[0]>KX}
let burnerGlow=[],knobs=[],doorMesh={},things=[],puddleMesh,dropMesh,stain,rays_,floorDots,kettle,ironLamp,ironMesh,dock,fridgeGlow
function draw_(){
 // floors: tiles in the kitchen, boards in the hall
 const r=dice(5);paint({p:[HX,YS,-1.6,KX,YS,-1.6,KX,0,-1.6,HX,0,-1.6],i:[0,1,2,0,2,3]},'#6d6a62',{floor:true,key:'g',fine:260})
 const quad=(x0,y0,x1,y1,z=0)=>({p:[x0,y0,z,x1,y0,z,x1,y1,z,x0,y1,z],i:[0,1,2,0,2,3]})
 for(let x=0;x<KX;x+=300)for(let y=0;y>YS;y-=300)paint(quad(x+2,Math.max(YS,y-300)+2,Math.min(KX,x+300)-2,y-2),['#c9c4b6','#c2bdaf','#cfcabc'][Math.floor(r()*3)],{floor:true,fine:x>1900&&y<-600?45:88,shine:.12})
 for(let y=YS;y<0;y+=125){let x=HX-r()*700;while(x<0){const l=600+r()*700,a=Math.max(x,HX),b=Math.min(x+l,y+62>GAP.y0&&y+62<GAP.y1?0:PX);if(b>a+4)paint(quad(a+1,y+1,b-1,Math.min(0,y+125)-1),['#b98d5a','#ae8350','#c39866'][Math.floor(r()*3)],{floor:true,fine:88,grain:[.002,.04,.5]});x+=l}}
 // walls: the near ones are cut down to a low edge so that one can look in
 const wall=(lo,hi,from)=>{const low=hi[2]>200&&lo[2]<10;paint(box(lo,hi),WALL,{hide:from?seeFrom[from]:()=>true,key:from,shine:0,fine:120});if(low)paint(box(lo,[hi[0],hi[1],90]),'#d8d1c1',{hide:from?e=>!seeFrom[from](e):null,key:'low'+from,shine:0})}
 for(const s of solids){if(/ wall$/.test(s.name)){const w=s.name.split(' ')[0];wall(s.lo,s.hi,w==='inner'?null:w)}}
 // skirting, door frames
 const N_={hide:seeFrom.north,key:'n',shine:.05},W_={hide:seeFrom.west,key:'w',shine:.05}
 for(const [a,b] of [[-1500,PX],[END[1],BACK.x0-50]])paint(box([a,-14,0],[b,0,90]),TRIM,N_);for(const [a,b] of [[YS,FRONT.y0-50],[FRONT.y1+50,0]])paint(box([HX,a,0],[HX+14,b,90]),TRIM,W_)
 for(const [lo,hi] of [[[BACK.x0-55,-16,0],[BACK.x0,0,BACK.h+55]],[[BACK.x1,-16,0],[KX-1,0,BACK.h+55]],[[BACK.x0,-16,BACK.h],[BACK.x1,0,BACK.h+55]]])paint(box(lo,hi),TRIM,N_)
 for(const [lo,hi] of [[[HX,FRONT.y0-55,0],[HX+16,FRONT.y0,FRONT.h+55]],[[HX,FRONT.y1,0],[HX+16,FRONT.y1+55,FRONT.h+55]],[[HX,FRONT.y0,FRONT.h],[HX+16,FRONT.y1,FRONT.h+55]]])paint(box(lo,hi),TRIM,W_)
 // window over the sink
 {const [a,b,c,d]=WINDOW;paint(merge([box([a-45,-14,c-45],[a,4,d+45]),box([b,-14,c-45],[b+45,4,d+45]),box([a,-14,d],[b,4,d+45]),box([a-60,-60,c-45],[b+60,0,c-10]),box([1065,0,c],[1085,30,d])]),TRIM,N_)
  put({p:[a,60,c,b,60,c,b,60,d,a,60,d],i:[0,1,2,0,2,3]},{color:'#2a3d63',emit:.55,cast:false,shine:0,hide:seeFrom.north})
  prop(merge([cylinder([1290,-34,c-10],[1290,-34,c+60],34,14),...[0,1,2,3,4].map(k=>tube([[1290,-34,c+55],[1290+Math.cos(k*1.3)*30,-34+Math.sin(k*1.3)*16,c+130],[1290+Math.cos(k*1.3)*80,-34+Math.sin(k*1.3)*24,c+150+k*12]],6,5))]),'#4f7a55',{p:[1290,-60,c+80],hide:seeFrom.north})}
 // cabinets
 const C_={hide:seeFrom.north,key:'c',shine:.08},front_=(a,b,z0,z1,y,tag)=>paint(roundBox([a+3,y-18,z0+3],[b-3,y,z1-3],4,1),CAB,{...C_,key:'f'+(tag||''),tag}),pull=(x,z,y,along)=>paint(along?box([x-60,y-34,z],[x+60,y-24,z+8]):box([x,y-34,z-60],[x+8,y-24,z+60]),'#d8d2c0',{...C_,key:'h'})
 for(const [a,b] of [SINK,WASH,END]){
  paint(box([a,CASE+18,100],[b,-2,a===SINK[0]?130:858]),'#7d9084',C_);paint(box([a,PLINTH,3],[b,PLINTH+15,100]),'#4c544f',C_);paint(roundBox([a-(a===SINK[0]?4:0),CASE-20,862],[b,-1,TOP],4,1),'#c9b08a',{...C_,shine:.15,grain:[.004,.05,.05]})
 }
 paint(merge([box([SINK[0],CASE+18,130],[SINK[0]+16,-2,858]),box([SINK[1]-16,CASE+18,130],[SINK[1],-2,858]),box([SINK[0],-20,130],[SINK[1],-2,858])]),'#a9b5ac',C_)
 front_(620,1070,100,860,CASE+18,'sinkdoor');front_(1070,1520,100,860,CASE+18,'sinkdoor');for(const x of [1025,1107])paint(box([x,CASE-16,640],[x+8,CASE-6,780]),'#d8d2c0',{...C_,key:'hs',tag:'sinkdoor'})
 paint(roundBox([1523,CASE,103],[2117,CASE+18,857],4,1),'#d5dadb',C_);pull(1820,770,CASE,1);front_(2720,2900,100,860,CASE+18);pull(2745,740,CASE+18)
 for(const [a,b] of [[WASH[0],WASH[1]-4],[END[0]+4,END[1]]]){paint(box([a,-312,1450],[b,-1,2150]),'#7d9084',C_);const n=b-a>400?2:1;for(let k=0;k<n;k++)front_(a+(b-a)*k/n,a+(b-a)*(k+1)/n,1450,2150,-312);if(n===2){pull(a+(b-a)/2-34,1530,-312);pull(a+(b-a)/2+26,1530,-312)}else pull(b-34,1530,-312)}
 // sink, tap, and the waste trap with its drip
 paint(merge([box([850,-500,TOP+.5],[1290,-130,TOP+4]),]),STEEL,C_);paint(box([875,-478,TOP+4.2],[1265,-152,TOP+4.6]),'#59656b',C_)
 prop(merge([cylinder([1087,-85,TOP],[1087,-85,TOP+30],20,14),tube([[1087,-85,TOP],[1087,-85,1090],[1087,-110,1125],[1087,-160,1130],[1087,-205,1105]],10,10)]),'#cfd6d9',{p:[1087,-160,1100],shine:.6,hide:seeFrom.north})
 prop(merge([cylinder([1070,-310,858],[1070,-310,640],22,14),tube([[1070,-310,650],[1070,-310,560],[1070,-290,520],[1070,-240,510],[1070,-200,540],[1070,-190,600],[1070,-150,620],[1070,-25,620]],20,12),cylinder([1070,-310,690],[1070,-310,660],32,14)]),'#e8e8e4',{p:[1070,-560,500],shine:.3,hide:seeFrom.north,add:.12})
 // stove and hood
 paint(box([STOVE[0]+2,CASE,60],[STOVE[1]-2,-2,TOP-2]),'#cfd3d3',C_);paint(box([2160,CASE-8,200],[2680,CASE,700]),'#20242a',{...C_,shine:.4});paint(box([2180,CASE-34,725],[2660,CASE-22,739]),STEEL,C_);paint(box([2190,CASE-24,725],[2200,CASE,739]),STEEL,C_);paint(box([2640,CASE-24,725],[2650,CASE,739]),STEEL,C_)
 paint(box([STOVE[0]+30,PLINTH,0],[STOVE[1]-30,PLINTH+12,60]),'#33383a',C_);paint(roundBox([STOVE[0]+2,CASE-10,TOP-4],[STOVE[1]-2,-2,TOP+3],3,1),'#181b20',{...C_,shine:.5});paint(box([STOVE[0]+2,CASE-10,765],[STOVE[1]-2,CASE,TOP-5]),'#dfe2e1',C_)
 paint(box([STOVE[0]+2,HOOD.y,HOOD.z],[STOVE[1]-2,-1,HOOD.z+90]),STEEL,{...C_,shine:.25});paint(box([2310,-290,HOOD.z+90],[2530,-1,HIGH-10]),STEEL,C_)
 for(const b of BURNERS){const g=put(merge([ring([b[0],b[1],TOP+3.4],b[2],2.4),ring([b[0],b[1],TOP+3.4],b[2]*.72,2),ring([b[0],b[1],TOP+3.4],b[2]*.44,2)]),{color:'#5b6066',cast:false,shine:0,hide:seeFrom.north});g.rgb=[.05,.055,.07];burnerGlow.push(g)}
 KNOBS.forEach(x=>{const k=prop(merge([cylinder([0,0,0],[0,-24,0],20,18),box([-2.5,-28,2],[2.5,-23,22])]),'#32363b',{p:[x,CASE-120,KZ],hide:seeFrom.north,shine:.4});const m=prop(box([-1.6,-29.5,3],[1.6,-28,21]),'#f4f1e8',{p:[x,CASE-120,KZ],hide:seeFrom.north,cast:false,add:.25});paint(box([x-1.5,CASE-11,KZ+27],[x+1.5,CASE-10,KZ+36]),'#30343a',C_);knobs.push([x,k,m])})
 // fridge body and the three doors
 paint(roundBox([12,-618,55],[606,-10,1798],8,1),'#d9dfe0',{...C_,fine:60,key:'fr'});paint(box([25,-560,0],[600,-20,55]),'#2b2f33',C_)
 const leaf=(name,g)=>{doorMesh[name]=g}
 leaf('fridge',[prop(roundBox([0,-44,62],[594,0,1200],8,2),'#dfe5e6',{shine:.15}),prop(roundBox([0,-44,1206],[594,0,1790],8,2),'#dfe5e6',{shine:.15}),prop(merge([box([556,-70,700],[568,-58,1150]),box([556,-60,712],[568,-42,724]),box([556,-60,1126],[568,-42,1138]),box([556,-70,1260],[568,-58,1500]),box([556,-60,1272],[568,-42,1284]),box([556,-60,1476],[568,-42,1488])]),'#8d979b',{shine:.4})])
 const slab=(w,h,f,y0,y1)=>f.map(([a,b,c,d])=>box([a,y0,c],[b,y1,d]))
 leaf('front',[prop(box([2,0,6],[798,40,2026]),'#7b3f34',{hide:seeFrom.west}),prop(merge([...slab(800,2030,[[95,375,180,860],[425,705,180,860],[95,375,1010,1850],[425,705,1010,1850]],-7,0)]),'#8a4a3d',{hide:seeFrom.west}),prop(merge([cylinder([740,0,1040],[740,-45,1040],9,10),tube([[740,-45,1040],[640,-48,1040]],8,8),box([722,-4,960],[758,0,1090]),cylinder([740,-6,985],[740,0,985],10,12)]),'#c9a866',{shine:.6,hide:seeFrom.west}),prop(cylinder([740,-7,985],[740,-5.8,985],4,10),'#1b1512',{hide:seeFrom.west,cast:false}),prop(box([270,-5,905],[530,0,960]),'#c9a866',{shine:.5,hide:seeFrom.west})])
 const g=BACK.g.slice(0,2).map(x=>BACK.x1-x);leaf('back',[prop(merge([box([2,-42,6],[758,0,BACK.g[2]]),box([2,-42,BACK.g[3]],[758,0,2026]),box([2,-42,BACK.g[2]],[g[1],0,BACK.g[3]]),box([g[0],-42,BACK.g[2]],[758,0,BACK.g[3]]),box([370,-32,1000],[390,-8,1880])]),'#e2e0d6',{hide:seeFrom.north}),prop(box([110,0,180],[650,7,840]),'#d3d1c6',{hide:seeFrom.north}),prop(merge([cylinder([705,0,1040],[705,45,1040],9,10),tube([[705,45,1040],[605,48,1040]],8,8),box([688,0,960],[722,4,1090])]),'#b9b2a0',{shine:.5,hide:seeFrom.north})])
 doorMesh.back.push(put({p:[g[1],-22,1000,g[0],-22,1000,g[0],-22,1880,g[1],-22,1880],i:[0,1,2,0,2,3]},{color:'#7a5a38',emit:.6,cast:false,shine:0,hide:seeFrom.north}))
 put({p:[HX-60,FRONT.y0,0,HX-60,FRONT.y1,0,HX-60,FRONT.y1,2030,HX-60,FRONT.y0,2030],i:[0,1,2,0,2,3]},{color:'#5f4a2e',emit:.7,cast:false,shine:0,hide:seeFrom.west});put({p:[BACK.x0,70,0,BACK.x1,70,0,BACK.x1,70,2030,BACK.x0,70,2030],i:[0,1,2,0,2,3]},{color:'#6e5533',emit:.8,cast:false,shine:0,hide:seeFrom.north})
 fridgeGlow=put(box([40,-617,90],[600,-616,1760]),{color:'#fff1cf',emit:1.6,cast:false,shine:0})
 // hall: mat, console with the lamp, ironing board, pictures, charger
 paint(roundBox([-1440,-2290,0],[-1000,-1620,6],3,1),'#6b5a4c',{floor:true,key:'mat',shine:0,grain:[.3,.3,.3],fine:88});paint(quad(-1400,-2250,-1040,-1660,6.4),'#80705f',{floor:true,key:'mat2',shine:0,grain:[.4,.4,.4],fine:88})
 paint(roundBox([-960,-320,740],[-240,-10,765],4,1),WOODEN,{shine:.12,grain:[.004,.05,.05]});for(const s of solids)if(s.name==='console leg')paint(box(s.lo,s.hi),'#94693f');paint(box([-940,-300,690],[-260,-30,740]),'#94693f')
 put(cylinder([LAMP[0],LAMP[1],945],[LAMP[0],LAMP[1],1120],96,28),{color:'#ffdf9e',emit:1.5,cast:false,shine:0});prop(merge([cylinder([LAMP[0],LAMP[1],765],[LAMP[0],LAMP[1],785],62,24),cylinder([LAMP[0],LAMP[1],785],[LAMP[0],LAMP[1],950],13,12)]),'#8f7a55',{add:.5,p:[LAMP[0]+200,LAMP[1]-40,900]})
 prop(merge([cylinder([-780,-150,765],[-780,-150,800],70,20)]),'#5d7d8c',{p:[-780,-170,860]});prop(tube([[-800,-150,806],[-770,-140,808],[-760,-170,808]],5,6),'#d8c27a',{p:[-780,-170,860],shine:.6})
 paint(box([-860,-16,1250],[-400,-1,1800]),'#3a332c',N_);paint(box([-825,-18,1285],[-435,-16,1765]),'#b7a98c',N_);paint(box([-740,-19,1290],[-520,-18,1560]),'#6e8a93',N_)
 paint(roundBox([BOARD.x0,BOARD.y0+90,BOARD.z-25],[BOARD.x1,BOARD.y1,BOARD.z],12,2),'#7a93b5',{shine:0,grain:[.06,.06,.06]});paint(roundBox([BOARD.x0+75,BOARD.y0,BOARD.z-25],[BOARD.x1-75,BOARD.y0+130,BOARD.z-.5],12,2),'#7a93b5',{shine:0,grain:[.06,.06,.06]})
 prop(merge([tube([[-1420,-1150,12],[-1420,-560,825]],10,8),tube([[-1140,-1150,12],[-1140,-560,825]],10,8),tube([[-1400,-600,12],[-1400,-1130,825]],10,8),tube([[-1160,-600,12],[-1160,-1130,825]],10,8),tube([[-1440,-1150,12],[-1120,-1150,12]],11,8),tube([[-1440,-600,12],[-1120,-600,12]],11,8)]),'#aeb4b8',{p:[-1000,-900,400],shine:.3})
 const im=mul(move(IRON[0],IRON[1],BOARD.z),turnZ(90));ironMesh=[prop(merge([roundBox([-52,-34,4],[52,18,262],20,3),roundBox([-40,-70,40],[40,-34,66],8,2),roundBox([-40,-70,196],[40,-34,222],8,2),roundBox([-16,-92,40],[16,-66,222],10,3)]),'#4d6f9a',{p:[IRON[0]+260,IRON[1],1000],shine:.3}),prop(roundBox([-54,18,2],[54,27,258],4,2),'#cfd4d6',{p:[IRON[0]+260,IRON[1],1000],shine:.5})];ironMesh.forEach(o=>o.model=im)
 ironLamp=put(cylinder([IRON[0]+36,IRON[1]-20,BOARD.z+262],[IRON[0]+36,IRON[1]-20,BOARD.z+270],6,10),{color:'#ff5a30',emit:4,cast:false})
 prop(merge([roundBox([-500,-2440,0],[-190,-2220,5],3,2),roundBox([-190,-2430,0],[-150,-2230,150],10,3)]),'#e9e6dc',{p:[-600,-2330,100],add:.05});dock=put(box([-191.5,-2350,96],[-190,-2310,102]),{color:'#94edbd',emit:3,cast:false})
 // loose things that change every night
 for(const [kind] of LITTER){
  const shoe=c=>[prop(merge([roundBox([-140,-46,0],[140,46,22],14,2)]),'#d9d4c8'),prop(merge([roundBox([-138,-44,18],[-10,44,92],22,3),roundBox([-60,-43,16],[136,43,58],22,3)]),c)]
  const o=kind==='shoe'?shoe(['#6a4b3a','#40566e','#7a3b3b'][things.length%3]):kind==='bag'?[prop(merge([roundBox([-160,-82,0],[160,82,230],14,3),tube([[-70,-60,225],[-60,-50,290],[60,-50,290],[70,-60,225]],5,6),tube([[-70,60,225],[-60,50,290],[60,50,290],[70,60,225]],5,6)]),'#a0784c')]:kind==='toy'?[prop(merge([roundBox([-75,-45,20],[75,45,60],10,2),roundBox([-40,-40,55],[45,40,90],10,2)]),'#c0503a'),prop(merge([[-48,-55],[48,-55],[-48,43],[48,43]].map(([x,y])=>cylinder([x,y,20],[x,y+12,20],20,14))),'#25282c')]:[prop(merge([cylinder([0,0,410],[0,0,440],145,26),...[[1,1],[1,-1],[-1,1],[-1,-1]].map(([a,b])=>tube([[a*75,b*75,412],[a*125,b*125,0]],12,8)),tube([[-95,-95,210],[95,-95,210],[95,95,210],[-95,95,210]],7,6,true)]),'#b98d5a')]
  things.push(o)
 }
 kettle=[prop(merge([cylinder([0,0,2],[0,0,150],80,26),cylinder([0,0,150],[0,0,172],60,22),tube([[-70,0,110],[-108,0,150],[-118,0,170]],12,8)]),'#c94f3d',{shine:.5}),prop(tube([[-62,0,158],[-50,0,214],[50,0,214],[62,0,158]],8,8),DARK)]
 // one plain copy of the furniture that throws the moonlight's shadows, never drawn itself
 put(merge(solids.filter(s=>!/wall$|floor$|ceiling/.test(s.name)).map(s=>box(s.lo,s.hi))),{hide:()=>true})
 puddleMesh=put({p:[0,0,0],n:[0,0,1],i:[0,0,0]},{color:'#6d93b8',cast:false,shine:.9,dynamic:true,visible:false});puddleMesh.rgb=[.16,.28,.48]
 dropMesh=put(cylinder([0,0,-5],[0,0,5],4,8),{color:'#bfe0ff',emit:1.2,cast:false,visible:false});stain=put(cylinder([0,0,130.5],[0,0,131.5],150,26),{color:'#4a5f78',emit:.1,cast:false,shine:.8,visible:false})
 rays_=[['#73e9af'],['#ff7a52']].map(([tint])=>put({p:[0,0,0],i:[0,0,0]},{tint,glow:1,cast:false,dynamic:true,visible:false}))
 floorDots=['#ffd257','#5fc0a0','#3d6f86'].map(tint=>put({p:[0,0,0],i:[0,0,0]},{tint,glow:1,cast:false,dynamic:true,visible:false}))
 lightHouse()
 scene.centre=[1150,-1200,300];scene.radius=3300;scene.sun=P3.norm([.45,-.75,1.15]).map(v=>v*.42);scene.sky='#0d141f'
}
const floorAt=(x,y)=>x>-1440&&x<-1000&&y>-2290&&y<-1620?6:0
bot.ground=floorAt
/** The outline of the puddle, by marching squares on its depth, as flat triangles. */
function showWater(w){
 const n=WG.n,p=[],i=[],v=.25;w.changed=false
 const f=(a,b)=>w.h[b*n+a]
 for(let b=0;b<n-1;b++)for(let a=0;a<n-1;a++){
  const c=[[a,b],[a+1,b],[a+1,b+1],[a,b+1]],h=c.map(q=>f(...q));if(h.every(x=>x<=v))continue
  const poly=[];for(let k=0;k<4;k++){const m=(k+1)%4;if(h[k]>v)poly.push(c[k]);if((h[k]>v)!==(h[m]>v)){const t=clamp((v-h[k])/(h[m]-h[k]),.05,.95);poly.push([c[k][0]+(c[m][0]-c[k][0])*t,c[k][1]+(c[m][1]-c[k][1])*t])}}
  const o=p.length/3;for(const q of poly)p.push(WG.x+q[0]*WG.c,WG.y+q[1]*WG.c,1.2);for(let k=1;k<poly.length-1;k++)i.push(o,o+k,o+k+1)
 }
 puddleMesh.visible=i.length>0;if(i.length){const nn=new Float32Array(p.length);for(let k=2;k<nn.length;k+=3)nn[k]=1;refresh(puddleMesh.mesh,{p,n:nn,i})}
}
function showNight(){
 const N=night;lightFloor()
 for(const name in DOORS){const d=DOORS[name],m=mul(move(d.p[0],d.p[1],0),turnZ(doorTurn(d,N.open[name]))),c=onDoor(d,0,[d.w*.55,0,1000]),q={front:[c[0]+60,c[1],1000],back:[c[0],c[1]-60,1000],fridge:[c[0],c[1]-90,1000]}[name];for(const o of doorMesh[name]){o.model=m;if(o.light)o.light(q)}}
 fridgeGlow.visible=N.open.fridge>9
 BURNERS.forEach((_,k)=>{const on=N.has.burner&&N.which===k,hot=N.has.cooling&&N.cool.which===k;burnerGlow[k].rgb=on?[5,.8,.16]:hot?[.7,.12,.08]:[.05,.055,.07]})
 knobs.forEach(([x,k,m],n)=>{const a=N.has.burner&&N.which===n?N.turn:0;k.visible=m.visible=!N.touchHob;k.model=m.model=mul(move(x,CASE-10,KZ),lift(a))})
 for(const o of kettle){o.visible=N.has.kettle;const k=N.kettle.at;o.model=move(k[0],k[1],TOP+3);o.light([k[0],k[1]-120,1050])}
 ironLamp.visible=N.has.iron
 things.forEach(l=>l.forEach(o=>o.visible=false));const used=LITTER.map(l=>l[0]);for(const o of N.litter){const k=used.indexOf(o.kind);used[k]=null;for(const m of things[k]){m.visible=true;m.model=mul(move(o.c[0],o.c[1],0),turnZ(o.a));m.light([o.c[0],o.c[1],o.size[2]+15])}}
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
 extras={body:[put(roundBox([56,-15,60],[72,15,80],3,2),{color:'#2b2f33',shine:.3}),put(eye_,{color:'#8a3fb0',emit:.6,shine:.6})],lamp:put(cylinder([40,0,58],[40,0,66],9,16),{color:'#94edbd',emit:2.4,cast:false}),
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
const VIEWS={Home:{az:-61,el:33,dist:8500,at:[1000,-1330,560]},'Front door':{az:-22,el:20,dist:3300,at:[-1200,-1500,480]},Stove:{az:-78,el:14,dist:3900,at:[2200,-900,700]},'Under the sink':{az:-83,el:13,dist:2500,at:[1080,-640,230]},'From above':{az:-90,el:86,dist:7000,at:[1150,-1300,0]}}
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
 showRobot();if(night.water&&night.water.changed)showWater(night.water)
 const open=flags.view==='Under the sink'&&!flags.follow;for(const o of tagged.sinkdoor||[])o.visible=!open
 dropMesh.visible=!!night.leak;if(night.leak){const t=performance.now()/1000%1.6;dropMesh.visible=t<.35;dropMesh.model=move(1070,-262,505-Math.min(372,.5*9810*t*t))}
 if(flags.follow){const b=bodyPose(),to=[b[0],b[1],bot.z+110],e=1-Math.exp(-dt/.4);view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-flags.shown>150){flags.shown=performance.now()
  const n=Object.values(S.res);P3.stats([['Checks done',n.filter(r=>r.s!=='none').length+' of '+KINDS.length],['Findings',n.filter(r=>r.s==='alarm'||r.s==='note').length],['Time',span((night.min-(S.from||0))*60)],['Walked',(S.walked/1000).toFixed(1)+' m'],['Now',S.what]])}
}
const report=()=>({what:S.what,busy:S.busy,now:S.now,min:Math.round(night.min*10)/10,walked:Math.round(S.walked),pose:sim.pose.map(Math.round),res:Object.fromEntries(Object.entries(S.res).map(([k,v])=>[k,v.s])),bad:S.bad,legs:S.legs||0,short:S.short||0,touches:S.touches.length})
if(live){draw_();addOns();page();Object.assign(view,VIEWS.Home,{at:VIEWS.Home.at.slice(),min:400,max:12000});newNight(null,false);P3.start()}
else{night=makeNight(1);begin();P3.start()}
return {S,report,job,halt,newNight,makeNight,quickRound,manyNights,grade,stands,look,stoveView,solids,
 use(N){night=N;begin()},get night(){return night},_:{route,floorMap,flood,midOf,cellOf,outside,heatPicture,regions,contrast,G}}
})()
