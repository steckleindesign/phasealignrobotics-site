'use strict'
// Bringing the slippers: a bedroom, a person on the edge of the bed and two slippers kicked off anywhere. Loaded after play3d.js, play3d-person.js, play3d-decor.js,
// play3d-decor-bed.js, play3d-decor-living.js and play3d-figure.js.
// x along the bed, y towards the bed (it stands at y > -330), z up. mm, seconds, kg; so forces are in thousandths of a newton (mN).
// The slippers are rigid bodies that slide, tip and tumble with friction. The robot is moved by the same gait and arm solver as on the other pages.
const SLIPPERS=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,moved:shifted,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}})
const rnd=Math.random,G=9810
const add=P3.add,sub=P3.sub,scl=P3.mulS,dot=P3.dot,cross=P3.cross,len=P3.len,norm=P3.norm

// ---- the room
const BED={x0:-1000,x1:950,y0:-330,y1:1070,z:460},ROOM={x0:-1650,x1:1650,y0:-2600,y1:1090},HALL={x0:-2650,y0:-2300,y1:-750},DOOR=[-1930,-1080]
const RUG={x0:-620,x1:760,y0:-1640,y1:-400,h:8},START=[-1230,-560,-90]
const SEATED=[0,0,BED.z]
const solids=[]                                            // [x0,y0,x1,y1,z0,z1]
const solid=(lo,hi)=>{solids.push([lo[0],lo[1],hi[0],hi[1],lo[2],hi[2]]);return [lo,hi]}
const person=makePerson({pose:'sitting',seat:BED.z,at:SEATED,turn:0,shirt:'#d8b9a4',trousers:'#5b6b84',socks:'#efe9dc'})
const TOES=-628                                            // how far out the person's toes reach
const SLOT=[[132,-790],[-132,-790]]                        // where the middle of the left and the right slipper should end up; toes point to -y
const rugAt=(x,y)=>x>RUG.x0&&x<RUG.x1&&y>RUG.y0&&y<RUG.y1
/** Height of the floor: the rug has an edge that slopes over 14 mm. */
const floorAt=(x,y)=>{const d=Math.min(x-RUG.x0,RUG.x1-x,y-RUG.y0,RUG.y1-y);return d<=0?0:d>=14?RUG.h:RUG.h*d/14}
bot.ground=floorAt
const MU={wood:.55,rug:.8},FELT={wood:.35,rug:.6}          // friction of a slipper's rubber sole and of its felt upper on each floor: assumed

// ---- the slipper: 27 cm long. Its own frame: x towards the toes, y to its left, z up from the floor. Origin under its middle.
const SL=135,ZS=16,OUT=[[-135,0],[-127,22],[-100,33],[-50,33],[0,36],[50,43],[90,42],[117,31],[131,16],[135,2],[130,-15],[112,-33],[80,-46],[40,-48],[0,-42],[-50,-37],[-100,-34],[-127,-22]]
function smoothLoop(P,n){const o=[],m=P.length;for(let k=0;k<m;k++)for(let j=0;j<n;j++){const t=j/n,[a,b,c,d]=[P[(k+m-1)%m],P[k],P[(k+1)%m],P[(k+2)%m]];o.push([0,1].map(q=>.5*(2*b[q]+(c[q]-a[q])*t+(2*a[q]-5*b[q]+4*c[q]-d[q])*t*t+(3*b[q]-a[q]-3*c[q]+d[q])*t*t*t)))}return o}
const LOOP=smoothLoop(OUT,4),NL=LOOP.length                // the outline of the right slipper, from the heel along its left (inner) side to the toes and back
const ridge=x=>x<10?66:66-22*Math.pow((x-10)/85,1.4)
const cutAt=x=>{const t=clamp((x+45)/55,0,1);return (21+69*t*t*(3-2*t))*D}
/** A point of the upper: outline point k, angle th up from the sole (0) to the ridge (90 degrees). */
function upper(k,th){const [x,y]=LOOP[k],ax=clamp(x,-70,95),h=ridge(Math.max(ax,10)),u=1-Math.cos(th);return [x+(ax-x)*u,y+(0-y)*u,ZS+(h-ZS)*Math.sin(th)]}
const RIM=LOOP.map((p,k)=>p[0]<10?upper(k,cutAt(p[0])):null)
const mirror=(p,side)=>[p[0],side?p[1]:-p[1],p[2]]         // side 0: the left slipper, 1: the right one
const COM=[4,0,22]
// the points that touch things
const POINTS=[];LOOP.forEach((p,k)=>{if(k%2===0||p[0]>95)POINTS.push([p[0],p[1],0,'sole'])
 if(k%4===0){POINTS.push([p[0],p[1],ZS,'edge']);if(RIM[k])POINTS.push([...RIM[k],'rim'])}
 if(p[0]>60){const h=ridge(Math.min(p[0],95));POINTS.push([...upper(k,Math.asin(clamp(22/(h-ZS),0,1))),'toe'])}})
for(const x of [12,40,70,95])POINTS.push([x,0,ridge(x),'top'],[x,24,ridge(x)-8,'top'],[x,-26,ridge(x)-8,'top'])

// ---- rigid bodies
const slips=[0,1].map(side=>{
 const I=(m,a,b)=>m*(a*a+b*b)/12
 return {side,name:side?'right':'left',m:.15,c:[0,0,0],q:[1,0,0,0],v:[0,0,0],w:[0,0,0],R:[1,0,0,0,1,0,0,0,1],pts:POINTS.map(p=>({p:sub(mirror(p,side),COM),kind:p[3]})),loop:LOOP.map(p=>[p[0],side?p[1]:-p[1]]),
  setMass(m){this.m=m;this.inv=[1/I(m,85,45),1/I(m,270,45),1/I(m,270,85)]},still:0,asleep:false,ext:[],load:0,placed:false,note:''}
})
const turned=(s,p)=>{const R=s.R;return [R[0]*p[0]+R[3]*p[1]+R[6]*p[2],R[1]*p[0]+R[4]*p[1]+R[7]*p[2],R[2]*p[0]+R[5]*p[1]+R[8]*p[2]]}
const unturned=(s,p)=>{const R=s.R;return [R[0]*p[0]+R[1]*p[1]+R[2]*p[2],R[3]*p[0]+R[4]*p[1]+R[5]*p[2],R[6]*p[0]+R[7]*p[1]+R[8]*p[2]]}
/** A point of the slipper's own frame, in the room. */
const spot=(s,p)=>add(s.c,turned(s,sub(p,COM)))
const upOf=s=>[s.R[6],s.R[7],s.R[8]],toesOf=s=>[s.R[0],s.R[1],s.R[2]]
const headingOf=s=>Math.atan2(s.R[1],s.R[0])/D
const upright=s=>s.R[8]>.93
const wake=s=>{s.asleep=false;s.still=0}
function setR(s){const [w,x,y,z]=s.q;s.R=[1-2*(y*y+z*z),2*(x*y+w*z),2*(x*z-w*y),2*(x*y-w*z),1-2*(x*x+z*z),2*(y*z+w*x),2*(x*z+w*y),2*(y*z-w*x),1-2*(x*x+y*y)]}
const spinInv=(s,t)=>{const l=unturned(s,t);return turned(s,[l[0]*s.inv[0],l[1]*s.inv[1],l[2]*s.inv[2]])}
const speedAt=(s,r)=>add(s.v,cross(s.w,r))
function kick(s,r,J){for(let k=0;k<3;k++)s.v[k]+=J[k]/s.m;const w=spinInv(s,cross(r,J));for(let k=0;k<3;k++)s.w[k]+=w[k]}
const give=(s,r,n)=>1/s.m+dot(cross(spinInv(s,cross(r,n)),r),n)
const BALLS=[-88,-30,30,88]
let robotParts=null                                        // {chest:{o,f,l,v}, feet:[{p,v}]} while the robot is near a slipper
function contacts(s,h,list){
 const add1=(r,n,depth,mu,vs=[0,0,0],o=null,ro=null)=>{
  const t1=norm(Math.abs(n[2])<.7?cross(n,[0,0,1]):cross(n,[1,0,0])),t2=cross(n,t1),e=v=>1/(give(s,r,v)+(o?give(o,ro,v):0))
  const rel=dot(sub(speedAt(s,r),vs),n);list.push({s,r,n,t1,t2,mu,vs,o,ro,en:e(n),e1:e(t1),e2:e(t2),jn:0,j1:0,j2:0,want:Math.max(Math.min(.15*Math.max(0,depth-.3)/h,400),rel<-250?-.18*rel:0)})
 }
 const near=solids.filter(b=>s.c[0]>b[0]-190&&s.c[0]<b[2]+190&&s.c[1]>b[1]-190&&s.c[1]<b[3]+190&&s.c[2]-190<b[5]&&s.c[2]+190>b[4])
 for(const {p,kind} of s.pts){
  const r=turned(s,p),mu=kind==='sole'||kind==='edge'?MU:FELT,x=s.c[0]+r[0],y=s.c[1]+r[1],z=s.c[2]+r[2],g=floorAt(x,y)
  if(z<g+.2){let n=[0,0,1];if(g>0&&g<RUG.h){const e=2;n=norm([(floorAt(x-e,y)-floorAt(x+e,y))/(2*e),(floorAt(x,y-e)-floorAt(x,y+e))/(2*e),1])}add1(r,n,g-z,rugAt(x,y)?mu.rug:mu.wood)}
  for(const b of near)if(x>b[0]&&x<b[2]&&y>b[1]&&y<b[3]&&z>b[4]&&z<b[5]){
   const d=[x-b[0],b[2]-x,y-b[1],b[3]-y,b[5]-z,b[4]>50?z-b[4]:1e9];let k=0;d.forEach((v,j)=>{if(v<d[k])k=j})
   add1(r,[[-1,0,0],[1,0,0],[0,-1,0],[0,1,0],[0,0,1],[0,0,-1]][k],d[k],.3)
  }
 }
 const o=slips[1-s.side]
 if(Math.hypot(s.c[0]-o.c[0],s.c[1]-o.c[1])<290&&(s.side===0||o.asleep))for(const a of BALLS)for(const b of BALLS){
  const ra=turned(s,[a,0,8]),rb=turned(o,[b,0,8]),d=sub(add(s.c,ra),add(o.c,rb)),l=len(d);if(l<84&&l>1){const n=scl(d,1/l);if(o.asleep&&l<83)wake(o);add1(sub(ra,scl(n,42)),n,84-l,.4,[0,0,0],o,add(rb,scl(n,42)))}}
 if(robotParts){
  const R=robotParts
  if(R.chest){const q=R.chest;for(const {p,kind} of s.pts)if(kind==='toe'||kind==='rim'||kind==='top'){const r=turned(s,p),e=sub(add(s.c,r),q.o),f=dot(e,q.f),l=dot(e,q.l);if(f<.2&&f>-30&&Math.abs(l)<51&&e[2]>0&&e[2]<35)add1(r,q.f,-f,.5,add(q.v,cross([0,0,q.w],sub(add(s.c,r),q.m))))}}
  if(s.R[8]>.8)for(const f of R.feet){                      // a foot (a post 11 mm in radius) against the slipper's outline
   if(f.p[2]>50+s.c[2]-COM[2])continue
   const c=unturned(s,sub(f.p,s.c)),x=c[0]+COM[0],y=c[1];if(Math.abs(x)>155||Math.abs(y)>66)continue
   let best=1e9,bp=null,in_=false;const L=s.loop;for(let k=0,j=L.length-1;k<L.length;j=k++){const a=L[j],b=L[k],dx=b[0]-a[0],dy=b[1]-a[1],t=clamp(((x-a[0])*dx+(y-a[1])*dy)/(dx*dx+dy*dy),0,1),px=a[0]+dx*t,py=a[1]+dy*t,d=Math.hypot(x-px,y-py);if(d<best){best=d;bp=[px,py]}if((a[1]>y)!==(b[1]>y)&&x<dx*(y-a[1])/dy+a[0])in_=!in_}
   const pen=in_?11+best:11-best;if(pen<=0)continue
   const w=norm(in_?[x-bp[0],y-bp[1],0]:[bp[0]-x,bp[1]-y,0]);add1(turned(s,[bp[0]-COM[0],bp[1],-6]),turned(s,w),Math.min(pen,6),.3,f.v)
  }
 }
}
/** One step of the slippers. */
function physics(h){
 const list=[]
 for(const s of slips){
  if(s.ext.length)wake(s)
  if(s.asleep)continue
  s.v[2]-=G*h
  for(const e of s.ext){                                    // held by a claw, by the cord or by the mouse: a stiff spring of limited strength
   const r=turned(s,sub(e.p,COM)),w=add(s.c,r),t=e.rope?null:add(e.at,scl(sub(e.to,e.at),e.u)),v=speedAt(s,r);let F
   if(e.rope){const A=add(e.at,scl(sub(e.to,e.at),e.u)),d=sub(A,w),l=len(d),n=scl(d,1/l),va=scl(sub(e.to,e.at),1/TICK),T=l>e.rope?Math.max(0,350*(l-e.rope)+6*dot(sub(va,v),n)):0;e.T=Math.min(T,e.cap);F=scl(n,e.T)}
   else{const vt=scl(sub(e.to,e.at),1/TICK);F=[0,1,2].map(k=>e.k*(t[k]-w[k])+e.d*(vt[k]-v[k]));if(e.up)F[2]=clamp(F[2],-e.up,e.up);const l=len(F);if(l>e.cap)F=scl(F,e.cap/l);e.T=len(F);e.z=F[2];e.off=len(sub(t,w))}
   e.u=Math.min(1,e.u+h/TICK);kick(s,r,scl(F,h))
  }
  contacts(s,h,list)
 }
 for(let it=0;it<9;it++)for(const c of list){
  const {s,r,o,ro}=c,push=(n,dj)=>{const J=scl(n,dj);kick(s,r,J);if(o)kick(o,ro,scl(J,-1))},rel=n=>{let v=sub(speedAt(s,r),c.vs);if(o)v=sub(v,speedAt(o,ro));return dot(v,n)}
  let j=Math.max(0,c.jn+(c.want-rel(c.n))*c.en),d=j-c.jn;c.jn=j;if(d)push(c.n,d)
  // friction: both directions together inside one cone, so that a slipper slides equally well any way
  const m=c.mu*c.jn;let a1=c.j1-rel(c.t1)*c.e1,a2=c.j2-rel(c.t2)*c.e2;const l=Math.hypot(a1,a2);if(l>m){a1*=m/l;a2*=m/l}
  const d1=a1-c.j1,d2=a2-c.j2;c.j1=a1;c.j2=a2;if(d1||d2)push(add(scl(c.t1,d1),scl(c.t2,d2)),1)
 }
 for(const s of slips){
  if(s.asleep)continue
  const k=1-(len(s.v)<40&&len(s.w)<.6&&!s.ext.length?6:.6)*h;for(let a=0;a<3;a++){s.c[a]+=s.v[a]*h;s.w[a]*=k}
  const [w,x,y,z]=s.q,[a,b,c]=s.w.map(v=>v*h/2);s.q=[w-a*x-b*y-c*z,x+a*w+b*z-c*y,y+b*w+c*x-a*z,z+c*w+a*y-b*x];const l=Math.hypot(...s.q);s.q=s.q.map(v=>v/l);setR(s)
  if(len(s.v)<9&&len(s.w)<.08&&!s.ext.length){s.still+=h;if(s.still>.3){s.asleep=true;s.v=[0,0,0];s.w=[0,0,0]}}else s.still=0
 }
}
const SUB=2,stepAll=()=>{for(const s of slips)for(const e of s.ext)e.u=0;for(let k=0;k<SUB;k++)physics(TICK/SUB)}

// ---- a pull that friction asks for
const needed=(s,mu)=>mu*s.m*G/1000                          // newtons
const surface=s=>rugAt(s.c[0],s.c[1])?'rug':'wood'

// ---- kicking them off: thrown from the feet towards somewhere, with some spin; where they end up is worked out, not chosen
const save=()=>slips.map(s=>({m:s.m,c:s.c.slice(),q:s.q.slice(),v:s.v.slice(),w:s.w.slice()})),load=a=>slips.forEach((s,k)=>{s.setMass(a[k].m);s.c=a[k].c.slice();s.q=a[k].q.slice();s.v=a[k].v.slice();s.w=a[k].w.slice();setR(s);s.ext=[];wake(s)})
const CHAIR=[1080,-1900]
const AIMS={open:()=>[-1000+2300*rnd(),-2300+1100*rnd(),.42+.12*rnd()],chair:()=>[CHAIR[0]-60+120*rnd(),CHAIR[1]+90*rnd(),.34],wall:()=>rnd()<.5?[-1300+2100*rnd(),-2750,.5]:[1750,-1500-700*rnd(),.5],hall:()=>[-2000-350*rnd(),-1450-150*rnd(),.55],near:()=>[-700+1500*rnd(),-1000-400*rnd(),.36]}
function throwPair(){
 const m=.11+.08*rnd(),names=['open','open','chair','chair','wall','wall','hall','near'],a=names[Math.floor(rnd()*8)];let b=a;while(b===a||(b!=='open'&&rnd()<.2))b=names[Math.floor(rnd()*8)]
 slips.forEach((s,k)=>{
  const to=AIMS[k?b:a](),x=k?-132:132,T=to[2],yaw=(-90+30*(rnd()-.5))*D
  s.setMass(m);s.c=[x,-600,130+40*rnd()];s.q=[Math.cos(yaw/2),0,0,Math.sin(yaw/2)];setR(s)
  s.v=[(to[0]-x)/T*.92,(to[1]+600)/T*.92,G*T/2-100/T];const roll=(rnd()<.6?1:.25)*(rnd()-.5)*22;s.w=add(turned(s,[roll,(rnd()-.5)*7,0]),[0,0,(rnd()-.5)*12]);s.ext=[];s.placed=false;s.note='';wake(s)
 })
}
const roomy=s=>{const p=s.c;return p[2]<90&&((p[0]>ROOM.x0+40&&p[0]<ROOM.x1-40&&p[1]>ROOM.y0+40&&p[1]<-420)||(p[0]>HALL.x0+60&&p[0]<=ROOM.x0+40&&p[1]>HALL.y0+60&&p[1]<HALL.y1-60))&&(Math.abs(p[0])>330||p[1]<-800)}
/** Tries throws out of sight until one leaves both slippers on the floor, apart, and (mostly) at least one the wrong way up; then plays that one. */
function kickOff(now){
 const awkward=rnd()<.7;let best=null
 for(let n=0;n<24;n++){
  throwPair();const start=save();for(let t=0;t<3.2&&!slips.every(s=>s.asleep);t+=TICK)stepAll()
  if(!slips.every(s=>s.asleep&&roomy(s))||Math.hypot(slips[0].c[0]-slips[1].c[0],slips[0].c[1]-slips[1].c[1])<550)continue
  const end=save();best={start,end};if(!awkward||!slips.every(upright))break
 }
 if(!best){best={start:null,end:save()};slips.forEach((s,k)=>{s.c=[k?-600:700,-1500+300*k,24];s.q=[.8,0,0,.6];setR(s);wake(s)});best.end=save();best.start=best.end}
 load(now?best.end:best.start);for(const s of slips){s.placed=false;s.note=''}
}

// ---- where the robot can go. Things on the floor as rectangles: [cx, cy, heading, half length, half width]
const low=()=>solids.filter(b=>b[4]<112).map(b=>[(b[0]+b[2])/2,(b[1]+b[3])/2,0,(b[2]-b[0])/2,(b[3]-b[1])/2])
let fixed=[]
const slipRect=s=>[s.c[0],s.c[1],headingOf(s),SL+3,upright(s)?47:52]
const things=(skip,feet=30)=>[...fixed,...slips.filter(s=>s!==skip).map(slipRect),...[1,-1].map(k=>[k*132,-520,0,45+feet,108+feet])]
const away=(p,r)=>{const c=Math.cos(r[2]*D),s=Math.sin(r[2]*D),dx=p[0]-r[0],dy=p[1]-r[1],a=Math.abs(c*dx+s*dy)-r[3],b=Math.abs(-s*dx+c*dy)-r[4];return Math.hypot(Math.max(a,0),Math.max(b,0))+Math.min(0,Math.max(a,b))}
const clearance=(p,T)=>{let d=1e9;for(const r of T)d=Math.min(d,away(p,r));return d}
const BODY=[138,-142,122]                                   // how far the standing robot reaches forward, back and to each side
/** Can the robot stand at a pose? margin: space kept round it. */
function fits(pose,T,margin=6){
 const pts=[];for(const x of [BODY[0]+margin,60,-60,BODY[1]-margin])for(const y of [BODY[2]+margin,40,-40,-BODY[2]-margin])pts.push(toWorld(pose,[x,y]))
 for(const r of T){
  if(Math.hypot(r[0]-pose[0],r[1]-pose[1])>r[3]+r[4]+290)continue
  for(const p of pts)if(away(p,r)<0)return false
  for(const [x,y] of [[1,1],[1,-1],[-1,1],[-1,-1],[0,1],[0,-1],[1,0],[-1,0],[.5,1],[.5,-1],[-.5,1],[-.5,-1]]){const q=toBody(pose,toWorld([r[0],r[1],r[2]],[x*r[3],y*r[4]]));if(q[0]<BODY[0]+margin&&q[0]>BODY[1]-margin&&Math.abs(q[1])<BODY[2]+margin)return false}
 }
 return true
}
const CELL=45,GX=Math.ceil((ROOM.x1-HALL.x0)/CELL),GY=Math.ceil((-330-ROOM.y0)/CELL)
const cellAt=p=>[clamp(Math.floor((p[0]-HALL.x0)/CELL),0,GX-1),clamp(Math.floor((p[1]-ROOM.y0)/CELL),0,GY-1)],midOf=(i,j)=>[HALL.x0+(i+.5)*CELL,ROOM.y0+(j+.5)*CELL]
/** How far the robot has to walk to get to any place: a function of a point, 1e9 where it cannot go. */
function walks(){const g=way(sim.pose,null,things());return p=>{const [i,j]=cellAt(p);let d=1e9;for(let y=Math.max(0,j-1);y<=Math.min(GY-1,j+1);y++)for(let x=Math.max(0,i-1);x<=Math.min(GX-1,i+1);x++)d=Math.min(d,g[y*GX+x]);return d*CELL}}
/** Shortest way across the floor from a to b keeping `rad` from everything (less close to both ends): a list of points, or null. */
function way(a,b,T,rad=185){
 const all=!b;if(all)b=a
 const N=GX*GY,g=new Float32Array(N).fill(1e9),from=new Int32Array(N).fill(-1),done=new Uint8Array(N),open=[],[bi,bj]=cellAt(b),[ai,aj]=cellAt(a),room=new Float32Array(N).fill(-1e3)
 const cost=n=>{if(room[n]===-1e3){const p=midOf(n%GX,Math.floor(n/GX));room[n]=clearance(p,T)}const c=room[n];if(c>=rad+60)return 1;if(c>=rad)return 1.4
  const p=midOf(n%GX,Math.floor(n/GX)),e=Math.min(Math.hypot(p[0]-a[0],p[1]-a[1]),Math.hypot(p[0]-b[0],p[1]-b[1]));return e<420&&c>126?5:e<130&&c>60?12:0}
 const push=(n,f)=>{open.push([f,n]);let k=open.length-1;while(k){const q=k-1>>1;if(open[q][0]<=open[k][0])break;[open[q],open[k]]=[open[k],open[q]];k=q}}
 const pop=()=>{const t=open[0],l=open.pop();if(open.length){open[0]=l;let k=0;for(;;){let c=2*k+1;if(c>=open.length)break;if(c+1<open.length&&open[c+1][0]<open[c][0])c++;if(open[k][0]<=open[c][0])break;[open[c],open[k]]=[open[k],open[c]];k=c}}return t}
 const s=aj*GX+ai,t=bj*GX+bi;g[s]=0;push(s,0)
 while(open.length){
  const [,n]=pop();if(done[n])continue;done[n]=1;if(n===t&&!all)break
  const i=n%GX,j=Math.floor(n/GX)
  for(const [di,dj,l] of [[1,0,1],[-1,0,1],[0,1,1],[0,-1,1],[1,1,1.414],[1,-1,1.414],[-1,1,1.414],[-1,-1,1.414]]){
   const x=i+di,y=j+dj;if(x<0||y<0||x>=GX||y>=GY)continue;const m=y*GX+x;if(done[m])continue;const c=m===t?1:cost(m);if(!c)continue
   const d=g[n]+l*c;if(d<g[m]){g[m]=d;from[m]=n;push(m,all?d:d+Math.hypot(x-bi,y-bj))}
  }
 }
 if(all)return g
 if(!done[t])return null
 const pts=[];for(let n=t;n!==s&&n>=0;n=from[n])pts.push(midOf(n%GX,Math.floor(n/GX)));pts.reverse();if(pts.length)pts[pts.length-1]=b.slice(0,2);else pts.push(b.slice(0,2))
 // straighten: skip points while the straight line keeps clear
 const out=[];let p=a.slice(0,2),k=0
 const free=(u,v)=>{const l=Math.hypot(v[0]-u[0],v[1]-u[1]),q=Math.ceil(l/40);for(let e=0;e<=q;e++){const w=[u[0]+(v[0]-u[0])*e/q,u[1]+(v[1]-u[1])*e/q],end=Math.min(Math.hypot(w[0]-a[0],w[1]-a[1]),Math.hypot(w[0]-b[0],w[1]-b[1]));if(clearance(w,T)<(end<200?Math.min(rad,Math.max(60,Math.min(clearance(u,T),clearance(v,T)))):rad))return false}return true}
 while(k<pts.length){let m=k;for(let q=Math.min(pts.length-1,k+60);q>k;q--)if(free(p,pts[q])){m=q;break}out.push(pts[m]);p=pts[m];k=m+1}
 out.length_=g[t]*CELL;return out
}

// ---- standing so that the front left claw is where it has to be
const GRIPP=[65.2,0,12],LEAN=P3.leanFor(0,legs.map((_,i)=>home(i)))
const PARKQ=[65,104,-60],PARK=[49.6,0,104.3],HOOK=[99,0,16],CORD=150        // the clip's peg on the tray, where the cord is tied to the front of the body, and its length
/** The pose from which the claw is at p (room) when p has to be at b, seen from the middle of the standing robot, and the robot heads for a. */
const poseFor=(p,a,b)=>{const w=toWorld([0,0,a],b);return [p[0]-w[0],p[1]-w[1],a]}
const canReach=(b,z,claw=60)=>P3.reach(0,[b[0]-LEAN[0],b[1]-LEAN[1],z-set.height],GRIPP,claw,-90,-150,-8)
const ABOVE=[[0,34],[14,34],[26,34],[36,30],[0,24],[14,24],[26,24],[0,16],[14,16]]                         // where the claw waits over p before it closes on it: forward, up
const aboveOf=(b,z)=>ABOVE.find(o=>canReach([b[0]+o[0],b[1]],z+o[1]))
const FEET=legs.map((_,i)=>home(i))
/** Is the standing robot clear of the slipper it is about to take hold of? */
function ownClear(pose,s,m){
 for(const {p} of s.pts){const b=toBody(pose,add(s.c,turned(s,p)));if(b[0]<98+m&&b[0]>-90&&Math.abs(b[1])<54+m)return false;for(const f of FEET)if(Math.hypot(b[0]-f[0],b[1]-f[1])<15+m)return false}
 for(const f of FEET){const w=toWorld(pose,f),l=unturned(s,[w[0]-s.c[0],w[1]-s.c[1],0]);if(Math.abs(l[0])<SL&&Math.abs(l[1])<45)return false}
 return true
}
const CLIPAT=[[128,5],[138,5],[132,20],[142,20],[148,35],[152,50],[158,40],[152,65]]
/** The cheapest place to stand for taking hold of p from the side `u` (a heading, pointing away from the slipper), or null. */
function standFor(p,u,spots,T,s,own=5,test=null,tight=false){
 let best=null;const me=sim.pose
 for(const da of tight?[0,-15,15,-30,30,-45,45,-60,60,-75,75,-90,90,-105,105,-125,125]:[0,-15,15,-30,30,-45,45,-60,60])for(const b of spots){
  const a=u+180+da,pose=poseFor(p,a,b);let c=Math.hypot(pose[0]-me[0],pose[1]-me[1])+4*Math.abs(da);c+=spots.indexOf(b)*40;if(best&&c>=best.cost)continue
  const z=p[2]-floorAt(pose[0],pose[1]);if(!canReach(b,z)||!aboveOf(b,z)||!ownClear(pose,s,own)||!fits(pose,T,tight?1:5))continue
  if(test&&!test(pose))continue
  const q=(tight?[-150,-100,-55]:[-150]).map(x=>toWorld(pose,[x,0])).find(q=>fits([q[0],q[1],a],T,tight?2:8));if(!q)continue
  best={pose,pre:[q[0],q[1],a],cost:c}
 }
 return best
}

// ---- things the page shows and the routine shares
const state={busy:false,time:0,what:'Waiting',stage:-1,k:null,said:'',stuck:false,meddled:false,peak:0,log:[],tries:0}
const say=t=>{const e=$('#task');if(state.said!==t){state.said=t;if(e)e.textContent=t}}
const clip={state:'park',k:0,p:null,rope:null}             // park: on its peg; claw: held; on: biting slipper k at point p
const grip={on:false,k:0,ext:null}
const pull=()=>clip.rope?clip.rope.T/1000:grip.on?grip.ext.T/1000:0
const clawAt=()=>at(P3.legFrames()[0][2],GRIPP),hookAt=()=>at(P3.robotBase(),HOOK)
function holdOn(k,p){const w=clawAt();grip.on=true;grip.k=k;grip.ext={p,at:w,to:w,u:0,k:420,d:9,cap:4000,up:1000,T:0,z:0,off:0};slips[k].ext.push(grip.ext)}
const letGo=()=>{if(!grip.on)return;const s=slips[grip.k];s.ext=s.ext.filter(e=>e!==grip.ext);grip.on=false}
function clipOn(k,p){const w=hookAt();clip.state='on';clip.k=k;clip.p=p;clip.rope={p,at:w,to:w,u:0,rope:CORD,cap:4000,T:0};slips[k].ext.push(clip.rope)}
const clipOff=()=>{if(clip.state==='on'){const s=slips[clip.k];s.ext=s.ext.filter(e=>e!==clip.rope);clip.rope=null}}
const clipPos=()=>clip.state==='park'?at(P3.robotBase(),PARK):clip.state==='claw'?clawAt():spot(slips[clip.k],clip.p)

// ---- routines
/** Walk along a way to a pose, facing where it goes, and look again every second in case something was moved. */
function* go(to,T,top=95){
 for(let n=0;n<40;n++){
  const w=way(sim.pose,to,T());if(!w)return false
  let t=0,k=0
  while(k<w.length&&t<1.2){
   const last=k===w.length-1,p=w[k],d=Math.hypot(p[0]-sim.pose[0],p[1]-sim.pose[1])
   if(d<(last?8:35)){k++;continue}
   const a=Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D,far=d>170||!last,want=far?a:to[2],da=wrap(want-sim.pose[2]),v=Math.min(top,d*2.4+8)*(far?Math.max(0,Math.cos(clamp(da*1.3,-90,90)*D)):1),e=(a-sim.pose[2])*D
   sim.order=P3.rein([v*Math.cos(e),v*Math.sin(e),clamp(da*2.2,-55,55)]);t+=TICK;yield
  }
  if(k>=w.length){yield* P3.walk(to,60,4,2.5);return true}
 }
 return false
}
/** Lift the front left foot off to use it as an arm, with the body leaning to exactly where the plan put it. */
function* armUp(pose){yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(pose,LEAN)));yield* P3.wait(.12)}
const reachTo=(p,claw,lo=-150,hi=-8)=>P3.reach(0,back(P3.robotBase(),p),GRIPP,claw,-90,lo,hi)
/** Arm to a point in the room. */
function* handTo(p,claw,rate=170){const q=reachTo(p,claw);if(!q)return false;yield* P3.armVia(q,rate);return true}
/** Arm to a place just above p, wherever above it the arm can get to. */
function* handOver(p,claw){const M=P3.robotBase();for(const o of ABOVE){const q=add(p,[M[0]*o[0],M[1]*o[0],o[1]]);if(reachTo(q,claw))return yield* handTo(q,claw)}return false}
/** Arm in a straight line to a point (the joints are solved again at every step); stops where it cannot reach further. */
function* handLine(p,claw,speed=90){
 const a=clawAt(),L=len(sub(p,a)),T=Math.max(.1,L/speed),c0=sim.arm.q[3];let ok=true
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=reachTo(add(a,scl(sub(p,a),u)),c0+(claw-c0)*u);if(q&&Math.max(...q.slice(0,3).map((v,k)=>Math.abs(v-sim.arm.q[k])))<9)sim.arm={...sim.arm,q};else ok=false;yield}
 return ok
}
const outward=(s,p)=>{const w=turned(s,sub(p,COM));return w}
// places on the slipper: the rim (stands up, so the claw closes on it from above) and the edge of the sole
const rimSpots=s=>LOOP.map((p,k)=>RIM[k]&&p[0]<-18&&k%3===0?{p:mirror(RIM[k],s.side),n:mirror([p[0]<-105?(p[0]+100)/25:0,p[1]/40,0],s.side),heel:Math.abs(p[1])<13&&p[0]<-100}:null).filter(Boolean)
const HEEL=[...RIM[0]]
const edgeSpots=s=>LOOP.map((p,k)=>k%3===0?{p:mirror([p[0],p[1],ZS/2],s.side),n:mirror([p[0]<-105?(p[0]+100)/25:p[0]>95?(p[0]-90)/30:0,p[1]/40,0],s.side)}:null).filter(Boolean)
const flat=v=>Math.atan2(v[1],v[0])/D
function hitchAt(k,heelOnly,tight=false,test=null){                              // where to clip on, and where to stand for it
 const s=slips[k],T=things(s),far=walks();let best=null
 const list=heelOnly?[{p:HEEL,n:[-1,0,0]}]:upright(s)?[{p:HEEL,n:[-1,0,0]},...rimSpots(s)]:edgeSpots(s)
 for(const g of list){
  const w=spot(s,g.p);if(w[2]>112)continue
  const n=turned(s,g.n);if(Math.hypot(n[0],n[1])<.45)continue
  const st=standFor(w,flat(n),CLIPAT,T,s,tight?2:5,test,tight);if(!st)continue
  const l=far(st.pre);if(l>1e8)continue
  const cost=l+st.cost*.2+(g.p===HEEL?-250:0)+rnd()*500*(s.misses||0);if(!best||cost<best.cost)best={...st,p:g.p,cost}
 }
 return best||(tight||heelOnly?null:hitchAt(k,false,true,test))
}
function* toStand(st,s,text){
 say(text);state.what='Walking to it'
 if(!(yield* go(st.pre,()=>things())))return false
 yield* P3.walk(st.pose,55,2.5,1.2);return true
}
const moved=(s,c)=>Math.hypot(s.c[0]-c[0],s.c[1]-c[1])>25
function* plant(){if(sim.arm){letGo();yield* P3.plantLeg()}}
function* parkClip(){if(clip.state!=='claw')return;yield* P3.armVia([PARKQ[0],PARKQ[1]-6,PARKQ[2]+6,15],190);yield* P3.arm([...PARKQ,15],120);clip.state='park';yield* P3.arm([...PARKQ,40],200)}
function* hitch(k,st){
 const s=slips[k],was=s.c.slice()
 if(!(yield* toStand(st,s,'Walking to the '+s.name+' slipper.')))return false
 if(moved(s,was))return false
 state.what='Clipping on the cord';say('Standing on three feet. Its claw takes the clip and puts it on the slipper’s '+(st.p===HEEL?'heel':upright(s)?'rim':'edge')+'.')
 yield* armUp(st.pose);yield* P3.armVia([...PARKQ,40],210);yield* P3.arm([...PARKQ,15],200);clip.state='claw'
 const w=spot(s,st.p);if(!(yield* handOver(w,15))){state.log.push('hover '+back(P3.robotBase(),w).map(Math.round));yield* parkClip();yield* plant();return false}
 yield* handLine(add(w,[0,0,3]),15,80);if(len(sub(clawAt(),spot(s,st.p)))>16){state.log.push('down '+back(P3.robotBase(),w).map(Math.round)+' '+Math.round(len(sub(clawAt(),spot(s,st.p)))));yield* parkClip();yield* plant();return false}
 clipOn(k,st.p);yield* P3.wait(.15);yield* handLine(add(clawAt(),[0,0,32]),50,110);yield* plant();return true
}
function* unhitch(){
 if(clip.state!=='on')return true
 const s=slips[clip.k];let why='';state.what='Taking the clip off';say('Taking the clip off.')
 for(let n=0;n<7;n++){
  why='';const w=spot(s,clip.p),u=flat(sub(sim.pose.slice(0,2).concat(0),[w[0],w[1],0])),T=things(s);let st=null
  for(const b of CLIPAT)for(const da of [0,15,-15,30,-30,50,-50,70,-70,90,-90]){const pose=poseFor(w,u+180+da,b);const z=w[2]-floorAt(pose[0],pose[1]);if(!canReach(b,z)||!aboveOf(b,z)||!ownClear(pose,s,3)||!fits(pose,T,2))continue;const c=Math.hypot(pose[0]-sim.pose[0],pose[1]-sim.pose[1])+3*Math.abs(da);if(!st||c<st.c)st={pose,c}}
  if(!st){                                                 // it lies badly for the claw: pull it a little further, so that it settles another way
   why='no stand';const b=[[-130,0],[-100,80],[-100,-80],[-60,110],[-60,-110]].map(q=>toWorld(sim.pose,[q[0]*(1+n*.25),q[1]*(1+n*.25)])).filter(q=>fits([q[0],q[1],sim.pose[2]],T,2));if(!b.length)break
   yield* tow([b[n%b.length]],60);state.what='Taking the clip off';continue
  }
  yield* P3.walk(st.pose,55,3,1.5);yield* armUp(st.pose);const p=spot(s,clip.p)
  if((yield* handOver(p,50))&&(yield* handLine(add(p,[0,0,3]),50,100))){yield* P3.arm([...sim.arm.q.slice(0,3),15],200);clipOff();clip.state='claw';yield* handLine(add(p,[0,0,34]),15,100);yield* parkClip();yield* plant();return true}
  why='hand';yield* plant()
 }
 state.helped=(state.helped||0)+1                                // it needs a hand here: once is all right, then it goes on by itself
 if(state.helped>1)s.note='The clip is on the '+s.name+' slipper in a place the claw cannot get to. Take it off by hand and hang it back on its peg.'
 else{state.what='Asking for help';say('The clip sits under the '+s.name+' slipper, where the claw cannot get to it. Could you take it off and hang it back on its peg? Then it goes on.');yield* P3.wait(6)}
 if(clip.state!=='on')return true
 clipOff();clip.state='park';state.log.push('clip off without reach: '+[how(s),...back(P3.robotBase(),spot(s,clip.p)).map(Math.round),why]);return true
}
/** Walk backwards along a list of points with the slipper on the cord, facing it all the way. False when it will not come. */
function* tow(pts,top=80,until=null,line=null){
 const s=slips[clip.k];let hard=0;state.what='Pulling, walking backwards'
 for(let k=0;k<pts.length;k++){
  let last=1e9,slow=0
  for(let n=0;;n++){
   if(clip.state!=='on')return false
   if(until&&until()){k=pts.length;break}
   const end=k===pts.length-1,p=end&&line!==null?[line-clamp((s.c[0]-line)*.9,-95,95),pts[k][1]]:pts[k],c=spot(s,clip.p),d=Math.hypot(p[0]-sim.pose[0],p[1]-sim.pose[1]);if(d<(end?5:45))break
   const want=flat([c[0]-sim.pose[0],c[1]-sim.pose[1],0]),da=wrap(want-sim.pose[2]),v=Math.min(top,d*2.4+8)*(Math.abs(da)>50?.25:1),e=(Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D-sim.pose[2])*D
   const T=clip.rope.T;state.peak=Math.max(state.peak,T/1000);hard=T>3800?hard+TICK:Math.max(0,hard-TICK)
   if(hard>.7){sim.order=[0,0,0];yield* P3.wait(.2);return false}
   const f=T>3300?.15:1;sim.order=P3.rein([v*f*Math.cos(e),v*f*Math.sin(e),clamp(da*2.2,-45,45)])
   if(d<last-.02){last=d;slow=0}else if((slow+=TICK)>6)return false
   yield
  }
 }
 sim.order=[0,0,0];while(!P3.still())yield;return true
}
/** Somewhere near with room all round, to pull a slipper out to. */
function openSpot(p,T,far=false){
 let best=null
 for(let j=0;j<GY;j++)for(let i=0;i<GX;i++){const q=midOf(i,j),d=Math.hypot(q[0]-p[0],q[1]-p[1])+(far?500*rnd():0);if(d<330||(best&&d>best.d)||(Math.abs(q[0])<620&&q[1]>-1250)||clearance(q,T)<(far?270:330)||(far&&(Math.abs(q[0])<650||q[1]<-2150)))continue;best={q,d}}
 return best&&best.q
}
const onRug=(s,m=150)=>s.c[0]>RUG.x0+m&&s.c[0]<RUG.x1-m&&s.c[1]>RUG.y0+m&&s.c[1]<RUG.y1-m
function rugSpot(T){let best=null;for(let j=0;j<GY;j++)for(let i=0;i<GX;i++){const q=midOf(i,j);if(!rugAt(...q)||clearance(q,T)<215)continue;const d=Math.hypot(q[0]-70,q[1]+1150);if(!best||d<best.d)best={q,d}}return best&&best.q}
/** Pull a slipper out into the open, or (toRug) onto the rug. */
function* dragOut(k,toRug,far=false){
 const s=slips[k],T0=things(s),goal=far?openSpot(s.c,T0,true):null;let st=null
 if(goal){                                                  // well away from the line to the feet: take hold on a side from which there is a way there
  const g=way(goal,null,[...T0,slipRect(s)],190),free=q=>{const [i,j]=cellAt(toWorld(q,[-130,0]));return g[j*GX+i]<1e8};st=hitchAt(k,false,false,free)
 }
 if(!st)st=hitchAt(k,false);if(!st){s.noway=(s.noway||0)+1;state.later=k;state.k=null;return s.noway>2?'It cannot find a place to stand and take hold of the '+s.name+' slipper.':null}
 if(!(yield* hitch(k,st))){missed(s);return s.note||null}
 say(far?'From there it cannot be pulled straight to the feet. Pulling the '+s.name+' slipper to a better place first.':toRug?'On bare wood it slides along instead of tipping over. Pulling the '+s.name+' slipper onto the rug, where its sole grips.':'No room to work there. Pulling the '+s.name+' slipper out into the open.')
 const back1=toWorld(sim.pose,[-120,0]),T=things(s),to=toRug?rugSpot(T):goal||openSpot(back1,T),w=to&&way(back1,to,[...T,slipRect(s)],200)
 const ok=yield* tow(w?[back1,...w]:[toWorld(sim.pose,[-330,0])],75,toRug?()=>onRug(s):null)
 yield* unhitch();yield* backOff(90)
 if(!ok){s.fails=(s.fails||0)+1;s.misses=(s.misses||0)+.5;if(s.fails>4)return 'The '+s.name+' slipper is wedged: it would take more pull than Nanobot has.'}
 return null
}
const missed=s=>{s.misses=(s.misses||0)+1;if(s.misses>5)s.note='It could not get hold of the '+s.name+' slipper.'}
function* backOff(d){const p=toWorld(sim.pose,[-d,0]);if(fits([p[0],p[1],sim.pose[2]],things(null,0),0))yield* P3.walk([p[0],p[1],sim.pose[2]],70,6,4)}
/**
 * Where to stand to turn slipper k over, and which part of it to take. Nanobot stands at the heel or at the toes, looking along the slipper, takes one edge
 * of the sole and swings its arm sideways over the top: sideways the arm moves much further than forwards.
 */
const SWING={left:[[150,-20],[154,-14],[158,-8],[158,2],[162,2],[164,10],[168,12]],right:[[150,116],[154,110],[158,104],[158,92],[162,94],[164,84],[168,80]]}
function tipAt(k,why){
 const s=slips[k],T=things(s),up=upOf(s),side=up[2]>-.8&&Math.hypot(up[0],up[1])>.5,walk=walks(),ax=toesOf(s);let best=null
 for(const g of edgeSpots(s)){
  const e=Math.sign(g.p[0]);if(Math.abs(g.p[0])<35||Math.abs(g.p[0])>124||Math.abs(g.p[1])<14)continue
  const w=spot(s,g.p),n=turned(s,[0,Math.sign(g.p[1]),0]),l0=Math.hypot(ax[0],ax[1]);if(w[2]>104||w[2]<20||l0<.6)continue
  const across=[-ax[1]/l0,ax[0]/l0],dir=side?-Math.sign(up[0]*across[0]+up[1]*across[1]):-Math.sign(n[0]*across[0]+n[1]*across[1]),b=[across[0]*dir,across[1]*dir]        // which way the edge has to go over
  if(side&&w[2]<s.c[2]+8){why&&why('low edge');continue}
  if(clearance([s.c[0]+b[0]*85,s.c[1]+b[1]*85],T)<55){why&&why('no room');continue}
  const u=flat([ax[0]*e,ax[1]*e,0]),a=(u+180)*D,left=-Math.sin(a)*b[0]+Math.cos(a)*b[1]>0
  const st=standFor(w,u,left?SWING.left:SWING.right,T,s,2,pose=>{                  // the whole swing has to be within reach, at the height the edge will have
   for(let x=0;x<=100;x+=25){const c=toBody(pose,[w[0]+b[0]*x,w[1]+b[1]*x]);if(!canReach(c,Math.max(w[2]-floorAt(w[0],w[1]),62+30*Math.sin(Math.min(1,x/60)*Math.PI/2)),20))return false}return true});if(!st){why&&why('stand '+e+' '+Math.round(w[2]));continue}
  const l=walk(st.pre);if(l>1e8){why&&why('way');continue}
  const cost=l*.4+st.cost+Math.abs(g.p[0])*(side?10:2)+(left?80:0)+rnd()*500*(s.flips||0);if(!best||cost<best.cost)best={...st,p:g.p,cost,b,side,left}
 }
 return best
}
/** Turn it right way up: take an edge, lift it, and swing it over. */
function* flip(k){
 const s=slips[k];if(s.R[8]>-.8&&!rugAt(s.c[0],s.c[1])&&(s.flips||0)>2&&(s.rugs||0)<2){s.rugs=(s.rugs||0)+1;return yield* dragOut(k,true)}
 const best=tipAt(k);if(!best)return yield* dragOut(k);
 const was=s.c.slice();if(!(yield* toStand(best,s,'The '+s.name+' slipper is '+how(s)+'. Walking round to turn it over.')))return null
 if(moved(s,was))return null
 state.what='Turning it over';say('Lifting one edge of the '+s.name+' slipper’s sole and swinging it over, so that it rolls onto its sole.')
 yield* armUp(best.pose);const w=spot(s,best.p),base=floorAt(w[0],w[1]),z0=w[2]-base
 if(yield* handOver(w,60)){
  yield* handLine(w,60,90);yield* P3.arm([...sim.arm.q.slice(0,3),20],220);holdOn(k,best.p);yield* P3.wait(.1);state.lift=0
  // upside down: first lift the edge, nearly straight up. Then, sole on edge, only push sideways and let the edge rise and fall as it wants.
  const L=(sim.leanAim||[0,0]).slice(),span=134;let bad=0,x=0,z=z0,up_=!best.side
  for(;x<span&&bad<.25;){
   if(sim.leanAim&&!best.left)sim.leanAim=[L[0],L[1]-22*clamp((x-30)/50,0,1)]                                   // swinging to the right it can lean along as well and still stand safely
   if(up_){z+=75*TICK;x+=20*TICK;if(z>91)up_=false}
   else{x+=clamp(60+9*x,60,400)*TICK;const e=spot(s,best.p)[2]-base-z;z+=clamp(e+(x<12?1:s.R[8]>-.02?-2.2:0),-500*TICK,500*TICK)}      // once the sole is past upright, lean on it a little
   const q=reachTo([w[0]+best.b[0]*x,w[1]+best.b[1]*x,base+z],20)
   if(q&&Math.max(...q.slice(0,3).map((v,j)=>Math.abs(v-sim.arm.q[j])))<9)sim.arm={...sim.arm,q};else bad+=TICK
   yield
  }
  letGo();yield* P3.arm([...sim.arm.q.slice(0,3),60],300);if(sim.leanAim)sim.leanAim=L;yield* handLine(add(clawAt(),[0,0,20]),60,120);yield* P3.wait(.5)
 }else state.log.push('flip: no way down to the edge')
 yield* plant();yield* backOff(60);s.flips=(s.flips||0)+1;state.flips=(state.flips||0)+1
 return !upright(s)&&s.flips>9?'Nanobot could not turn the '+s.name+' slipper over.':null
}
const LANEY=[-1960,-1860,-1720,-1600],STAGE=-930                 // where it lines up with the slot, and where it stops, short of the person's toes
/** A way to pull slipper k so that it arrives heel first in line with its slot. */
function towWay(k,from=sim.pose){
 const s=slips[k],T=things(s),x=SLOT[k][0];let best=null
 for(const y of LANEY){
  let ok=true;for(let v=y;v<=STAGE;v+=60)if(clearance([x,v],T)<(v>-900?150:172))ok=false
  if(!ok)continue
  // it must come to the line from the side: coming from the feet it would have to turn back on the slipper trailing behind it
  const all=[...T,slipRect(s)]
  const h=spot(s,HEEL),hx=h[0]-from[0],hy=h[1]-from[1],hl=Math.hypot(hx,hy)
  for(const side of [0,1,-1]){
   const via=[x+side*440,y-70],to=side?via:[x,y];let w=way(from,to,all,205)
   if(!w){                                                  // over the place where the slipper lies now is all right too, as long as the robot does not start by walking into it
    w=way(from,to,T,190);if(!w)continue
    const e=w[0],l=Math.hypot(e[0]-from[0],e[1]-from[1]);if(((e[0]-from[0])*hx+(e[1]-from[1])*hy)/(l*hl)>.2)continue
   }
   if(side){let free=true;for(let u=0;u<=1;u+=.1)if(clearance([via[0]+(x-via[0])*u,via[1]+(y-via[1])*u],T)<180)free=false;if(!free)continue;const n=w.length_;w.push([x,y]);w.length_=n+440}
   const p=w.length>1?w[w.length-2]:from,d=Math.hypot(x-p[0],y-p[1]);if(p[1]-y>.3*d)continue
   const c=w.length_+(y+1960)*2;if(!best||c<best.cost){best=w;best.cost=c}
  }
 }
 return best&&[...best,[x,STAGE]]
}
const slotError=k=>{const s=slips[k],p=spot(s,[0,0,0]);return {mm:Math.hypot(p[0]-SLOT[k][0],p[1]-SLOT[k][1]),deg:Math.abs(wrap(headingOf(s)+90)),dx:p[0]-SLOT[k][0],dy:p[1]-SLOT[k][1]}}
const good=k=>{const e=slotError(k);return upright(slips[k])&&e.mm<45&&e.deg<12}
/** Beside the foot, only a few centimetres off its spot, and already pushed once: good enough when there is no room to take hold of it again. */
const near=k=>{const s=slips[k],e=slotError(k);return s.shoves>0&&upright(s)&&e.mm<75&&e.deg<18}
/** Behind the toes of the slipper: push it heel first to its place, steering by which way it pushes. */
function* shove(k){
 const s=slips[k],x0=SLOT[k][0],y0=SLOT[k][1];state.what='Pushing it into place';say('Walking round to the toes, to push the '+s.name+' slipper the last bit. The slipper stays between Nanobot and the feet.')
 const h0=headingOf(s)+180,toe=spot(s,[SL,0,0]),pre=toWorld([toe[0],toe[1],h0],[-190,9])
 if(!(yield* go([pre[0],pre[1],h0],()=>things()))){state.log.push('push: no way round');return false}
 say('Pushing the '+s.name+' slipper towards the feet, a little to the left or right as it turns.')
 {const e=slotError(k);state.log.push('push from '+[e.dx,e.dy,wrap(headingOf(s)+90)].map(Math.round))}
 const c0=s.c.slice();let idle=0,lastY=s.c[1]
 for(let t=0;t<60;t+=TICK){
  const m=spot(s,[0,0,0]);if(m[1]>=y0-3||m[1]>y0+20)break
  if(!upright(s)||Math.abs(m[0]-c0[0])>170){state.log.push('push off course');return false}
  const h=headingOf(s)+180,left=y0-m[1],goal=90+clamp((m[0]-x0)*.6,-30,30)*clamp((left-50)/120,0,1),e=wrap(goal-h),dirn=h-clamp(e*2,-42,42),toeB=toBody(sim.pose,spot(s,[SL,0,0])),gap=toeB[0]-98
  const off=toeB[1]+9
  if(gap>0){const da=wrap(h-sim.pose[2]);sim.order=P3.rein([Math.abs(off)<14&&Math.abs(da)<9?Math.min(50,gap*2+8):0,clamp(off*2.4,-50,50),clamp(da*2.2,-34,34)])}      // not there yet: line up behind the toes first
  else{const v=Math.min(46,14+left*.9),a=(dirn-sim.pose[2])*D;sim.order=P3.rein([v*Math.cos(a),v*Math.sin(a)+clamp(off*.7,-14,14),clamp(wrap(dirn-sim.pose[2])*1.8,-34,34)])}
  if(m[1]>lastY+1){lastY=m[1];idle=0}else if((idle+=TICK)>7)break
  yield
 }
 sim.order=[0,0,0];while(!P3.still())yield
 if(!good(k)){const e=slotError(k);state.log.push('push: '+[e.dx,e.dy,wrap(headingOf(s)+90),sim.pose[2],idle*10,...toBody(sim.pose,spot(s,[SL,0,0]))].map(Math.round))}
 yield* backOff(130);return good(k)
}
const STEPS=['Find both slippers and pick one','Right way up? If not, lift one edge and roll it over','Clip the cord to the heel and pull it over, walking backwards','Take the clip off, walk round to the toes','Push it in beside the feet: left on the left, right on the right','The same for the other one']
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':k<n?'done':''})}
/** Which slipper next: the one that needs less walking, unless it cannot be delivered because the other one lies in the way. */
function choose(){
 const list=[0,1].filter(k=>!slips[k].placed&&!slips[k].note);if(!list.length)return null
 return list.sort((a,b)=>Math.hypot(slips[a].c[0]-sim.pose[0],slips[a].c[1]-sim.pose[1])-Math.hypot(slips[b].c[0]-sim.pose[0],slips[b].c[1]-sim.pose[1])-(state.k===a?1e4:0)+(state.k===b?1e4:0)+(state.later===a?2e4:0)-(state.later===b?2e4:0))[0]
}
function* job(){
 state.busy=true;state.time=0;state.peak=0;state.tries=0;state.log=[];state.later=null;state.flips=0;state.helped=0;for(const s of slips){s.note='';s.off=s.noway=s.fails=s.flips=s.shoves=s.misses=s.aside=s.rugs=0;s.placed=good(s.side)}
 yield* plant()
 for(let round=0;round<30;round++){
  for(let q=0;q<2.5&&!slips.every(s=>s.asleep||s.ext.length);q+=TICK)yield
  for(const s of slips){if(s.off&&!near(s.side))s.off=0;s.placed=good(s.side)||s.off>0}
  if(clip.state==='on')state.k=clip.k;else state.k=choose()
  const k=state.k;if(k===null)break
  const s=slips[k];state.tries++;let bad=null
  if(clip.state!=='on'){
   phase(slips.some(o=>o.placed)?5:0);say('The '+s.name+' slipper first: it is nearer.')
   if(!upright(s)){phase(1);bad=yield* flip(k);if(bad)s.note=bad;continue}
   const st=hitchAt(k,true)
   if(!st&&near(k)){s.off=slotError(k).mm;continue}
   if(!st){bad=yield* dragOut(k);if(bad)s.note=bad;continue}
   if((s.aside||0)<4&&!towWay(k,st.pose)){s.aside=(s.aside||0)+1;bad=yield* dragOut(k,false,true);if(bad)s.note=bad;continue}
   phase(2);if(!(yield* hitch(k,st))){missed(s);continue}
  }
  phase(2);let w=clip.p===HEEL&&towWay(k);const aside=function*(){                                                   // no straight way in: put it down in the open and fetch the other one first
   const T=things(s),b=toWorld(sim.pose,[-120,0]),to=openSpot(b,T,true)||openSpot(b,T),q=to&&way(b,to,[...T,slipRect(s)],200);say('The way to the feet is blocked. Moving this one aside first.')
   yield* tow(q?[b,...q]:[toWorld(sim.pose,[-250,0])],70);yield* unhitch();yield* backOff(80);state.later=k;state.k=null;s.aside=(s.aside||0)+1;if(s.aside>5)s.note='There is no free way to the feet for the '+s.name+' slipper.'
  }
  if(!w){yield* aside();continue}
  say('Pulling the '+s.name+' slipper by its heel, so it arrives heel first, toes pointing away from the bed.')
  let ok=yield* tow(w,80,null,SLOT[k][0])
  for(let n=0;n<2&&ok;n++){                                 // did it come in straight? If not, out again and once more
   const e=slotError(k);if(Math.abs(e.dx)<75&&e.deg<20)break
   const again=towWay(k);if(!again)break
   say('It has not come in straight. Pulling it out again for another run.');ok=yield* tow(again,80,null,SLOT[k][0])
  }
  if(!ok&&clip.state==='on'){yield* unhitch();s.fails=(s.fails||0)+1;if(s.fails>3)s.note='The '+s.name+' slipper would not come: it is caught on something.';yield* backOff(80);continue}
  if(clip.state!=='on')continue
  if(slotError(k).deg>40){yield* aside();continue}
  {const e=slotError(k);state.log.push('arrived '+[e.dx,e.dy,wrap(headingOf(s)+90)].map(Math.round))}phase(3);yield* unhitch();{const e=slotError(k);state.log.push('unhitched '+[e.dx,e.dy,wrap(headingOf(s)+90)].map(Math.round))}if(!upright(s))continue
  phase(4);yield* shove(k);s.shoves++
  if(good(k))s.placed=true;else if(s.shoves>3&&near(k))s.off=slotError(k).mm;else if(s.shoves>3)s.note='The '+s.name+' slipper would not go in straight.'
 }
 const left=slips.filter(s=>!s.placed);state.k=null
 if(!left.length){phase(6);state.what='Stepping aside';say('Both are in place. Stepping out of the way.')}
 yield* go(REST,()=>things());state.busy=false;state.what=left.length?'Gave up':'Done'
 const off=slips.filter(s=>s.placed&&s.off),extra=off.map(s=>' The '+s.name+' slipper stands '+Math.round(s.off/10)+' cm off its spot: there was no room left to take hold of it again.').join('')+(state.helped&&!left.length?' You had to take the clip off once.':'')
 say(left.length?left.map(s=>s.note||'The '+s.name+' slipper did not get there.').join(' ')+' Move it with the mouse and try again, or do that one by hand.':'Done in '+clock(state.time)+'. Left on the left, right on the right, toes pointing away from the bed.'+extra)
}
const REST=[640,-1230,150]
function* halt(){
 state.what='Stopping';sim.order=[0,0,0]
 if(sim.arm){letGo();if(clip.state==='claw')yield* parkClip();yield* P3.plantLeg()}else if(sim.leanAim)yield* P3.lean(null)
 state.busy=false;state.what='Stopped';phase(-1);say('Stopped. It stands on four feet'+(clip.state==='on'?', with the clip still on the '+slips[clip.k].name+' slipper. Press Bring my slippers and it carries on from here.':'.'))
}

// ---- every tick
let foot0=null,chest0=null,hand=null
app.tick=dt=>{
 if(state.busy)state.time+=dt
 const base=P3.robotBase(),lf=legs.map((_,i)=>frames(i,sim.q[i])[2]).map(m=>mul(base,m)),feet=lf.map((m,i)=>at(m,foot[i].p)),o=at(base,[98,0,0]),m=at(base,[0,0,0]),a=Math.atan2(base[1],base[0])
 const near=slips.some(s=>Math.hypot(s.c[0]-m[0],s.c[1]-m[1])<330)
 const vel=(p,q)=>{const v=q?scl(sub(p,q),1/dt):[0,0,0];return len(v)>700?[0,0,0]:v}
 robotParts=near?{chest:{o,m,f:[base[0],base[1],0],l:[base[4],base[5],0],v:vel(m,chest0&&chest0.m),w:chest0?wrap((a-chest0.a)/D)*D/dt:0},feet:feet.map((p,i)=>({p,v:vel(p,foot0&&foot0[i])}))}:null
 if(near)for(const s of slips)if(s.asleep&&Math.hypot(s.c[0]-m[0],s.c[1]-m[1])<330&&P3.still()===false)wake(s)
 foot0=feet;chest0={m,a}
 const step=(e,to)=>{e.at=e.to;e.to=to}
 if(grip.on)step(grip.ext,at(lf[0],GRIPP));if(clip.rope)step(clip.rope,at(base,HOOK))
 if(hand){hand.ext.at=hand.ext.to;hand.ext.to=mix(hand.ext.to,hand.want,.06)}
 stepAll();if(audit.on)check_()
}

// ---- checking: does the robot run into things or come too near the feet? used by the tests
const audit={on:false,n:0,count:0,hits:[],joints:0,feet:1e9}
function check_(){
 if(++audit.n%8)return
 const M=P3.robotBase(),list=sim.q.flatMap((q,i)=>boxes(i,q).map(b=>[legs[i],b]));list.push(['body',{c:[0,0,30],u:[[1,0,0],[0,1,0],[0,0,1]],e:[68,76,30]}],['body',{c:[80,0,17],u:[[1,0,0],[0,1,0],[0,0,1]],e:[18,51,17]}])
 for(const [n,b] of list){
  const c=at(M,b.c),u=b.u.map(v=>[0,1,2].map(r=>M[r]*v[0]+M[4+r]*v[1]+M[8+r]*v[2]))
  for(const s of solids)if(Math.abs(c[0]-(s[0]+s[2])/2)<(s[2]-s[0])/2+90&&Math.abs(c[1]-(s[1]+s[3])/2)<(s[3]-s[1])/2+90&&boxHit({c,u,e:b.e},{c:[(s[0]+s[2])/2,(s[1]+s[3])/2,(s[4]+s[5])/2],u:[[1,0,0],[0,1,0],[0,0,1]],e:[(s[2]-s[0])/2,(s[3]-s[1])/2,(s[5]-s[4])/2]})){audit.count++;if(audit.hits.length<20)audit.hits.push([Math.round(state.time),n,s.map(Math.round).join(),state.what])}
  if(c[1]>-1000){const d=person.dist(c)-Math.min(...b.e);if(d<audit.feet)audit.feet=d}
 }
 if(sim.bad.some(b=>b)||sim.q.some((q,i)=>!allowed(i,q)))audit.joints++
}

// ---- drawing
const look={slips:[],clip:null,cord:null}
function slipperMeshes(side){
 const M=p=>mirror(p,side),n=NL,sole={p:[],i:[]},rings=[[0,1.5],[3,3],[ZS-3,3],[ZS,1]]
 rings.forEach(([z,o])=>LOOP.forEach((p,k)=>{const a=LOOP[(k+n-1)%n],b=LOOP[(k+1)%n],t=norm([b[0]-a[0],b[1]-a[1],0]);sole.p.push(...M([p[0]-t[1]*o,p[1]+t[0]*o,z]))}))
 for(let r=0;r<rings.length-1;r++)for(let k=0;k<n;k++){const a=r*n+k,b=r*n+(k+1)%n;sole.i.push(a,b,a+n,b,b+n,a+n)}
 const c0=sole.p.length/3;sole.p.push(...M([0,0,0]));for(let k=0;k<n;k++)sole.i.push(c0,k,(k+1)%n)
 sole.n=P3.normals(sole.p,sole.i,true)
 const bed={p:[...M([0,0,ZS+3])],i:[]};LOOP.forEach(p=>bed.p.push(...M([p[0]*.98,p[1]*.96,ZS+3])));for(let k=0;k<n;k++)bed.i.push(0,1+k,1+(k+1)%n)
 bed.n=P3.normals(bed.p,bed.i)
 const Q=12,up={p:[],i:[]};LOOP.forEach((p,k)=>{const t1=p[0]<10?cutAt(p[0]):Math.PI/2;for(let q=0;q<=Q;q++)up.p.push(...M(upper(k,t1*q/Q)))})
 for(let k=0;k<n;k++)for(let q=0;q<Q;q++){const a=k*(Q+1)+q,b=((k+1)%n)*(Q+1)+q;up.i.push(a,b,a+1,b,b+1,a+1)}
 up.n=P3.normals(up.p,up.i,true)
 const front=[],k0=LOOP.findIndex(p=>p[0]>=10);let kr=0;for(let k=0;k<n;k++)if(RIM[k])kr=k;const loop=[];for(let k=kr;;k=(k+1)%n){if(RIM[k])loop.push(RIM[k]);if(k===k0-1)break}
 // the front of the opening lies across the instep
 return {sole,bed,up,rim:tube([...loop.filter((_,k)=>k%1===0)].concat([upper(k0,Math.PI/2)]).map(M),5.2,8,true)}
}
function build(){
 const Q=DECOR,B=DECOR_BED,L=DECOR_LIVING,first=scene.objects.length,R=ROOM,OAK='#b98556',N=e=>e[1]>R.y1-10,E_=e=>e[0]>R.x1-10,W_=e=>e[0]<R.x0+10,S_=e=>e[1]<R.y0+10
 // what the robot and the slippers cannot go through: these boxes are the plan of the room, everything drawn below fills them
 for(const [lo,hi] of [[[R.x0-80,R.y1,0],[R.x1+80,R.y1+80,2400]],[[R.x1,R.y0-80,0],[R.x1+80,R.y1,2400]],[[R.x0-80,R.y0-80,0],[R.x1,R.y0,2400]],[[R.x0-80,DOOR[1],0],[R.x0,R.y1,2400]],[[R.x0-80,R.y0,0],[R.x0,DOOR[0],2400]],
  [[HALL.x0-80,HALL.y0-80,0],[HALL.x0,HALL.y1+80,2400]],[[HALL.x0,HALL.y1,0],[R.x0-80,HALL.y1+80,2400]],[[HALL.x0,HALL.y0-80,0],[R.x0-80,HALL.y0,2400]],[[BED.x0,BED.y0+14,0],[BED.x1,BED.y1,BED.z-10]],[[BED.x1,BED.y0-20,0],[BED.x1+50,BED.y1,1010]]])solid(lo,hi)
 // ---- the shell: honey-coloured boards, cream paper with a fine stripe over white panelling, the hall through the open doorway
 Q.planks({x0:HALL.x0,y0:R.y0-1150,x1:R.x1+500,y1:R.y1,w:138,l:1500,color:'#c08f60',vary:.09,seed:7})
 const wall={color:'#ecdfc9',h:2400,t:80,paper:'stripe',panel:820,panelColor:'#f6f1e6'},at_=v=>R.y1-v
 Q.wall({...wall,from:[R.x1,R.y1],to:[R.x0,R.y1]});Q.wall({...wall,from:[R.x1,R.y0],to:[R.x1,R.y1]});Q.wall({...wall,from:[R.x0,R.y0],to:[R.x1,R.y0]});Q.wall({...wall,from:[R.x0,R.y1],to:[R.x0,R.y0],openings:[{a:at_(DOOR[1]),b:at_(DOOR[0]),z0:0,z1:2040}]})
 const hall={color:'#a9b9b6',h:2400,t:80};Q.wall({...hall,from:[HALL.x0,HALL.y1],to:[HALL.x0,HALL.y0]});Q.wall({...hall,from:[R.x0-80,HALL.y1],to:[HALL.x0,HALL.y1]});Q.wall({...hall,from:[HALL.x0,HALL.y0],to:[R.x0-80,HALL.y0]})
 Q.piece({hide:W_,cast:false},to=>{const p=[[0,0],[13,0],[18,8],[18,54],[12,66],[0,70]],x=R.x0,v=(y,s)=>roundBox([x,Math.min(y,y+s*72),0],[x+17,Math.max(y,y+s*72),2112],5,2);to(Q.M.trim,v(DOOR[1],1),v(DOOR[0],-1),roundBox([x,DOOR[0]-80,2040],[x+20,DOOR[1]+80,2118],6,2),roundBox([x,DOOR[0]-92,2112],[x+34,DOOR[1]+92,2134],6,2),box([x-80,DOOR[1]-3,0],[x,DOOR[1]+1,2040]),box([x-80,DOOR[0]-1,0],[x,DOOR[0]+3,2040]),box([x-80,DOOR[0],2037],[x,DOOR[1],2041]))})
 Q.window({at:[-40,R.y1,980],w:1230,h:1040,curtains:'#e6b9a0',rod:'#b98556',view:'garden',drop:-930,hide:N,seed:5})
 Q.rug({x0:RUG.x0,y0:RUG.y0,x1:RUG.x1,y1:RUG.y1,t:RUG.h-.8,style:'persian',c:['#e9dcc4','#7f9aa6','#c9745a','#d8b25c'],fringe:false,seed:4})
 // ---- the bed, unmade: she has just got up
 const bx=[BED.x0,BED.x1],y0=BED.y0,y1=BED.y1
 B.base({lo:[bx[0],y0+14,0],hi:[bx[1],y1,252],style:'upholstered',color:'#8c9aa0',mat:'linen'});B.mattress({lo:[bx[0]+4,y0,245],hi:[bx[1]-4,y1-4,BED.z],color:'#f5f0e4',r:32})
 B.headboard({at:[bx[1]+50,(y0-20+y1)/2,0],turn:-90,w:y1-y0+20,h:1010,t:50,z0:20,style:'wood',color:OAK})
 for(const [y,a,c,t,k] of [[30,3,'#f8f4ea','#7f9aa6',4],[720,-4,'#f8f4ea','#7f9aa6',9]])for(const [m,g] of B.pillowParts(300,205,72,{color:c,trim:t,seed:k,dent:.3}))put(shifted(g,mul(mul(move(820,y,BED.z+190),turnZ(-90+a)),turnX(58))),m)
 L.cushionAt({at:[690,360,BED.z-6],turn:-84,color:'#c9745a',mat:'velvet',s:360,lean:-24,seed:6})
 {const D_={color:'#8ba6b3',mat:'cotton'},w=(x,y)=>9*Math.sin(x*.016+Math.sin(y*.009)*2.2)+7*Math.sin(y*.021+x*.012+1)+5*Math.sin((x+y)*.034+Math.sin(x*.02)*1.7)   // the duvet, pushed back towards the foot of the bed and the far side
  Q.piece({},to=>{to(D_,B.softBox([bx[0]-16,y0+70,BED.z-6],[-295,y1-8,BED.z+74],36,(k,s,x,y,z)=>k===2&&s>0?w(x,y)+18*Math.exp(-(((x+375)/90)**2)):k<2?6*Math.sin((k?x:y)*.03+z*.05):0,34,15),B.softBox([-300,y1-520,BED.z-4],[560,y1-10,BED.z+64],32,(k,s,x,y)=>k===2&&s>0?w(y,x)*.9:4*Math.sin((x+y)*.03),36,16))
   to({color:'#f4eee0',mat:'cotton'},B.softBox([-385,y0+78,BED.z+58],[-205,y1-500,BED.z+128],33,(k,s,x,y)=>k===2?8*Math.sin(y*.02+1)+6*Math.sin(y*.047+x*.02):5*Math.sin(y*.026+2),30,14))
   to({color:'#c9745a',mat:'knit'},Q.sheet(20,70,(u,v)=>{const x=bx[0]+90+u*330+18*Math.sin(v*5),y=y0+75+v*(y1-y0-95);return [x,y,BED.z+83+Math.max(w(x,y),w(x,y)*.25)+2*Math.sin(u*9+v*4)-(v<.03||v>.97?6:0)-(u<.05||u>.95?4:0)]}))})}
 // ---- the night table, lamp lit, with what one reaches for
 const nt=[1030,-300,1430,110],oz=c=>Q.wood(c,Q.Z)
 Q.piece({},to=>{const lg=[[nt[0]+15,nt[1]+15],[nt[2]-50,nt[1]+15],[nt[0]+15,nt[3]-35],[nt[2]-50,nt[3]-35]];for(const [x,y] of lg)solid([x,y,0],[x+35,y+35,250]);to(oz(OAK),lg.map(([x,y])=>roundBox([x,y,0],[x+35,y+35,254],7,2)))
  to(Q.wood(OAK,Q.X),roundBox([nt[0],nt[1],446],[nt[2],nt[3],470],6,2),roundBox([nt[0]+15,nt[1]+22,250],[nt[2]-15,nt[3],446],5,2),roundBox([nt[0]+26,nt[1]+10,262],[nt[2]-26,nt[1]+24,436],4,2));to(Q.M.brass,shifted(Q.lathe(0,0,[[0,0],[7,0],[7,9],[13,15],[13,21],[0,25]],24),mul(move(1230,nt[1]+10,349),turnX(90))))})
 solid([nt[0],nt[1],250],[nt[2],nt[3],470])
 Q.tableLamp({at:[1290,-10,470],h:400,on:true,color:'#7f9aa6'});Q.mug({at:[1120,-190,470],color:'#c9745a',drink:'#6b4128',turn:200});B.bellClock({at:[1345,-205,470],turn:-18,r:40,color:'#d8b25c',time:[7,25]});Q.bookStack({at:[1130,0,470],turn:10,n:2,scale:.85,seed:5,colors:['#5f7f8c','#e9dcc4']});L.glasses({at:[1236,-215,470],turn:35})
 // ---- the chest of drawers, a mirror over it
 const cd=[1230,-1420,1650,-640];solid([cd[0],cd[1],0],[cd[2],cd[3],820]);const mid=(cd[1]+cd[3])/2
 Q.cabinet({at:[(cd[0]+cd[2])/2,mid,0],turn:-90,w:cd[3]-cd[1],d:cd[2]-cd[0],h:820,rows:[['d','d'],['d'],['d']],legs:40,color:'#f3ecdd',mat:'paint',hide:E_});Q.picture({at:[R.x1,mid,1480],turn:-90,w:560,h:680,art:'abstract',colors:['#c9745a','#d8b25c','#7f9aa6','#5b6b7a'],frame:OAK,hide:E_,seed:4})
 Q.flowers({at:[1480,mid+250,820],h:360,color:'#7f9aa6',c:['#f3efe2','#e9a58c','#c9745a'],seed:6,hide:E_});Q.tray({at:[1440,mid-60,820],turn:80,w:300,d:180,color:'#8a5f3b',hide:E_});Q.candle({at:[1440,mid-10,829],r:28,h:62,glass:'#e9dcc4',hide:E_});B.folded({at:[1440,mid-265,820],turn:-90,hide:E_})
 // ---- the chair: the same four square legs as before, now with a woven seat, spindles and a cardigan over its back
 const [cx,cy]=CHAIR,legs_=[[-200,-205],[-200,205],[200,-205],[200,205]].map(([x,y])=>[[cx+x-17,cy+y-17,0],[cx+x+17,cy+y+17,x>0?900:430]]);for(const b of legs_)solid(...b);solid([cx-225,cy-215,425],[cx+225,cy+230,455])
 Q.piece({},to=>{const z=oz('#8a5f3b'),y=Q.wood('#8a5f3b',Q.Y),x=Q.wood('#8a5f3b',Q.X);to(z,legs_.map(([a,b])=>roundBox(a,b,6,2)),[1,2,3,4,5].map(k=>cylinder([cx+201,cy-205+k*68.3,690],[cx+201,cy-205+k*68.3,850],7.5,12)));to(y,roundBox([cx+186,cy-222,838],[cx+216,cy+222,902],10,3),roundBox([cx+191,cy-200,652],[cx+211,cy+200,692],8,2),roundBox([cx-214,cy-190,384],[cx-190,cy+190,432],5,2),roundBox([cx+190,cy-190,384],[cx+214,cy+190,432],5,2),roundBox([cx-208,cy-190,170],[cx-192,cy+190,192],6,2));to(x,roundBox([cx-190,cy-214,384],[cx+190,cy-190,432],5,2),roundBox([cx-190,cy+190,384],[cx+190,cy+214,432],5,2),roundBox([cx-190,cy-212,210],[cx+190,cy-198,232],6,2),roundBox([cx-190,cy+198,210],[cx+190,cy+212,232],6,2))
  to({color:'#dcc49a',mat:'wicker'},Q.puff([cx-222,cy-213,428],[cx+186,cy+226,458],12,1,4,.6,14))})
 Q.throwOver({at:[cx+201,cy-20,0],turn:90,x0:-165,x1:165,path:[[-30,560],[-27,800],[-23,884],[-12,908],[0,911],[12,908],[23,884],[27,800],[30,660]],color:'#d8b25c',seed:7});L.cushionAt({at:[cx-30,cy+15,452],turn:-90,color:'#7f9aa6',s:330,t:110,lean:-62,seed:8})
 // ---- wardrobe, washing basket, a plant in the corner
 solid([-1650,-300,0],[-1130,620,2000]);B.wardrobe({at:[-1392,160,0],turn:90,w:916,d:514,h:2000,color:'#c79a68',mat:'oak',hide:W_})
 solid([-1540,-2500,0],[-1200,-2160,440]);Q.basket({at:[-1370,-2330,0],r:164,h:400,color:'#c7a573'});Q.piece({at:[-1370,-2330,330]},to=>{to({color:'#f1ebde',mat:'cotton'},Q.puff([-120,-125,0],[70,90,86],34,16,5,7));to({color:'#6e8aa0',mat:'denim'},Q.puff([-40,-60,30],[126,110,104],30,14,8,7));to({color:'#c9745a',mat:'knit'},Q.puff([-130,10,46],[10,126,112],28,14,9,7))})
 solid([1360,-2540,0],[1600,-2300,330]);Q.plant({at:[1480,-2420,0],kind:'monstera',h:1180,r:117,potH:300,color:'#e2d6be',potMat:'ceramic',seed:2})
 // ---- on the walls
 Q.picture({at:[-1150,R.y1,1560],w:380,h:500,art:'leaf',frame:OAK,colors:['#7f9aa6','#c9745a','#8fa57c','#5b6b7a'],hide:N});Q.picture({at:[1240,R.y1,1500],w:420,h:540,art:'hills',frame:OAK,hide:N})
 for(const [y,z,w,h,a] of [[-250,1500,360,460,'fruit'],[210,1560,300,380,'lines']])Q.picture({at:[R.x1,y,z],turn:-90,w,h,art:a,frame:OAK,hide:E_});Q.radiator({at:[-40,R.y1,0],w:1000,h:560,hide:N});Q.socket({at:[R.x1,-560,300],turn:-90,hide:E_});Q.socket({at:[R.x0,-960,1080],turn:90,kind:'switch',hide:W_})
 // ---- the hall
 Q.rug({x0:-2500,y0:-1880,x1:-1960,y1:-1130,t:4.2,style:'stripes',c:['#8f7a5e','#e4d8c0','#5b6b7a','#c9745a'],fringe:false});const HW=e=>e[0]<HALL.x0+10
 Q.piece({at:[HALL.x0,-1500,1650],turn:90,hide:HW,cast:false},to=>{to(Q.wood(OAK,Q.X),roundBox([-360,-20,-45],[360,0,45],7,2));to(Q.M.brass,...[-270,-90,90,270].map(x=>tube([[x,-16,0],[x,-58,-6],[x,-72,24]],5.5,8)));to({color:'#5b6b7a',mat:'wool'},Q.puff([-370,-104,-900],[-160,-22,-6],34,10,3,7));to({color:'#d8b25c',mat:'cotton'},Q.puff([-6,-96,-780],[186,-22,-6],30,9,8,7));to({color:'#c9745a',mat:'knit'},Q.puff([236,-78,-620],[306,-30,-2],20,5,5,5))})
 Q.picture({at:[HALL.x0,-2000,1560],turn:90,w:300,h:400,art:'abstract',frame:'brass',colors:['#c9745a','#d8b25c','#7f9aa6','#5b6b7a'],hide:HW});B.sconce({at:[HALL.x0,-1010,1700],turn:90,on:true,hide:HW})
 // ---- where the robot lives: a flat charging plate with a back
 Q.piece({},to=>{to({color:'#ebe8df',mat:'plastic'},roundBox([-1405,-520,0],[-1055,-300,6],2.6,2),Q.puff([-1300,-306,2],[-1160,-300.2,70],2.5,.2,2,.1));to({color:'#43494c',mat:'rubber'},roundBox([-1340,-508,5],[-1120,-330,6.4],.6,1));to(Q.M.brass,...[-1,1].map(s=>roundBox([-1230+s*26-9,-440,5.6],[-1230+s*26+9,-400,7],.6,1)));to({color:'#58d08a',mat:'flat',emit:.9,cast:false},roundBox([-1238,-307,52],[-1222,-305.6,55],.5,1))})
 sitting();fixed=low();L.join(first)
 for(const s of slips){const g=slipperMeshes(s.side),st=[];for(let k=0;k<NL;k++)st.push(mirror([LOOP[k][0]*1.004,LOOP[k][1]*1.012,ZS+5],s.side))
  const c=[[g.sole,{color:'#4a3a2f',mat:'rubber'}],[g.up,{color:'#5b8494',mat:'wool'}],[g.bed,{color:'#efe5d2',mat:'fur'}],[g.rim,{color:'#f5eddd',mat:'fur'}],[merge([tube(LOOP.map(p=>mirror([p[0]*1.006,p[1]*1.02,ZS-1],s.side)),2.6,6,true)]),{color:'#c9a77c',mat:'cloth'}],[merge(B.stitches([...st,st[0]],6,4,.7)),{color:'#e9dcc4',mat:'cotton',cast:false}]];look.slips.push(c.map(([m,o])=>put(m,o)))}
 look.clip=put(merge([roundBox([-5,-7,-9],[-1,7,14],1.8,3),roundBox([1,-7,-9],[5,7,14],1.8,3),cylinder([0,-8,6],[0,8,6],3.2,16),...[-4,0,4].flatMap(z=>[-1,1].map(s=>roundBox([s*5-.6,-5,z-.8],[s*5+.6,5,z+.8],.4,1)))]),{color:'#ff6a00',mat:'gloss',rough:.3});look.peg=put(merge([cylinder([49.6,0,58],[49.6,0,92],3,16),Q.lathe(49.6,0,[[0,58],[10,58],[10,60.5],[8.5,62],[0,62]],24),roundBox([95,-6,10],[104,6,22],2.4,3)]),{color:'#2b2f33',mat:'plastic'})
 look.cord=put(tube([[0,0,0],[1,0,0],[2,0,0],[3,0,0],[4,0,0],[5,0,0],[6,0,0],[7,0,0],[8,0,0]],1.6,6),{color:'#e8622a',mat:'cotton',dynamic:true})
 scene.centre=[-250,-900,300];scene.radius=2500;scene.sky='#e8dfcf';scene.sun=norm([-.62,-.5,.92]);scene.sunlight=[1.12,1.03,.90];Q.sunbeam({u:80,z:820,w:1500,h:1150,far:1900,k:.42})
 scene.lamps.push({p:[1290,-10,740],color:'#ffd49a',power:.7,reach:1100},{p:[HALL.x0+130,-1010,1760],color:'#ffd9a4',power:.9,reach:1700})
 scene.labels=[{text:'Left slipper',p:()=>add(slips[0].c,[0,0,40]),dx:24,dy:-50},{text:'Right slipper',p:()=>add(slips[1].c,[0,0,40]),dx:-120,dy:-50},{text:'Rug: more friction',p:[RUG.x1-60,RUG.y0+120,RUG.h],dx:40,dy:30},{text:'Chair',p:[CHAIR[0]+200,CHAIR[1]+200,250],dx:50,dy:-30},{text:'Clip on a cord',p:()=>clipPos(),dx:30,dy:-70},{text:'Hallway',p:[-2100,-1400,0],dx:-30,dy:-60}]
}
/** The person on the edge of the bed. What the robot keeps clear of is `person` (play3d-person.js); the figure drawn sits on the same joints, its feet in the same place. */
function sitting(){
 const K=.95,z=BED.z,u=(x,y,h)=>[x/K,y/K,(h+z)/K],w=FIGURE.make({top:'cardigan',shirt:'#c97f6b',bottom:'pyjama',trousers:'#6c8298',piping:'#e9e2d2',socks:'#efe9dc',sockTip:'#7f9aa6',hairStyle:'bun',hair:'#c9c5bd',glasses:true,age:.7,skin:FIGURE.TONES.sand,smile:.9,gaze:[0,-12]});w.build()
 w.pose({at:u(0,14,100),up:norm([0,.10,1]),lat:[1,0,0],upC:norm([0,.13,1]),latC:[1,0,0],upH:norm([0,-.13,1]),latH:[1,0,0],hands:[1,-1].map(s=>({to:u(s*118,-205,170),pole:[s*.9,.45,-.35],dir:norm([-s*.35,-.92,-.10]),palm:[0,0,-1]})),feet:[1,-1].map(s=>({to:u(s*128,-455,78-z),pole:[s*.08,-1,.6],dir:norm([s*.06,-1,-.30])}))})
 w.place([K,0,0,0,0,K,0,0,0,0,K,0,...SEATED.slice(0,2),0,1]);return w
}
const mat=(R,c)=>[R[0],R[1],R[2],0,R[3],R[4],R[5],0,R[6],R[7],R[8],0,c[0],c[1],c[2],1]
function show(){
 slips.forEach((s,k)=>{const o=sub(s.c,turned(s,COM)),m=mat(s.R,o);for(const q of look.slips[k])q.model=m})
 const base=P3.robotBase(),c=clipPos();look.peg.model=base
 look.clip.model=clip.state==='park'?mul(base,mul(move(...PARK),turnZ(90))):clip.state==='claw'?mul(mul(P3.legFrames()[0][2],move(...GRIPP)),lift(-90)):mul(move(c[0],c[1],c[2]+2),turnZ(flat(sub(hookAt(),c))))
 const a=hookAt(),d=len(sub(c,a)),slack=Math.max(0,CORD-d),pts=[];for(let k=0;k<=8;k++){const u=k/8,p=mix(a,c,u);p[2]=Math.max(floorAt(p[0],p[1])+2,p[2]-Math.min(slack*.75,48)*4*u*(1-u));if(clip.state==='park'){const w=[base[0],base[1]];p[0]+=w[0]*20*Math.sin(u*Math.PI);p[1]+=w[1]*20*Math.sin(u*Math.PI);p[2]+=30*Math.sin(u*Math.PI)}pts.push(p)}
 if(live)P3.refresh(look.cord.mesh,tube(pts,1.6,6))
}

// ---- the page
const VIEWS={Room:{az:-104,el:27,dist:5200,at:[-60,-1080,290]},'At the feet':{az:-116,el:19,dist:2550,at:[40,-720,200]},'From the hallway':{az:-150,el:20,dist:4600,at:[-500,-1200,250]},'From the bed':{az:78,el:38,dist:3700,at:[0,-1250,100]},'From above':{az:-90,el:86,dist:5200,at:[-300,-1200,0]}}
const cam={follow:false,shown:0}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const how=s=>s.R[8]>.93?'right way up':s.R[8]<-.55?'upside down':'on its side'
const describe=()=>slips.map(s=>'the '+s.name+' one is '+how(s)).join(', ')
function go_(){if(slips.every(s=>good(s.side))){say('They are already at your feet. Press Kick them off again, or drag one away.');return}app.paused=false;state.k=null;marks();P3.run(job)}
function reset_(){
 P3.run(null);state.busy=false;letGo();clipOff();clip.state='park';hand=null;state.k=null;state.time=0;state.peak=0;state.what='Waiting';phase(-1)
 P3.teleport(...START);kickOff(false);say('Kicked off: '+describeSoon()+' Press Bring my slippers.');friction()
}
const describeSoon=()=>'they land somewhere different every time.'
function friction(){const e=$('#pull');if(!e)return;const s=slips[0],n=v=>v.toFixed(2)+' N';e.innerHTML='Each of these slippers weighs '+Math.round(s.m*1000)+' g. To slide one: <strong>'+n(needed(s,MU.wood))+'</strong> on wood, <strong>'+n(needed(s,MU.rug))+'</strong> on the rug. Nanobot’s feet can pull about 4 N if they do not slip. To tip one over it only has to lift one edge, which takes about half the weight, <strong>'+n(s.m*G/2000)+'</strong>; the claw is assumed to lift 1 N at most.'}
function pick(ray){
 let best=null
 for(const s of slips)for(const a of BALLS){const c=add(s.c,turned(s,[a,0,6])),t=dot(sub(c,ray.from),ray.dir),d=len(sub(c,add(ray.from,scl(ray.dir,t))));if(d<62&&(!best||t<best.t))best={s,t}}
 if(!best)return null
 const z=best.s.c[2],t=(z-ray.from[2])/ray.dir[2],w=add(ray.from,scl(ray.dir,t)),l=add(unturned(best.s,sub(w,best.s.c)),COM);return {s:best.s,p:[clamp(l[0],-110,110),clamp(l[1],-35,35),22],z}
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.follow=false;marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow){view.dist=Math.min(view.dist,1500);view.el=Math.max(18,Math.min(view.el,40))}marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=go_;$('#stop').onclick=()=>{if(state.busy)P3.run(halt)};$('#kick').onclick=()=>{app.paused=false;marks();reset_()}
 app.onGrab=ray=>{const h=pick(ray);if(!h)return false;const w=spot(h.s,h.p);if(clip.state==='on'&&clip.k===h.s.side){clipOff();clip.state='park'}if(grip.on&&grip.k===h.s.side)letGo()
  hand={s:h.s,z:Math.max(55,w[2]+30),want:w,ext:{p:h.p,at:w,to:w,u:0,k:500,d:11,cap:9000,T:0}};hand.want=[w[0],w[1],hand.z];h.s.ext.push(hand.ext);h.s.placed=false;h.s.note='';return true}
 app.onDrag=ray=>{if(!hand||ray.dir[2]>-.03)return;const t=(hand.z-ray.from[2])/ray.dir[2],p=add(ray.from,scl(ray.dir,t));const inHall=p[0]<ROOM.x0+60;hand.want=[clamp(p[0],HALL.x0+150,ROOM.x1-80),clamp(p[1],inHall?HALL.y0+150:ROOM.y0+110,inHall?HALL.y1-150:-430),hand.z]}
 app.onDrop=()=>{if(hand){hand.s.ext=hand.s.ext.filter(e=>e!==hand.ext);wake(hand.s);hand=null}}
 app.speed=2;marks();phase(-1);friction()
}
app.frame=dt=>{
 show();const b=bodyPose()
 if(cam.follow){const k=1-Math.exp(-dt/.4),f=[b[0],b[1],70];view.at=mix(view.at,f,k)}
 if(performance.now()-cam.shown>150){
  cam.shown=performance.now();const far=s=>{const e=slotError(s.side);return good(s.side)?'in place, '+Math.round(e.mm)+' mm, '+Math.round(e.deg)+'° off':(e.mm/1000).toFixed(2)+' m, '+how(s)},s=slips[state.k??0]
  P3.stats([['Left slipper to its place',far(slips[0])],['Right slipper to its place',far(slips[1])],['Pull needed here',needed(s,MU[surface(s)]).toFixed(2)+' N on '+(surface(s)==='rug'?'the rug':'wood')],['Pull now',pull().toFixed(2)+' of 4 N'],['Time',clock(state.time)],['Now',state.what]])
 }
}
if(live){build();page()}
P3.teleport(...START);kickOff(true)
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:8000})
if(live){say('Good morning. This time '+describe()+'. Press Bring my slippers, or drag a slipper with the mouse.');friction();P3.start()}
const report=()=>({t:Math.round(state.time),busy:state.busy,what:state.what,said:state.said.slice(0,110),how:slips.map(how),err:slips.map(s=>{const e=slotError(s.side);return [Math.round(e.mm),Math.round(e.deg)]}),placed:slips.map(s=>good(s.side)||s.off>0),off:slips.map(s=>Math.round(s.off||0)),helped:state.helped||0,peak:+state.peak.toFixed(2),flips:state.flips,tries:state.tries,log:state.log,hits:audit.count,feet:Math.round(audit.feet),joints:audit.joints})
return {_:{standFor,ownClear,canReach,aboveOf,poseFor,walks,edgeSpots,rimSpots,CLIPAT,turned,upright,clearance,towWay,LANEY,openSpot,tipAt,flipWhy:k=>{const w={};const b=tipAt(k,r=>w[r]=(w[r]||0)+1);return [w,b]},shove,tow,hitch,flip,dragOut},slips,state,clip,grip,audit,report,kickOff,start:go_,again:reset_,halt,job,good,slotError,way,things,fits,hitchAt,spot,solids,view:VIEWS,SLOT,save,load,cam}
})()
