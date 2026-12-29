'use strict'
// Bed-making scene. Loaded after play3d.js and play3d-cloth.js.
// x across the bed (the lift is on the -x side), y along it (head at +y), z up. mm.

// ---- the bed, the duvet and the ways of messing it up: no drawing, so it can also be run and checked without a browser
const BEDSIM=(()=>{
const BW=990,BL=1900,BH=520,TH=13,S=40,NX=36,NY=51,PILLOW_Y=500,DT=1/120   // mattress width, length, top height; duvet half thickness, grid; where the made duvet's top edge lies
const LOOPX=420,EYE=[-425,530,BH+20],GUIDE=[432,530,BH+24]                          // where the cord leaves the reel's arm, and the ring of the post on the far side
const DOCK={at:[-725,377],x0:-919,x1:-531,y0:201,y1:571,home:[-725,372,90]}   // the lift's cabinet. A 36 mm slot is left between it and the mattress for the duvet's hanging edge
const FIN=typeof process!=='undefined'&&process.env.FIN?process.env.FIN.split(',').map(Number):[49,240,240]   // the cabinet's bed-side panel runs forward as a ramp, so the duvet's hanging edge rides up onto it and does not catch: thick, long, tall
const INSET=17,ROWS=[0,INSET,NY-1-INSET,NY-1]                              // loops: two on each short edge and two this many squares in from it, on both faces, so the duvet works either way round and either way up
const RINGS=[EYE,GUIDE,[-432,-880,BH+24],[432,-880,BH+24]]                // where a loop is pulled to and hung: head left (the reel's arm), head right, foot left, foot right
const RAD=[235,180,62],MADE=[[-250,730,0],[250,730,0]]                     // pillows
const lim=(v,a,b)=>Math.min(b,Math.max(a,v))
const col=x=>lim(Math.round(x/S+(NX-1)/2),0,NX-1),row=y=>lim(Math.round(NY-1-(PILLOW_Y-y)/S),0,NY-1)
function create(){
 const pillows=MADE.map(p=>({c:[p[0],p[1],BH+60],r:RAD,yaw:p[2]}))
 const cloth=makeCloth({nx:NX,ny:NY,s:S,th:TH,dt:DT,iters:8,mass:1.6,pillows,wallY:BL/2,wallZ:BH,
  boxes:[{lo:[-BW/2,-BL/2,0],hi:[BW/2,BL/2,BH]},{lo:[DOCK.x0,DOCK.y0,0],hi:[DOCK.x1,DOCK.y1,BH]},{lo:[DOCK.x0,DOCK.y1-18,BH],hi:[DOCK.x1,DOCK.y1,BH+270]},{lo:[DOCK.x0,DOCK.y0,BH],hi:[DOCK.x0+18,DOCK.y1,BH+270]},{lo:[DOCK.x1-FIN[0],DOCK.y0-FIN[1],BH-FIN[2]],hi:[DOCK.x1,DOCK.y0,BH],ramp:true}],
  place:(i,j)=>[(j-(NX-1)/2)*S,PILLOW_Y-(NY-1-i)*S,BH+TH+1]})
 const at=ROWS.flatMap(r=>[[r,col(-LOOPX)],[r,col(LOOPX)]])            // loop k is on row ROWS[k>>1], left (k even) or right
 return {cloth,pillows,loops:at.map(([r,c])=>cloth.id(r,c)),patches:at.map(([r,c])=>cloth.patch(r,c,1)),use:null,hung:[false,false,false,false],mem:{last:-1,ring:-1,rep:0}}
}
/** A hand takes hold of some of the duvet, carries it along a path of offsets in `secs`, lets go and waits. One yield per dt. */
function* carry(cl,cells,path,secs,hold,dt){
 const base=cells.map(i=>cl.pos(i)),pts=[[0,0,0],...path]
 for(let t=0;t<secs;t+=dt){
  const f=Math.min(1,(t+dt)/secs)*(pts.length-1),a=Math.min(Math.floor(f),pts.length-2),u=f-a,o=pts[a].map((v,q)=>v+(pts[a+1][q]-v)*u)
  cells.forEach((i,q)=>cl.pins.set(i,[base[q][0]+o[0],base[q][1]+o[1],base[q][2]+o[2]]));cl.wake();yield
 }
 cl.release(cells);for(let t=0;t<hold;t+=dt)yield
}
function* shuffle(B,to,secs,dt){
 const from=B.pillows.map(p=>[p.c[0],p.c[1],p.yaw])
 for(let t=0;t<secs;t+=dt){const u=Math.min(1,(t+dt)/secs),e=u*u*(3-2*u);B.pillows.forEach((p,k)=>{p.c[0]=from[k][0]+(to[k][0]-from[k][0])*e;p.c[1]=from[k][1]+(to[k][1]-from[k][1])*e;p.yaw=from[k][2]+(to[k][2]-from[k][2])*e});B.cloth.wake();yield}
}
/** The duvet is thrown onto the bed in a heap: any way round, either way up. rnd: numbers 0..1. One yield per dt. */
function* crumple(B,rnd,dt){
 const cl=B.cloth,a=rnd()*2*Math.PI,mir=rnd()<.5?-1:1,c=[(rnd()-.5)*200,-250+(rnd()-.5)*600],ca=Math.cos(a),sa=Math.sin(a),k=.5+.12*rnd()
 const ph=[rnd()*6,rnd()*6,rnd()*6],w1=.006+.004*rnd(),w2=.005+.004*rnd()
 B.use=null;B.hung=[false,false,false,false];B.mem={last:-1,ring:-1,rep:0}
 const pl=MADE.map(([x,y])=>[x+50*(rnd()-.5),y+20+30*rnd(),16*(rnd()-.5)])
 yield* shuffle(B,pl,.4,dt)
 // it starts bunched up to about half its size, in waves, and falls into a heap
 cl.layout((i,j)=>{const u=(j-(NX-1)/2)*S*mir,v=(i-(NY-1)/2)*S,z=BH+TH+30+150*(.5+.5*Math.sin(u*w1+ph[0])*Math.sin(v*w2+ph[1]))+60*(.5+.5*Math.sin((u+v)*.011+ph[2]));return [c[0]+k*(ca*u-sa*v),c[1]+k*(sa*u+ca*v),z]})
 for(let t=0;t<1.5;t+=dt)yield
 for(let q=0,n=3+Math.floor(rnd()*3);q<n;q++){             // a few handfuls thrown towards the middle of the heap
  const i=Math.floor(rnd()*NY),j=Math.floor(rnd()*NX),p=cl.pos(cl.id(i,j)),to=[c[0]+(rnd()-.5)*300,c[1]+(rnd()-.5)*300],h=180+rnd()*160
  yield* carry(cl,cl.patch(i,j,2+Math.floor(rnd()*3)),[[(to[0]-p[0])*.5,(to[1]-p[1])*.5,h],[to[0]-p[0],to[1]-p[1],h*.7]],.8,.5,dt)
 }
 for(let q=0;q<10;q++){                                    // whatever hangs over the side is thrown back on: the one thing asked of the sleeper
  let low=-1,z=BH-40;for(let i=0;i<cl.n;i++)if(cl.X[3*i+2]<z){z=cl.X[3*i+2];low=i}
  if(low<0)break
  const j=low%NX,i=(low-j)/NX,p=cl.pos(low),to=[c[0]+(rnd()-.5)*200,c[1]+(rnd()-.5)*200]
  yield* carry(cl,cl.patch(i,j,4),[[(to[0]-p[0])*.4,(to[1]-p[1])*.4,BH+330-p[2]],[to[0]-p[0],to[1]-p[1],BH+230-p[2]]],.9,.6,dt)
 }
}
/** The cord, with `left` of it between ring A and the clip on point h, pulls the clipped points `cells` in if it is taut. Returns the clip's distance from A. */
function wind(B,cells,h,A,left){
 const cl=B.cloth,p=cl.pins.get(h)||cl.pos(h),d=Math.hypot(p[0]-A[0],p[1]-A[1],p[2]-A[2])
 if(d>left){const f=(d-left)/d;cl.shift(cells,[(A[0]-p[0])*f,(A[1]-p[1])*f,(A[2]-p[2])*f]);return left}
 return d
}
/** Which points of the duvet have nothing lying on them (1) and which are covered (0). */
function tops(B){
 const cl=B.cloth,X=cl.X,R=32,g=new Map(),out=new Uint8Array(cl.n),key=i=>(Math.floor(X[3*i]/R)+2000)*4096+Math.floor(X[3*i+1]/R)+2000
 for(let i=0;i<cl.n;i++){const k=key(i);let L=g.get(k);if(!L)g.set(k,L=[]);L.push(i)}
 for(let i=0;i<cl.n;i++){
  const k=key(i);let ok=1
  for(let u=-1;u<=1&&ok;u++)for(let v=-1;v<=1&&ok;v++){const L=g.get(k+u*4096+v);if(L)for(const j of L){const dx=X[3*j]-X[3*i],dy=X[3*j+1]-X[3*i+1];if(dx*dx+dy*dy<R*R&&X[3*j+2]>X[3*i+2]+1.5*TH){ok=0;break}}}
  out[i]=ok
 }
 return out
}
const SHORT=(typeof process!=='undefined'&&+process.env.SHORT)||42          // an edge pull stops with this much cord left
const within=p=>Math.abs(p[0])<BW/2-25&&p[1]>-BL/2+25&&p[1]<PILLOW_Y+20&&p[2]>BH        // on the bed and clear of the pillows
/** With loop k going to ring q, which loop goes to every ring. A loop on a short edge can only go to the head, one further in only to the foot. */
const plan=(k,q)=>{const r=k>>1,f=r===3||r===1?0:1,c=(k&1)!==(q&1)?1:0;return [[3,0],[3,1],[1,0],[1,1]].map(([a,b])=>2*(f?3-a:a)+(c?1-b:b))}
const ringFor=k=>{const r=k>>1;return r===3||r===0?[0,1]:[2,3]}
/**
 * What the robot should do next, using only what lies on top where it can get at it. ok(W): can a claw reach the point W? okRing(q): can it get to post q?
 * Returns {type:'hang', k, q, cells, h} (clip loop k and pull it to ring q, where it is hung), {type:'edge', q, cells, h} (clip the low edge of the heap
 * and pull it out towards ring q, then let go), {type:'done'} or {type:'stuck'}.
 */
function next(B,ok,okRing){
 const ring=[0,1,2,3].map(q=>!okRing||okRing(q))                  // a post buried under the heap cannot be used yet
 const cl=B.cloth,X=cl.X,T=tops(B),up=p=>[p[0],p[1],p[2]+TH+3]
 // does point i lie on the face of the heap that looks towards ring q: nothing in front of it at its own height or higher?
 const faces=(i,p,ux,uy)=>{for(let j=0;j<cl.n;j++){const dx=X[3*j]-p[0],dy=X[3*j+1]-p[1],a=dx*ux+dy*uy;if(a<14||a>150||Math.abs(dy*ux-dx*uy)>30||X[3*j+2]<p[2]-22)continue;return false}return true}
 if(B.use&&B.hung.every(h=>h))return {type:'done'}
 const free=k=>T[B.loops[k]]&&within(cl.pos(B.loops[k]))&&ok(up(cl.pos(B.loops[k])))
 const hang=(k,q)=>({type:'hang',k,q,cells:B.patches[k],h:B.loops[k],off:[0,0,TH+3]})
 if(!B.use){                                              // the first loop found decides which way round the duvet will go
  let best=null
  for(let k=0;k<8;k++){if(!T[B.loops[k]]||!within(cl.pos(B.loops[k])))continue;const p=cl.pos(B.loops[k]);for(const q of ringFor(k)){if(!ring[q])continue;const d=Math.hypot(p[0]-RINGS[q][0],p[1]-RINGS[q][1]);if(!best||d<best.d)best={k,q,d}}}
  if(best&&ok(up(cl.pos(B.loops[best.k])))){B.use=plan(best.k,best.q);return hang(best.k,best.q)}
 }else for(let q=0;q<4;q++)if(!B.hung[q]&&ring[q]&&free(B.use[q]))return hang(B.use[q],q)
 // no loop to be had: pull the low outer edge of the heap away from its middle, towards a corner that still lacks its loop
 let cx=0,cy=0,m=0;for(let i=0;i<cl.n;i++)if(X[3*i+2]>BH){cx+=X[3*i];cy+=X[3*i+1];m++}cx/=m||1;cy/=m||1
 const list=[],M=B.mem
 // cloth close to a loop that is still missing is the best to pull on: the loop has to come along
 const lead=(i,q)=>{if(!B.use||B.hung[q])return 0;const h=B.loops[B.use[q]];return 700*Math.exp(-Math.hypot(((i/NX)|0)-((h/NX)|0),i%NX-h%NX)/7)}
 // how much of the duvet hangs over the left and the right side. Much more on one side: it is sliding off, so pull towards the other
 let hl=0,hr=0;for(let i=0;i<cl.n;i++)if(X[3*i+2]<BH-20){if(X[3*i]<-BW/2)hl++;else if(X[3*i]>BW/2)hr++}
 const slide=(hl-hr)/cl.n,off=q=>Math.max(0,(q&1?-slide:slide)-.12)*2500,sliding=Math.abs(slide)>.12
 for(let i=0;i<cl.n;i++){
  if(cl.pins.has(i))continue;const p=cl.pos(i);if(!within(p)||p[2]>BH+(T[i]?170:110))continue
  const ox=p[0]-cx,oy=p[1]-cy,o=Math.hypot(ox,oy)||1
  for(let q=0;q<4;q++){if(!ring[q])continue;const R=RINGS[q],L=Math.hypot(R[0]-p[0],R[1]-p[1]);if(L<300)continue
   const ux=(R[0]-p[0])/L,uy=(R[1]-p[1])/L,side=!T[i];if(side&&!faces(i,p,ux,uy))continue
   list.push({i,q,off:side?[ux*(TH+3),uy*(TH+3),0]:[0,0,TH+3],g:((R[0]-p[0])*ox+(R[1]-p[1])*oy)/o*(1-SHORT/L)+(i===M.last?-400:0)+(B.use&&!B.hung[q]?350:0)+lead(i,q)-(q===M.ring&&!sliding?250*M.rep:0)-off(q)-(q>1?Math.max(0,-300-cy):Math.max(0,cy-100))*1.5})}          // and not so far that the heap ends up over the foot or on the pillows
 }
 list.sort((a,b)=>b.g-a.g)
 const tried=[];let asked=0
 for(const c of list){
  if(c.g<150)break
  const p=cl.pos(c.i);if(tried.some(t=>t.q===c.q&&Math.hypot(t.p[0]-p[0],t.p[1]-p[1])<75))continue
  if(asked++>40)break
  tried.push({p,q:c.q});if(!ok([p[0]+c.off[0],p[1]+c.off[1],p[2]+c.off[2]]))continue
  const j=c.i%NX,i=(c.i-j)/NX;M.rep=c.q===M.ring?M.rep+1:1;M.ring=c.q;M.last=c.i
  return {type:'edge',q:c.q,cells:cl.patch(i,j,1),h:c.i,off:c.off}
 }
 return {type:'stuck'}
}
const covered=B=>B.cloth.cover([-BW/2,BW/2,-BL/2,PILLOW_Y-20],BH)
/** Which edges of the duvet are its left side, right side and foot, once it is known which way round it goes: [{side, cols, rows, rim}]. */
function edges(B){
 const lc=B.use[0]&1?NX-1:0,fr=(B.use[2]>>1)===1?0:NY-1,W=7
 const colsOf=c=>c?[NX-W,NX-1]:[0,W-1],line=(f,n)=>Array.from({length:n},(_,k)=>f(k))
 return [{side:'left',dir:[-1,0],cols:colsOf(lc),rows:[0,NY-1],rim:line(i=>B.cloth.id(i,lc),NY)},
         {side:'right',dir:[1,0],cols:colsOf(NX-1-lc),rows:[0,NY-1],rim:line(i=>B.cloth.id(i,NX-1-lc),NY)},
         {side:'foot',dir:[0,-1],cols:[0,NX-1],rows:fr?[NY-INSET,NY-1]:[0,INSET-1],rim:line(j=>B.cloth.id(fr,j),NX)}]
}
const PUSH=142                                             // how far ahead of its middle the robot's front feet push
/**
 * Stretches of the duvet's edges that lie folded back on the bed when they should hang over the side or the foot, and where the robot pushes
 * from and to, to nudge each over: [{side, from, to, cols, rows}] with from and to as poses.
 */
function flaps(B){
 const cl=B.cloth,out=[]
 for(const e of edges(B)){
  const foot=e.side==='foot',half=foot?BL/2:BW/2,bands=new Map()
  for(const i of e.rim){
   const p=cl.pos(i),o=p[0]*e.dir[0]+p[1]*e.dir[1],t=foot?p[0]:p[1]              // o: how far towards that edge; t: where along it
   const up=p[2]>BH&&o<half-8&&(foot?Math.abs(p[0])<BW/2-10:p[1]>-BL/2+60&&p[1]<PILLOW_Y-120)
   if(!up)continue
   const b=Math.round(t/190),v=bands.get(b);if(!v)bands.set(b,{o,n:1,t});else{v.o=Math.min(v.o,o);v.n++}
  }
  for(const [b,v] of bands){
   if(v.n<2)continue
   const t=lim(b*190,foot?-BW/2+130:-BL/2+150,foot?BW/2-130:PILLOW_Y-190),a=foot?-90:e.dir[0]<0?180:0,o0=Math.min(v.o-40-PUSH-25,half-PUSH-120)
   const at=o=>foot?[t,-o,a]:[e.dir[0]*o,t,a]
   out.push({side:e.side,from:at(o0),to:at(half-PUSH),cols:e.cols,rows:e.rows})
  }
 }
 return out
}
/** Sets what the robot's front feet push along while it nudges an edge over (pose: where it is, or null to stop). f: one of flaps(). */
function plough(B,pose,f){B.cloth.plough=pose?{x:pose[0],y:pose[1],c:Math.cos(pose[2]*Math.PI/180),s:Math.sin(pose[2]*Math.PI/180),back:-40,front:PUSH+25,hw:118,z:f.side==='foot'?BH+TH+8:BH-130,cols:f.cols,rows:f.rows}:null;if(pose)B.cloth.wake()}
return {BW,BL,BH,TH,S,NX,NY,PILLOW_Y,DT,EYE,GUIDE,DOCK,RAD,MADE,col,row,INSET,ROWS,RINGS,create,carry,crumple,wind,tops,next,SHORT,covered,edges,flaps,plough,FIN}
})()
if(typeof module!=='undefined')module.exports=BEDSIM

// ---- the scene, the robot's routine and the page
const BED=typeof P3==='undefined'||!gl?null:(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,put,refresh,view,scene,bot,app}=P3
const {BW,BL,BH,TH,S,NX,NY,PILLOW_Y,EYE,GUIDE,DOCK,RAD,RINGS}=BEDSIM
const B=BEDSIM.create(),cl=B.cloth
const KIT='#ff6a00',DARK='#2b2f33',GRIPP=[65.2,0,12]      // GRIPP: the spot between a claw's pads, in the shin's frame
const PARKQ=[65,104,-60],PARK=[49.6,0,104.3]              // arm pose that holds the clip over the post on the tray, and where that is on the body
const REEL=150,STOP=42                                    // mm/s the reel winds at; it stops with this much cord left
const clip={state:'park',leg:0,at:0,off:[0,0,0],via:0},reel={want:null,act:null,last:0,peak:0,pulls:0}        // clip.state: park (on the reel's arm), tray, claw, on (biting the duvet at point `at`); via: the corner post the cord runs through
const dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1],a[2]-b[2])
const lift=makeLift({at:DOCK.at,turn:0,top:BH,exit:1,wood:'#a67c55',pale:'#c9a57e'})
let duvet,pillowObjs=[],loopObjs=[],clipObj,cordObj,postObj,bg=null,busy=false,clock=0,took=null,pushing=false,nudge=null,follow=false,drag=null

// ---- what the robot can stand on
const onMattress=(x,y,m=0)=>Math.abs(x)<BW/2-m&&Math.abs(y)<BL/2-m
const onDock=(x,y,m=0)=>lift.atTop()&&x>DOCK.at[0]-lift.HALF+m&&x<-BW/2+1&&Math.abs(y-DOCK.at[1])<lift.HALF-m      // the platform at the top, its sill and the slot
function inPillow(x,y,m){for(const p of B.pillows){const c=Math.cos(p.yaw*D),s=Math.sin(p.yaw*D),dx=x-p.c[0],dy=y-p.c[1];if(Math.abs(c*dx+s*dy)<p.r[0]-m&&Math.abs(-s*dx+c*dy)<p.r[1]-m)return true}return false}
const HIGH=190                                              // the robot does not stand on, or walk over, a heap higher than this
const walkable=(x,y)=>(onMattress(x,y,13)&&!inPillow(x,y,25)&&cl.topAt(x,y)<BH+HIGH)||onDock(x,y,8)
// where the robot stands on the duvet it sinks in: a fold of loose duvet squashes to about a third of its height under a foot (the cloth itself is not squashed)
const sunk=h=>h<=30?Math.max(0,h):30+.3*(h-30)
const ground=(x,y)=>{if(onMattress(x,y))return BH+sunk(Math.min(cl.topAt(x,y)-BH,260));const g=lift.ground(x,y);return g!==null?g:onDock(x,y)?BH:0}
bot.ground=ground

// ---- building
const DB=DECOR_BED,Q=DECOR
const METAL={color:'#3a3f42',mat:'metal',rough:.42},SOFTORANGE={color:KIT,mat:'plastic',rough:.35}
function build(){
 room();kit()
 const W=(NX-1)*S,Lg=(NY-1)*S,pane=DB.PRINT.pane(200,S/3,100),pin=DB.PRINT.stripes(200/3,S/3)
 duvet=DB.duvet({nx:NX,ny:NY,w:W,l:Lg,sub:3,thick:TH,box:200,colors:['#5d7f93','#f1ebdd','#8fa9b5'],face:pane,back:(u,v)=>pin(u,v)?2:1,rim:1})
 const cases=[{trim:'#8fa9b5',seed:3},{trim:'#8fa9b5',seed:9}]
 B.pillows.forEach((_,k)=>pillowObjs.push(DB.putParts(DB.pillowParts(RAD[0],RAD[1],RAD[2],cases[k]))))
 // a loop: a band of webbing sewn onto a square patch, upright on the duvet (its own z is away from the cloth)
 const band=[];for(let j=0;j<20;j++){const a=j/20*2*Math.PI;band.push([17*Math.cos(a),15*Math.sin(a),Math.max(0,2.4+1.5*Math.sin(a*2))])}
 const patch=merge([roundBox([-15,-31,-2.5],[15,-9,1.6],1.6,2)]),cross=merge(DB.stitches([[-12,-28,1.8],[12,-28,1.8],[12,-12,1.8],[-12,-12,1.8],[-12,-28,1.8],[12,-12,1.8]],4,2,.6))
 B.loops.forEach(()=>loopObjs.push([put(merge([tube(band,3.3,8,true),patch]),{color:KIT,mat:'cotton'}),put(cross,{color:'#fff0dc',mat:'cotton',cast:false})]))
 // the clip: two sprung jaws with ribbed pads, and the eye the cord is tied to
 clipObj=DB.putParts([[{color:'#f2b705',mat:'plastic',rough:.3},merge([roundBox([-14,-5.5,1],[13,5.5,4.6],1.6,2),roundBox([-14,-5.5,-4.6],[13,5.5,-1],1.6,2),P3.moved(roundBox([-1,-5,0],[13,5,2.6],1.2,1),mul(move(-14,0,5),Q.turnY(24)))])],[{color:'#23272a',mat:'rubber'},merge([...[-11,-7.5,-4].flatMap(x=>[box([x,-5,.2],[x+2,5,1.2]),box([x,-5,-1.2],[x+2,5,-.2])])])],[{color:'#cfd4d6',mat:'chrome'},merge([cylinder([5,-6.6,0],[5,6.6,0],2.3,12),ring([18,0,0],5,1.5,[0,1,0],16)])]])
 cordObj=put(tube([[0,0,0],[1,0,0]],2.6,7),{color:KIT,mat:'cotton',dynamic:true})
 postObj=DB.putParts([[METAL,merge([cylinder([PARK[0],0,43],[PARK[0],0,PARK[2]-9],2.6,12),cylinder([PARK[0],0,43],[PARK[0],0,47],7,16)])],[SOFTORANGE,tube([[PARK[0],-9,PARK[2]-3],[PARK[0],-7,PARK[2]-9],[PARK[0],7,PARK[2]-9],[PARK[0],9,PARK[2]-3]],2.4,8)]])
 scene.labels=[{text:'Reel',p:[-582,DOCK.y1-36,BH+216],dx:-40,dy:-70},{text:'Lift and charger',p:()=>[DOCK.at[0]-100,DOCK.y0,lift.z],dx:-150,dy:50},{text:'Corner post',p:RINGS[1],dx:30,dy:-50},{text:'Corner post',p:RINGS[3],dx:60,dy:30},{text:'Corner post',p:RINGS[2],dx:-120,dy:60},
  {text:'Loop',p:()=>loopPoint(B.use?B.use[0]:6),dx:-70,dy:-60},{text:'Clip',p:()=>clipAt(),dx:24,dy:30}]
 Object.assign(view,{az:-127,el:22,dist:4350,at:[90,-20,470],min:500,max:7000})
}
/** The room: nothing in here is touched by the duvet or the robot, apart from the mattress and the headboard, which are where the simulation has them. */
function room(){
 const x0=-2300,x1=2150,y0=-2700,y1=BL/2+56,wall='#c7c9bf'
 Q.planks({x0,y0,x1,y1,color:'#bb9a72',pattern:'herringbone',w:95})
 Q.wall({from:[x1,y1],to:[x0,y1],color:wall});Q.wall({from:[x1,y0],to:[x1,y1],color:wall})
 Q.rug({x0:-1250,y0:-1850,x1:1250,y1:60,style:'border',c:['#ddd5c4','#b9b3a2','#8b9a92','#c9b68f'],t:6})
 // the bed
 DB.headboard({at:[0,y1,0],w:2200,h:1130,t:56,z0:30,style:'channels',n:15,color:'#73857d',mat:'velvet'})
 DB.base({lo:[-BW/2-15,-BL/2-15,90],hi:[BW/2+15,BL/2,285],color:'#a59a87',legs:'#4a3426'})
 DB.mattress({lo:[-BW/2,-BL/2,283],hi:[BW/2,BL/2,BH],color:'#ebe7dd'})
 // beside it and on the walls
 Q.cabinet({at:[985,y1-275,0],w:470,d:380,h:560,rows:[['d'],['d']],legs:130,color:'#7a5338',mat:'walnut'})
 DB.bellClock({at:[1120,y1-250,560],turn:-24,color:'#73857d',time:[7,20]});Q.bookStack({at:[900,y1-290,560],turn:10,n:2,colors:['#e4dccb','#6d8795']});DB.glassOfWater({at:[1030,y1-360,560]})
 for(const x of [-725,985]){DB.sconce({at:[x,y1,1310]});scene.lamps.push({p:[x,y1-170,1390],color:'#ffcf94',power:.55,reach:1300})}
 Q.picture({at:[-265,y1,1560],w:440,h:560,art:'hills',frame:'brass',colors:['#8c9a92','#c9b68f','#73857d','#46586a']});Q.picture({at:[265,y1,1560],w:440,h:560,art:'leaf',frame:'brass',colors:['#b9a57f','#c9b68f','#73857d']})
 Q.window({at:[x1,-330,900],turn:-90,w:1500,h:1250,bars:[3,2],curtains:'#e9e1d0',rod:'#c9a259',closed:.12,drop:-880})
 Q.armchair({at:[1660,400,0],turn:-50,fabric:'#b9a78c',pillows:['#73857d'],legs:'#4a3426'});Q.floorLamp({at:[1370,770,0],h:1560,on:true});scene.lamps.push({p:[1370,770,1380],color:'#ffcf94',power:.5,reach:1200})
 Q.plant({at:[1830,-1330,0],h:1350,kind:'fig',r:165,color:'#e5dfd2',potMat:'ceramic'});Q.stool({at:[1180,30,0],h:400,r:150,color:'#7a5338'});Q.mug({at:[1160,10,400],color:'#e9e2d2',drink:'#4a2f1f'});Q.magazines({at:[1205,90,400],turn:20,colors:['#73857d','#e9e2d2']})
 scene.centre=[100,-300,300];scene.radius=2700;scene.sky='#e6e1d6';scene.sun=P3.norm([.50,-.72,.98]);Q.sunbeam({u:250,z:650,w:1500,h:1250,far:2300,cols:3,k:.30})
}
/** The lift, the reel with its arm, and the posts the loops are hung on. */
function kit(){
 lift.build()
 const WOODY={color:'#a67c55',mat:'oak',grain:[.04,.04,.002]},plate=(a,b,r=2)=>roundBox(a,b,r,2),screw=(x,y,z,d)=>cylinder([x,y,z],[x+d[0]*1.4,y+d[1]*1.4,z+d[2]*1.4],3.2,10)
 // the ramp on the cabinet's front corner: a board with a slippery strip on its slope, screwed on
 {const F=BEDSIM.FIN,x0=DOCK.x1-F[0],x1=DOCK.x1,y0=DOCK.y0-F[1],y1=DOCK.y0,z0=BH-F[2],q=5,wedge=(a,b,e,f)=>({p:[a,y0+e,z0+f,b,y0+e,z0+f,a,y1,z0+f*2.4,b,y1,z0+f*2.4,a,y1,BH-1.5+f*0,b,y1,BH-1.5],i:[0,2,1,1,2,3,0,1,4,1,5,4,0,4,2,1,3,5]})
  put(P3.facet(wedge(x0,x1,q,3)),{...WOODY})
  put(P3.facet({p:[x0+2,y0+2,z0+2,x1-2,y0+2,z0+2,x1-2,y1,BH,x0+2,y1,BH,x0,y0+3,z0,x1,y0+3,z0,x1,y1,BH-3,x0,y1,BH-3],i:[0,1,2,0,2,3,4,5,1,4,1,0,1,5,6,1,6,2,4,0,3,4,3,7]}),{color:'#c39a6e',mat:'oak',grain:[.04,.002,.04],rough:.3})
  put(merge([[.25,.30],[.62,.30],[.62,.70]].map(([u,v])=>screw(x0+.2,y0+F[1]*(.35+.6*u),z0+F[2]*(.35+.6*u)*v+20,[-1,0,0]))),{color:'#c9cdd0',mat:'steel',cast:false})}
 // the reel: a housing on the back panel, its drum of cord behind a window, the arm that carries the cord across the slot
 {const y=DOCK.y1-18,z=BH+183,x=-582
  put(merge([plate([x-34,y-36,z-36],[x+34,y,z+36],9),plate([x-40,y-6,z-44],[x+40,y,z+44],3)]),METAL)
  put(P3.moved(DECOR.lathe(0,0,[[0,0],[27,0],[27,3],[21,4],[21,12],[27,13],[27,16],[9,16],[8,18],[0,18]],32),mul(move(x,y-35,z),turnX(90))),{color:'#c9cdd0',mat:'steel'})
  put(merge([5.2,7.4,9.6,11.6].map(k=>ring([x,y-35-k,z],22.4,1.5,[0,1,0],30))),SOFTORANGE)
  put(merge([[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>screw(x+a*34,y-6,z+b*38,[0,-1,0]))),{color:'#c9cdd0',mat:'steel',cast:false})
  put(cylinder([x+24,y-36.6,z+27],[x+24,y-35,z+27],2.6,12),{color:'#8ff0b4',emit:1.1,mat:'flat',cast:false})
  put(merge([tube([[x,DOCK.y1-34,z+30],[x,DOCK.y1-34,EYE[2]+16+140],[x,DOCK.y1-34,EYE[2]+30],[x+12,DOCK.y1-35,EYE[2]+18],[-545,EYE[1],EYE[2]+16],[EYE[0],EYE[1],EYE[2]+16]].slice(2),4,10),cylinder([x,DOCK.y1-34,BH+120],[x,DOCK.y1-34,EYE[2]+28],4,12),cylinder([x,DOCK.y1-34,BH+140],[x,DOCK.y1-34,BH+152],8,16)]),METAL)}
 // the posts: a clamp on the bed's side, a round upright with a cap, an arm, and at its end an eye with a glazed ring and a peg
 const eye_=(R,peg)=>[[SOFTORANGE,ring([R[0],R[1],R[2]+2],9,3,[0,1,0],26)],[METAL,merge([cylinder([R[0],peg,R[2]-12],[R[0],peg,R[2]+10],2.6,12),cushion([R[0],peg,R[2]+11],[4.2,4.2,3.4],1,1,8),tube([[R[0],R[1],R[2]+12],[R[0],(R[1]+peg)/2,R[2]+12],[R[0],peg,R[2]-10]],2.4,8)])]]
 const out=[];for(const [q,ex,ey] of [[1,505,530],[2,RINGS[2][0],-BL/2-24],[3,RINGS[3][0],-BL/2-24]]){const R=RINGS[q],sx=q===1?1:0,sy=q===1?0:-1,top=R[2]+12
  out.push([METAL,merge([cylinder([ex+sx*6,ey+sy*0,150],[ex+sx*6,ey,top-10],7.5,18),tube([[ex+sx*6,ey,top-12],[ex+sx*5,ey-sy*2,top-3],[ex-sx*4,ey-sy*9,top],[R[0],R[1],top]],4,12)])])
  const c=(z)=>q===1?plate([BW/2+13,ey-26,z],[BW/2+27,ey+26,z+44],5):plate([ex-26,-BL/2-32,z],[ex+26,-BL/2-13,z+44],5);out.push([{color:'#c9a259',mat:'brass'},merge([c(150),c(236)])])
  out.push([{color:'#2a2e30',mat:'rubber'},merge([cylinder([ex+sx*6,ey,136],[ex+sx*6,ey,150],9,18),q===1?P3.moved(DECOR.lathe(0,0,[[0,0],[13,0],[14,4],[13,12],[0,13]],16),mul(move(BW/2+27,ey,258),DECOR.turnY(90))):P3.moved(DECOR.lathe(0,0,[[0,0],[13,0],[14,4],[13,12],[0,13]],16),mul(move(ex,-BL/2-32,258),turnX(90)))])]);out.push(...eye_(R,R[1]+(R[1]>0?-14:14)))}
 out.push(...eye_([EYE[0],EYE[1],EYE[2]+4],EYE[1]-14));DB.putParts(out)
}
function drawDuvet(){duvet.update(cl.X)}
/** Where a loop is drawn: on the duvet's upper side, standing the way the cloth lies there. */
function loopModel(i){
 const j=i%NX,r=(i-j)/NX,a=cl.pos(cl.id(r,Math.max(0,j-1))),b=cl.pos(cl.id(r,Math.min(NX-1,j+1))),c=cl.pos(cl.id(Math.max(0,r-1),j)),d=cl.pos(cl.id(Math.min(NY-1,r+1),j)),p=cl.pos(i)
 let n=P3.norm(P3.cross(P3.sub(b,a),P3.sub(d,c)));if(n[2]<0)n=P3.mulS(n,-1);const u=P3.norm(P3.sub(d,c)),y=P3.norm(P3.sub(u,P3.mulS(n,P3.dot(u,n)))),x=P3.cross(y,n),o=P3.add(P3.add(p,P3.mulS(n,TH+2.5)),P3.mulS(y,12))
 return [...x,0,...y,0,...n,0,...o,1]
}
const over=i=>{const p=cl.pos(i);return [p[0],p[1],p[2]+TH+3]}       // just above point i of the duvet
const loopPoint=k=>over(B.loops[k])
const parkPoint=[EYE[0]+6,EYE[1],EYE[2]+19]                 // the clip rests on top of the reel's arm
function clipAt(){
 if(clip.state==='park')return parkPoint
 if(clip.state==='tray')return at(P3.robotBase(),PARK)
 if(clip.state==='claw')return at(P3.legFrames()[clip.leg][2],GRIPP)
 const p=cl.pos(clip.at);return [p[0]+clip.off[0],p[1]+clip.off[1],p[2]+clip.off[2]]
}
// the cord lies on whatever is under it
const surface=(x,y)=>Math.max(cl.topAt(x,y),onMattress(x,y)||(x>DOCK.x0&&x<DOCK.x1&&y>DOCK.y0&&y<DOCK.y1)?BH:0)
const stops=()=>[EYE,...(clip.via?[RINGS[clip.via]]:[]),clipAt()]
function cordPath(){
 const st=stops(),pts=[]
 for(let s=0;s<st.length-1;s++){
  const a=st[s],b=st[s+1],n=Math.max(2,Math.ceil(dist(a,b)/30))
  for(let k=s?1:0;k<=n;k++){const u=k/n,x=a[0]+(b[0]-a[0])*u,y=a[1]+(b[1]-a[1])*u;pts.push([x,y,Math.max(a[2]+(b[2]-a[2])*u,k&&k<n?surface(x,y)+4:0)])}
 }
 for(let r=0;r<2;r++)for(let k=1;k<pts.length-1;k++)pts[k][2]=Math.max(pts[k][2],(pts[k-1][2]+pts[k+1][2])/2-6)        // no sharp dips: a taut cord bridges them
 return pts
}
const cordOut=()=>{if(clip.state==='park')return 0;const st=stops();let L=0;for(let k=1;k<st.length;k++)L+=dist(st[k-1],st[k]);return L}

// ---- pillows: pushed by the robot's front feet, squared up by the headboard
function pushPillows(){
 const feet=[0,1].map(i=>sim.feet[i]),K2=150*150
 for(const p of B.pillows){
  const hx=p.r[0]*.92,hy=p.r[1]*.92
  for(let it=0;it<3;it++){
   const c=Math.cos(p.yaw*D),s=Math.sin(p.yaw*D),hits=[]
   for(const f of feet){
    const dx=f[0]-p.c[0],dy=f[1]-p.c[1],lx=c*dx+s*dy,ly=-s*dx+c*dy,ex=hx+24-Math.abs(lx),ey=hy+24-Math.abs(ly);if(ex<=0||ey<=0)continue
    const nl=ex<ey?[Math.sign(lx)||1,0]:[0,Math.sign(ly)||1];hits.push({r:[dx,dy],n:[c*nl[0]-s*nl[1],s*nl[0]+c*nl[1]],d:Math.min(ex,ey)})
   }
   for(const [sx,sy] of [[1,1],[-1,1],[1,-1],[-1,-1]]){const rx=c*sx*hx-s*sy*hy,ry=s*sx*hx+c*sy*hy,over=p.c[1]+ry-(BL/2-8);if(over>0)hits.push({r:[rx,ry],n:[0,1],d:over})}
   for(const h of hits){const rn=h.r[0]*h.n[1]-h.r[1]*h.n[0],k=h.d/(1+rn*rn/K2);p.c[0]-=h.n[0]*k;p.c[1]-=h.n[1]*k;p.yaw-=rn*k/K2/D}
   if(hits.length)cl.wake()
  }
 }
}

// ---- where to stand so that a front claw can reach a point
const LEAN=[0,1].map(i=>P3.leanFor(i,legs.map((_,k)=>home(k))))
const bodyPoint=W=>{const b=bodyPose();return [...toBody(b,W),W[2]-bot.z-sim.h]}
const canReach=(i,p,claw=60)=>P3.reach(i,p,GRIPP,claw,-90,-150,-20)
// a loop is a ring 34 mm across and the clip has an open mouth, so the claw need not arrive exactly: within NEAR mm catches it
const AROUND=[];for(const z of [0,10,20,-8,30])for(const [x,y] of [[0,0],[12,0],[-12,0],[0,12],[0,-12],[24,0],[-24,0],[0,24],[0,-24],[17,17],[17,-17],[-17,17],[-17,-17]])AROUND.push([x,y,z])
AROUND.sort((a,b)=>Math.hypot(...a)-Math.hypot(...b))
/** Arm pose that brings the claw to p (body frame) or as near as it can get within 38 mm, for the claw both open and closed. */
function aim(i,p,loose=true){
 for(const o of loose?AROUND:AROUND.slice(0,1)){const t=[p[0]+o[0],p[1]+o[1],p[2]+o[2]],q=canReach(i,t);if(q&&canReach(i,t,10))return {q,p:t,miss:Math.hypot(...o)}}
 return null
}
function standFor(W,strict){
 return standWith(W,false)||(strict?null:standWith(W,true))
}
function standWith(W,loose,why){
 let best=null;const cur=sim.pose
 for(const i of [0,1])for(let th=0;th<360;th+=10)for(const r of [35,48,60,75,90,100])for(const psi of [-8,12,32]){
  const a=SY[i]*psi*D,T=[C.HX+r*Math.cos(a),SY[i]*C.HY+r*Math.sin(a)],o=toWorld([0,0,th],[T[0]+LEAN[i][0],T[1]+LEAN[i][1]]),pose=[W[0]-o[0],W[1]-o[1],th]
  const feet=legs.map((_,k)=>toWorld(pose,home(k)));if(!feet.every(f=>walkable(f[0],f[1]))){if(why){why.feet++;if(feet.every(f=>onMattress(f[0],f[1],13)||onDock(f[0],f[1],8)))why.high++};continue}
  const gs=feet.map(f=>ground(f[0],f[1])),g=(gs[0]+gs[1]+gs[2]+gs[3])/4,p=[T[0],T[1],W[2]-g-set.height]
  if(Math.max(...gs)-Math.min(...gs)>55||p[2]>100||p[2]<-110){if(why){if(Math.max(...gs)-Math.min(...gs)>55)why.slope++;else why.z++};continue}        // not on a slope, and nothing far above or below its feet
  const hit=aim(i,p,loose);if(!hit){if(why)why.aim++;continue}
  const edge=Math.min(BW/2-Math.abs(pose[0]),BL/2-Math.abs(pose[1])),cost=Math.hypot(pose[0]-cur[0],pose[1]-cur[1])+1.2*Math.abs(P3.wrap(th-cur[2]))+(onMattress(pose[0],pose[1])?2*Math.max(0,190-edge):0)+4*hit.miss+5*Math.max(0,g-BH-TH-4)        // rather on bare mattress than on the duvet
  if(!best||cost<best.cost)best={pose,leg:i,cost}
 }
 return best
}

// ---- the routine
const STEPS=['Ride the lift up from the charger','Fetch the clip from the reel','Spread the heap: clip its low edge, and the reel pulls it out to a corner','Hang a loop on each of the four corner posts','Nudge folded-back edges over the sides and the foot','Push the pillows square','Put the clip away','Ride back down and charge']
const POST=['the reel’s arm','the post at the head, far side','the post at the foot, near side','the post at the foot, far side']
let stepNow=-1
const say=t=>{$('#task').textContent=t}
function step(k){stepNow=k;document.querySelectorAll('#steps li').forEach((li,n)=>{li.className=n<k?'done':n===k?'now':''})}
const fail=m=>{const e=new Error(m);e.user=true;failed={m,clip:clipAt().map(Math.round),state:clip.state,via:clip.via,pose:sim.pose.slice()};throw e}
let failed=null
const MID=[-345,372,90]                                    // on the mattress just across from the lift, still facing the way it rode up
// finding a way round the heap: a coarse grid of places on the mattress where the robot's whole footprint is low
const GX=9,GY=15,cell=(a,b)=>[-360+a*90,-840+b*90]
const lowAt=(x,y)=>[[0,0],[100,95],[-100,95],[100,-95],[-100,-95]].every(([u,v])=>walkable(x+u,y+v))
const clearLine=(a,b)=>{const n=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/45);for(let k=0;k<=n;k++){const u=k/(n||1);if(!lowAt(a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u))return false}return true}
function route(from,to){
 if(clearLine(from,to))return []
 const ok=new Uint8Array(GX*GY),id=(a,b)=>b*GX+a,near=p=>{let best=-1,d=1e9;for(let b=0;b<GY;b++)for(let a=0;a<GX;a++){if(!ok[id(a,b)])continue;const c=cell(a,b),e=Math.hypot(c[0]-p[0],c[1]-p[1]);if(e<d){d=e;best=id(a,b)}}return best}
 for(let b=0;b<GY;b++)for(let a=0;a<GX;a++)ok[id(a,b)]=lowAt(...cell(a,b))?1:0
 const s=near(from),t=near(to);if(s<0||t<0)return null
 const cost=new Float32Array(GX*GY).fill(1e9),prev=new Int16Array(GX*GY).fill(-1),open=[s];cost[s]=0
 while(open.length){
  let k=0;for(let q=1;q<open.length;q++)if(cost[open[q]]<cost[open[k]])k=q
  const u=open.splice(k,1)[0];if(u===t)break
  const a=u%GX,b=(u-a)/GX
  for(let da=-1;da<=1;da++)for(let db=-1;db<=1;db++){const x=a+da,y=b+db;if((!da&&!db)||x<0||y<0||x>=GX||y>=GY||!ok[id(x,y)])continue;if(da&&db&&(!ok[id(a+da,b)]||!ok[id(a,b+db)]))continue
   const v=id(x,y),c=cost[u]+Math.hypot(da,db);if(c<cost[v]){cost[v]=c;prev[v]=u;open.push(v)}}
 }
 if(prev[t]<0&&s!==t)return null
 let path=[];for(let u=t;u>=0;u=prev[u])path.unshift(cell(u%GX,(u-u%GX)/GX))
 for(let k=0;k<path.length-2;)if(clearLine(path[k],path[k+2]))path.splice(k+1,1);else k++          // cut the corners it can
 while(path.length&&clearLine(from,path[0])&&(path.length>1?clearLine(from,path[1]):clearLine(from,to)))path.shift()
 return path
}
function* goTo(pose,top=85){
 const side=p=>p[0]<-512
 if(side(sim.pose)!==side(pose))yield* P3.walk(MID,top,12,6)
 if(!side(pose)){
  const path=route(sim.pose,pose)
  if(path)for(const p of path)yield* P3.walk([p[0],p[1],sim.pose[2]],top,30,20)        // round the heap, without turning on the way
 }
 yield* P3.walk(pose,top,5,3)
}
/** Walk to where a claw can reach the point W() and free that leg. */
function* reachFor(W,what,soft){
 for(let n=0;n<3;n++){
  const s=standFor(W());if(!s){if(soft)return false;fail(what+' is out of Nanobot’s reach.')}
  yield* goTo(s.pose);yield* P3.freeLeg(s.leg)
  if(aim(s.leg,bodyPoint(W())))return true
  yield* P3.plantLeg()
 }
 if(soft)return false
 fail('Nanobot could not line its claw up with '+what+'.')
}
function* hand(W,claw){
 const i=sim.arm.leg,hit=aim(i,bodyPoint(W));if(!hit)fail('That turned out to be just out of reach.')
 const p=hit.p,down=[...hit.q.slice(0,3),claw]
 const up=[40,25].map(d=>canReach(i,[p[0],p[1],p[2]+d],claw)).find(q=>q)
 if(up)yield* P3.armVia(up);yield* P3.arm(down,90)
}
function* claw(a){const q=sim.arm.q.slice();q[3]=a;yield* P3.arm(q)}
function* grab(W,what){yield* reachFor(W,what);yield* hand(W(),60);yield* claw(10);clip.leg=sim.arm.leg;clip.state='claw'}
function* toTray(){yield* P3.armVia([...PARKQ,10],150);yield* claw(60);clip.state='tray';yield* P3.plantLeg()}
function* fromTray(){yield* P3.armVia([...PARKQ,60],150);yield* claw(10);clip.leg=sim.arm.leg;clip.state='claw'}
const rehang=()=>{if(B.use)B.hung.forEach((h,q)=>{if(h)for(const c of B.patches[B.use[q]])if(!cl.pins.has(c))cl.pins.set(c,cl.pos(c))})}
function* settle(max=5){for(let t=0;t<max&&!(cl.st.asleep||cl.st.busy<.02);t+=P3.TICK)yield}
/** Somewhere to stand on bare mattress, clear of the cord and of what it will drag. The lift if there is nowhere. */
function clearSpot(a){
 const p=cl.pos(a.h),R=RINGS[a.q],L=Math.hypot(R[0]-p[0],R[1]-p[1])||1;let best=null
 const bare=(x,y)=>[[0,0],[110,100],[-110,100],[110,-100],[-110,-100]].every(([u,v])=>onMattress(x+u,y+v,13)&&!inPillow(x+u,y+v,25)&&cl.topAt(x+u,y+v)<BH+4)
 for(let b=0;b<GY;b++)for(let c=0;c<GX;c++){
  const [x,y]=cell(c,b),t=lim(((x-p[0])*(R[0]-p[0])+(y-p[1])*(R[1]-p[1]))/(L*L),0,1),away=Math.hypot(x-p[0]-(R[0]-p[0])*t,y-p[1]-(R[1]-p[1])*t)
  if(away<300||!bare(x,y)||route(sim.pose,[x,y])===null)continue
  const d=Math.hypot(x-sim.pose[0],y-sim.pose[1])+.5*Math.hypot(x-R[0],y-R[1]);if(!best||d<best.d)best={d,pose:[x,y,sim.pose[2]]}
 }
 return best?best.pose:DOCK.home
}
const lim=(v,a,b)=>Math.min(b,Math.max(a,v))
/** The reel winds the cord in until the clip is at the ring, or the cord goes tight (returns true). */
function* pull(a){
 const R=RINGS[a.q],end=a.type==='hang'?STOP:BEDSIM.SHORT;let cord=dist(cl.pins.get(a.h)||cl.pos(a.h),R),t=0,hot=0
 reel.act=a;reel.last=cord;reel.pulls++
 while(cord>end&&t<40&&hot<.33){cord=Math.max(end,cord-REEL*P3.TICK);reel.want=cord;t+=P3.TICK;hot=t>.5&&cl.st.pull>TIGHT?hot+P3.TICK:0;yield}
 yield* P3.wait(.8);return hot>=.33
}
function* pushPillow(p){
 const hy=p.r[1]*.92,from=[p.c[0],p.c[1]-hy-200,90],to=[p.c[0],BL/2-8-2*hy-24-122,90]
 yield* goTo(from);pushing=true;yield* P3.walk(to,35,4,3);yield* P3.wait(.3);pushing=false
 yield* P3.walk([to[0],to[1]-70,90],60,8,4)
}
function* makeBed(){
 while(bg)yield
 yield* settle(8)                                           // let the duvet come to rest first
 clock=0;took=null;reel.peak=0;reel.pulls=0
 step(0);if(!lift.atTop()||lift.sitting()){yield* lift.ride('up',say);say('Standing up');yield* lift.stand()}
 step(1);say('Fetching the clip from the reel')
 if(clip.state!=='tray'){yield* grab(clipAt,'the clip');yield* toTray()}
 for(let acts=0,misses=0;;acts++){
  yield* settle()
  const a=BEDSIM.next(B,W=>!!standFor(W,true),q=>!q||!!standFor(RINGS[q]))
  if(a.type==='done')break
  if(a.type==='stuck')fail('Nanobot is stuck: no loop lies on top where it can reach, and there is no low edge of the heap left to pull. Drag the duvet about, or throw it on again.')
  if(acts>=MOVES)fail('Nanobot gave up after '+MOVES+' pulls without finding all four loops. Drag the duvet about, or throw it on again.')
  const hang=a.type==='hang',W=()=>{const p=cl.pos(a.h);return [p[0]+a.off[0],p[1]+a.off[1],p[2]+a.off[2]]}
  step(hang?3:2)
  if(a.q){
   say('Taking the cord to '+POST[a.q]);yield* reachFor(()=>RINGS[a.q],'That post')
   say('Laying the cord in the post’s ring');yield* hand(RINGS[a.q],60);clip.via=a.q;yield* P3.wait(.3);yield* P3.plantLeg()
  }
  say(hang?'A loop lies on top. Walking to it':B.use?'The next loop is buried. Walking to the low edge of the heap':'No loop in sight. Walking to the low edge of the heap')
  if(!(yield* reachFor(W,'',true))){                      // the heap has shifted since it chose: take the cord out of the ring again and choose afresh
   say('The duvet has shifted and that spot is out of reach now. Choosing again')
   if(clip.via){yield* reachFor(()=>RINGS[clip.via],'That post');yield* hand(RINGS[clip.via],60);clip.via=0;yield* P3.plantLeg()}
   B.mem.last=a.h;if(hang&&!B.hung.some(h=>h))B.use=null;misses++;if(misses>4)fail('Nanobot could not get its claw to the duvet where it wanted to, five times over. Drag the duvet about, or throw it on again.')
   continue
  }
  say(hang?'Clipping onto the loop':'Clipping onto the duvet')
  yield* fromTray();yield* hand(W(),10);clip.state='on';clip.at=a.h;clip.off=a.off;yield* claw(60);yield* P3.plantLeg()
  say('Stepping clear of the cord');yield* goTo(clearSpot(a))
  say(hang?'The reel pulls the loop to '+POST[a.q]:'The reel pulls that edge out towards '+POST[a.q]);const tight=yield* pull(a)
  if(tight)say('The cord went tight before it got there. Letting go')
  yield* grab(clipAt,'the clip')
  if(hang&&!tight){say('Hanging the loop on the post’s peg');B.hung[a.q]=true;yield* P3.wait(.4)}
  reel.want=null;if(!(hang&&!tight))cl.release(a.cells);rehang()
  yield* toTray();clip.via=0
 }
 step(4)
 for(let round=0;round<3;round++){
  yield* settle();const F=BEDSIM.flaps(B);if(!F.length)break
  for(const f of F){
   say('The duvet’s '+f.side+' edge is folded back on the bed. Nudging it over')
   yield* P3.walk(f.from,85,8,5);nudge=f;yield* P3.walk(f.to,40,5,4);yield* P3.wait(.2);nudge=null
   yield* P3.walk([(f.from[0]+f.to[0])/2,(f.from[1]+f.to[1])/2,f.from[2]],70,10,5)
  }
 }
 step(5)
 say('Pushing the pillows square against the headboard')
 for(const p of B.pillows.slice().sort((a,b)=>b.c[0]-a.c[0]))yield* pushPillow(p)
 step(6);say('Putting the clip back on the reel')
 yield* reachFor(()=>parkPoint,'The reel');yield* fromTray();yield* hand(parkPoint,10);clip.state='park';yield* claw(60);yield* P3.plantLeg()
 step(7);say('Going back to the lift');yield* goTo(DOCK.home);yield* lift.ride('down',say)
 took=clock;step(8);say('Bed made in '+time(took)+', with '+reel.pulls+' pulls of the reel. The duvet covers '+Math.round(BEDSIM.covered(B)*100)+'% of the mattress below the pillows.')
}
const MOVES=22,TIGHT=30                                    // it gives up after this many pulls; the reel stops if the pull passes this many newtons
function* guarded(g){
 busy=true
 try{yield* g}catch(e){if(!e.user)throw e;say(e.message);yield* tidyUp()}
 busy=false;marks()
}
/** After a stop or a failure: the clip goes back to the reel, the leg back to the floor. Loops already hung stay hung. */
function* tidyUp(){
 if(reel.want!==null&&reel.act&&!(reel.act.type==='hang'&&B.hung[reel.act.q]))cl.release(reel.act.cells)
 if(clip.state==='on'&&reel.want===null)cl.release(cl.patch((clip.at/NX)|0,clip.at%NX,1))
 reel.want=null;pushing=false;nudge=null;rehang()
 if(sim.arm)yield* P3.plantLeg()
 if(clip.state!=='tray'){clip.state='park'};clip.via=0
 sim.order=[0,0,0]
}
const onLift=()=>sim.feet.every(f=>lift.onPlatform(f[0],f[1],5))
const time=s=>Math.floor(s/60)+':'+String(Math.floor(s%60)).padStart(2,'0')
let seed=11
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
/** The page opens with the duvet already lying in its heap: the place where the first throw comes to rest, stored in bed-heap.js. */
function heap(){
 const b=atob(BED_HEAP.points),v=k=>{const n=b.charCodeAt(2*k)|b.charCodeAt(2*k+1)<<8;return (n>32767?n-65536:n)/10}
 BED_HEAP.pillows.forEach((p,k)=>{B.pillows[k].c[0]=p[0];B.pillows[k].c[1]=p[1];B.pillows[k].yaw=p[2]});seed=BED_HEAP.seed
 cl.layout((i,j)=>{const k=3*cl.id(i,j);return [v(k),v(k+1),v(k+2)]});cl.st.asleep=true
}
function start(what,forceSeed){
 if(what==='make'){P3.run(()=>guarded(makeBed()))}
 else if(what==='stop'){P3.run(()=>guarded((function*(){say('Stopped.');step(-1);lift.target=lift.z;yield* tidyUp()})()))}
 else{
  if(what!=='first')seed=forceSeed??(performance.now()|0)+1
  step(-1);took=null;say(what==='first'?'':'Someone got up and threw the duvet back on the bed.')
  reel.want=null;if(what==='first')heap();else bg=BEDSIM.crumple(B,rnd,P3.TICK)
  P3.run(()=>guarded((function*(){yield* tidyUp();if(clip.state==='tray')clip.state='park';if(what!=='first'){if(!onLift())yield* goTo(DOCK.home);yield* lift.ride('down',say);say('')}})()))
 }
 marks()
}

// ---- every tick and every frame
let odd=0
app.tick=dt=>{
 BEDSIM.plough(B,nudge?sim.pose:null,nudge)
 lift.step(dt,sim.feet.map(f=>[f[0],f[1]]),P3.still())
 if(busy)clock+=dt
 if(bg&&bg.next().done)bg=null
 if(drag){const p=cl.pins.get(drag.cells[4])||cl.pos(drag.cells[4]),d=P3.sub(drag.to,p),l=P3.len(d),k=Math.min(1,7/(l||1));cl.shift(drag.cells,[d[0]*k,d[1]*k,d[2]*k])}
 if(pushing)pushPillows()
 if(++odd&1)return                                         // the duvet steps at half the robot's rate
 let reeled=0
 if(reel.want!==null){const a=reel.act,left=BEDSIM.wind(B,a.cells,a.h,RINGS[a.q],reel.want);if(left>=reel.want-1e-6){reeled=Math.max(0,reel.last-reel.want)};reel.last=reel.want}
 cl.step(reeled);if(reeled&&cl.st.pull>reel.peak)reel.peak=cl.st.pull
}
let drawn=-1,shown=0
app.frame=dt=>{
 lift.frame()
 if(cl.st.t!==drawn){drawDuvet();drawn=cl.st.t}
 B.pillows.forEach((p,k)=>{const m=mul(move(...p.c),turnZ(p.yaw));for(const o of pillowObjs[k])o.model=m})
 B.loops.forEach((_,k)=>{const m=loopModel(B.loops[k]);for(const o of loopObjs[k])o.model=m})
 const h=clipAt();const cm=move(...h),pm=P3.robotBase();for(const o of clipObj)o.model=cm;for(const o of postObj)o.model=pm
 cordObj.visible=clip.state!=='park';if(cordObj.visible)refresh(cordObj.mesh,tube(cordPath(),2.6,7))
 if(follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0],b[1],bot.z+60];view.at=view.at.map((v,k)=>v+(to[k]-v)*e)}
 if(performance.now()-shown>150){
  shown=performance.now()
  P3.stats([['Mattress covered',Math.round(BEDSIM.covered(B)*100)+'%'],['Loops hung',B.hung.filter(h=>h).length+' of 4'],['Pulls of the reel',String(reel.pulls)],['Pull on the cord',reel.want!==null?cl.st.pull.toFixed(1)+' N':'–'],['Largest pull',reel.peak.toFixed(1)+' N'],['Time',time(took??clock)]])
  $('#why').innerHTML='Nanobot weighs about 0.7 kg, so with perfect grip its feet could pull about 4 N, and it would be standing on the thing it pulls. The reel on the station pulls from fixed points instead, and stops if the cord goes tighter than '+TIGHT+' N. Largest pull on the cord in this run: <b style="display:inline">'+reel.peak.toFixed(1)+' N</b>, worked out for a 1.6 kg duvet that grips the sheet with a friction of 0.45. Neither number has been measured.'
 }
}
// dragging the duvet with the mouse
function pick(r){
 let best=null,bt=1e9
 for(let i=0;i<cl.n;i++){const p=cl.pos(i),v=P3.sub(p,r.from),t=P3.dot(v,r.dir),d2=P3.dot(v,v)-t*t;if(d2<60*60&&t<bt){bt=t;best=i}}
 return best
}
app.onGrab=r=>{
 const i=pick(r);if(i===null)return false
 const p=cl.pos(i);drag={cells:cl.patch((i/NX)|0,i%NX,1),at:p,to:p,fwd:r.forward}
 if(drag.cells.length<9)drag.cells=[...drag.cells,...Array(9).fill(i)].slice(0,9)
 drag.cells[4]=i;return true
}
app.onDrag=r=>{
 if(!drag)return
 const t=P3.dot(P3.sub(drag.at,r.from),drag.fwd)/P3.dot(r.dir,drag.fwd),p=P3.add(r.from,P3.mulS(r.dir,t))
 p[2]=Math.max(p[2],onMattress(p[0],p[1],-TH)?BH+TH+2:TH+2);drag.to=p
}
app.onDrop=()=>{if(drag){cl.release([...new Set(drag.cells)]);drag=null;rehang()}}

// ---- the page
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
 $('#make').disabled=busy&&stepNow>=0&&stepNow<8
}
function page(){
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 P3.buttons('#views',['Whole bed','From the foot','From above','Lift side'],n=>{follow=false;Object.assign(view,{'Whole bed':{az:-127,el:22,dist:4350,at:[90,-20,470]},'From the foot':{az:-90,el:24,dist:3900,at:[0,0,430]},'From above':{az:-90,el:88,dist:4300,at:[0,0,430]},'Lift side':{az:-119,el:17,dist:2500,at:[-420,300,470]}}[n]);marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],(n,b)=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{follow=!follow;if(follow)view.dist=Math.min(view.dist,1700);marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#make').onclick=()=>start('make');$('#stop').onclick=()=>start('stop');$('#mess').onclick=()=>start('mess')
}
build();page();lift.seat();app.speed=4
start('first')
marks();P3.start()
return {B,clip,reel,lift,start,standFor,standWith,get failed(){return failed},walkable,loopPoint,clipAt,route,get busy(){return busy},get step(){return stepNow},get clock(){return clock}}
})()
