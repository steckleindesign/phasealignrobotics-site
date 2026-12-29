'use strict'
// Socks to the laundry bag, toys to the toy bag: a child's bedroom floor, the things on it, and the routine. Loaded after play3d.js.
// x along the bed, y towards the wall behind the bed, z up. mm, seconds, kg; so forces are in thousandths of a newton (mN).
// The things are simulated: small balls held together as a stiff body, a sock or a shirt, that fall, slide, roll, pile up and get pushed.
// The robot is moved by the same gait and arm solver as on the other pages and pushes whatever it touches.
const HAMPER=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,moved,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}}),refresh=live?P3.refresh:()=>{}
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),bell=()=>(rnd()+rnd()+rnd()+rnd()-2)*1.73     // bell: spread 1 round 0
const hyp=(a,b,c,d)=>Math.sqrt(a*a+b*b+(c===undefined?0:c*c)+(d===undefined?0:d*d)),flat=(x,y)=>Math.atan2(y,x)/D

// ---- the room
const ROOM={x0:-1550,x1:1600,y0:-1250,y1:1150},BED={x0:-1500,x1:420,y0:235,y1:1135,under:240,top:430},SHELF={x0:-1550,x1:-1240,y0:-1250,y1:-520}
const RUG={x0:-850,y0:-760,x1:450,y1:110,h:7},TALL={x:1425,y:25,r:150,h:550}
const BR=400,HEM=4.5                                       // the floor bags: how far from the middle to the cord in the hem, and half the thickness of that hem
const bags=[{name:'laundry bag',cls:'laundry',c:[1020,640],s:0},{name:'toy bag',cls:'toy',c:[1020,-610],s:0}]
const solids=[]                                            // {name, x0,y0,x1,y1,z0,z1}
const solid=(name,lo,hi)=>{solids.push({name,x0:lo[0],y0:lo[1],z0:lo[2],x1:hi[0],y1:hi[1],z1:hi[2]});return box(lo,hi)}
const POSTS=[[BED.x0,BED.y0],[BED.x1-60,BED.y0],[BED.x0,BED.y1-60],[BED.x1-60,BED.y1-60]]
solid('wall',[ROOM.x0-400,ROOM.y1,0],[ROOM.x1+400,ROOM.y1+400,2400]);solid('wall',[ROOM.x0-400,ROOM.y0-400,0],[ROOM.x0,ROOM.y1+400,2400])
solid('wall',[ROOM.x1,ROOM.y0-400,0],[ROOM.x1+400,ROOM.y1+400,2400]);solid('wall',[ROOM.x0-400,ROOM.y0-400,0],[ROOM.x1+400,ROOM.y0,2400])
for(const [x,y] of POSTS)solid('bed leg',[x,y,0],[x+60,y+60,BED.under])
solid('bed',[BED.x0,BED.y0,BED.under],[BED.x1,BED.y1,BED.top]);solid('shelf',[SHELF.x0,SHELF.y0,0],[SHELF.x1,SHELF.y1,620])
solid('tall hamper',[TALL.x-TALL.r,TALL.y-TALL.r,0],[TALL.x+TALL.r,TALL.y+TALL.r,TALL.h])
const RUGBOX={name:'rug',x0:RUG.x0,y0:RUG.y0,z0:-20,x1:RUG.x1,y1:RUG.y1,z1:RUG.h,rug:true}
const inRug=(x,y)=>x>RUG.x0&&x<RUG.x1&&y>RUG.y0&&y<RUG.y1
const onBag=(x,y)=>{for(const b of bags)if(b.s<.02&&hyp(x-b.c[0],y-b.c[1])<BR)return b;return null}
bot.ground=(x,y)=>{const d=Math.min(x-RUG.x0,RUG.x1-x,y-RUG.y0,RUG.y1-y);return d>0?RUG.h*Math.min(1,d/12):onBag(x,y)?1.5:0}

// ---- the things: balls of a given radius, and what holds them together
const G=9810,N=900,ITERS=5,CELLS=64
const X=new Float64Array(3*N),P=new Float64Array(3*N),V=new Float64Array(3*N),W=new Float64Array(N),M=new Float64Array(N),R=new Float64Array(N),RF=new Float64Array(N)
let used=0
const things=[]
/** Friction of each kind of thing on: wood, rug, the bags' cloth, the tipping tray's smooth plastic. All assumed. */
const MU={sock:[.4,.85,.4,.28],shirt:[.4,.9,.4,.28],block:[.38,.6,.35,.26],car:[.38,.6,.35,.26],ball:[.5,.6,.5,.4],teddy:[.35,.8,.38,.3],book:[.3,.55,.35,.26]}
function add(o,pts){
 // every thing gets the same fields in the same order, which keeps the loops below fast
 const t={kind:'',cls:'',name:'',color:'',trim:'',mass:0,asleep:false,quiet:0,lock:null,fails:0,why:'',hit:0,n:pts.length,a:used,q:[0,0,0,1],c:[0,0,0],lo:[0,0,0],hi:[0,0,0],links:null,LI:null,LR:null,LK:null,rigid:false,soft:1,round:false,wheels:false,big:false,hard:'',skip:null,ij:null,ix:null,self:null,age:0,
  fx:0,fy:0,drag:0,speed:0,on:0,touch:false,up:1,ax:1,ay:0,leg:0,pin:null,local:null,lq:null,Q:null,stray:false,mu:MU[o.kind]};for(const k in o)t[k]=o[k]
 const m=t.mass/t.n,mid=[0,1,2].map(k=>pts.reduce((s,p)=>s+p[k],0)/t.n)
 t.Q=pts.map(p=>[p[0]-mid[0],p[1]-mid[1],p[2]-mid[2]])
 pts.forEach((p,k)=>{const i=used+k;M[i]=m;W[i]=1/m;R[i]=p[3];RF[i]=p[4]||p[3]})
 used+=t.n;things.push(t);return t
}
const qrot=(q,v)=>{const [x,y,z,w]=q,a=2*(y*v[2]-z*v[1]),b=2*(z*v[0]-x*v[2]),c=2*(x*v[1]-y*v[0]);return [v[0]+w*a+y*c-z*b,v[1]+w*b+z*a-x*c,v[2]+w*c+x*b-y*a]}
const qmul=(a,b)=>[a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1],a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0],a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3],a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2]]
const qaxis=(x,y,z,a)=>{const s=Math.sin(a/2);return [x*s,y*s,z*s,Math.cos(a/2)]}
const qmat=(q,c)=>{const a=qrot(q,[1,0,0]),b=qrot(q,[0,1,0]),d=qrot(q,[0,0,1]);return [...a,0,...b,0,...d,0,...c,1]}
function setAt(t,f){for(let k=0;k<t.n;k++){const p=f(t.Q[k],k),i=3*(t.a+k);for(let c=0;c<3;c++){X[i+c]=P[i+c]=p[c];V[i+c]=0}}measure(t);t.asleep=false;t.quiet=0;t.lock=null}
const setRigid=(t,c,q)=>{t.q=q;setAt(t,p=>{const r=qrot(q,p);return [r[0]+c[0],r[1]+c[1],r[2]+c[2]]})}
function measure(t){
 let x=0,y=0,z=0,a=1e9,b=1e9,c=1e9,d=-1e9,e=-1e9,f=-1e9
 for(let i=t.a;i<t.a+t.n;i++){const u=X[3*i],v=X[3*i+1],w=X[3*i+2],r=R[i];x+=u;y+=v;z+=w;if(u-r<a)a=u-r;if(v-r<b)b=v-r;if(w-r<c)c=w-r;if(u+r>d)d=u+r;if(v+r>e)e=v+r;if(w+r>f)f=w+r}
 t.c=[x/t.n,y/t.n,z/t.n];t.lo=[a,b,c];t.hi=[d,e,f]
}
const dist=(i,j)=>hyp(X[3*i]-X[3*j],X[3*i+1]-X[3*j+1],X[3*i+2]-X[3*j+2])
const SOCKR=8,ALONG=14,ACROSS=16
function addSock(name,color,trim){
 const pts=[];let u=0,v=0,a=0
 for(let k=0;k<SOCKR;k++){if(k){if(k===5)a=55*D;u+=ALONG*Math.cos(a);v+=ALONG*Math.sin(a)}for(const s of [-1,1])pts.push([u-s*ACROSS/2*Math.sin(a),v+s*ACROSS/2*Math.cos(a),0,6])}
 const t=add({kind:'sock',cls:'laundry',name,color,trim,mass:.02,links:[],skip:(i,j)=>Math.abs((i>>1)-(j>>1))<2},pts),d=(i,j)=>hyp(pts[i][0]-pts[j][0],pts[i][1]-pts[j][1]),L=(i,j,k)=>t.links.push(i,j,d(i,j),k)
 for(let k=0;k<SOCKR;k++){L(2*k,2*k+1,1);if(k<SOCKR-1){L(2*k,2*k+2,1);L(2*k+1,2*k+3,1);L(2*k,2*k+3,.8);L(2*k+1,2*k+2,.8)}if(k<SOCKR-2){L(2*k,2*k+4,.02);L(2*k+1,2*k+5,.02)}}
 return t
}
// the shirt: a child's, 47 cm long and 34 cm wide, sleeves 13 cm; one sheet of linked points
const SX_=26,SJ=24,SI=17,SHIRT=[]                           // SHIRT[i][j]: index of the point in row i (0 = hem) and column j, or -1
function addShirt(name,color,trim){
 const pts=[],ix=[]
 for(let i=0;i<SI;i++){ix.push([]);for(let j=0;j<SJ;j++){const body=j>=5&&j<=18,sleeve=i>=11&&i<=15,neck=i===SI-1&&j>=10&&j<=13;ix[i].push((body&&!neck)||sleeve?pts.push([(j-11.5)*SX_,(i-8)*SX_,0,7,3])-1:-1)}}
 const t=add({kind:'shirt',cls:'laundry',name,color,trim,big:true,mass:.11,links:[],ij:[]},pts)
 ix.forEach((r,i)=>r.forEach((k,j)=>{if(k>=0)t.ij[k]=[i,j]}));t.skip=(i,j)=>Math.abs(t.ij[i][0]-t.ij[j][0])<=2&&Math.abs(t.ij[i][1]-t.ij[j][1])<=2
 for(const [di,dj,k] of [[0,1,1],[1,0,1],[1,1,.5],[1,-1,.5],[0,2,.08],[2,0,.08]])for(let i=0;i<SI;i++)for(let j=0;j<SJ;j++){const a=ix[i][j],b=ix[i+di]&&ix[i+di][j+dj];if(a>=0&&b>=0&&b!==undefined)t.links.push(a,b,SX_*hyp(di,dj),k)}
 t.ix=ix;return t
}
function addBlock(name,color){const p=[];for(const x of [-7,7])for(const y of [-7,7])for(const z of [-7,7])p.push([x,y,z,7]);return add({kind:'block',cls:'toy',name,color,mass:.015,rigid:true},p)}
function addCar(name,color){const p=[];for(const x of [-26,-9,9,26])for(const y of [-5,5])p.push([x,y,0,9]);p.push([-8,0,9,9],[6,0,9,9]);return add({kind:'car',cls:'toy',name,color,mass:.036,rigid:true,wheels:true},p)}
const addBall=(name,color)=>add({kind:'ball',cls:'toy',name,color,mass:.014,round:true},[[0,0,0,15]])
const BEAR=[[0,-25,0,36],[0,18,0,34],[0,72,2,31],[-26,96,2,12],[26,96,2,12],[-44,28,4,15],[-62,16,4,14],[44,28,4,15],[62,16,4,14],[-28,-62,4,18],[-34,-88,8,18],[28,-62,4,18],[34,-88,8,18]]
const addTeddy=(name,color,mass)=>add({kind:'teddy',cls:'toy',name,color,mass,rigid:true,soft:.55,big:true},BEAR)
function addBook(name,color){const p=[];for(let i=0;i<6;i++)for(let j=0;j<5;j++)p.push([(i-2.5)*38,(j-2)*36,0,5]);return add({kind:'book',cls:'toy',name,color,mass:.31,rigid:true,hard:'a thin flat book: the claw cannot get a finger under it'},p)}

// ---- the robot's parts as boxes the things collide with
const HINGE=[0,-53,60],TIP=52,HAND={x:56,u:86,w:10,L:46}   // the tipping tray: its hinge along the robot's right side; how far it tips; where its handle is fixed (u from the hinge, w up) and how long the handle is
const tray={tip:0,beta:0,parts:[]},FRONT=[0,1]
const parts=[],mk=(on,a,mu,bit,leg)=>{const lo=[a[0],a[2],a[4]],hi=[a[1],a[3],a[5]],b={on,mu,bit:bit||0,leg:leg??-1,c:lo.map((v,k)=>(v+hi[k])/2),e:lo.map((v,k)=>(hi[k]-v)/2),m:null,mp:null,lo:[0,0,0],hi:[0,0,0],moving:false,off:false};parts.push(b);return b}
for(const a of [[-69,67,-76,76,0,38.2],[-59,59,-53,53,38.2,58.8],[54.5,70,-12.5,12.5,41.6,64.6]])mk('body',a,.35)
mk('tray',[-58,53,-1,112,-6,2],.2);for(const x of [[51,61],[-66,-56]]){mk('tray',[...x,0,62,2,28],.2);mk('tray',[...x,62,104,2,18],.2)}
mk('tray',[-58,53,102,112,-6,18],.2)
const gate=mk('tray',[-58,53,-8,2,2,28],.2)
for(let i=0;i<4;i++)for(const [id,,g] of legParts[i]){
 const name=robot.meshes[id][0],lo=cpu[id].mid.map((v,k)=>v-cpu[id].half[k]),hi=cpu[id].mid.map((v,k)=>v+cpu[id].half[k]),on=[i,g]
 if(name==='cshin'){mk(on,[lo[0],36,lo[1],hi[1],lo[2],hi[2]],.35,0,i);mk(on,[36,70,-13,13,-12,3.6],.8,1,i)}
 else if(name==='finger'){mk(on,[38,66.5,-13,13,3.6,11.5],.8,2,i);mk(on,hi[1]>13.5?[lo[0],38,9.8,16.2,-1,13]:[lo[0],38,-16.2,-9.8,-1,13],.35,0,i)}
 else if(name==='boot'||name==='shin'||name==='link')mk(on,[lo[0],hi[0],lo[1],hi[1],lo[2],hi[2]],name==='boot'?.8:.35,0,i)
}
let base=null,legF=null,trayM=null
function placeParts(){
 base=P3.robotBase();legF=sim.q.map((q,i)=>frames(i,q).map(m=>mul(base,m)));trayM=mul(mul(base,move(...HINGE)),turnX(tray.tip));gate.off=tray.tip>4
 for(const b of parts){
  const m=b.on==='body'?base:b.on==='tray'?trayM:legF[b.on[0]][b.on[1]];b.mp=b.m||m;b.m=m
  let far=0;for(let k=0;k<3;k++){const c=m[k]*b.c[0]+m[4+k]*b.c[1]+m[8+k]*b.c[2]+m[12+k],e=Math.abs(m[k])*b.e[0]+Math.abs(m[4+k])*b.e[1]+Math.abs(m[8+k])*b.e[2];b.lo[k]=c-e;b.hi[k]=c+e;far+=Math.abs(m[12+k]-b.mp[12+k])+Math.abs(m[k]-b.mp[k])*30+Math.abs(m[8+k]-b.mp[8+k])*30}
  b.moving=far>.012
 }
}
// ---- one step of the simulation
const wake=t=>{if(t.asleep){t.asleep=false;t.quiet=0}}
/** Something was taken away here: whatever leaned on it may fall. */
const stir=(lo,hi,m=14)=>{for(const t of things)if(t.lo[0]<hi[0]+m&&t.hi[0]>lo[0]-m&&t.lo[1]<hi[1]+m&&t.hi[1]>lo[1]-m)wake(t)}
let CI=new Int32Array(6000),CJ=new Int32Array(6000),nc=0
const cord={on:false,t:null,i:-1,T:0,pull:0,limit:false},CORD=150,HOOK=[99,0,16]
const hand={t:null,at:null,i:-1,from:null}                 // the visitor's mouse
const head=new Int32Array(4096),next=new Int32Array(N)
function selfPairs(t,I){                                   // points of a shirt near each other that are not neighbours in the weave
 head.fill(-1);I.length=0;const s=16,ij=t.ij,key=(a,b,c)=>((a*73856093)^(b*19349663)^(c*83492791))&4095,c=k=>Math.floor(X[k]/s)
 for(let i=t.a;i<t.a+t.n;i++){
  const a=c(3*i),b=c(3*i+1),d=c(3*i+2)
  for(let x=-1;x<=1;x++)for(let y=-1;y<=1;y++)for(let z=-1;z<=1;z++)for(let j=head[key(a+x,b+y,d+z)];j>=0;j=next[j]){
   const dx=X[3*i]-X[3*j],dy=X[3*i+1]-X[3*j+1],dz=X[3*i+2]-X[3*j+2];if(dx*dx+dy*dy+dz*dz<220){const p=ij[i-t.a],q=ij[j-t.a];if(Math.abs(p[0]-q[0])>2||Math.abs(p[1]-q[1])>2)I.push(i,j)}
  }
  const k=key(a,b,d);next[i]=head[k];head[k]=i
 }
}
function pairs(){
 nc=0
 for(let a=0;a<things.length;a++){
  const s=things[a]
  if(s.kind==='shirt'&&!s.asleep&&!s.lock){if(!s.self||s.age++%4===0){s.age=1;selfPairs(s,s.self=s.self||[])}for(let k=0;k<s.self.length&&nc<5990;k+=2){CI[nc]=s.self[k];CJ[nc++]=s.self[k+1]}}
  else if(s.kind==='sock'&&!s.asleep&&s.lock!=='tray')for(let i=0;i<s.n;i++)for(let j=i+1;j<s.n;j++)if(!s.skip(i,j)&&dist(s.a+i,s.a+j)<13&&nc<5990){CI[nc]=s.a+i;CJ[nc++]=s.a+j}
  for(let b=a+1;b<things.length;b++){
   const t=things[b];if((s.asleep||s.lock==='tray')&&(t.asleep||t.lock==='tray'))continue
   if(s.lo[0]>t.hi[0]+2||t.lo[0]>s.hi[0]+2||s.lo[1]>t.hi[1]+2||t.lo[1]>s.hi[1]+2||s.lo[2]>t.hi[2]+2||t.lo[2]>s.hi[2]+2)continue
   for(let i=s.a;i<s.a+s.n;i++){
    const x=X[3*i],y=X[3*i+1],z=X[3*i+2],r=R[i]+2;if(x+r<t.lo[0]||x-r>t.hi[0]||y+r<t.lo[1]||y-r>t.hi[1]||z+r<t.lo[2]||z-r>t.hi[2])continue
    for(let j=t.a;j<t.a+t.n;j++){
     const dx=x-X[3*j],dy=y-X[3*j+1],dz=z-X[3*j+2],q=r+R[j],d=dx*dx+dy*dy+dz*dz;if(d>=q*q)continue
     if(nc<5990){CI[nc]=i;CJ[nc++]=j}
     if(d<(q-2)*(q-2)){if(s.asleep&&hyp(V[3*j],V[3*j+1],V[3*j+2])>18)wake(s);if(t.asleep&&hyp(V[3*i],V[3*i+1],V[3*i+2])>18)wake(t)}
    }
   }
  }
 }
}
const F=new Float64Array(N)                                 // how easily each ball moves right now: 0 while its thing is at rest, in the tray or held there
const loosen=t=>{const fixed=t.asleep||t.lock==='tray',held=t.lock==='claw';for(let i=t.a;i<t.a+t.n;i++)F[i]=fixed||(held&&t.pin[i-t.a])?0:W[i]}
const owner=new Array(N)
/** Friction: take back up to `most` mm of the sideways movement [dx, dy, dz]. Returns the share to take back. */
const rub=(l,most)=>l<1e-9?0:Math.min(1,most/l)
const RR=[.013,.09,.05,.02]                                // how quickly the ball and the car's wheels lose speed on each floor
function floor(t){
 const hem=t.lo[2]<20&&bags.some(b=>b.s<.02&&t.lo[0]<b.c[0]+BR+20&&t.hi[0]>b.c[0]-BR-20&&t.lo[1]<b.c[1]+BR+20&&t.hi[1]>b.c[1]-BR-20),rug=t.lo[0]<RUG.x1+4&&t.hi[0]>RUG.x0-4&&t.lo[1]<RUG.y1+4&&t.hi[1]>RUG.y0-4,wheels=t.wheels&&t.up>.9,mu=t.mu,round=t.round,ax=t.ax,ay=t.ay,end=t.a+t.n
 let fx=0,fy=0
 for(let i=t.a;i<end;i++){
  if(F[i]===0)continue
  const a=3*i,r=RF[i];let z0=0,k=0,pen=0
  if(X[a+2]>r+12)continue
  if(hem)for(let q=0;q<2;q++){                             // the bags' hems, a low round ridge; and their cloth
   const b=bags[q],dx=X[a]-b.c[0],dy=X[a+1]-b.c[1],d=Math.sqrt(dx*dx+dy*dy);if(d>BR+20)continue
   const e=d-BR,h=X[a+2]-HEM,l=Math.sqrt(e*e+h*h);if(l<r+HEM&&l>1e-6){const c=(r+HEM-l)/l*.8;X[a]+=dx/d*e*c;X[a+1]+=dy/d*e*c;X[a+2]+=h*c}
   if(d<BR){z0=1.5;k=2}
  }
  if(rug&&X[a+2]<RUG.h+r){
   const x=X[a],y=X[a+1],dx=x<RUG.x0?x-RUG.x0:x>RUG.x1?x-RUG.x1:0,dy=y<RUG.y0?y-RUG.y0:y>RUG.y1?y-RUG.y1:0
   if(dx===0&&dy===0){z0=RUG.h;k=1}
   else{const w=Math.min(RUG.h,X[a+2]),dz=X[a+2]-w,l=Math.sqrt(dx*dx+dy*dy+dz*dz);if(l<r&&l>1e-6){const c=(r-l)/l;X[a]+=dx*c;X[a+1]+=dy*c;X[a+2]+=dz*c}}
  }
  if(X[a+2]<z0+r){pen=z0+r-X[a+2];X[a+2]=z0+r}else continue
  t.on=k;t.touch=true;if(round)continue
  let dx=X[a]-P[a],dy=X[a+1]-P[a+1]
  if(wheels){const u=dx*ax+dy*ay,v=dy*ax-dx*ay,fu=rub(Math.abs(u),RR[k]*pen)*u,fv=rub(Math.abs(v),mu[k]*pen)*v;dx=fu*ax-fv*ay;dy=fu*ay+fv*ax}
  else{const f=rub(Math.sqrt(dx*dx+dy*dy),mu[k]*pen);dx*=f;dy*=f}
  X[a]-=dx;X[a+1]-=dy;fx-=dx*M[i];fy-=dy*M[i]
 }
 t.fx+=fx;t.fy+=fy
}
function walls(t){
 for(const s of solids){
  if(t.lo[0]>s.x1+3||t.hi[0]<s.x0-3||t.lo[1]>s.y1+3||t.hi[1]<s.y0-3||t.lo[2]>s.z1+3||t.hi[2]<s.z0-3)continue
  for(let i=t.a;i<t.a+t.n;i++){
   if(F[i]===0)continue
   const a=3*i,r=R[i],x=X[a],y=X[a+1],z=X[a+2],u=clamp(x,s.x0,s.x1),v=clamp(y,s.y0,s.y1),w=clamp(z,s.z0,s.z1),dx=x-u,dy=y-v,dz=z-w,d2=dx*dx+dy*dy+dz*dz;if(d2>=r*r)continue
   let pen
   if(d2>1e-9){const l=Math.sqrt(d2),c=(r-l)/l;X[a]+=dx*c;X[a+1]+=dy*c;X[a+2]+=dz*c;pen=r-l}
   else{const c=[[x-s.x0,0,-1],[s.x1-x,0,1],[y-s.y0,1,-1],[s.y1-y,1,1],[s.z1-z,2,1]].sort((p,q)=>p[0]-q[0])[0];pen=c[0]+r;X[a+c[1]]+=c[2]*pen}
   if(t.round)continue
   const f=rub(hyp(X[a]-P[a],X[a+1]-P[a+1],X[a+2]-P[a+2]),.3*Math.min(pen,1));for(let k=0;k<3;k++)X[a+k]-=(X[a+k]-P[a+k])*f
  }
 }
}
function pushed(t){                                        // by the robot's parts and the tipping tray
 for(const b of near_){
  if(b.off||t.lo[0]>b.hi[0]+3||t.hi[0]<b.lo[0]-3||t.lo[1]>b.hi[1]+3||t.hi[1]<b.lo[1]-3||t.lo[2]>b.hi[2]+3||t.hi[2]<b.lo[2]-3)continue
  const slick=b.leg>=0&&!S.holding&&S.what!=='Closing the claw'&&S.what!=='Lifting'&&S.what!=='Drawing it out'      // rubber on the inside of the claw only: its outside is smooth, and slips out from under cloth
  const m=b.m,o=b.mp,c=b.c,e=b.e,step=t.kind==='shirt'&&b.leg>=0&&!(sim.arm&&sim.arm.leg===b.leg)      // a foot treads on a single layer of cloth, it does not sweep it aside
  for(let i=t.a;i<t.a+t.n;i++){
   const a=3*i,dx=X[a]-m[12],dy=X[a+1]-m[13],dz=X[a+2]-m[14],r=R[i];if(step&&X[a+2]<RUG.h+9)continue
   const u=m[0]*dx+m[1]*dy+m[2]*dz-c[0],v=m[4]*dx+m[5]*dy+m[6]*dz-c[1],w=m[8]*dx+m[9]*dy+m[10]*dz-c[2]
   let nu=clamp(u,-e[0],e[0]),nv=clamp(v,-e[1],e[1]),nw=clamp(w,-e[2],e[2]),gu=u-nu,gv=v-nv,gw=w-nw;const l2=gu*gu+gv*gv+gw*gw,rr=r+(b.bit?.7:0);if(l2>=rr*rr)continue
   t.hit|=b.bit<<(2*b.leg);if(F[i]===0)continue
   let l=Math.sqrt(l2),pen=r-l;if(pen<=0)continue
   if(l<1e-6){const pu=e[0]-Math.abs(u),pv=e[1]-Math.abs(v),pw=e[2]-Math.abs(w);gu=gv=gw=0;if(pw<=pu&&pw<=pv){gw=w<0?-1:1;pen=pw+r;nw=gw*e[2]}else if(pu<=pv){gu=u<0?-1:1;pen=pu+r;nu=gu*e[0]}else{gv=v<0?-1:1;pen=pv+r;nv=gv*e[1]}l=1}
   gu/=l;gv/=l;gw/=l;let nx=m[0]*gu+m[4]*gv+m[8]*gw,ny=m[1]*gu+m[5]*gv+m[9]*gw,nz=m[2]*gu+m[6]*gv+m[10]*gw
   if(nz<-.3&&t.touch){const f=hyp(nx,ny);if(f<.05)continue;pen*=f;nx/=f;ny/=f;nz=0}                    // pressed onto the floor from above: only pushed aside
   pen=Math.min(pen,2.5);X[a]+=nx*pen;X[a+1]+=ny*pen;X[a+2]+=nz*pen
   const lx=nu+c[0],ly=nv+c[1],lz=nw+c[2]                                                             // how far that spot of the robot moved in this step
   const sx=(m[0]-o[0])*lx+(m[4]-o[4])*ly+(m[8]-o[8])*lz+m[12]-o[12],sy=(m[1]-o[1])*lx+(m[5]-o[5])*ly+(m[9]-o[9])*lz+m[13]-o[13],sz=(m[2]-o[2])*lx+(m[6]-o[6])*ly+(m[10]-o[10])*lz+m[14]-o[14]
   let tx=X[a]-P[a]-sx,ty=X[a+1]-P[a+1]-sy,tz=X[a+2]-P[a+2]-sz;const an=tx*nx+ty*ny+tz*nz;tx-=an*nx;ty-=an*ny;tz-=an*nz
   const mu=b.on==='tray'?t.mu[3]:t.round||slick?.1:b.mu,f=rub(hyp(tx,ty,tz),mu*pen)*(t.round&&b.on==='tray'?.03:1);X[a]-=tx*f;X[a+1]-=ty*f;X[a+2]-=tz*f
  }
 }
}
function shape(t){                                         // pulls the balls of a stiff thing back into its shape
 const n=t.n,s=t.a;let cx=0,cy=0,cz=0
 for(let i=s;i<s+n;i++){cx+=X[3*i];cy+=X[3*i+1];cz+=X[3*i+2]}cx/=n;cy/=n;cz/=n
 const A=[0,0,0,0,0,0,0,0,0]
 for(let k=0;k<n;k++){const a=3*(s+k),q=t.Q[k],x=X[a]-cx,y=X[a+1]-cy,z=X[a+2]-cz;A[0]+=x*q[0];A[1]+=y*q[0];A[2]+=z*q[0];A[3]+=x*q[1];A[4]+=y*q[1];A[5]+=z*q[1];A[6]+=x*q[2];A[7]+=y*q[2];A[8]+=z*q[2]}
 let q=t.q,u,v,w
 for(let n2=0;n2<4;n2++){
  u=qrot(q,[1,0,0]);v=qrot(q,[0,1,0]);w=qrot(q,[0,0,1])
  const ox=u[1]*A[2]-u[2]*A[1]+v[1]*A[5]-v[2]*A[4]+w[1]*A[8]-w[2]*A[7],oy=u[2]*A[0]-u[0]*A[2]+v[2]*A[3]-v[0]*A[5]+w[2]*A[6]-w[0]*A[8],oz=u[0]*A[1]-u[1]*A[0]+v[0]*A[4]-v[1]*A[3]+w[0]*A[7]-w[1]*A[6]
  const d=Math.abs(u[0]*A[0]+u[1]*A[1]+u[2]*A[2]+v[0]*A[3]+v[1]*A[4]+v[2]*A[5]+w[0]*A[6]+w[1]*A[7]+w[2]*A[8])+1e-9,l=hyp(ox,oy,oz)/d;if(l<1e-7)break
  q=qmul(qaxis(ox/d/l,oy/d/l,oz/d/l,l),q);const h=hyp(...q);q=q.map(x=>x/h)
 }
 t.q=q;const m=qmat(q,[cx,cy,cz]),k=t.soft||1;t.up=m[10];t.ax=m[0];t.ay=m[1]
 for(let j=0;j<n;j++){const a=3*(s+j),p=t.Q[j];X[a]+=(m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+cx-X[a])*k;X[a+1]+=(m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+cy-X[a+1])*k;X[a+2]+=(m[2]*p[0]+m[6]*p[1]+m[10]*p[2]+cz-X[a+2])*k}
}
function weave(t){
 if(!t.LI){const l=t.links,n=l.length/4;t.LI=new Int32Array(2*n);t.LR=new Float64Array(n);t.LK=new Float64Array(n);for(let k=0;k<n;k++){t.LI[2*k]=t.a+l[4*k];t.LI[2*k+1]=t.a+l[4*k+1];t.LR[k]=l[4*k+2];t.LK[k]=l[4*k+3]}}
 const I=t.LI,rest=t.LR,K=t.LK,n=rest.length
 for(let k=0;k<n;k++){
  const i=I[2*k],j=I[2*k+1],wi=F[i],wj=F[j],w=wi+wj;if(w===0)continue
  const a=3*i,b=3*j,dx=X[a]-X[b],dy=X[a+1]-X[b+1],dz=X[a+2]-X[b+2],l=Math.sqrt(dx*dx+dy*dy+dz*dz)+1e-9,c=(rest[k]-l)/l*K[k]/w*(l<rest[k]&&K[k]===1?.6:1),ci=c*wi,cj=c*wj
  X[a]+=dx*ci;X[a+1]+=dy*ci;X[a+2]+=dz*ci;X[b]-=dx*cj;X[b+1]-=dy*cj;X[b+2]-=dz*cj
 }
}
function between_(){                                       // things against things
 for(let k=0;k<nc;k++){
  const i=CI[k],j=CJ[k],a=3*i,b=3*j,dx=X[a]-X[b],dy=X[a+1]-X[b+1],dz=X[a+2]-X[b+2],s=owner[i],t=owner[j],sum=R[i]+R[j]-(s===t?2:0),d2=dx*dx+dy*dy+dz*dz;if(d2>=sum*sum||d2<1e-9)continue
  const wi=F[i],wj=F[j],w=wi+wj;if(!w)continue
  const l=Math.sqrt(d2),pen=Math.min(sum-l,3)*(s===t?.5:.9),c=pen/l/w;X[a]+=dx*c*wi;X[a+1]+=dy*c*wi;X[a+2]+=dz*c*wi;X[b]-=dx*c*wj;X[b+1]-=dy*c*wj;X[b+2]-=dz*c*wj
  let tx=X[a]-P[a]-X[b]+P[b],ty=X[a+1]-P[a+1]-X[b+1]+P[b+1],tz=X[a+2]-P[a+2]-X[b+2]+P[b+2];const n=(tx*dx+ty*dy+tz*dz)/d2;tx-=n*dx;ty-=n*dy;tz-=n*dz
  const f=rub(hyp(tx,ty,tz),(s.round||t.round?.1:.4)*pen)/w;X[a]-=tx*f*wi;X[a+1]-=ty*f*wi;X[a+2]-=tz*f*wi;X[b]+=tx*f*wj;X[b+1]+=ty*f*wj;X[b+2]+=tz*f*wj
 }
}
let near_=[],settling=false
function physics_(dt){
 prevTray=trayM;placeParts()
 const robotNear=t=>t.lo[0]<base[12]+260&&t.hi[0]>base[12]-260&&t.lo[1]<base[13]+260&&t.hi[1]>base[13]-260
 near_=parts;let any=false
 for(const t of things){
  t.fx=t.fy=0;t.hit=0;t.touch=false
  if(t.asleep&&!t.lock&&robotNear(t))for(const b of parts)if(b.moving&&!b.off&&t.lo[0]<b.hi[0]&&t.hi[0]>b.lo[0]&&t.lo[1]<b.hi[1]&&t.hi[1]>b.lo[1]&&t.lo[2]<b.hi[2]&&t.hi[2]>b.lo[2]){wake(t);break}
  if(t.lock==='tray'){for(let k=0;k<t.n;k++){const a=3*(t.a+k),p=at(trayM,t.local[k]);for(let c=0;c<3;c++){P[a+c]=X[a+c];X[a+c]=p[c]}}t.q=qmul(quat(trayM),t.lq);measure(t);continue}
  if(t.asleep)continue
  any=true
  for(let i=t.a;i<t.a+t.n;i++){
   const a=3*i;P[a]=X[a];P[a+1]=X[a+1];P[a+2]=X[a+2]
   if(t.lock==='claw'&&t.pin[i-t.a]){const p=at(legF[t.leg][2],t.local[i-t.a]);X[a]=p[0];X[a+1]=p[1];X[a+2]=p[2];continue}
   V[a+2]-=G*dt;X[a]+=V[a]*dt;X[a+1]+=V[a+1]*dt;X[a+2]+=V[a+2]*dt
  }
  if(t.lock==='claw'&&t.rigid)t.q=qmul(quat(legF[t.leg][2]),t.lq)
  measure(t)
 }
 if(!any){cord.T=0;return}
 pairs();for(const t of things)loosen(t)
 const anchor=cord.on?at(base,HOOK):null
 for(let n=0;n<ITERS;n++){
  for(const t of things){if(t.asleep||t.lock==='tray')continue;if(t.links)weave(t);else if(t.rigid&&t.lock!=='claw')shape(t)}
  if(anchor){
   const t=cord.t,a=3*cord.i,dx=anchor[0]-X[a],dy=anchor[1]-X[a+1],dz=anchor[2]-X[a+2],l=hyp(dx,dy,dz)
   if(l>CORD){const c=(l-CORD)/l;for(let i=t.a;i<t.a+t.n;i++){const f=i===cord.i?c:t.rigid?c*.7:c*.75*Math.max(0,1-dist(i,cord.i)/75);if(!f)continue;X[3*i]+=dx*f;X[3*i+1]+=dy*f;X[3*i+2]+=dz*f}}
  }
  if(hand.t){const t=hand.t,a=3*hand.i;for(let i=t.a;i<t.a+t.n;i++){const f=(i===hand.i?.25:t.rigid||t.round?.15:.12*Math.max(0,1-dist(i,hand.i)/70));if(f)for(let c=0;c<3;c++)X[3*i+c]+=clamp((hand.at[c]-X[a+c])*f,-3,3)}}
  between_()
  for(const t of things){if(t.asleep||t.lock==='tray')continue;if(!settling&&robotNear(t))pushed(t);walls(t);floor(t);if(sacking)squeeze(t)}
 }
 for(const t of things){
  if(t.asleep||t.lock==='tray')continue
  let vmax=0;const damp=1-(t.links?2.2:t.round?.05:.5)*dt
  for(let i=t.a;i<t.a+t.n;i++){
   const a=3*i;let x=(X[a]-P[a])/dt,y=(X[a+1]-P[a+1])/dt,z=(X[a+2]-P[a+2])/dt;const s=hyp(x,y,z),f=(s>2200?2200/s:1)*damp
   if(t.round&&t.touch){const vz=V[a+2];if(vz<-160)z=-vz*.5;const h=hyp(x,y),k=h>1e-6?Math.max(0,1-RR[t.on]*G*dt/h):0;x*=k;y*=k;if(h>.01){const l=h*dt/R[i],q=qmul(qaxis(-y/h/(k||1),x/h/(k||1),0,l),t.q),e=hyp(...q);t.q=q.map(v=>v/e)}}
   V[a]=x*f;V[a+1]=y*f;V[a+2]=z*f;if(s>vmax)vmax=s
  }
  t.speed=vmax;measure(t);t.drag=hyp(t.fx,t.fy)/dt/dt/1000
  if(t.lock||hand.t===t||(cord.on&&cord.t===t)||settling||sacking){t.quiet=0;continue}
  // things at rest are put to sleep; in the tray they then ride along with it
  let slow=vmax<(t.links?9:5)
  const inTray=inside(t);if(inTray){let rel=0;for(let i=t.a;i<t.a+t.n;i+=3){const p=[X[3*i],X[3*i+1],X[3*i+2]],o=at(prevTray,back(trayM,p));rel=Math.max(rel,hyp(p[0]-o[0]-X[3*i]+P[3*i],p[1]-o[1]-X[3*i+1]+P[3*i+1])/dt)}slow=rel<14&&tray.tip<.5}
  t.quiet=slow?t.quiet+dt:0
  if(t.quiet>.35){if(inTray)lockTray(t);else if(t.touch||t.quiet>.8){t.asleep=true;for(let i=3*t.a;i<3*(t.a+t.n);i++)V[i]=0}}
 }
 if(cord.on){const T=cord.t.drag;cord.T+=(T-cord.T)*(1-Math.exp(-dt/.12))}else cord.T=0
}
let prevTray=null
function quat(m){const t=m[0]+m[5]+m[10];let q;if(t>0){const s=Math.sqrt(t+1)*2;q=[(m[6]-m[9])/s,(m[8]-m[2])/s,(m[1]-m[4])/s,s/4]}else if(m[0]>m[5]&&m[0]>m[10]){const s=Math.sqrt(1+m[0]-m[5]-m[10])*2;q=[s/4,(m[4]+m[1])/s,(m[8]+m[2])/s,(m[6]-m[9])/s]}else if(m[5]>m[10]){const s=Math.sqrt(1+m[5]-m[0]-m[10])*2;q=[(m[4]+m[1])/s,s/4,(m[9]+m[6])/s,(m[8]-m[2])/s]}else{const s=Math.sqrt(1+m[10]-m[0]-m[5])*2;q=[(m[8]+m[2])/s,(m[9]+m[6])/s,s/4,(m[1]-m[4])/s]}const l=hyp(...q);return q.map(v=>v/l)}
const conj=q=>[-q[0],-q[1],-q[2],q[3]]
/** Is a thing lying in the tipping tray? */
function inside(t){if(!trayM||t.c[2]<base[14]+50||hyp(t.c[0]-base[12],t.c[1]-base[13])>110)return false;const p=back(trayM,t.c);return p[0]>-58&&p[0]<53&&p[1]>-1&&p[1]<104&&p[2]>0&&p[2]<60}
function lockTray(t){t.lock='tray';t.asleep=true;t.local=[];for(let i=t.a;i<t.a+t.n;i++)t.local.push(back(trayM,[X[3*i],X[3*i+1],X[3*i+2]]));t.lq=qmul(conj(quat(trayM)),t.q)}
const freeTray=()=>{for(const t of things)if(t.lock==='tray'){t.lock=null;t.asleep=false;t.quiet=0}}
const load=()=>things.filter(t=>t.lock==='tray'||(!t.lock&&inside(t)))
function hold(t,i){
 const m=legF[i][2];t.lock='claw';t.leg=i;t.asleep=false;t.local=[];t.pin=[];let n=0
 for(let k=t.a;k<t.a+t.n;k++){const l=back(m,[X[3*k],X[3*k+1],X[3*k+2]]),on=!t.links||(l[0]>36&&l[0]<76&&Math.abs(l[1])<17&&l[2]>-2&&l[2]<34);t.local.push(l);t.pin.push(on);if(on)n++}
 t.lq=qmul(conj(quat(m)),t.q);if(!n){t.lock=null;return false}return true
}
function letGo(){for(const t of things)if(t.lock==='claw'){t.lock=null;t.quiet=0}}

// ---- the bags, drawn shut by a person
let sacking=null
/** The side of a bag, from the middle outwards, when it is drawn shut by the share s: [[radius, height], ...]. */
function profile(s,n=14){
 const rim=BR+(30-BR)*s,A=k=>(s*(18+150*Math.pow(k,1.15)))*D;let lo=0,hi=BR
 for(let it=0;it<18;it++){const b=(lo+hi)/2,ds=(BR-b)/n;let r=b;for(let k=0;k<n;k++)r+=ds*Math.cos(A((k+.5)/n));if(r>rim)hi=b;else lo=b}
 const b=Math.min((lo+hi)/2,s>.001?1e9:BR*.55),ds=(BR-b)/n,o=[[b,1.5]];for(let k=0;k<n;k++){const [r,z]=o[k],a=A((k+.5)/n);o.push([Math.max(8,r+ds*Math.cos(a)),z+ds*Math.sin(a)])}return o
}
function squeeze(t){
 for(const {b,pr} of sacking){
  if(hyp(t.c[0]-b.c[0],t.c[1]-b.c[1])>BR+60)continue
  for(let i=t.a;i<t.a+t.n;i++){
   const a=3*i,dx=X[a]-b.c[0],dy=X[a+1]-b.c[1],d=hyp(dx,dy);if(d<1||d>BR+30)continue
   let lim=null;for(let k=1;k<pr.length;k++)if(pr[k][1]>=X[a+2]-1){lim=pr[k][0];break}
   if(lim===null){lim=pr[pr.length-1][0]+20;if(b.s>.8&&X[a+2]>pr[pr.length-1][1]-12)X[a+2]-=1.2}
   const m=Math.max(6,lim-R[i]);if(d>m){const c=Math.min(d-m,2.2)/d;X[a]-=dx*c;X[a+1]-=dy*c}
  }
 }
}
// ---- finding the way
const CELL=50,NX=Math.round((ROOM.x1-ROOM.x0)/CELL),NY=Math.round((ROOM.y1-ROOM.y0)/CELL),low=solids.filter(s=>s.z0<170)
const cellOf=(x,y)=>[clamp(Math.floor((x-ROOM.x0)/CELL),0,NX-1),clamp(Math.floor((y-ROOM.y0)/CELL),0,NY-1)],midOf=k=>[ROOM.x0+(k%NX+.5)*CELL,ROOM.y0+((k/NX|0)+.5)*CELL]
const gap=(x,y)=>low.reduce((d,s)=>Math.min(d,hyp(x-clamp(x,s.x0,s.x1),y-clamp(y,s.y0,s.y1))),1e9)
const roomy=Float32Array.from({length:NX*NY},(_,k)=>{const g=gap(...midOf(k));return g<128?1e9:g<178?(178-g)*.12:0})
const HALF=[128,120]                                       // half the length and width the robot takes up, feet included
/** Is there room to stand at a pose? */
function stands(p,margin=4){
 const c=Math.abs(Math.cos(p[2]*D)),s=Math.abs(Math.sin(p[2]*D)),ex=HALF[0]*c+HALF[1]*s,ey=HALF[0]*s+HALF[1]*c
 for(const o of low){
  const cx=(o.x0+o.x1)/2,cy=(o.y0+o.y1)/2,hx=(o.x1-o.x0)/2+margin,hy=(o.y1-o.y0)/2+margin,dx=Math.abs(p[0]-cx),dy=Math.abs(p[1]-cy);if(dx>=ex+hx||dy>=ey+hy)continue
  const b=toBody(p,[cx,cy]);if(Math.abs(b[0])<HALF[0]+hx*c+hy*s&&Math.abs(b[1])<HALF[1]+hx*s+hy*c)return false
 }
 return true
}
/** Walking distance from a place to everywhere. Things lying about, and the bags' contents, are walked round where that is possible. */
function flood(x,y,ignore=[]){
 const cost=roomy.slice(),d=new Float64Array(NX*NY).fill(1e9),from=new Int32Array(NX*NY).fill(-1)
 for(const t of things){
  const goal=ignore.includes(t);if((goal&&t.big)||t.lock||inside(t))continue
  const m=goal?145:t.kind==='shirt'||t.kind==='teddy'?118:98,[a,b]=cellOf(t.lo[0]-m,t.lo[1]-m),[c,e]=cellOf(t.hi[0]+m,t.hi[1]+m),w=goal||t.hi[2]>34?9:3.5          // what it is after gets a wide berth, so as not to kick it on the way
 
  for(let j=b;j<=e;j++)for(let i=a;i<=c;i++){const k=j*NX+i,[u,v]=midOf(k);if(hyp(u-clamp(u,t.lo[0],t.hi[0]),v-clamp(v,t.lo[1],t.hi[1]))<m)cost[k]+=w}
 }
 const heap=[],push=(k,v)=>{let i=heap.push([v,k])-1;while(i&&heap[(i-1)>>1][0]>v){const p=(i-1)>>1;[heap[i],heap[p]]=[heap[p],heap[i]];i=p}},pop=()=>{const r=heap[0],l=heap.pop();if(heap.length){heap[0]=l;let i=0;for(;;){let c=2*i+1;if(c>=heap.length)break;if(c+1<heap.length&&heap[c+1][0]<heap[c][0])c++;if(heap[c][0]>=heap[i][0])break;[heap[i],heap[c]]=[heap[c],heap[i]];i=c}}return r}
 const [a,b]=cellOf(x,y),s=b*NX+a;d[s]=0;push(s,0)
 while(heap.length){
  const [v,k]=pop();if(v>d[k])continue;const i=k%NX,j=k/NX|0
  for(const [u,w,l] of [[1,0,50],[-1,0,50],[0,1,50],[0,-1,50],[1,1,71],[1,-1,71],[-1,1,71],[-1,-1,71]]){const p=i+u,q=j+w;if(p<0||q<0||p>=NX||q>=NY)continue;const n=q*NX+p;let c=cost[n];if(c>1e8){if(v>2600||hyp(p*CELL+ROOM.x0-x,q*CELL+ROOM.y0-y)>240)continue;c=9}const e=v+l*(1+c);if(e<d[n]){d[n]=e;from[n]=k;push(n,e)}}
 }
 const idx=p=>{const [i,j]=cellOf(p[0],p[1]);return j*NX+i}
 return {to:p=>d[idx(p)],path:p=>{
  const c=[];let k=idx(p);if(d[k]>1e8)return null;while(k>=0){c.push(k);k=from[k]}c.reverse()
  const pts=c.map(midOf),o=[];let i=0                      // cut the corners where the straight way is no worse
  while(i<pts.length-1){let j=pts.length-1;for(;j>i+1;j--){let top=0;for(let q=i;q<=j;q++)top=Math.max(top,cost[c[q]]);const n=Math.ceil(hyp(pts[j][0]-pts[i][0],pts[j][1]-pts[i][1])/25);let ok=true;for(let q=1;q<n&&ok;q++){const v=cost[idx([pts[i][0]+(pts[j][0]-pts[i][0])*q/n,pts[i][1]+(pts[j][1]-pts[i][1])*q/n])];if(v>Math.min(top,1.5)+.01)ok=false}if(ok)break}o.push(pts[j]);i=j}
  return o}}
}
const TOP=110                                              // walking speed, mm/s
const S={busy:false,time:0,walked:0,trips:0,said:'',what:'Waiting',stage:-1,route:null,first:null,left:[],log:[],misses:0,grips:0,tows:0,peak:0,falls:0,holding:null,seen:0}
const say=t=>{if(S.said!==t){S.said=t;const e=$('#task');if(e)e.textContent=t}}
/** Walk to a pose, round whatever is in the way. */
function* go(to,ignore=[]){
 for(let again=0;again<3;again++){
  const path=flood(sim.pose[0],sim.pose[1],ignore).path(to);if(!path)return false
  path.pop();let ok=true,last=to
  // it turns only where there is room to turn: away from a wall first, and to the final heading before the last few steps up to one
  if(gap(sim.pose[0],sim.pose[1])<176){
   let best=null;for(let a=0;a<360;a+=15)for(const d of [40,70,100,130,160]){const x=sim.pose[0]+d*Math.cos(a*D),y=sim.pose[1]+d*Math.sin(a*D),g=Math.min(gap(x,y),182),e=[x,y,sim.pose[2]],h=[sim.pose[0]+d/2*Math.cos(a*D),sim.pose[1]+d/2*Math.sin(a*D),sim.pose[2]];if(!stands(e,0)||!stands(h,0))continue;const v=g*4-d;if(!best||v>best.v)best={v,e}}
   if(best)for(let n=0;n<240*8;n++){if(P3.drive(best.e,60,8,4))break;yield}
  }
  if(gap(to[0],to[1])<176){
   const pts=[sim.pose,...path,to];search:for(let k=pts.length-1;k>0;k--){const [a,b]=[pts[k],pts[k-1]],l=hyp(a[0]-b[0],a[1]-b[1]),n=Math.ceil(l/20);for(let j=0;j<=n;j++){const x=a[0]+(b[0]-a[0])*j/n,y=a[1]+(b[1]-a[1])*j/n;if(gap(x,y)>=176){last=[x,y,to[2]];path.length=Math.max(0,Math.min(path.length,k-1));break search}}}
  }
  for(const w of path){
   for(let n=0;;n++){
    const dx=w[0]-sim.pose[0],dy=w[1]-sim.pose[1],d=hyp(dx,dy);if(d<45||hyp(last[0]-sim.pose[0],last[1]-sim.pose[1])<70)break;if(n>240*40){ok=false;break}
    const e=(flat(dx,dy)-sim.pose[2])*D,da=wrap(flat(dx,dy)-sim.pose[2]),v=TOP*(Math.abs(da)<20?1:Math.abs(da)<60?.45:.06);sim.order=P3.rein([v*Math.cos(e),v*Math.sin(e),clamp(da*2.6,-60,60)]);yield
   }
   if(!ok)break
  }
  let there=false;if(ok&&last!==to)for(let n=0;n<240*20;n++){if(P3.drive(last,80,8,3))break;yield}
  if(ok)for(let n=0;n<240*25&&!there;n++){there=P3.drive(to,80,6,4);yield}
  sim.order=[0,0,0];while(!P3.still())yield
  if(there)return true
  S.log.push(['go',again,ok,sim.pose.map(Math.round),to.map(Math.round)])
 }
 return false
}
function* settle(to){for(let n=0;n<240*14;n++){if(P3.drive(to,40,2,1.2))break;yield}sim.order=[0,0,0];while(!P3.still())yield}

// ---- where to stand for a thing
const LEANS=[0,1].map(i=>P3.leanFor(i,legs.map((_,k)=>home(k)))),AIMS=[-30,-15,0,25,45],REACHR=75
const ground4=p=>legs.reduce((s,_,i)=>s+bot.ground(...toWorld(p,home(i)))/4,0)
const baseFor=(p,i)=>{const o=toWorld(p,LEANS[i]);return mul(move(o[0],o[1],set.height+ground4(p)),turnZ(p[2]))}
const boxesNear=(x,y)=>solids.filter(s=>x>s.x0-260&&x<s.x1+260&&y>s.y0-260&&y<s.y1+260).map(s=>({c:[(s.x0+s.x1)/2,(s.y0+s.y1)/2,(s.z0+s.z1)/2],u:[[1,0,0],[0,1,0],[0,0,1]],e:[(s.x1-s.x0)/2,(s.y1-s.y0)/2,(s.z1-s.z0)/2]}))
const rot=(m,v)=>[0,1,2].map(r=>m[r]*v[0]+m[4+r]*v[1]+m[8+r]*v[2])
/** Does the arm, held like this, touch the furniture or a wall? */
const armFree=(m,i,q,near)=>!near.length||!boxes(i,q).some(b=>{const w={c:at(m,b.c),u:b.u.map(u=>rot(m,u)),e:b.e};return near.some(s=>boxHit(w,s))})
/** How a thing lies: where to grip it, the directions (degrees) along which it may be squeezed, how wide it is that way, how far the claw opens for it, and how far along the claw it sits. */
function lie(t,only){
 if(t.kind==='sock'){
  let best=null;for(let k=1;k<SOCKR-1;k++){if(only!==undefined&&k!==only)continue;const a=3*(t.a+2*k),b=a+3,c=[0,1,2].map(j=>(X[a+j]+X[b+j])/2),room=Math.min(60,...low.map(s=>hyp(c[0]-clamp(c[0],s.x0,s.x1),c[1]-clamp(c[1],s.y0,s.y1)))),v=room+c[2]*.8-Math.abs(k-3.4)*3+c[2]*.8*0;if(!best||v>best.v)best={v,k,c,a:flat(X[b]-X[a],X[b+1]-X[a+1])}}
  return {k:best.k,c:best.c,dirs:[best.a],any:35,w:24,open:62,gx:66}
 }
 if(t.kind==='ball')return {c:t.c,dirs:null,w:30,open:66,gx:57}
 const m=qmat(t.q,[0,0,0]),e=t.kind==='car'?[70,28,26]:[28,28,28],up=[0,1,2].sort((a,b)=>Math.abs(m[4*b+2])-Math.abs(m[4*a+2]))[0],ax=[0,1,2].filter(k=>k!==up&&e[k]<=30)
 return {c:t.c,dirs:ax.map(k=>flat(m[4*k],m[4*k+1])),any:10,w:28,open:63,gx:58}
}
const gripAt=(l)=>[l.gx,0,3.6+Math.min(l.w,28)/2+2.5]
function poseFor(c,i,psi,ang,r=REACHR){const L=LEANS[i],B=[C.HX+r*Math.cos(psi*D)+L[0],SY[i]*(C.HY+r*Math.sin(psi*D))+L[1]],th=wrap(ang-SY[i]*psi),o=toWorld([0,0,th],B);return [c[0]-o[0],c[1]-o[1],th]}
/** Places to stand for reaching c with claw i, the claw pointing along one of the given directions; best first. */
function places(t,c,o){
 const out=[],map=flood(sim.pose[0],sim.pose[1],[t]),others=things.filter(u=>u!==t&&!u.lock&&!inside(u)&&hyp(u.c[0]-c[0],u.c[1]-c[1])<520)
 for(const i of o.legs||FRONT)for(const psi of o.aims||AIMS)for(const ang of o.angs)for(const r of o.radii||[REACHR]){
  const p=poseFor(c,i,psi,ang,r);if(!stands(p))continue
  const back60=[p[0]-55*Math.cos(p[2]*D),p[1]-55*Math.sin(p[2]*D),p[2]],pre=stands(back60)?back60:p,far=map.to(pre);if(far>1e8)continue
  let cost=far+1.1*Math.abs(wrap(p[2]-sim.pose[2]))+(psi>10?psi*14:0)+(o.cost?o.cost(ang,p):0)
  for(const u of others){
   const b=toBody(p,u.c),rx=(u.hi[0]-u.lo[0])/2,big=u.kind==='shirt'||u.kind==='teddy'
   if(Math.abs(b[0])<128+rx*.7&&Math.abs(b[1])<118+rx*.7)cost+=big?420:Math.abs(b[0])<75&&Math.abs(b[1])<60&&u.hi[2]<30+RUG.h?40:150          // it would stand on it
  }
  out.push({p,pre,i,psi,ang,r,cost})
 }
 out.sort((a,b)=>a.cost-b.cost);const near=boxesNear(c[0],c[1])
 for(const s of out.slice(0,40)){
  const m=baseFor(s.p,s.i),q=o.pose(m,s.i);if(!q||!q.every(v=>armFree(m,s.i,v,near)))continue
  return s
 }
 return null
}
const span=(a,b,n)=>Array.from({length:n},(_,k)=>a+(b-a)*k/n)
/** The arm poses for picking up: above the thing, and down on it. */
const LOWEST=-26                                           // the grip spot stays this far above the lowest the leg can hold it, body frame
function pickPoses(m,i,c,l){const G_=gripAt(l),p=back(m,c),down=[0,2,4].map(d=>P3.reach(i,[p[0],p[1],Math.max(p[2],LOWEST)+d],G_,l.open,-90,-122,-58)).find(q=>q),pre=[34,28,22,18,14].map(d=>P3.reach(i,[p[0],p[1],Math.max(p[2],LOWEST)+d],G_,l.open,-90,-122,-58)).find(q=>q);return down&&pre?[down,pre]:null}
function standFor(t){
 const l=lie(t),angs=l.dirs?l.dirs.flatMap(a=>[0,90,180,270].filter(k=>k%180===0||t.kind==='block').flatMap(k=>l.any>20?[a+k-50,a+k-25,a+k,a+k+25,a+k+50]:[a+k])):span(0,360,24)
 const stop=ang=>{let d=0;for(;d<420;d+=30){const x=l.c[0]+Math.cos(ang*D)*d,y=l.c[1]+Math.sin(ang*D)*d;if(gap(x,y)<18)break}return d}
 const s=places(t,l.c,{angs,legs:[1],radii:l.c[2]>13?[74,82,88]:[74],pose:(m,i)=>pickPoses(m,i,l.c,l),cost:t.kind==='ball'?a=>stop(a)*.5:null});if(s)s.k=l.k;return s      // a ball is best taken from the side where something behind it stops it
}

// ---- the arm
const over=(i,p,P_,claw)=>{                                // the leg folded back over its own hip, to reach things on the robot's back
 const tx=p[0]-SX[i]*C.HX,ty=p[1]-SY[i]*C.HY,r=-Math.sqrt(tx*tx+ty*ty-P_[1]*P_[1]),yaw=(Math.atan2(ty,tx)-Math.atan2(P_[1],r))/D;let h=i?-yaw:yaw;h-=360*Math.round(h/360)
 const u=r-C.XK,v=p[2]-C.HB-C.KZ,a=C.FEM,b=hyp(P_[0],P_[2]),tip=Math.atan2(P_[2],P_[0]),c=(u*u+v*v-a*a-b*b)/(2*a*b);if(Math.abs(c)>1)return null
 for(const s of [1,-1]){const bend=s*Math.acos(c);let k=(Math.atan2(v,u)-Math.atan2(b*Math.sin(bend),a+b*Math.cos(bend)))/D,n=(tip-bend)/D;k-=360*Math.round(k/360);n-=360*Math.round(n/360);const q=[h,k,n,claw];if(allowed(i,q))return q}
 return null
}
// tipping: the handle's lean and the left leg's joints for every 4 degrees of tip, solved beforehand so the claw follows the handle
const TIPS=[[0,53.2,72.7,-82.3],[4,51.1,73.2,-76.3],[8,49.2,74.6,-69.5],[12,47.6,76.9,-62.1],[20,42.6,76.9,-57.7],[28,37.8,77.1,-54.1],[36,33.6,77.4,-51.5],[44,30.6,77.5,-50.2],[52,29.3,77.2,-50.3],[60,30,76.6,-51.7],[64,34.8,79.7,-47.4],[68,39.9,83,-43.2],[72,44.9,86.7,-39],[76,49.7,90.7,-34.8]]
const tipPose=a=>{const k=Math.min(TIPS.length-2,Math.floor(a/4)),v=mix(TIPS[k],TIPS[k+1],a/4-k);return {beta:v[0],q:[v[1],v[2],v[3],10]}}
const CLIPG=[62,0,8],PEG=[62,-20,100],Q_PEG=over(1,PEG,CLIPG,15),Q_OFF=over(1,[PEG[0],PEG[1],PEG[2]+16],CLIPG,15)
const upright={c:[56,33,94],u:[[1,0,0],[0,1,0],[0,0,1]],e:[4,5,24]},pegBox={c:[62,-20,85],u:upright.u,e:[4,4,22]}
const drops=[[],1].map((i,k)=>{if(!k)return i;const o=[];for(let h=5;h<=70;h+=5)for(let k=80;k<=118;k+=4)for(let a=-95;a<=-30;a+=5){
 const q=[h,k,a,30],f=frames(i,q)[2],p=at(f,[60,0,18]);if(p[0]>40||p[0]<-44||Math.abs(p[1])>38||p[2]<112||p[2]>140||f[10]>-.5||!allowed(i,q)||!allowed(i,[h,k,a,8])||!allowed(i,[h,k,a,88]))continue
 if(boxes(i,q).some(b=>boxHit(b,upright)||boxHit(b,pegBox)))continue;o.push({q,p})}return o})
/** Move the free leg to q past the furniture: straight there, or by way of a raised pose. */
function way_(i,a,b,near){
 const m=P3.robotBase(),ok=(p,q)=>{const n=Math.ceil(Math.max(...p.map((v,k)=>Math.abs(q[k]-v)))/6)||1;for(let k=0;k<=n;k++){const v=mix(p,q,k/n);if(!allowed(i,v)||!armFree(m,i,v,near))return false}return true}
 if(ok(a,b))return [b]
 for(const v of [[a[0],60,0],[b[0],60,0],[45,60,0],[a[0],30,40],[b[0],30,40],[45,80,-20],[0,70,-10],[-30,60,0]]){const u=[...v,a[3]];if(ok(a,u)&&ok(u,b))return [u,b]}
 return P3.armPath(i,a,b)
}
const caught=i=>things.find(t=>(t.hit>>(2*i)&3)===3&&!t.lock)||null
function* foot(){                                          // the foot back on the floor
 if(sim.arm)yield* P3.plantLeg()
}
const name=t=>'the '+t.name,Cap=s=>s[0].toUpperCase()+s.slice(1)
/** Closes the claw and says what it has got. A thing off centre between the fingers, or askew, slips out. */
function* close(i){
 let got=null
 while(!got&&sim.arm.q[3]>0){const q=sim.arm.q.slice();q[3]=Math.max(0,q[3]-120*TICK);sim.arm={...sim.arm,q};yield;got=caught(i)}
 if(!got)return null
 if(got.big||got.hard)return null
 const m=legF[i][2],l=back(m,got.c)
 if(got.kind==='ball'&&Math.abs(l[1])>5.5){const s=Math.sign(l[1])*(150+rnd()*120);V[3*got.a]+=m[4]*s;V[3*got.a+1]+=m[5]*s;wake(got);S.slip='It rolled out sideways.';return null}
 if(got.kind!=='sock'&&got.kind!=='ball'&&Math.abs(l[1])>10){S.slip='It was too far to one side of the claw.';return null}
 return hold(got,i)?got:null
}
const SEE=3.2                                              // spread of the error in where it thinks a thing is, mm: assumed
/** Lift one front leg and pick a thing up with it. Up to three goes. Returns what is in the claw, or null. */
function* grab(t,s){
 const i=s.i;yield* P3.freeLeg(i)
 for(let tries=0;tries<3;tries++){
  for(let n=0;t.speed>6&&!t.asleep&&n<240*6;n++)yield      // wait for it to stop rolling
  const m=P3.robotBase(),ex=bell()*SEE,ey=bell()*SEE;let l,c,w
  for(const k of t.kind==='sock'?[s.k,...[1,2,3,4,5,6].filter(k=>k!==s.k)]:[0]){l=lie(t,k||undefined);c=[l.c[0]+ex,l.c[1]+ey,Math.max(l.c[2],bot.ground(l.c[0],l.c[1])+5.5)];w=pickPoses(m,i,c,l);if(w)break}      // another part of the sock will do as well
  const p=back(m,c),off=flat(p[0]-C.HX,p[1]-SY[i]*C.HY)+sim.pose[2],askew=l.dirs?Math.min(...l.dirs.map(a=>Math.abs(wrap(2*(off-a))/2))):0,askew2=t.kind==='block'?Math.min(askew,Math.abs(askew-90)):askew
  if(!w||(l.dirs&&t.kind!=='sock'&&askew2>26)||!armFree(m,i,w[0],boxesNear(c[0],c[1]))){S.log.push(['grab',t.name,tries,p.map(Math.round),!!w,Math.round(askew2)]);break}
  const way=way_(i,sim.arm.q,w[1],boxesNear(c[0],c[1]));if(!way){S.log.push(['way',t.name]);break}
  S.what='Reaching';say(tries?S.slip+' Trying again.':'Standing on three feet, one front foot free: reaching for '+name(t)+'.')
  for(const q of way)yield* P3.arm(q,190)
  yield* P3.arm(w[0],100);S.what='Closing the claw';S.slip='Missed '+name(t)+'.'
  const got=yield* close(i);S.grips++
  if(got){S.holding=got;const up=P3.reach(i,add_(p,[0,0,42]),gripAt(l),sim.arm.q[3],-90,-135,-45)||[sim.arm.q[0],Math.min(60,sim.arm.q[1]+45),sim.arm.q[2],sim.arm.q[3]];S.what='Lifting';const from=[got.lo.slice(),got.hi.slice()];yield* P3.arm(up,150);stir(...from);return got}
  S.misses++;yield* P3.arm([...sim.arm.q.slice(0,3),l.open],260);yield* P3.arm(w[1],170)
 }
 return null
}
const add_=P3.add
/** Swing what is in the claw over the tipping tray and let go. */
function* stow(t){
 const i=sim.arm.leg,h=sim.arm.q[3],inIt=load().map(u=>back(trayM,u.c)),rank=drops[i].map(d=>({d,room:Math.min(70,...inIt.map(o=>hyp(o[0]-d.p[0],o[1]-(d.p[1]+53))))-(d.p[2]-112)*.4-Math.abs(d.p[1]+20)*.5+rnd()*2})).sort((a,b)=>b.room-a.room)
 for(const {d} of rank.slice(0,14)){
  const to=[...d.q.slice(0,3),h],way=P3.armPath(i,sim.arm.q,to);if(!way)continue
  S.what='Into the tray';say('Swinging '+name(t)+' up into the tray on its back.')
  for(const q of way)yield* P3.arm(q,170)
  yield* P3.wait(.2);yield* P3.arm([...to.slice(0,3),h+9],200);letGo();S.holding=null;yield* P3.arm([...to.slice(0,3),88],240);yield* P3.wait(t.kind==='sock'?.45:.25);yield* P3.arm([to[0],Math.max(to[1]-22,70),to[2]+14,88],150);yield* P3.wait(.1);return true
 }
 yield* P3.arm([...sim.arm.q.slice(0,3),60],200);letGo();S.holding=null;return false
}
/** Put a toe on top of a thing by the wall and draw it out, where there is no room for the outer finger behind it. */
function* drawOut(t){
 const c0=t.c.slice(),top=t.hi[2],G_=[69,0,-3],pose=(m,i,c=t.c,z=top)=>{const p=back(m,[c[0],c[1],z-1]),a=P3.reach(i,p,G_,0,-55,-140,-30),b=[30,20,12].map(d=>P3.reach(i,[p[0],p[1],p[2]+d],G_,0,-55,-140,-25)).find(q=>q);return a&&b?[a,b]:null}
 const s=places(t,t.c,{angs:span(0,360,24),aims:[-15,0,20,40],radii:[76,86,96],pose});if(!s){S.log.push(['draw: no place',t.name,t.c.map(Math.round)]);return false}
 S.what='Drawing it out';say(Cap(name(t))+' is too close to the '+wallBy(t)[1]+' for the claw to close round it. Putting a toe on top to draw it out.')
 if(!(yield* go(s.pre,[t])))return false
 yield* settle(s.p);yield* P3.freeLeg(s.i);const m=P3.robotBase(),w=pose(m,s.i);if(!w){S.log.push(['draw: no pose',back(m,t.c).map(Math.round)]);yield* foot();return false}
 for(const q of way_(s.i,sim.arm.q,w[1],boxesNear(t.c[0],t.c[1]))||[w[1]])yield* P3.arm(q,190)
 yield* P3.arm(w[0],100)
 // the toe presses down and pulls: the rubber grips the thing better than the floor does (assumed), so it comes along
 const p=back(m,t.c),hip=[C.HX,SY[s.i]*C.HY],u=[p[0]-hip[0],p[1]-hip[1]],l=hyp(...u),off=[0,1].map(k=>t.c[k]-at(legF[s.i][2],G_)[k]);let q=w[0]
 for(let d=0;d<=34;d+=.22){
  const g=P3.reach(s.i,[p[0]-u[0]/l*d,p[1]-u[1]/l*d,back(m,[0,0,top-1])[2]],G_,0,-55,-150,-25);if(!g)break
  sim.arm={...sim.arm,q:g};q=g;yield;const f=at(legF[s.i][2],G_),e=[f[0]+off[0]-t.c[0],f[1]+off[1]-t.c[1]],h=Math.min(1,.4/(hyp(...e)+1e-6));wake(t);for(let k=t.a;k<t.a+t.n;k++){X[3*k]+=e[0]*h;X[3*k+1]+=e[1]*h;P[3*k]+=e[0]*h;P[3*k+1]+=e[1]*h}
 }
 yield* P3.arm([q[0],Math.min(q[1]+30,80),q[2],0],150);yield* foot();const by=hyp(t.c[0]-c0[0],t.c[1]-c0[1]);if(by<=12)S.log.push(['draw: moved',by]);return by>12
}
const wallBy=t=>low.map(s=>[hyp(t.c[0]-clamp(t.c[0],s.x0,s.x1),t.c[1]-clamp(t.c[1],s.y0,s.y1)),s.name]).sort((a,b)=>a[0]-b[0])[0]
/** Something hangs on a front claw and comes along with every step: lift that foot, open the claw and shake it off. */
function* shakeOff(t){
 const i=FRONT.map(i=>[hyp(at(legF[i][2],[62,0,0])[0]-t.c[0],at(legF[i][2],[62,0,0])[1]-t.c[1]),i]).sort((a,b)=>a[0]-b[0])[0];if(i[0]>85)return
 const h=S.what;S.what='Shaking it off';say(Cap(name(t))+' is caught on a claw. Shaking it off.');yield* P3.freeLeg(i[1]);const q=sim.arm.q
 for(const u of [[q[0],45,-55,85],[q[0]+14,38,-40,88],[q[0]-14,46,-62,88],[q[0]+14,38,-40,88],[q[0]-14,46,-62,88],[q[0],50,-50,88]])if(allowed(i[1],u))yield* P3.arm(u,240)
 yield* P3.wait(.3);yield* foot();S.what=h
}
/** Fetch one small thing and put it in the tray. */
function* fetch_(t){
 for(let round=0;round<6;round++){
  if(!['floor','wrong'].includes(where(t)))return where(t)==='tray'
  const s=standFor(t)
  if(!s){const [d,w]=wallBy(t);if(d<75){if(round<3&&(yield* drawOut(t)))continue;t.why='no room to get a claw round it by the '+w}else t.why='it lies where the claw cannot get round it';t.fails=5;return false}
  S.what='Walking to it';say('Walking to '+name(t)+'.');const was=t.c.slice()
  if(!(yield* go(s.pre,[t]))){t.fails=9;t.why='the way to it is blocked';return false}
  const moved=()=>hyp(t.c[0]-was[0],t.c[1]-was[1]);if(moved()>14){S.log.push(['nudged',t.name,moved()|0]);if(moved()>45)yield* shakeOff(t);continue}
  yield* settle(s.p);if(moved()>9){S.log.push(['nudged late',t.name,moved()|0]);continue}
  S.slip='';const got=yield* grab(t,s)
  if(!got){yield* foot();continue}
  yield* stow(got);yield* foot();yield* P3.wait(.1)
  if(got!==t){say('That was '+name(got)+'. It comes along if it belongs in the same bag.');if(got.cls!==t.cls)got.stray=true;continue}
  if(load().includes(t)){t.fails=0;return true}
  S.falls++;say(Cap(name(t))+' fell off the tray. Picking it up again.')
 }
 t.fails++;t.why='the claw kept missing it';return load().includes(t)
}
/** Is a thing hidden by the shirt? The robot only finds it once the shirt is gone. */
const covered=t=>things.some(s=>s.kind==='shirt'&&s!==t&&!s.lock&&t.c[0]>s.lo[0]&&t.c[0]<s.hi[0]&&t.c[1]>s.lo[1]&&t.c[1]<s.hi[1]&&(()=>{let n=0;for(let i=s.a;i<s.a+s.n;i++)if(X[3*i+2]>t.hi[2]-4&&hyp(X[3*i]-t.c[0],X[3*i+1]-t.c[1])<26)n++;return n>1})())
function where(t){
 if(t.lock==='claw')return 'claw';if(t.lock==='tray'||inside(t))return 'tray'
 for(const b of bags)if(hyp(t.c[0]-b.c[0],t.c[1]-b.c[1])<BR-(t.big?40:0)&&t.c[2]<200)return b.cls===t.cls?'home':'wrong'
 return t.lo[2]>95?'high':'floor'
}
const bagOf=t=>bags.find(b=>b.cls===t.cls)

// ---- planning the trips
const CAP=4,WEIGHT=.105                                    // most things, and most kilograms, in the tray at once
/** The shortest set of trips for these things to this bag, starting from where the robot is: the first trip, and the length of them all. */
function trips(list,bag){
 const n=Math.min(list.length,8),ds=(a,b)=>hyp(a[0]-b[0],a[1]-b[1])+60,pos=list.slice(0,n).map(t=>t.c),full=(1<<n)-1,here=sim.pose
 const best=(set,from)=>{let b={d:1e9};const it=[];for(let k=0;k<n;k++)if(set>>k&1)it.push(k);const rec=(left,at_,d,seq)=>{if(d>=b.d)return;if(!left.length){const e=d+ds(at_,bag.c);if(e<b.d)b={d:e,seq};return}for(const k of left)rec(left.filter(j=>j!==k),pos[k],d+ds(at_,pos[k]),[...seq,k])};rec(it,from,0,[]);return b}
 const fits=set=>{let c=0,m=0;for(let k=0;k<n;k++)if(set>>k&1){c++;m+=list[k].mass}return c<=CAP&&m<=WEIGHT},tour=new Map(),memo=new Map([[0,{d:0}]])
 const rest=left=>{if(memo.has(left))return memo.get(left);let b={d:1e9};for(let s=left;s;s=(s-1)&left){if(!fits(s))continue;if(!tour.has(s))tour.set(s,best(s,bag.c));const d=tour.get(s).d+rest(left&~s).d;if(d<b.d)b={d}}memo.set(left,b);return b}
 let b={d:1e9};for(let s=full;s;s=(s-1)&full){if(!fits(s))continue;const f=best(s,here),d=f.d+rest(full&~s).d;if(d<b.d)b={d,seq:f.seq.map(k=>list[k])}}
 return b
}
function plan_(){
 const small=things.filter(t=>!t.big&&!t.hard&&!t.fails&&['floor','wrong'].includes(where(t))&&!covered(t)&&t.n);let best=null
 for(const b of bags){
  let list=small.filter(t=>t.cls===b.cls);if(!list.length)continue
  if(S.first&&!list.includes(S.first)&&small.includes(S.first))continue
  const r=trips(list.sort((p,q)=>hyp(p.c[0]-sim.pose[0],p.c[1]-sim.pose[1])-hyp(q.c[0]-sim.pose[0],q.c[1]-sim.pose[1])),b);if(!r.seq)continue
  if(S.first&&list.includes(S.first))r.seq=[S.first,...r.seq.filter(t=>t!==S.first)].slice(0,CAP)
  const start=hyp(r.seq[0].c[0]-sim.pose[0],r.seq[0].c[1]-sim.pose[1]);if(!best||start<best.start)best={bag:b,seq:r.seq,start}
 }
 return best
}

// ---- tipping the tray out over a bag
const LAND=-122                                            // things land about this far to the robot's right
function tipSpot(bag){
 const map=flood(sim.pose[0],sim.pose[1]),lying=things.filter(t=>!t.lock&&hyp(t.c[0]-bag.c[0],t.c[1]-bag.c[1])<BR+80);let best=null
 for(let k=0;k<24;k++)for(const rho of [150,210,270,330,380]){
  const a=k*15,p=[bag.c[0]+rho*Math.cos(a*D),bag.c[1]+rho*Math.sin(a*D),wrap(a-90)];if(!stands(p,20))continue
  const land=toWorld(p,[0,LAND-25]),far=map.to(p);if(far>1e8||hyp(land[0]-bag.c[0],land[1]-bag.c[1])>BR-90)continue
  let cost=far+rho*.25;for(const t of lying){const b=toBody(p,t.c),r=(t.hi[0]-t.lo[0])/2;if(Math.abs(b[0])<125+r*.7&&Math.abs(b[1])<115+r*.7)cost+=t.big?900:260}
  if(!best||cost<best.cost)best={p,cost}
 }
 return best&&best.p
}
function* tipTo(a,T){const from=tray.tip;for(let t=0;t<T;t+=TICK){const u=t/T,v=from+(a-from)*u*u*(3-2*u),k=tipPose(v);tray.tip=v;tray.beta=k.beta;sim.arm={...sim.arm,q:k.q};yield}const k=tipPose(a);tray.tip=a;tray.beta=k.beta;sim.arm={...sim.arm,q:k.q}}
function* unload(bag){
 S.what='To the '+bag.name;say('Carrying '+load().length+' to the '+bag.name+'.');const p=tipSpot(bag);if(!p||!(yield* go(p))){S.log.push(['unload',!!p,sim.pose.map(Math.round)]);return false}
 yield* settle(p);yield* P3.freeLeg(0);const q0=tipPose(0).q
 S.what='Tipping the tray';say('The left claw takes the handle and tips the tray, like a tiny dump truck.')
 yield* P3.armVia([...q0.slice(0,3),45],190);yield* P3.arm(q0,160)
 freeTray();const n=load().length,top=S.stuck?60:TIP;yield* tipTo(top,1.5)
 for(let k=0;k<3;k++){for(let t=0;t<.8;t+=TICK){if(!load().length)break;yield}if(!load().length)break;yield* tipTo(top-13,.22);yield* tipTo(top,.16)}      // something sticks: shake it
 yield* P3.wait(.3);yield* tipTo(0,1.1);yield* P3.arm([...q0.slice(0,3),45],200);yield* foot();if(n)S.trips++;S.log.push(['tipped',n,things.filter(t=>!t.lock&&hyp(t.c[0]-sim.pose[0],t.c[1]-sim.pose[1])<260).map(t=>[t.name,where(t),...toBody(sim.pose,t.c).map(Math.round)].join(' '))])
 return load().length===0
}

// ---- dragging what is too big to lift: a clip on a short cord, tied to the front of the body
const clip={state:'park',p:[0,0,0]}
const PULL=4                                               // N, with perfect grip under its feet
function clipSpot(t,want){                                 // where to clip on: an edge that faces the way it has to go
 const list=[];const deg=span(0,360,16)
 if(t.kind==='shirt')for(const a of deg){let b=-1e9,k=-1;for(let i=t.a;i<t.a+t.n;i++){const v=X[3*i]*Math.cos(a*D)+X[3*i+1]*Math.sin(a*D);if(v>b){b=v;k=i}}list.push([k,a])}
 else for(const k of [3,4,6,8,10,12]){const i=t.a+k;list.push([i,flat(X[3*i]-t.c[0],X[3*i+1]-t.c[1])])}
 let best=null
 for(const [k,a] of list){const c=[X[3*k],X[3*k+1],X[3*k+2]];if(c[2]>95)continue;const e=Math.abs(wrap(a-want));best=(best||[]);best.push({k,c,a,e})}
 for(const o of (best||[]).sort((p,q)=>p.e-q.e).slice(0,9)){
  const s=places(t,o.c,{legs:[1],radii:o.c[2]-bot.ground(o.c[0],o.c[1])>22?CLIPHIGH:CLIPR,aims:[-30,-15],angs:[-40,-20,0,20,40].map(d=>o.a+180+d),pose:(m,i)=>clipPoses(m,o.c),cost:()=>o.e*4});if(s)return {...s,k:o.k}
 }
 return null
}
const CLIPR=[64,72],CLIPHIGH=[78,84,90]                       // how far from the hip to clip on: a high point needs more room
const clipPoses=(m,c)=>{const p=back(m,c);p[2]=Math.max(p[2],-27);const a=P3.reach(1,[p[0],p[1],p[2]+2],CLIPG,15,-90,-150,-35),b=[34,26,18,12,8].map(d=>P3.reach(1,[p[0],p[1],p[2]+d],CLIPG,15,-90,-150,-30)).find(q=>q);return a&&b?[a,b]:null}
function* takeClip(){yield* P3.armVia([...Q_OFF.slice(0,3),45],200);yield* P3.arm([...Q_PEG.slice(0,3),45],150);yield* P3.arm(Q_PEG,200);clip.state='claw';yield* P3.arm(Q_OFF,150)}
function* parkClip(){yield* P3.armVia(Q_OFF,200);yield* P3.arm(Q_PEG,130);clip.state='park';yield* P3.arm([...Q_PEG.slice(0,3),45],220);yield* P3.arm([...Q_OFF.slice(0,3),45],200)}
function* unhitch(){
 if(clip.state!=='on')return
 const t=cord.t;S.what='Taking the clip off';say('Stepping up to take the clip off.')
 for(let n=0;n<4&&clip.state==='on';n++){
  const k=cord.i,c=[X[3*k],X[3*k+1],X[3*k+2]],th=flat(c[0]-sim.pose[0],c[1]-sim.pose[1])+n*9*(n%2?1:-1),p=poseFor(c,1,-30,th+30,CLIPR[0]);if(!stands(p,0)&&n<3)continue
  yield* go(p,[t]);for(let j=0;j<4;j++){const d=poseFor([X[3*k],X[3*k+1],0],1,-30,sim.pose[2]+30,CLIPR[0]);if(j&&hyp(d[0]-sim.pose[0],d[1]-sim.pose[1])<7)break;yield* settle(j?[d[0],d[1],sim.pose[2]]:p)}
  yield* P3.freeLeg(1);const m=P3.robotBase(),w=clipPoses(m,[X[3*k],X[3*k+1],X[3*k+2]]);if(!w){S.log.push(['unclip',back(m,[X[3*k],X[3*k+1],X[3*k+2]]).map(Math.round)]);yield* foot();continue}
  yield* P3.armVia([...w[1].slice(0,3),45],190);yield* P3.arm([...w[0].slice(0,3),45],110);yield* P3.arm(w[0],200);cord.on=false;clip.state='claw';yield* P3.arm(w[1],130);yield* parkClip();yield* foot()
 }
 if(clip.state==='on'){cord.on=false;clip.state='park';S.log.push('clip let go by itself')}
 stir(t.lo,t.hi)
}
function* tow(t){
 const bag=bagOf(t),c=bag.c;S.what='Planning the pull'
 const reachD=t.kind==='shirt'?385:365,map=flood(t.c[0],t.c[1],[t]);let end=null                     // the robot has to end this far past the middle of the bag
 for(let k=0;k<24;k++){
  const u=[Math.cos(k*15*D),Math.sin(k*15*D)],e=[c[0]+u[0]*reachD,c[1]+u[1]*reachD,k*15+180],a=[c[0]-u[0]*150,c[1]-u[1]*150];if(!stands(e,14))continue
  let cost=map.to(a);if(cost>1e8)continue;const d=[a[0]-t.c[0],a[1]-t.c[1]];cost+=Math.abs(wrap(flat(...d)-k*15))*3
  if(!end||cost<end.cost)end={e,a,u,cost}
 }
 if(!end){t.fails=9;t.why='no room to pull it over the bag';return false}
 const way=[...map.path(end.a),end.e.slice(0,2)],first=way.find(p=>hyp(p[0]-t.c[0],p[1]-t.c[1])>220)||end.e,s=clipSpot(t,flat(first[0]-t.c[0],first[1]-t.c[1]))
 if(!s){t.fails=9;t.why='no room to get at it';return false}
 S.route=[t.c.slice(0,2),...way];S.what='Walking to it';say(Cap(name(t))+' is too '+(t.kind==='shirt'?'big':'heavy')+' to lift. Fetching the clip and cord for it.')
 if(!(yield* go(s.pre,[t]))){t.fails++;return false}
 for(let n=0;n<4;n++){                                     // the cloth moves a little as it walks up: correct for that before lifting a foot
  const c=[X[3*s.k],X[3*s.k+1],X[3*s.k+2]],to=n?poseFor(c,1,s.psi,s.ang,s.r):s.p;yield* settle(to)
  const d=poseFor([X[3*s.k],X[3*s.k+1],0],1,s.psi,s.ang,s.r);if(hyp(d[0]-sim.pose[0],d[1]-sim.pose[1])<7)break
 }
 yield* P3.freeLeg(1);S.what='Clipping on';say('The right claw takes the clip and puts it on '+name(t)+'.');yield* takeClip()
 const spot=k=>[X[3*k],X[3*k+1],X[3*k+2]],m=P3.robotBase(),c0=spot(s.k);let w=null                   // the spot it chose, or the nearest one to it that the claw can get at from here
 const order=[];for(let k=t.a;k<t.a+t.n;k++){const p=spot(k),d=hyp(p[0]-c0[0],p[1]-c0[1],p[2]-c0[2]);if(d<75)order.push([d,k])}order.sort((a,b)=>a[0]-b[0])
 for(const [,k] of order){w=clipPoses(m,spot(k));if(w){s.k=k;break}}
 // it comes down until the clip touches, and closes there: pushing on would only push the thing away
 const touch=()=>{const p=at(legF[1][2],CLIPG);let b=null;for(let k=t.a;k<t.a+t.n;k++){const d=hyp(X[3*k]-p[0],X[3*k+1]-p[1],X[3*k+2]-p[2])-(t.kind==='shirt'?9:R[k]+13)          /* the clip's jaws stick out 11 mm past the point the arm is steered by */;if(d<0&&(!b||d<b[0]))b=[d,k]}return b&&b[1]}
 let hold=null;if(w){yield* P3.armVia(w[1],190);const g=P3.arm(w[0],90);for(;;){hold=touch();if(hold!==null||g.next().done)break;yield}if(hold===null)hold=touch()}
 if(hold===null){S.log.push(['clip',!!w,back(m,spot(s.k)).map(Math.round)]);if(w)yield* P3.arm(w[1]);yield* parkClip();yield* foot();t.fails++;t.why='the clip did not reach it';return false}
 s.k=hold;const q1=sim.arm.q.slice()
 yield* P3.wait(.15);clip.state='on';Object.assign(cord,{on:true,t,i:s.k,T:0});wake(t);yield* P3.arm([...q1.slice(0,3),45],220);yield* P3.arm([...w[1].slice(0,3),45],150);yield* foot()
 S.what='Pulling, walking backwards';say('Walking backwards with '+name(t)+' on the cord, all four feet on the floor.');S.tows++;let hard=0,ok=true
 const e=end.e,u=end.u
 out:for(let n=0;n<way.length;n++){
  const p=way[n];if(n<way.length-1&&hyp(p[0]-sim.pose[0],p[1]-sim.pose[1])<120)continue
  for(let k=0;;k++){
   wake(t);const past=(t.c[0]-c[0])*u[0]+(t.c[1]-c[1])*u[1],near=hyp(t.c[0]-c[0],t.c[1]-c[1]);if(near<BR*.55&&past>-12)break out
   const dx=p[0]-sim.pose[0],dy=p[1]-sim.pose[1],d=hyp(dx,dy);if(d<(n===way.length-1?8:60))break;if(k>240*70){ok=false;break out}
   const j=3*s.k,want=flat(X[j]-sim.pose[0],X[j+1]-sim.pose[1]),da=wrap(want-sim.pose[2]);S.peak=Math.max(S.peak,cord.T);hard=cord.T>PULL-.1?hard+TICK:Math.max(0,hard-TICK)
   if(hard>.5){sim.order=[0,0,0];yield* P3.wait(.2);ok=false;t.fails=9;t.why='it takes more than the 4 N its feet can pull';break out}
   const v=Math.min(85,d*2.4+8)*(Math.abs(da)>40?.3:1),b=(flat(dx,dy)-sim.pose[2])*D;sim.order=P3.rein([v*Math.cos(b),v*Math.sin(b),clamp(da*2.4,-45,45)]);yield
  }
 }
 sim.order=[0,0,0];while(!P3.still())yield
 if(ok&&where(t)!=='home'){t.fails++;t.why='it did not end up on the bag'}
 yield* unhitch();S.route=null;return ok
}

// ---- the whole job
const STEPS=['Look round, and plan the shortest trips','Pick up what a claw can hold: laundry on one trip, toys on another','Tip the tray out over the right bag','Clip on to what is too big to lift, and pull it over','Look again: what was underneath?','Stop, and say what it left']
const phase=n=>{S.stage=n;document.querySelectorAll('#steps li').forEach((l,k)=>{l.className=k<n?'done':k===n?'now':''})}
const leftOver=()=>things.filter(t=>where(t)!=='home')
const cargo=()=>load().filter(t=>!t.ride)                 // what it has yet to tip out; something that will not leave the tray does not hold up the rest
function* job(first){
 S.busy=true;S.first=first||null;if(!first||!S.time){S.time=S.walked=S.trips=S.misses=S.grips=S.tows=S.peak=S.falls=0}
 for(const t of things){t.ride=false;if(t.fails){t.fails=0;t.why=''}}
 phase(0);S.what='Looking';say('Looking round and planning the trips.');yield* P3.wait(1);let looked=false,aside=0;if(clip.state==='on')yield* unhitch()
 for(let guard=0;guard<40;guard++){
  const p=plan_()
  if(S.first&&S.first.big&&!cargo().length){phase(3);const t=S.first;S.first=null;yield* tow(t);continue}
  if(p&&!cargo().length){
   phase(1);S.route=[...p.seq.map(t=>t),p.bag.c]
   for(let k=0;k<p.seq.length;k++){const t=p.seq[k];S.route=[...p.seq.slice(k),p.bag.c];if(cargo().reduce((s,u)=>s+u.mass,0)+t.mass>WEIGHT+.02||cargo().length>=CAP)break;if(!covered(t))yield* fetch_(t);if(S.first===t)S.first=null
    if(S.first&&S.first!==t&&!p.seq.includes(S.first))break}
   if(!cargo().length)continue
  }
  if(cargo().length){
   phase(2);const list=cargo(),n1=list.filter(t=>t.cls===list[0].cls).length,bag=bagOf(n1*2>=list.length?list[0]:list.find(t=>t.cls!==list[0].cls));S.route=[bag.c];if(!(yield* unload(bag))&&cargo().length){S.stuck=(S.stuck||0)+1;if(S.stuck>2){for(const t of cargo()){t.ride=true;t.why='it hangs on in the tray'}S.stuck=0}}else S.stuck=0
   S.route=null;continue
  }
  const big=things.filter(t=>t.big&&t.fails<3&&where(t)==='floor').sort((a,b)=>hyp(a.c[0]-sim.pose[0],a.c[1]-sim.pose[1])-hyp(b.c[0]-sim.pose[0],b.c[1]-sim.pose[1]))
  if(big.length){phase(3);yield* tow(big[0]);phase(4);say('Looking again at the place where it was.');yield* P3.wait(.6);continue}
  if(!looked&&things.some(t=>t.fails&&t.fails<9&&!t.hard&&where(t)==='floor')){looked=true;for(const t of things)if(t.fails<9)t.fails=0;continue}      // one more go at what it missed
  if(aside<2&&onBags()){aside++;S.route=null;S.what='Stepping aside';yield* go([REST[0],REST[1],REST[2]]);if(plan_())continue}      // off the bag; and if a foot took something along, that is put back
  break
 }
 S.route=null;S.first=null;phase(5);S.what='Stepping aside'
 if(onBags())yield* go([REST[0],REST[1],REST[2]])
 phase(6);S.busy=false;S.what='Done';const rest=leftOver(),reasons=rest.map(t=>name(t)+' ('+(t.hard||(where(t)==='high'?'too high up for it':covered(t)?'under the shirt':t.why||'not reached'))+')')
 say((rest.length?'Done. Left for you: '+reasons.join('; ')+'. ':'Done. The floor is clear. ')+'Now it needs a person: pull the cords, and carry the laundry bag to the washing machine.')
}
const REST=[330,-1010,90],onBags=()=>onBag(...sim.pose)||bags.some(b=>hyp(sim.pose[0]-b.c[0],sim.pose[1]-b.c[1])<BR+170)
/** Stop: let go, put the tray and the clip back, stand on four feet. */
function* halt(){
 S.what='Stopping';say('Stopping: letting go and standing on four feet.');sim.order=[0,0,0];S.route=null;S.first=null
 if(sim.arm){
  if(tray.tip>0){yield* tipTo(0,1);yield* P3.arm([...sim.arm.q.slice(0,3),45],200)}
  if(things.some(t=>t.lock==='claw')){const i=sim.arm.leg,q=sim.arm.q;yield* P3.arm([...q.slice(0,3),Math.min(90,q[3]+45)],220);letGo();S.holding=null;yield* P3.wait(.2)}
  if(clip.state==='claw')yield* parkClip()
  yield* foot()
 }
 if(sim.leanAim)yield* P3.lean(null)
 while(!P3.still())yield
 S.busy=false;phase(-1);S.what='Stopped';say('Stopped. '+(clip.state==='on'?Cap(name(cord.t))+' is still on the cord; press the button and it takes the clip off first.':load().length?'There '+(load().length>1?'are ':'is ')+load().length+' in the tray; press the button to go on.':'Press the button to go on.'))
}

// ---- a messy floor, different every time
const SOCKS=[['blue striped sock','#3f6fae','#e9e4d2'],['red sock','#c14a45','#f3ede0'],['grey sock','#8a9096','#2f6f8a'],['green sock','#5d9a6b','#f0e9d6'],['yellow sock','#dca93a','#51616e'],['white sock','#eeece4','#b8bec2']]
const SHIRTS=[['yellow T-shirt','#e6b445','#f6efdd'],['blue T-shirt','#4b7fb5','#f1ede2'],['green T-shirt','#6fa27a','#f3efe2'],['red T-shirt','#c65b4d','#f5ecdf']]
const BLOCKS=[['red block','#cf3f31'],['blue block','#2d68bd'],['yellow block','#e8bb2c'],['green block','#3a9a58'],['orange block','#e57a28']]
const CARS=[['red toy car','#d2382e'],['blue toy car','#2f73c4'],['green toy car','#3b9355']],BALLS=[['bouncy ball','#e0518e'],['bouncy ball','#3fb0a5'],['bouncy ball','#f08a24']],BEARS=[['teddy bear','#a9764a'],['teddy bear','#c9a27a'],['teddy bear','#8d8f98']]
const shuffled=a=>{const b=a.slice();for(let k=b.length-1;k>0;k--){const j=Math.floor(rnd()*(k+1));[b[k],b[j]]=[b[j],b[k]]}return b}
const newLooks=[]                                          // told when the set of things changes, so the drawing can follow
function mess(n){
 seed=n??Math.floor(Math.random()*1e9);S.seed=seed;for(let k=0;k<4;k++)rnd()
 things.length=0;used=0;sacking=null;for(const b of bags)b.s=0
 Object.assign(cord,{on:false,t:null,T:0});Object.assign(clip,{state:'park'});Object.assign(tray,{tip:0,beta:0});hand.t=null;app.job=null
 Object.assign(S,{busy:false,time:0,walked:0,trips:0,misses:0,grips:0,tows:0,peak:0,falls:0,route:null,first:null,holding:null,stuck:0,log:[]})
 P3.teleport(...REST);sim.arm=null;base=null;trayM=null;for(const b of parts)b.m=null
 const taken=[],ok=(x,y,m)=>x>ROOM.x0+m&&x<ROOM.x1-m&&y>ROOM.y0+m&&y<ROOM.y1-m&&bags.every(b=>hyp(x-b.c[0],y-b.c[1])>BR+m*.6+45)&&hyp(x-REST[0],y-REST[1])>(m>100?270:190)+m&&gap(x,y)>m
 const heaps=[[between(-700,350),between(-650,20)],[between(-1100,420),between(-1000,60)]]
 /** Somewhere on the floor: in one of two heaps, half under the bed, by a wall, or anywhere. */
 const spot=(m,bed,wall)=>{for(let k=0;k<400;k++){const r=rnd();let p
  if(r<bed)p=[between(-1350,330),between(205,460)];else if(r<bed+wall){const w=Math.floor(rnd()*3);p=w===0?[SHELF.x1+between(m*.5,m*1.2),between(-1150,-560)]:w===1?[ROOM.x0+between(m*.5,m*1.2),between(-440,180)]:[between(-1100,-100),ROOM.y0+between(m*.5,m*1.2)]}
  else if(r<bed+wall+.42){const h=heaps[Math.floor(rnd()*2)];p=[h[0]+bell()*105,h[1]+bell()*90]}else p=[between(-1420,520),between(-1130,190)]
  if(ok(p[0],p[1],r<bed+wall&&r>=bed?m*.4:m)){taken.push(p);return p}}return [between(-500,200),between(-500,0)]}
 const up=(x,y)=>12+taken.filter(p=>hyp(p[0]-x,p[1]-y)<80).length*22
 const socks=shuffled(SOCKS),ns=3+Math.floor(rnd()*3);let pair=rnd()<.6
 const list=[]
 if(rnd()<.85){const k=SHIRTS[Math.floor(rnd()*4)],t=addShirt(...k),[x,y]=spot(150,.1,0),a=rnd()*2*Math.PI,fold=between(-60,120),c=Math.cos(a),s=Math.sin(a),sx=between(.55,.8),sy=between(.55,.85),f1=rnd()*6,f2=rnd()*6
  setAt(t,p=>{let u=p[0],v=p[1],z=20;if(v>fold){v=2*fold-v;z+=24}u=u*sx+10*Math.sin(v/30+f1);v=v*sy+10*Math.sin(u/34+f2);z+=14*Math.sin(u/27+f1)*Math.cos(v/31+f2)+bell()*3;return [x+c*u-s*v,y+s*u+c*v,Math.max(9,z+12)]})}
 for(let k=0;k<ns;k++)list.push(()=>{const [nm,co,tr]=pair&&k<2?socks[0]:socks[k],t=addSock(nm,co,tr),[x,y]=spot(40,k<2?.55:.12,.12),a=rnd()*2*Math.PI,c=Math.cos(a),s=Math.sin(a),ball_=rnd()<.4,z=up(x,y),f=rnd()*6
  if(pair&&k<2)t.name=(k?'other ':'')+nm
  setAt(t,(p,j)=>{let u=p[0],v=p[1],w=0;if(ball_){const r=j>>1;u=26*Math.sin(r*1.9+f)+p[1]*.3;v=24*Math.cos(r*2.3+f)+(j%2?8:-8);w=r*5}return [x+c*u-s*v,y+s*u+c*v,z+w]})})
 const nb=2+Math.floor(rnd()*3);shuffled(BLOCKS).slice(0,nb).forEach(b=>list.push(()=>{const t=addBlock(...b),[x,y]=spot(28,.08,.22);setRigid(t,[x,y,up(x,y)+8],qmul(qaxis(0,0,1,rnd()*6.3),qaxis(1,0,0,Math.floor(rnd()*4)*Math.PI/2+bell()*.15)))}))
 if(rnd()<.75)list.push(()=>{const t=addCar(...CARS[Math.floor(rnd()*3)]),[x,y]=spot(45,.15,.15);setRigid(t,[x,y,up(x,y)+14],qmul(qaxis(0,0,1,rnd()*6.3),qaxis(1,0,0,rnd()<.25?Math.PI/2:0)))})
 if(rnd()<.75)list.push(()=>{const t=addBall(...BALLS[Math.floor(rnd()*3)]),[x,y]=spot(30,.1,.1);setAt(t,()=>[x,y,30]);V[3*t.a]=bell()*170;V[3*t.a+1]=bell()*170})
 for(const f of shuffled(list))f()
 if(rnd()<.6){const t=addTeddy(...BEARS[Math.floor(rnd()*3)],between(.18,.56)),[x,y]=spot(140,.05,0);setRigid(t,[x,y,75],qmul(qaxis(0,0,1,rnd()*6.3),qaxis(0,1,0,rnd()<.3?Math.PI:bell()*.3)))}
 if(rnd()<.35){const t=addBook('picture book','#4f7f9a'),[x,y]=spot(130,0,0);setRigid(t,[x,y,taken.length?40:8],qaxis(0,0,1,rnd()*6.3))}
 things.forEach(t=>{for(let i=t.a;i<t.a+t.n;i++)owner[i]=t})
 settling=true;for(let k=0;k<240*2.2;k++)physics_(TICK);settling=false
 for(const t of things)if(t.kind!=='ball'){t.asleep=true;for(let i=3*t.a;i<3*(t.a+t.n);i++)V[i]=0}
 S.total=things.length;for(const f of newLooks)f()
}
// ---- the bags drawn shut
function* shut(){
 S.busy=true;S.what='Pulling the cords';say('You pull the cords. The mats become two sacks, with everything inside.');for(const t of things)wake(t)
 for(let t=0;t<2.6;t+=TICK){const u=Math.min(1,t/2.4),s=u*u*(3-2*u);for(const b of bags)b.s=s;if(Math.round(t/TICK)%4===0)sacking=bags.map(b=>({b,pr:profile(s)}));yield}
 for(let t=0;t<.5;t+=TICK)yield
 for(const t of things)if(where(t)==='home'||where(t)==='wrong'){t.asleep=true;for(let i=3*t.a;i<3*(t.a+t.n);i++)V[i]=0}
 sacking=null;S.busy=false;S.what='Tied up';say('Tied up. Laundry to the washing machine, toys on a hook. Press Make a mess again for another evening.')
}
let lastAt=null
app.tick=dt=>{physics_(dt);if(S.busy&&S.what!=='Pulling the cords')S.time+=dt;const p=sim.pose;if(lastAt){const d=hyp(p[0]-lastAt[0],p[1]-lastAt[1]);if(d<5)S.walked+=d}lastAt=[p[0],p[1]];if(audit.on)look_()}
// ---- checks used by the tests
const audit={on:false,n:0,feet:0,body:0,bad:0,arm:0,list:[]}
function look_(){
 if(++audit.n%12)return
 for(let i=0;i<4;i++){if(sim.arm&&sim.arm.leg===i)continue;const f=sim.feet[i];if(low.some(s=>f[0]>s.x0-6&&f[0]<s.x1+6&&f[1]>s.y0-6&&f[1]<s.y1+6)){audit.feet++;audit.list.push(['foot',i,...f.map(Math.round),S.what])}}
 if(sim.bad.some(b=>b))audit.bad++
 const near=boxesNear(sim.pose[0],sim.pose[1]);if(near.length){const m=P3.robotBase();if(boxHit({c:at(m,[0,0,46]),u:[0,1,2].map(k=>[m[4*k],m[4*k+1],m[4*k+2]]),e:[69,76,44]},near[0])||near.some(s=>boxHit({c:at(m,[0,0,46]),u:[0,1,2].map(k=>[m[4*k],m[4*k+1],m[4*k+2]]),e:[69,76,44]},s))){audit.body++;audit.list.push(['body',...sim.pose.map(Math.round),S.what])}
  if(sim.arm&&!armFree(m,sim.arm.leg,sim.arm.q,near)){audit.arm++;audit.list.push(['arm',...sim.pose.map(Math.round),S.what])}}
}
const report=()=>({seed:S.seed,n:things.length,home:things.filter(t=>where(t)==='home').length,left:leftOver().map(t=>t.name+':'+where(t)+':'+(t.hard?'hard':t.why)+(covered(t)?' covered':'')),busy:S.busy,time:Math.round(S.time),walked:Math.round(S.walked),trips:S.trips,tows:S.tows,grips:S.grips,misses:S.misses,falls:S.falls,peak:+S.peak.toFixed(2),what:S.what,audit:[audit.feet,audit.body,audit.arm,audit.bad],log:S.log})
// ---- drawing the room
const {piece,wood,shade,lathe,sheet,Y}=DECOR,softBox_=(a,b,r)=>DECOR_BED.softBox(a,b,r,null,60,30)
const cam={follow:false,auto:true,shown:0,cut:false},look={bags:[],things:new Map()}
const DB=DECOR_BED,Q=DECOR
function room(){
 const {x0,x1,y0,y1}=ROOM,WALL='#c9dce3',up_=[['#f7f2e6','paint']],n_=e=>e[1]>y1,w_=e=>e[0]<x0,e_=e=>e[0]>x1;void up_
 Q.planks({x0,y0,x1,y1,color:'#d8b98c',w:125,vary:.05,seed:4});const wl={panel:760,panelColor:'#f5f1e6'}
 Q.wall({from:[x1,y1],to:[x0,y1],h:2300,color:WALL,...wl});Q.wall({from:[x0,y1],to:[x0,y0],h:2300,color:WALL,...wl});Q.wall({from:[x1,y0],to:[x1,y1],h:2300,color:WALL,...wl});Q.wall({from:[x0,y0],to:[x1,y0],h:2300,color:WALL,...wl})
 Q.rug({x0:RUG.x0,y0:RUG.y0,x1:RUG.x1,y1:RUG.y1,t:RUG.h,style:'border',c:['#f1e7d0','#6f9fb0','#e0885a','#e7bd58'],fringe:false})
 // the bed, painted, with turned knobs; what is over the robot is cut away while it works under there
 const B=BED,cut=e=>cam.cut||(e&&e[0]>B.x0-60&&e[0]<B.x1+60&&e[1]>B.y0-60&&e[1]<B.y1+60&&e[2]>B.under-60&&e[2]<B.top+160),blue={color:'#4f8aa3',mat:'gloss',rough:.4},my=(B.y0+B.y1)/2
 piece({},p=>{for(const [x,y] of POSTS){const h=x<0?760:560;p(blue,roundBox([x,y,0],[x+60,y+60,h-34],9,3),lathe(x+30,y+30,[[0,h-36],[25,h-36],[27,h-30],[16,h-24],[13,h-18],[24,h-6],[29,h+10],[24,h+27],[0,h+34]],24))}
  for(const [x,z0,z1,n] of [[B.x0+30,B.under+190,700,7],[B.x1-30,B.under+20,500,7]]){p(blue,roundBox([x-15,B.y0+50,z1-54],[x+15,B.y1-50,z1],12,3),roundBox([x-13,B.y0+50,z0],[x+13,B.y1-50,z0+50],6,2));for(let k=0;k<n;k++){const y=B.y0+60+(B.y1-B.y0-120)*(k+1)/(n+1);p({color:'#f5f1e6',mat:'gloss',rough:.4},roundBox([x-8,y-20,z0+44],[x+8,y+20,z1-48],5,2))}}})
 piece({hide:cut},p=>{p(blue,roundBox([B.x0+20,B.y0+8,B.under],[B.x1-20,B.y0+42,B.under+90],8,2),roundBox([B.x0+20,B.y1-42,B.under],[B.x1-20,B.y1-8,B.under+90],8,2));p(wood('#d2ab78',Y,'pine'),...Array.from({length:14},(_,k)=>box([B.x0+50+k*133,B.y0+40,B.under+10],[B.x0+130+k*133,B.y1-40,B.under+28])))})
 DB.mattress({lo:[B.x0+50,B.y0+20,B.under+28],hi:[B.x1-50,B.y1-20,B.top-6],r:34,color:'#f3eee2',hide:cut})
 {// the duvet: tucked back at the pillow, hanging over the front edge
  const nx=40,ny=30,X_=[],xa=B.x0+470,xb=B.x1-66,h=(x,y)=>B.top+4+9*Math.sin(x*.011+Math.sin(y*.012)*1.4)*Math.sin(y*.010+1),half=(B.y1-B.y0)/2+4,drop=92,L=2*(half+drop)
  for(let i=0;i<ny;i++)for(let j=0;j<nx;j++){const x=xa+(xb-xa)*j/(nx-1),s=i/(ny-1)*L-half-drop,a=Math.abs(s),over=Math.max(0,a-half+18);X_.push(x+(i<2?4*Math.sin(j*.9):0),my+Math.sign(s)*Math.min(a,half+6*(over>0?1-Math.exp(-over/12):0)+(over>0?5*Math.sin(x*.021):0)),h(x,my)-(over>18?over-18+7:7*(over/18)**2))}
  const d=DB.duvet({nx,ny,w:1330,l:L,sub:2,thick:20,box:1330/78*10,colors:['#f4ecdb','#e39a72','#7fb0bf','#ecca74','#a9c39a'],face:(u,v)=>{const a=Math.floor(u/(1330/78*10)+.001),b=Math.floor(v/(L/58*10)+.001);return (a+b)%2?0:1+(a+3*b+(b>>1))%4},back:()=>2,rim:2,opt:{dynamic:false,hide:cut}});d.update(X_)
  piece({hide:cut},p=>p({color:'#6f9fb0',mat:'cotton'},softBox_([xa-10,B.y0+2,B.top-2],[xa+130,B.y1-2,B.top+34],16)))
  DB.bedPillow({hide:cut,at:[B.x0+262,my,B.top-8],w:360,d:560,h:120,turn:0,trim:'#e0885a',color:'#fbf8f0'})}
 DB.teddy({at:[B.x0+300,my+60,B.top+84],turn:62,h:210,color:'#c9a27a',hide:cut})
 // on the walls
 Q.window({at:[50,y1,1050],w:760,h:900,bars:[2,2],curtains:'#e9c46d',rod:'#f5f1e6',closed:.08,drop:-190})
 DB.bunting({at:[1040,y1,1800],w:920,n:9,sag:110,s:110,hide:n_});Q.picture({hide:n_,at:[-930,y1,1420],w:400,h:500,art:'hills',frame:'#f5f1e6',colors:['#e0885a','#6f9fb0','#e7bd58']})
 DB.wallMarks({hide:n_,at:[0,y1,0],list:[['cloud',-1290,1880,95,'#ffffff'],['cloud',-560,2060,75,'#ffffff'],['star',1330,1330,38,'#e7bd58',12],['star',880,1420,26,'#e0885a',-8],['star',1130,1210,22,'#ffffff',20]]})
 DB.pegs({at:[x1,-520,1150],turn:-90,w:620,n:4,bag:'#e0885a',color:'#d2ab78',hide:e_});DB.wallMarks({hide:e_,at:[x1,0,0],turn:-90,list:[['cloud',-520,1700,110,'#ffffff'],['moon',-60,1850,75,'#e7bd58',-20],['star',160,1700,34,'#e7bd58',10],['star',420,1880,28,'#ffffff',0]]})
 DB.wallShelf({at:[x0,-885,1180],turn:90,w:700,d:180,color:'#d2ab78',hide:w_});DB.train({at:[x0+90,-800,1180],turn:90,hide:w_});DB.wallMarks({hide:w_,at:[x0,-885,0],turn:90,list:[['circle',-160,1660,120,'#e7bd58'],['cloud',60,1610,120,'#ffffff'],['heart',330,1560,45,'#e0885a',8]]});Q.picture({hide:w_,at:[x0,300,1450],turn:90,w:380,h:480,art:'fruit',frame:'#f5f1e6',colors:['#e0885a','#6f9fb0','#e7bd58']})
 // the low shelf: books, boxes with labels, things on top
 const s=SHELF,ym=(s.y0+s.y1)/2,top=620
 piece({},p=>{const c={color:'#f5f1e6',mat:'gloss',rough:.45};p(c,roundBox([s.x0,s.y0,0],[s.x1,s.y0+20,top-20],3,1),roundBox([s.x0,s.y1-20,0],[s.x1,s.y1,top-20],3,1),box([s.x0,ym-9,40],[s.x1-3,ym+9,top-18]),box([s.x0,s.y0+10,10],[s.x0+10,s.y1-10,top-10]),box([s.x0,s.y0+10,0],[s.x1-16,s.y1-10,45]),box([s.x0,s.y0+10,310],[s.x1-3,s.y1-10,328]));p(wood('#d2ab78',Y,'pine'),roundBox([s.x0,s.y0-6,top-22],[s.x1,s.y1+6,top],6,2))
  for(const [a,b,c1] of [[s.y0+36,ym-24,'#e0885a'],[ym+24,s.y1-36,'#6f9fb0']]){p({color:c1,mat:'wicker'},softBox_([s.x0+40,a,46],[s.x1-14,b,248],14));p({color:shade(c1,-.18),mat:'cotton'},roundBox([s.x0+36,a-3,226],[s.x1-10,b+3,252],5,2));p({color:'#f7f1e2',mat:'paper'},roundBox([s.x1-14,(a+b)/2-44,128],[s.x1-11.5,(a+b)/2+44,184],1,1));p({color:'#3f4a50',mat:'paper'},moved(DB.mark(a<ym-100?'A':'B',19,.6),[0,1,0,0,0,0,1,0,1,0,0,0,s.x1-11.4,(a+b)/2,156,1]))}})
 {const cols=['#c65b4d','#4d7fb3','#e6b445','#5f9a72','#8d6a9a','#e9e2d0'],bk=cols.map(()=>[]),tt=[];let y=s.y0+30,q=0;while(y<-566){if(Math.abs(y+885)<34){y=-848;continue}const w=16+((q*37)%20),h=170+((q*53)%70),x=s.x1-40-(q*29)%30;bk[q%6].push(roundBox([s.x0+60,y,329],[x,y+w-2,329+h],3,1));tt.push(box([x-.2,y+3,329+h*.62],[x+.5,y+w-5,329+h*.80]));y+=w;q++}piece({},p=>{bk.forEach((g,k)=>p({color:cols[k],mat:'cloth'},g));p({color:'#f7f1e2',mat:'paper'},tt)})}
 Q.tableLamp({at:[s.x0+150,s.y1-120,top],h:330,color:'#e7bd58',on:true});DB.ringStack({at:[s.x0+150,s.y0+130,top],r:58});Q.bookStack({at:[s.x0+150,ym-10,top],turn:80,n:3,colors:['#6f9fb0','#f2ead8','#e0885a']})
 // an ordinary tall hamper, for comparison
 const t=TALL;Q.basket({at:[t.x,t.y,0],r:t.r-7,h:t.h-9,handles:false,color:'#cfa873'});piece({at:[t.x,t.y,0]},p=>{const c=[],n=60;p({color:'#f3ead6',mat:'linen'},sheet(n,8,(u,v)=>{const a=u*2*Math.PI,k=v<.55?1:0,r=k?t.r-1+2.4*Math.sin(a*11):t.r-20-30*(v-.55);return [Math.cos(a)*r,Math.sin(a)*r,v<.55?t.h-88+88*v/.55:t.h-(v-.55)*500]}));for(let k=0;k<n;k++){const a=k/n*2*Math.PI;c.push([Math.cos(a)*(t.r+.5),Math.sin(a)*(t.r+.5),t.h-76])}p({color:'#e0885a',mat:'cotton'},tube(c,1.5,5,true))})
 DB.compact()
 scene.centre=[0,-50,250];scene.radius=2150;scene.sky='#e6ecea';scene.sun=P3.norm([-.40,-.60,.95]);scene.skylight=[.47,.50,.54];scene.exposure=.94
}
// the bags: one round sheet each, in stripes, with the cord in its hem
const SEG=96,RINGS=15
function bagShape(b){
 const pr=profile(b.s),up=1.4*(1-b.s),p=[b.c[0],b.c[1],1.5+up];      // drawn a little high, so the floor does not show through
 for(const [k,[r,z]] of pr.entries())for(let j=0;j<SEG;j++){const a=j/SEG*2*Math.PI,f=k/(pr.length-1),w=1+b.s*(.10*f*Math.sin(a*16)+.03*Math.sin(a*5+1)*f);p.push(b.c[0]+r*w*Math.cos(a),b.c[1]+r*w*Math.sin(a),z+up*(1-f)+b.s*3*Math.sin(a*8)*f)}
 return p
}
const BAGUV=[0,0];for(let k=0;k<RINGS;k++)for(let j=0;j<SEG;j++){const a=j/SEG*2*Math.PI,r=BR*k/(RINGS-1);BAGUV.push(r*Math.cos(a),r*Math.sin(a))}
function bagIndex(part){const i=[];for(let j=0;j<SEG;j++){const n=(j+1)%SEG;if((Math.floor(j/6)%2)===part)i.push(0,1+j,1+n);for(let k=0;k<RINGS-1;k++)if((Math.floor(j/6)%2)===part){const a=1+k*SEG+j,c=1+k*SEG+n;i.push(a,a+SEG,c+SEG,a,c+SEG,c)}}return i}
function hemShape(b){const pr=profile(b.s),[r,z]=pr[pr.length-1];return ring([b.c[0],b.c[1],Math.max(HEM,z)],Math.max(9,r),HEM*(1-.1*b.s),[0,0,1],56)}
function buildBags(){
 for(const [k,b] of bags.entries()){
  const col=k?['#e39a4a','#edb06a','#a34c2c']:['#5f86b4','#e8ecef','#2f4d74'],p=bagShape(b),I=[bagIndex(0),bagIndex(1)],l={b,s:-1,I}
  l.obj=I.map((i,n)=>put({p,n:P3.normals(p,i),uv:BAGUV,i},{color:col[n],dynamic:true,mat:'linen'}))
  l.hem=put(hemShape(b),{color:col[2],dynamic:true,mat:'cotton'})
  l.loop=put(merge([tube([[0,0,0],[10,0,40],[46,0,96],[70,0,92],[66,0,52],[22,0,10],[0,0,0]],3.2,7),roundBox([-10,-9,2],[10,9,22],5,2)]),{color:col[2],mat:'cotton'});l.end=put(merge([tube([[0,0,4],[40,-16,4],[86,8,4],[120,-4,4]],3.2,7),cylinder([116,-4,7],[136,-4,7],7,14),ring([117,-4,7],7,1.2,[1,0,0],16)]),{color:col[2],mat:'cotton',model:move(b.c[0]-BR,b.c[1]-20,0)})
  look.bags.push(l)
 }
}
function drawBags(){for(const l of look.bags){if(l.s===l.b.s)continue;l.s=l.b.s;const p=bagShape(l.b),n=P3.normals(p,l.I[0].concat(l.I[1]));l.obj.forEach(o=>refresh(o.mesh,{p,n}));refresh(l.hem.mesh,hemShape(l.b));const pr=profile(l.s);l.loop.visible=l.s>.95;l.end.visible=l.s<.05;l.loop.model=move(l.b.c[0],l.b.c[1],pr[pr.length-1][1]+4)}}
// ---- drawing the things
function sockRings(t){
 const p=(k,e)=>{const a=3*(t.a+2*k+e);return [X[a],X[a+1],X[a+2]]},rail=e=>{const o=[];for(let k=0;k<SOCKR;k++){o.push(p(k,e));if(k<SOCKR-1){const a=p(Math.max(0,k-1),e),b=p(k,e),c=p(k+1,e),d=p(Math.min(SOCKR-1,k+2),e);o.push([0,1,2].map(j=>(-a[j]+9*b[j]+9*c[j]-d[j])/16))}}return o}
 const A=rail(0),B=rail(1),n=A.length,mid=A.map((q,k)=>mix(q,B[k],.5)),P_=[],N_=[],Rg=12
 const ringAt=(c,a,up,hw,th)=>{for(let k=0;k<Rg;k++){const f=k/Rg*2*Math.PI,cs=Math.cos(f),sn=Math.sin(f),u=(hw-th)*(Math.abs(cs)<1e-9?0:Math.sign(cs))+th*cs,w=th*sn;for(let j=0;j<3;j++){P_.push(c[j]+a[j]*u+up[j]*w);N_.push(a[j]*cs+up[j]*sn)}}}
 for(let k=0;k<n;k++){
  const tan=P3.norm(P3.sub(mid[Math.min(n-1,k+1)],mid[Math.max(0,k-1)])),a0=P3.norm(P3.sub(B[k],A[k])),up=P3.norm(P3.cross(tan,a0)),a=P3.cross(up,tan),hw=P3.len(P3.sub(B[k],A[k]))/2+6
  if(k===0)ringAt(mid[0],a,up,3,2.4)
  ringAt(mid[k],a,up,hw+(k<3?1:0),6+(k<3?.8:0));if(k===n-1)for(const [off,sc] of [[4,.82],[6.5,.5],[7.3,.05]])ringAt(P3.add(mid[k],P3.mulS(tan,off)),a,up,hw*sc,6*sc)
 }
 return {p:P_,n:N_}
}
const SOCKUV=[];for(let r=0;r<2*SOCKR+3;r++)for(let k=0;k<12;k++)SOCKUV.push(26*Math.cos(k/12*2*Math.PI),r*7.5)
const SOCKI=[[],[]];for(let r=0;r<2*SOCKR+2;r++)for(let k=0;k<12;k++){const a=r*12+k,b=r*12+(k+1)%12;SOCKI[r<3||r>12||r===5||r===7?1:0].push(a,b,b+12,a,b+12,a+12)}
// ---- how the shirt looks. Only its picture: a finer T-shirt, cut out on the flat, that is carried by the simulated points around it.
const TEE={W:165,HEM:-208,PIT:64,NY:208,NX:62,FRONT:62,BACK:18,RIB:14,TH:1.8,ROW:13}     // half width, hem, armpit, height and half width of the neck, its depth in front and behind, the ribbed collar, half thickness, height of a row of its mesh
TEE.top=x=>TEE.NY-Math.max(0,Math.abs(x)-TEE.NX)*.24                                      // the line of the shoulder and the sleeve's upper edge
TEE.low=x=>TEE.PIT-Math.max(0,Math.abs(x)-TEE.W)*.03                                      // the sleeve's lower edge
TEE.cuff=[[278,TEE.low(278)],[297,TEE.top(297)]]
TEE.star={at:[0,28],r:66,tips:[0,1,2,3,4].map(k=>[Math.sin(k*.4*Math.PI),Math.cos(k*.4*Math.PI)])}      // the star on the chest: five straight lines
/** The pieces of one shirt: per piece its points (which simulated points carry them, and how far they stand off the cloth) and triangles. */
function cutTee(t){
 const star=t.color==='#e6b445'||t.color==='#c65b4d',seed=parseInt(t.color.slice(1,3),16)*.1,{W,HEM,PIT,NY,NX,FRONT,BACK,RIB,TH,ROW}=TEE
 // the grid with two rows of made-up points around it, each continuing the cloth beside it in a straight line
 const at_=new Map(),key=(i,j)=>i*100+j+1000;for(let i=0;i<SI;i++)for(let j=0;j<SJ;j++)if(t.ix[i][j]>=0)at_.set(key(i,j),new Map([[t.ix[i][j],1]]))
 for(let pass=0;pass<3;pass++){const more=[];for(let i=-2;i<SI+2;i++)for(let j=-2;j<SJ+2;j++){if(at_.has(key(i,j)))continue
   const from=[[1,0],[-1,0],[0,1],[0,-1]].filter(([a,b])=>at_.has(key(i+a,j+b))&&at_.has(key(i+2*a,j+2*b)));if(!from.length)continue
   const m=new Map(),plus=(o,k)=>{for(const [q,w] of o)m.set(q,(m.get(q)||0)+w*k)};for(const [a,b] of from){plus(at_.get(key(i+a,j+b)),2/from.length);plus(at_.get(key(i+2*a,j+2*b)),-1/from.length)}more.push([key(i,j),m])}
  for(const [k,m] of more)at_.set(k,m)}
 const bell_=(u,s)=>Math.exp(-u*u/(s*s))
 // soft folds: from the armpits across the chest, down the belly, across the sleeves
 const fold=(x,y)=>{const a=Math.abs(x),s=x<0?1.7:0,u=clamp((a-W+35)/70,0,1),k=u*u*(3-2*u);return k*2*Math.sin(.11*(y+.55*a)+s+seed)+(1-k)*(2.9*bell_(a-125,62)*bell_(y-48,72)*Math.sin(.085*(y*.75+a)+s+seed)+2.4*Math.min(1,Math.max(0,(70-y)/160))*Math.sin(.052*x+.012*y+.7*Math.sin(.017*y+seed)+seed)+1*Math.sin(.03*x-.045*y+2*seed))}
 const edge=(x,y)=>{const a=Math.abs(x),c=TEE.cuff,ux=c[1][0]-c[0][0],uy=c[1][1]-c[0][1],l=Math.hypot(ux,uy);return Math.min(a<=W?Math.min(W-a+Math.max(0,y-PIT),y-HEM):Math.min(y-TEE.low(a),((c[0][0]-a)*uy+(y-c[0][1])*ux)/l),a>NX?TEE.top(a)-y:99)}
 const thick=(x,y)=>{const u=clamp(edge(x,y)/7,0,1);return TH*Math.sqrt(u*(2-u))}
 const face=s=>(x,y)=>fold(x,y)+s*thick(x,y)
 const parts=[],ids_=new Map(),rest=[],STEP=13
 const node=(a,b)=>{const k=a*1000+b;if(!ids_.has(k)){ids_.set(k,rest.length);rest.push([a,b]);nodes.add(a*STEP,b*STEP,1,fold)}return ids_.get(k)}      // an even net of points over the shirt: on it the layers are kept apart
 const piece=(color,mat)=>{const P_={color,mat,nq:[],nw:[],ref:[],rw:[],at:[0],q:[],w:[],wu:[],wv:[],o:[],gx:[],gy:[],s:[],uv:[],i:[],n:0};parts.push(P_)
  P_.add=(x,y,s,off)=>{const u=x/SX_+11.5,v=y/SX_+8,j=Math.round(u),i=Math.round(v),b=f=>[[.5*(.5-f)**2,.75-f*f,.5*(.5+f)**2],[(f-.5)/SX_,-2*f/SX_,(.5+f)/SX_]],[wu,du]=b(u-j),[wv,dv]=b(v-i),m=new Map()
   for(let a=0;a<3;a++)for(let c=0;c<3;c++)for(const [q,w] of at_.get(key(i+a-1,j+c-1))){const r=m.get(q)||[0,0,0];r[0]+=w*wv[a]*wu[c];r[1]+=w*wv[a]*du[c];r[2]+=w*dv[a]*wu[c];m.set(q,r)}
   for(const [q,r] of m){P_.q.push(q);P_.w.push(r[0]);P_.wu.push(r[1]);P_.wv.push(r[2])}P_.at.push(P_.q.length)
   const e=.4,g=(p,q)=>clamp((p-q)/(2*e),-1.3,1.3);P_.o.push(off(x,y));P_.gx.push(g(off(x+e,y),off(x-e,y)));P_.gy.push(g(off(x,y+e),off(x,y-e)));P_.s.push(s);P_.uv.push(x,y);if(P_!==nodes){const a=Math.floor(x/STEP),b=Math.floor(y/STEP),u=x/STEP-a,v=y/STEP-b;P_.nq.push(node(a,b),node(a+1,b),node(a,b+1),node(a+1,b+1));P_.nw.push((1-u)*(1-v),u*(1-v),(1-u)*v,u*v)}return P_.n++}
  return P_}
 const nodes=piece('','');parts.pop()
 const main=piece(t.color,'cotton'),trim=piece(t.trim,'cotton'),dark=piece(tint(t.color,.74),'cotton');dark.late=[]
 // the two sides of the shirt, row by row
 const right=[0,.15,.31,.59,.81,.95,1].map(s=>s*NX),out=[73,84,95,106,117,128,139,149,158,163,W],XS=[...right,...out],cols=[...XS.slice(1).reverse().map(x=>-x),...XS]
 const rows=[HEM,HEM+1.5,HEM+5,...Array.from({length:21},(_,k)=>PIT-ROW*(20-k)),80,95,110],warp=8,first=rows.indexOf(PIT),stripe=star?[]:[14,16,18].map(k=>rows.indexOf(PIT-ROW*(20-k)))
 for(const s of [1,-1]){
  const f=face(s),neck=x=>Math.abs(x)<NX?NY-(s>0?FRONT:BACK)*Math.sqrt(1-(x/NX)**2):TEE.top(x),ids=new Map()
  const p=(r,c)=>{const x=cols[c],y0=rows[Math.min(r,rows.length-1)];return r<rows.length?[x*(1-.02*Math.sin(Math.PI*clamp((y0-HEM)/(PIT-HEM),0,1))),y0]:[x,y0+(neck(x)-y0)*(r-rows.length+1)/warp]}
  const v=(P_,x,y)=>{const k=(P_===trim?2**32:0)+(Math.round(x*32)+16384)*32768+Math.round(y*32)+16384;if(!ids.has(k))ids.set(k,P_.add(x,y,s,f));return ids.get(k)}
  const face_=[],one=(P_,...e)=>{const i=e.map(q=>v(P_,...q));P_.i.push(...(s>0?i:[i[0],i[2],i[1]]));face_.push([P_,i,e])}
  const St=TEE.star,far=(p,k)=>(p[0]-St.at[0])*St.tips[k][0]+(p[1]-St.at[1])*St.tips[k][1]-St.r*Math.cos(.4*Math.PI)
  const split=(T,k)=>{const d=T.map(p=>far(p,k)),m=[0,1,2].map(e=>{const a=T[e],b=T[(e+1)%3],da=d[e],db=d[(e+1)%3];if(da*db>=0||Math.min(Math.abs(da),Math.abs(db))<.02)return null;const u=da/(da-db),c=[a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u];return hyp(c[0]-St.at[0],c[1]-St.at[1])<St.r+1?c:null}),n=m.filter(q=>q).length
   if(!n)return [T];if(n===1){const e=m.findIndex(q=>q),a=T[e],b=T[(e+1)%3],c=T[(e+2)%3];return [[a,m[e],c],[m[e],b,c]]}
   const e=m.findIndex((q,e)=>q&&m[(e+1)%3]),a=T[e],b=T[(e+1)%3],c=T[(e+2)%3],p=m[e],q=m[(e+1)%3];return [[p,b,q],[a,p,q],[a,q,c]]}
  const tri=(P_,a,b,c)=>{if(!star||P_!==main||![a,b,c].some(p=>hyp(p[0]-St.at[0],p[1]-St.at[1])<St.r+14)){one(P_,a,b,c);return}
   let L=[[a,b,c]];for(let k=0;k<5;k++)L=L.flatMap(T=>split(T,k));for(const T of L){const m=[0,1].map(q=>(T[0][q]+T[1][q]+T[2][q])/3);one([0,1,2,3,4].filter(k=>far(m,k)<0).length>=4?trim:main,...T)}}
  const quad=(P_,a,b,c,d)=>{tri(P_,a,b,c);tri(P_,a,c,d)}
  for(let r=0;r<rows.length-1+warp;r++)for(let c=0;c<cols.length-1;c++)quad(stripe.includes(r)?trim:main,p(r,c),p(r,c+1),p(r+1,c+1),p(r+1,c))
  const S_=[0,.11,.22,.34,.46,.58,.7,.8,.88,.955,.99,1]
  for(const d of [1,-1]){const g=(r,k)=>{const [x,y]=p(r,d>0?cols.length-1:0),u=(y-PIT)/(TEE.top(W)-PIT),a=Math.abs(x),e=[0,1].map(q=>TEE.cuff[0][q]+(TEE.cuff[1][q]-TEE.cuff[0][q])*u);return [d*(a+(e[0]-a)*S_[k]),y+(e[1]-y)*S_[k]]}
   for(let r=first;r<rows.length-1+warp;r++)for(let k=0;k<S_.length-1;k++){const q=[g(r,k),g(r,k+1),g(r+1,k+1),g(r+1,k)];quad(k>=8?trim:main,...(d>0?q:[q[1],q[0],q[3],q[2]]))}}
  // the inside of the back, seen through the neck: the same net as the back itself; a small label is a patch of it
  if(s<0)for(let r=rows.length-1,R=r+warp;r<R;r++)for(let c=0;c<cols.length-1;c++){if(Math.max(Math.abs(cols[c]),Math.abs(cols[c+1]))>NX+.1)continue;const P_=r===R-2&&Math.abs(cols[c]+cols[c+1])<12?trim:dark,i=[p(r,c),p(r,c+1),p(r+1,c+1),p(r+1,c)].map(q=>P_.add(...q,1,fold));P_.i.push(i[0],i[1],i[2],i[0],i[2],i[3])}
  // seams: a narrow darker line along a path, lying in the mesh's own triangles
  const on=(x,y)=>{for(const [P_,i,[a,b,c]] of face_){if(x<Math.min(a[0],b[0],c[0])-.01||x>Math.max(a[0],b[0],c[0])+.01||y<Math.min(a[1],b[1],c[1])-.01||y>Math.max(a[1],b[1],c[1])+.01)continue
    const w=(b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1]),v=((x-a[0])*(c[1]-a[1])-(c[0]-a[0])*(y-a[1]))/w,q=((b[0]-a[0])*(y-a[1])-(x-a[0])*(b[1]-a[1]))/w;if(v>-1e-3&&q>-1e-3&&v+q<1.001)return [i.flatMap(k=>[P_===main?0:1,k]),[1-v-q,v,q]]}return null}
  const line=(pts,w,dash)=>{for(let k=1;k<pts.length;k++){const [a,b]=[pts[k-1],pts[k]],l=Math.hypot(b[0]-a[0],b[1]-a[1]),n=Math.max(1,Math.round(l/(dash||11))),nx=-(b[1]-a[1])/l*w/2,ny=(b[0]-a[0])/l*w/2
    for(let q=0;q<n;q++){const e=[q/n,(q+(dash?.62:1))/n].map(u=>[a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u]);const i=[[e[0],-1],[e[1],-1],[e[1],1],[e[0],1]].map(([o,z])=>on(o[0]+nx*z,o[1]+ny*z));if(!i.includes(null)){const o=dark.ref.length/6;for(const r of i){dark.ref.push(...r[0]);dark.rw.push(...r[1])}dark.late.push(o,o+1,o+2,o,o+2,o+3)}}}}
  line([[-162,HEM+15],[162,HEM+15]],1.5,8);line([[-162,HEM+18.5],[162,HEM+18.5]],1.5,8)
  for(const d of [1,-1]){line(Array.from({length:12},(_,k)=>{const u=k/11;return [d*(W-9*Math.sin(Math.PI*Math.min(1,u*1.1))),PIT+4+(TEE.top(W-6)-PIT-7)*u]}),2.2)
   line([0,1].map(k=>{const a=TEE.cuff[k],b=[W,k?TEE.top(W):PIT],u=.855;return [d*(b[0]+(a[0]-b[0])*u),b[1]+(a[1]-b[1])*u+(k?-3:3)]}),1.5,8)}
 }
 // the collar: a band round the neck in the cloth's own surface; its ribs and roundness are only in the shading
 for(const [s,depth,base] of [[1,FRONT,1],[-1,BACK,-1],[1,BACK,0]]){
  const N=base===1?120:64,B=4,pt=(k,b)=>{const u=Math.PI*k/N,q=1-b/B*1.06+.03;return [-Math.cos(u)*(NX-RIB+RIB*q),NY-Math.sin(u)*(depth-RIB+RIB*q)]},ids=[]
  for(let k=0;k<=N;k++)for(let b=0;b<=B;b++){const [x,y]=pt(k,b),z=Math.sin(Math.PI*b/B),end=Math.min(1,Math.sin(Math.PI*k/N)*4+.25),tilt=[0,-.8,0,.8][k%4]*z,lift=base?s*(TH*end+.3):.3
   const i=trim.add(x,y,s,(x,y)=>fold(x,y));trim.o[i]+=lift;const du=[Math.sin(Math.PI*k/N),-Math.cos(Math.PI*k/N)],dn=[-Math.cos(Math.PI*k/N),-Math.sin(Math.PI*k/N)],tb=s*Math.cos(Math.PI*b/B)*-.75;trim.gx[i]+=dn[0]*tb+du[0]*tilt*s;trim.gy[i]+=dn[1]*tb+du[1]*tilt*s;ids.push(i)}
  for(let k=0;k<N;k++)for(let b=0;b<B;b++){const a=k*(B+1)+b;trim.i.push(a+ids[0],a+1+ids[0],a+B+2+ids[0],a+ids[0],a+B+2+ids[0],a+B+1+ids[0])}
 }
 for(const k of dark.late)dark.i.push(dark.n+k)
 for(let k=0;k<dark.ref.length;k+=6){let x=0,y=0;for(let e=0;e<3;e++){const u=parts[dark.ref[k+2*e]].uv,i=dark.ref[k+2*e+1],w=dark.rw[k/2+e];x+=u[2*i]*w;y+=u[2*i+1]*w}dark.uv.push(x,y)}
 for(const P_ of [...parts,nodes]){for(const k of ['at','q','nq','ref'])P_[k]=Int32Array.from(P_[k]);for(const k of ['w','wu','wv','o','gx','gy','s','nw','rw'])P_[k]=Float32Array.from(P_[k]);const n=P_.n+P_.ref.length/6;P_.p=new Float32Array(3*n);P_.d=new Float32Array(3*n)}
 const n=nodes.n,near=new Int32Array(4*n);rest.forEach(([a,b],k)=>[[1,0],[0,1],[-1,0],[0,-1]].forEach(([c,d],e)=>{near[4*k+e]=ids_.get((a+c)*1000+b+d)??-1}))
 Object.assign(nodes,{a:Int16Array.from(rest,r=>r[0]),b:Int16Array.from(rest,r=>r[1]),near,up:new Float32Array(n),raw:new Float32Array(n),nz:new Float32Array(n),pair:new Int16Array(n*n),PA:new Int16Array(LAYERS),PB:new Int16Array(LAYERS),gap:new Float32Array(LAYERS),need:new Float32Array(LAYERS),root:new Int32Array(LAYERS),sum:new Float32Array(LAYERS),side:new Int8Array(LAYERS),flip:new Int8Array(LAYERS),old:new Int8Array(LAYERS),np:0,la:[],lb:[],next:new Int32Array(n)})
 parts.nodes=nodes;return parts
}
const LAYERS=16000,TILES=new Int32Array(64*64)
/** Where the shirt is folded over itself its layers are drawn apart: whichever lies on top over a whole patch is lifted clear of the one below. Fills nodes.up. */
function layers(t,N){
 const {n,a,b,near,up,raw,nz,pair,PA,PB,gap,need,root,sum,side,old,flip,next}=N,G=5.4,R_=11,p=N.p,d=N.d
 up.fill(0);carried(t,N,null);let x0=1e9,y0=1e9;for(let k=0;k<n;k++){if(p[3*k]<x0)x0=p[3*k];if(p[3*k+1]<y0)y0=p[3*k+1]}
 TILES.fill(-1);let np=0
 for(let i=0;i<n;i++){
  const x=p[3*i],y=p[3*i+1],z=p[3*i+2],u=Math.floor((x-x0)/R_),v=Math.floor((y-y0)/R_),flat=nz[i]
  if(Math.abs(flat)>.3){const sx=-d[3*i]/flat,sy=-d[3*i+1]/flat
   for(let e=-1;e<=1;e++)for(let f=-1;f<=1;f++)for(let j=TILES[((v+f)&63)*64+((u+e)&63)];j>=0;j=next[j]){
    const dx=x-p[3*j],dy=y-p[3*j+1];if(dx*dx+dy*dy>R_*R_)continue
    const far=Math.max(Math.abs(a[i]-a[j]),Math.abs(b[i]-b[j]));if(far<3||np>=LAYERS)continue
    const o=nz[j],h=z-p[3*j+2]-.5*((sx-d[3*j]/o)*dx+(sy-d[3*j+1]/o)*dy);if(h>24||h<-24)continue
    PA[np]=i;PB[np]=j;gap[np]=h;need[np]=G*(far<4?.6:1)/Math.max(.55,Math.min(Math.abs(flat),Math.abs(o)));const w=pair[i*n+j];old[np]=w>0?side[w-1]:0;np++}
   const c=(v&63)*64+(u&63);next[i]=TILES[c];TILES[c]=i}
 }
 // pairs that continue each other in the cloth form a patch, and a patch has one side on top
 for(let k=0;k<N.np;k++)pair[N.la[k]*n+N.lb[k]]=pair[N.lb[k]*n+N.la[k]]=0
 for(let k=0;k<np;k++){pair[PA[k]*n+PB[k]]=k+1;pair[PB[k]*n+PA[k]]=-k-1;root[k]=k;flip[k]=1;sum[k]=0}
 N.np=np;N.la=PA.slice(0,np);N.lb=PB.slice(0,np)
 let turned=1;const top=k=>{turned=1;while(root[k]!==k){const r=root[k];if(root[r]!==r){flip[k]*=flip[r];root[k]=root[r]}turned*=flip[k];k=root[k]}return k}      // turned: -1 where the pair is noted the other way round than its patch
 const join=(k,i,j)=>{const w=pair[i*n+j];if(!w)return;const u=top(k),a=turned,v=top(Math.abs(w)-1),b=turned;if(u!==v){root[u]=v;flip[u]=a*b*(w>0?1:-1)}}
 for(let k=0;k<np;k++){const i=PA[k],j=PB[k];for(let e=0;e<4;e++){const g=near[4*i+e],h=near[4*j+e];if(g>=0)join(k,g,j);if(h>=0)join(k,i,h);if(e<2&&g>=0)for(let f=0;f<4;f++){const q=near[4*j+f];if(q>=0)join(k,g,q)}}}
 for(let k=0;k<np;k++){const r=top(k);sum[r]+=turned*(clamp(gap[k],-9,9)+3*old[k])}
 for(let k=0;k<np;k++){const r=top(k);side[k]=sum[r]*turned<0?-1:1}
 for(let it=0,on=np>0;it<12&&on;it++){on=false
  for(let k=0;k<np;k++){const s=side[k],i=s>0?PA[k]:PB[k],j=s>0?PB[k]:PA[k],w=up[j]+need[k]-s*gap[k];if(w>up[i]+.05){up[i]=Math.min(w,45);on=true}}
  for(let k=0;k<n;k++){let m=up[k];for(let e=0;e<4;e++){const j=near[4*k+e];if(j>=0&&up[j]-4>m)m=up[j]-4}up[k]=m}
 }
 for(let k=0;k<n;k++)up[k]+=p[3*k+2]-raw[k]
}
/** Where one piece of the shirt is now: its points and their directions. up: how far the nodes are lifted (none for the nodes themselves). */
function carried(t,P_,up){
 const {at,q,w,wu,wv,o,gx,gy,s,p,d,nq,nw}=P_,a0=3*t.a,hems=bags.filter(b=>b.s<.02&&t.hi[0]>b.c[0]-BR-40&&t.lo[0]<b.c[0]+BR+40&&t.hi[1]>b.c[1]-BR-40&&t.lo[1]<b.c[1]+BR+40),books=things.filter(b=>b.kind==='book'&&b.hi[2]<20&&b.hi[0]>t.lo[0]&&b.lo[0]<t.hi[0]&&b.hi[1]>t.lo[1]&&b.lo[1]<t.hi[1]).map(b=>[b.c,qrot(b.q,[1,0,0]),qrot(b.q,[0,1,0]),b.hi[2]])
 for(let k=0;k<P_.n;k++){
  let x=0,y=0,z=0,ux=0,uy=0,uz=0,vx=0,vy=0,vz=0
  for(let e=at[k];e<at[k+1];e++){const i=a0+3*q[e],X0=X[i],X1=X[i+1],X2=X[i+2],a=w[e],b=wu[e],c=wv[e];x+=X0*a;y+=X1*a;z+=X2*a;ux+=X0*b;uy+=X1*b;uz+=X2*b;vx+=X0*c;vy+=X1*c;vz+=X2*c}
  let nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nz=ux*vy-uy*vx,l=Math.sqrt(nx*nx+ny*ny+nz*nz);if(l<1e-4){nx=ny=0;nz=l=1}nx/=l;ny/=l;nz/=l
  let under=x>RUG.x0-4&&x<RUG.x1+4&&y>RUG.y0-4&&y<RUG.y1+4?RUG.h:0;for(const b of hems){const e=(hyp(x-b.c[0],y-b.c[1])-BR)/16;if(e>-1&&e<1)under=Math.max(under,11*Math.sqrt(1-e*e))}      // the thick hem of a bag
  for(const [c,u,v,h] of books){const e=x-c[0],f=y-c[1],g=Math.max(Math.abs(e*u[0]+f*u[1])-100,Math.abs(e*v[0]+f*v[1])-77);if(g<14)under=Math.max(under,h*(1-Math.max(0,g)/14))}      // a book lying flat
  const g=o[k];p[3*k]=x+nx*g;p[3*k+1]=y+ny*g;z+=nz*g
  if(up){const e=4*k;p[3*k+2]=Math.max(z+up[nq[e]]*nw[e]+up[nq[e+1]]*nw[e+1]+up[nq[e+2]]*nw[e+2]+up[nq[e+3]]*nw[e+3],under+1)}
  else{P_.raw[k]=z;P_.nz[k]=nz;p[3*k+2]=Math.max(z,under+3.2);d[3*k]=nx;d[3*k+1]=ny;d[3*k+2]=nz;continue}
  let dx=nx-gx[k]*ux-gy[k]*vx,dy=ny-gx[k]*uy-gy[k]*vy,dz=nz-gx[k]*uz-gy[k]*vz;l=(Math.sqrt(dx*dx+dy*dy+dz*dz)||1)*s[k];d[3*k]=dx/l;d[3*k+1]=dy/l;d[3*k+2]=dz/l
 }
}
/** The whole shirt as it lies now: per piece its points and directions. */
function teeNow(t){
 const T=t.tee,N=T.nodes;layers(t,N);for(const c of T)carried(t,c,N.up)
 for(const c of T){const {ref,rw,p,d}=c;for(let k=0,o=3*c.n;k<ref.length;k+=6,o+=3){let l=0;for(let q=0;q<3;q++){let x=0,y=0;for(let e=0;e<3;e++){const P_=T[ref[k+2*e]],i=3*ref[k+2*e+1]+q,w=rw[k/2+e];x+=P_.p[i]*w;y+=P_.d[i]*w}p[o+q]=x+y*.3;d[o+q]=y;l+=y*y}l=Math.sqrt(l)||1;for(let q=0;q<3;q++)d[o+q]/=l}}
 return T.map(c=>({p:c.p,n:c.d}))
}
const tint=(c,k)=>'#'+[1,3,5].map(j=>Math.round(clamp(parseInt(c.slice(j,j+2),16)*k,0,255)).toString(16).padStart(2,'0')).join('')
function build(t){
 if(!live){look.things.set(t,{o:[],kind:'none',key:NaN});return}
 const o=[],q=(g,c,x={})=>o.push(put(g,{color:c,shine:.05,...x}));let kind='rigid'
 if(t.kind==='sock'){kind='sock';const m=sockRings(t);SOCKI.forEach((i,k)=>q({...m,uv:SOCKUV,i},k?t.trim:t.color,{dynamic:true,mat:'knit',scale:.8}))}
 else if(t.kind==='shirt'){kind='shirt';t.tee=cutTee(t);teeNow(t).forEach((g,k)=>{const c=t.tee[k];q({...g,uv:c.uv,i:c.i},c.color,{dynamic:true,mat:c.mat})})}
 else{const sh=(l,d)=>l.map(([m,g])=>[m,P3.moved(g,move(...d))]),l=t.kind==='block'?DB.blockParts(14,t.color):t.kind==='car'?sh(DB.carParts(35,14.4,24.6,t.color,{wheel:7.6}),[0,0,-9.4]):t.kind==='ball'?DB.ballParts(15,[t.color,'#fbf6ea'])
   :t.kind==='teddy'?sh(DB.bearParts(t.color,{cell:5}),[0,1,2].map(k=>-BEAR.reduce((s,b)=>s+b[k],0)/BEAR.length)):sh(DB.bookParts({w:200,h:154,t:10,color:t.color,mark:'star',ink:'#e8c15a'}),[0,0,-5]);o.push(...DB.putParts(l))}
 look.things.set(t,{o,kind,key:NaN})
}
function forget(){for(const {o} of look.things.values())for(const x of o){const i=scene.objects.indexOf(x);if(i>=0)scene.objects.splice(i,1);if(live){const m=x.mesh;for(const b of [m.pb,m.nb,m.ub,m.ib])if(b)gl.deleteBuffer(b);gl.deleteVertexArray(m.vao)}}look.things.clear();for(const t of things)build(t)}
function drawThings_(){
 for(const [t,l] of look.things){
  const hot=t===look.hot||t===S.first?.22:0;for(const o of l.o)o.glow=hot
  const e=3*(t.a+t.n-1),key=X[3*t.a]+X[3*t.a+1]*3.1+X[3*t.a+2]*7.3+X[e]*1.7+X[e+1]*5.3+X[e+2]*9.1;if(key===l.key)continue      // it has not moved since the last picture
  l.key=key
  if(l.kind==='rigid'){const m=qmat(t.q,t.c);for(const o of l.o)o.model=m}else if(l.kind==='shirt'){const g=teeNow(t);l.o.forEach((o,k)=>refresh(o.mesh,g[k]))}else{const g=sockRings(t);for(const o of l.o)refresh(o.mesh,g)}
 }
}
// ---- the parts added to the robot: the tipping tray, its handle, the clip and its cord. None of them has been built.
function buildTools(){
 const T='#d9ddd6',DARK='#2b2f33',OR='#ff6a00',g=(a,h)=>({p:a,i:h})
 const side=(x)=>{const P_=[],w=2;for(const u of [x,x+w])P_.push(u,0,0,u,104,0,u,104,18,u,62,18,u,46,28,u,0,28);const I=[];for(const o of [0,6])I.push(o,o+1,o+2,o,o+2,o+3,o,o+3,o+4,o,o+4,o+5);for(let k=0;k<6;k++){const n=(k+1)%6;I.push(k,n,n+6,k,n+6,k+6)}return g(P_,I)}
 tray.parts.push(put(merge([box([-58,0,0],[53,104,2]),box([-58,102,2],[53,104,18]),side(51),side(-58)]),{color:T,mat:'plastic'}));tray.parts.push(put(merge([cylinder([-60,0,0],[55,0,0],2.6,10),box([53,81,5],[57,91,15])]),{color:DARK,mat:'plastic'}))
 look.gate=put(box([-56,-2,-26],[51,0,0]),{color:'#f0b48a',shine:.2});look.handle=put(merge([tube([[0,0,0],[0,0,42]],2.4,8),cylinder([-7,0,43],[7,0,43],4.6,12)]),{color:OR,mat:'plastic'})
 look.fixed=put(merge([box([-60,-55,57],[55,-51,60]),cylinder([62,-20,62],[62,-20,92],2.6,10),cylinder([62,-20,62],[62,-20,66],8,12),roundBox([94,-6,10],[104,6,20],2,2)]),{color:DARK,mat:'plastic'})
 look.clip=put(merge([roundBox([-11,-7,-5],[13,7,-1],1.5,2),roundBox([-11,-7,1],[13,7,5],1.5,2),cylinder([-7,-8,0],[-7,8,0],3.4,14),...[2,5,8].map(x=>box([x,-7.4,-5.6],[x+1.4,7.4,-4.8])),...[2,5,8].map(x=>box([x,-7.4,4.8],[x+1.4,7.4,5.6]))]),{color:OR,mat:'plastic'})
 look.cord=put(tube(Array.from({length:13},(_,k)=>[k*10,0,0]),1.6,6),{color:'#e9e4d6',dynamic:true,mat:'cotton'})
}
function drawTools(){
 const b=P3.robotBase(),m=mul(mul(b,move(...HINGE)),turnX(tray.tip));for(const o of tray.parts)o.model=m
 look.gate.model=mul(mul(b,move(HINGE[0],HINGE[1]+26*Math.sin(tray.tip*D)*-1,HINGE[2]+28*Math.cos(tray.tip*D))),turnX(tray.tip*.12));look.fixed.model=b
 const a=at(turnX(tray.tip),[HAND.x,HAND.u,HAND.w]);look.handle.model=mul(mul(b,move(a[0],a[1]+HINGE[1],a[2]+HINGE[2])),turnX(-tray.beta))
 const f=mul(b,frames(1,sim.q[1])[2]);let c,cm
 if(clip.state==='claw'){cm=mul(f,move(...CLIPG));c=at(cm,[0,0,0])}
 else if(clip.state==='on'){c=[0,1,2].map(k=>X[3*cord.i+k]);const h=at(b,HOOK),u=P3.norm(P3.sub(c,h));if(cord.t.kind!=='shirt')c=P3.add(c,P3.mulS(u,-R[cord.i]));const s=P3.norm(P3.cross([0,0,1],u)),w=P3.cross(u,s);cm=[...u,0,...s,0,...w,0,...c,1]}
 else{cm=mul(b,mul(move(...PEG),lift(-90)));c=at(cm,[0,0,0])}
 look.clip.model=cm
 const h=at(b,HOOK),d=hyp(c[0]-h[0],c[1]-h[1],c[2]-h[2]),slack=Math.max(0,CORD-d),gd=bot.ground(c[0],c[1])+2,pts=[]
 for(let k=0;k<=12;k++){const u=k/12,p=mix(h,c,u),e=Math.sin(Math.PI*u);if(clip.state==='park'){const o=toWorld([0,0,sim.pose[2]],[e*26,-e*10]);p[0]+=o[0];p[1]+=o[1];p[2]-=e*18}else p[2]-=e*Math.sqrt(slack*d)*.55;p[2]=Math.max(p[2],gd);pts.push(p)}
 refresh(look.cord.mesh,tube(pts,1.6,6))
}

// ---- the page
const VIEWS={Room:{az:-77,el:28,dist:4550,at:[70,-90,300]},'Under the bed':{az:-82,el:7,dist:2500,at:[-420,250,130]},'The two bags':{az:-140,el:34,dist:2700,at:[980,0,60]},'Close up':{az:-60,el:24,dist:900,at:[0,0,60]},'From above':{az:-90,el:86,dist:5200,at:[20,-50,0]}}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
const wakeUp=()=>{if(app.paused){app.paused=false;marks()}}
function follow_(d=1500){cam.follow=true;cam.auto=true;view.dist=Math.min(view.dist,d);view.el=Math.min(view.el,30);marks()}
const closed=()=>bags.some(b=>b.s>.02)
/** A thing was clicked: fetch it, now or next. */
function chosen(t){
 const w=where(t)
 if(closed()){say('The bags are tied up. Press Make a mess again.');return}
 if(t.hard){say(Cap(name(t))+' stays: '+t.hard+'.');return}
 if(w==='home'){say(Cap(name(t))+' is already on the '+bagOf(t).name+'.');return}
 if(w==='high'){say(Cap(name(t))+' is too high up for this robot.');return}
 if(w!=='floor'&&w!=='wrong'){say(Cap(name(t))+' is already on its way.');return}
 t.fails=0;t.why='';wakeUp()
 if(S.busy){S.first=t;say('Next: '+name(t)+'.')}else P3.run(()=>job(t))
}
function meet(r){                                          // the thing under the mouse
 let best=null
 for(const t of things){if(t.lock)continue;for(let i=t.a;i<t.a+t.n;i++){const d=[X[3*i]-r.from[0],X[3*i+1]-r.from[1],X[3*i+2]-r.from[2]],u=d[0]*r.dir[0]+d[1]*r.dir[1]+d[2]*r.dir[2],e=hyp(d[0]-u*r.dir[0],d[1]-u*r.dir[1],d[2]-u*r.dir[2]);if(e<R[i]+Math.max(5,u*.004)&&(!best||u<best.u))best={t,i,u}}}
 return best
}
const onPlane=(r,z)=>{const u=(z-r.from[2])/(r.dir[2]||-1e-9);return u>0&&u<12000?[clamp(r.from[0]+r.dir[0]*u,ROOM.x0+40,ROOM.x1-40),clamp(r.from[1]+r.dir[1]*u,ROOM.y0+40,ROOM.y1-40),z]:null}
let press=null
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const v=VIEWS[n];if(n==='Close up'){cam.follow=true;cam.auto=true;view.dist=760;view.el=22}else{Object.assign(view,v,{at:v.at.slice()});cam.follow=false}marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow)follow_();marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(closed()){say('The bags are tied up. Press Make a mess again for a new evening.');return}if(S.busy){say('It is already at work.');return}wakeUp();P3.run(()=>job())}
 $('#stop').onclick=()=>{if(S.what==='Pulling the cords')return;wakeUp();P3.run(halt)}
 $('#mess').onclick=()=>{mess();phase(-1);marks();say('A new mess: '+things.length+' things. Press Tidy the floor, or click a thing to have it fetched first.')}
 $('#cords').onclick=()=>{if(closed()){say('They are already tied up.');return}if(S.busy||clip.state==='on'||bags.some(b=>hyp(sim.pose[0]-b.c[0],sim.pose[1]-b.c[1])<BR+140)){say('Wait until the robot is done and off the bags, or press Stop first.');return}if(!things.some(t=>where(t)==='home')){say('There is nothing in the bags yet.');return}wakeUp();cam.follow=false;Object.assign(view,VIEWS['The two bags'],{at:VIEWS['The two bags'].at.slice()});marks();P3.run(shut)}
 app.onGrab=r=>{const m=closed()?null:meet(r);press=m&&{...m,z:Math.min(130,X[3*m.i+2]),r0:onPlane(r,X[3*m.i+2]),moved:false};return !!m}
 app.onDrag=r=>{if(!press)return;const p=onPlane(r,press.z);if(!p||!press.r0)return;if(!press.moved&&hyp(p[0]-press.r0[0],p[1]-press.r0[1])<14)return;press.moved=true;if(press.t.lock)return;wakeUp();wake(press.t);stir(press.t.lo,press.t.hi);hand.t=press.t;hand.i=press.i;hand.at=[p[0],p[1],70]}
 app.onDrop=()=>{if(!press)return;const t=press.t;if(press.moved){hand.t=null;t.fails=0;t.why='';t.quiet=0}else chosen(t);press=null}
 app.onHover=r=>{const m=closed()?null:meet(r);look.hot=m&&m.t;stage.style.cursor=m?'pointer':''}
 let down=null;stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY]});stage.addEventListener('pointermove',e=>{if(down&&!press&&hyp(e.clientX-down[0],e.clientY-down[1])>6)cam.auto=false});addEventListener('pointerup',()=>{down=null})
 const kinds={sock:'Sock',shirt:'T-shirt: too big to lift',block:'Block, 28 mm',car:'Toy car',ball:'Bouncy ball, 30 mm',teddy:'Teddy bear: too heavy to lift',book:'Flat book: left for you'}
 scene.labels=[{p:[bags[0].c[0],bags[0].c[1]-BR,HEM],text:'Laundry bag, lying open: its edge is 9 mm high',dx:-60,dy:60},{p:[bags[1].c[0],bags[1].c[1]-BR,HEM],text:'Toy bag, the same',dx:-40,dy:46},{p:[TALL.x,TALL.y,TALL.h],text:'Ordinary hamper: rim at 55 cm, the claw reaches 10',dx:-200,dy:-52},
  {p:()=>at(P3.robotBase(),[0,-10,80]),text:'Tipping tray',dx:-120,dy:-60},{p:()=>at(P3.robotBase(),PEG),text:'Clip on a cord',dx:40,dy:-86},{p:[RUG.x0,RUG.y0+200,RUG.h],text:'Rug, 7 mm',dx:-90,dy:30},{p:[BED.x1-30,BED.y0,150],text:'24 cm under the bed',dx:20,dy:40}]
 for(const k in kinds)scene.labels.push({text:kinds[k],p:()=>{const t=things.find(t=>t.kind===k&&!t.lock&&where(t)==='floor');return t&&!closed()?t.c:null},dy:-34})
 app.speed=2;marks();phase(-1);say('Press Tidy the floor, or click a thing to have it fetched first. You can drag the things about too.')
}
app.frame=dt=>{
 drawThings_();drawTools();drawBags()
 const b=sim.pose,under=b[1]>120&&b[0]<BED.x1+80&&b[0]>BED.x0-80;cam.cut=under&&(cam.follow||view.el>20)&&view.el>9
 if(cam.follow){
  const k=1-Math.exp(-dt/.4);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(60-view.at[2])*k]
  if(cam.auto)view.az+=wrap(clamp(-90+(b[0]-50)*.03,-130,-50)-view.az)*(1-Math.exp(-dt/1.5))
 }
 if(performance.now()-cam.shown>150){cam.shown=performance.now()
  const left=leftOver().length,pull=cord.on
  P3.stats([['Things left',left+' of '+things.length],['Trips',S.trips+(S.tows?' + '+S.tows+' pulled':'')],['Carried now',load().length+(S.holding?1:0)],['Time',clock(S.time)],['Walked',(S.walked/1000).toFixed(1)+' m'],pull?['Pull on the cord',cord.T.toFixed(1)+' N of 4']:S.peak?['Hardest pull',S.peak.toFixed(1)+' N of 4']:['Missed grips',S.misses+' of '+S.grips],['Now',S.what]])}
}
app.overlay=fg=>{                                          // the trip it has planned, as a dotted line on the floor
 if(!S.route||!S.busy)return
 const left=S.route.filter(p=>!p.lock),pts=[[sim.pose[0],sim.pose[1]],...left.map(p=>p.c&&p.kind?p.c:p)].map(p=>P3.project([p[0],p[1],8])).filter(Boolean);if(pts.length<2)return
 for(const [c,w] of [['#ffffffb0',5],['#1d6b4a',2.5]]){fg.strokeStyle=c;fg.lineWidth=w;fg.setLineDash([2,8]);fg.lineCap='round';fg.beginPath();pts.forEach((p,k)=>k?fg.lineTo(p[0],p[1]):fg.moveTo(p[0],p[1]));fg.stroke()}
 fg.setLineDash([]);left.forEach((p,k)=>{if(!p.kind)return;const s=P3.project([p.c[0],p.c[1],p.c[2]+30]);if(!s)return;fg.fillStyle='#1d6b4a';fg.beginPath();fg.arc(s[0],s[1]-10,9,0,7);fg.fill();fg.fillStyle='#fff';fg.font='600 12px system-ui';fg.textAlign='center';fg.textBaseline='middle';fg.fillText(k+1,s[0],s[1]-9.5);fg.textAlign='start'})
}
if(live)room();buildBags();buildTools();newLooks.push(forget)
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:9000})
if(live){mess();page();P3.start()}
return {S,things,bags,solids,mess,job,halt,shut,report,audit,where,load,tray,clip,cord,X,V,covered,standFor,profile,drops,flood,stands,trips,plan_,physics_,parts}
})()
