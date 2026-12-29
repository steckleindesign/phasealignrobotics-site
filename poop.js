'use strict'
// Picking up after the dog: the yard, the piles, the search with a low camera, the pan it pulls, the rake and the routine. Loaded after play3d.js.
// x east, y north, z up, mm, grams where a name ends in g. The robot tows a low pan with a paper bag in it, passes each pile on its left, lets go of the pan,
// turns round and draws the pieces into it with a small rake. Every piece is a short row of balls that rolls, drags, breaks and leaves a little behind.
const POOP=(()=>{
const {box,roundBox,tube,cylinder,cushion,ring,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl&&typeof process==='undefined'
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{}
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const span=(a,b)=>a+(b-a)*rnd(),pickOne=a=>a[Math.floor(rnd()*a.length)],hyp=Math.hypot,far=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]),cs=a=>[Math.cos(a*D),Math.sin(a*D)]
function drop(list){for(const o of list){const k=scene.objects.indexOf(o);if(k>=0)scene.objects.splice(k,1);if(live&&o.mesh){gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}}list.length=0}

// ---- the yard
const X=2300,Y=1600,PATH=-2380                             // the lawn is 4.6 x 3.2 m; paving south of it down to PATH
const yard={seed:1,wave:[],tall:[],tree:[1500,760],treeR:100,toys:[],leaves:[],n:0}
function land(x,y){let z=0;for(const [a,b,c,h] of yard.wave)z+=h*Math.sin(x*a+y*b+c);const k=clamp((y+Y)/260,0,1);return y<=-Y?-4:z*k*k*(3-2*k)-4*(1-k)*(1-k)}
bot.ground=land
/** How long the grass is here, mm. */
function grassAt(x,y){
 if(y<-Y||y>Y||Math.abs(x)>X)return 0
 let g=37+4*Math.sin(x*.0061+yard.n)+3*Math.sin(y*.0083+x*.002+yard.n*2);for(const [a,b,r,h] of yard.tall){const d=hyp(x-a,y-b)/r;if(d<1)g+=h*(1-d*d)}
 const e=Math.min(X-Math.abs(x),Y-y);if(e<110)g+=26*(1-e/110);const t=far([x,y],yard.tree)-yard.treeR;if(t<90)g+=24*(1-t/90)
 return g
}
/** How much of the ground the fallen leaves cover here, 0 to 1. */
const leafAt=(x,y)=>{const d=far([x,y],yard.tree);return d>900?.02:.42*Math.exp(-((d/520)**2))+.02}

// ---- the piles. A piece is a row of balls that keep their distances; firmness decides how it holds together.
const KINDS={
 fresh:{name:'soft',soft:[.6,1],rho:1.05,mass:[105,185],n:[3,5],r:[12.5,15.5],hold:[90,260],crumb:0,col:'#6b4528'},
 firm:{name:'normal',soft:[.05,.14],rho:1.0,mass:[80,165],n:[4,6],r:[11.5,14.5],hold:[500,1500],crumb:.15,col:'#7a5232'},
 dry:{name:'dry',soft:[0,0],rho:.62,mass:[38,80],n:[4,7],r:[11,13.5],hold:[60,420],crumb:1,col:'#a08a68'},
 trodden:{name:'trodden on',soft:[.12,.3],rho:.85,mass:[60,120],n:[5,7],r:[9,12],hold:[60,300],crumb:.5,col:'#7d5b3c'},
 clod:{name:'a clod of earth',soft:[0,0],rho:1.3,mass:[60,120],n:[1,3],r:[14,20],hold:[200,600],crumb:.7,col:'#5a4a3a'}
}
const piles=[],decoys=[],balls=[]
let nextId=1
const ball=(p,x,y,z,r,m,piece)=>{const b={p,x,y,z,ox:x,oy:y,oz:z,r,m,piece,at:'lawn',on:true,slip:0,leaf:false};balls.push(b);p.balls.push(b);return b}
function addPile(kind,x,y,o={}){
 const K=KINDS[kind],p={id:nextId++,kind,c:[x,y],r:50,balls:[],links:[],soft:span(...K.soft),mass:span(...K.mass),smear:[],smearG:0,cover:0,ev:0,ev2:0,need:span(.6,1.4),state:'hidden',odd:false,steps:0,pan:false,dirty:true,top:40,looks:0,...o},n=Math.round(span(...K.n)),loose=kind==='trodden'?62:kind==='dry'?30:20
 p.col=o.col||K.col
 for(let k=0;k<n;k++){
  const r=span(...K.r),m=kind==='trodden'?(rnd()<.5?1:2):kind==='clod'?(rnd()<.5?1:2):Math.round(span(3,4.6)),a=span(0,6.28),bend=span(-.45,.45),q=span(0,6.28),d=loose*Math.sqrt(rnd());let u=x+Math.cos(q)*d,v=y+Math.sin(q)*d,w=a,last=null
  u-=Math.cos(a)*r*1.15*(m-1)/2;v-=Math.sin(a)*r*1.15*(m-1)/2
  for(let j=0;j<m;j++){const e=(j===0||j===m-1)&&m>2?.84:1,b=ball(p,u,v,land(x,y)+20+k*24,r*e,1,k);if(last)p.links.push({a:last,b,l:hyp(b.x-last.x,b.y-last.y),hold:span(...K.hold)*(rnd()<.1?.3:1),work:0});if(j>1)p.links.push({a:p.balls[p.balls.length-3],b,l:0,stiff:kind==='fresh'?.12:.5,far:true,of:[p.links.length-1,p.links.length-2]});last=b;w+=bend;u+=Math.cos(w)*r*1.15;v+=Math.sin(w)*r*1.15}
 }
 for(const l of p.links)if(l.far)l.l=hyp(l.a.x-l.b.x,l.a.y-l.b.y)
 const vol=p.balls.reduce((s,b)=>s+b.r**3,0);for(const b of p.balls)b.m=p.mass*b.r**3/vol
 if(kind==='trodden'||kind==='dry')for(let k=0;k<(kind==='dry'?5:12);k++)crumble(p,x+span(-75,75),y+span(-75,75),span(.08,.9))
 if(kind==='trodden')for(const b of p.balls)b.flat=.62
 p.mass=p.balls.reduce((s,b)=>s+b.m,0);piles.push(p);return p
}
function crumble(p,x,y,g){const r=Math.cbrt(3*g*1000/(4*Math.PI*KINDS[p.kind].rho)),b=ball(p,x,y,land(x,y)+r+6,r,g,-1);b.crumb=true;return b}
function coverPile(p){p.cover=span(.35,.62);const n=6+Math.floor(rnd()*4);for(let k=0;k<n;k++){const b=ball(p,p.c[0]+span(-48,48),p.c[1]+span(-48,48),land(...p.c)+110+k*9,5,.4,-2);b.leaf=true;b.turn=span(0,6.28);b.tone=k%3}}
const lying=p=>p.balls.filter(b=>b.at==='lawn'&&!b.leaf)
function measure(p){const L_=lying(p).filter(b=>!b.crumb);if(!L_.length)return;p.c=[0,1].map(k=>L_.reduce((s,b)=>s+(k?b.y:b.x)*b.m,0)/L_.reduce((s,b)=>s+b.m,0));p.r=Math.max(32,...L_.map(b=>hyp(b.x-p.c[0],b.y-p.c[1])+b.r));p.top=Math.max(...L_.map(b=>b.z+b.r-land(b.x,b.y)))}

// ---- the pan. Its own frame: x towards the robot that pulls it, y to its left, where its one open side is. Walls on the other three.
const PAN={x0:-100,x1:100,y0:-92,y1:122,lip:28,floor:10,wall:44,own:310,bar:210},GRAV=9810
const pans=[0,1].map(k=>({k,c:[0,0],a:0,z:0,g:0,shut:0,cord:0,full:false,used:false,rake:null,balls:[]}))
const SLOTS=[[-1500,-1960,0],[-240,-1960,0]]
const inPan=(P,x,y)=>{const c=cs(P.a),u=x-P.c[0],v=y-P.c[1];return [c[0]*u+c[1]*v,-c[1]*u+c[0]*v]},ofPan=(P,u,v)=>{const c=cs(P.a);return [P.c[0]+c[0]*u-c[1]*v,P.c[1]+c[1]*u+c[0]*v]}
const panFloor=v=>v>PAN.y1-PAN.lip?PAN.floor*clamp((PAN.y1-v)/PAN.lip,0,1):PAN.floor
const overPan=(P,u,v,e=0)=>u>PAN.x0-e&&u<PAN.x1+e&&v>PAN.y0-e&&v<PAN.y1+e
/** The height of what a thing rests on here: the ground, or the floor of the pan. */
function surface(x,y){const P=tow.pan,q=inPan(P,x,y);return overPan(P,...q)?P.z+panFloor(q[1]):land(x,y)}
const tow={pan:pans[0],on:false,force:0,peak:0,slide:.4,run:0}
const rake={at:'pan',W:null,blend:0,from:null,z:0,h:null,u:[1,0],n:[0,1],load:0}

// ---- how the pieces move: 240 steps a second, only where the rake is at work
const BL=57,TINE=45                                        // half the length of the rake's head, and how long its tines are
function ballsStep(set_,dt,blade){
 const P=tow.pan,dd=GRAV*dt*dt;let force=0
 for(const b of set_){
  const vx=b.x-b.ox,vy=b.y-b.oy,vz=b.z-b.oz;b.ox=b.x;b.oy=b.y;b.oz=b.z
  const k=b.leaf?.86:.985;b.x+=vx*k;b.y+=vy*k;b.z+=Math.max(-3,vz*k)-dd*(b.leaf?.25:1)
 }
 for(let it=0;it<3;it++){
  for(const p of active)for(const l of p.links){
   if(l.gone)continue;if(l.far&&l.of.some(k=>p.links[k]&&p.links[k].gone)){l.gone=true;continue}
   const a=l.a,b=l.b;if(!a.on||!b.on)continue
   const x=b.x-a.x,y=b.y-a.y,z=b.z-a.z,d=hyp(x,y,z)||1,e=(d-l.l)/d*.5*(l.stiff||1);a.x+=x*e;a.y+=y*e;a.z+=z*e;b.x-=x*e;b.y-=y*e;b.z-=z*e
   if(it===0&&!l.far&&blade){l.work+=Math.abs(d-l.l)*4+(a.hit||b.hit?.9:0);if(l.work>l.hold){l.gone=true;p.dirty=true;const K=KINDS[p.kind];if(rnd()<K.crumb)for(let k=0;k<1+rnd()*3;k++){const g=Math.min(span(.06,.8),a.m*.2);a.m-=g;const c=crumble(p,(a.x+b.x)/2+span(-6,6),(a.y+b.y)/2+span(-6,6),g);c.z=c.oz=(a.z+b.z)/2;set_.push(c)}}}
  }
  for(let i=0;i<set_.length;i++){const a=set_[i];for(let j=i+1;j<set_.length;j++){
   const b=set_[j],x=b.x-a.x,R=a.r+b.r;if(x>R||x<-R)continue;const y=b.y-a.y;if(y>R||y<-R)continue;const z=b.z-a.z,q=x*x+y*y+z*z;if(q>=R*R||(a.p===b.p&&a.piece===b.piece&&a.piece>=0&&!a.leaf&&q>R*R*.2))continue
   const d=Math.sqrt(q)||1,e=(R-d)/d*.5,wa=b.m/(a.m+b.m)*2,wb=2-wa,c=e*(a.leaf||b.leaf?.4:.9);a.x-=x*c*wa;a.y-=y*c*wa;a.z-=z*c*wa;b.x+=x*c*wb;b.y+=y*c*wb;b.z+=z*c*wb
  }}
  for(const b of set_){
   if(blade){                                              // the rake's head: a comb across, with a short tooth forward at each end so that nothing slides off
    const x=b.x-blade.c[0],y=b.y-blade.c[1],u=x*blade.u[0]+y*blade.u[1],n=x*blade.n[0]+y*blade.n[1],T=3+b.r
    if(b.z-b.r<blade.z+TINE&&b.z+b.r>blade.z+1.5&&Math.abs(u)<BL+b.r*.5&&!(b.slipped===blade.no)){
     if(n>-T&&n<T){
      if(b.r<4.6&&b.seen!==blade.no){b.seen=blade.no;if(rnd()<.55){b.slipped=blade.no;continue}}
      const s=(n>-b.r*.6?T:-T)-n;b.x+=blade.n[0]*s;b.y+=blade.n[1]*s;b.hit=8;if(it===0)force+=b.m*Math.abs(s)/(dt*dt)*1e-6
     }
     if(n>0&&n<20&&Math.abs(u)>BL-b.r&&Math.abs(u)<BL+b.r*.5){const s=Math.sign(u)*(BL-b.r)-u;b.x+=blade.u[0]*s;b.y+=blade.u[1]*s}
    }
   }
   const q=inPan(P,b.x,b.y),inn=overPan(P,...q);let g=land(b.x,b.y)+(b.crumb?1:5),w=0
   if(inn&&b.z>P.z-4){
    g=P.z+panFloor(q[1]);const top=P.z+PAN.wall;let u=q[0],v=q[1]
    if(b.z<top){if(u>PAN.x1-b.r)u=PAN.x1-b.r;if(u<PAN.x0+b.r)u=PAN.x0+b.r;if(v<PAN.y0+b.r)v=PAN.y0+b.r}
    if(u!==q[0]||v!==q[1]){const o=ofPan(P,u,v);b.x=o[0];b.y=o[1]};w=1
   }
   const pen=g+b.r*(b.flat||1)-b.z
   if(pen>0){
    b.z+=pen;const mx=b.x-b.ox,my=b.y-b.oy,m=hyp(mx,my),mu=(w?.55:b.leaf?.5:1.15)*(it===0?1:.5),stop=Math.min(m,mu*Math.max(pen,dd*.5));if(m>0){b.x-=mx/m*stop;b.y-=my/m*stop}
    if(!w&&it===2&&!b.leaf&&!b.crumb&&b.p.soft>0&&blade){b.slip+=m;if(b.slip>7){const s=Math.min(b.m*.5,b.p.soft*.00088*b.m*b.slip);b.slip=0;b.m-=s;smear(b.p,b.x,b.y,s)}}
   }else if(!w&&b.z-b.r<land(b.x,b.y)+grassAt(b.x,b.y)*.6&&!b.leaf){const mx=b.x-b.ox,my=b.y-b.oy,m=hyp(mx,my);if(m>0){const s=Math.min(m,dd*.8);b.x-=mx/m*s;b.y-=my/m*s}}      // held by the grass round it
  }
 }
 for(const b of set_)if(b.hit)b.hit--
 return force
}
function smear(p,x,y,g){p.smearG+=g;const s=p.smear.find(s=>hyp(s.x-x,s.y-y)<9);if(s)s.g+=g;else p.smear.push({x,y,g,t:rnd()});stain.dirty=true}
const active=new Set(),moving=[]
function wake(list){moving.length=0;for(const b of list){b.ox=b.x;b.oy=b.y;b.oz=b.z;moving.push(b)}}
function settlePile(p,n=220){active.clear();active.add(p);wake(p.balls);for(let k=0;k<n;k++)ballsStep(moving,TICK,null);p.dirty=true;measure(p);active.clear();moving.length=0}
/** What lies in the pan rides along with it. */
function boardPan(P){P.balls=[];for(const b of balls){if(b.at==='lawn'){const q=inPan(P,b.x,b.y);if(overPan(P,...q)&&b.z>P.z+panFloor(q[1])*.3)b.at='pan'+P.k}if(b.at==='pan'+P.k){const q=inPan(P,b.x,b.y);b.l=[q[0],q[1],b.z-P.z];P.balls.push(b)}}P.g=P.balls.reduce((s,b)=>s+b.m,0)}
function carry(P){for(const b of P.balls){const q=ofPan(P,b.l[0],b.l[1]);b.x=q[0];b.y=q[1];b.z=P.z+b.l[2];b.p.dirty=true}}

// ---- what the camera sees: low over the grass, so blades in between hide what lies further off
const FOV=45,RANGE=760,CAMX=88,CELL=100,NX=Math.ceil(2*X/CELL),NY=Math.ceil(2*Y/CELL),seen=new Float32Array(NX*NY)
const eyeNow=()=>toWorld(bodyPose(),[CAMX,0]),eyeZ=()=>sim.h+46
/** The share of a thing of height t at distance d that gets through grass of height g, and how big it looks. */
function sight(d,t,g,cover){const low=t*.7,z=eyeZ(),s=g>low?(g-low)*d/Math.max(20,z-low):0;return Math.exp(-s/70)*(1-cover)*Math.min(1,(260/d)**2)}
let version=0
function lookNow(dt){
 const e=eyeNow(),a=sim.pose[2]
 for(let j=0;j<NY;j++)for(let i=0;i<NX;i++){const x=-X+(i+.5)*CELL,y=-Y+(j+.5)*CELL,d=hyp(x-e[0],y-e[1]);if(d>RANGE||d<40||Math.abs(wrap(Math.atan2(y-e[1],x-e[0])/D-a))>FOV)continue;const q=sight(d,36,grassAt(x,y),leafAt(x,y)*.8);seen[j*NX+i]=Math.min(9,seen[j*NX+i]+q*6*dt)}
 for(const t of [...piles,...decoys]){
  if(t.state==='done'||t.state==='no'||t.pan)continue
  const d=far(t.c,e);if(d>RANGE||d<30||Math.abs(wrap(Math.atan2(t.c[1]-e[1],t.c[0]-e[0])/D-a))>FOV)continue
  const q=sight(d,t.top,grassAt(...t.c),t.cover)*6*dt*(t.big||1)
  if(t.state==='hidden'){t.ev+=q;if(t.ev>t.need){t.state='maybe';version++;news=t;state.maybes++}}
  else if(t.state==='maybe'&&d<430){t.ev2+=q;if(t.ev2>1.1)verdict(t)}
 }
}
let news=null
/** From close up: is it one, or not? It can be wrong both ways, now and then. */
function verdict(t){
 const real=t.kind!=='clod'&&!t.decoy,yes=real?!(t.kind==='dry'&&rnd()<.05):t.kind==='clod'&&rnd()<.25
 t.state=yes?'pile':'no';version++
 if(yes){state.found++;t.guess=t.mass*span(.85,1.2)}else{state.false++;if(real)t.fooled=true;said((t.decoy?t.decoy[0].toUpperCase()+t.decoy.slice(1):'Dry earth')+', not a pile. It leaves it there.',2.2)}
}

// ---- finding a way with something in tow. The peg at its tail follows the curve, the pan follows the peg.
const PEG=-150,TAU=2*Math.PI,m2=a=>((a%TAU)+TAU)%TAU
function curves(a,b,R){                                    // the six shortest ways of a thing that can only turn so tightly (Dubins)
 const dx=(b[0]-a[0])/R,dy=(b[1]-a[1])/R,d=hyp(dx,dy),th=Math.atan2(dy,dx),al=m2(a[2]-th),be=m2(b[2]-th),sa=Math.sin(al),sb=Math.sin(be),ca=Math.cos(al),cb=Math.cos(be),cc=Math.cos(al-be),out=[]
 const push=(w,t,p,q)=>{if([t,p,q].every(Number.isFinite))out.push({w,s:[t,p,q],len:(t+p+q)*R})}
 {const q=2+d*d-2*cc+2*d*(sa-sb),t=Math.atan2(cb-ca,d+sa-sb);if(q>=0)push('LSL',m2(t-al),Math.sqrt(q),m2(be-t))}
 {const q=2+d*d-2*cc+2*d*(sb-sa),t=Math.atan2(ca-cb,d-sa+sb);if(q>=0)push('RSR',m2(al-t),Math.sqrt(q),m2(t-be))}
 {const q=-2+d*d+2*cc+2*d*(sa+sb);if(q>=0){const p=Math.sqrt(q),t=Math.atan2(-ca-cb,d+sa+sb)-Math.atan2(-2,p);push('LSR',m2(t-al),p,m2(t-be))}}
 {const q=-2+d*d+2*cc-2*d*(sa+sb);if(q>=0){const p=Math.sqrt(q),t=Math.atan2(ca+cb,d-sa-sb)-Math.atan2(2,p);push('RSL',m2(al-t),p,m2(be-t))}}
 {const q=(6-d*d+2*cc+2*d*(sa-sb))/8;if(Math.abs(q)<=1){const p=m2(TAU-Math.acos(q)),t=m2(al-Math.atan2(ca-cb,d-sa+sb)+p/2);push('RLR',t,p,m2(al-be-t+p))}}
 {const q=(6-d*d+2*cc+2*d*(sb-sa))/8;if(Math.abs(q)<=1){const p=m2(TAU-Math.acos(q)),t=m2(-al-Math.atan2(ca-cb,d+sa-sb)+p/2);push('LRL',t,p,m2(be-al-t+p))}}
 return out.sort((p,q)=>p.len-q.len)
}
const STEP=20
function trace(a,c,R,tail){
 const out=[[a[0],a[1],a[2],0]];let [x,y,h]=a
 const go=(k,len)=>{const n=Math.max(1,Math.round(len/STEP)),ds=len/n;for(let i=0;i<n;i++){const m=h+k*ds/2;x+=Math.cos(m)*ds;y+=Math.sin(m)*ds;h+=k*ds;out.push([x,y,h,k])}}
 for(let i=0;i<3;i++){const L_=c.s[i]*R;if(L_>1)go(c.w[i]==='S'?0:(c.w[i]==='L'?1:-1)/R,L_)};if(tail>0)go(0,tail);return out
}
const fixed=[]
/** Round things to keep off: the tree, toys, the bin, and every pile it knows of. */
function obstacles(but){
 const o=fixed.map(f=>f);for(const p of piles)if(p!==but&&(p.state==='maybe'||p.state==='pile'||p.state==='no'||p.state==='left'))o.push([p.c[0],p.c[1],p.r+6]);else if(p!==but&&p.state==='done')o.push([p.c0[0],p.c0[1],Math.max(30,p.r*.7)])
 for(const p of pans)if(p!==tow.pan||!tow.on)if(p!==tow.pan)o.push([p.c[0]+30,p.c[1],170])
 return o
}
const rectGap=(c,a,x0,x1,y0,y1,o)=>{const u=o[0]-c[0],v=o[1]-c[1],k=[Math.cos(a),Math.sin(a)],p=k[0]*u+k[1]*v,q=-k[1]*u+k[0]*v;return hyp(Math.max(x0-p,0,p-x1),Math.max(y0-q,0,q-y1))-o[2]}
const within=(c,a,x0,x1,y0,y1)=>{for(const p of [x0,x1])for(const q of [y0,y1]){const x=c[0]+Math.cos(a)*p-Math.sin(a)*q,y=c[1]+Math.sin(a)*p+Math.cos(a)*q;if(Math.abs(x)>X+20||y>Y+10||y<PATH+20)return false}return true}
/** Walks the curve in advance, robot and pan. False where something is in the way or the pan would swing into its feet. */
function clearRun(path,from,O,but){
 let c=tow.pan.c.slice(),p0=path[Math.floor(from)]
 for(let k=Math.floor(from);k<path.length;k++){
  const q=path[k],h=q[2],d=[q[0]-c[0],q[1]-c[1]],l=hyp(...d)||1;c=[q[0]-d[0]/l*PAN.bar,q[1]-d[1]/l*PAN.bar];const pa=Math.atan2(d[1],d[0])
  if(Math.abs(wrap((pa-h)/D))>46&&hyp(q[0]-p0[0],q[1]-p0[1])>60)return null
  if(k%3)continue
  const r=[q[0]-Math.cos(h)*PEG,q[1]-Math.sin(h)*PEG];if(!within(r,h,-128,150,-118,118)||!within(c,pa,PAN.x0,PAN.x1,PAN.y0,PAN.y1))return null
  for(const o of O){if(Math.abs(o[0]-r[0])<700&&Math.abs(o[1]-r[1])<700&&(rectGap(r,h,-150,160,-124,124,o)<4||rectGap(c,pa,PAN.x0-4,PAN.x1,PAN.y0-4,PAN.y1+4,o)<4))return null}
 }
 const q=path[path.length-1];return {c,a:Math.atan2(q[1]-c[1],q[0]-c[0])}
}
const pegNow=()=>{const p=toWorld(sim.pose,[PEG,0]);return [p[0],p[1],sim.pose[2]*D]}
/** The shortest clear way to a pose of the peg [x, y, radians], ending with `tail` mm straight. */
function towWay(to,tail,but,limit_=1e9,skew=180){
 const a=pegNow(),s=[to[0]-Math.cos(to[2])*tail,to[1]-Math.sin(to[2])*tail,to[2]],O=obstacles(but);let best=null
 for(const R of [400,335])for(const c of curves(a,s,R)){const len=c.len+tail+(R<400?60:0);if(len>limit_||(best&&len>=best.len))break;const path=trace(a,c,R,tail),e=clearRun(path,0,O,but);if(e&&Math.abs(wrap((e.a-to[2])/D))<skew){best={path,len,end:e};break}}
 return best
}
function* follow(way,top,news_){
 const path=way.path;let s=0,v0=version,n=0,v=20
 while(s<path.length-1.01){
  if(news_&&news&&news.state==='maybe'){const ok=news;sim.order=[0,0,0];return 'news'}
  if(version!==v0&&++n%12===0){v0=version;if(!clearRun(path,s,obstacles(way.but),way.but)){sim.order=[0,0,0];while(!P3.still())yield;return 'blocked'}}
  const i=Math.floor(s),f=s-i,p=path[i],q=path[Math.min(i+1,path.length-1)],x=p[0]+(q[0]-p[0])*f,y=p[1]+(q[1]-p[1])*f,h=p[2]+(q[2]-p[2])*f,k=q[3],left=(path.length-1-s)*STEP
  v=Math.min(top,v+60*TICK,left*1.8+14);const goal=[x-Math.cos(h)*PEG,y-Math.sin(h)*PEG],e=toBody(sim.pose,goal),da=wrap(h/D-sim.pose[2]),lag=hyp(...e),t=wrap(h/D-sim.pose[2])*D,w=k*v
  const vx=v,vy=-w*PEG,o=[Math.cos(t)*vx-Math.sin(t)*vy+e[0]*2.4,Math.sin(t)*vx+Math.cos(t)*vy+e[1]*2.4,w/D+da*2.4];sim.order=P3.rein([clamp(o[0],-110,110),clamp(o[1],-70,70),clamp(o[2],-30,30)])
  s+=v*TICK/STEP*clamp(1.25-lag/45,0,1);yield
 }
 sim.order=[0,0,0];while(!P3.still())yield;return 'ok'
}
/** Short walks without the pan. */
function* walkTo(to,top=80,close=5,angle=3){
 for(let n=0;n<240*50;n++){const e=toBody(sim.pose,to),d=hyp(...e),da=wrap(to[2]-sim.pose[2]);if(d<close&&Math.abs(da)<angle)break;const v=Math.min(top,d*2.6+5)/(d||1);sim.order=P3.rein([e[0]*v,e[1]*v,clamp(da*2.4,-44,44)]);yield}
 sim.order=[0,0,0];while(!P3.still())yield
}
const panPose=(u,v,turn=0)=>{const p=ofPan(tow.pan,u,v);return [p[0],p[1],wrap(tow.pan.a+turn)]}
const H=42,LOW=30
function* height(h){set.height=h;while(Math.abs(sim.h-h)>.6)yield}
/** Sit down: the peg drops out of the loop. Stand up under the loop: it takes hold. */
function* letGo(){if(!tow.on)return;sim.order=[0,0,0];while(!P3.still())yield;yield* height(LOW);tow.on=false;tow.pan.a=wrap(tow.pan.a);yield* P3.wait(.15)}
function* takePan(){
 if(tow.on)return
 const q=inPan(tow.pan,sim.pose[0],sim.pose[1]);if(hyp(q[0]-279,q[1]-126)<120&&Math.abs(wrap(sim.pose[2]-tow.pan.a-180))<30){yield* walkTo(panPose(400,70,180),85,12,8)}
 else yield* roam(panPose(440,0));
 yield* walkTo(panPose(412,0),70,5,2.5);yield* height(LOW);yield* walkTo(panPose(PAN.bar-PEG,0),45,2.2,1.2);yield* height(H);tow.on=true;yield* P3.wait(.15)
}
// a coarse grid for walks without the pan
const G=80,GX=Math.ceil(2*X/G),GY=Math.ceil((Y-PATH)/G)
function* roam(to){
 const O=[...obstacles(),[...ofPan(tow.pan,40,0),185]],ok=p=>O.every(o=>hyp(p[0]-o[0],p[1]-o[1])>o[2]+165)&&Math.abs(p[0])<X-130&&p[1]<Y-130&&p[1]>PATH+150,line=(a,b)=>{const n=Math.ceil(far(a,b)/30)||1;for(let k=1;k<n;k++)if(!ok(mix(a,b,k/n)))return false;return true}
 const cell=p=>[clamp(Math.round((p[0]+X)/G),0,GX),clamp(Math.round((p[1]-PATH)/G),0,GY)],spot=c=>[-X+c[0]*G,PATH+c[1]*G],a=sim.pose.slice(0,2),b=to.slice(0,2);let P=[b]
 if(!line(a,b)){const s=cell(a),g=cell(b),id=c=>c[0]*1000+c[1],from=new Map([[id(s),null]]),cost=new Map([[id(s),0]]),q=[s];let hit=null
  while(q.length){let k=0;for(let j=1;j<q.length;j++)if(cost.get(id(q[j]))+far(q[j],g)<cost.get(id(q[k]))+far(q[k],g))k=j;const c=q.splice(k,1)[0];if(c[0]===g[0]&&c[1]===g[1]){hit=c;break}
   for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++){const n=[c[0]+i,c[1]+j],t=cost.get(id(c))+hyp(i,j);if((!i&&!j)||n[0]<0||n[1]<0||n[0]>GX||n[1]>GY||(!ok(spot(n))&&far(spot(n),b)>120&&far(spot(n),a)>120)||t>=(cost.get(id(n))??1e9))continue;cost.set(id(n),t);from.set(id(n),c);q.push(n)}}
  if(hit){const w=[];for(let c=hit;c;c=from.get(id(c)))w.unshift(spot(c));w[0]=a;w[w.length-1]=b;P=[];let k=0;while(k<w.length-1){let j=w.length-1;while(j>k+1&&!line(w[k],w[j]))j--;P.push(w[j]);k=j}}}
 for(const [k,p] of P.entries()){const last=k===P.length-1;if(far(sim.pose,p)>260)yield* walkTo([p[0],p[1],Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D],95,last?30:50,400);if(last)yield* walkTo(to,85,6,3)}
}

// ---- the arm with the rake. The right front leg; the rake's head hangs on a hinge at the end of its handle, so it lies flat whatever the arm's angle.
const HINGE=[186,0,4],GRIP=15,OPEN=42,HIPX=79,HIPY=63.8,ARMLEG=1,NOTCH={r:213,al:-44,z:88}
const LEANS=[];for(let x=-32;x<=32;x+=8)for(let y=-32;y<=32;y+=8)LEANS.push([x,y])
const margin3=(F,c)=>{const p=F.filter((_,k)=>k!==ARMLEG),o=(a,b,d)=>(b[0]-a[0])*(d[1]-a[1])-(b[1]-a[1])*(d[0]-a[0]),s=Math.sign(o(p[0],p[1],p[2]))||1;let m=1e9;for(let k=0;k<3;k++)m=Math.min(m,s*o(p[k],p[(k+1)%3],c)/far(p[k],p[(k+1)%3]));return m}
function goodLeans(){const F=sim.feet.map(f=>toBody(sim.pose,f));return LEANS.filter(v=>margin3(F,v)>=13&&F.every((f,i)=>i===ARMLEG||allowed(i,place(i,[f[0]-v[0],f[1]-v[1],-H]))))}
const frameAt=v=>{const o=toWorld(sim.pose,v);return mul(move(o[0],o[1],H+bot.z),turnZ(sim.pose[2]))}
const hold=(M,w)=>P3.reach(ARMLEG,back(M,w),HINGE,GRIP,-38,-85,14)
const hinge=()=>at(mul(P3.robotBase(),frames(ARMLEG,sim.q[ARMLEG])[2]),HINGE)
/** The middle the rake swings round, in the room: the arm's hip where the robot was meant to stand. */
let pivot=[0,0],aim0=0
const onArc=(r,al)=>{const a=aim0+180,c=cs(a-al);return [pivot[0]+c[0]*r,pivot[1]+c[1]*r]}                     // al: degrees from straight ahead, plus is away from the pan
const polar=(x,y)=>{const u=x-pivot[0],v=y-pivot[1];return [hyp(u,v),wrap(aim0+180-Math.atan2(v,u)/D)]}
const SOFT=t=>t*t*(3-2*t)
function* shift(v){const a=(sim.leanAim||[0,0]).slice(),T=Math.max(.1,far(a,v)/60);for(let t=0;t<T;t+=TICK){sim.leanAim=mix(a,v,SOFT(t/T));yield}sim.leanAim=v.slice();yield* P3.wait(.12)}
const under=(w,al)=>{const a=(aim0+180-al)*D;let z=-1e9;for(const k of [-BL,-BL/2,0,BL/2,BL])z=Math.max(z,surface(w[0]+Math.cos(a)*k,w[1]+Math.sin(a)*k));return z}
/** One pull along an arc of radius r from angle a0 to a1: the lean and the joints all the way, or null. */
function stroke(r,a0,a1,list){
 const n=Math.ceil(Math.abs(a0-a1)/3);let best=null
 for(const v of list){const M=frameAt(v),q=[];let miss=0;for(let k=0;k<=n;k++){const al=a0+(a1-a0)*k/n,w=onArc(r,al),j=hold(M,[w[0],w[1],under(w,al)+TINE+4]);if(!j){miss++;if(q.length&&k<n*.8){miss=99;break}continue}q.push(j)}
  if(miss>n*.25)continue;const w0=onArc(r,a0),up=hold(M,[w0[0],w0[1],land(...w0)+112])||hold(M,[...onArc(r-8,a0),land(...w0)+104]),w1=onArc(r,a1),end=hold(M,[w1[0],w1[1],land(...w1)+112])||hold(M,[...onArc(r-8,a1),land(...w1)+104]);if(!up||!end)continue
  const sc=miss*10+hyp(...v)*.1+Math.abs(v[0]-(sim.leanAim||[0,0])[0])*.1;if(!best||sc<best.sc)best={v,q,up,end,sc,r}}
 return best
}
let swing=0
function bladeNow(){const h=hinge(),b=P3.robotBase(),hp=at(b,[HIPX,-HIPY,0]),u=[h[0]-hp[0],h[1]-hp[1]],l=hyp(...u)||1;u[0]/=l;u[1]/=l;return {c:h,z:h[2]-TINE,u,n:[-u[1],u[0]],no:swing}}
const reachable=p=>lying(p).filter(b=>{const [r,al]=polar(b.x,b.y);return r>125&&r<310&&al>-60&&al<66&&!(b.crumb&&b.r<3)})
function* takeRake(list){
 const w=onArc(NOTCH.r,NOTCH.al),P=tow.pan;let v=null,q=null,up=null
 for(const l of list.slice().sort((a,b)=>hyp(...a)-hyp(...b))){const M=frameAt(l);for(const r of [NOTCH.r,NOTCH.r-8,NOTCH.r+8]){const o=rake.h?[...ofPan(P,rake.h[0],rake.h[1]),P.z+rake.h[2]]:[...w,P.z+NOTCH.z];q=hold(M,o);up=hold(M,[o[0],o[1],o[2]+24]);if(q&&up){v=l;break}}if(v)break}
 if(!v)return false
 yield* shift(v);sim.arm={leg:ARMLEG,q:sim.q[ARMLEG].slice(),from:sim.q[ARMLEG].slice()};const u=up.slice();u[3]=OPEN;const s=sim.q[ARMLEG].slice();s[1]=Math.min(60,s[1]+45);yield* P3.arm(s,220);yield* P3.armVia(u,200);const o=q.slice();o[3]=OPEN;yield* P3.arm(o,90);yield* P3.arm(q,160)
 rake.from=rake.W;rake.at='claw';rake.blend=1;yield* P3.wait(.1);yield* P3.arm(up,120);return true
}
/** Back into its notch on the pan's edge, its head hanging over the bag. */
function* stowRake(list){
 if(rake.at!=='claw')return;const w=onArc(NOTCH.r,NOTCH.al),P=tow.pan;let q=null,up=null,v=null
 for(const l of [sim.leanAim||[0,0],...list.slice().sort((a,b)=>hyp(...a)-hyp(...b))]){const M=frameAt(l);for(const dr of [0,-8,8,-14]){const o=onArc(NOTCH.r+dr,NOTCH.al);q=hold(M,[o[0],o[1],P.z+NOTCH.z]);up=hold(M,[o[0],o[1],P.z+NOTCH.z+24]);if(q&&up){v=l;break}}if(v)break}
 if(v){yield* P3.armVia(up,150);yield* shift(v);yield* P3.arm(q,80)}
 rake.at='pan';{const h=hinge();rake.h=[...inPan(P,h[0],h[1]),h[2]-P.z]}rake.stow=mul(unmove(panFrame(P)),rake.W=shinNow());yield* P3.wait(.1)
 if(v){const o=q.slice();o[3]=OPEN;yield* P3.arm(o,160);const u=up.slice();u[3]=OPEN;yield* P3.arm(u,130)}
}
const shinNow=()=>mul(P3.robotBase(),frames(ARMLEG,sim.q[ARMLEG])[2])
const unmove=m=>{const o=[m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,0,0,0,1];for(let r=0;r<3;r++)o[12+r]=-(o[r]*m[12]+o[4+r]*m[13]+o[8+r]*m[14]);return o}
const panFrame=P=>mul(move(P.c[0],P.c[1],P.z),turnZ(P.a))
/** Draws the pieces of a pile into the pan, pull after pull, each one where most is still lying. */
function* rakeIn(p){
 const list=goodLeans();sim.order=[0,0,0]
 if(!(yield* takeRake(list))){state.notes.push('no rake '+list.length+' '+inPan(tow.pan,...sim.pose).map(Math.round)+' '+Math.round(wrap(sim.pose[2]-tow.pan.a)));yield* P3.lean(null);return false}
 active.clear();active.add(p);for(const b of tow.pan.balls)active.add(b.p);const pool=p.balls.filter(b=>b.at==='lawn').concat(tow.pan.balls);for(const b of pool)if(b.at!=='lawn')b.at='lawn';wake(pool);raking=true
 let pulls=0
 for(let last=1e9;pulls<9;){
  const left=reachable(p).filter(b=>!overPan(tow.pan,...inPan(tow.pan,b.x,b.y),-8)),g=left.reduce((s,b)=>s+b.m,0);if(g<.35||(pulls>4&&g>last*.85&&g<4))break;last=g
  let best=null;for(let r=180;r<=252;r+=8){const m=left.reduce((s,b)=>{const q=polar(b.x,b.y);return s+(Math.abs(q[0]-r)<BL-6?b.m:Math.abs(q[0]-r)<BL+4?b.m*.4:0)},0);if(!best||m>best.m+.02||(Math.abs(m-best.m)<.02&&Math.abs(r-214)<Math.abs(best.r-214)))best={r,m}}
  if(best.m<.3)break
  const mine_=left.filter(b=>Math.abs(polar(b.x,b.y)[0]-best.r)<BL+4),a0=Math.min(64,Math.max(...mine_.map(b=>polar(b.x,b.y)[1]+Math.asin(Math.min(.5,(b.r+15)/best.r))/D))),a1=-43
  let st=null;for(const dr of [0,-8,8,-16,16,-24,24]){st=stroke(best.r+dr,a0,a1,list);if(st)break};if(!st){state.notes.push('no stroke r'+best.r+' '+Math.round(a0)+' n'+list.length+' g'+Math.round(best.m));break}
  pulls++;swing++;state.pulls++
  yield* P3.armVia(st.up,190);yield* shift(st.v);yield* P3.arm(st.q[0],150)
  for(let k=1;k<st.q.length;k++){const T=3*D*st.r/(p.kind==='fresh'?70:88);for(let t=0;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(st.q[k-1],st.q[k],t/T)};yield}
   if(rake.load>2.6&&overPan(tow.pan,...inPan(tow.pan,...hinge()),-60)){sim.arm={...sim.arm,q:st.q[k].slice()};break}}
  yield* P3.wait(.08);yield* P3.arm(st.end,150)
 }
 for(let k=0;k<60;k++)yield
 yield* stowRake(list);raking=false;boardPan(tow.pan);active.clear();moving.length=0
 yield* P3.plantLeg();return true
}
let raking=false

// ---- the job
const state={notes:[],busy:false,time:0,what:'Waiting',stage:-1,found:0,false:0,maybes:0,pulls:0,steps:[],over:0,done:false,dirty:[0,0,0,0],trips:0,search:0,dogs:0,lost:0,log:[],truth:false,seenAll:0}
let lineT=0,lineNext=''
const say=t=>{if(lineT>0){lineNext=t;return}const e=$('#task');if(e&&e.textContent!==t)e.textContent=t;state.said=t}
const said=(t,s)=>{lineT=0;say(t);lineT=s;lineNext=''}
const STEPS=['Walk the lawn in lines and look','Something brown: look again from close up','Pass it on the left, let go of the pan, turn round','Draw the pieces in with the rake, pull by pull','Too heavy? Take the pan back and fetch the other','Look again where the grass is long','Pull the bag shut by the path','Wipe its feet, and say what is left']
const phase=n=>{if(state.stage===n)return;state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
const LIMIT=450                                            // g in one pan: with that it still gets through long grass
const LINES=[-1280,0,1280,-640,640].map((y,k)=>({y,dir:k%2?-1:1})),points=[]
function lay(){points.length=0;LINES.forEach((l,k)=>{for(let i=0;i<=6;i++){const x=l.dir*(-1560+i*520);points.push({p:[x,l.y,l.dir>0?0:Math.PI],line:k,round:1})}})}
const quality=(x,y,r=260)=>{let s=0,n=0;for(let j=0;j<NY;j++)for(let i=0;i<NX;i++){const u=-X+(i+.5)*CELL-x,v=-Y+(j+.5)*CELL-y;if(u*u+v*v<r*r){n++;s+=Math.min(1,seen[j*NX+i]/1.1)}}return n?s/n:1}
/** Has the ground that this point of the line would show been seen already? */
const stale=q=>{const c=Math.cos(q.p[2]);return quality(q.p[0]+c*620,q.p[1],330)>.8}
const where_=p=>{const [x,y]=p.c0||p.c,l=x<-X+480,r=x>X-480,b=y>Y-480,f=y<-Y+420;return far([x,y],yard.tree)<520?'near the tree':b&&l?'in the back left corner':b&&r?'in the back right corner':b?'by the back fence':l?'by the left fence':r?'by the right fence':f?'near the path':'out on the lawn'}
const known=()=>piles.filter(p=>p.state==='maybe'||p.state==='pile').concat(decoys.filter(d=>d.state==='maybe'))
/** All the ways to come past a thing with it on the left, beside the pan. The shortest that is clear. */
function passing(p){
 const off=Math.max(p.r,45)+PAN.y1+24;let best=null
 for(let k=0;k<24;k++){const a=k*15*D,c=[p.c[0]+Math.sin(a)*off,p.c[1]-Math.cos(a)*off],peg=[c[0]+Math.cos(a)*PAN.bar,c[1]+Math.sin(a)*PAN.bar,a]
  const turn=[c[0]+Math.cos(a)*400,c[1]+Math.sin(a)*400];if(!within(turn,a,-175,185,-175,175))continue;const O=obstacles(p);if(O.some(o=>far(turn,o)<o[2]+178||far(ofLine(c,a,279,126),o)<o[2]+135))continue
  let w=towWay(peg,300,null,best?best.len:1e9,10);if(w&&(!best||w.len<best.len))best=w
  // no room for a straight run past it: come out ahead of it and back the pan in, like a trailer
  const B=[peg[0]+Math.cos(a)*BACK,peg[1]+Math.sin(a)*BACK,a];if(!clearRun([[...B,0],[...peg,0]],1,O)||best&&best.len<BACK+900)continue
  w=towWay(B,300,null,best?best.len-BACK*2-250:1e9,10);if(w){w.len+=BACK*2+250;w.back=peg;best=w}}
 return best
}
const BACK=430
/** Backwards with the pan: it wants to swing aside, so the robot steps sideways against it. */
function* backIn(to){
 const h=to[2],n=[-Math.sin(h),Math.cos(h)];let v=0
 for(let t=0;t<30;t+=TICK){
  const g=pegNow(),s=(g[0]-to[0])*Math.cos(h)+(g[1]-to[1])*Math.sin(h);if(s<3)break;v=Math.min(55,v+50*TICK,s*2+10)
  const c=tow.pan.c,want=[to[0]-Math.cos(h)*PAN.bar,to[1]-Math.sin(h)*PAN.bar],off=(c[0]-want[0])*n[0]+(c[1]-want[1])*n[1],e=wrap(tow.pan.a-h/D)*D,side=clamp(-(e-clamp(off*.006,-.2,.2))*420,-34,34),da=wrap(h/D-sim.pose[2])
  sim.order=P3.rein([-v,side,clamp(da*2.4,-20,20)]);yield}
 sim.order=[0,0,0];while(!P3.still())yield
}
const ofLine=(c,a,u,v)=>[c[0]+Math.cos(a)*u-Math.sin(a)*v,c[1]+Math.sin(a)*u+Math.cos(a)*v]
const pace=()=>tow.pan.g>250?82:92
/** To somewhere in the middle, to get a better start. */
function* loosen(){for(const [x,y] of [[0,0],[-700,300],[500,-500],[-1000,-700],[900,100],[0,900]].sort((a,b)=>far(b,sim.pose)<far(a,sim.pose)?1:-1))for(let k=0;k<8;k++){const w=towWay([x,y,k*45*D],60);if(w){yield* follow(w,pace(),false);return true}}return false}
function* fetch(p){
 state.cur=p;news=null
 if(p.state==='pile'&&tow.pan.g+p.guess>LIMIT&&tow.pan.g>20){if(pans.some(q=>!q.full&&q!==tow.pan))yield* swap();else{p.state='left';p.why='no room in the bags';version++;return}}
 phase(1);state.what='Going to look';say('Something brown '+where_(p)+'. It goes closer, with the thing on its left.')
 for(let n=0;n<4;n++){
  const w=passing(p);if(!w){p.tries=(p.tries||0)+1;if(p.tries>3||!(yield* loosen())){if(p.state==='maybe'){p.state=p.decoy?'no':'left'}else p.state='left';p.why='no way to get the pan beside it';version++;return}continue}
  const r=yield* follow(w,pace(),false);if(p.state==='no')return
  if(r==='ok'){if(w.back){say('Not enough room to pull past it. It goes out ahead and backs the pan in, like a trailer.');yield* backIn(w.back)}break}if(n===3){p.tries=(p.tries||0)+1;if(p.tries>2){p.state='left';p.why='no way to get the pan beside it';version++};return}
 }
 if(p.state==='maybe'){const t=p;for(let k=0;k<3&&t.state==='maybe';k++){t.ev2+=1}yield* P3.wait(.3)}
 phase(2);state.what='Letting go of the pan';say('The pan is beside it. It sits down, and the peg on its tail drops out of the loop.')
 yield* letGo();yield* walkTo(panPose(415,0),80,8,5);set.height=H;state.what='Turning round';yield* walkTo(panPose(400,60,180),85,20,14)
 if(p.state==='maybe')verdict(p);if(p.state!=='pile'){yield* takePan();return}
 if(tow.pan.g+p.guess>LIMIT*1.25){yield* takePan();return}                                 // looks heavier than it did from afar: the other pan first
 const q=inPan(tow.pan,...p.c),hx=200+clamp(q[0],-22,32),hy=190+clamp(q[1]-215,0,24);aim0=tow.pan.a;pivot=ofPan(tow.pan,hx,hy)
 yield* walkTo(panPose(hx+HIPX,hy-HIPY,180),70,2.5,1.3)
 phase(3);state.what='Raking it in';say('A '+KINDS[p.kind].name+' one, about '+Math.round(p.guess/10)*10+' g by the look of it. On three feet, and the rake draws it into the pan.')
 p.c0=p.c.slice();p.g0=p.mass;const g0=tow.pan.g;p.tried=(p.tried||0)+1;yield* rakeIn(p);p.got=(p.got||0)+tow.pan.g-g0;tow.pan.used=true
 p.state='done';version++;p.left=lying(p).reduce((s,b)=>s+b.m,0);if(p.odd)p.photo=true
 const res=p.left+p.smearG;said(res<1.5?'Clean.':p.smearG>p.left?'A soft one: about '+Math.round(res)+' g sticks to the grass. That spot goes on the list for the hose.':'About '+Math.max(1,Math.round(res))+' g of crumbs stay down in the grass.',2.5)
 state.what='Taking the pan again';yield* takePan()
}
/** The pan back to its board by the path. */
function* park(P,why){
 const s=SLOTS[P.k];for(let n=0;n<5;n++){const w=towWay([s[0]+PAN.bar,s[1],0],320,null,1e9,9);if(!w){if(!(yield* loosen()))return false;continue}const r=yield* follow(w,pace(),false);if(r==='ok')break;if(n===4)return false}
 phase(6);state.what='Closing the bag';say('It sits down out of the loop, steps aside and stands up into the ring of the bag’s cord. Then it walks, and the bag draws shut.')
 yield* letGo();yield* walkTo(panPose(PAN.bar-PEG+12,0),50,3,2);yield* walkTo(panPose(PAN.bar-PEG+12,-50),50,2.5,1.5);yield* walkTo(panPose(PAN.bar-PEG,-50),40,2.2,1.2);yield* height(H);P.pull=true
 const a=sim.pose.slice();yield* walkTo(panPose(PAN.bar-PEG+330,-50),62,4,3);P.pull=false;P.cord=1;P.shut=1;yield* height(LOW);yield* walkTo(panPose(PAN.bar-PEG+385,-50),60,8,5);yield* height(H);P.full=true;return true
}
function* swap(){
 phase(4);state.what='Taking the pan back';say(Math.round(tow.pan.g)+' g in the pan. With another one it would be too heavy to pull through long grass, so it goes back for the second pan.');state.trips++
 const P=tow.pan;if(!(yield* park(P)))return false
 const N=pans.find(q=>!q.full);if(!N)return false;tow.pan=N;state.what='Fetching the other pan';phase(4);say('The second pan is ready beside it.');yield* takePan();return true
}
function* clean(){
 state.busy=true;state.done=false;yield* recover_();
 if(!tow.on)yield* takePan()
 let stuck=0,round=1
 for(let guard=0;guard<160;guard++){
  if(rain.on)break
  const T=known().filter(p=>!(p.tries>3));if(T.length){let b=null;for(const p of T){const s=far(p.c,sim.pose)+(p.state==='maybe'?0:120);if(!b||s<b.s)b={p,s}}yield* fetch(b.p);continue}
  while(points.length&&stale(points[0]))points.shift()
  if(!points.length){if(round>=2)break;round=2;second();if(!points.length)break;continue}
  phase(round>1?5:0);state.what=round>1?'Looking again':'Looking';say(round>1?'Back to the places it could not see well: long grass, and under the tree.':'Walking the lawn in lines, camera low. Long grass and leaves hide things, so it has to come close.')
  let w=null,k=0;for(;k<Math.min(points.length,8)&&!w;k++)w=towWay(points[k].p,points[k].round>1?20:120);if(k>1)points.splice(0,k-1)
  if(!w){if(++stuck>6||!(yield* loosen()))points.shift();continue}
  const r=yield* follow(w,pace(),true);if(r==='ok')points.shift();else if(r==='blocked'&&++stuck>14){points.shift()}
 }
 if(tow.pan.g>1||pans.every(q=>!q.full)){state.what='Going back';say(rain.on?'It starts to rain. The job stops here, and the pan goes back.':'That was the last corner. Back to the path with the pan.');yield* park(tow.pan)}
 yield* wipe();finish_()
}
/** A second list of places: where a pile of ordinary height could still be hiding. */
function second(){const left=[];for(let x=-X+250;x<X-200;x+=250)for(let y=-Y+250;y<Y-150;y+=250){const q=quality(x,y,190);if(q<.62&&far([x,y],yard.tree)>210)left.push([x,y,q])}
 left.sort((a,b)=>a[2]-b[2]);const take=[];for(const l of left)if(take.length<7&&take.every(t=>far(t,l)>480))take.push(l)
 let at_=sim.pose.slice(0,2);while(take.length){take.sort((a,b)=>far(a,at_)-far(b,at_));const t=take.shift(),d=Math.atan2(t[1]-at_[1],t[0]-at_[0]);let best=null
  for(let k=0;k<16;k++){const a=d+(k%2?1:-1)*Math.ceil(k/2)*22.5*D,p=[t[0]-Math.cos(a)*560,t[1]-Math.sin(a)*560,a];if(Math.abs(p[0])<X-260&&p[1]<Y-250&&p[1]>-Y-200){best=p;break}}
  if(best){points.push({p:best,round:2});at_=t}}}
const MATT=[900,-1960]
function* wipe(){
 phase(7);state.what='Wiping its feet';say('It treads on the brush mat, always, because it cannot see the soles of its back feet.')
 yield* roam([MATT[0]-250,MATT[1],0]);yield* walkTo([MATT[0]-10,MATT[1],0],70,5,3)
 for(let k=0;k<3;k++){yield* walkTo([MATT[0]+38,MATT[1]+12,0],70,6,5);yield* walkTo([MATT[0]-38,MATT[1]-12,0],70,6,5)}
 state.dirty.forEach((g,i)=>{if(g>0){for(let k=0;k<4;k++)mat.prints.push([sim.feet[i][0]+span(-30,30),sim.feet[i][1]+span(-14,14),span(8,15)]);state.dirty[i]=g*.12}});mat.dirty=true
 yield* walkTo([MATT[0]+360,MATT[1],0],80,10,6);yield* walkTo([MATT[0]+350,MATT[1],180],80,10,4);yield* P3.wait(.8)
}
const real=()=>piles.filter(p=>p.kind!=='clod')
function totals(){const R_=real(),g=R_.reduce((s,p)=>s+p.m0,0),inn=R_.reduce((s,p)=>s+p.balls.filter(b=>!b.leaf&&b.at!=='lawn').reduce((t,b)=>t+b.m,0),0),touched=R_.filter(p=>p.state==='done');return {n:R_.length,found:R_.filter(p=>p.state==='done'||p.state==='pile'||p.state==='left').length,picked:touched.length,g,inn,left:g-inn,share:(g-inn)/g,rest:touched.reduce((s,p)=>s+p.smearG+lying(p).reduce((t,b)=>t+b.m,0),0),touched:touched.reduce((s,p)=>s+p.m0,0)}}
function finish_(){
 const T=totals(),dirty=state.steps.some(s=>s.g>0);state.busy=false;state.done=true;state.truth=true;state.what='Done';phase(-1);lineT=0
 const spots=real().filter(p=>p.state==='done'&&p.smearG+p.left>=1.5),left=piles.filter(p=>p.state==='left')
 say('Done in '+clock(state.time)+'. '+T.picked+' piles picked up, '+Math.round(T.inn)+' g in '+(pans.filter(p=>p.g>1).length>1?'two bags':'one bag')+'. '+(spots.length?'Please rinse '+spots.length+(spots.length>1?' spots':' spot')+' with the hose: they are ringed in the picture. ':'')+(left.length?left.length+' left where it was: '+left[0].why+'. ':'')+(dirty?'There is a brown print on the mat: it trod in something. It stays outside until you have rinsed its feet.':'No brown prints on the mat.')+' The bag is for you to put in the bin.')
 report_();if(live&&cam_.follow){cam_.follow=false;Object.assign(view,VIEWS.Yard,{at:VIEWS.Yard.at.slice()});marks_()}
}
/** Whatever it was doing: rake back in its notch, four feet down. */
function* recover_(){
 sim.order=[0,0,0];if(sim.arm){if(rake.at==='claw'){yield* stowRake(goodLeans())}raking=false;yield* P3.plantLeg()}else if(sim.leanAim)yield* P3.lean(null)
 if(raking||moving.length){raking=false}if(moving.length||tow.pan.balls.some(b=>b.at==='lawn')){boardPan(tow.pan);active.clear();moving.length=0}
 for(const p of pans){p.pull=false}
 const c=state.cur;if(c&&c.state==='pile'&&c.m0&&c.balls.some(b=>b.at!=='lawn')){measure(c)}
 sim.order=[0,0,0];while(!P3.still())yield;yield* height(H)
}
function* halt(){state.what='Stopping';if(app.held)app.held=null;yield* recover_();state.busy=false;state.what='Stopped';phase(-1);lineT=0;say('Stopped. The rake is in its notch and the robot stands on four feet. Press the button to go on.')}

// ---- feet: every time one comes down, is there anything under it?
const wasUp=[false,false,false,false]
function footfalls(){
 for(let i=0;i<4;i++){
  const up=sim.air[i]||!!(sim.arm&&sim.arm.leg===i);if(wasUp[i]&&!up){const [x,y]=sim.feet[i]
   for(const p of piles){if(far(p.c,[x,y])>260&&far(p.c0||p.c,[x,y])>260)continue;let g=0
    for(const b of p.balls)if(b.at==='lawn'&&!b.leaf&&hyp(b.x-x,b.y-y)<b.r+9){g+=b.m;b.flat=.45;b.z=b.oz=land(b.x,b.y)+b.r*.5+3;for(const l of p.links)if(l.a===b||l.b===b)l.work+=250}
    const s=p.smear.filter(s=>hyp(s.x-x,s.y-y)<9).reduce((t,s)=>t+s.g,0);if(g>.6||s>.4){p.dirty=true;if(p.kind==='clod')continue;const e={pile:p,foot:i,g,known:p.state!=='hidden',s,when:state.what,at:inPan(tow.pan,x,y).map(Math.round),pc:inPan(tow.pan,...p.c).map(Math.round),r:Math.round(p.r)};state.steps.push(e);p.steps++;const soft=g*(.05+.2*p.soft)+s*.3;state.dirty[i]+=soft;if(p.soft>.05&&g>.6)smear(p,x,y,soft)}}}
  wasUp[i]=up
 }
}
function dragged(){const P=tow.pan;for(const p of piles){if(p.state==='done'||far(p.c,P.c)>240||p.kind==='clod')continue;if(!p.run&&lying(p).some(b=>!b.crumb&&overPan(P,...inPan(P,b.x,b.y),-6))){p.run=true;state.over++;for(const b of lying(p))b.flat=.5;p.dirty=true;for(const b of lying(p).slice(0,8)){const s=b.m*.1*(p.soft+.1);b.m-=s;smear(p,b.x+span(-15,15),b.y+span(-15,15),s)}}}}

// ---- the dog, and rain
const rain={on:false,k:0}
const dog={out:false,p:[2700,-2050],a:180,v:0,want:0,t:0,left:0,plan:[],pose:'walk',calm:0,phase:0,near:1e9}
function callDog(){
 if(dog.out)return;Object.assign(dog,{out:true,p:[2650,-2060],a:180,v:0,t:0,calm:0,near:1e9,pose:'walk'});state.dogs++;const r=sim.pose,w=[];const side=rnd()<.5?1:-1,ang=Math.atan2(-2060-r[1],2650-r[0])/D
 const ok=(x,y)=>Math.abs(x)<X-330&&y<Y-330&&y>PATH+260&&far([x,y],yard.tree)>330&&pans.every(p=>far([x,y],p.c)>430)&&piles.every(p=>p.state==='done'||far([x,y],p.c)>190)
 for(let k=0;k<4;k++)for(const d of [820,1000,700]){const c=cs(ang+side*k*48),q=[r[0]+c[0]*d,r[1]+c[1]*d];if(ok(...q)){w.push(q);break}}
 dog.plan=[...w.slice(0,1).map(q=>({q,v:560})),...w.slice(1,2).map(q=>({q,v:300})),{look:3.2,pose:'sit'},...w.slice(2).map(q=>({q,v:330})),{look:1.2,pose:'stand'},{q:[2000,-1950],v:620},{q:[2750,-2060],v:620,last:true}];if(dogShape)dogRest()
}
function dogStep(dt){
 if(!dog.out)return;dog.t+=dt;const s=dog.plan[0];dog.near=Math.min(dog.near,far(dog.p,sim.pose));if(!s){dog.out=false;return}
 if(s.look){dog.v+=(0-dog.v)*Math.min(1,dt*6);dog.pose=s.pose;s.look-=dt;const a=Math.atan2(sim.pose[1]-dog.p[1],sim.pose[0]-dog.p[0])/D;if(s.pose==='stand')dog.a+=clamp(wrap(a-dog.a),-60*dt,60*dt);if(s.look<=0)dog.plan.shift();return}
 dog.pose='walk';let a=Math.atan2(s.q[1]-dog.p[1],s.q[0]-dog.p[0])/D;const d=far(s.q,dog.p)
 for(const o of [[sim.pose[0],sim.pose[1],560],[...tow.pan.c,430],[...yard.tree,330],...pans.map(p=>[...p.c,430])]){const e=far(dog.p,o);if(e<o[2]&&d>60){const b=Math.atan2(o[1]-dog.p[1],o[0]-dog.p[0])/D,df=wrap(a-b);if(Math.abs(df)<88)a=b+(df>=0?92:-92)}}
 dog.a=wrap(dog.a+clamp(wrap(a-dog.a),-170*dt,170*dt));const turn=Math.abs(wrap(a-dog.a));dog.v+=((s.v*(turn>60?.35:1))*Math.min(1,.35+d/400)-dog.v)*Math.min(1,dt*3);const c=cs(dog.a);dog.p=[dog.p[0]+c[0]*dog.v*dt,dog.p[1]+c[1]*dog.v*dt];if(d<(s.last?90:130))dog.plan.shift()
}
/** While the dog is about, everything else waits: the routine is simply not carried on. */
function* guarded(make){
 const job=make();let when=rnd()<.4?span(60,260):1e9
 for(;;){
  if(state.time>when&&state.busy){when=1e9;callDog()}
  if(dog.out&&state.busy&&far(dog.p,sim.pose)<2300){
   const keep=sim.order,was=state.what,h=set.height,text=$('#task')?$('#task').textContent:'';sim.order=[0,0,0];state.what='Lying still';lineT=0;say('The dog is out. A dog may chase or bite a small thing that moves, so the robot stops and stays down until it has gone.');if(!sim.arm)set.height=tow.on?36:28
   while(dog.out&&!(far(dog.p,sim.pose)>2500&&dog.plan.length<3))yield
   for(let t=0;t<1.2;t+=TICK)yield
   set.height=h;while(Math.abs(sim.h-h)>.6)yield;sim.order=keep;state.what=was;if(text)say(text)
  }
  const r=job.next();if(r.done)return;yield
 }
}

// ---- every tick
let tickNo=0
const audit={joints:0,pan:0,fence:0,panLog:[]}
app.tick=dt=>{
 tickNo++;const P=tow.pan
 if(tow.on){
  const g=pegNow(),d=[g[0]-P.c[0],g[1]-P.c[1]],l=hyp(...d)||1,c=[g[0]-d[0]/l*PAN.bar,g[1]-d[1]/l*PAN.bar],m=hyp(c[0]-P.c[0],c[1]-P.c[1])
  if(m>1e-4){P.c=c;P.a=Math.atan2(d[1],d[0])/D;P.z+=(land(...c)-P.z)*Math.min(1,dt*20);if(tickNo%4===0)carry(P)}
  const h=grassAt(...P.c),mu=h?.37+.0042*Math.max(0,h-36):.34;tow.slide+=(mu*(1+.06*Math.sin(P.c[0]*.05)*Math.sin(P.c[1]*.043))-tow.slide)*Math.min(1,dt*6);tow.force+=((m/dt>4?(PAN.own+P.g)*.00981*tow.slide:0)-tow.force)*Math.min(1,dt*8);tow.peak=Math.max(tow.peak,tow.force)
 }else tow.force*=1-Math.min(1,dt*8)
 if(raking){const blade=rake.at==='claw'?bladeNow():null;const f=ballsStep(moving,dt,blade);rake.load+=(f-rake.load)*Math.min(1,dt*12);for(const p of active)p.dirty=true;if(rake.at==='claw'&&tickNo%2===0)rake.W=shinNow()}
 for(const p of pans)if(p.pull)p.cord=clamp((inPan(p,...sim.pose)[0]-(PAN.bar-PEG))/330,0,1),p.shut=p.cord
 footfalls();if(tow.on&&tickNo%10===0)dragged()
 dogStep(dt)
 if(state.busy){state.time+=dt;if(tickNo%36===0)lookNow(36*dt)}
 if(lineT>0&&(lineT-=dt)<=0&&lineNext){const t=lineNext;lineNext='';say(t)}
 if(tickNo%24===0){if(sim.bad.some(b=>b))audit.joints++;const b=sim.pose,c=sim.feet.some((f,i)=>!sim.air[i]&&!(sim.arm&&sim.arm.leg===i)&&pans.some(p=>overPan(p,...inPan(p,f[0],f[1]),6)));if(c){audit.pan++;if(audit.panLog.length<4&&audit.panLog[audit.panLog.length-1]!==state.what)audit.panLog.push(state.what)}if(Math.abs(b[0])>X-100||b[1]>Y-90)audit.fence++}
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
const numbers=()=>{const T=totals();return {seed:yard.seed,time:Math.round(state.time),busy:state.busy,done:state.done,what:state.what,piles:T.n,found:T.found,picked:T.picked,g:Math.round(T.g),inn:Math.round(T.inn),leftShare:+(T.share*100).toFixed(1),restShare:+(T.rest/(T.touched||1)*100).toFixed(1),missed:real().filter(p=>p.state==='hidden').length,fooled:real().filter(p=>p.fooled).length,given:piles.filter(p=>p.state==='left').map(p=>p.why),falseAlarms:state.false,clods:piles.filter(p=>p.kind==='clod'&&p.state==='done').length,steps:state.steps.map(s=>[s.pile.kind,s.known?'known':'unseen',+s.g.toFixed(1),+s.s.toFixed(1),s.foot,s.when,s.at,s.pc,s.r].join()),over:state.over,trips:state.trips,peak:+tow.peak.toFixed(2),pulls:state.pulls,dogs:state.dogs,joints:audit.joints,pan:audit.pan,panLog:audit.panLog.join(),notes:state.notes,fence:audit.fence,pose:sim.pose.map(Math.round),stage:state.stage}}
// ---- a new yard
const stain={dirty:false},mat={prints:[],dirty:false}
const DECOYS=[['a clump of leaves',26,.55],['a stick',20,.35],['a pine cone',30,.7],['bare earth',14,.45]]
const free=(x,y,d)=>Math.abs(x)<X-105&&y<Y-105&&y>-Y+105&&far([x,y],yard.tree)>yard.treeR+150&&yard.toys.every(t=>hyp(t.x-x,t.y-y)>t.r+150)&&[...piles,...decoys].every(p=>far(p.c,[x,y])>d)
function newYard(s){
 seed=s??Math.floor(Math.random()*2**31);yard.seed=seed;piles.length=decoys.length=balls.length=0;nextId=1;seen.fill(0);news=null;version=0
 yard.n=span(0,6);yard.wave=[[.0031,.0012,span(0,6),4],[-.0014,.0043,span(0,6),3.4],[.0062,.0051,span(0,6),1.6]]
 yard.tree=[pickOne([1480,-1420,1300])+span(-80,80),span(620,860)];yard.tall=[...Array(2+Math.floor(rnd()*3))].map(()=>[span(-X+200,X-200),span(-Y+200,Y-100),span(200,360),span(26,44)])
 yard.toys=[];const toy=(kind,r)=>{for(let k=0;k<60;k++){const x=span(-X+420,X-420),y=span(-Y+420,Y-420);if(far([x,y],yard.tree)>560&&yard.toys.every(t=>hyp(t.x-x,t.y-y)>700)){yard.toys.push({kind,x,y,r,a:span(0,360)});return}}};toy('ball',42);if(rnd()<.6)toy('rope',70)
 // dogs have their favourite corners and like the edges
 const fav=[0,1].map(()=>[pickOne([-1,1])*(X-span(250,650)),pickOne([1,1,-1])*(Y-span(230,480))]),spotFor=()=>{for(let k=0;k<200;k++){const u=rnd();let x,y;if(u<.45){const f=pickOne(fav);x=f[0]+span(-480,480);y=f[1]+span(-380,380)}else if(u<.75){const e=span(110,380),q=rnd();if(q<.4){x=span(-X+110,X-110);y=Y-e}else{x=(q<.7?-1:1)*(X-e);y=span(-Y+110,Y-110)}}else{x=span(-X+150,X-150);y=span(-Y+120,Y-150)}if(free(x,y,330))return [x,y]}return null}
 const n=4+Math.floor(rnd()*6),kinds=['fresh','dry','trodden','firm'];while(kinds.length<n)kinds.push(pickOne(['firm','firm','dry','dry','fresh','trodden']))
 for(const k of kinds){const q=spotFor();if(!q)continue;const p=addPile(k,...q);settlePile(p)}
 const L_=piles.filter(p=>p.kind!=='trodden');if(L_.length){const near_=L_.slice().sort((a,b)=>far(a.c,yard.tree)-far(b.c,yard.tree))[0];coverPile(near_);settlePile(near_,160)}
 if(rnd()<.35){const p=pickOne(piles.filter(p=>p.kind==='firm'));if(p){p.odd=true;p.col='#a59a58'}}
 for(let k=0;k<1+Math.floor(rnd()*2);k++){const x=span(-X+200,X-200),y=span(-Y+200,Y-200);if(free(x,y,360))settlePile(addPile('clod',x,y,{need:span(1.4,3)}))}
 for(let k=0;k<5+Math.floor(rnd()*4);k++){const kind=k<2?0:Math.floor(rnd()*4),x=kind===0?yard.tree[0]+span(-600,600):span(-X+150,X-150),y=kind===0?yard.tree[1]+span(-600,500):span(-Y+150,Y-150);if(free(x,y,260))decoys.push({decoy:DECOYS[kind][0],kindNo:kind,c:[x,y],r:kind===1?20:34,top:DECOYS[kind][1],cover:0,big:DECOYS[kind][2],ev:0,ev2:0,need:span(1,2.6),state:'hidden',a:span(0,360),id:nextId++})}
 for(const p of piles){p.m0=p.mass;p.at0=p.c.slice()}
 fixed.length=0;fixed.push([...yard.tree,yard.treeR+12],[-2210,-2310,50]);for(const t of yard.toys)fixed.push([t.x,t.y,t.r])
 const s1=seed;if(live)dress();seed=s1
}
function freshPans(){for(const P of pans){const s=SLOTS[P.k];P.c=[s[0],s[1]];P.a=0;P.z=land(...P.c);P.g=0;P.shut=P.cord=0;P.full=P.used=P.pull=false;P.balls=[]}tow.pan=pans[0];tow.on=false;tow.force=tow.peak=0
 for(const P of pans){P.stow=null}rake.at='pan';rake.h=null;rake.stow=null;rake.blend=0;stowHome()}
/** Where the rake lies before anybody has used it: as the arm would leave it. */
let stowKept=null
function stowHome(){
 if(!stowKept){const P=pans[0],keep=[sim.pose,sim.feet,sim.h,bot.z].map(v=>JSON.stringify(v));aim0=0;pivot=ofPan(P,200,190);const pose=[P.c[0]+279,P.c[1]+126.2,180];P3.teleport(...pose);sim.h=H;const o=onArc(NOTCH.r,NOTCH.al),M=mul(move(pose[0],pose[1],H+bot.z),turnZ(180));let q=null;for(const v of [[0,0],[10,0],[-10,0],[10,10],[-10,-10],[0,14],[0,-14],[16,-8],[-16,8]]){const c=toWorld(pose,v),m=mul(move(c[0],c[1],H+bot.z),turnZ(180));q=hold(m,[o[0],o[1],P.z+NOTCH.z]);if(q){stowKept=mul(unmove(panFrame(P)),mul(m,frames(ARMLEG,q)[2]));break}}}
 rake.stow=stowKept;for(const P of pans)P.stow=stowKept
}
function begin(){if(state.done){freshPans();piles.forEach(p=>{for(const b of p.balls)if(b.at!=='lawn')b.on=false})}state.stage=-1;P3.run(()=>guarded(clean))}
function fresh(s){
 P3.run(null);raking=false;active.clear();moving.length=0;Object.assign(state,{busy:false,time:0,what:'Waiting',found:0,false:0,maybes:0,pulls:0,steps:[],over:0,done:false,dirty:[0,0,0,0],trips:0,dogs:0,truth:false,cur:null,stage:-1});Object.assign(audit,{joints:0,pan:0,fence:0,panLog:[]});state.notes=[];dog.out=false;rain.on=false;mat.prints=[];mat.dirty=true;lineT=0
 freshPans();newYard(s);freshPans();lay();set.height=H;const P=pans[0];P3.teleport(P.c[0]+PAN.bar-PEG,P.c[1],0);sim.h=H;tow.on=true
}
const cam_={},dogShape=null,marks_=()=>{},report_=()=>{},VIEWS={Yard:{}},dogRest=()=>{},dress=()=>{}
fresh(live?undefined:1)
return {state,yard,piles,decoys,balls,pans,tow,rake,dog,rain,audit,seen,points,view:VIEWS,cam:cam_,begin,fresh,halt,numbers,callDog,totals,_:{curves,trace,towWay,passing,goodLeans,stroke,polar,hold,follow}}
})()
