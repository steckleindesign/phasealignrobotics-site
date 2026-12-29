'use strict'
// Picking up after the dog: the yard, the piles, the search with a low camera, the pan it pulls, the rake and the routine. Loaded after play3d.js.
// x east, y north, z up, mm, grams where a name ends in g. The robot tows a low pan with a bag in it, passes each pile on its left, lets go of the pan,
// turns round and draws the pieces into it with a small rake. Every piece is a short row of balls that rolls, drags, breaks and leaves a little behind.
const POOP=(()=>{
const {box,roundBox,tube,cylinder,cushion,ring,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl&&typeof process==='undefined'
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{},Q=live?DECOR:null,YD=live?DECOR_YARD:null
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
 return Math.min(g,84)
}
/** How much of the ground the fallen leaves cover here, 0 to 1. */
const leafAt=(x,y)=>{const d=far([x,y],yard.tree);return d>900?.02:.42*Math.exp(-((d/520)**2))+.02}

// ---- the piles. A piece is a row of balls that keep their distances; firmness decides how it holds together.
const KINDS={
 fresh:{name:'soft',soft:[.6,1],rho:1.05,mass:[105,185],n:[3,5],r:[12.5,15.5],hold:[90,260],crumb:0,col:'#6b4528'},
 firm:{name:'normal',soft:[.05,.14],rho:1.0,mass:[80,165],n:[4,6],r:[11.5,14.5],hold:[500,1500],crumb:.15,col:'#7a5232'},
 dry:{name:'dry',soft:[0,0],rho:.62,mass:[38,80],n:[4,7],r:[11,13.5],hold:[60,420],crumb:1,col:'#a08a68'},
 trodden:{name:'trodden on',soft:[.12,.3],rho:.85,mass:[60,120],n:[5,7],r:[9,12],hold:[60,300],crumb:.5,col:'#7d5b3c'},
 clod:{name:'a clod of earth',soft:[0,0],rho:1.3,mass:[60,120],n:[2,3],r:[13,18],hold:[200,600],crumb:.7,col:'#94795a'}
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
function measure(p){const L_=lying(p).filter(b=>!b.crumb);if(!L_.length)return;p.c=[0,1].map(k=>L_.reduce((s,b)=>s+(k?b.y:b.x)*b.m,0)/L_.reduce((s,b)=>s+b.m,0));p.r=Math.max(32,...L_.map(b=>hyp(b.x-p.c[0],b.y-p.c[1])+b.r));for(const b of p.balls)if(b.crumb&&b.at==='lawn'&&b.m>.25)p.r=Math.max(p.r,Math.min(92,hyp(b.x-p.c[0],b.y-p.c[1])+4));p.top=Math.max(...L_.map(b=>b.z+b.r-land(b.x,b.y)))}

// ---- the pan. Its own frame: x towards the robot that pulls it, y to its left, where its one open side is. Walls on the other three.
const PAN={x0:-100,x1:100,y0:-92,y1:122,lip:28,floor:10,wall:44,own:310,bar:210},GRAV=9810
const pans=[0,1,2].map(k=>({k,c:[0,0],a:0,z:0,g:0,shut:0,cord:0,full:false,used:false,rake:null,balls:[]}))
const SLOTS=[[-1500,-1960,0],[-420,-1960,0],[660,-1960,0]]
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
  let vx=b.x-b.ox,vy=b.y-b.oy,vz=b.z-b.oz;const f=hyp(vx,vy);if(f>.55){vx*=.55/f;vy*=.55/f}if(vz>.35)vz=.35;b.ox=b.x;b.oy=b.y;b.oz=b.z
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
/** The bag draws shut round what lies in it. */
function gather(P){const e=SOFT(clamp(P.shut*1.5,0,1));for(const b of P.balls){const q=ofPan(P,b.l[0]*(1-.45*e),b.l[1]+(10+(b.l[1]-10)*.55-b.l[1])*e);b.x=q[0];b.y=q[1];b.z=P.z+b.l[2]+7*e;b.p.dirty=true}}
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
 for(let j=0;j<NY;j++)for(let i=0;i<NX;i++){const x=-X+(i+.5)*CELL,y=-Y+(j+.5)*CELL,d=hyp(x-e[0],y-e[1]);if(d>RANGE||d<40||Math.abs(wrap(Math.atan2(y-e[1],x-e[0])/D-a))>FOV)continue;const q=sight(d,36,grassAt(x,y),leafAt(x,y)*.8);seen[j*NX+i]=Math.min(9,seen[j*NX+i]+q*4.8*dt)}
 for(const t of [...piles,...decoys]){
  if(t.state==='done'||t.state==='no'||t.pan)continue
  const d=far(t.c,e);if(d>RANGE||d<30||Math.abs(wrap(Math.atan2(t.c[1]-e[1],t.c[0]-e[0])/D-a))>FOV)continue
  const q=sight(d,t.top,grassAt(...t.c),t.cover)*4.8*dt*(t.big||1)
  if(t.state==='hidden'){t.ev+=q;if(t.ev>t.need){t.state='maybe';version++;news=t;state.maybes++}}
  else if(t.state==='maybe'&&d<430){t.ev2+=q;if(t.ev2>1.1)verdict(t)}
 }
}
let news=null
/** From close up: is it one, or not? It can be wrong both ways, now and then. */
function verdict(t){
 const real=t.kind!=='clod'&&!t.decoy,yes=real?!(t.kind==='dry'&&rnd()<.03):t.kind==='clod'&&rnd()<.25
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
/** When it is boxed in, clumps of earth, cones, sticks and places already raked no longer count: it may cross those, and a foot in what is left there is counted. Piles count too, until there is no other way
    at all (2): then it leaves past the one right beside the pan, and what the pan or a foot touches is counted. */
let boxedIn=0
function obstacles(but){
 const o=fixed.map(f=>f);for(const p of piles)if(boxedIn===2&&far(p.c,tow.pan.c)<330)continue;else if(p!==but&&(p.state==='maybe'||p.state==='pile'||p.state==='no'&&!boxedIn||p.state==='left'))o.push([p.c[0],p.c[1],p.r+6]);else if(p!==but&&!boxedIn&&p.state==='done'&&p.smearG+p.left>=1.5)o.push([p.c0[0],p.c0[1],Math.max(30,p.r*.7)])
 for(const p of pans)if(p!==tow.pan||!tow.on)if(p!==tow.pan)o.push([p.c[0]+30,p.c[1],170])
 return o
}
const rectGap=(c,a,x0,x1,y0,y1,o)=>{const u=o[0]-c[0],v=o[1]-c[1],k=[Math.cos(a),Math.sin(a)],p=k[0]*u+k[1]*v,q=-k[1]*u+k[0]*v;return hyp(Math.max(x0-p,0,p-x1),Math.max(y0-q,0,q-y1))-o[2]}
const within=(c,a,x0,x1,y0,y1,more=0)=>{for(const p of [x0,x1])for(const q of [y0,y1]){const x=c[0]+Math.cos(a)*p-Math.sin(a)*q,y=c[1]+Math.sin(a)*p+Math.cos(a)*q;if(Math.abs(x)>X+20+more||y>Y+10+more||y<PATH+20-more)return false}return true}
/** Walks the curve in advance, robot and pan. False where something is in the way or the pan would swing into its feet. */
function clearRun(path,from,O,c0){
 let c=(c0||tow.pan.c).slice(),p0=path[Math.floor(from)],need=null,slack=[0,0]
 for(let k=Math.floor(from);k<path.length;k++){
  const q=path[k],h=q[2],d=[q[0]-c[0],q[1]-c[1]],l=hyp(...d)||1;c=[q[0]-d[0]/l*PAN.bar,q[1]-d[1]/l*PAN.bar];const pa=Math.atan2(d[1],d[0])
  if(Math.abs(wrap((pa-h)/D))>46&&hyp(q[0]-p0[0],q[1]-p0[1])>60)return null
  if(k%3)continue
  const r=[q[0]-Math.cos(h)*PEG,q[1]-Math.sin(h)*PEG];if(!need){const m=f=>[0,15,30,60,110].find(f)||0;slack=[m(v=>within(r,h,-128,150,-118,118,v)),m(v=>within(c,pa,PAN.x0,PAN.x1,PAN.y0,PAN.y1,v))]}
  if(!within(r,h,-128,150,-118,118,slack[0])||!within(c,pa,PAN.x0,PAN.x1,PAN.y0,PAN.y1,slack[1]))return null
  const gaps=o=>[rectGap(r,h,-150,160,-124,124,o),rectGap(c,pa,PAN.x0-4,PAN.x1,PAN.y0-4,PAN.y1+4,o)]
  if(!need)need=O.map(o=>gaps(o).map(g=>Math.min(4,g-2)))                          // if something is that close already, it may at least not get closer
  for(let i=0;i<O.length;i++){const o=O[i];if(Math.abs(o[0]-r[0])<700&&Math.abs(o[1]-r[1])<700){const g=gaps(o);if(g[0]<need[i][0]||g[1]<need[i][1])return null}}
 }
 const q=path[path.length-1];return {c,a:Math.atan2(q[1]-c[1],q[0]-c[0])}
}
const pegNow=()=>{const p=toWorld(sim.pose,[PEG,0]);return [p[0],p[1],sim.pose[2]*D]}
/** Ways to begin: as it stands, backed out a little, or with the pan swung round on the spot. */
function* beginnings(O){
 const c=tow.pan.c.slice(),a=tow.pan.a*D,out=[{a:pegNow(),c,cost:0}],peg=(q,h)=>[q[0]+Math.cos(h)*PAN.bar,q[1]+Math.sin(h)*PAN.bar,h]
 for(const d of [0,180,380,620,900,1250]){
  const q=[c[0]-Math.cos(a)*d,c[1]-Math.sin(a)*d],e=peg(c,a),s=peg(q,a),cost=d?d*2+200:0;if(d){if(!clearRun(Array.from({length:Math.ceil(d/60)+1},(_,k)=>mix(e,s,k/Math.ceil(d/60))).flatMap(v=>[v,v,v]),0,O,c))break;out.push({a:s,c:q,back:s,cost});yield}
  for(const side of [1,-1]){const run_=[];for(let k=0;k<=18;k++){const w=peg(q,a+side*k*10*D);run_.push(w,w,w);if(k%4===0&&k||k===18){if(!clearRun(run_,0,O,q))break;out.push({a:w,c:q,back:d?s:null,swing:w,side,cost:cost+k*90+200});yield}}}
 }
 return out.sort((p,q)=>p.cost-q.cost)
}
/** The shortest clear way to one of several poses of the peg [x, y, radians], each ending with some way straight. */
function* route(goals,good=2300){
 const O=obstacles();let best=null,n=0;const go=function*(s){
  for(const g of goals){const lim=best?best.len-s.cost-(g.cost||0):1e9;if(far(s.a,g.to)>lim)continue;const w=wayFrom(s.a,s.c,g.to,g.tail,O,lim,g.skew||180);if(++n%3===0)yield;if(w&&w.len<lim){best={...w,len:w.len+s.cost+(g.cost||0),first:s,then:g.back}}}}
 yield* go({a:pegNow(),c:tow.pan.c.slice(),cost:0});if(best&&best.len<good)return best
 for(const s of (yield* beginnings(O)).slice(1)){if(best&&s.cost>best.len)continue;yield* go(s)}
 return best
}
function wayFrom(a,c0,to,tail,O,limit_,skew){
 const s=[to[0]-Math.cos(to[2])*tail,to[1]-Math.sin(to[2])*tail,to[2]];let best=null
 for(const R of [400,335])for(const c of curves(a,s,R)){const len=c.len+tail+(R<400?60:0);if(len>limit_||(best&&len>=best.len))break;const path=trace(a,c,R,tail),e=clearRun(path,0,O,c0);if(e&&Math.abs(wrap((e.a-to[2])/D))<skew){best={path,len,end:e};break}}
 return best
}
/** Walks sideways round the pan with the peg in the loop: the pan turns on the spot. */
function* swingTo(s,side){
 const c=tow.pan.c.slice(),goal=s[2]/D;sim.order=[0,0,0]
 for(let t=0;t<40;t+=TICK){let e=wrap(goal-tow.pan.a);if(e*side<-90)e+=360*side;if(Math.abs(e)<2)break;const a=tow.pan.a,w=clamp(e*1.2,-11,11),k=cs(a),p=[c[0]+k[0]*(PAN.bar-PEG),c[1]+k[1]*(PAN.bar-PEG)],d=toBody(sim.pose,p),da=wrap(a-sim.pose[2])
  sim.order=P3.rein([clamp(d[0]*2.5,-30,30),w*D*(PAN.bar-PEG)+clamp(d[1]*1.2,-15,15),clamp(w+da*1.5,-24,24)]);yield}
 sim.order=[0,0,0];while(!P3.still())yield
}
function* follow(way,top,news_){
 if(way.first&&way.first.back)yield* backIn(way.first.back)
 if(way.first&&way.first.swing){const w=state.what;state.what='Swinging the pan round';yield* swingTo(way.first.swing,way.first.side);state.what=w}
 const path=way.path;let s=0,v0=version,n=0,v=20,n2=0,thick=1
 while(s<path.length-1.01){
  if(news_&&news&&news.state==='maybe'&&!(news.after>state.turns)){const ok=news;sim.order=[0,0,0];return 'news'}
  if(version!==v0&&++n%12===0){v0=version;if(!clearRun(path,s,obstacles())){sim.order=[0,0,0];while(!P3.still())yield;return 'blocked'}}
  const i=Math.floor(s),f=s-i,p=path[i],q=path[Math.min(i+1,path.length-1)],x=p[0]+(q[0]-p[0])*f,y=p[1]+(q[1]-p[1])*f,h=p[2]+(q[2]-p[2])*f,k=q[3],left=(path.length-1-s)*STEP
  if(n2++%60===0){const e=toWorld(sim.pose,[260,0]);thick+=((grassAt(...e)>56?.55:1)-thick)*.4}                    // where the grass is long it sees less, so it goes slower
  v=Math.min(top*thick,v+60*TICK,left*1.8+14);const goal=[x-Math.cos(h)*PEG,y-Math.sin(h)*PEG],e=toBody(sim.pose,goal),da=wrap(h/D-sim.pose[2]),lag=hyp(...e),t=wrap(h/D-sim.pose[2])*D,w=k*v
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
function* roam(to,tight){
 const O=[...(tight?fixed.concat(pans.filter(p=>p!==tow.pan).map(p=>[p.c[0]+30,p.c[1],150])):obstacles()),[...ofPan(tow.pan,40,0),tight?150:185]],m=tight?125:165,ok=p=>O.every(o=>hyp(p[0]-o[0],p[1]-o[1])>o[2]+m)&&Math.abs(p[0])<X-130&&p[1]<Y-130&&p[1]>PATH+150,line=(a,b)=>{const n=Math.ceil(far(a,b)/30)||1;for(let k=1;k<n;k++)if(!ok(mix(a,b,k/n)))return false;return true}
 const cell=p=>[clamp(Math.round((p[0]+X)/G),0,GX),clamp(Math.round((p[1]-PATH)/G),0,GY)],spot=c=>[-X+c[0]*G,PATH+c[1]*G],a=sim.pose.slice(0,2),b=to.slice(0,2);let P=[b]
 if(!line(a,b)){const s=cell(a),g=cell(b),id=c=>c[0]*1000+c[1],from=new Map([[id(s),null]]),cost=new Map([[id(s),0]]),q=[s];let hit=null
  while(q.length){let k=0;for(let j=1;j<q.length;j++)if(cost.get(id(q[j]))+far(q[j],g)<cost.get(id(q[k]))+far(q[k],g))k=j;const c=q.splice(k,1)[0];if(c[0]===g[0]&&c[1]===g[1]){hit=c;break}
   for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++){const n=[c[0]+i,c[1]+j],t=cost.get(id(c))+hyp(i,j);if((!i&&!j)||n[0]<0||n[1]<0||n[0]>GX||n[1]>GY||(!ok(spot(n))&&far(spot(n),b)>120&&far(spot(n),a)>120)||t>=(cost.get(id(n))??1e9))continue;cost.set(id(n),t);from.set(id(n),c);q.push(n)}}
  if(!hit&&!tight)return yield* roam(to,true)                                              // hemmed in by piles: then close past them, but never over a pan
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
const state={turns:0,notes:[],busy:false,time:0,what:'Waiting',stage:-1,found:0,false:0,maybes:0,pulls:0,steps:[],over:0,done:false,dirty:[0,0,0,0],trips:0,search:0,dogs:0,lost:0,log:[],truth:false,seenAll:0}
let lineT=0,lineNext=''
const say=t=>{if(lineT>0){lineNext=t;return}const e=$('#task');if(e&&e.textContent!==t)e.textContent=t;state.said=t}
const said=(t,s)=>{lineT=0;say(t);lineT=s;lineNext=''}
const STEPS=['Walk the lawn in lines and look','Something brown: look again from close up','Pass it on the left, let go of the pan, turn round','Draw the pieces in with the rake, pull by pull','Too heavy? Take the pan back and fetch the other','Look again where the grass is long','Pull the bag shut by the path','Wipe its feet, and say what is left']
const phase=n=>{if(state.stage===n)return;state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
const LIMIT=380                                            // g in one pan: with that it still gets through long grass
const LINES=[-1280,0,1280,-640,640].map((y,k)=>({y,dir:k%2?-1:1})),points=[]
function lay(){points.length=0;LINES.forEach((l,k)=>{for(let i=0;i<=6;i++){const x=l.dir*(-1560+i*520);points.push({p:[x,l.y,l.dir>0?0:Math.PI],line:k,round:1})}})}
const quality=(x,y,r=260)=>{let s=0,n=0;for(let j=0;j<NY;j++)for(let i=0;i<NX;i++){const u=-X+(i+.5)*CELL-x,v=-Y+(j+.5)*CELL-y;if(u*u+v*v<r*r){n++;s+=Math.min(1,seen[j*NX+i]/1.1)}}return n?s/n:1}
/** Has the ground that this point of the line would show been seen already? */
const stale=q=>{const c=Math.cos(q.p[2]);return quality(q.p[0]+c*620,q.p[1],330)>.8}
const where_=p=>{const [x,y]=p.c0||p.c,l=x<-X+480,r=x>X-480,b=y>Y-480,f=y<-Y+420;return far([x,y],yard.tree)<520?'near the tree':b&&l?'in the back left corner':b&&r?'in the back right corner':b?'by the back fence':l?'by the left fence':r?'by the right fence':f?'near the path':'out on the lawn'}
const known=()=>piles.filter(p=>p.state==='maybe'||p.state==='pile').concat(decoys.filter(d=>d.state==='maybe'))
/** Room to back the pan in over the last stretch, robot and pan together? */
const laneFree=(peg,a,B,O)=>!O.some(o=>rectGap(peg,a,-PAN.bar-100,B-PEG+150,-122,124,o)<4)
/** All the ways to come past a thing with it on the left, beside the pan. The shortest that is clear. */
function* passing(p){
 const off=Math.max(p.r,45)+PAN.y1+24,goals=[],O=obstacles(p)
 for(let k=0;k<24;k++){const a=k*15*D,c=[p.c[0]+Math.sin(a)*off,p.c[1]-Math.cos(a)*off];if(!roomToTurn(c,a,O))continue
  const peg=[c[0]+Math.cos(a)*PAN.bar,c[1]+Math.sin(a)*PAN.bar,a];goals.push({to:peg,tail:300,skew:10})
  // no room for a straight run past it: come out ahead of it and back the pan in, like a trailer
  for(const B of [360,620])if(laneFree(peg,a,B,O))goals.push({to:[peg[0]+Math.cos(a)*B,peg[1]+Math.sin(a)*B,a],tail:140,skew:32,back:peg,cost:B*2+250})}
 return goals.length?yield* route(goals):null
}
const roomToTurn=(c,a,O)=>{const q=[c[0]+Math.cos(a)*410,c[1]+Math.sin(a)*410];return within(q,a,-175,185,-175,175)&&!O.some(o=>far(q,o)<o[2]+176||rectGap(ofLine(c,a,279,126),a+Math.PI,-128,140,-118,118,o)<4)}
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
function* loosen(skip=0){const L_=[[0,0],[-700,300],[500,-500],[-1000,-700],[900,100],[0,900],[-1500,0],[1400,-700]].filter(p=>far(p,sim.pose)>320).sort((a,b)=>far(a,sim.pose)-far(b,sim.pose));for(boxedIn of [0,1,2])for(const [x,y] of [...L_.slice(skip),...L_.slice(0,skip)]){const w=yield* route([0,1,2,3,4,5,6,7].map(k=>({to:[x,y,k*45*D],tail:60})));if(w){yield* follow(w,pace(),false);boxedIn=0;return true}}boxedIn=0;return false}
function* fetch(p){
 state.cur=p;news=null
 if(p.state==='pile'&&tow.pan.g+p.guess>LIMIT&&tow.pan.g>20){if(pans.some(q=>!q.full&&q!==tow.pan)){if(!(yield* swap())){p.tries=(p.tries||0)+1;p.after=state.turns+3;if(p.tries>2){p.state='left';p.why='no way back with the full pan';version++}return}}else{p.state='left';p.why='no room in the bags';version++;return}}
 phase(1);state.what='Going to look';say('Something brown '+where_(p)+'. It goes closer, with the thing on its left.')
 if(!(p.state==='pile'&&beside(p)))for(let n=0;n<4;n++){
  const w=yield* passing(p);if(!w){
   p.tries=(p.tries||0)+1;p.after=state.turns+3
   if(p.tries>4){if(p.state==='maybe'&&p.decoy)p.state='no';else{p.state='left';p.why='no way to get the pan beside it'};version++;state.notes.push('NOWAY pile '+p.c.map(Math.round)+' r'+Math.round(p.r)+' robot '+sim.pose.map(Math.round)+' pan '+tow.pan.c.map(Math.round)+' '+Math.round(tow.pan.a)+' O '+obstacles(p).map(o=>o.map(Math.round)).join(' / '))}
   else{say('No way to get the pan beside this one from here. It tries again later, from another side.');yield* loosen()}
   return}
  const r=yield* follow(w,pace(),false);if(p.state==='no')return
  if(r==='ok'){if(w.then){say('Not enough room to pull past it. It goes out ahead and backs the pan in, like a trailer.');yield* backIn(w.then)}break}if(n===3){p.tries=(p.tries||0)+1;p.after=state.turns+3;if(p.tries>4){p.state='left';p.why='no way to get the pan beside it';version++};return}
 }
 if(p.state==='maybe'){const t=p;for(let k=0;k<3&&t.state==='maybe';k++){t.ev2+=1}yield* P3.wait(.3)}
 yield* rakeHere(p)
}
/** Is it already where the rake can draw it into the pan? */
const beside=p=>{const q=inPan(tow.pan,...p.c);return Math.abs(q[0]-6)<48&&q[1]>110&&q[1]<265&&p.r<100}
/** The pan stands beside the pile. Now the raking, and then back into the loop. */
function* rakeHere(p){
 phase(2);state.what='Letting go of the pan';say('The pan is beside it. It sits down, and the peg on its tail drops out of the loop.')
 if(tow.on){
  if(!roomToTurn(tow.pan.c,tow.pan.a*D,obstacles(p))){p.tries=(p.tries||0)+1;p.after=state.turns+3;if(p.tries>4){p.state='left';p.why='another thing lies too close to it';version++}yield* loosen();return}
  yield* letGo();yield* walkTo(panPose(415,0),80,8,5)}
 set.height=H;state.what='Turning round';yield* walkTo(panPose(400,60,180),85,20,14)
 if(p.state==='maybe')verdict(p);if(p.state!=='pile'){yield* takePan();return}
 if(tow.pan.g+p.guess>LIMIT*1.12){yield* takePan();return}                                 // looks heavier than it did from afar: the other pan first
 yield* stance(p)
 phase(3);state.what='Raking it in';say('A '+KINDS[p.kind].name+' one, about '+Math.round(p.guess/10)*10+' g by the look of it. On three feet, and the rake draws it into the pan.')
 p.c0=p.c.slice();p.g0=p.mass;const g0=tow.pan.g;p.tried=(p.tried||0)+1;yield* rakeIn(p);p.got=(p.got||0)+tow.pan.g-g0;tow.pan.used=true
 p.state='done';version++;p.left=lying(p).reduce((s,b)=>s+b.m,0);if(p.odd)p.photo=true
 const res=p.left+p.smearG;said(res<1.5?'Clean.':p.smearG>p.left?'A soft one: about '+Math.round(res)+' g sticks to the grass. That spot goes on the list for the hose.':'About '+Math.max(1,Math.round(res))+' g of crumbs stay down in the grass.',2.5)
 state.what='Taking the pan again';yield* takePan()
}
/** Stands where the rake's arc runs through the pile and into the pan. */
function* stance(p){const q=inPan(tow.pan,...p.c),hx=200+clamp(q[0],-22,32),hy=190+clamp(q[1]-215,0,24);aim0=tow.pan.a;pivot=ofPan(tow.pan,hx,hy);yield* walkTo(panPose(hx+HIPX,hy-HIPY,180),70,2.5,1.3)}
function* rakeTest(p){yield* walkTo(panPose(400,60,180),85,20,14);yield* height(H);yield* stance(p);yield* rakeIn(p)}
/** The pan back to its board by the path. */
function* park(P,why){
 const s=SLOTS[P.k];let home_=far(P.c,s)<45&&Math.abs(wrap(P.a))<10;for(let n=0;n<8&&!home_;n++){boxedIn=n>3?1:0;const w=yield* route([{to:[s[0]+PAN.bar,s[1],0],tail:320,skew:9},...[360,620].filter(B=>laneFree([s[0]+PAN.bar,s[1]],0,B,obstacles())).map(B=>({to:[s[0]+PAN.bar+B,s[1],0],tail:140,skew:32,back:[s[0]+PAN.bar,s[1],0],cost:B*2+250}))],6000);if(!w){if(!(yield* loosen(n%5))&&n>3){boxedIn=0;return false}continue}home_=(yield* follow(w,pace(),false))==='ok';if(home_&&w.then){yield* backIn(w.then);home_=far(P.c,s)<60&&Math.abs(wrap(P.a))<14}}
 boxedIn=0
 if(!home_)return false
 if(P.g<1){yield* letGo();yield* walkTo(panPose(430,0),70,12,8);yield* height(H);return true}                    // nothing in it: it only goes back to its board
 phase(6);state.what='Closing the bag';say('It sits down out of the loop, steps aside and stands up into the ring of the bag’s cord. Then it walks, and the bag draws shut.')
 yield* letGo();yield* walkTo(panPose(PAN.bar-PEG+12,0),50,3,2);yield* walkTo(panPose(PAN.bar-PEG+12,-50),50,2.5,1.5);yield* walkTo(panPose(PAN.bar-PEG,-50),40,2.2,1.2);yield* height(H);P.pull=true
 const a=sim.pose.slice();yield* walkTo(panPose(PAN.bar-PEG+330,-50),62,4,3);P.pull=false;P.cord=1;P.shut=1;yield* height(LOW);yield* walkTo(panPose(PAN.bar-PEG+385,-50),60,8,5);yield* height(H);P.full=true;return true
}
/** The next empty pan, if there is one. */
function nextPan(){const P=tow.pan,N=pans.find(q=>!q.full);if(!N)return false;P.stow=rake.stow||P.stow;tow.pan=N;rake.h=null;rake.stow=N.stow;N.used=true;return true}
function* swap(){
 phase(4);state.what='Taking the pan back';say(Math.round(tow.pan.g)+' g in the pan. With another one it would be too heavy to pull through long grass, so it goes back for an empty one.');state.trips++
 if(!(yield* park(tow.pan)))return false
 if(!nextPan())return false
 state.what='Fetching the other pan';phase(4);say('The next pan stands ready beside it.');yield* takePan();return true
}
function* clean(){
 state.busy=true;state.done=false;boxedIn=0;yield* recover_();
 if(state.home){yield* wipe();finish_();return}                                             // it was stopped on the mat: only that is still to do
 if(!tow.on&&tow.pan.full&&!nextPan()){state.home=true;yield* wipe();finish_();return}
 if(!tow.on){const c=state.cur;if(c&&c.state==='pile'&&c.m0&&beside(c)&&tow.pan.g<LIMIT)yield* rakeHere(c);else yield* takePan()}
 let stuck=0,round=1
 for(let guard=0;guard<260;guard++){
  if(rain.on)break
  let T=known().filter(p=>(p.after||0)<=state.turns);if(!T.length&&!points.length&&round>1)T=known();if(T.length){let b=null;for(const p of T){const s=far(p.c,sim.pose)+(p.state==='maybe'?0:120);if(!b||s<b.s)b={p,s}}yield* fetch(b.p);state.turns++;continue}
  while(points.length&&stale(points[0]))points.shift()
  if(!points.length){if(round>=2)break;round=2;second();if(!points.length&&!known().length)break;continue}
  phase(round>1?5:0);state.what=round>1?'Looking again':'Looking';say(round>1?'Back to the places it could not see well: long grass, and under the tree.':'Walking the lawn in lines, camera low. Long grass and leaves hide things, so it has to come close.')
  let w=null,k=0;for(;k<Math.min(points.length,8)&&!w;k++)w=yield* route([{to:points[k].p,tail:points[k].round>1?20:120}],k?1e9:4500);if(k>1)points.splice(0,k-1)
  if(!w){if(++stuck>6||!(yield* loosen()))points.shift();continue}
  const r=yield* follow(w,pace(),true);if(r==='ok'){points.shift();state.turns++}else if(r==='blocked'&&++stuck>14){points.shift()}
 }
 if(tow.on){state.what='Going back';say(rain.on?'It starts to rain. The job stops here, and the pan goes back.':'That was the last corner. Back to the path with the pan.');yield* park(tow.pan)}
 if(tow.on){state.notes.push('PARK FAILED robot '+sim.pose.map(Math.round)+' pan '+tow.pan.k+' '+tow.pan.c.map(Math.round)+' '+Math.round(tow.pan.a)+' O '+obstacles().map(o=>o.map(Math.round)).join(' / '));state.lost=true;yield* letGo();yield* walkTo(panPose(430,0),70,12,8);yield* height(H)}
 state.home=true;yield* wipe();finish_()
}
/** A second list of places: where a pile of ordinary height could still be hiding. */
function second(){const left=[];for(let x=-X+250;x<X-200;x+=250)for(let y=-Y+250;y<Y-150;y+=250){const q=quality(x,y,190);if(q<.62&&far([x,y],yard.tree)>210)left.push([x,y,q])}
 left.sort((a,b)=>a[2]-b[2]);const take=[];for(const l of left)if(take.length<7&&take.every(t=>far(t,l)>480))take.push(l)
 let at_=sim.pose.slice(0,2);while(take.length){take.sort((a,b)=>far(a,at_)-far(b,at_));const t=take.shift(),d=Math.atan2(t[1]-at_[1],t[0]-at_[0]);let best=null
  for(let k=0;k<16;k++){const a=d+(k%2?1:-1)*Math.ceil(k/2)*22.5*D,p=[t[0]-Math.cos(a)*560,t[1]-Math.sin(a)*560,a];if(Math.abs(p[0])<X-260&&p[1]<Y-250&&p[1]>-Y-200){best=p;break}}
  if(best){points.push({p:best,round:2});at_=t}}}
const MATT=[1660,-1960]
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
 const T=totals(),dirty=state.steps.some(s=>s.g>0);const wet=rain.on;state.busy=false;state.done=!wet;state.home=false;state.truth=!wet;state.what=wet?'Rain':'Done';phase(-1);lineT=0
 if(!wet)for(const p of piles)if(p.state==='pile'){p.state='left';p.why='no way to get the pan beside it'}
 const spots=real().filter(p=>p.state==='done'&&p.smearG+p.left>=1.5),left=piles.filter(p=>p.state==='left')
 say((wet?'Stopped by the rain after ':'Done in ')+clock(state.time)+'. '+T.picked+(T.picked===1?' pile':' piles')+' picked up, '+Math.round(T.inn)+' g in '+['no bag','one bag','two bags','three bags'][pans.filter(p=>p.g>1).length]+'. '+(spots.length?'Please rinse '+spots.length+(spots.length>1?' spots':' spot')+' with the hose: '+(spots.length>1?'they are':'it is')+' ringed in the picture. ':'')+(left.length?left.length+(left.length>1?' left where they were: ':' left where it was: ')+left[0].why+'. ':'')+(dirty?'There is a brown print on the mat: it trod in something. It stays outside until you have rinsed its feet.':'No brown prints on the mat.')+(wet?' The rest of the lawn waits for a dry day.':'')+(state.lost?' One pan still stands on the lawn, because it found no way back wide enough to pull it through.':'')+(T.inn>1?pans.filter(p=>p.g>1).length>1?' The bags are for you to put in the bin.':' The bag is for you to put in the bin.':''))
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
const dbg={};const audit={joints:0,pan:0,fence:0,panLog:[]}
app.tick=dt=>{
 tickNo++;const P=tow.pan
 if(tow.on){
  const g=pegNow(),d=[g[0]-P.c[0],g[1]-P.c[1]],l=hyp(...d)||1,c=[g[0]-d[0]/l*PAN.bar,g[1]-d[1]/l*PAN.bar],m=hyp(c[0]-P.c[0],c[1]-P.c[1])
  if(m>1e-4){P.c=c;P.a=Math.atan2(d[1],d[0])/D;P.z+=(land(...c)-P.z)*Math.min(1,dt*20);if(tickNo%4===0)carry(P)}
  const h=grassAt(...P.c),mu=h?.36+.0032*Math.max(0,h-36):.34;tow.slide+=(mu*(1+.06*Math.sin(P.c[0]*.05)*Math.sin(P.c[1]*.043))-tow.slide)*Math.min(1,dt*6);tow.force+=((m/dt>4?(PAN.own+P.g)*.00981*tow.slide:0)-tow.force)*Math.min(1,dt*8);tow.peak=Math.max(tow.peak,tow.force)
 }else tow.force*=1-Math.min(1,dt*8)
 if(raking){const blade=rake.at==='claw'?bladeNow():null;const f=ballsStep(moving,dt,blade);rake.load+=(f-rake.load)*Math.min(1,dt*12);for(const p of active)p.dirty=true;if(rake.at==='claw'&&tickNo%2===0)rake.W=shinNow()}
 for(const p of pans)if(p.pull)gather(p),p.cord=clamp((inPan(p,...sim.pose)[0]-(PAN.bar-PEG))/330,0,1),p.shut=p.cord
 footfalls();if(tow.on&&tickNo%10===0)dragged()
 dogStep(dt);if(dog.out&&dogShape)dogMove(dt)
 if(state.busy){state.time+=dt;if(tickNo%36===0)lookNow(36*dt)}
 if(lineT>0&&(lineT-=dt)<=0&&lineNext){const t=lineNext;lineNext='';say(t)}
 if(tickNo%24===0){if(sim.bad.some(b=>b))audit.joints++;const b=sim.pose,c=sim.feet.some((f,i)=>!sim.air[i]&&!(sim.arm&&sim.arm.leg===i)&&pans.some(p=>overPan(p,...inPan(p,f[0],f[1]),6)));if(c){audit.pan++;if(audit.panLog.length<4&&audit.panLog[audit.panLog.length-1]!==state.what)audit.panLog.push(state.what)}if(sim.feet.some(f=>Math.abs(f[0])>X+130||f[1]>Y+130||f[1]<PATH-300))audit.fence++}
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
 P3.run(null);raking=false;active.clear();moving.length=0;Object.assign(state,{busy:false,time:0,what:'Waiting',found:0,false:0,maybes:0,pulls:0,steps:[],over:0,done:false,dirty:[0,0,0,0],trips:0,turns:0,lost:false,home:false,dogs:0,truth:false,cur:null,stage:-1});Object.assign(audit,{joints:0,pan:0,fence:0,panLog:[]});state.notes=[];dog.out=false;rain.on=false;mat.prints=[];mat.dirty=true;lineT=0
 freshPans();newYard(s);freshPans();lay();set.height=H;const P=pans[0];P3.teleport(P.c[0]+PAN.bar-PEG,P.c[1],0);sim.h=H;tow.on=true
}
// ---- what it looks like
const yardThings=[],pileThings=[],shiftBy=(g,x,y,z)=>P3.moved(g,move(x,y,z))
const quad4=(c,a,l,w,tip=.2,roll=0)=>{const d=cs(a),s=[-d[1],d[0]];return {p:[c[0]-d[0]*l,c[1]-d[1]*l,c[2],c[0]-s[0]*w,c[1]-s[1]*w,c[2]+l*tip+roll,c[0]+d[0]*l,c[1]+d[1]*l,c[2]+l*tip*.6,c[0]+s[0]*w,c[1]+s[1]*w,c[2]+l*tip-roll],i:[0,1,2,0,2,3]}}
/** Many little shapes in one, quicker than merge for thousands. */
function heap(){const P=[],I=[];return {P,I,add(g){const o=P.length/3;for(const v of g.p)P.push(v);for(const v of g.i)I.push(v+o)},get g(){return {p:P,i:I}}}}

// grass: one triangle a blade, dark at its foot, in tiles so that only the tiles under the pan are written again
const TX=4,TY=3,TW=2*X/TX,TH=2*Y/TY,NB=9000,tiles=[],TONES=['#5f8c3a','#6f9b43','#82ab50']
let bladeCount=0
function sow(){
 for(const t of tiles)drop(t.obj);tiles.length=0;bladeCount=0;const s=scene.sun,sl=hyp(s[0],s[1])||1,nx=-s[1]/sl*.9,ny=s[0]/sl*.9
 for(let j=0;j<TY;j++)for(let i=0;i<TX;i++){
  const n=NB,t={x:-X+i*TW,y:-Y+j*TH,n,b:new Float32Array(n*8),p:[],obj:[],dirty:true,ch:[]}
  for(let k=0;k<n;k++){const o=k*8,b=t.b;b[o]=t.x+rnd()*TW;b[o+1]=t.y+rnd()*TH;const g=grassAt(b[o],b[o+1]);b[o+2]=land(b[o],b[o+1])-1;b[o+3]=g*span(.62,1.12);b[o+4]=span(0,6.283);b[o+5]=span(.05,.55);b[o+6]=far([b[o],b[o+1]],yard.tree)<yard.treeR?1:0;b[o+7]=0}
  for(let s=0;s<3;s++)t.p.push(new Float32Array(n/3*9))
  for(const p of piles)if(Math.abs(p.c[0]-t.x-TW/2)<TW&&Math.abs(p.c[1]-t.y-TH/2)<TH)for(let k=0;k<n;k++){const o=k*8,d=hyp(t.b[o]-p.c[0],t.b[o+1]-p.c[1]);if(d<p.r*.85){t.b[o+6]=.72;t.b[o+7]=Math.atan2(t.b[o+1]-p.c[1],t.b[o]-p.c[0])}else if(d<p.r+26)t.b[o+6]=Math.max(t.b[o+6],.3)}
  for(let k=0;k<n;k++)bend(t,k)
  for(let s=0;s<3;s++){const N=new Float32Array(n/3*9);for(let k=0;k<n/3;k++){const u=(rnd()-.5)*.44,v=(rnd()-.5)*.44;N.set([nx*.22,ny*.22,.9,nx*.22,ny*.22,.9,u,v,1],k*9)}t.obj.push(put({p:t.p[s],n:N,i:[...Array(n/3*3).keys()]},{color:TONES[s],mat:'blade',cast:false,dynamic:true}))}t.dirty=false;tiles.push(t);bladeCount+=n
 }
}
function bend(t,k){const o=k*8,b=t.b,q=t.p[k%3],w=(k/3|0)*9,pr=b[o+6],h=b[o+3]*(1-.88*pr),a=b[o+4],c=Math.cos(a),s=Math.sin(a),l=b[o+3]*(b[o+5]*(1-pr)),m=b[o+3]*pr*.75,W=2.3;q[w]=b[o]-s*W;q[w+1]=b[o+1]+c*W;q[w+2]=b[o+2];q[w+3]=b[o]+s*W;q[w+4]=b[o+1]-c*W;q[w+5]=b[o+2];q[w+6]=b[o]+c*l+Math.cos(b[o+7])*m;q[w+7]=b[o+1]+s*l+Math.sin(b[o+7])*m;q[w+8]=b[o+2]+h}
const tilesNear=(c,r)=>tiles.filter(t=>c[0]>t.x-r&&c[0]<t.x+TW+r&&c[1]>t.y-r&&c[1]<t.y+TH+r)
/** The pan lays the grass flat; behind it, it comes up again only half way, so that you see where it went. */
let lastC=[1e9,0]
function trample(){
 const P=tow.pan;if(far(P.c,lastC)>5&&P.c[1]>-Y-200){lastC=P.c.slice();const a=(P.a+180)*D
  for(const t of tilesNear(P.c,330)){let any=false;for(let k=0;k<t.n;k++){const o=k*8,x=t.b[o]-P.c[0],y=t.b[o+1]-P.c[1];if(x*x+y*y>108900)continue;const q=inPan(P,t.b[o],t.b[o+1]);if(overPan(P,...q,3)){if(t.b[o+6]<1){t.b[o+6]=1;t.b[o+7]=a;t.ch.push(k);any=true}}else if(t.b[o+6]>.42&&t.b[o+7]===a||t.b[o+6]===1){t.b[o+6]=Math.max(.4,t.b[o+6]-.12);t.ch.push(k);any=true}}if(any)t.dirty=true}}
 if(raking&&rake.at==='claw'){const b=bladeNow();if(b.z<land(...b.c)+16){const a=Math.atan2(b.n[1],b.n[0]);for(const t of tilesNear(b.c,70)){for(let k=0;k<t.n;k++){const o=k*8,x=t.b[o]-b.c[0],y=t.b[o+1]-b.c[1],u=x*b.u[0]+y*b.u[1],v=x*b.n[0]+y*b.n[1];if(Math.abs(u)<BL&&Math.abs(v)<14&&t.b[o+6]<.9){t.b[o+6]=.45;t.b[o+7]=a;t.ch.push(k);t.dirty=true}}}}}
 for(const t of tiles)if(t.dirty){t.dirty=false;for(const k of t.ch)bend(t,k);t.ch.length=0;t.obj.forEach((o,s)=>refresh(o.mesh,{p:t.p[s]}))}
}

// the pieces: a smooth skin round each unbroken row of balls
function pileMesh(p,leaves){
 const P_=[],I=[],S=8,shown=b=>b.on&&!(b.at.startsWith('pan')&&pans[+b.at[3]].shut>.62)
 if(leaves){for(const b of p.balls)if(b.leaf&&shown(b)){const q=quad4([b.x,b.y,b.z],b.turn/D,26,14,.22,3),o=P_.length/3;P_.push(...q.p);I.push(...q.i.map(v=>v+o))}return {p:P_,i:I}}
 const cut=new Set();for(const l of p.links)if(!l.far&&l.gone)cut.add(l.b)
 const tubeOf=run_=>{
  const n=run_.length,pt=run_.map(b=>[b.x,b.y,b.z]),dir=(i,j)=>n>1?P3.norm(P3.sub(pt[j],pt[i])):[Math.cos(run_[0].m*9),Math.sin(run_[0].m*9),.1],d0=dir(0,Math.min(1,n-1)),d1=dir(Math.max(0,n-2),n-1),R=[]
  const f=run_[0].flat||1,r0=run_[0].r,r1=run_[n-1].r;R.push([P3.add(pt[0],P3.mulS(d0,-r0*.98)),r0*.2,d0],[P3.add(pt[0],P3.mulS(d0,-r0*.66)),r0*.74,d0]);for(let k=0;k<n;k++){R.push([pt[k],run_[k].r*(1+.05*Math.sin(k*2.1+run_[k].m)),k?dir(k-1,Math.min(n-1,k+1)):d0]);if(k<n-1)R.push([mix(pt[k],pt[k+1],.5),(run_[k].r+run_[k+1].r)*.47,dir(k,k+1)])}
  R.push([P3.add(pt[n-1],P3.mulS(d1,r1*.66)),r1*.7,d1],[P3.add(pt[n-1],P3.mulS(d1,r1*1.05)),r1*.12,d1]);const base=P_.length/3
  for(const [c,r,d] of R){let u=P3.cross(d,[0,0,1]);u=P3.len(u)<.05?[1,0,0]:P3.norm(u);const v=P3.cross(u,d);for(let j=0;j<S;j++){const a=j/S*TAU,k=Math.cos(a)*r,h=Math.sin(a)*r;P_.push(c[0]+u[0]*k+v[0]*h,c[1]+u[1]*k+v[1]*h,c[2]+(u[2]*k+v[2]*h)*f)}}
  for(let k=0;k<R.length-1;k++)for(let j=0;j<S;j++){const a=base+k*S+j,b=base+k*S+(j+1)%S;I.push(a,b,a+S,b,b+S,a+S)}
 }
 let run_=[];for(const b of p.balls){if(b.leaf||!shown(b))continue;if(b.crumb){const o=P_.length/3,r=b.r*1.1;P_.push(b.x-r,b.y,b.z,b.x+r,b.y,b.z,b.x,b.y-r,b.z,b.x,b.y+r,b.z,b.x,b.y,b.z-r*.8,b.x,b.y,b.z+r*.8);for(const f of [0,2,5,2,1,5,1,3,5,3,0,5,2,0,4,1,2,4,3,1,4,0,3,4])I.push(o+f);continue}
  if(run_.length&&(run_[0].piece!==b.piece||cut.has(b))){tubeOf(run_);run_=[]}run_.push(b)}
 if(run_.length)tubeOf(run_)
 return {p:P_,i:I}
}
const skin_=g=>({p:g.p,n:P3.normals(g.p,g.i),i:g.i})
function showPiles(all){
 for(const p of piles){if(!p.dirty&&!all)continue;p.dirty=false;if(!p.obj)continue;refresh(p.obj.mesh,skin_(pileMesh(p)));if(p.cover){const g=pileMesh(p,true);refresh(p.leafObj.mesh,{p:g.p,i:g.i})}}
 if(stain.dirty&&stain.obj){stain.dirty=false;const h=heap();for(const p of piles)for(const s of p.smear){const z=land(s.x,s.y),n=Math.min(4,1+Math.round(s.g*4));for(let k=0;k<n;k++){const a=(s.t*7+k*2.4),r=2+k*2,x=s.x+Math.cos(a)*r,y=s.y+Math.sin(a)*r,q=13+7*Math.sin(k*5+s.t*9);h.add({p:[x-3.2,y,z,x+3.2,y,z,x+Math.cos(a)*9,y+Math.sin(a)*9,z+q],i:[0,1,2]})}}refresh(stain.obj.mesh,h.P.length?h.g:{p:[0,0,-99,1,0,-99,0,1,-99],i:[0,1,2]})}
}

// the pan, its bag, its cord, the rake
const kit=pans.map(()=>({}))
const EYE=[PAN.bar,-50,23]
function bagMesh(t){                                       // t: 0 lies open in the pan, 1 drawn shut
 const P_=[],I=[],M=12,N=36,e=SOFT(clamp(t,0,1))
 for(let k=0;k<=M;k++)for(let j=0;j<N;j++){
  const a=j/N*TAU,c=Math.cos(a),s=Math.sin(a),f=1/Math.max(Math.abs(c),Math.abs(s)),q=Math.min(f,1.36),r=k/M
  // open: over the floor, up three walls and folded over their edge; on the fourth side flat over the lip
  const lip=s>0&&Math.abs(s)>Math.abs(c)*.999?1:0,o=clamp(r/.62,0,1);let x=c*q*98*o,y=16+s*q*(s>0?104:106)*o,z=PAN.floor+1.4
  if(!lip){const w=clamp((r-.62)/.26,0,1),d=clamp((r-.88)/.12,0,1);z+=w*36-d*13;const k2=1+d*.115;x*=k2;y=16+(y-16)*k2}else{y=Math.min(y,16+104*Math.min(1,r*1.25));z=panFloor(y)+1.4;if(r>.9)z=1}
  z+=1.1*Math.sin(j*5.1+k*2.3)*(r<.6?.5:1)
  // shut: a pouch with a neck
  const R_=r<.8?88*Math.sin(Math.min(1,r/.5)*Math.PI/2)*(1-.88*clamp((r-.45)/.35,0,1)**1.5):11+34*(r-.8),W=1+.09*Math.sin(j*TAU/6)+.05*Math.sin(j*TAU/3.6+k),X_=c*R_*W,Y_=10+s*R_*W,Z_=r<.5?9+34*(r/.5)**2.6:r<.8?43+62*(r-.5)/.3:105+95*(r-.8)
  P_.push(x+(X_-x)*e,y+(Y_-y)*e,z+(Z_-z)*e)
 }
 for(let k=0;k<M;k++)for(let j=0;j<N;j++){const a=k*N+j,b=k*N+(j+1)%N;I.push(a,a+N,b,b,a+N,b+N)}
 return {p:P_,n:P3.normals(P_,I),i:I}
}
function buildKit(){
 const wallX=x=>{const z0=0,z=PAN.wall,o=x>0?1:-1,y0=PAN.y0-2,y1=PAN.y1-30,P_=[x,y0,z0,x,y1,z0,x,y1,12,x,y1-34,z,x,y0,z],Q=P_.map((v,k)=>k%3===0?v+o*3.5:v),I=[];const n=5;for(let k=1;k<n-1;k++)I.push(0,k,k+1,n,n+k+1,n+k);for(let k=0;k<n;k++){const l=(k+1)%n;I.push(k,l,n+k,l,n+l,n+k)}return {p:[...P_,...Q],i:I}}
 for(const P of pans){
  const K=kit[P.k];K.parts=[]
  const add=(g,o)=>{const m=put(g,o);K.parts.push(m);return m}
  const lipB={p:[-101,PAN.y1-32,0,101,PAN.y1-32,0,101,PAN.y1,0,-101,PAN.y1,0,-101,PAN.y1-32,PAN.floor-.6,101,PAN.y1-32,PAN.floor-.6],i:[0,2,1,0,3,2,4,5,2,4,2,3,0,1,5,0,5,4,1,2,5,0,4,3]}
  add(merge([box([-103,PAN.y0-3,0],[103,PAN.y1-32,PAN.floor-1]),wallX(101),wallX(-101),box([-104,PAN.y0-4,0],[104,PAN.y0-.5,PAN.wall]),lipB]),{color:'#f0b429',mat:'plastic'})
  add(tube([[103,PAN.y1-64,PAN.wall],[103,PAN.y0-2,PAN.wall],[-103,PAN.y0-2,PAN.wall],[-103,PAN.y1-64,PAN.wall]],3.4,8),{color:'#e2a01c',mat:'plastic'})
  add(merge([tube([[103,-34,9],[150,-12,16],[PAN.bar-10,-1,24]],3,7),tube([[103,34,9],[150,12,16],[PAN.bar-10,1,24]],3,7),ring([PAN.bar,0,24],10,2.6,[0,0,1],18),tube([[103,-70,20],[140,-58,24],[PAN.bar-10,-50,23]],1.8,6)]),{color:'#4a4f52',mat:'iron'})
  K.eye=put(ring([0,0,0],9.5,2.8,[0,0,1],18),{color:'#d8412f',mat:'gloss'});K.cord=put(tube([[0,0,0],[1,0,0]],1.6,5),{color:'#d8412f',dynamic:true,cast:false})
  K.bag=put(bagMesh(0),{color:'#cfe3a8',mat:'plastic',rough:.36,dynamic:true});K.bagAt=0;K.parts.push(K.bag)
  // the rake: handle with a grip for the claw, a hinge, and a head with 13 tines
  K.rod=put(merge([tube([[96,0,3],[HINGE[0]-6,0,HINGE[2]]],4,10)]),{color:'#c9a06a',mat:'rawwood',grain:[.004,.05,.05]});K.grip=put(merge([tube([[56,0,1],[62,0,1],[98,0,3],[102,0,3]],7,12)]),{color:'#3b4246',mat:'rubber'})
  const tines=[];for(let k=-6;k<=6;k++)tines.push(tube([[k*9,0,0],[k*9,1,-TINE*.55],[k*9,5,-TINE+1]],1.7,5));for(const s of [1,-1])tines.push(tube([[s*BL,0,-4],[s*BL,12,-TINE*.5],[s*(BL-2),17,-TINE+1]],1.9,5),tube([[s*54,0,-3],[s*BL,0,-4]],2.4,5))
  K.head=put(merge([roundBox([-BL,-4.5,-5],[BL,4.5,5],3,2),cylinder([0,-8,0],[0,8,0],5.5,10)]),{color:'#ef7d2d',mat:'plastic'});K.tines=put(merge(tines),{color:'#50575b',mat:'steel',rough:.4})
  // its fork on the edge of the pan, where the handle crosses the wall
  const m=stowKept,a=at(m,[70,0,3]),b=at(m,HINGE),t=clamp((103-b[0])/((a[0]-b[0])||1),0,1),c=mix(b,a,t);add(merge([tube([[103,c[1],40],[103,c[1],c[2]-9]],3,7),tube([[103,c[1]-9,c[2]+7],[103,c[1]-6,c[2]-5],[103,c[1],c[2]-9],[103,c[1]+6,c[2]-5],[103,c[1]+9,c[2]+7]],2.6,7)]),{color:'#4a4f52',mat:'iron'})
  // the board it parks on, its edge up at the front so that the pan stays when the cord is pulled
  const s=SLOTS[P.k];if(live){Q.piece({at:[s[0],s[1],0]},to=>{const w=a=>Q.wood('#9a7650',a,'board');to(w(Q.X),roundBox([-135,-125,-6],[128,-34,-1],1,1),roundBox([-135,-32,-6],[128,58,-1],1,1),roundBox([-135,60,-6],[128,150,-1],1,1));to(w(Q.Y),roundBox([108,-118,-2],[122,-22,9],2,1),roundBox([108,40,-2],[122,118,9],2,1));to(Q.M.steel,...[-110,95].flatMap(x=>[-80,13,105].map(y=>Q.disc(x,y,-.7,4,8))))})}
 }
 K_peg=put(merge([roundBox([-152,-7,-30],[-70,7,-22],3,2),roundBox([-84,-9,-28],[-70,9,14],3,2),cylinder([PEG,0,-26],[PEG,0,-7],5,12)]),{color:'#33383b',mat:'plastic'})
 K_foot=[0,1,2,3].map(()=>put(cushion([0,0,0],[9,9,6],1,1,7),{color:'#6b4f38',mat:'earth',cast:false}))
}
let K_peg=null,K_foot=[]
function showKit(dt){
 const B=P3.robotBase();K_peg.model=B;if(rake.blend>0)rake.blend=Math.max(0,rake.blend-dt/.2)
 for(const P of pans){
  const K=kit[P.k],F=panFrame(P);for(const m of K.parts)m.model=F
  if(Math.abs(K.bagAt-P.shut)>.01){K.bagAt=P.shut;refresh(K.bag.mesh,bagMesh(P.shut));for(const b of P.balls)b.p.dirty=true}
  const mine=P===tow.pan,e=P.pull?at(B,[PEG,0,-19]):P.cord>0?at(F,[PAN.bar+330*P.cord,-50,6]):at(F,EYE),from=at(F,P.shut>.05?mix([100,-60,30],[14,8,104],SOFT(P.shut)):[103,-66,34]);K.eye.model=move(...e)
  refresh(K.cord.mesh,tube([from,P.cord>0?mix(from,e,.5).map((v,k)=>k===2?v-(P.pull?2:10):v):at(F,[140,-58,24]),e],1.6,5))
  let W=mine&&rake.at==='claw'?shinNow():mul(F,(mine?rake.stow:P.stow)||stowKept);if(mine&&rake.at==='claw'&&rake.blend>0&&rake.from){const k=SOFT(rake.blend);W=W.map((v,j)=>v+(rake.from[j]-v)*k)}if(mine&&rake.at!=='claw')rake.W=W
  K.rod.model=K.grip.model=W;const h=at(W,HINGE),l=hyp(W[0],W[1])||1,u=[W[0]/l,W[1]/l];K.head.model=K.tines.model=[u[0],u[1],0,0,-u[1],u[0],0,0,0,0,1,0,h[0],h[1],h[2],1]
 }
 K_foot.forEach((o,i)=>{const g=state.dirty[i];o.visible=g>.05;if(o.visible){const f=sim.q[i],q=at(mul(B,frames(i,f)[2]),foot[i].p),s=clamp(.5+g*.1,.4,1.25);o.model=[s,0,0,0,0,s,0,0,0,0,s,0,q[0],q[1],q[2]+3,1]}})
}

// everything that is the same in every yard
function dressAlways(){
 if(!live){mat.obj=put(null);buildKit();return}
 const first=scene.objects.length,HY=-3192,nh=e=>e[1]>Y+120,wh=e=>e[0]<-X-60,eh=e=>e[0]>X+60,sh=e=>e[1]<-3000,ph=e=>e[1]>-Y-10
 YD.backdrop({c:[0,-300],seed:12,clouds:9})
 // paving, and the board that keeps the lawn's edge
 YD.paving({x0:-3300,y0:HY-8,x1:3300,y1:-Y-6,z:-4,w:396,l:520,seed:7,moss:.5,tuft:8,colors:['#c6bba7','#b9ae9a','#d0c5b0','#beb29b']})
 put(roundBox([-3300,-Y-5,-30],[3300,-Y+3,1],2,1),{...Q.wood('#94785a',Q.X,'board'),cast:false});Q.piece({cast:false},to=>{to(Q.wood('#94785a',Q.X,'board'),roundBox([-X-2,Y+1,-12],[X+2,Y+9,20],3,1));to(Q.wood('#94785a',Q.Y,'board'),roundBox([-X-9,-Y,-12],[-X-1,Y+9,20],3,1),roundBox([X+1,-Y,-12],[X+9,Y+9,20],3,1))})
 // soil along the fences; the strip beside the lawn stays free, the plants stand close to the boards
 const strip=(x0,y0,x1,y1)=>{put(Q.sheet(Math.round((x1-x0)/45),Math.round((y1-y0)/45),(u,v)=>{const x=x0+(x1-x0)*u,y=y0+(y1-y0)*v;return [x,y,3+3*(YD.noise(x/50,y/50)-.5)]}),{color:'#5d4433',mat:'earth',cast:false});YD.clods({x0,y0,x1,y1,z:()=>3,n:Math.round((x1-x0)*(y1-y0)/3000),r:[3,8],color:'#584030',seed:Math.round(x1+9e3)})}
 strip(-X-175,Y+8,X+175,Y+225);strip(-X-175,-Y,-X-8,Y+8);strip(X+8,-Y,X+175,Y+8)
 {const q=Q.randoms(21),K=[['lavender',{h:250}],['daisy',{h:270}],['salvia',{h:300}],['hosta',{h:125}],['fescue',{h:210}],['rose',{h:400,color:'#d97586'}],['daisy',{h:240,color:'#f1c84a',eye:'#7a4a22'}],['tulip',{h:270,color:'#d9583f'}]],N=[],W=[],E=[];let k=0;for(let x=-X+30;x<X;x+=150*(.8+.5*q()),k++){const [f,o]=K[Math.floor(q()*K.length)];N.push([f,x,Y+172+12*q(),4,o])}for(let y=-Y+330;y<Y-60;y+=290*(.8+.5*q())){const a=K[Math.floor(q()*5)],b=K[Math.floor(q()*5)];W.push([a[0],-X-136-8*q(),y,4,{...a[1],h:a[1].h*.85}]);E.push([b[0],X+136+8*q(),y+90,4,{...b[1],h:b[1].h*.85}])}
  YD.flora(N,{seed:31,hide:nh,cast:false});YD.flora(W,{seed:32,hide:wh,cast:false});YD.flora(E,{seed:33,hide:eh,cast:false})}
 // fences, a hedge and trees beyond them
 const oak='#a98c68';YD.fence({from:[2496,1846],to:[-2496,1846],h:1020,color:oak,seed:3,hide:nh});YD.fence({from:[-2496,1846],to:[-2496,-Y+20],h:1020,color:oak,seed:4,hide:wh});YD.fence({from:[2496,-Y+20],to:[2496,1846],h:1020,color:oak,seed:5,hide:eh})
 YD.fence({runs:[[[3331,-Y+41],[2496,-Y+41]],[[-2496,-Y+41],[-3331,-Y+41]]],h:1020,color:oak,seed:6,hide:ph});YD.fence({from:[-3331,-Y+41],to:[-3331,HY],h:1020,color:oak,seed:7,hide:e=>e[0]<-3250});YD.fence({from:[3331,HY],to:[3331,-Y+41],h:1020,color:oak,seed:8,hide:e=>e[0]>3250})
 YD.hedge({x0:-3400,y0:2250,x1:3400,y1:2700,h:1420,s:88,seed:4,hide:nh,cast:false})
 YD.farTrees({list:[[-2700,3600,3300,1100],[-600,4100,3000,1000],[1500,3700,3500,1200],[3500,3300,2900,950]],seed:4,hide:nh});YD.farTrees({list:[[-4300,1500,3200,1050],[-4600,-500,3500,1150],[-4400,-2500,2900,950]],seed:5,hide:e=>e[0]<-3250});YD.farTrees({list:[[4400,1300,3400,1100],[4700,-700,3000,1000],[4400,-2700,3300,1100]],seed:6,hide:e=>e[0]>3250});YD.farTrees({list:[[-2500,-5600,3200,1050],[300,-6000,3500,1150],[2900,-5500,3000,1000]],seed:7,hide:e=>e[1]<-3700})
 // the house: boards on a foot of bricks, the back door with its step, two windows
 const flip=(L,y)=>{for(const o of L)o.model=mul(mul(move(0,y,0),turnZ(180)),o.model)}
 flip(YD.house({at:[0,0,0],x0:-3300,x1:3300,h:2700,color:'#dbe2df',plinth:236,seed:6,hide:sh,pipe:-3080,openings:[{kind:'door',x:-1600,z:96,w:760,h:1960,color:'#c06a45'},{x:1600,z:930,w:1240,h:1060,bars:3,shutters:null,box:true},{x:-250,z:930,w:860,h:1060}]}),HY-28)
 flip(YD.steps({at:[-1600,8,-4],w:1008,n:1,d:240,h:99,hide:sh}),HY);flip(YD.lantern({at:[-2110,-14,1620],hide:sh,on:true}),HY-28)
 // things by the house wall, beyond the way to the bin and the mats
 {const at0=scene.objects.length;YD.bench({at:[-380,-2960,-4],turn:180,w:1150,hide:sh});Q.plant({at:[930,-2990,-4],h:860,r:135,kind:'olive',color:'#b8754f',seed:3,hide:sh});Q.plant({at:[2330,-3000,-4],h:520,r:120,kind:'fern',color:'#c9c2b4',potMat:'ceramic',seed:5,hide:sh});Q.plant({at:[2640,-2960,-4],h:1000,r:140,kind:'fig',color:'#b8754f',seed:6,hide:sh});YD.wateringCan({at:[-1250,-2960,-4],turn:20,color:'#6f8f88',hide:sh})
  // the dog's water bowl beside the door
  Q.piece({at:[930,-2700,-4],hide:sh},to=>{to({color:'#4f7f96',mat:'ceramic'},Q.lathe(0,0,[[0,0],[112,0],[116,3],[98,62],[94,66],[89,62],[84,20],[0,16]],40));to({color:'#9cc0cb',mat:'glass',rough:.06},Q.disc(0,0,48,87,32))});void at0}
 // the bin: a wheeled one, its lid shut
 {const bx=-2660,by=-2010,loft=(R,cap=true)=>{const p=[],i=[],m=7,n=4*m;R.forEach(([hx,y0,y1,z,c],k)=>{const cy=(y0+y1)/2,hy=(y1-y0)/2;for(let e=0;e<4;e++)for(let j=0;j<m;j++){const a=(e+j/(m-1))*Math.PI/2;p.push((e===0||e===3?1:-1)*(hx-c)+Math.cos(a)*c,cy+(e<2?1:-1)*(hy-c)+Math.sin(a)*c,z)}if(k)for(let j=0;j<n;j++){const a=(k-1)*n+j,b=(k-1)*n+(j+1)%n;i.push(a,b,b+n,a,b+n,a+n)}});if(cap)for(const [o,s] of [[0,-1],[(R.length-1)*n,1]])for(let j=1;j<n-1;j++)s>0?i.push(o,o+j,o+j+1):i.push(o,o+j+1,o+j);return {p,i}}
  Q.piece({at:[bx,by,-4]},to=>{const g={color:'#47705a',mat:'plastic',rough:.5};to(g,loft([[146,-166,166,24,18],[150,-170,170,34,22],[186,-211,211,610,26],[186,-211,211,626,26]]),loft([[202,-228,228,600,30],[204,-230,230,606,30],[204,-230,230,626,30]]),...[-84,-28,28,84].map(x=>({p:[x-7,-178,90,x+7,-178,90,x+8,-222,560,x-8,-222,560,x-4,-186,90,x+4,-186,90,x+5,-230,560,x-5,-230,560],i:[4,5,6,4,6,7,0,4,7,0,7,3,5,1,2,5,2,6,3,7,6,3,6,2]})))
   to({color:'#3b5f4c',mat:'plastic',rough:.45},loft([[206,-240,222,630,30],[208,-242,224,636,30],[208,-242,224,650,30],[196,-228,212,674,34],[150,-180,170,692,40],[60,-80,70,698,30]]),tube([[-150,226,640],[-150,268,668],[150,268,668],[150,226,640]],11,9))
   to({color:'#2b2f31',mat:'rubber'},...[-1,1].map(s=>P3.moved(Q.lathe(0,0,[[30,-26],[58,-26],[64,-20],[64,20],[58,26],[30,26]],26),mul(move(s*168,150,66),turnY_(90)))));to({color:'#9da3a3',mat:'steel'},...[-1,1].map(s=>cylinder([s*120,150,66],[s*199,150,66],12,12)))
   to({color:'#f2efe4',mat:'paper'},roundBox([-72,-219.5,392],[72,-216,508],4,1));to({color:'#47705a',mat:'paper'},...[[-52,40,486,10],[-52,20,456,6],[-52,30,436,6],[-52,-4,416,6]].map(([a,b,z,h])=>box([a,-220.4,z-h],[b,-219,z])))})}
 // the hose on the ground
 {const h=[];for(let k=0;k<5;k++)h.push(ring([-2560+3*(k%2),-2720,14+k*19],150-(k%2)*16,10,[0,0,1],40));h.push(tube([[-2410,-2720,14],[-2370,-2670,10],[-2330,-2645,8],[-2290,-2648,8],[-2250,-2660,8]],10,10));put(merge(h),{color:'#3f7f62',mat:'rubber',rough:.55});put(merge([cylinder([-2256,-2659,8],[-2214,-2665,9],13,14),cylinder([-2214,-2665,9],[-2170,-2672,10],8,12),ring([-2214,-2665,9],12,3,[.99,-.14,0],16)]),{...Q.M.brass})}
 // the brush mat for its feet
 Q.rug({x0:MATT[0]-262,y0:MATT[1]-202,x1:MATT[0]+262,y1:MATT[1]+202,z:-3.9,t:5,style:'border',c:['#c2ad86','#56645c','#8d7a5a'],fringe:false});mat.obj=put({p:[0,0,-99,1,0,-99,0,1,-99],i:[0,1,2]},{color:'#8a6a48',cast:false,mat:'flat',dynamic:true})
 YD.pack(first);buildKit()
}
const turnY_=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]}
const look={}
/** What changes from yard to yard. */
function dress(){
 if(!look.done){look.done=true;dressAlways()}
 drop(yardThings);drop(pileThings);if(!live)return;sow();const first=scene.objects.length,q=Q.randoms(yard.seed%99991+1),sp=(a,b)=>a+(b-a)*q(),T=yard.tree
 YD.turf({x0:-X-2,y0:-Y+3,x1:X+2,y1:Y+2,z:land,dz:-1.5,step:77,color:'#546f37'})
 // the tree, turning to autumn
 YD.tree({at:T,r:yard.treeR*.86,flare:1.16,h:1520,R:1020,H:1250,leaves:6200,s:84,seed:yard.seed%40+1,color:'#7f6a55',tones:['#5b8038','#7c9c48','#c99a3e','#a3ab4f'],hide:e=>e[2]>1500||far(e,T)<1150&&e[2]>800})
 // fallen leaves: lobed, curled, in three colours
 {const L_=[[],[],[]],one=(x,y,z,l)=>{const a=sp(0,6.283),d=[Math.cos(a),Math.sin(a),sp(-.05,.3)];return Q.leaf([x-d[0]*l/2,y-d[1]*l/2,z],P3.norm(d),l,l*.62,sp(0,.3),sp(-.2,.45),4)}
  for(let k=0;k<320;k++){const a=sp(0,6.283),d=yard.treeR+Math.abs(sp(-1,1)*q())*820+sp(0,60),x=T[0]+Math.cos(a)*d,y=T[1]+Math.sin(a)*d;if(Math.abs(x)>X-10||y>Y-10||y<-Y)continue;L_[k%3].push(one(x,y,land(x,y)+grassAt(x,y)*sp(.4,.85),sp(36,54)))}
  for(const d of decoys)if(d.kindNo===0)for(let k=0;k<11;k++)L_[k%3].push(one(d.c[0]+sp(-34,34),d.c[1]+sp(-34,34),land(...d.c)+sp(12,30),sp(42,58)))
  L_.forEach((g,k)=>g.length&&put(merge(g),{color:['#d2963a','#bf6f2c','#dcb552'][k],mat:'leaf'}))}
 // what only looks like a pile from afar: sticks, cones, bare earth
 for(const d of decoys){const z=land(...d.c),c=cs(d.a),at_=(u,v,h)=>[d.c[0]+c[0]*u-c[1]*v,d.c[1]+c[1]*u+c[0]*v,z+h]
  if(d.kindNo===1)put(merge([tube([at_(-120,0,16),at_(-50,-8,20),at_(0,-12,22),at_(55,-4,19),at_(110,0,15)],7,8),tube([at_(-20,-10,21),at_(14,16,26),at_(40,34,24)],3.6,6),...[-70,20,74].map(u=>cushion(at_(u,-7,21),[8.5,8.5,8],1,1,6))]),{color:'#7c6249',mat:'bark',grain:[.05,.05,.05]})
  if(d.kindNo===2){const g=[cushion([d.c[0],d.c[1],z+17],[12,12,22],1,1,8)];for(let k=0;k<52;k++){const u=k/52,a=k*2.4,R=15*Math.sin(Math.PI*(.12+.80*u))**.7,h=z-4+42*u,x=d.c[0]+Math.cos(a)*R,y=d.c[1]+Math.sin(a)*R;g.push(Q.leaf([d.c[0]+Math.cos(a)*R*.5,d.c[1]+Math.sin(a)*R*.5,h],P3.norm([Math.cos(a),Math.sin(a),.75]),10,9,.1,.2,2));void x;void y}put(merge(g),{color:'#80603f',mat:'rawwood',grain:[.05,.05,.05]})}
  if(d.kindNo===3){put(merge([cushion([d.c[0],d.c[1],z],[46,38,9],1,1,12)]),{color:'#6b503a',mat:'earth'});YD.clods({x0:d.c[0]-44,y0:d.c[1]-36,x1:d.c[0]+44,y1:d.c[1]+36,z:()=>z+4,n:60,r:[3,9],color:'#644a35',seed:d.id})}}
 for(const t of yard.toys){const z=land(t.x,t.y);if(t.kind==='ball'){const R=42,C=mul(move(t.x,t.y,z+R),lift(35)),seam=[];for(let k=0;k<=60;k++){const a=k/60*TAU,h=.44*Math.sin(2*a)*1.6,l=Math.hypot(1,h);seam.push([Math.cos(a)/l*(R-.2),Math.sin(a)/l*(R-.2),h/l*(R-.2)])}put(P3.moved(cushion([0,0,0],[R,R,R],1,1,24),C),{color:'#c2cc4f',mat:'carpet'});put(P3.moved(tube(seam,1.5,6),C),{color:'#f3efe0',mat:'rubber'})}
  else{const c=cs(t.a),g=[[],[]],P=(u,k)=>{const s=Math.sin((u+70)/140*Math.PI),x=t.x+c[0]*u+c[1]*14*s,y=t.y+c[1]*u-c[0]*14*s,a=u*.13+k*TAU/3;return [x-c[1]*Math.cos(a)*5.4,y+c[0]*Math.cos(a)*5.4,z+22+4*s+Math.sin(a)*5.4]};for(let k=0;k<3;k++)g[k%2].push(tube([...Array(29)].map((_,j)=>P(-56+j*4,k)),5.2,7));for(const s of [-1,1]){const K=[t.x+c[0]*56*s,t.y+c[1]*56*s,z+22];g[0].push(cushion(K,[17,17,17],1,1,12));for(let k=0;k<3;k++)g[k%2].push(ring(K,14.5,5.4,P3.norm([Math.cos(k*2.1),Math.sin(k*2.1),.5]),18));for(let k=0;k<9;k++)g[k%2].push(tube([[K[0]+c[0]*s*10,K[1]+c[1]*s*10,K[2]],[K[0]+c[0]*s*26+sp(-9,9),K[1]+c[1]*s*26+sp(-9,9),z+sp(9,26)]],1.6,4))}put(merge(g[0]),{color:'#cc5245',mat:'wool'});put(merge(g[1]),{color:'#eee4cf',mat:'wool'})}}
 YD.pack(first);yardThings.push(...scene.objects.slice(first))
 for(const p of piles){const g=pileMesh(p);p.obj=put(skin_(g),{color:p.col,dynamic:true,mat:'terracotta',rough:.95});p.ghost=put(skin_(g),{color:p.col,visible:false,mat:'terracotta',rough:.95});pileThings.push(p.obj,p.ghost);if(p.cover){const l=pileMesh(p,true);p.leafObj=put({p:l.p,i:l.i},{color:'#c8873a',dynamic:true,mat:'flat'});p.leafGhost=put({p:l.p,i:l.i},{color:'#c8873a',visible:false,mat:'flat'});pileThings.push(p.leafObj,p.leafGhost)}p.dirty=false}
 stain.obj=put({p:[0,0,-99,1,0,-99,0,1,-99],i:[0,1,2]},{color:'#94754a',cast:false,mat:'flat',dynamic:true});pileThings.push(stain.obj);stain.dirty=true;lastC=[1e9,0]
}

// ---- the dog
// A dog the size of a beagle. The skin and the way it is bent follow the cat's page, with a dog's build and coat.
const {add,sub,cross,norm,len}=P3,scl=P3.mulS,dot3=P3.dot,DS=1.45
let dogShape=null
const B0={P:[-150,0,205],M:[-10,0,197],C:[125,0,200],N:[176,0,232],H:[222,0,282]}
const ARM=[90,84],LEG=[96,102,64]
const link2=(a,c,l1,l2,pole)=>{const d=sub(c,a),L=clamp(len(d),Math.abs(l1-l2)+2,l1+l2-.5),u=norm(d),x=(l1*l1-l2*l2+L*L)/(2*L),h=Math.sqrt(Math.max(0,l1*l1-x*x)),p=norm(sub(pole,scl(u,dot3(pole,u))));return [add(a,add(scl(u,x),scl(p,h))),add(a,scl(u,L))]}
/** The 26 bones [from, to, side hint] of a pose, all in one frame. S: {P,M,C,N,H, fwdC, fwdP, look, up, feet[4], heel[4], tail[8]} */
function bonesOf(S){
 const out=[],Z=[0,0,1],lc=cross(Z,S.fwdC),lp=cross(Z,S.fwdP)
 out.push([S.P,S.M,Z],[S.M,S.C,Z],[S.C,S.N,Z],[S.N,S.H,Z],[S.H,add(S.H,scl(S.look,40)),S.up],[S.P,add(S.P,add(scl(S.fwdP,-46),[0,0,8])),Z])
 for(const i of [0,1]){const s=i?-1:1,a=add(S.C,add(scl(S.fwdC,-6),add(scl(lc,37*s),[0,0,-14]))),f=S.feet[i],w=add(f,add(scl(S.fwdC,-10),[0,0,30])),[e,ww]=link2(a,w,ARM[0],ARM[1],add(scl(S.fwdC,-1),scl(lc,.25*s)));out.push([a,e,lc],[e,ww,lc],[ww,add(ww,sub(add(f,[0,0,-2]),w)),lc])}
 for(const i of [2,3]){const s=i===3?-1:1,a=add(S.P,add(scl(S.fwdP,4),add(scl(lp,33*s),[0,0,-12]))),f=S.feet[i],g=S.heel[i]*D,h=add(f,add(scl(S.fwdP,-LEG[2]*Math.cos(g)),[0,0,LEG[2]*Math.sin(g)])),[k,hh]=link2(a,h,LEG[0],LEG[1],add(S.fwdP,add(scl(lp,.22*s),[0,0,.15])));out.push([a,k,lp],[k,hh,lp],[hh,add(hh,sub(f,h)),lp])}
 for(let k=0;k<7;k++)out.push([S.tail[k],S.tail[k+1],Z]);out.push([S.tail[7],add(S.tail[7],sub(S.tail[7],S.tail[6])),Z])
 return out
}
const frameB=([a,b,h])=>{const x=norm(sub(b,a));let z=sub(h,scl(x,dot3(h,x)));if(len(z)<.05)z=Math.abs(x[2])<.9?sub([0,0,1],scl(x,x[2])):[1,0,0];z=norm(z);const y=cross(z,x);return [...x,0,...y,0,...z,0,...a,1]}
const standTail=(()=>{const t=[[-192,0,214]];let el=8;for(let k=0;k<7;k++){el+=5;t.push(add(t[k],[-40*Math.cos(el*D),0,40*Math.sin(el*D)]))}return t})()
const BIND={...B0,fwdC:[1,0,0],fwdP:[1,0,0],look:[1,0,0],up:[0,0,1],feet:[[128,38,9],[128,-38,9],[-142,38,9],[-142,-38,9]],heel:[0,0,68,68],tail:standTail}
const dogSkin=()=>{
 const smin=(a,b,k)=>{const e=a-b;if(e>=k)return b;if(e<=-k)return a;const h=(k-Math.abs(e))/k;return Math.min(a,b)-h*h*k*.25}
 const seg=(a,b,ra,rb)=>{const d=sub(b,a),l2=dot3(d,d)||1;return p=>{const x=p[0]-a[0],y=p[1]-a[1],z=p[2]-a[2],t=Math.max(0,Math.min(1,(x*d[0]+y*d[1]+z*d[2])/l2));const u=x-d[0]*t,v=y-d[1]*t,w=z-d[2]*t;return Math.sqrt(u*u+v*v+w*w)-ra-(rb-ra)*t}}
 const b=bonesOf(BIND),R=[[50,49],[49,60],[55,45],[40,33],[0,0],[44,20],...[0,1].flatMap(()=>[[32,22],[20,15],[15,18]]),...[0,1].flatMap(()=>[[46,29],[25,14.5],[14.5,17]]),...[0,1,2,3,4,5,6,7].map(k=>[13.5-k*1.15,12.6-k*1.15])],H=B0.H,at_=(x,y,z)=>add(H,[x,y,z])
 const f=b.map(([a,c],i)=>i===4?(()=>{const q=[seg(at_(-10,0,2),at_(14,0,2),40,36),seg(at_(16,0,-12),at_(70,0,-17),27,19),seg(at_(50,0,-22),at_(66,0,-23),17,15),seg(at_(10,17,-14),at_(26,11,-20),22,17),seg(at_(10,-17,-14),at_(26,-11,-20),22,17)];return p=>{let d=1e9;for(const g of q)d=smin(d,g(p),14);return d}})():seg(a,c,...R[i]))
 // the soft belly and chest hang a little below the spine
 const extra=[seg([-80,0,180],[60,0,168],42,52),seg([112,0,166],[146,0,190],50,44)],group=b.map((_,i)=>i<6?0:i<18?1+Math.floor((i-6)/3):5)
 const g=[0,0,0,0,0,0],all=p=>{for(let k=0;k<6;k++)g[k]=1e9;for(let i=0;i<f.length;i++)g[group[i]]=smin(g[group[i]],f[i](p),group[i]?9:24);for(const e of extra)g[0]=smin(g[0],e(p),30);let d=g[0];for(let k=1;k<6;k++)d=smin(d,g[k],k===5?16:22);return d}
 const c=8.5,lo=[-505,-88,-9],n=[Math.ceil(830/c),Math.ceil(176/c)+1,Math.ceil(400/c)],id=(x,y,z)=>(z*n[1]+y)*n[0]+x,F=new Float32Array(n[0]*n[1]*n[2]),V=new Int32Array(F.length).fill(-1),P=[],N=[],I=[]
 const hot=new Uint8Array(40000),hid=(x,y,z)=>((z>>2)*30+(y>>2))*120+(x>>2)
 for(let z=0;z<n[2];z+=4)for(let y=0;y<n[1];y+=4)for(let x=0;x<n[0];x+=4){            // look at blocks of cells first: most are nowhere near the skin
  const m=all([lo[0]+(x+1.5)*c,lo[1]+(y+1.5)*c,lo[2]+(z+1.5)*c]),near=Math.abs(m)<c*2.7+14;if(near)hot[hid(x,y,z)]=1
  for(let k=z;k<Math.min(z+4,n[2]);k++)for(let j=y;j<Math.min(y+4,n[1]);j++)for(let i=x;i<Math.min(x+4,n[0]);i++)F[id(i,j,k)]=near?all([lo[0]+i*c,lo[1]+j*c,lo[2]+k*c]):m
 }
 const E=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]],grad=p=>norm([0,1,2].map(k=>{const u=p.slice(),v=p.slice();u[k]+=2;v[k]-=2;return all(u)-all(v)}))
 for(let z=0;z<n[2]-1;z++)for(let y=0;y<n[1]-1;y++)for(let x=0;x<n[0]-1;x++){if(!hot[hid(x,y,z)]&&!hot[hid(x+1,y+1,z+1)])continue;const v=[];let m=0;for(let k=0;k<8;k++){v[k]=F[id(x+(k&1),y+(k>>1&1),z+(k>>2))];if(v[k]<0)m|=1<<k}if(!m||m===255)continue
  const s=[0,0,0];let q=0;for(const [a,e] of E)if((v[a]<0)!==(v[e]<0)){const t=v[a]/(v[a]-v[e]);for(let r=0;r<3;r++)s[r]+=(a>>r&1)+((e>>r&1)-(a>>r&1))*t;q++}
  const p=[lo[0]+(x+s[0]/q)*c,lo[1]+(y+s[1]/q)*c,lo[2]+(z+s[2]/q)*c];V[id(x,y,z)]=P.length/3;P.push(...p);N.push(...grad(p))}
 const quad=(a,e,d,g,flip)=>{if(a<0||e<0||d<0||g<0)return;flip?I.push(a,e,d,a,d,g):I.push(a,d,e,a,g,d)}
 for(let z=1;z<n[2]-1;z++)for(let y=1;y<n[1]-1;y++)for(let x=1;x<n[0]-1;x++){if(!hot[hid(x,y,z)]&&!hot[hid(x+1,y+1,z+1)])continue;const a=F[id(x,y,z)]<0
  if(a!==F[id(x+1,y,z)]<0)quad(V[id(x,y-1,z-1)],V[id(x,y,z-1)],V[id(x,y,z)],V[id(x,y-1,z)],a);if(a!==F[id(x,y+1,z)]<0)quad(V[id(x-1,y,z-1)],V[id(x-1,y,z)],V[id(x,y,z)],V[id(x,y,z-1)],a);if(a!==F[id(x,y,z+1)]<0)quad(V[id(x-1,y-1,z)],V[id(x,y-1,z)],V[id(x,y,z)],V[id(x-1,y,z)],a)}
 // the coat: white patches, then stripes. Triangles are cut along the edge of each patch, so that the edges run smoothly.
 const near=(p,list)=>Math.min(...list.map(i=>f[i](p))),vert=k=>[[P[3*k],P[3*k+1],P[3*k+2]],[N[3*k],N[3*k+1],N[3*k+2]]]
 const where_=p=>p[0]<-205?'tail':p[0]>188&&p[2]>228?'head':Math.min(near(p,[6,7,8,9,10,11]),near(p,[12,13,14,15,16,17]))<near(p,[0,1,2,3,4,5])?'leg':'body'
 const white=k=>{const [[x,y,z],m]=vert(k),w=where_([x,y,z]);return w==='tail'?-392-x:w==='head'?Math.max(Math.min(x-258-Math.abs(y)*.3,30),Math.min(x-214,7+(x-214)*.08-Math.abs(y),z-H[2]-2)):w==='leg'?Math.max(128+(y>0?9:-6)-z,-9):Math.max((-.35-m[2])*34,Math.min(x-128,(m[0]-.15)*50))}
 const stripe=k=>{const [[x,y,z],m]=vert(k),w=where_([x,y,z]);return w==='tail'?-222-x>0?Math.min(x+392,9):6:w==='head'?-9:w==='leg'?-9:Math.min((m[2]+.12+.13*Math.sin(x*.045+1))*40,118+8*Math.sin(y*.2)-x)}
 const cut=(tris,field)=>{
  const yes=[],no=[],val={},mid={},at_v=k=>val[k]??(val[k]=field(k)||1e-6),m_=(i,j)=>{const key=i<j?i+'_'+j:j+'_'+i;if(mid[key]===undefined){const a=at_v(i),e=at_v(j),t=clamp(a/(a-e),.04,.96);for(let r=0;r<3;r++){P.push(P[3*i+r]+(P[3*j+r]-P[3*i+r])*t);N.push(N[3*i+r]+(N[3*j+r]-N[3*i+r])*t)}mid[key]=P.length/3-1}return mid[key]}
  for(let t=0;t<tris.length;t+=3){const v=[tris[t],tris[t+1],tris[t+2]],q=v.map(k=>at_v(k)>0),n=q.filter(Boolean).length;if(n===3){yes.push(...v);continue}if(!n){no.push(...v);continue}
   const o=q.findIndex(e=>e===(n===1)),a=v[o],e=v[(o+1)%3],g=v[(o+2)%3],x=m_(a,e),y=m_(a,g);(n===1?yes:no).push(a,x,y);(n===1?no:yes).push(x,e,g,x,g,y)}
  return [yes,no]}
 const [whites,rest]=cut(I,white),[dark,plain]=cut(rest,stripe),parts=[plain,dark,whites]
 // which bones move each point: the three nearest, the nearer the more
 const nv=P.length/3,W=new Float32Array(nv*3),J=new Uint8Array(nv*3),inv=b.map(q=>frameB(q))
 for(let v=0;v<nv;v++){const p=[P[3*v],P[3*v+1],P[3*v+2]],d=f.map((g,i)=>[Math.max(0,g(p))+(i>=6&&i<18&&(i-6)%6<3!==p[1]>0?60:0),i]).sort((x,y)=>x[0]-y[0]).slice(0,3),w=d.map(q=>1/Math.pow(4+q[0],2.6)),s=w[0]+w[1]+w[2];for(let k=0;k<3;k++){J[3*v+k]=d[k][1];W[3*v+k]=w[k]/s}}
 // every point once more, as seen from each of its bones
 const Q=new Float32Array(nv*9),U=new Float32Array(nv*9);for(let v=0;v<nv;v++)for(let k=0;k<3;k++){const m=inv[J[3*v+k]],q=back(m,[P[3*v],P[3*v+1],P[3*v+2]]),u=[0,1,2].map(r=>m[r*4]*N[3*v]+m[r*4+1]*N[3*v+1]+m[r*4+2]*N[3*v+2]);for(let r=0;r<3;r++){Q[9*v+3*k+r]=q[r];U[9*v+3*k+r]=u[r]}}
 // the hair: two short tufts at every point of the skin, lying the way a coat lies, moved by the same bones
 const HQ=[],HU=[],HW=[],HJ=[],TP=[],own=new Uint8Array(nv);parts.forEach((L,k)=>{for(const v of L)own[v]=k})
 let hs=11;const hr=()=>{hs=hs+0x6D2B79F5|0;let t=Math.imul(hs^hs>>>15,1|hs);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
 for(let v=0;v<nv;v++){
  const m=[N[3*v],N[3*v+1],N[3*v+2]],o=[P[3*v],P[3*v+1],P[3*v+2]],w=where_(o);if(w==='head'&&o[0]>H[0]+52||o[2]<14)continue
  const under=m[2]<-.3,len0=w==='tail'?17:w==='head'?6.5:w==='leg'?(o[0]<0&&m[0]<-.4?12:5.5):under?15:o[0]>120&&m[0]>.2?14:10.5,flow=w==='leg'?[-.25,0,-1]:w==='tail'?[-1,0,-.25]:[-1,0,-.42]
  for(let e=0;e<2;e++){const c=norm(sub(add(flow,[0,(hr()-.5)*.7,(hr()-.5)*.6]),scl(m,dot3(flow,m)))),s=norm(cross(m,c)),l=len0*(.7+.6*hr()),b=add(o,add(scl(s,(hr()-.5)*8),scl(c,(hr()-.5)*8))),tip=add(b,add(scl(c,l),scl(m,l*.22+.6))),W2=1.7,g=norm(add(m,add(scl(s,(hr()-.5)*.34),scl(c,(hr()-.4)*.22)))),k0=nv+HW.length/3
   for(const q of [add(b,add(scl(s,-W2),scl(m,-.8))),add(b,add(scl(s,W2),scl(m,-.8))),tip])for(let k=0;k<3;k++){const M=inv[J[3*v+k]],a=back(M,q),u=[0,1,2].map(r=>M[r*4]*g[0]+M[r*4+1]*g[1]+M[r*4+2]*g[2]);HQ.push(...a);HU.push(...u);HW.push(W[3*v+k]);HJ.push(J[3*v+k])}
   for(const q of [b,b,tip])TP.push(q[0],q[1]*.7+q[2]);parts[own[v]].push(k0,k0+1,k0+2)}
 }
 const n0=nv+HW.length/3,join=(A,B,T)=>{const o=new T(A.length+B.length);o.set(A);o.set(B,A.length);return o},uv=new Float32Array(n0*2);for(let v=0;v<nv;v++){uv[2*v]=P[3*v];uv[2*v+1]=P[3*v+1]*.7+P[3*v+2]}uv.set(TP,nv*2)
 return {nv:n0,W:join(W,HW,Float32Array),J:join(J,HJ,Uint8Array),Q:join(Q,HQ,Float32Array),U:join(U,HU,Float32Array),uv,parts,p:new Float32Array(n0*3),n:new Float32Array(n0*3)}
}
/** Moves the skin to a pose. */
function flex(S){
 const M=bonesOf(S).map(frameB),{nv,W,J,Q,U,p,n}=dogShape
 for(let v=0;v<nv;v++){let x=0,y=0,z=0,a=0,b=0,c=0;for(let k=0;k<3;k++){const w=W[3*v+k],m=M[J[3*v+k]],o=9*v+3*k,q0=Q[o],q1=Q[o+1],q2=Q[o+2],u0=U[o],u1=U[o+1],u2=U[o+2]
   x+=w*(m[0]*q0+m[4]*q1+m[8]*q2+m[12]);y+=w*(m[1]*q0+m[5]*q1+m[9]*q2+m[13]);z+=w*(m[2]*q0+m[6]*q1+m[10]*q2+m[14]);a+=w*(m[0]*u0+m[4]*u1+m[8]*u2);b+=w*(m[1]*u0+m[5]*u1+m[9]*u2);c+=w*(m[2]*u0+m[6]*u1+m[10]*u2)}
  const o=3*v,l=hyp(a,b,c)||1;p[o]=x;p[o+1]=y;p[o+2]=z;n[o]=a/l;n[o+1]=b/l;n[o+2]=c/l}
 return M
}


const DOGPOSE={stand:{hip:214,cz:210,px:-146,cx:122,hx:104,hz:76,ff:[128,40],hf:[-140,42],heel:66,tail:52,curl:6,wag:26},walk:{hip:212,cz:208,px:-146,cx:122,hx:112,hz:62,ff:[128,38],hf:[-138,40],heel:64,tail:50,curl:7,wag:16},sit:{hip:92,cz:216,px:-98,cx:58,hx:66,hz:92,ff:[88,36],hf:[-14,66],heel:9,tail:4,curl:4,wag:30}}
const ease_=(a,b,r,dt)=>a+(b-a)*(1-Math.exp(-r*dt)),FEET4=[[0,1],[0,-1],[1,1],[1,-1]]
const dogRestOf=i=>{const [h,s]=FEET4[i],r=h?dog.now.hf:dog.now.ff,c=cs(dog.a);return [dog.p[0]/DS+c[0]*r[0]-c[1]*r[1]*s,dog.p[1]/DS+c[1]*r[0]+c[0]*r[1]*s]}
function dogRest(){const q=DOGPOSE[dog.pose];dog.now={...q,ff:q.ff.slice(),hf:q.hf.slice()};dog.feet=[0,1,2,3].map(i=>({p:[...dogRestOf(i),0],s:null}));dog.head=[0,-8];dog.beat=0;dog.phase=0}
function dogMove(dt){
 const T=DOGPOSE[dog.pose],N=dog.now;for(const k of Object.keys(T))N[k]=Array.isArray(T[k])?T[k].map((v,j)=>ease_(N[k][j],v,4.5,dt)):ease_(N[k],T[k],4.5,dt);dog.beat+=dt
 const v=Math.abs(dog.v)/DS,fast=v>250,T0=fast?.42:clamp(215/Math.max(v,60),.45,1.5),duty=fast?.5:.64,off=fast?[0,.5,.5,0]:[.25,.75,0,.5];if(v>25)dog.phase=(dog.phase+dt/T0)%1
 dog.feet.forEach((f,i)=>{
  const r=dogRestOf(i),d=hyp(f.p[0]-r[0],f.p[1]-r[1])
  if(f.s){f.s.t+=dt;const u=Math.min(1,f.s.t/f.s.T),e=u*u*(3-2*u),lead=v*T0*duty*.5,c=cs(dog.a),to=[r[0]+c[0]*lead,r[1]+c[1]*lead];f.p=[f.s.a[0]+(to[0]-f.s.a[0])*e,f.s.a[1]+(to[1]-f.s.a[1])*e,Math.sin(Math.PI*u)*f.s.h];if(u>=1){f.p[2]=0;f.s=null}return}
  if(v>25){const u=(dog.phase+off[i])%1;if(u>duty||d>230)f.s={a:f.p.slice(),t:0,T:Math.max(.1,(1-duty)*T0),h:fast?42:30}}else if(d>18&&!dog.feet.some(q=>q.s))f.s={a:f.p.slice(),t:0,T:.16,h:18}
 })
 const h=[dog.p[0]+cs(dog.a)[0]*330,dog.p[1]+cs(dog.a)[1]*330],L=dog.plan[0]&&dog.plan[0].look||far(h,sim.pose)<900?wrap(Math.atan2(sim.pose[1]-h[1],sim.pose[0]-h[0])/D-dog.a):12*Math.sin(dog.beat*.9);dog.head=[ease_(dog.head[0],clamp(L,-70,70),5,dt),ease_(dog.head[1],dog.plan[0]&&dog.plan[0].look?-24+10*Math.sin(dog.beat*1.3):-10,4,dt)]
}
function dogNow(){
 const N=dog.now,c=cs(dog.a),o=[dog.p[0]/DS,dog.p[1]/DS],L=(x,y,z)=>[o[0]+c[0]*x-c[1]*y,o[1]+c[1]*x+c[0]*y,z],bob=Math.sin(dog.phase*4*Math.PI)*Math.min(6,dog.v*.012),br=Math.sin(dog.beat*(dog.v>200?14:5))*1.3
 const f=[...c,0],P=L(N.px,0,N.hip+bob),C=L(N.cx,0,N.cz-bob*.7+br),M=mix(P,C,.5);M[2]+=clamp((250-(N.hip+N.cz)/2)*.03,0,12);const [hy,hp]=dog.head,ha=cs(dog.a+hy*.55),NK=add(C,[ha[0]*N.hx*.5,ha[1]*N.hx*.5,N.hz*.5+4]),H=add(C,[ha[0]*N.hx,ha[1]*N.hx,N.hz+bob*.5]),l=cs(dog.a+hy),e=Math.cos(hp*D),look_=[l[0]*e,l[1]*e,Math.sin(hp*D)],up=norm(sub([0,0,1],scl(look_,look_[2])))
 const tail=[add(P,add(scl(f,-42),[0,0,14]))];let ya=dog.a+180,el=N.tail;for(let k=0;k<7;k++){ya+=Math.sin(dog.beat*13-k*.35)*N.wag*(.35+k*.06);el+=N.curl;const w=cs(ya);tail.push(add(tail[k],[w[0]*33*Math.cos(el*D),w[1]*33*Math.cos(el*D),33*Math.sin(el*D)]))}
 return {P,M,C,N:NK,H,fwdC:f,fwdP:f,look:look_,up,feet:dog.feet.map(q=>[q.p[0],q.p[1],q.p[2]+10]),heel:[0,0,1,1].map((h,i)=>h?N.heel+Math.min(20,dog.feet[i].p[2]*.5):0),tail}
}
const BIG=[DS,0,0,0,0,DS,0,0,0,0,DS,0,0,0,0,1]
/** A hanging ear: a soft flap that starts at the side of the head and falls forward and down. */
function flap(s,inner){const P_=[],I=[],n=9,m=8;for(let k=0;k<=m;k++){const u=k/m,w=(15+13*Math.sin(u*2.5))*(u>.86?Math.sqrt(Math.max(0,1-((u-.86)/.14)**2))*.95+.05:1),c=[4+u*7,s*(30+15*Math.sin(Math.min(1,u*2.2)*1.57)+u*2),18+9*Math.sin(Math.min(1,u*3)*3.1)-u*70];for(let j=0;j<=n;j++){const v=j/n*2-1;P_.push(c[0]+v*w,c[1]+s*(inner?-2.4:2.4)*(1-v*v),c[2]-Math.abs(v)*3)}}for(let k=0;k<m;k++)for(let j=0;j<n;j++){const a=k*(n+1)+j;I.push(a,a+1,a+n+1,a+1,a+n+2,a+n+1)}return {p:P_,n:P3.normals(P_,I),i:I}}
function dogBuild(){
 dogShape=dogSkin();const o={dynamic:true,mat:'fur',scale:.5,model:BIG};look.dog=dogShape.parts.map((i,k)=>put({p:dogShape.p,n:dogShape.n,uv:dogShape.uv,i},{...o,color:['#a56f40','#3b302a','#efe6d8'][k]}))
 const H=(g,c,e={})=>{const m=put(g,{color:c,shine:.05,...e});look.dogHead.push(m);return m};look.dogHead=[]
 H(cushion([87,0,-9],[8.5,11,7.5],1,1,14),'#241d1b',{mat:'leather',rough:.25});for(const s of [1,-1]){H(flap(s),'#7f5230',{mat:'fur',scale:.45});H(flap(s,true),'#d9ab8a',{mat:'velvet'});H(cushion([39,s*18.5,13],[7,7.4,7.6],1,1,14),'#2a1a12',{mat:'glass',rough:.08,cast:false});H(cushion([44.4,s*18,16.2],[1.7,1.7,1.7],1,1,6),'#ffffff',{emit:.4,cast:false});H(tube([[34,s*25.5,18.5],[39.5,s*20.5,23],[43,s*13.5,25.5]],2,6),'#8a552b',{cast:false})}
 H(tube([[84,0,-18],[83,0,-25],[78,8,-30],[62,17,-30],[44,24,-25]],1,5),'#4b352b',{cast:false});H(tube([[83,0,-25],[78,-8,-30],[62,-17,-30],[44,-24,-25]],1,5),'#4b352b',{cast:false});look.tongue=H(cushion([72,3,-39],[9,7.5,3],1,1,9),'#e07f86',{cast:false,shine:.3})
 look.collar=put(ring([0,0,0],46,5.5,[1,0,0],28),{color:'#3b7590',mat:'leather'});look.tag=put(cylinder([0,-1.5,0],[0,1.5,0],11,16),{color:'#e2bd62',mat:'brass'})
}
function dogShow(){
 if(!dog.out){if(look.dogOn){look.dogOn=false;for(const m of [...look.dog,...look.dogHead,look.collar,look.tag])m.visible=false}return}
 if(!dogShape){dogBuild();dogRest();look.dogOn=true}if(!look.dogOn){look.dogOn=true;for(const m of [...look.dog,...look.dogHead,look.collar,look.tag])m.visible=true}
 if(!dog.now)dogRest();const S=dogNow(),M=flex(S);for(const m of look.dog)refresh(m.mesh,{p:dogShape.p,n:dogShape.n});for(const m of look.dogHead)m.model=mul(BIG,M[4])
 look.tongue.model=mul(mul(BIG,M[4]),move(Math.sin(dog.beat*12)*2,0,0));const n=mul(BIG,frameB([mix(S.C,S.N,.72),S.N,[0,0,1]]));look.collar.model=n;look.tag.model=mul(n,move(6,0,-58))
}

// ---- the page
const VIEWS={Yard:{az:-117,el:17,dist:3000,at:[-560,-1230,80]},'Whole lawn':{az:-104,el:26,dist:5300,at:[0,-330,0]},Robot:{az:-118,el:17,dist:1500,at:[-1330,-1900,60]},Corner:{az:-122,el:19,dist:2700,at:[900,560,60]},Path:{az:-68,el:16,dist:2400,at:[-900,-1760,60]},'From above':{az:-90,el:86,dist:5200,at:[0,-330,0]}}
const cam_={follow:false,auto:true,shown:0,before:false,wedge:true}
function marks_(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam_.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#mark').setAttribute('aria-pressed',state.truth);$('#before').setAttribute('aria-pressed',cam_.before);$('#rain').textContent=rain.on?'Let the sun come out':'Let it rain'
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function showBefore(on){cam_.before=on;for(const p of piles){p.ghost.visible=on;p.obj.visible=!on;if(p.cover){p.leafGhost.visible=on;p.leafObj.visible=!on}}stain.obj.visible=!on;marks_()}
const follow_=()=>{cam_.follow=true;cam_.auto=true;view.dist=clamp(view.dist,900,1250);view.el=25}
function labels_(){
 const P=()=>tow.pan;scene.labels=[{p:()=>at(panFrame(P()),[-40,-60,46]),text:'Pan with a bag in it, open on one side',dx:-150,dy:-66},{p:()=>at(P3.robotBase(),[PEG,0,-10]),text:'Peg: sit down to let go',dx:-190,dy:44},{p:()=>{const h=at(rake.W||panFrame(P()),HINGE);return h},text:'Rake, for one front claw',dx:60,dy:-84},{p:[-2660,-2010,640],text:'Bin: a person puts the bag in',dx:20,dy:-40},{p:[MATT[0],MATT[1],2],text:'Brush mat for its feet',dx:30,dy:40},{p:()=>[yard.tree[0],yard.tree[1],500],text:'Tree, with fallen leaves',dx:50,dy:-20}]
}
function report_(){
 const e=$('#report');if(!e)return;const R_=piles.filter(p=>p.state==='done'||p.state==='left'||(state.truth&&(p.state==='hidden'||p.fooled)&&p.kind!=='clod'))
 e.innerHTML=R_.length?R_.map(p=>{const left=p.state==='done'?p.smearG+lying(p).reduce((s,b)=>s+b.m,0):0,w=where_(p);return '<tr><td>'+w[0].toUpperCase()+w.slice(1)+'</td><td>'+(p.state==='done'?(p.kind==='clod'?'earth, by mistake':KINDS[p.kind].name)+', '+Math.round(p.got)+' g'+(p.odd?'<br>an unusual colour':''):p.state==='left'?'not picked up: '+p.why:p.fooled?'<i>taken for earth</i>':'<i>never seen</i>')+'</td><td>'+(p.state==='done'?left<1.5?'clean':Math.round(left)+' g, '+(p.smearG>left/2?'rinse':'crumbs'):'')+'</td></tr>'}).join(''):'<tr><td colspan="3">Nothing yet.</td></tr>'
}
const STATE_COL={maybe:'#f2a93b',pile:'#8a4b22',done:'#2f9d6a',left:'#d0501f'}
function mapDraw(){
 const c=$('#map');if(!c)return;const d=Math.min(devicePixelRatio||1,2),w=c.clientWidth,h=c.clientHeight;if(!w)return;if(c.width!==Math.round(w*d)){c.width=Math.round(w*d);c.height=Math.round(h*d)}
 const g=c.getContext('2d'),k=w/(2*X+160),px=x=>(x+X+80)*k,py=y=>(Y+80-y)*k;g.setTransform(d,0,0,d,0,0);g.fillStyle='#1b2a22';g.fillRect(0,0,w,h);g.fillStyle='#8d8471';g.fillRect(0,py(-Y),w,h)
 for(let j=0;j<NY;j++)for(let i=0;i<NX;i++){const q=Math.min(1,seen[j*NX+i]/1.1);g.fillStyle='rgb('+Math.round(48+q*78)+','+Math.round(66+q*122)+','+Math.round(54+q*42)+')';g.fillRect(px(-X+i*CELL),py(-Y+(j+1)*CELL),CELL*k+.6,CELL*k+.6)}
 g.fillStyle='#6b5138';g.beginPath();g.arc(px(yard.tree[0]),py(yard.tree[1]),yard.treeR*k*1.2,0,7);g.fill();for(const t of yard.toys){g.fillStyle='#3f86c9';g.beginPath();g.arc(px(t.x),py(t.y),3,0,7);g.fill()}
 for(const p of [...piles,...decoys]){const s=p.state,q=p.c0||p.c;if(s==='hidden'||s==='no'){if(!(state.truth&&!p.decoy&&p.kind!=='clod'))continue;g.strokeStyle='#ff5a3c';g.lineWidth=2;g.beginPath();g.arc(px(q[0]),py(q[1]),5,0,7);g.stroke();continue}g.fillStyle=STATE_COL[s]||'#fff';g.beginPath();g.arc(px(q[0]),py(q[1]),5,0,7);g.fill();g.strokeStyle='#fff';g.lineWidth=1.2;g.stroke()}
 for(const P of pans){g.save();g.translate(px(P.c[0]),py(P.c[1]));g.rotate(-P.a*D);g.fillStyle='#f0b429';g.fillRect(-100*k,-122*k,200*k,214*k);g.restore()}
 g.save();g.translate(px(sim.pose[0]),py(sim.pose[1]));g.rotate(-sim.pose[2]*D);g.fillStyle='#ff8a5c';g.strokeStyle='#fff';g.beginPath();g.moveTo(9,0);g.lineTo(-6,6);g.lineTo(-6,-6);g.closePath();g.fill();g.stroke();g.restore()
}
const onYard=r=>{const t=-r.from[2]/r.dir[2];return t>0?[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t]:null}
function startJob(){
 if(rain.on){say('Not in the rain: wet grass is slippery, and its electronics are not made for water. Let the sun come out first.');return}
 if(state.done){say('This yard is done and the bags are shut. Press New yard for another one.');return}
 if(cam_.before)showBefore(false);app.paused=false;if(!cam_.follow)follow_();marks_();begin()
}
function page_(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam_.follow=false;marks_()});P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks_()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks_()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks_()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks_()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#follow').onclick=()=>{if(cam_.follow)cam_.follow=false;else follow_();marks_()}
 $('#mark').onclick=()=>{state.truth=!state.truth;marks_();report_()};$('#before').onclick=()=>showBefore(!cam_.before)
 $('#go').onclick=startJob;$('#stop').onclick=()=>{if(state.busy)P3.run(halt);else say('It is standing still already.')}
 $('#new').onclick=()=>{fresh();if(cam_.before)cam_.before=false;marks_();report_();say('Another yard. '+hint());Object.assign(view,VIEWS.Yard,{at:VIEWS.Yard.at.slice()});cam_.follow=false;marks_()}
 $('#dog').onclick=()=>{app.paused=false;if(dog.out){say('The dog is out already.');return}callDog();if(!state.busy)say('Here is the dog. When the robot is at work, it stops and lies down until the dog has gone.');marks_()}
 $('#rain').onclick=()=>{rain.on=!rain.on;if(rain.on)said(state.busy?'Rain. It finishes the pile it is at, and takes the pan back.':'Rain. It will not start.',3);else if(!state.busy)say('Sunshine again.');marks_()}
 let down=null;stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY]});stage.addEventListener('pointermove',e=>{if(down&&hyp(e.clientX-down[0],e.clientY-down[1])>6)cam_.auto=false});stage.addEventListener('pointerup',()=>{down=null})
 app.speed=2;phase(-1);marks_();report_();say(hint())
}
const hint=()=>'A few days’ worth lies somewhere on this lawn. Press Clean up the yard. Mark every pile shows you where they are; the robot is not told.'
app.frame=dt=>{
 trample();showPiles();showKit(dt);if(dog.out||look.dogOn)dogShow()
 if(mat.dirty&&mat.obj){mat.dirty=false;const h=heap();for(const [x,y,r] of mat.prints){const P_=[x,y,2.2],I=[];for(let k=0;k<9;k++){const a=k/9*TAU,q=r*(1+.25*Math.sin(k*2.7+x));P_.push(x+Math.cos(a)*q,y+Math.sin(a)*q*.7,2.2);I.push(0,1+k,1+(k+1)%9)}h.add({p:P_,i:I})}refresh(mat.obj.mesh,h.P.length?h.g:{p:[0,0,-99,1,0,-99,0,1,-99],i:[0,1,2]})}
 if(cam_.follow){
  const near_=far(sim.pose,tow.pan.c)<620&&state.stage<7,b=at(P3.robotBase(),[20,0,0]),g=near_?mix(b,[...tow.pan.c,30],raking?.5:.42):b,k=1-Math.exp(-dt/.6);view.at=view.at.map((v,j)=>v+((j<2?g[j]:40)-v)*k)
  if(cam_.auto){const w=near_?tow.pan.a+128:sim.pose[2]+140;view.az+=wrap(w-view.az)*(1-Math.exp(-dt/2.2))}
 }
 rain.k+=((rain.on?1:0)-rain.k)*(1-Math.exp(-dt/.8))
 if(performance.now()-cam_.shown>220){cam_.shown=performance.now();mapDraw();if(state.busy)report_();const T=totals(),q=seen.reduce((s,v)=>s+Math.min(1,v/1.1),0)/seen.length
  P3.stats([['Found',state.truth?T.found+' of '+T.n:state.found],['Picked up',Math.round(T.inn)+' g'],['Lawn seen',Math.round(q*100)+' %'],['Load in the pan',Math.round(tow.pan.g)+' of '+LIMIT+' g'],['Pull',tow.force.toFixed(1)+' of 4 N'],['False alarms',state.false],['Piles trodden in',new Set(state.steps.map(s=>s.pile)).size+(state.over?' (pan '+state.over+')':'')],['Time',clock(state.time)],['Now',state.what]])}
}
function pin(fg,p,z,draw_){const s=P3.project([p[0],p[1],land(...p)+z]);if(s)draw_(s[0],s[1])}
app.overlay=fg=>{
 const W=stage.clientWidth,h=stage.clientHeight
 if(state.busy&&!raking&&tow.on&&cam_.wedge){                // what the camera takes in
  const e=eyeNow(),P_=[[...e,60]];for(let k=-6;k<=6;k++){const c=cs(sim.pose[2]+k*FOV/6),q=[e[0]+c[0]*560,e[1]+c[1]*560];P_.push([...q,land(...q)+25])}const S=P_.map(P3.project);if(S.every(Boolean)){fg.beginPath();S.forEach((s,k)=>k?fg.lineTo(s[0],s[1]):fg.moveTo(s[0],s[1]));fg.closePath();fg.fillStyle='rgba(255,250,210,.13)';fg.fill();fg.strokeStyle='rgba(255,255,255,.45)';fg.lineWidth=1;fg.stroke()}}
 for(const p of [...piles,...decoys]){
  const s=p.state,c=p.c0||p.c;if(p.decoy&&s!=='maybe')continue
  if(s==='hidden'&&!(state.truth&&p.kind!=='clod'))continue
  if(s==='done'&&p.kind==='clod'||s==='no'&&!p.kind)continue
  const lie=s==='no'&&p.kind!=='clod'&&state.truth
  const res=s==='done'?p.smearG+(p.left||0):0
  if(s==='done'&&res>=1.5){const P_=[];for(let k=0;k<28;k++){const a=k/28*TAU,q=[c[0]+Math.cos(a)*(p.r+12),c[1]+Math.sin(a)*(p.r+12)],S=P3.project([q[0],q[1],land(...q)+20]);if(S)P_.push(S)}fg.beginPath();P_.forEach((s,k)=>k?fg.lineTo(s[0],s[1]):fg.moveTo(s[0],s[1]));fg.closePath();fg.setLineDash([6,5]);fg.strokeStyle='#ffffff';fg.lineWidth=2;fg.stroke();fg.setLineDash([])}
  if(raking&&p===state.cur)continue
  pin(fg,c,s==='done'?20:70,(x,y)=>{const col=s==='maybe'?'#e8961e':s==='pile'?'#7a4320':s==='done'?'#2a9160':s==='left'?'#cf4a1c':s==='no'&&!lie?'#8b8f86':'#d63b2a';fg.fillStyle=col;fg.strokeStyle='#fff';fg.lineWidth=2;fg.beginPath();fg.moveTo(x,y);fg.lineTo(x-6,y-13);fg.lineTo(x+6,y-13);fg.closePath();fg.fill();fg.beginPath();fg.arc(x,y-22,11,0,7);fg.fill();fg.stroke();fg.fillStyle='#fff';fg.font='700 14px system-ui';fg.textAlign='center';fg.textBaseline='middle';fg.fillText(s==='maybe'?'?':s==='done'?(res>=1.5&&p.smearG>(p.left||0)?'~':'✓'):s==='pile'?'!':s==='no'&&!lie?'–':'×',x,y-21.5);fg.textAlign='left'})
 }
 if(rain.k>.02){fg.fillStyle='rgba(60,78,100,'+(.28*rain.k)+')';fg.fillRect(0,0,W,h);fg.strokeStyle='rgba(225,236,248,'+(.5*rain.k)+')';fg.lineWidth=1;fg.beginPath();const t=performance.now()/1000;for(let k=0;k<130;k++){const x=((k*97.3)%1)*W+((k*61.7)%W),y=((k*137.5+t*900)%(h+40))-20;fg.moveTo(x%W,y);fg.lineTo(x%W-3,y+16)}fg.stroke()}
}
if(live)YD.daylight({sun:[-.5,-.62,.98],sky:'#cfe2ea'})
fresh(live?undefined:1)
labels_();if(!live)scene.sun=P3.norm([-.5,-.62,1.05]);scene.centre=[0,-250,250];scene.radius=2950
Object.assign(view,VIEWS.Yard,{at:VIEWS.Yard.at.slice(),min:300,max:8000})
if(live){page_();P3.start()}
return {dbg,state,yard,piles,decoys,balls,pans,tow,rake,dog,rain,audit,seen,points,view:VIEWS,cam:cam_,begin,fresh,halt,numbers,callDog,totals,_:{roomToTurn,ofLine,beginnings,obstacles,clearRun,wayFrom,pegNow,within,rectGap,addPile,settlePile,span,inPan,rakeTest,curves,trace,route,passing,goodLeans,stroke,polar,hold,follow}}
})()
