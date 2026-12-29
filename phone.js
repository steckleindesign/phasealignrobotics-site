'use strict'
// "Holds your phone and scrolls for you": someone lounging on a couch, the robot with a phone in a tilting cradle on its back.
// Loaded after play3d.js, play3d-lift.js, play3d-decor.js, play3d-decor-bed.js, play3d-decor-living.js and play3d-figure.js. mm, degrees, z up. The couch runs along x; the station that is also a
// lift stands at its +x end, the person's head is at the -x end, y=-540 is the front edge of the seat.
// What is worked out here, not drawn by hand: where the eyes are, every place the robot could sit and what the screen would look
// like from there, a way to get there round the body and the clutter, the cradle's tilt, and the joints of the arm for every swipe.
const PHONE=!gl?(P3.start(),null):(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,moved,put,refresh,view,scene,bot,app,TICK,mix,wrap,add,sub,mulS,dot:dp,cross:cr,norm,len}=P3
const SEAT=440,COUCH={x0:-2330,x1:-205,y0:-540,y1:330}
const station=makeLift({at:[0,0],turn:0,top:SEAT,exit:-1,wood:'#7a5236',pale:'#a5764e',mat:'walnut'})
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),smooth=u=>u*u*(3-2*u)
const st={busy:false,what:'Waiting',said:'',stage:-1,left:60,ask:60,watching:false,aim:null,moved:false,person:false,cmds:[],auto:true,asked:0,swipes:0,good:0,forced:0,walks:0,tilts:0,near:1e9,out:0,stroke:0,press:[0,0],time:0,ended:''}

// ================= the phone, its cradle and the touch pen (robot body's frame) =================
const PW=72,PH=150,PT=9,SW=33,SH=142,SV=4                  // phone 72 x 150 x 9; half the screen's width, its height, and where it starts above the phone's lower edge
const PIV=[10,62],CARRY=75,T_MIN=8,T_MAX=52                // the cradle's hinge [ahead, up]; how far it leans back for carrying, and its range for watching
const TIP=120,PEN_R=3,GRIP=15,PRESS=1.2,SPRING=3           // the pen's soft tip is this far along the shin (the bare claw ends at 70); how hard it presses and how far its tip gives
const LINE=14,HOVER=14                                     // the swipe runs this far to the claw's side of the middle; the tip waits this far off the glass
const Q_CLIP=[0,112,-72,GRIP],Q_OPEN=[0,112,-72,24],Q_LIFT=[0,104,-66,GRIP]
const cradle={tau:CARRY,want:CARRY,off:0,skew:0}           // off, skew: the phone never sits quite true in its cradle; the robot is not told
const pen={held:false}
const glass=(tau,off=0)=>{const c=Math.cos(tau*D),s=Math.sin(tau*D),n=[c,0,s],u=[-s,0,c];return {n,u,o:[PIV[0]+n[0]*off,0,PIV[1]+n[2]*off]}}
const onGlass=(g,s,v,w)=>[g.o[0]+g.u[0]*v+g.n[0]*w,s,g.o[2]+g.u[2]*v+g.n[2]*w]
const slab=(tau,grow)=>{const g=glass(tau);return {c:onGlass(g,0,PH/2,-PT/2),u:[g.n,[0,1,0],g.u],e:[PT/2+grow,PW/2+grow,PH/2+grow]}}
const trueGlass=()=>glass(cradle.tau+cradle.skew,cradle.off)
const tipOf=q=>at(frames(0,q)[2],[TIP,0,5])
/** Joints that put the pen's tip at p (body frame), the leg folded back over the tray. way: which of the four ways of folding. */
function fold(p,way){
 const tx=p[0]-C.HX,ty=p[1]-C.HY,r=(way&1?-1:1)*Math.hypot(tx,ty),a=C.FEM,b=Math.hypot(TIP,5),end=Math.atan2(5,TIP)
 let h=(Math.atan2(ty,tx)-Math.atan2(0,r))/D;h-=360*Math.round(h/360)
 const X=r-C.XK,Z=p[2]-C.HB-C.KZ,k=(X*X+Z*Z-a*a-b*b)/(2*a*b);if(Math.abs(k)>1)return null
 const bend=(way&2?1:-1)*Math.acos(k);let n=(Math.atan2(Z,X)-Math.atan2(b*Math.sin(bend),a+b*Math.cos(bend)))/D;n-=360*Math.round((n-40)/360)
 let m=(end-bend)/D;m-=360*Math.round(m/360);return [h,n,m,GRIP]
}
const TRAY=[[[-59,-53,38],[59,53,59]],[[54.5,-12.5,41],[70,12.5,65]]].map(([lo,hi])=>({c:lo.map((v,k)=>(v+hi[k])/2),u:[[1,0,0],[0,1,0],[0,0,1]],e:lo.map((v,k)=>(hi[k]-v)/2)}))
const inBox=(p,b,r)=>{const d=sub(p,b.c);return b.u.every((u,k)=>Math.abs(dp(d,u))<b.e[k]+r)}
/** Is the arm clear of the robot, the phone and the cradle? touch: the tip itself is meant to be on the glass. */
function armClear(q,tau,held,touch){
 if(!allowed(0,q))return false
 const S=slab(tau,touch?1:3);if(boxes(0,q).some(b=>boxHit(b,S)))return false
 if(!held)return true
 const f=frames(0,q)[2]
 for(let x=66;x<=TIP;x+=6){const p=at(f,[x,0,5]);if(TRAY.some(b=>inBox(p,b,PEN_R)))return false;if(!(touch&&x>TIP-14)&&inBox(p,S,PEN_R))return false}
 return true
}
const apart=(a,b)=>Math.max(...a.map((v,k)=>Math.abs(v-b[k])))
function clearPath(a,b,tau,held){const n=Math.ceil(apart(a,b)/4)||1;for(let k=1;k<n;k++)if(!armClear(mix(a,b,k/n),tau,held))return false;return true}
/** Arm poses to pass through from a to b with nothing touching, or null. */
function route(a,b,tau,held){
 const ok=(u,v)=>clearPath(u,v,tau,held),free=v=>armClear(v,tau,held),c=held?GRIP:24
 if(ok(a,b))return [b]
 const V=[[a[0],b[1],b[2],c],[b[0],a[1],a[2],c],[a[0],a[1],b[2],c],[a[0],b[1],a[2],c],[b[0],a[1],b[2],c],[b[0],b[1],a[2],c],[a[0],90,0,c],[b[0],90,0,c],[a[0],80,-20,c],[b[0],80,-20,c],[45,60,0,c],[45,80,-20,c],[60,40,20,c],[a[0],60,0,c],[b[0],60,0,c],[a[0],30,40,c],[20,90,-20,c],[0,95,-40,c],[0,80,0,c]].filter(free)
 for(const v of V)if(ok(a,v)&&ok(v,b))return [v,b]
 for(const v of V)if(ok(a,v))for(const w of V)if(w!==v&&ok(v,w)&&ok(w,b))return [v,w,b]
 return null
}
/** The longest stretch of the glass, along the swipe line, that the tip can follow at this tilt without folding the leg another way. */
const strokes=new Map()
function strokeAt(tau){
 const key=Math.round(tau);if(strokes.has(key))return strokes.get(key)
 const g=glass(key);let best={lo:0,hi:0,way:0,len:0}
 for(let way=0;way<4;way++){
  let run=null
  for(let v=SV+4;v<=SV+SH-4;v+=2.5){
   const good=[-PRESS-1.5,HOVER+2].every((w,n)=>{const q=fold(onGlass(g,LINE,v,w),way);if(!q||!armClear(q,key,true,true))return false;const f=frames(0,q)[2];return n||-(f[0]*g.n[0]+f[1]*g.n[1]+f[2]*g.n[2])>.42})      // and the pen must not lie too flat on the glass
   if(good){run??=v;if(v-run>best.len)best={lo:run,hi:v,way,len:v-run}}else run=null
  }
 }
 strokes.set(key,best);return best
}

// ================= the person =================
// The bones below are bent to any pose and answer "how far is the body from here"; play3d-figure.js draws a person on the same bones.
// Body frame: +x towards the back of the couch, +y towards the head, z up from the seat.
const BASE={pelvis:[0,0,100],belly:[0,170,128],chest:[0,340,195],neck:[0,480,290],head:[0,548,385],crown:[0,556,455],hip:[84,-20,98],knee:[92,-370,255],ankle:[88,-660,58],toe:[96,-800,45],shoulder:[165,440,215],elbow:[285,655,330],wrist:[118,705,330],hand:[52,665,330]}
const SIDED=['hip','knee','ankle','toe','shoulder','elbow','wrist','hand'],flip=p=>[-p[0],p[1],p[2]]
const rotX=(p,a)=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [p[0],c*p[1]-s*p[2],s*p[1]+c*p[2]]}
const rotY=(p,a)=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c*p[0]-s*p[2],p[1],s*p[0]+c*p[2]]}       // + turns "up" towards the front of the couch (-x)
const rotZ=(p,a)=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c*p[0]-s*p[1],s*p[0]+c*p[1],p[2]]}
const FLAT={up:0,roll:0,bend:0,side:0}
const who={at:[-1560,130],P:{...FLAT},from:null,to:null,t:1,turn:0,nod:0,look:null,J:null,mesh:null,dirty:true}
/** Where every joint is. P: up (raised at the hip, deg), roll (chest turned towards the front of the couch, deg), bend (sideways at the waist, deg), side (head across, mm). */
function pose(P,turn=0,nod=0){
 const J={lat:{}},O=[0,30,100],body=(p,w)=>add(O,rotZ(rotX(sub(p,O),P.up*w),-P.bend*w))
 for(const [n,w] of [['pelvis',0],['belly',.55],['chest',1],['neck',1],['head',1],['crown',1]])J[n]=body(BASE[n],w)
 const back=rotX([0,0,1],P.up);{const h=J.head;J.head=add(J.neck,rotX(sub(h,J.neck),-P.up*.8));J.crown=add(J.head,rotX(sub(J.crown,h),-P.up*.8))}
 for(const n of ['head','crown'])J[n]=add(J[n],[P.side,0,0]);J.neck=add(J.neck,[P.side*.4,0,0])
 const hd=sub(J.head,BASE.head)
 for(const s of [1,-1])for(const n of SIDED){
  const b=s>0?BASE[n]:flip(BASE[n]);let p=b
  if(n==='shoulder'){const c=[0,b[1],BASE.chest[2]+35];p=body(add(c,rotY(sub(b,c),P.roll)),1)}
  else if(['elbow','wrist','hand'].includes(n))p=add(b,hd)
  J[n+(s>0?'+':'-')]=p
 }
 const lat=r=>norm(rotZ(rotY([1,0,0],r),-P.bend))
 J.lat={low:lat(P.roll*.25),mid:lat(P.roll*.7),top:lat(P.roll)}
 // the head: it faces the feet, turned with the chest, plus what the neck adds
 const yaw=P.roll*.9+turn,pitch=nod,f=norm([-Math.sin(yaw*D)*Math.cos(pitch*D),-Math.cos(yaw*D)*Math.cos(pitch*D),-Math.sin(pitch*D)]),side=norm(cr([0,0,1],f)),up=cr(f,side)
 J.face={f,up,right:mulS(side,-1),yaw,mid:add(J.head,mulS(up,24))};J.crown=add(J.head,mulS(up,70))
 J.eye=add(add(J.face.mid,mulS(f,80)),mulS(up,4))
 return J
}
const NOD0=0
const segs=J=>{const s=[['spine1',J.pelvis,J.belly,J.lat.low],['spine2',J.belly,J.chest,J.lat.mid],['spine3',J.chest,J.neck,J.lat.top]]
 for(const k of ['+','-'])s.push(['thigh'+k,J['hip'+k],J['knee'+k],[1,0,0]],['shin'+k,J['knee'+k],J['ankle'+k],[1,0,0]],['foot'+k,J['ankle'+k],J['toe'+k],[1,0,0]],['upper'+k,J['shoulder'+k],J['elbow'+k],[0,0,1]],['fore'+k,J['elbow'+k],J['wrist'+k],[0,0,1]],['hand'+k,J['wrist'+k],J['hand'+k],[0,0,1]])
 const out=s.map(([n,a,b,l])=>{const e=norm(sub(b,a)),x=norm(sub(l,mulS(e,dp(l,e))));return {n,o:a,R:[x,e,cr(x,e)]}});out.push({n:'head',o:J.head,R:[J.face.right,J.face.f,J.face.up]});return out}
/** The body as round bars [a, b, radius at a, radius at b, which bone]. */
function bars(J){
 const o=(n,l,x)=>add(J[n],mulS(l,x)),list=[]
 for(const s of [1,-1]){const k=s>0?'+':'-'
  list.push([o('pelvis',J.lat.low,52*s),o('belly',J.lat.low,48*s),96,88,'spine1'],[o('belly',J.lat.mid,48*s),o('chest',J.lat.mid,72*s),88,96,'spine2'],[o('chest',J.lat.top,72*s),o('neck',J.lat.top,18*s),96,58,'spine3'],
   [J.chest,J['shoulder'+k],90,62,'spine3'],[J['shoulder'+k],J['elbow'+k],58,40,'upper'+k],[J.pelvis,J['hip'+k],97,88,'spine1'],[J['hip'+k],J['knee'+k],88,60,'thigh'+k],[J['knee'+k],J['ankle'+k],58,43,'shin'+k],
   [J['elbow'+k],J['wrist'+k],38,28,'fore'+k],[J['wrist'+k],J['hand'+k],29,33,'hand'+k],[J['ankle'+k],J['toe'+k],41,33,'foot'+k])
 }
 list.push([J.neck,J.head,54,58,'head'],[J.head,J.crown,80,82,'head']);return list
}
const barDist=(p,b)=>{const dx=b[1][0]-b[0][0],dy=b[1][1]-b[0][1],dz=b[1][2]-b[0][2],ex=p[0]-b[0][0],ey=p[1]-b[0][1],ez=p[2]-b[0][2],l=dx*dx+dy*dy+dz*dz||1,t=clamp((ex*dx+ey*dy+ez*dz)/l,0,1);return Math.hypot(ex-dx*t,ey-dy*t,ez-dz*t)-b[2]-(b[3]-b[2])*t}
const toBodyOf=p=>[p[1]-who.at[1],-(p[0]-who.at[0]),p[2]-SEAT],toRoom=p=>[who.at[0]-p[1],who.at[1]+p[0],SEAT+p[2]],dirRoom=d=>[-d[1],d[0],d[2]]
/** Distance from a point in the room to the body. */
function bodyDist(p,B=who.bars){const q=toBodyOf(p);let d=1e9;for(const b of B)d=Math.min(d,barDist(q,b));return d}
/** What someone whose head is where J has it sees of a point in the room: the eyes once the head has turned to it, and how far the neck has turned. */
function gaze(P,p){
 const J0=pose(P),m=J0.face.mid,d=norm(sub(toBodyOf(p),m)),yaw=Math.atan2(-d[0],-d[1])/D,neck=wrap(yaw-J0.face.yaw),down=Math.asin(clamp(-d[2],-1,1))/D
 const t=clamp(neck,-60,60),n=clamp(down*.6,-10,30),J=pose(P,t,n);return {eye:toRoom(J.eye),neck,down,turn:t,nod:n}      // the eyes do the rest of looking down
}
const SIZE=.93                                              // the figure is a little taller than the bones used here: drawn at this size, joint for joint the same
/** The figure's pose for the joints J: it lounges on its back, head up, the hands behind the head. */
function figurePose(J){
 const u=p=>mulS(p,1/SIZE),chest=norm(sub(J.neck,J.belly)),mid=(a,b)=>mulS(add(a,b),.5),P={at:u(J.pelvis),up:norm(add(norm(sub(J.belly,J.pelvis)),mulS(chest,.35))),lat:J.lat.low,upC:chest,latC:J.lat.top,upH:norm(add(J.face.up,mulS(chest,.18))),latH:mulS(J.face.right,-1),hands:[],feet:[]}
 for(const k of ['+','-']){const s=k==='+'?1:-1
  P.hands.push({to:u(J['wrist'+k]),pole:sub(J['elbow'+k],mid(J['shoulder'+k],J['wrist'+k])),dir:norm(sub(J['hand'+k],J['wrist'+k])),palm:norm(add(sub(J.head,J['hand'+k]),[0,0,40]))})
  P.feet.push({to:u(add(J['ankle'+k],[0,0,8])),pole:sub(J['knee'+k],mid(J['hip'+k],J['ankle'+k])),dir:norm(sub(J['toe'+k],J['ankle'+k]))})}
 for(let n=0;n<3;n++){const q=FIGURE.solvePose(P).J,e=sub(u(J.neck),q.neck);P.at=add(P.at,mulS(e,.5));P.upC=norm(add(mulS(P.upC,380),mulS(e,.5)))}
 {const e=sub(u(J.head),FIGURE.solvePose(P).J.head),l=len(e);P.at=add(P.at,[e[0]*.2,e[1]*.25,0]);P.reach=mulS(e,.75*Math.min(1,44/(.75*l||1)))}
 return P
}
/** The person: play3d-figure.js, bent to the same joints that the planning above uses. */
function buildPerson(){
 who.fig=FIGURE.make({man:true,top:'hoodie',shirt:'#d09a3f',bottom:'jeans',trousers:'#46566b',socks:'#efe7d6',sockTip:'#b4573a',hairStyle:'curly',hair:'#3a2a20',beard:'short',skin:FIGURE.TONES.olive,smile:.8,age:.25,gaze:[0,-9]});who.fig.build()
 const p=(w,h,t,o,c,mat)=>{const g=[put(DECOR.pillow(w,h,t,{flat:true,seed:o}),{color:c,mat})];return g}
 who.prop=[p(480,390,165,4,'#b4573a','linen'),p(420,300,140,8,'#e9dfc9','linen')]
}
/** Bends the figure to the pose the person is in now, and moves the cushions with it. */
function showPerson(){
 const J=who.J,room=mul(move(who.at[0],who.at[1],SEAT),turnZ(90))
 who.fig.pose(figurePose(J));who.fig.place(mul(room,[SIZE,0,0,0,0,SIZE,0,0,0,0,SIZE,0,0,0,0,1]))
 const T=J.lat.top,e=norm(sub(J.neck,J.chest)),x=norm(sub(T,mulS(e,dp(T,e)))),z=cr(x,e),c=add(add(J.chest,mulS(e,70)),mulS(z,-150));c[2]=Math.max(c[2],70)
 const M=[mul(room,[...x,0,...e,0,...z,0,...c,1]),mul(room,mul(move(J.head[0]*.8,J.head[1]+90,J.head[2]-105),turnX(38)))];who.prop.forEach((l,k)=>{for(const o of l)o.model=M[k]})
}
/** The person's body for planning: where it is now, or where it is going if it is on the move. */
function settle(){const P=who.to||who.P;who.bars=bars(pose(P,who.turn,who.nod))}
function stepPerson(dt){
 if(who.to){
  who.t=Math.min(1,who.t+dt/1.5);const u=smooth(who.t);who.P=Object.fromEntries(Object.keys(FLAT).map(k=>[k,who.from[k]+(who.to[k]-who.from[k])*u]));who.dirty=true
  if(who.t>=1){who.P=who.to;who.to=null;st.moved=true}
 }
 if((who.wait=(who.wait||0)+dt)<1/40)return
 dt=who.wait;who.wait=0;let turn=0,nod=0;if(who.look){const g=gaze(who.P,who.look());turn=g.turn;nod=g.nod}
 const e=1-Math.exp(-dt/.35);if(Math.abs(turn-who.turn)+Math.abs(nod-who.nod)>.05){who.turn+=(turn-who.turn)*e;who.nod+=(nod-who.nod)*e;who.dirty=true}
}
const eyes=()=>toRoom(pose(who.P,who.turn,who.nod).eye)

// ================= the couch and what lies on it =================
const items=[]                                             // {name, obj, x, y, a, hx, hy (half sizes), r (round), z (how it stands), on}
const itemDist=(o,x,y)=>{const dx=x-o.x,dy=y-o.y;if(o.r)return Math.hypot(dx,dy)-o.r;const c=Math.cos(o.a*D),s=Math.sin(o.a*D),u=Math.abs(c*dx+s*dy)-o.hx,v=Math.abs(-s*dx+c*dy)-o.hy;return Math.hypot(Math.max(u,0),Math.max(v,0))+Math.min(Math.max(u,v),0)}
const itemModel=o=>{const m=mul(move(o.x,o.y,SEAT),turnZ(o.a));for(const q of o.obj){q.model=m;q.visible=o.on}}
function buildItems(){
 const Q=DECOR,B=DECOR_BED,L=DECOR_LIVING,add_=(name,dims,obj)=>items.push({name,on:false,x:0,y:0,a:0,...dims,obj}),made=l=>B.putParts(l)
 add_('the cushion',{hx:148,hy:148},Q.piece({},to=>{to({color:'#6f8f8a',mat:'linen'},moved(Q.pillow(298,298,122,{flat:true,seed:6}),move(0,0,60)))}))
 add_('the book',{hx:95,hy:65},made(B.bookParts({w:186,h:128,t:20,color:'#a8452f'})))
 add_('the TV remote',{hx:85,hy:21},L.remote({l:168,w:41,h:17}))
 // a bowl of popcorn
 add_('the snack bowl',{r:80},Q.piece({},to=>{to({color:'#3f6f7a',mat:'ceramic'},Q.lathe(0,0,[[0,0],[34,0],[36,5],[58,18],[74,38],[78,52],[74,52],[56,24],[0,14]],40));const g=[[],[]];let n=5;const q=()=>(n=(n*16807)%2147483647)/2147483647
  for(let k=0;k<58;k++){const a=k*2.4,r=64*Math.sqrt((k+.3)/58),z=40+16*(1-(r/64)**2)+q()*5,x=Math.cos(a)*r,y=Math.sin(a)*r,s=7+q()*3;for(let j=0;j<3;j++){const b=q()*6;g[k%4?0:1].push(cushion([x+Math.cos(b)*s*.55,y+Math.sin(b)*s*.55,z+(j-1)*2.6],[s*.72,s*.72,s*.66],1,1,6))}}
  to({color:'#f7edd2',mat:'cotton'},g[0]);to({color:'#ecd391',mat:'cotton'},g[1])}))
 // headphones lying flat: two padded cups, a padded band, the slides between them
 add_('the headphones',{hx:92,hy:66},Q.piece({},to=>{const arc=(r,h,z,a0=0,a1=1,n=22)=>Array.from({length:n+1},(_,k)=>{const a=(a0+(a1-a0)*k/n)*Math.PI;return [-Math.cos(a)*r,Math.sin(a)*h-8,z]}),D_={color:'#2f343a',mat:'plastic'},P={color:'#3b3230',mat:'leather'}
  to(D_,tube(arc(78,72,20),4.4,10));to(P,tube(arc(77,71,20,.24,.76),7.4,12));to({color:'#b9bdbf',mat:'metal'},tube(arc(78,72,20,.06,.20,6),3,8),tube(arc(78,72,20,.80,.94,6),3,8))
  for(const s of [-1,1]){const T=mul(move(s*72,-26,21),turnZ(s*90)),c=(g)=>moved(g,mul(T,turnX(90)));to(D_,c(Q.lathe(0,0,[[0,-15],[25,-15],[31,-10],[33,-3],[33,3],[0,3]],30)));to(P,c(Q.lathe(0,0,[[33,3],[35,8],[33,14],[27,16],[21,13],[19,6]],30)));to({color:'#1d2023',mat:'cloth'},c(disc(0,0,5,20,24)));to({color:'#c98a5b',mat:'metal'},c(ring([0,0,-15.4],15,1.1,[0,0,1],26)))}}))
 add_('the toy car',{hx:47,hy:30},made(B.carParts(45,27,46,'#d8a02f')))
 const fr={mat:'knit',dynamic:true};blanket.obj=put({p:new Array(12).fill(0),n:new Array(12).fill(0),i:[0,1,2]},{...fr,color:'#dfe3d2'});blanket.band=put({p:new Array(12).fill(0),n:new Array(12).fill(0),i:[0,1,2]},{...fr,color:'#b4573a'});blanket.fringe=put({p:new Array(12).fill(0),n:new Array(12).fill(0),i:[0,1,2]},{color:'#e9e6d6',mat:'wool',dynamic:true})
}
const disc=(x,y,z,r,n)=>DECOR.disc(x,y,z,r,n)
/** Draws the throw on the heights worked out in layBlanket: a finer sheet with a rounded hem, two woven bands, and a fringe on its two short ends. */
function drawBlanket(z,h,on,edge){
 const b=blanket,{nx,ny,G}=b,A=Float32Array.from(z);for(let r=0;r<4;r++){const c=Float32Array.from(A);for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const k=j*nx+i;if(c[k])continue;let s=0,n=0;for(let v=-1;v<2;v++)for(let u=-1;u<2;u++){const w=(j+v)*nx+i+u;if(i+u>=0&&i+u<nx&&j+v>=0&&j+v<ny&&c[w]){s+=c[w];n++}}if(n)A[k]=s/n}}
 const zAt=(x,y)=>{const u=clamp((x-b.x0)/G,0,nx-1.01),v=clamp((y-b.y0)/G,0,ny-1.01),i=Math.floor(u),j=Math.floor(v),p=u-i,q=v-j,k=j*nx+i;return (A[k]*(1-p)+A[k+1]*p)*(1-q)+(A[k+nx]*(1-p)+A[k+nx+1]*p)*q}
 const {mid,wide,front,back,fold}=edge,NU=58,NV=52,F=(u,v,o=0)=>{const y=front+(back-front)*v,m=mid(y),e=wide(y),x=m+(u*2-1)*e,yy=y+Math.sin(x*.017+fold[3])*14*(1-v),l=zAt(x,yy),hem=Math.min(u,1-u,v,1-v),loose=l<SEAT+9?1:.55
  return [x,yy,l+loose*(4.5+5*Math.sin(x*fold[0]*3+y*fold[1]+fold[2])*Math.sin(y*fold[1]*2.2+fold[3]))+1.6*Math.sin(x*.09+y*.05)*Math.sin(y*.071-x*.02)-(hem<.012?5:0)+o]}
 const s=DECOR.sheet(NU,NV,(u,v)=>F(u,v)),hem=[];for(let k=0;k<=NU;k++)hem.push(F(k/NU,0,-1));for(let k=1;k<=NV;k++)hem.push(F(1,k/NV,-1));for(let k=NU-1;k>=0;k--)hem.push(F(k/NU,1,-1));for(let k=NV-1;k>0;k--)hem.push(F(0,k/NV,-1))
 const show=(o,g)=>refresh(o.mesh,{p:g.p,n:g.n||P3.normals(g.p,g.i,true),i:g.i});show(b.obj,merge([s,tube(hem,4,6,true)]))
 show(b.band,merge([[.06,.12],[.14,.155],[.845,.86],[.88,.94]].map(([a,c])=>DECOR.sheet(3,NV,(u,v)=>F(a+(c-a)*u,.012+v*.976,1.7)))))
 const f=[];for(const u of [0,1])for(let k=0;k<44;k++){const v=(k+.5)/44,p=F(u,v),d=u?1:-1,q=[p[0]+d*30,p[1]+4*Math.sin(k*2.3)],g=Math.max(SEAT+2,Math.min(p[2]-3,zAt(...q)+3));f.push(tube([[p[0]-d*2,p[1],p[2]],[p[0]+d*13,p[1]+2*Math.sin(k*2.3),(p[2]+g)/2+1],[q[0],q[1],g]],2.1,5))}show(b.fringe,merge(f))
}
/** A throw over the lower legs. A sheet of heights: let down over the legs until it hangs on them, with folds where it lies loose. */
const blanket={on:false,G:20,cells:[],nx:0,ny:0,x0:0,y0:0,z:null}
function layBlanket(){
 const b=blanket;b.on=rnd()<.8;for(const o of [b.obj,b.band,b.fringe])o.visible=b.on;b.cells=[];if(!b.on)return
 const G=b.G,cx=who.at[0]+between(560,680),y0=between(-235,-20),y1=310,half=between(210,300),skew=between(-.35,.35),f1=between(.018,.03),f2=between(.02,.034),p1=rnd()*6,p2=rnd()*6
 b.x0=cx-half-120;b.y0=y0-50;b.nx=Math.ceil((2*half+240)/G)+1;b.ny=Math.ceil((y1-y0+60)/G)+1
 const {nx,ny}=b,id=(i,j)=>j*nx+i,on=new Uint8Array(nx*ny),h=new Float32Array(nx*ny),z=new Float32Array(nx*ny)
 for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){
  const x=b.x0+i*G,y=b.y0+j*G,mid=cx+skew*(y-100),e=Math.sin(y*.021+p1)*16,ok=Math.abs(x-mid)<half+e&&y>y0+Math.sin(x*.017+p2)*20&&y<y1;if(!ok)continue
  on[id(i,j)]=1;let t=SEAT;if(bodyDist([x,y,SEAT+160])<200){t=SEAT+420;for(let n=0;n<60;n++){const d=bodyDist([x,y,t]);if(d<1||t<=SEAT)break;t-=Math.max(1,d*.85)}t=Math.max(t,SEAT)}
  h[id(i,j)]=z[id(i,j)]=t>SEAT+2?t+15:t+4                  // over the legs a little higher: the drawn skin is fuller than the bars where they meet
 }
 for(let n=0;n<160;n++)for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const k=id(i,j);if(!on[k])continue;let s=0,c=0;for(const [a,d] of [[1,0],[-1,0],[0,1],[0,-1]]){const u=i+a,v=j+d;if(u>=0&&v>=0&&u<nx&&v<ny&&on[id(u,v)]){s+=z[id(u,v)];c++}}if(c)z[k]=Math.max(h[k],s/c-.9)}
 for(let j=0;j<ny;j++)for(let i=0;i<nx;i++)if(on[id(i,j)])b.cells.push([b.x0+i*G,b.y0+j*G])
 drawBlanket(z,h,on,{mid:y=>cx+skew*(y-100),wide:y=>half+Math.sin(y*.021+p1)*16,front:y0,back:y1-6,fold:[f1,f2,p1,p2]})
}

// ================= where can it stand, and what would the screen look like from there =================
const G=25,NX=Math.floor((COUCH.x1-COUCH.x0)/G)+1,NY=Math.floor((COUCH.y1-COUCH.y0)/G)+1,NA=24
const M_={g:15,nx:0,ny:0,free:null},R_={person:28,thing:10,edge:26}      // how far the robot keeps from the person, from things, and its feet from the front edge
M_.nx=Math.ceil((COUCH.x1-COUCH.x0)/M_.g)+1;M_.ny=Math.ceil((COUCH.y1-COUCH.y0)/M_.g)+1;M_.free=new Float32Array(M_.nx*M_.ny)
/** For every spot on the seat: how much room there is round it, with the wanted margins taken off. */
function* survey(without){
 settle();const things=items.filter(o=>o.on&&o!==without),cells=blanket.on?blanket.cells:[],rows=new Map();for(const c of cells){const k=Math.floor(c[1]/60);if(!rows.has(k))rows.set(k,[]);rows.get(k).push(c)}
 for(let j=0;j<M_.ny;j++){
  const y=COUCH.y0+j*M_.g,k=Math.floor(y/60),close=[-2,-1,0,1,2].flatMap(n=>rows.get(k+n)||[])
  for(let i=0;i<M_.nx;i++){
   const x=COUCH.x0+i*M_.g;let d=Math.min(x-COUCH.x0-5,COUCH.y1-5-y)
   if(d>0)for(const z of [20,60,100,140])d=Math.min(d,bodyDist([x,y,SEAT+z])-R_.person)
   for(const o of things)d=Math.min(d,itemDist(o,x,y)-R_.thing)
   for(const c of close)d=Math.min(d,Math.hypot(x-c[0],y-c[1])-blanket.G/2-R_.thing)
   M_.free[j*M_.nx+i]=d
  }
  if(j%4===0)yield
 }
}
const room_=(x,y)=>{const u=(x-COUCH.x0)/M_.g,v=(y-COUCH.y0)/M_.g;if(v<0)return u<0?-99:200;if(u<0||v>M_.ny-1)return -99;const i=Math.min(Math.floor(u),M_.nx-2),j=Math.min(Math.floor(v),M_.ny-2),a=u-i,b=v-j,F=M_.free,k=j*M_.nx+i;if(u>M_.nx-1)return 200;return (F[k]*(1-a)+F[k+1]*a)*(1-b)+(F[k+M_.nx]*(1-a)+F[k+M_.nx+1]*a)*b}
// the robot's outline on the seat: round everything it is made of, standing, stepping and sitting; and the phone sticking out behind while it is carried
const HULL=(()=>{
 const pts=[];for(const h of [34,.3])legs.forEach((_,i)=>{for(const dx of h>1?[-12,0,12]:[0]){const n=home(i),q=place(i,[n[0]+dx,n[1],-h]);if(q)for(const b of boxes(i,q))for(const s of [-1,1])for(const t of [-1,1])for(const r of [-1,1])pts.push([0,1].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k]))}})
 const g=PIV[0]-Math.sin(CARRY*D)*PH-3;pts.push([g,-36],[g,36],[70,-76],[70,76]);pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1])
 const half=list=>{const o=[];for(const p of list){while(o.length>1&&(o[o.length-1][0]-o[o.length-2][0])*(p[1]-o[o.length-2][1])-(o[o.length-1][1]-o[o.length-2][1])*(p[0]-o[o.length-2][0])<=0)o.pop();o.push(p)}o.pop();return o}
 const h=[...half(pts),...half(pts.slice().reverse())],out=[[0,0,1],[60,0,1],[-60,0,1]]
 h.forEach((p,n)=>{const q=h[(n+1)%h.length],m=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/22);for(let k=0;k<m;k++)out.push([p[0]+(q[0]-p[0])*k/m,p[1]+(q[1]-p[1])*k/m,0])});return out
})()
/** Does the robot fit at a pose? extra: more room than the margins ask for. */
function fits(p,extra=0){
 if(room_(p[0],p[1])<124+extra)return false                // it is nowhere narrower than this
 const c=Math.cos(p[2]*D),s=Math.sin(p[2]*D)
 for(const [x,y] of HULL)if(room_(p[0]+c*x-s*y,p[1]+s*x+c*y)<extra)return false
 for(let i=0;i<4;i++){const n=home(i),x=p[0]+c*n[0]-s*n[1],y=p[1]+s*n[0]+c*n[1];if(y<COUCH.y0+R_.edge||y>COUCH.y1-14||x>COUCH.x1-14)return false}
 return true
}
const phoneAt=(p,tau,z=SEAT+.3)=>{const g=glass(tau),c=onGlass(g,0,PH/2,0),a=Math.cos(p[2]*D),b=Math.sin(p[2]*D);return {c:[p[0]+a*c[0],p[1]+b*c[0],z+c[2]],n:[a*g.n[0],b*g.n[0],g.n[2]]}}
/** How the screen would look from the person's eyes with the robot at p: p's heading may be left out (null) to have it face them. */
function sight(P,p){
 let th=p[2]??0,tau=30,e,s
 for(let k=0;k<5;k++){s=phoneAt([p[0],p[1],th],tau);e=gaze(P,s.c);const d=sub(e.eye,s.c);if(p[2]==null)th=Math.atan2(d[1],d[0])/D;tau=clamp(Math.atan2(d[2],d[0]*Math.cos(th*D)+d[1]*Math.sin(th*D))/D,T_MIN,T_MAX)}
 s=phoneAt([p[0],p[1],th],tau);const d=sub(e.eye,s.c),dist=len(d);return {th,tau,dist,off:Math.acos(clamp(dp(d,s.n)/dist,-1,1))/D,neck:Math.abs(e.neck),eye:e.eye,mid:s.c}
}
/** Is the line from the eyes to the screen free of the person's own body and of the clutter? */
function clearView(s,B=who.bars){for(let t=.2;t<.95;t+=.05){const p=mix(s.eye,s.mid,t);if(bodyDist(p,B)<12)return false}return true}
const grade=s=>Math.abs(s.dist-430)/6+s.off*1.5+Math.max(0,s.neck-12)*.6+Math.max(0,34-strokeAt(s.tau).len)*1.5
const good=s=>s.dist>320&&s.dist<760&&s.off<25&&s.neck<58&&strokeAt(s.tau).len>=22
const nodeOf=(i,j,a)=>(j*NX+i)*NA+a,poseOf=n=>{const a=n%NA,k=(n-a)/NA;return [COUCH.x0+k%NX*G,COUCH.y0+Math.floor(k/NX)*G,wrap(a*15)]}
/** Every pose the robot can walk to from where it is, cheapest way first. */
function* flood(from){
 const N=NX*NY*NA,cost=new Float32Array(N).fill(1e9),prev=new Int32Array(N).fill(-1),ok=new Int8Array(N),fit=n=>{if(!ok[n])ok[n]=fits(poseOf(n))?1:-1;return ok[n]>0}
 let s=-1,best=1e9;const i0=Math.round((from[0]-COUCH.x0)/G),j0=Math.round((from[1]-COUCH.y0)/G),a0=Math.round(from[2]/15)
 for(let di=-2;di<=2;di++)for(let dj=-2;dj<=2;dj++)for(let da=-1;da<=1;da++){const i=i0+di,j=j0+dj;if(i<0||j<0||i>=NX||j>=NY)continue;const n=nodeOf(i,j,((a0+da)%NA+NA)%NA),q=poseOf(n),d=Math.hypot(q[0]-from[0],q[1]-from[1])+Math.abs(wrap(q[2]-from[2]));if(d<best&&fit(n)){best=d;s=n}}
 if(s<0)return {cost,prev,s}
 const line=[[s]]                                           // nodes waiting, by whole cost: the cheapest are looked at first
 cost[s]=0;let count=0
 for(let c=0;c<line.length;c++)if(line[c])for(const n of line[c]){
  if(cost[n]!==c)continue;if(++count%2500===0)yield
  const a=n%NA,k=(n-a)/NA,i=k%NX,j=(k-i)/NX,go=(m,w)=>{const t=c+Math.round(w);if(t<cost[m]&&fit(m)){cost[m]=t;prev[m]=n;(line[t]||(line[t]=[])).push(m)}}
  go(nodeOf(i,j,(a+1)%NA),14);go(nodeOf(i,j,(a+NA-1)%NA),14)
  for(let di=-1;di<=1;di++)for(let dj=-1;dj<=1;dj++){if(!di&&!dj||i+di<0||j+dj<0||i+di>=NX||j+dj>=NY)continue;const w=G*Math.hypot(di,dj),off=Math.abs(wrap(Math.atan2(dj,di)/D-a*15));go(nodeOf(i+di,j+dj,a),w*(1+.35*off/180))}
 }
 return {cost,prev,s,count}
}
/** The way to a node as a few straight stretches, each checked for room all along. */
function wayTo(F,n,last){
 const all=[];for(let k=n;k>=0;k=F.prev[k])all.unshift(poseOf(k));if(last)all.push(last)
 const ok=(a,b)=>{const da=wrap(b[2]-a[2]);if(Math.abs(da)>32)return false;const m=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])/10)+3;for(let k=0;k<=m;k++)for(const t of [k/m,Math.min(1,k/m*2)])if(!fits([a[0]+(b[0]-a[0])*k/m,a[1]+(b[1]-a[1])*k/m,a[2]+da*t],2))return false;return true}
 const out=[];let k=0;while(k<all.length-1){let j=Math.min(all.length-1,k+40);while(j>k+1&&!ok(all[k],all[j]))j--;out.push(all[j]);k=j}
 return out
}
/** The best place to hold the phone from that the robot can also get to. */
function* findPlace(from=sim.pose,without){
 yield* survey(without);const P=who.to||who.P,F=yield* flood(from),B=who.bars,list=[]
 const look=(i,j)=>{
  const x=COUCH.x0+i*G,y=COUCH.y0+j*G,l=Math.hypot(x-who.at[0]+500,y-who.at[1]);if(i<0||j<0||i>=NX||j>=NY||l<230||l>760||room_(x,y)<124)return
  const s=sight(P,[x,y,null]);if(!good(s))return
  const n=nodeOf(i,j,((Math.round(s.th/15)%NA)+NA)%NA);if(F.cost[n]>1e8||!fits([x,y,s.th],2))return
  list.push({...s,p:[x,y,s.th],n,i,j,score:grade(s)+F.cost[n]*.006})
 }
 for(let i=0;i<NX;i++){for(let j=i%2;j<NY;j+=2)look(i,j);if(i%4===0)yield}
 list.sort((a,b)=>a.score-b.score);for(const s of list.slice(0,3))for(const [a,b] of [[1,0],[-1,0],[0,1],[0,-1]])look(s.i+a,s.j+b)
 list.sort((a,b)=>a.score-b.score);st.places=list.length
 for(const s of list)if(clearView(s,B)){s.way=wayTo(F,s.n,s.p);return s}
 return null
}
function* findExit(without){
 yield* survey(without);const F=yield* flood(sim.pose),o=station.pose.out,i=Math.round((o[0]-COUCH.x0)/G),j=Math.round((o[1]-COUCH.y0)/G);let best=null
 for(let di=-2;di<=2;di++)for(let dj=-3;dj<=3;dj++){const n=nodeOf(i+di,j+dj,6);if(F.cost[n]<1e8&&(!best||Math.abs(di)+Math.abs(dj)<best.d))best={n,d:Math.abs(di)+Math.abs(dj)}}
 return best?{way:wayTo(F,best.n)}:null
}

// ================= what is on the phone: small moving pictures made of flat shapes, all original =================
const scr={i:0,off:0,v:0,goal:0,touch:null,play:true,t:0,on:0,want:0,night:false,dirty:true,pool:[]}
const circ=(x,y,r,ry=r,n=22,a0=0)=>Array.from({length:n},(_,k)=>{const a=k/n*2*Math.PI,c=Math.cos(a)*r,s=Math.sin(a)*ry;return [x+c*Math.cos(a0)-s*Math.sin(a0),y+c*Math.sin(a0)+s*Math.cos(a0)]})
const rect=(x0,y0,x1,y1)=>[[x0,y0],[x1,y0],[x1,y1],[x0,y1]],bands=(cols,y0,y1)=>cols.map((c,k)=>[c,[rect(-SW,y0+(y1-y0)*k/cols.length,SW,y0+(y1-y0)*(k+1)/cols.length+.2)]])
const ridge=(f,y0=0,n=22)=>Array.from({length:n},(_,k)=>{const a=-SW+2*SW*k/n,b=-SW+2*SW*(k+1)/n;return [[a,y0],[b,y0],[b,f(b)],[a,f(a)]]})
const CLIPS=[
 t=>[...bands(['#f7c37b','#f3a36b','#e07a63','#a65a76'],62,SH),['#fff0b8',[circ(4,86-t*.8,12)]],['#2f6f8f',[rect(-SW,0,SW,63)]],...[0,1,2,3].map(k=>[['#3c86a3','#347896','#2a6482','#21536f'][k],[ridge(x=>56-k*14+2.2*Math.sin(x*.22+t*(1.6+k*.4)+k*2),0,18)].flat()]),['#5a3a2e',[[[-16+t*2.2%50-8,50],[2+t*2.2%50-8,50],[6+t*2.2%50-8,56],[-20+t*2.2%50-8,56]]]],['#fdf6e6',[[[-7+t*2.2%50-8,57],[5+t*2.2%50-8,57],[-7+t*2.2%50-8,80]]]]],
 t=>[...bands(['#cfe6ea','#a9d0dd','#82b6cf','#5e97bb'],40,SH),['#ffffff',[0,1,2].flatMap(k=>{const x=((k*31+t*(3+k))%100)-50,y=112-k*13;return [circ(x,y,8,4),circ(x+7,y+3,7,5),circ(x+13,y,7,3.6)]})],['#8fa9b8',ridge(x=>66+12*Math.sin((x+t*1.5)*.1)+6*Math.sin((x+t*1.5)*.27+1))],['#5d8a7a',ridge(x=>46+9*Math.sin((x+t*4)*.085+2)+4*Math.sin((x+t*4)*.2))],['#38685a',ridge(x=>25+7*Math.sin((x+t*9)*.07+4))],['#234a3f',Array.from({length:7},(_,k)=>{const x=((k*17-t*14)%119+119)%119-50,y=14+6*Math.sin(k*3);return [[x-6,y],[x+6,y],[x,y+22]]})],['#1b3a32',[rect(-SW,0,SW,14)]]],
 t=>[['#23203f',[rect(-SW,0,SW,SH)]],['#312c58',[0,1,2,3,4,5,6].map(k=>rect(-SW,k*20+3,SW,k*20+11))],...['#ff8f5a','#ffd166','#7bdff2','#f49ac2','#9ad3b4'].map((c,k)=>{const x=(SW-8)*Math.sin(t*(.9+k*.17)+k),h=Math.abs(Math.sin(t*(1.7+.13*k)+k*1.3)),r=5+k,y=12+r+h*(70+k*9),q=h<.12?.75:1;return [c,[circ(x,y,r/q,r*q)]]}),['#8a7fd0',[rect(-SW,0,SW,11)]]],
 t=>[['#0f3a45',[rect(-SW,0,SW,SH)]],...[3,2,1,0].map(r=>[['#ffe3a3','#ff9f6b','#e4587a','#6d4a9c'][r],Array.from({length:8},(_,k)=>{const a=k/8*2*Math.PI+t*(r%2?-.5:.4)*(1+r*.15),d=8+r*8+2*Math.sin(t*1.7+r);return circ(Math.cos(a)*d,71+Math.sin(a)*d*1.35,9+r*1.6,4+r*1.1,16,Math.atan2(Math.sin(a)*1.35,Math.cos(a)))})]),['#ffffff',[circ(0,71,5+Math.sin(t*3))]]],
 t=>[...bands(['#0a3353','#0e4a72','#13658f','#1b83a8'],0,SH),['#1f7a5c',Array.from({length:6},(_,k)=>{const x=-28+k*11,s=4*Math.sin(t*1.3+k);return [[x-3,0],[x+3,0],[x+s+1,26+k%3*9],[x+s-1,26+k%3*9]]})],...['#ffb347','#ff7a59','#f6e27a'].flatMap((c,k)=>{const d=k%2?-1:1,x=d*(((t*(9+k*4)+k*30)%100)-50),y=48+k*27+4*Math.sin(t*2+k),w=2.5*Math.sin(t*9+k);return [[c,[circ(x,y,10,5.5),[[x-d*8,y],[x-d*17,y+6+w],[x-d*17,y-6+w]]]],['#10202c',[circ(x+d*6,y+1.5,1.3,1.3,8)]]]}),['#bfe6ef',Array.from({length:7},(_,k)=>circ(-26+k*9+2*Math.sin(t*2+k),(t*(12+k*2)+k*37)%SH,1.2+k%3*.6,undefined,10))],['#d9c08a',[rect(-SW,0,SW,7)]]],
 t=>[...bands(['#fde7c8','#f9d3b8','#efb9b4','#c79fbd'],0,SH),['#e39b6d',ridge(x=>34+6*Math.sin((x+t*2)*.09))],['#c9774f',ridge(x=>20+5*Math.sin((x+t*5)*.08+2))],...(()=>{const x=6*Math.sin(t*.7),y=70+8*Math.sin(t*.9);return [['#d14b3f',[circ(x,y+22,17,20)]],['#f4d35e',[circ(x,y+22,10,20)]],['#d14b3f',[circ(x,y+22,4,20)]],['#4a3428',[rect(x-4,y-9,x+4,y-3),[[x-4,y-3],[x-3.2,y-3],[x-10,y+7],[x-11,y+8]],[[x+4,y-3],[x+3.2,y-3],[x+10,y+7],[x+11,y+8]]]]]})(),['#ffffff',[0,1].flatMap(k=>{const u=((k*55+t*5)%104)-52,y=124-k*70;return [circ(u,y,9,3.6),circ(u+8,y+2,7,4.4)]})]],
]
const CLIP_T=9
/** Cuts a flat shape off at the screen's lower and upper edges and sides. */
function trim(poly){
 for(const [k,s,lim] of [[1,1,0],[1,-1,-SH],[0,1,-SW],[0,-1,-SW]]){const o=[];for(let a=0;a<poly.length;a++){const p=poly[a],q=poly[(a+1)%poly.length],u=p[k]*s-lim,v=q[k]*s-lim;if(u>=0)o.push(p);if(u*v<0){const t=u/(u-v);o.push([p[0]+(q[0]-p[0])*t,p[1]+(q[1]-p[1])*t])}}poly=o;if(poly.length<3)return null}
 return poly
}
function showScreen(){
 const groups=[],page=(i,y)=>{const c=CLIPS[((i%CLIPS.length)+CLIPS.length)%CLIPS.length],t=i===scr.i?scr.t:.4;for(const [col,polys] of c(t+2))groups.push([col,polys.map(p=>p.map(([a,b])=>[a,b+y]))])}
 if(scr.night)groups.push(['#101a2b',[rect(-SW,0,SW,SH)]],['#e9dfb2',[circ(0,84,13)]],['#101a2b',[circ(6,88,11.5)]],['#5b6c86',[[-20,112],[18,120],[-9,48],[22,60],[-24,72]].map(([x,y])=>circ(x,y,1.1,1.1,8))])
 else{
  page(scr.i,scr.off);if(scr.off>.01)page(scr.i+1,scr.off-SH);if(scr.off<-.01)page(scr.i-1,scr.off+SH)
  groups.push(['#d8dedd',[rect(-28,4,28,5)]],['#ffffff',[rect(-28,3.6,-28+56*Math.min(1,scr.t/CLIP_T),5.4)]])
  if(!scr.play)groups.push(['#10161a',[circ(0,71,13)]],['#ffffff',[rect(-5.5,64.5,-1.8,77.5),rect(1.8,64.5,5.5,77.5)]])
 }
 groups.forEach(([c,polys],k)=>{
  const w=.35+k*.06,P=[],I=[];for(const q of polys){const p=trim(q);if(!p)continue;const o=P.length/3;for(const [a,b] of p)P.push(a,SV+b,w);for(let j=1;j<p.length-1;j++)I.push(o,o+j,o+j+1)}
  const N=[];for(let j=0;j<P.length;j+=3)N.push(0,0,1);if(!I.length){P.push(0,0,-3,0,0,-3,0,0,-3);N.push(0,0,1,0,0,1,0,0,1);I.push(0,1,2)}
  let o=scr.pool[k];if(!o)o=scr.pool[k]=put({p:P,n:N,i:I},{dynamic:true,cast:false,shine:0});else refresh(o.mesh,{p:P,n:N,i:I})
  if(o.color!==c)o.paint(c);o.used=true
 });scr.pool.forEach((o,k)=>{o.used=k<groups.length})
}
/** The phone's side of it: it only knows where something soft touches its glass. A drag moves the picture with the tip; let go fast or far enough and it goes on to the next. */
function stepScreen(dt){
 const e=pen.held?back([...[0,1,0],0,...trueGlass().u,0,...trueGlass().n,0,...trueGlass().o,1],tipOf(sim.q[0])):null,down=e&&e[2]<=0&&e[2]>-SPRING&&Math.abs(e[0])<SW&&e[1]>SV&&e[1]<SV+SH&&scr.on>.5&&!scr.night
 scr.tip=e
 if(down){
  const T=scr.touch;if(!T)scr.touch={v0:e[1]-scr.off,start:e[1],t:0,last:e[1],speed:0,far:0};else{T.speed+=((e[1]-T.last)/dt-T.speed)*(1-Math.exp(-dt/.02));T.last=e[1];T.t+=dt;T.far=Math.max(T.far,Math.abs(e[1]-T.start));if(T.far>3)scr.off=clamp(e[1]-T.v0,-SH,SH);T.lo=Math.min(T.lo??9,-e[2]);T.hi=Math.max(T.hi??0,-e[2])}
 }else if(scr.touch){
  const T=scr.touch;scr.touch=null;st.press=[T.lo??0,T.hi??0]
  if(T.far<4&&T.t<.6){scr.play=!scr.play;scr.last='tap'}
  else{const go=scr.off>0&&(scr.off>SH*.3||T.speed>60)?1:scr.off<0&&(scr.off<-SH*.3||T.speed<-60)?-1:0;scr.goal=go*SH;scr.v=T.speed;scr.last=go>0?'next':go<0?'back':'none'}
 }
 if(!scr.touch&&(scr.off||scr.goal)){scr.v+=((scr.goal-scr.off)*160-scr.v*24)*dt;scr.off+=scr.v*dt;if(Math.abs(scr.goal-scr.off)<.4&&Math.abs(scr.v)<8||scr.goal&&(scr.off-scr.goal)*Math.sign(scr.goal)>0){if(scr.goal){scr.i+=Math.sign(scr.goal);scr.t=0;scr.play=true}scr.off=scr.goal=scr.v=0}}
 scr.on+=clamp(scr.want-scr.on,-dt*2.5,dt*2.5)
 if(scr.on>.5&&scr.play&&!scr.touch&&!scr.night){scr.t+=dt;if(scr.t>=CLIP_T&&!(st.auto&&st.watching))scr.t=0}
}

// ================= what the robot does =================
const say=t=>{st.said=t;$('#task').textContent=t}
const STEPS=['Ride up from the station with the phone','Work out where you can see it, and walk there','Sit down, tilt the screen to your eyes, take the touch pen','Hold it and scroll until the time is up','Take the phone away','Ride down and leave it on charge']
const phase=n=>{st.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
const clock=s=>Math.floor(Math.max(0,s)/60)+':'+String(Math.floor(Math.max(0,s)%60)).padStart(2,'0')
const onLift=()=>sim.feet.every(f=>station.onPlatform(f[0],f[1],5)),isUp=()=>bot.z>SEAT/2,sitting=()=>station.sitting()
function* tilt(to){cradle.want=to;while(Math.abs(cradle.tau-to)>.05)yield}
/** Moves the arm through some poses, never faster than rate (deg/s) in any joint. */
function* through(list,rate=200){for(const q of list)yield* P3.arm(q,rate)}
function* reachFor(q,held,rate){const w=route(sim.arm.q,q,cradle.tau,held);if(!w)st.forced++;yield* through(w||[q],rate)}
function* takePen(){
 st.what='Taking the pen';sim.order=[0,0,0];while(!P3.still())yield
 sim.arm={leg:0,q:sim.q[0].slice(),from:sim.q[0].slice()}
 yield* reachFor(Q_OPEN,false);yield* P3.arm(Q_CLIP,120);pen.held=true;yield* P3.wait(.15);yield* P3.arm(Q_LIFT,120)
}
/** The pen back in its clip and the foot back on the seat, from wherever the arm is. */
function* stowPen(){
 if(!sim.arm)return
 if(pen.held){
  const e=back([...[0,1,0],0,...trueGlass().u,0,...trueGlass().n,0,...trueGlass().o,1],tipOf(sim.arm.q))
  if(e[2]<HOVER&&Math.abs(e[0])<40&&e[1]>-10&&e[1]<160){const S=strokeAt(cradle.tau),q=fold(onGlass(glass(cradle.tau),e[0],clamp(e[1],S.lo,S.hi),HOVER),S.way);if(q&&allowed(0,q))yield* P3.arm(q,160)}
  yield* reachFor(Q_LIFT,true);yield* P3.arm(Q_CLIP,120);pen.held=false;yield* P3.arm(Q_OPEN,120)
 }
 yield* reachFor([...sim.arm.from.slice(0,3),24],false,170);sim.arm=null
}
/** Moves the tip along the glass: v from a to b while its height above the glass goes w0 to w1. Joint targets 60 times a second, straight lines between them, as servos would get them. */
function* slide(way,a,b,w0,w1,T,ez=x=>x){
 const g=glass(cradle.tau),n=Math.max(1,Math.round(T*60));let from=sim.arm.q.slice()
 for(let k=1;k<=n;k++){
  const t=k/n,v=a+(b-a)*ez(t),q=fold(onGlass(g,LINE,v,w0+(w1-w0)*t),way);if(!q||!allowed(0,q)){st.forced++;return false}
  const to=q.map(x=>Math.round(x/.088)*.088);st.fast=Math.max(st.fast||0,...to.map((x,j)=>Math.abs(x-from[j])*60))
  for(let m=1;m<=4;m++){sim.arm={...sim.arm,q:mix(from,to,m/4)};yield}from=to
 }
 return true
}
/** One touch: 'next' (swipe up), 'back' (swipe down) or 'tap'. The tip feels for the glass first, since the phone never sits quite true. */
function* gesture(kind){
 const S=strokeAt(cradle.tau),g=glass(cradle.tau),lo=S.lo+1,hi=S.hi-1,a=kind==='next'?lo:kind==='back'?hi:(lo+hi)/2,b=kind==='next'?hi:kind==='back'?lo:a
 st.what=kind==='tap'?'Tapping the screen':kind==='next'?'Swiping up':'Swiping down';st.swipes++;st.stroke=Math.abs(b-a);scr.last=null
 const q=fold(onGlass(g,LINE,a,HOVER),S.way);yield* reachFor(q,true,260)
 let w=HOVER;while(w>-PRESS-2.4){w-=.6;yield* slide(S.way,a,a,w+.6,w,1/60);if(scr.tip&&scr.tip[2]<=0)break}        // until the switch in the tip closes
 yield* slide(S.way,a,a,w,w-PRESS,.03);w-=PRESS
 if(kind!=='tap'){const T=Math.abs(b-a)/105;yield* slide(S.way,a,b-(b-a)*.12,w,w,T,x=>x*x*(1.6-.6*x));yield* slide(S.way,b-(b-a)*.12,b,w,w+PRESS+3,.05)}
 yield* slide(S.way,b,b,w+(kind==='tap'?0:PRESS+3),HOVER,.12)
 for(let t=0;t<.05;t+=TICK)yield;if(scr.last===kind)st.good++
 yield* reachFor(Q_LIFT,true,260)
}
function* standUp(){if(sitting()){yield* station.stand()}}
/** Back to a robot standing on four feet with everything put away, whatever it was doing. */
function* recover(){sim.order=[0,0,0];st.watching=false;who.look=null;if(sim.arm)yield* stowPen()}
/** Walks a planned way. False if something moved, or the person did, before it got there. */
function* follow(way){
 for(let k=0;k<way.length;k++){
  const last=k===way.length-1,to=way[k];let n=0
  while(!P3.drive(to,last?60:75,last?4:16,last?1.2:9)){
   if(st.moved||who.to){sim.order=[0,0,0];while(!P3.still())yield;return false}
   if(++n>240*40)break;yield
  }
 }
 while(!P3.still())yield;return true
}
function* waitPerson(){while(who.to)yield}
/** Which thing, if it were gone, would open a way? find: the search that failed. */
function* inTheWay(find){for(const o of items)if(o.on&&(yield* find(o)))return o;return null}
/** Ask for something to be moved and wait a while. True once anything has changed. */
function* askToMove(find){
 st.what='Asking';const o=yield* inTheWay(find)
 say(o?'It cannot get past '+o.name+'. Drag it aside and it will carry on.':'It cannot find a way through here. Drag things aside, or shift, and it will look again.')
 for(let t=0;t<30&&!st.moved&&!who.to;t+=TICK)yield
 return st.moved||!!who.to
}
/** Walk to the best place there is, planning again whenever something changes. */
function* goAndHold(){
 for(let n=0;n<12;n++){
  yield* waitPerson();st.moved=false;st.what='Looking for a place';phase(1);const s=yield* findPlace()
  if(st.moved)continue
  if(!s){if(yield* askToMove(o=>findPlace(sim.pose,o)))continue;return false}
  say('Walking to the best of '+st.places+' places it could reach.');st.aim=s;st.walks++;st.what='Walking'
  if(!(yield* follow(s.way)))continue
  phase(2);st.what='Sitting down';yield* station.sit()
  st.what='Tilting the screen';yield* aim_();scr.want=1;scr.night=false;who.look=()=>screenNow().c;yield* takePen();return true
 }
 return false
}
const screenNow=()=>{const M=P3.robotBase(),g=trueGlass(),c=at(M,onGlass(g,0,PH/2,0)),t=at(M,onGlass(g,0,PH/2,1));return {c,n:sub(t,c)}}
/** What the person sees right now: measured from the figure's eyes and the phone as they are, not from the plan. */
function measure(){const s=screenNow(),e=eyes(),d=sub(e,s.c),dist=len(d);return {dist,off:Math.acos(clamp(dp(d,s.n)/dist,-1,1))/D}}
/** Tilt the cradle to the eyes from where the robot sits. */
function* aim_(){const s=sight(who.P,sim.pose);yield* tilt(s.tau);return s}
function* watch(){
 st.watching=true
 while(st.left>0){
  if(who.to){st.what='Holding still while you move';st.moved=false;yield;continue}
  if(st.moved){
   st.moved=false;yield* P3.wait(.4);settle();const s=sight(who.P,sim.pose)
   if(s.off<7&&good(s)&&clearView(s)){st.tilts++;st.what='Tilting the screen';say('You moved. Tilting the screen is enough: '+Math.round(s.off)+'° off straight on.');yield* aim_()}
   else{
    say('You moved. From here the screen would be '+Math.round(s.off)+'° off'+(s.neck>40?' and hard to turn to':s.dist>650?' and too far':'')+'. Finding a better place.')
    st.watching=false;yield* stowPen();yield* tilt(CARRY);yield* standUp();const ok=yield* goAndHold();if(!ok)return 'lost';st.watching=true;phase(3);say(where())
   }
   continue
  }
  if(st.cmds.length){const c=st.cmds.shift();yield* gesture(c);st.what='Holding the phone';continue}
  if(st.auto&&scr.play&&scr.t>=CLIP_T&&!scr.goal){yield* gesture('next');st.what='Holding the phone';continue}
  st.what='Holding the phone';yield
 }
 st.watching=false;return 'done'
}
const where=()=>{const m=measure(),s=st.aim;return 'Sitting '+Math.round(m.dist/10)+' cm from your eyes'+(s&&s.neck>25?', a '+Math.round(s.neck)+'° turn of the head':'')+'. It was the best of '+st.places+' places it could reach.'}
function* rideUp(){
 if(!station.atTop()){say('Coming up from the station with the phone.');yield* station.ride('up',t=>{st.what=t})}
 st.what='Standing up';yield* standUp();st.what='Stepping onto the seat';yield* P3.walk(station.pose.out,45,5,3)
}
function* leave(text){
 phase(4);st.what='Packing up';who.look=null;scr.night=true;if(text)say(text)
 yield* P3.wait(.8);yield* stowPen();yield* tilt(CARRY);scr.want=0;yield* standUp()
 for(let n=0;;n++){
  yield* waitPerson();st.moved=false;st.what='Walking to the lift'
  const e=yield* findExit();if(st.moved)continue
  if(!e){while(!(yield* askToMove(o=>findExit(o))));continue}
  if(yield* follow(e.way))break
 }
 phase(5);if(!station.atTop()){station.send('up');while(!station.atTop())yield}
 yield* P3.walk(station.pose.out,60,4,3);st.what='Stepping onto the lift';yield* P3.walk(station.pose.on,45,4,2);yield* station.ride('down',t=>{st.what=t})
}
function* job(){
 st.busy=true;st.ended='';st.cmds=[];st.time=0;phase(0);yield* recover()
 st.left=st.ask;st.out=st.near=0;st.near=1e9
 if(onLift()||!isUp())yield* rideUp();else{yield* tilt(CARRY);yield* standUp()}
 phase(1);say('Looking for a place where the screen can face you.')
 if(!(yield* goAndHold())){yield* leave('It got no nearer, so it is taking the phone back.');finish('no place');return}
 phase(3);say(where());const how=yield* watch()
 if(how==='lost'){yield* leave('It found no place from which you could see the screen now, so it is taking the phone back.');finish('no place after a move');return}
 yield* leave(st.early?'Taking it away, as you asked.':minutes(st.asked)+' up, as you asked. It leaves, and the phone goes with it.');finish('done')
}
const minutes=s=>s<100?'One minute is':Math.round(s/60)+' minutes are'
function finish(how){st.busy=false;st.ended=how;st.what='In its station';st.early=false;phase(how==='done'?6:-1);if(how==='done')say('The phone is on charge in the station, '+(st.swipes?st.good+' of '+st.swipes+' touches landed, ':'')+'and you are still on the couch. Press Bring my phone to go again.')}
function* halt(){yield* recover();if(sitting()&&!onLift()){yield* tilt(CARRY);yield* standUp()}scr.want=0;st.busy=false;st.what='Stopped';phase(-1);say('Stopped. The pen is put away and it stands on four feet. Press Bring my phone to go on, or Take it away.')}
function* takeAway(){st.busy=true;yield* recover();if(onLift()||!isUp()){if(!station.atBottom())yield* station.ride('down',t=>{st.what=t});finish('sent back');say('It is in its station.');return}yield* leave('Taking it away.');finish('sent back');say('The phone is in the station.')}

// ================= the visitor =================
/** The person moves: a new pose of the upper body that does not lie down on the robot. */
function shift(big=1){
 if(who.to)return
 for(let n=0;n<60;n++){
  const P={up:between(-5,24),roll:between(6,46),bend:between(-17,5),side:between(-40,40)},far=Math.abs(P.roll-who.P.roll)/2.5+Math.abs(P.up-who.P.up)+Math.abs(P.bend-who.P.bend);if(far<14*big)continue
  if([.25,.5,.75,1].some(u=>robotGap(bars(pose(Object.fromEntries(Object.keys(P).map(k=>[k,who.P[k]+(P[k]-who.P[k])*u])))))<28))continue
  who.from={...who.P};who.to=P;who.t=0;return
 }
}
/** Nearest distance between the robot (with the phone) and the person's body. */
function robotGap(B=who.bars){
 const M=P3.robotBase();let d=1e9;if(sim.pose[0]>COUCH.x1)return d
 const test=(b,T)=>{for(const s of [-1,0,1])for(const t of [-1,0,1])for(const r of [-1,0,1])d=Math.min(d,bodyDist(at(T,[0,1,2].map(k=>b.c[k]+s*b.e[0]*b.u[0][k]+t*b.e[1]*b.u[1][k]+r*b.e[2]*b.u[2][k])),B))}
 sim.q.forEach((q,i)=>boxes(i,q).forEach(b=>test(b,M)));test({c:[0,0,25],u:[[1,0,0],[0,1,0],[0,0,1]],e:[69,76,28]},M);test(slab(cradle.tau,0),M);return d
}
function scatter(){
 for(const o of items)o.on=false
 const want=1+Math.floor(rnd()*3),order=items.map((o,k)=>[rnd(),k]).sort((a,b)=>a[0]-b[0]).map(e=>items[e[1]])
 for(const o of order.slice(0,want))for(let n=0;n<80;n++){
  o.x=between(COUCH.x0+260,-640);o.y=between(COUCH.y0+70,COUCH.y1-90);o.a=between(0,360);const r=o.r||Math.hypot(o.hx,o.hy)
  if(o.y-r*.8<COUCH.y0||bodyDist([o.x,o.y,SEAT+30])<r*.85+4||blanket.cells.some(c=>itemDist(o,c[0],c[1])<14)||items.some(q=>q.on&&Math.hypot(q.x-o.x,q.y-o.y)<r+(q.r||Math.hypot(q.hx,q.hy))-8))continue
  o.on=true;break
 }
 for(const o of items)itemModel(o)
}
function fresh(n){
 seed=n??Math.floor(Math.random()*1e9);st.seed=seed
 P3.run(null);Object.assign(st,{busy:false,watching:false,aim:null,moved:false,cmds:[],swipes:0,good:0,forced:0,walks:0,tilts:0,left:st.ask,what:'In its station',ended:'',stroke:0,near:1e9,out:0,fast:0,early:false,press:[0,0]})
 who.to=null;who.look=null;who.turn=who.nod=0;who.P={up:between(-4,13),roll:between(14,40),bend:between(-8,4),side:between(-25,25)};who.dirty=true;settle()
 for(st.deals=1;;st.deals++){                              // a couch with no way through is dealt again, twice at most: some starts need the person's help (the page says so)
  layBlanket();scatter();const o=station.pose.out,g=findPlace(o);let r;do r=g.next();while(!r.done);st.blocked=!r.value;if(r.value||st.deals>2)break
 }
 pen.held=false;cradle.tau=cradle.want=CARRY;cradle.off=between(-1,1);cradle.skew=between(-1,1)
 Object.assign(scr,{i:Math.floor(rnd()*CLIPS.length),off:0,v:0,goal:0,touch:null,play:true,t:0,on:0,want:0,night:false});station.seat();phase(-1)
 say('The phone is on charge in the station. Press Bring my phone.')
}
function start(what){
 if(app.paused&&what!=='stop'){app.paused=false;marks()}
 if(what==='stop'){
  if(!st.busy)return
  sim.order=[0,0,0];station.target=station.z;st.busy=true;st.what='Stopping';P3.run(halt)
 }else if(what==='go'){if(st.busy){say(st.watching?'It is already holding your phone.':st.said);return}st.asked=st.ask;P3.run(job)}
 else{if(st.watching){st.left=0;st.early=true}else P3.run(takeAway)}
}
const order=c=>{if(!st.watching){say('It takes orders like this once it is holding the phone.');return}if(st.cmds.length<3)st.cmds.push(c)}

// ================= drawing =================
const robotThings=[],phoneThings=[],penThings=[]
function buildRoom(){
 const Q=DECOR,L=DECOR_LIVING,B=DECOR_BED,W=640,LX=-3560,RX=1500,FY=-2700,WAL='#7a5236',first=scene.objects.length,N=e=>e[1]>W-10,We=e=>e[0]<LX+10,Ea=e=>e[0]>RX-10
 // ---- a green living room late in the afternoon: walnut, an oat-coloured couch, rust and mustard
 Q.planks({x0:LX,y0:FY,x1:RX,y1:W,w:118,l:1350,color:'#a9764c',vary:.10,seed:12})
 const wall={color:'#7f9384',h:2600};Q.wall({...wall,from:[RX,W],to:[LX,W]});Q.wall({...wall,from:[LX,W],to:[LX,FY]});Q.wall({...wall,from:[RX,FY],to:[RX,W]})
 Q.window({at:[-2860,W,860],w:900,h:1330,curtains:'#e9dec6',rod:'#c9a259',view:'garden',drop:-830,hide:N,seed:6});Q.window({at:[LX,-1150,860],turn:90,w:1200,h:1330,curtains:'#e9dec6',rod:'#c9a259',view:'garden',drop:-830,hide:We,seed:9})
 Q.rug({x0:-2560,y0:-2060,x1:430,y1:-600,t:9,style:'persian',c:['#a8503a','#e8dcc0','#33485a','#cf9a3f'],fringe:true,seed:3})
 // the couch fills exactly the place the robot's plan of it has: seat 440 high, open on the lift's side
 L.couch({x0:-2520,x1:COUCH.x1,y0:COUCH.y0,y1:575,seat:SEAT,back:872,arm:650,armL:190,armR:0,n:2,gap:105,backD:245,lean:-7,fabric:'#cdbd9f',mat:'linen',legs:WAL,walk:true,style:'track',cord:'#a8957a'})
 Q.throwOver({at:[-2425,250,0],turn:90,x0:-150,x1:150,path:[[-116,330],[-114,560],[-106,632],[-66,668],[0,672],[66,668],[106,632],[114,560],[116,430]],color:'#5f7f7a',stripes:'#e9dfc9',seed:4})
 L.cushionAt({at:[-430,300,SEAT+2],turn:8,color:'#33485a',mat:'velvet',s:380,lean:-20,seed:2})
 const near=e=>Math.hypot(e[0]+2790,e[1]-190)<1000                    // out of the way when the camera looks over the person's shoulder
 // the small table by the arm, with the lamp that is lit
 L.sideTable({at:[-2780,120,0],h:580,r:230,color:WAL,hide:near});Q.tableLamp({at:[-2790,190,580],h:440,on:true,color:'#b4573a',hide:near});Q.mug({at:[-2690,20,580],color:'#e9dfc9',drink:'#5b3a22',turn:-40,hide:near});
 // the picture wall over the couch
 for(const [x,z,w,h,art,c,f] of [[-1960,1500,420,540,'abstract',['#b4573a','#cf9a3f','#7f9a8c','#33485a'],WAL],[-1440,1590,500,360,'hills',null,'brass'],[-1450,1230,240,240,'leaf',null,WAL],[-1140,1270,230,300,'photo',null,'brass'],[-800,1480,440,560,'lines',['#33485a','#cf9a3f','#b4573a','#7f9a8c'],WAL]])Q.picture({at:[x,W,z],w,h,art,frame:f,...(c?{colors:c}:{}),hide:N,seed:x&7})
 // beyond the station: shelves full of books, a tree, a big leafy plant
 Q.bookshelf({at:[1010,W-165,0],w:880,d:300,h:2050,n:6,color:WAL,mat:'walnut',seed:6,hide:N});Q.plant({at:[430,380,0],kind:'monstera',h:1250,r:128,color:'#d8cbb0',potMat:'ceramic',seed:4});

 // in front, on the rug, where the robot never goes: a round table, a pouf, slippers
 {const T=[-1230,-1330],h=370;Q.piece({at:[...T,0]},to=>{to(Q.wood(WAL,Q.X,'walnut'),Q.lathe(0,0,[[0,h-32],[372,h-32],[392,h-22],[395,h-8],[388,h],[0,h]],64));to(Q.wood(Q.shade(WAL,-.1),Q.Z,'walnut'),...[45,135,225,315].map(a=>Q.taper(Math.cos(a*D)*300,Math.sin(a*D)*300,9,h-30,13,21,Math.cos(a*D)*40,Math.sin(a*D)*40)));to(Q.wood(Q.shade(WAL,-.05),Q.X,'walnut'),Q.lathe(0,0,[[0,150],[262,150],[268,156],[262,166],[0,166]],48))})
  Q.bookStack({at:[T[0]-150,T[1]+20,h],turn:24,n:2,seed:9});Q.flowers({at:[T[0]+120,T[1]+110,h],h:300,color:'#e9dfc9',c:['#d9785f','#f0d9a8','#c9563c'],seed:5});Q.mug({at:[T[0]+70,T[1]-170,h],color:'#5f7f7a',drink:'#5b3a22',turn:-120});Q.candle({at:[T[0]+235,T[1]-20,h],r:32,h:66,glass:'#b4573a',on:true});}
 Q.piece({at:[-2330,-1560,9]},to=>{const n=16,H=360,R=240;to({color:'#c79a4a',mat:'knit'},Q.sheet(96,22,(u,v)=>{const a=u*2*Math.PI,t=(v-.5)*Math.PI,c=Math.pow(Math.max(0,Math.cos(t)),.55),r=R*c*(1-.035*(1-Math.abs(Math.sin(a*n/2)))**2);return [Math.cos(a)*r,Math.sin(a)*r,H/2+Math.sign(Math.sin(t))*Math.pow(Math.abs(Math.sin(t)),.8)*H/2]}));to({color:'#a97f36',mat:'wool'},cushion([0,0,H],[26,26,7],1,1,12))})
 for(const [m,g] of B.pairParts({style:'slipper',color:'#5f7f7a',l:265,w:100},[0,-60,8],[30,62,-5]))put(moved(g,mul(move(-1900,-800,9),turnZ(-96))),m)
 Q.socket({at:[470,W,300],hide:N});
 scene.centre=[-1000,-250,330];scene.radius=2700;scene.sky='#d9d6c8';scene.sun=norm([-.62,-.60,.86]);scene.sunlight=[1.16,1.00,.80];Q.sunbeam({u:-180,z:760,w:1500,h:1250,far:2100,k:.42})
 scene.lamps.push({p:[-2790,190,880],color:'#ffcf8f',power:1.1,reach:1500},{p:[-995,-1350,450],color:'#ffb868',power:.25,reach:500})
 L.join(first);station.build()
}
function buildRig(){
 const dark={color:'#2b2f33',mat:'plastic'},c=frames(0,Q_CLIP)[2],post=x=>{const p=at(c,[x,0,5]);return merge([box([p[0]-3,52,56],[p[0]+3,p[1]+4,60]),box([p[0]-3,p[1]-4.5,56],[p[0]+3,p[1]+4.5,p[2]-3])])}
 robotThings.push(put(merge([roundBox([-24,-46,44],[34,46,50],2,2),box([PIV[0]-9,-46,49],[PIV[0]+3,-41,66]),box([PIV[0]-9,41,49],[PIV[0]+3,46,66]),cylinder([PIV[0]-3,-47,PIV[1]],[PIV[0]-3,47,PIV[1]],3.2,12),post(78),post(106)]),dark))
 // in the phone's own frame: across, up the screen, out of the glass
 phoneThings.push(put(merge([roundBox([-39,-3,-PT-5],[39,112,-PT-1],2,2),...[-1,1].flatMap(s=>[box([s*37-2,20,-PT-3],[s*37+2,34,1.5]),box([s*24-7,-4,-PT-3],[s*24+7,-.5,2.2])])]),dark))
 phoneThings.push(put(roundBox([-PW/2,0,-PT],[PW/2,PH,0],4,3),{color:'#1b2026',mat:'glass',rough:.14}));phoneThings.push(put(merge([...[-1,1].map(s=>roundBox([s*(PW/2-.2)-.7,PH*.60,-PT*.72],[s*(PW/2-.2)+.7,PH*.74,-PT*.30],.6,1)),roundBox([-27,PH-34,-PT-1.4],[-3,PH-9,-PT+.6],1,1)]),{color:'#8f989c',mat:'metal',cast:false}))
 scr.back=put(roundBox([-SW-.6,SV-.6,-.4],[SW+.6,SV+SH+.6,.25],.3,1),{color:'#0b0d10',mat:'glass',rough:.08,cast:false});phoneThings.push(scr.back)
 penThings.push(put(merge([cylinder([48,0,5],[TIP-9,0,5],PEN_R,12),cylinder([50,-11,5],[50,11,5],3.4,10),cylinder([64,-11,5],[64,11,5],3.4,10)]),{color:'#ff6a00',mat:'gloss',rough:.3}),put(cushion([TIP-5,0,5],[6,4,4],.9,.9,10),{color:'#2a2a2e',mat:'rubber'}))
 pen.clip=c
}
function showRig(){
 const M=P3.robotBase(),g=trueGlass(),G_=mul(M,[0,1,0,0,...g.u,0,...g.n,0,...g.o,1]);for(const o of robotThings)o.model=M;for(const o of phoneThings)o.model=G_
 const w=mul(M,pen.held?frames(0,sim.q[0])[2]:pen.clip);for(const o of penThings)o.model=w
 showScreen();for(const o of scr.pool){o.model=G_;o.visible=o.used&&scr.on>.05;o.emit=.75*scr.on}
}
const cam={follow:false,eye:false,auto:false,shown:0}
/** Where the camera wants to be: beside the person looking across at the screen, close to the phone, or walking along with the robot. */
const spots={
 'With you':()=>{const a=sim.pose[2],p=at(P3.robotBase(),[0,0,90]),h=eyes();return {az:wrap(a+66),el:22,dist:1750,at:mix(p,h,.45)}},
 'The phone':()=>({az:wrap(sim.pose[2]-32),el:44,dist:640,at:at(P3.robotBase(),[0,0,95])}),
 along:()=>({az:-72,el:17,dist:2300,at:at(P3.robotBase(),[-60,0,100])}),
}
function glide(goal,dt,T){const e=1-Math.exp(-dt/T);view.az=wrap(view.az+wrap(goal.az-view.az)*e);view.el+=(goal.el-view.el)*e;view.dist*=Math.pow(goal.dist/view.dist,e);view.at=mix(view.at,goal.at,e)}
const VIEWS={Room:{az:-72,el:15,dist:4700,at:[-1080,-100,430]},'With you':{},'The phone':{},Station:{az:-62,el:14,dist:1700,at:[-120,-40,330]},'From above':{az:-90,el:86,dist:3600,at:[-1250,-50,440]},'What you see':{}}
function marks(){
 const set_=(s,v)=>$(s).setAttribute('aria-pressed',v)
 $('#pause').textContent=app.paused?'Play':'Pause';set_('#follow',cam.follow);set_('#labels',scene.showLabels);set_('#auto',st.auto)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#times button').forEach(b=>b.setAttribute('aria-pressed',parseInt(b.textContent)*60===st.ask))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{
  cam.follow=cam.auto=false;cam.eye=n==='What you see';view.min=350;if(!cam.eye){view.fov=30;const v=spots[n]?spots[n]():VIEWS[n];Object.assign(view,v,{at:v.at.slice()})}marks()
 })
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#times',['1 min','3 min','5 min'],n=>{st.ask=parseInt(n)*60;if(!st.watching)st.left=st.ask;marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{cam.follow=!cam.follow;cam.eye=cam.auto=false;view.fov=30;if(cam.follow)view.dist=Math.min(view.dist,1700);marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(!st.busy&&!cam.eye){cam.auto=true;cam.follow=false}start('go');marks()};$('#stop').onclick=()=>start('stop');$('#away').onclick=()=>start('away');$('#new').onclick=()=>{fresh();cam.eye=cam.auto=false;view.fov=30;Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice()});marks()}
 $('#next').onclick=()=>order('next');$('#back').onclick=()=>order('back');$('#tap').onclick=()=>order('tap')
 $('#auto').onclick=()=>{st.auto=!st.auto;marks()};$('#shift').onclick=()=>{shift();if(app.paused){app.paused=false;marks()}};$('#more').onclick=()=>{if(st.watching){st.left+=60;st.asked+=60}else say('You can ask for more time while it is holding the phone.')}
 // things on the couch can be dragged about
 let grab=null;const onSeat=r=>{const t=(SEAT+15-r.from[2])/r.dir[2];return t>0?[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t]:null}
 app.onGrab=r=>{const p=onSeat(r);if(!p||cam.eye)return false;const o=items.filter(o=>o.on).sort((a,b)=>itemDist(a,...p)-itemDist(b,...p))[0];if(!o||itemDist(o,...p)>12)return false;grab={o,d:[o.x-p[0],o.y-p[1]]};return true}
 app.onDrag=r=>{const p=onSeat(r);if(!p||!grab)return;const o=grab.o,x=o.x,y=o.y,m=o.r||Math.hypot(o.hx,o.hy);o.x=clamp(p[0]+grab.d[0],COUCH.x0+m*.8,COUCH.x1-m*.8);o.y=clamp(p[1]+grab.d[1],COUCH.y0+m*.7,COUCH.y1-m*.7)
  const b=sim.pose;if(isUp()&&HULL.some(([u,v])=>{const w=toWorld(b,[u,v]);return itemDist(o,w[0],w[1])<4})||bodyDist([o.x,o.y,SEAT+30])<m*.6){o.x=x;o.y=y}itemModel(o)}
 app.onDrop=()=>{if(grab&&st.busy&&!st.watching)st.moved=true;grab=null}
 stage.addEventListener('pointerdown',()=>{cam.auto=false;if(cam.eye){cam.eye=false;view.fov=30;marks()}})
 scene.labels=[
  {text:'Station and lift',p:[60,-170,500],dx:-40,dy:-70},{text:'Charging contacts',p:()=>station.atTop()?null:[0,36,station.z],dx:40,dy:30},{text:'Tilting cradle',p:()=>at(P3.robotBase(),[PIV[0],-46,PIV[1]]),dx:-150,dy:40},
  {text:'Touch pen',p:()=>at(mul(P3.robotBase(),pen.held?frames(0,sim.q[0])[2]:pen.clip),[TIP,0,5]),dx:60,dy:-60},{text:'Eyes',p:()=>eyes(),dx:-90,dy:-50},{text:'Throw: it will not step on it',p:()=>blanket.on?[who.at[0]+600,blanket.y0+90,SEAT+15]:null,dx:-30,dy:70}]
}
app.tick=dt=>{
 if(st.busy)st.time+=dt;if(st.watching)st.left-=dt
 cradle.tau+=clamp(cradle.want-cradle.tau,-45*dt,45*dt)
 station.step(dt,sim.feet.map(f=>[f[0],f[1]]),P3.still());stepPerson(dt);stepScreen(dt)
 if(audit.on)audit_()
}
bot.ground=(x,y)=>{const g=station.ground(x,y);return g!==null?g:x<COUCH.x1+12&&y>COUCH.y0-12?SEAT:0}
app.frame=dt=>{
 who.J=pose(who.P,who.turn,who.nod);if(who.dirty){who.dirty=false;showPerson()}
 station.frame();showRig()
 if(cam.eye){const s=screenNow().c,e=eyes(),d=sub(e,s),l=len(d);view.fov=36;view.min=200;Object.assign(view,{at:s,az:Math.atan2(d[1],d[0])/D,el:Math.asin(d[2]/l)/D,dist:Math.max(250,l-22)})}
 else if(cam.auto){if(st.busy&&!app.paused)glide(st.stage===2||st.stage===3?spots['With you']():spots.along(),dt,.9)}
 else if(cam.follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0],b[1],bot.z+90];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-cam.shown>150){
  cam.shown=performance.now();const m=isUp()&&scr.on>.5?measure():null,S=strokeAt(clamp(cradle.tau,T_MIN,T_MAX))
  P3.stats([['Viewing distance',m?Math.round(m.dist/10)+' cm':'–'],['Off straight-on',m?m.off.toFixed(0)+'°':'–'],['Swipe length',m?Math.round(S.len-2)+' mm':'–'],['Time left',st.watching||!st.busy?clock(st.left):st.stage>3?'0:00':clock(st.left)],['Now',st.what]])
 }
}
app.overlay=fg=>{
 if(!scene.showLabels||!st.watching||cam.eye)return
 const a=P3.project(eyes()),b=P3.project(screenNow().c);if(!a||!b)return;fg.strokeStyle='#ffffffd0';fg.lineWidth=2;fg.setLineDash([6,5]);fg.beginPath();fg.moveTo(a[0],a[1]);fg.lineTo(b[0],b[1]);fg.stroke();fg.setLineDash([])
}
// ---- checks for the tests: nearest the robot comes to the person, joints outside their limits, feet off the seat, touching the clutter
const audit={on:false,n:0,gap:1e9,joints:0,fell:0,thing:1e9,arm:0}
function audit_(){
 if(++audit.n%8)return;if(!isUp()||sim.pose[0]>COUCH.x1-150)return
 who.bars=who.to?who.bars:bars(pose(who.P,who.turn,who.nod));const g=robotGap();if(g<audit.gap){audit.gap=g;audit.at=[st.what,...sim.pose.map(Math.round)]}
 if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))audit.joints++
 for(let i=0;i<4;i++)if(!(sim.arm&&sim.arm.leg===i)&&!sim.air[i]){const f=sim.feet[i];if(f[1]<COUCH.y0+10||f[1]>COUCH.y1)audit.fell++;for(const o of items)if(o.on)audit.thing=Math.min(audit.thing,itemDist(o,f[0],f[1]));if(blanket.on)for(const c of blanket.cells)audit.thing=Math.min(audit.thing,Math.hypot(f[0]-c[0],f[1]-c[1])-10)}
 const S=slab(cradle.tau,0);if(boxes(1,sim.q[1]).concat(boxes(2,sim.q[2]),boxes(3,sim.q[3]),boxes(0,sim.q[0])).some(b=>boxHit(b,S)))audit.arm++
}
buildRoom();buildPerson();buildItems();buildRig()
scene.centre=[-1100,-150,350];scene.radius=2300;scene.sky='#b9c2bd';scene.sun=norm([.35,-.75,1])
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:8000})
page();app.speed=2;fresh();marks();P3.start()
return {st,scr,who,cradle,pen,audit,items,blanket,station,fresh,start,shift,order,measure,strokeAt,sight,robotGap,HULL,fits,cam,VIEWS,findPlace,findExit,
 report:()=>({t:Math.round(st.time),what:st.what,stage:st.stage,left:Math.round(st.left),ended:st.ended,watching:st.watching,m:isUp()&&scr.on>.5?Object.values(measure()).map(v=>Math.round(v*10)/10):0,tau:Math.round(cradle.tau),neck:st.aim&&Math.round(st.aim.neck),touch:st.good+'/'+st.swipes,stroke:Math.round(st.stroke),press:st.press.map(v=>+v.toFixed(2)),walks:st.walks,tilts:st.tilts,forced:st.forced,fast:Math.round(st.fast||0),places:st.places,gap:Math.round(audit.gap),at:audit.at,thing:Math.round(audit.thing),joints:audit.joints,fell:audit.fell,arm:audit.arm})}
})()
