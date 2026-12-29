'use strict'
// The workbench helper: somebody takes a small radio apart, the robot beside them puts every screw in a numbered place and hands them
// back in reverse order. Loaded after play3d.js. mm, degrees, z up; the table top is z=0, the person sits at the -y side.
// What is worked out here: the order; how a dropped screw falls, bounces and rolls; what the robot's camera can see from where it stands;
// what length it reads, with an error; and what follows from a wrong reading.
const BENCH=(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,view,scene,bot,app,TICK,mix,wrap,add,sub,mulS,cross,norm,len}=P3
const dt3=P3.dot,live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,rgb:[0,0,0],mesh:{},...o,paint(){}})
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)],bell=()=>Math.sqrt(-2*Math.log(1-rnd()))*Math.cos(2*Math.PI*rnd())
const smooth=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)},gap2=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])

// ---- assumed numbers
const TX=680,TY=390,EDGE=28                                // the table's half length and half width; how far from the edge the feet stay
const ERR=.5,OFF=1.4                                       // reading a length with the camera: usual error (mm), and the difference at which it speaks up
const EYE=[72,0,53],SIGHT=[34,380]                         // camera on the robot; half its field of view (degrees); how far away it makes out a screw
const TIP=[100,0,-12],CLOSE=15,HIGH=46                        // the stick with the magnet: its tip along the shin; the claw round it; standing height for table work
const Q_OPEN=[40,112,-72,24],Q_CRADLE=[40,112,-72,CLOSE],Q_LIFT=[40,100,-60,CLOSE]
const GIVEUP=120                                           // it gives up looking after this many seconds
const ODD=10                                               // the last cup is for screws that are not from this radio
const HANDOFF=60                                           // the claw goes to the pad only when both hands are this far from it

// ---- lines and round bars
/** Shortest distance between the pieces p..q and a..b. */
function segSeg(p,q,a,b){
 const ux=q[0]-p[0],uy=q[1]-p[1],uz=q[2]-p[2],vx=b[0]-a[0],vy=b[1]-a[1],vz=b[2]-a[2],wx=p[0]-a[0],wy=p[1]-a[1],wz=p[2]-a[2]
 const A=ux*ux+uy*uy+uz*uz,B=ux*vx+uy*vy+uz*vz,CC=vx*vx+vy*vy+vz*vz,d=ux*wx+uy*wy+uz*wz,e=vx*wx+vy*wy+vz*wz,den=A*CC-B*B
 let s=den>1e-6?(B*e-CC*d)/den:0;s=s<0?0:s>1?1:s
 let t=CC>1e-6?(B*s+e)/CC:0;if(t<0){t=0;s=A>1e-6?-d/A:0}else if(t>1){t=1;s=A>1e-6?(B-d)/A:0}s=s<0?0:s>1?1:s
 return Math.hypot(wx+s*ux-t*vx,wy+s*uy-t*vy,wz+s*uz-t*vz)
}
const capsGap=(p,q,list)=>{let g=1e9;for(const c of list){const d=segSeg(p,q,c[0],c[1])-c[2];if(d<g)g=d}return g}
function hitsBox(p,q,lo,hi){
 let a=0,b=1;for(let k=0;k<3;k++){const d=q[k]-p[k];if(Math.abs(d)<1e-9){if(p[k]<lo[k]||p[k]>hi[k])return false;continue}let t0=(lo[k]-p[k])/d,t1=(hi[k]-p[k])/d;if(t0>t1){const s=t0;t0=t1;t1=s}if(t0>a)a=t0;if(t1<b)b=t1;if(a>b)return false}return true
}
const pointBox=(p,lo,hi)=>Math.hypot(...[0,1,2].map(k=>Math.max(lo[k]-p[k],0,p[k]-hi[k])))
// ---- a hand: bones in its own frame. x to the fingers, thumb towards +y, the palm looks to -z (a left hand is the mirror image in z).
const HANDS={grip:{f:[38,52,36],thumb:[[18,26,-10],[44,34,-30],[66,28,-47],[86,20,-54]]},open:{f:[8,14,10],thumb:[[18,26,-8],[48,48,-20],[78,62,-26],[104,66,-30]]}}
const GRASP=[105,15,-50]                                   // where the handle of the screwdriver sits in the hand
function handBones(u){                                    // u: 0 open .. 1 gripping. [a, b, thickness at a, at b]
 const f=mix(HANDS.open.f,HANDS.grip.f,u),out=[],LN=[[42,26,20],[46,30,21],[43,27,20],[34,20,18]],Y=[30,10,-10,-29]
 LN.forEach((l,k)=>{
  let p=[88+(k===3?-8:k===0?-2:0),Y[k],0],a=0;out.push([[10,Y[k]*.55,-3],p,15,11])
  l.forEach((d,j)=>{a+=f[j]*(1+k*.05)*D;const q=[p[0]+Math.cos(a)*d,p[1]*(1),p[2]-Math.sin(a)*d];out.push([p,q,[9,8.2,7.4][j],[8.2,7.4,6.4][j]]);p=q})
 })
 const t=HANDS.open.thumb.map((p,k)=>mix(p,HANDS.grip.thumb[k],u));for(let k=0;k<3;k++)out.push([t[k],t[k+1],[15,11,9.5][k],[11,9.5,8][k]])
 return out
}
const BONES_GRIP=handBones(1),BONES_OPEN=handBones(0)

// ---- one job
const lot={},st={},H={},screws=[],book=[]
const LAYERS=[['cover','back cover'],['board','circuit board'],['clip','battery clip']]
function deal(s){
 st.seed=seed=(s??Math.floor(Math.random()*1e9))|0;for(let k=0;k<4;k++)rnd()
 const side=chance(.5)?1:-1,w=between(140,176),d=between(88,104),at0=[-side*between(62,84),between(-150,-120)]
 Object.assign(lot,{side,w,d,h:36,at:at0,turn:between(-7,7),tone:Math.floor(rnd()*4)})
 // screws: every layer has its own kind; in some covers one of them is shorter than the rest
 const kinds=[[between(11,16),6,3,'steel'],[between(5,7.5),5.4,2.6,'steel'],[between(7.5,10.5),5.6,3,'black']].map(([l,hd,sh,look])=>({len:Math.round(l*2)/2,head:hd,shank:sh,look,iron:true}))
 if(chance(.35)){const k=pick([1,2]);kinds[k].iron=false;if(k===1)kinds[k].look=pick(['steel','brass'])}                // a stainless kind: a magnet does not hold it
 screws.length=0;book.length=0
 const X=w/2-10,Y=d/2-10,mk=(layer,p,kind)=>screws.push({n:screws.length+1,layer,hole:p,kind,len:kind.len,where:'hole',p:[0,0,0],yaw:rnd()*360,own:true})
 const corners=[[-X,-Y],[X,-Y],[X,Y],[-X,Y]];for(let k=corners.length-1;k>0;k--){const j=Math.floor(rnd()*(k+1));[corners[k],corners[j]]=[corners[j],corners[k]]}
 const cover=corners.map(p=>[...p]);if(chance(.6))cover.push([between(-12,12),between(-8,8)]);const odd=chance(.4)?Math.floor(rnd()*cover.length):-1,short_={...kinds[0],len:kinds[0].len-between(3,5)}
 short_.len=Math.round(short_.len*2)/2;cover.forEach((p,k)=>mk(0,p,k===odd?short_:kinds[0]))
 for(const p of [[-X+22,Y-14],[X-26,Y-12],[between(-8,14),-Y+10]].slice(0,chance(.6)?3:2))mk(1,p,kinds[1]);for(const p of [[X-34,-6],[X-74,-6]])mk(2,p,kinds[2])
 lot.count=screws.length;lot.odd=odd
 // where the robot stands, and the numbered places in a fan round its working hip
 const th=side>0?180+between(-6,6):between(-6,6);lot.station=[side*between(338,356),between(10,34),th]
 const c=toWorld(lot.station,P3.leanFor(0,legs.map((_,i)=>home(i)))),hip=(yaw,r)=>{const a=(th+yaw)*D,h=toWorld([c[0],c[1],th],[C.HX,C.HY]);return [h[0]+Math.cos(a)*r,h[1]+Math.sin(a)*r]}
 lot.hip=hip(0,0);const y0=side>0?-52:-22;lot.fan=[th+y0,th+y0+90];lot.cups=[];for(let k=0;k<12;k++)lot.cups.push(hip(side>0?y0+90-Math.floor(k/2)*18:y0+Math.floor(k/2)*18,k%2?115:92));{const f=toWorld(lot.station,HOMES[0]);let b=0;lot.cups.forEach((q,k)=>{if(gap2(q,f)<gap2(lot.cups[b],f))b=k});lot.cups.splice(b,1)}   // no cup where the front foot stands
 lot.pad=hip(side>0?62:-43,111);lot.away=hip(side>0?-30:48,100)
 lot.gate=[...toWorld(lot.station,[-105,0]),th]
 // what else is on the table
 lot.parts=[[-side*between(330,390),between(-60,-20)],[-side*between(300,360),between(110,140)],[-side*between(150,180),between(150,190)]]
 lot.solid=[];const block=(name,c_,e,h)=>lot.solid.push({name,lo:[c_[0]-e[0],c_[1]-e[1],0],hi:[c_[0]+e[0],c_[1]+e[1],h],c:c_})
 block('radio',at0,[w/2+7,d/2+9],36);lot.partBox=[[w/2+6,d/2+8,14],[w/2,d/2,14],[34,24,18]]
 for(const [name,e,h] of [['mug',[42,42],92],['tape',[36,36],22],['tin',[40,40],58],['pliers',[70,26],14]]){if(!chance(.75))continue
  for(let n=0;n<60;n++){const p=[between(-TX+70,TX-70),between(-120,TY-55)];if(lot.solid.some(o=>Math.abs(o.c[0]-p[0])<(o.hi[0]-o.lo[0])/2+e[0]+20&&Math.abs(o.c[1]-p[1])<(o.hi[1]-o.lo[1])/2+e[1]+20)||lot.parts.some((q,k)=>Math.abs(q[0]-p[0])<lot.partBox[k][0]+e[0]+12&&Math.abs(q[1]-p[1])<lot.partBox[k][1]+e[1]+12)||gap2(p,lot.station)<300||gap2(p,lot.gate)<270||lot.cups.some(q=>gap2(p,q)<100)||Math.abs(p[0]-at0[0])<190&&p[1]<30)continue
   block(name,p,e,h);break}}
 // old screws lying about from earlier jobs
 lot.strays=[];const sn=2+Math.floor(rnd()*2);for(let k=0;k<sn;k++)for(let n=0;n<60;n++){const p=[between(-TX+30,TX-30),between(-200,TY-30)];if(blocked(p,14)||gap2(p,lot.station)<170||lot.cups.some(q=>gap2(p,q)<40)||gap2(p,lot.pad)<70||lot.parts.some((q,k2)=>Math.abs(q[0]-p[0])<lot.partBox[k2][0]+14&&Math.abs(q[1]-p[1])<lot.partBox[k2][1]+14))continue
  const near_=pick(kinds),kd={...near_,iron:true,len:chance(.45)?Math.round((near_.len+between(-1.5,1.5))*2)/2:Math.round(between(4,16)*2)/2,look:pick(['steel','steel','black'])};lot.strays.push({n:0,layer:-1,kind:kd,len:kd.len,where:'table',p:[...p,kd.head/2],yaw:rnd()*360,own:false,known:false});break}
 Object.assign(H,{px:clamp(at0[0]+between(-20,60)*side,-140,140),main:chance(.87)?1:-1,mode:'waiting',next:0,back:false,mv:1,after:null,t:0,skin:pick(['#c98f6b','#e0b08e','#8d5a3e','#b57a55']),shirt:pick(['#4d6f8f','#7d5a6b','#5b7a5e','#a0603c','#59606b']),holds:null,part:null,off:0,rest_:0,pace:between(.85,1.25)})
 H.arms=[0,1].map(rest);H.goal=H.arms.slice();H.from=H.arms.slice();H.via=[NONE,NONE];H.turnA=0
 lot.on=[1,1,1];lot.partAt=[null,null,null];lot.lostAt=[]
 // where it can walk
 set.gait='Trot';set.rate=1.6;set.step=12;set.height=HIGH;set.stance=0;P3.run(null);map_()
 P3.teleport(...lot.station);sim.h=HIGH
 Object.assign(st,{busy:false,ended:'',what:'Waiting',time:0,n:0,said:'',talk:[],tool:'cradle',held:null,magnet:false,pad:null,padUser:null,drops:0,found:0,floor:0,flags:0,right:0,asked:0,byYou:0,refused:0,gap:1e9,gapNow:1e9,joints:0,edge:1e9,seen:null,stage:-1,place:0,drop:chance(.8)?2+Math.floor(rnd()*(lot.count-3)):-1,dropNext:false,wrongNext:false,lost:null,pointed:0,waits:0,walks:0,log:[],card:null,look:null,pend:null})
 refreshHands();say('The radio is on the mat, the robot stands beside it with an empty tray of numbered places. Press Take it apart.');if(live){steps();notes();marks()}
}
function blocked(p,m){return lot.solid.some(o=>p[0]>o.lo[0]-m&&p[0]<o.hi[0]+m&&p[1]>o.lo[1]-m&&p[1]<o.hi[1]+m)}
const partSolids=()=>lot.partAt.map((p,k)=>p&&{name:'part',c:p,lo:[p[0]-lot.partBox[k][0],p[1]-lot.partBox[k][1],0],hi:[p[0]+lot.partBox[k][0],p[1]+lot.partBox[k][1],lot.partBox[k][2]]}).filter(Boolean)
const holeAt=s=>{const p=toWorld([...lot.at,lot.turn],s.hole);return [p[0],p[1],[lot.h+1.5,24,15][s.layer]]}

// ---- walking on the table: a lattice of places, never nearer to the edge than EDGE with any foot
const FOOT={x0:-134,x1:142,y0:-124,y1:124},CORNERS=[[FOOT.x0,FOOT.y0],[FOOT.x1,FOOT.y0],[FOOT.x1,FOOT.y1],[FOOT.x0,FOOT.y1]]
const HOMES=legs.map((_,i)=>home(i))
function fits(pose,m=6){
 for(const c of CORNERS){const w=toWorld(pose,c);if(Math.abs(w[0])>TX-EDGE||Math.abs(w[1])>TY-EDGE)return false}
 for(const o of lot.walls){const hx=(o.hi[0]-o.lo[0])/2,hy=(o.hi[1]-o.lo[1])/2,q=toBody(pose,o.c),a=pose[2]*D,c=Math.abs(Math.cos(a)),s=Math.abs(Math.sin(a)),fx=(FOOT.x1-FOOT.x0)/2+m,fy=(FOOT.y1-FOOT.y0)/2+m,qx=q[0]-(FOOT.x0+FOOT.x1)/2,qy=q[1]
  if(Math.abs(qx)>fx+c*hx+s*hy||Math.abs(qy)>fy+s*hx+c*hy)continue
  const wx=toWorld(pose,[(FOOT.x0+FOOT.x1)/2,0]);if(Math.abs(wx[0]-o.c[0])>hx+c*fx+s*fy||Math.abs(wx[1]-o.c[1])>hy+s*fx+c*fy)continue
  return false}
 for(const c of lot.low){const q=toBody(pose,c);if(Math.abs(q[0])<80&&Math.abs(q[1])<84)return false}   // never with its body over the tray
 for(const h of HOMES){const w=toWorld(pose,h);for(const c of lot.low)if(gap2(w,c)<(c===lot.pad?56:44)+m)return false}
 return true
}
const STEP=40,TURN=30
function map_(){
 lot.walls=[...lot.solid,...partSolids(),...lot.parts.map((p,k)=>({c:p,lo:[p[0]-lot.partBox[k][0],p[1]-lot.partBox[k][1]],hi:[p[0]+lot.partBox[k][0],p[1]+lot.partBox[k][1]]}))];lot.low=[...lot.cups,lot.pad]
 lot.spots=[];const at_=new Map(),key=(i,j,a)=>i*100000+j*1000+a
 for(let i=0;i*STEP<2*TX;i++)for(let j=0;j*STEP<2*TY;j++)for(let a=0;a<360;a+=TURN){const p=[-TX+i*STEP,-TY+j*STEP,a];if(fits(p)){p.n=lot.spots.length;p.ij=[i,j];at_.set(key(i,j,a),p.n);lot.spots.push(p)}}
 lot.links=lot.spots.map(p=>{const [i,j]=p.ij,a=p[2];return [[i-1,j,a],[i+1,j,a],[i,j-1,a],[i,j+1,a],[i,j,(a+TURN)%360],[i,j,(a+360-TURN)%360]].map(q=>at_.get(key(...q))).filter(k=>k!==undefined)})
}
const legOK=(a,b,m=4)=>{const da=wrap(b[2]-a[2]),n=Math.ceil(Math.max(gap2(a,b)/20,Math.abs(da)/9))||1;for(let k=0;k<=n;k++){const s=k/n;if(!fits([a[0]+(b[0]-a[0])*s,a[1]+(b[1]-a[1])*s,a[2]+da*s],m))return false}return true}
const secs=(a,b)=>gap2(a,b)/62+Math.abs(wrap(a[2]-b[2]))/28
function explore(from){
 const S=lot.spots,n=S.length,cost=new Float32Array(n).fill(1e9),prev=new Int32Array(n).fill(-2),done=new Uint8Array(n),bins=[],push=(k,c)=>{const b=Math.floor(c*4);(bins[b]=bins[b]||[]).push(k)}
 for(const m of [1,-14]){S.forEach((s,k)=>{if(gap2(s,from)<70&&Math.abs(wrap(s[2]-from[2]))<40&&legOK(from,s,m)){cost[k]=secs(from,s);prev[k]=-1;push(k,cost[k])}});if(bins.length)break}
 for(let b=0;b<bins.length;b++)for(let i=0;bins[b]&&i<bins[b].length;i++){const k=bins[b][i];if(done[k])continue;done[k]=1;for(const m of lot.links[k])if(!done[m]){const c=cost[k]+secs(S[k],S[m]);if(c<cost[m]-1e-4){cost[m]=c;prev[m]=k;push(m,c)}}}
 return {cost,prev,from}
}
function pathTo(net,k){const pts=[];for(let i=k;i>=0;i=net.prev[i])pts.push(lot.spots[i]);pts.push(net.from);pts.reverse();const out=[];for(let i=0;i<pts.length-1;){let j=pts.length-1;while(j>i+1&&!legOK(pts[i],pts[j],3))j--;out.push(pts[j]);i=j}return out}

// ---- hands and arms
const unit=(c,x,y)=>{x=norm(x);y=norm(sub(y,mulS(x,dt3(x,y))));return {c,x,y}}
const NONE=[0,0,0],mixPose=(a,b,t)=>unitU(mix(a.c,b.c,t),mix(a.x,b.x,t),mix(a.y,b.y,t),a.u+(b.u-a.u)*t),unitU=(c,x,y,u)=>({...unit(c,x,y),u})
const TOOL=104                                             // from the tip of the screwdriver to where the fingers hold it
const flatHand=(h,c,f=0,u=.12)=>{const s=h?1:-1;return unitU(c,[Math.sin(f*D),Math.cos(f*D),-.06],[-s*Math.cos(f*D),s*Math.sin(f*D),0],u)}
const rest=h=>flatHand(h,[H.px+(h?120:-120),-TY+14,-28],h?-12:12)
/** The hand that holds the screwdriver with its tip at p. */
const drive_=(p,h)=>{const s=h?1:-1,a=clamp((p[0]-(H.px+s*150))*.12,-38,38);return unitU([p[0],p[1],p[2]+TOOL],[Math.sin(a*D),Math.cos(a*D),0],[0,0,1],1)}
/** The matrix of a hand from what it holds. mirror: the left hand. */
function handM(a,h){const z=cross(a.x,a.y),s=h?1:-1,g=[GRASP[0],GRASP[1],GRASP[2]*s],o=[0,1,2].map(k=>a.c[k]-a.x[k]*g[0]-a.y[k]*g[1]-z[k]*g[2]);return [...a.x,0,...a.y,0,...z.map(v=>v*s),0,...o,1]}
const UP_=290,FORE=258
function limb(h){
 const M=H.M[h],W=[M[12],M[13],M[14]],s=h?1:-1;let S=[H.px+s*195,-TY-330,330];const far=UP_+FORE-14
 {const d=sub(W,S),l=len(d);if(l>far)S=add(S,mulS(d,(l-far)/l))}
 const d=sub(W,S),l=len(d),n=mulS(d,1/l),a=(UP_*UP_-FORE*FORE+l*l)/(2*l),hgt=Math.sqrt(Math.max(0,UP_*UP_-a*a)),w=[s*.9,-.1,-.25],pole=norm(sub(w,mulS(n,dt3(w,n))));let E=add(add(S,mulS(n,a)),mulS(pole,hgt))
 if(E[1]>-TY-30&&E[2]<50)E=[E[0],E[1],50];return {W,E,S}
}
function refreshHands(){
 H.M=[0,1].map(h=>handM(H.arms[h],h));H.limb=[0,1].map(limb);H.caps=[];const m=H.main>0?1:0
 for(const h of [0,1]){const M=H.M[h],{W,E}=H.limb[h];for(const b of H.arms[h].u>.5?BONES_GRIP:BONES_OPEN)H.caps.push([at(M,b[0]),at(M,b[1]),(b[2]+b[3])/2]);H.caps.push([W,mix(W,E,.4),30],[mix(W,E,.4),E,42]);if(h===m&&H.tool)H.caps.push([driverTip(),H.arms[h].c,5])}
}
const driverTip=()=>{const a=H.arms[H.main>0?1:0];return add(a.c,mulS(a.y,-TOOL))}
const M_=()=>H.main>0?1:0
function reachTo(g,speed=380){H.from=H.arms.slice();H.goal=[g[0]||H.arms[0],g[1]||H.arms[1]];H.mv=0;H.T=Math.max(.3,...[0,1].map(h=>len(sub(H.goal[h].c,H.from[h].c))/speed+.3*len(sub(H.goal[h].x,H.from[h].x))));H.via=[0,1].map(h=>{const l=gap2(H.goal[h].c,H.from[h].c);return [0,0,Math.min(60,l*.28)]})}
function setHands(){const t=smooth(0,1,H.mv);H.arms=[0,1].map(h=>{const p=mixPose(H.from[h],H.goal[h],t);p.c=add(p.c,mulS(H.via[h],Math.sin(t*Math.PI)));if(h===M_()&&H.turnA){const c=Math.cos(H.turnA),s=Math.sin(H.turnA);p.x=[p.x[0]*c-p.x[1]*s,p.x[0]*s+p.x[1]*c,p.x[2]]}return p})}
const go=(g,then,speed)=>{reachTo(g,speed);H.after=then},mainTo=(p,then,speed)=>{const g=[null,null];g[M_()]=p;go(g,then,speed)}
const later=(s,then)=>{H.mode='pause';H.t=s;H.then=then}
const talk=(t,by='you',s=3.2)=>{st.talk=st.talk.filter(k=>k.by!==by);st.talk.push({text:t,by,until:st.time+s})}

// ---- the person. One small state after another; the next step is started by the end of the one before.
const nearPad=()=>{let g=1e9;for(const c of H.caps){const d=segSeg(c[0],c[1],[...lot.pad,5],[...lot.pad,40])-c[2];if(d<g)g=d}return g}
const padFree=()=>!st.pad&&st.padUser!=='robot'
const holdRadio=()=>{const o=1-M_(),s=o?1:-1,p=toWorld([...lot.at,lot.turn],[s*(lot.w/2-6),-lot.d/2+4]);return flatHand(o,[p[0]+s*10,p[1]-4,14],-s*24,.35)}
function person(dt){
 if(H.mode==='waiting'||H.mode==='done'&&H.mv>=1)return
 if(H.mv<1){H.mv=Math.min(1,H.mv+dt/H.T*H.pace);setHands();if(H.mv<1)return;const f=H.after;H.after=null;if(f)f();return}
 if(H.mode==='pause'){H.t-=dt*H.pace;if(H.t<=0){const f=H.then;H.mode='idle';f()}return}
 if(H.mode==='turning'){H.t-=dt*H.pace;H.turnA=Math.sin(st.time*7)*.5;setHands();const s=H.s;if(s){const u=clamp(1-H.t/H.tt,0,1);s.lift=(H.back?1-u:u)*s.len}if(H.t<=0){H.turnA=0;setHands();const f=H.then;H.mode='idle';f()}return}
 if(H.mode==='pad?'){if(padFree()&&!st.lost){st.padUser='hand';const f=H.then;H.mode='idle';f()}else st.waits+=dt;return}
 if(H.mode==='screw?'){if(st.pad&&st.padUser!=='robot'){st.padUser='hand';const f=H.then;H.mode='idle';f()}else st.waits+=dt;return}
 if(H.mode==='wait')return
}
function nextOut(){
 const s=screws[H.next]
 if(!s||s.layer!==H.off)return offPart()
 H.tool=true;H.s=s;s.lift=0;const h=holeAt(s),g=[null,null];g[M_()]=drive_(h,M_());g[1-M_()]=holdRadio()
 go(g,()=>{H.mode='turning';H.tt=H.t=between(1.9,3);H.then=()=>{s.where='driver';H.holds=s;H.next++;mainTo(drive_(add(h,[0,0,48]),M_()),()=>{H.mode='pad?';H.then=()=>bring(s)})}})
}
/** Over the pad the screwdriver leans away from the robot. */
const overPad=z=>{const p=[lot.pad[0],lot.pad[1],z],g=drive_(p,M_()),u=norm([-lot.side*.42,-.12,1]),x=norm(sub(g.x,mulS(u,dt3(g.x,u))));return unitU(add(p,mulS(u,TOOL)),x,u,1)}
function bring(s){
 const last=screws[H.next]===undefined||screws[H.next].layer!==s.layer
 if(st.dropNext||s.n===st.drop){                          // it falls off the screwdriver on the way
  st.dropNext=false;if(s.n===st.drop)st.drop=-1;const p=driverTip(),q=mix(p,[...lot.pad,60],between(.25,.8));mainTo(drive_(q,M_()),()=>{letFall(s,mulS(norm([lot.pad[0]-p[0],lot.pad[1]-p[1],0]),between(60,320)));H.holds=null;st.padUser=null;talk(pick(['Oh. Where did it go?','Dropped one.','It fell off.']));go([rest(0),rest(1)],()=>{H.mode='wait'})},300);return
 }
 mainTo(overPad(s.len+6),()=>{later(.25,()=>{onPad(s);mainTo(overPad(70),()=>{st.padUser=null;if(!last)nextOut();else{go([rest(0),rest(1)],()=>nextOut())}},300)})},330)
}
function onPad(s){H.holds=null;s.where='pad';s.p=[lot.pad[0]+between(-4,4),lot.pad[1]+between(-4,4),3+s.kind.head/2];s.yaw=rnd()*360;st.pad=s
 if(st.wrongNext){                                        // the visitor swapped it for an old one: the right one is left beside the radio
  const o=lot.strays.find(q=>q.where==='table'&&!q.known);if(o){st.wrongNext=false;o.where='pad';o.p=s.p.slice();o.swap=s;o.ord=s.n;st.pad=o;s.where='kept'}}}
function letFall(s,v){s.where='falling';s.p=add(driverTip(),[0,0,-s.len]);s.v=[v[0]+between(-170,170),v[1]+between(-170,170),between(-60,60)];s.yaw=rnd()*360;s.roll=0;s.sg=chance(.5)?1:-1;s.p0=s.p.slice();st.drops++;st.lost=s;s.quiet=0;lot.lostAt=[]}
function offPart(){
 const k=H.off,o=1-M_(),c=[...lot.at,[26,14,6][k]],g=[null,null];H.tool=false
 if(k>2)return repair()
 // wait until the robot has put the last screw of this layer away, then lift the part off
 H.mode='wait';H.resume=()=>{g[o]=flatHand(o,[c[0]+(o?26:-26),c[1]-34,c[2]-8],o?-14:14,.5);g[M_()]=rest(M_());go(g,()=>{lot.on[k]=.5;H.part={k,h:o};const p=lot.parts[k],q=[null,null];q[o]=flatHand(o,[p[0]+(o?26:-26),p[1]-34,2],o?-14:14,.5)
  go(q,()=>{lot.on[k]=0;lot.partAt[k]=p;H.part=null;map_();H.off++;st.stage=H.off;steps();const r=[null,null];r[o]=rest(o);go(r,()=>nextOut())},300)})}
}
function repair(){H.mode='wait';H.resume=()=>{talk('All out. Now the dead battery.');st.stage=3;steps();const g=[null,null],b=toWorld([...lot.at,lot.turn],[lot.w/2-64,-6]);for(const h of [0,1])g[h]=flatHand(h,[b[0]+(h?24:-24),b[1]-28,14],h?-18:18,.6);go(g,()=>later(4.5,()=>{lot.fixed=true;talk('That is better. Back together.');H.back=true;H.off=2;H.next=lot.count-1;go([rest(0),rest(1)],()=>backPart())}))}}
function backPart(){
 const k=H.off;if(k<0)return finish()
 const o=1-M_(),p=lot.parts[k],g=[null,null];g[o]=flatHand(o,[p[0]+(o?26:-26),p[1]-34,2],o?-14:14,.5);g[M_()]=rest(M_());H.tool=false;st.stage=6-k;steps()
 go(g,()=>{lot.on[k]=.5;lot.partAt[k]=null;H.part={k,h:o};const c=[...lot.at,[26,14,6][k]],q=[null,null];q[o]=flatHand(o,[c[0]+(o?26:-26),c[1]-34,c[2]-8],o?-14:14,.5);go(q,()=>{lot.on[k]=1;H.part=null;map_();nextIn()},300)})
}
function nextIn(){
 const hole=screws[H.next];if(!hole||hole.layer!==H.off){H.off--;return backPart()}
 H.tool=true;const g=[null,null];g[1-M_()]=holdRadio();g[M_()]=drive_([...mix([...lot.pad,0],[...lot.at,0],.55).slice(0,2),90],M_())
 go(g,()=>{H.mode='screw?';H.then=()=>{const s=st.pad;mainTo(overPad(s.len+6),()=>later(.25,()=>{s.where='driver';H.holds=s;st.pad=null;const h=holeAt(hole);mainTo(overPad(75),()=>{st.padUser=null;mainTo(drive_(add(h,[0,0,s.len]),M_()),()=>{s.where='hole';s.now=hole;H.holds=null;H.s=s;s.lift=s.len;H.mode='turning';H.tt=H.t=between(1.8,2.8)
   H.then=()=>{const d=s.len-hole.len;if(Math.abs(d)>=2.5){talk(d>0?'This one is too long for its hole.':'This one hardly bites.');hole.felt=true}H.next--;mainTo(drive_(add(h,[0,0,45]),M_()),nextIn)}},330)},300)}),330)}})
}
function finish(){H.mode='done';H.tool=false;reachTo([rest(0),rest(1)]);H.after=()=>{};st.stage=7;steps()}

// ---- a falling screw: a point that bounces, then rolls. A screw is thicker at the head, so it rolls in a circle.
function fall(dt){
 for(const s of screws){
  if(s.where!=='falling')continue
  const r=s.kind.head/2,on=Math.abs(s.p[0])<TX&&Math.abs(s.p[1])<TY;s.v[2]-=9810*dt;for(let k=0;k<3;k++)s.p[k]+=s.v[k]*dt
  if(on&&s.p[2]<r&&s.p[2]>-20){
   s.p[2]=r;if(s.v[2]<-90){s.v[2]*=-.36;s.v[0]*=.78;s.v[1]*=.78;s.yaw+=between(-60,60)}else{
    s.v[2]=0;const v=Math.hypot(s.v[0],s.v[1]),R=Math.max(14,s.len*s.kind.head/(s.kind.head-s.kind.shank)),a=v/R*dt*s.sg,c=Math.cos(a),q=Math.sin(a),k=Math.max(0,v-170*dt)/(v||1);s.v=[(s.v[0]*c-s.v[1]*q)*k,(s.v[0]*q+s.v[1]*c)*k,0];s.yaw=Math.atan2(s.v[1],s.v[0])/D+90*s.sg;s.roll+=v*dt/r;if(v<4)s.quiet+=dt}
  }
  for(const o of [...lot.solid,...partSolids()])if(s.p[2]<o.hi[2]&&s.p[0]>o.lo[0]-r&&s.p[0]<o.hi[0]+r&&s.p[1]>o.lo[1]-r&&s.p[1]<o.hi[1]+r){
   if(s.p[2]>o.hi[2]-6&&s.v[2]<0&&o.name==='radio'){s.p[2]=o.hi[2];s.v[2]=Math.abs(s.v[2])*.3+60;s.v[0]+=between(-60,60)+lot.side*50;s.v[1]+=between(20,120);continue}
   const d=[s.p[0]-o.lo[0]+r,o.hi[0]+r-s.p[0],s.p[1]-o.lo[1]+r,o.hi[1]+r-s.p[1]],m=d.indexOf(Math.min(...d));if(m===0){s.p[0]=o.lo[0]-r;s.v[0]=-Math.abs(s.v[0])*.4}else if(m===1){s.p[0]=o.hi[0]+r;s.v[0]=Math.abs(s.v[0])*.4}else if(m===2){s.p[1]=o.lo[1]-r;s.v[1]=-Math.abs(s.v[1])*.4}else{s.p[1]=o.hi[1]+r;s.v[1]=Math.abs(s.v[1])*.4}}
  for(const c of lot.cups){const d=gap2(s.p,c);if(s.p[2]<11&&d<14&&d>.1){const n=[(s.p[0]-c[0])/d,(s.p[1]-c[1])/d],v=s.v[0]*n[0]+s.v[1]*n[1];s.p[0]=c[0]+n[0]*14;s.p[1]=c[1]+n[1]*14;if(v<0){s.v[0]-=1.4*v*n[0];s.v[1]-=1.4*v*n[1]}}}
  if(s.p[2]<-700){s.where='floor';s.side_=Math.abs(s.p[0])>TX?s.p[0]>0?'right':'left':s.p[1]>0?'far':'near'}
  else if(s.quiet>.25)s.where='table'
 }
}

// ---- what the camera sees: inside its field of view, near enough, and nothing in the way
function sees(pose,p){
 const e=[...toWorld(pose,[EYE[0]-16,EYE[1]-14]),HIGH+EYE[2]],q=toBody(pose,p),d=Math.hypot(q[0]-EYE[0],q[1]);if(d>SIGHT[1]||q[0]<EYE[0]+22||Math.abs(Math.atan2(q[1],q[0]-EYE[0]))/D>SIGHT[0])return false
 const t=[p[0],p[1],3];for(const o of lot.solid)if(hitsBox(e,t,o.lo,o.hi))return false;for(const o of partSolids())if(hitsBox(e,t,o.lo,o.hi))return false;return true
}
const CELL=44
function freshLook(){st.seen=[];for(let x=-TX+22;x<TX;x+=CELL)for(let y=-TY+22;y<TY;y+=CELL)if(!blocked([x,y],0))st.seen.push({p:[x,y],on:false})}
const lookFrom=pose=>{for(const c of st.seen)if(!c.on&&sees(pose,c.p))c.on=true}

// ---- the claw with the stick
const say=t=>{if(st.said!==t){st.said=t;const e=$('#task');if(e)e.textContent=t}}
const BODY=[[[-69,-76,0],[66.5,76,54]],[[-59,-53,41],[59,53,58.8]],[[54.5,-12.5,41.6],[70,12.5,64.6]]]
const tipIn=q=>at(frames(0,q)[2],TIP)
function armOK(q,floor=5){const f=frames(0,q)[2],p=at(f,TIP),b=at(f,[72,0,5]);if(p[2]<floor-sim.h||b[2]<12-sim.h)return false;for(const w of [p,b,mix(p,b,.5)])for(const [lo,hi] of BODY)if(pointBox(w,lo,hi)<4)return false;return true}
function* swing(o,rate=190){
 const a=sim.arm.q,ok=(u,v)=>{const n=Math.ceil(Math.max(...u.map((x,k)=>Math.abs(v[k]-x)))/.4)||1;for(let i=1;i<n;i++){const q=mix(u,v,i/n);if(!allowed(0,q)||!armOK(q))return false}return true}
 if(ok(a,o)){yield* P3.arm(o,rate);return}
 for(const v of [[a[0],70,-30],[o[0],70,-30],[45,70,-30],[45,95,-50],[a[0],40,-20],[o[0],40,-20],[60,60,0]]){const w=[...v,o[3]];if(ok(a,w)&&ok(w,o)){yield* P3.arm(w,rate);yield* P3.arm(o,rate);return}}
 st.log.push('no clear way');yield* P3.armVia(o,rate)
}
const ikAt=(p,z,near)=>{const c=back(P3.robotBase(),[p[0],p[1],z]);return P3.reach(0,c,TIP,CLOSE,-75,-150,-30)}
function* takeTool(){if(st.tool==='claw')return;yield* P3.freeLeg(0);yield* P3.armVia(Q_OPEN,200);yield* P3.arm(Q_CRADLE,120);st.tool='claw';yield* P3.arm(Q_LIFT,160)}
function* stowTool(){if(st.tool==='claw'){yield* swing(Q_LIFT,220);yield* P3.arm(Q_CRADLE,130);st.tool='cradle';yield* P3.arm(Q_OPEN,140)}if(sim.arm)yield* P3.plantLeg()}
/** The tip over a point, at height z. False if out of reach. */
function* over(p,z,rate){let q=null;for(let d=0;d<=(z>25?16:0)&&!q;d+=2)q=ikAt(p,Math.max(z-d,26*(z>25)));if(!q)return false;yield* swing(q,rate);return true}
const readLength=s=>Math.round((s.len+bell()*ERR)*10)/10
const kin=s=>book.filter(b=>b.layer===H.off&&!b.odd&&b.est),expected=()=>{const l=kin().map(b=>b.est).sort((a,b)=>a-b);return l.length?l[l.length>>1]:null}
const layerName=k=>LAYERS[k][1]
/** Touch a screw with the magnet. True if it holds. */
function* grab(s,p){
 for(let n=0;n<2;n++){
  if(!(yield* over(p,30))||!(yield* over(p,s.kind.head+3,90)))return false
  st.magnet=true;yield* P3.wait(.25);if(s.kind.iron){st.held=s;s.where='magnet';s.grab=st.time;if(st.pad===s)st.pad=null}
  yield* over(p,34,90);yield* P3.wait(.1);if(st.held)return true;st.magnet=false}
 return false
}
function* release(p,where,z){yield* over(p,32+(st.held?st.held.len*.6:0));yield* over(p,(st.held?st.held.len:0)+z,100);const s=st.held;st.magnet=false;st.held=null;if(s){s.where=where;s.p=[p[0],p[1],z+s.kind.head/2]}yield* P3.wait(.12);yield* over(p,34,120);return s}
function* handClear(){while(st.padUser==='hand'||nearPad()<HANDOFF){st.what='Waiting for your hand to leave';yield}st.padUser='robot'}
const write=(s,est,o={})=>{const n=book.filter(b=>!b.odd).length+1,b={place:n,s,est,layer:H.off,ord:s.own?s.n:s.ord,...o};book.push(b);s.cup=n-1;st.place=n;if(live)notes();return b}
function* swapBack(o){if(st.pad||st.padUser==='hand'){yield;return}const t=o.swap;st.padUser='robot';talk('Here is the right one.','you',2.4);yield* P3.wait(.8);o.swap=null;st.padUser=null;t.where='pad';t.p=[...lot.pad,3+t.kind.head/2];t.cleared=true;st.pad=t}
/** One screw from the pad to the next numbered place. */
function* putAway(){
 const s=st.pad;yield* handClear();st.what='Reading its length';yield* over(lot.away,48);yield* P3.wait(.35)
 const est=readLength(s),exp=expected(),off=exp!==null&&Math.abs(est-exp)>OFF;let ours=true
 if(off&&!s.cleared){
  st.flags++;st.asked++;st.what='Asking';say('This screw reads '+est.toFixed(1)+' mm. The others from the '+layerName(H.off)+' read '+exp.toFixed(1)+' mm. It asks before it puts it away.');talk('This one is '+est.toFixed(1)+' mm, the others are '+exp.toFixed(1)+'. Is it from here?','robot',3.6);yield* P3.wait(3)
  ours=s.own;talk(ours?'Yes, that hole is different.':'No, that is an old one. Well spotted.','you',2.6);if(!ours)st.right++;yield* P3.wait(1.6)
 }
 s.odd=!ours;const cup=ours?book.filter(b=>!b.odd).length:ODD,num=cup+1
 st.what=ours?'Putting it in place '+num:'Putting it aside';if(ours)say('Screw '+num+', '+est.toFixed(1)+' mm, from the '+layerName(H.off)+'.')
 const got=yield* grab(s,s.p)
 if(!got){
  st.refused++;st.byYou++;yield* swing(Q_LIFT);st.padUser=null;if(s.kind.iron)st.log.push('missed on the pad');say((s.kind.iron?'It cannot reach this one from here.':'The magnet does not hold this one. It is '+(s.kind.look==='brass'?'brass.':'stainless.'))+' Your fingers have to put it in place '+num+'.');talk((s.kind.iron?'I cannot reach this one.':'My magnet does not hold this one.')+' Place '+num+', please.','robot',3.6);yield* P3.wait(1.2);const b=ours?write(s,est,{hand:true}):null
  yield* yours(s,s.p,lot.cups[cup],'cup');if(!b)s.cup=ODD;return
 }
 if(!ours){s.cup=ODD;s.known=true;yield* release(lot.cups[ODD],'cup',4);st.padUser=null;yield* over(lot.away,48);return}
 write(s,est);yield* release(lot.cups[cup],'cup',4);st.padUser=null;yield* over(lot.away,48)
}
/** The person moves a screw by hand from a to b, with the free hand, while the robot keeps back. */
function* yours(s,a,b,where){
 while(H.mv<1||!['wait','pad?','screw?','pause'].includes(H.mode))yield
 st.padUser='hand';const o=1-M_(),keep={mode:H.mode,arms:H.arms[o]},tip=(p,z)=>{const t=o?1:-1;return unitU([p[0],p[1],z+18],[lot.side*.8,.42,-.45],[-t*.75,-.35,.4],.75)},g=q=>{const r=[null,null];r[o]=q;return r};let done=false;H.mode='idle'
 const high=()=>{H.via[o]=[-lot.side*50,0,110]};go(g(tip(a,where==='pad'?26:14)),()=>{s.where='fingers';s.fh=o;st.pad=null;go(g(tip(b,where==='pad'?14:26)),()=>{s.where=where;s.p=[b[0],b[1],4+s.kind.head/2];if(where==='pad'){s.p[2]=3+s.kind.head/2;st.pad=s}go(g(keep.arms),()=>{H.mode=keep.mode;st.padUser=null;done=true},340);high()},300);high()},340);high();while(!done)yield
}
// ---- looking for a screw that got away
function* search(){
 const lost=st.lost;if(lost.where==='kept'){lost.where='pad';lost.p=[...lot.pad,3+lost.kind.head/2];st.pad=lost;st.lost=null;resume();return}
 st.what='Watching where it goes';while(lost.where==='falling')yield;yield* P3.wait(.4)
 if(lost.where==='floor'){
  st.floor++;const w={left:'at the left end',right:'at the right end',far:'at the far side',near:'on your side'}[lost.side_];say('It rolled off the table '+w+'. The robot stays up here: it cannot climb down, and it keeps its feet '+EDGE+' mm from the edge.');talk('It went over the edge '+w+'. I cannot get it.','robot',3.6);yield* P3.wait(3.5);lost.where='kept';talk('Got it.','you',2)
  yield* P3.wait(1);lost.where='pad';lost.p=[...lot.pad,3+lost.kind.head/2];st.pad=lost;st.lost=null;resume();return
 }
 say('It puts its stick on its back and goes to look. It has to see the screw: '+SIGHT[0]*2+'° of view, and nothing in the way.');yield* stowTool();if(st.lookFor!==lost){st.lookFor=lost;st.lookT=st.time;st.dis=new Set();freshLook()}lookFrom(sim.pose)
 let bring_=null,point=null;const exp=expected(),dismissed=st.dis;if(gap2(sim.pose,lot.station)<40)yield* P3.walk(lot.gate,70,6,4)
 const t0=st.lookT;for(let n=0;n<26&&!bring_&&st.time-t0<GIVEUP;n++){
  st.what='Looking for the screw';lookFrom(sim.pose);const seen=allLoose().filter(s=>!dismissed.has(s)&&!s.known&&sees(sim.pose,s.p)).sort((a,b)=>gap2(a.p,sim.pose)-gap2(b.p,sim.pose))[0]
  if(seen){
   st.look=seen;const net=explore(sim.pose);yield;const spot=reachSpots(seen.p,net)[0]
   if(!spot){dismissed.add(seen);const est=Math.round((seen.len+bell()*ERR*2)*10)/10;if(exp===null||Math.abs(est-exp)<OFF*2){point=seen;break}continue}
   st.what='Going closer';for(const p of pathTo(net,spot.n))yield* P3.walk(p,80,4,3);yield* P3.wait(.6);const est=readLength(seen)
   if(exp===null||Math.abs(est-exp)>OFF){
    st.flags++;st.asked++;st.what='Asking';say('It found a screw of '+est.toFixed(1)+' mm. '+(exp===null?'It has no other screw from the '+layerName(H.off)+' to compare it with':'The others from the '+layerName(H.off)+' read '+exp.toFixed(1)+' mm')+', so it asks you.');talk('Found one, '+est.toFixed(1)+' mm. '+(exp===null?'':'The others are '+exp.toFixed(1)+'. ')+'Is it this one?','robot',3);yield* P3.wait(2.4)
    if(seen!==lost){if(exp!==null)st.right++;dismissed.add(seen);seen.known=true;talk('No, that is an old one. Keep looking.','you',2.6);yield* P3.wait(1.2);continue}
    talk('Yes, that is the one.','you',2.4);yield* P3.wait(1)}
   bring_={s:seen,est};break
  }
  // nothing in sight: turn or walk to where the most unseen table comes into view for the least time
  const net=explore(sim.pose);yield;let best=null,bs=0,c=0;const un=st.seen.filter(k=>!k.on);if(un.length<4)break
  for(const s of lot.spots){if(net.cost[s.n]>1e8||(s.ij[0]+s.ij[1])%2)continue;let v=0;for(const k of un){const d=gap2(k.p,s);if(d<SIGHT[1]&&sees(s,k.p))v+=1/(1+gap2(k.p,lost.p0||lot.at)/160*(gap2(k.p,lost.p0||lot.at)/160))}if(++c%60===0)yield;const sc=v/(net.cost[s.n]+2.5);if(v>.25&&sc>bs){bs=sc;best=s}}
  if(!best)break;st.walks++;say('Nothing yet. It walks to where it can see more of the table.');for(const p of pathTo(net,best.n))yield* P3.walk(p,90,6,4)
 }
 st.look=point
 if(bring_){
  const s=bring_.s;s.ord=lost.n;st.what='Picking it up';yield* takeTool();const got=yield* grab(s,s.p);yield* stowTool()
  if(got){st.found++;say('Got one: '+bring_.est.toFixed(1)+' mm. It takes it back to the numbered places.');yield* goBack();yield* takeTool();st.lost=null;write(s,bring_.est,{found:true});const cup=s.cup;st.what='Putting it in place '+(cup+1);yield* release(lot.cups[cup],'cup',4);yield* over(lot.away,48);if(s!==lost)st.wrongFound=true;resume();return}
  st.refused++;if(s.kind.iron)st.log.push('missed on the table');say('It found the screw, but '+(s.kind.iron?'it cannot get the magnet onto it.':'the magnet does not hold it. It is '+(s.kind.look==='brass'?'brass.':'stainless.'))+' You pick it up.');talk('Here it is, but '+(s.kind.iron?'I cannot reach it.':'my magnet does not hold it.'),'robot',3.4);yield* P3.wait(1.5)
 }else if(point){const ok=point===lost;st.pointed=(st.pointed||0)+(ok?1:0);say('It sees a screw, but there is no room to stand near enough to it. It says where.');talk('I see one there, but I cannot stand close enough.','robot',3.6);yield* P3.wait(2.2);talk(ok?'I see it. Thank you.':'That is an old one. I will look.','you',2.4);yield* P3.wait(1.6);st.look=null}else{say('It has not found the screw. You look for it yourself.');talk('I cannot find it. Sorry.','robot',3.2);yield* P3.wait(1.5)}
 yield* goBack();yield* takeTool();yield* over(lot.away,48);st.byYou++;lost.where='kept';yield* P3.wait(1.6);talk('Here it is.','you',2);lost.where='pad';lost.p=[...lot.pad,3+lost.kind.head/2];st.pad=lost;st.lost=null;resume()
}
const allLoose=()=>[...screws,...lot.strays].filter(s=>s.where==='table')
function resume(){if(H.mode==='wait'&&!H.resume)nextOut()}
function* goBack(){st.what='Walking back';if(gap2(sim.pose,lot.station)>30||Math.abs(wrap(sim.pose[2]-lot.station[2]))>6){const net=explore(sim.pose);yield;let b=-1,bc=1e9;for(const s of lot.spots){const e=gap2(s,lot.gate);if(e>75||Math.abs(wrap(s[2]-lot.gate[2]))>40||net.cost[s.n]>1e8)continue;const c=net.cost[s.n]+e/60;if(c<bc&&legOK(s,lot.gate,-14)){bc=c;b=s.n}}if(b>=0)for(const p of pathTo(net,b))yield* P3.walk(p,90,6,4);yield* P3.walk(lot.gate,70,3,2)}yield* P3.walk(lot.station,50,1.5,.8)}
/** Places from which the stick comes down on a point. */
function reachSpots(p,net){
 const L=P3.leanFor(0,HOMES),out=[];for(const s of lot.spots){if(net.cost[s.n]>1e8)continue;const b=toWorld(s,L),q=toBody([b[0],b[1],s[2]],p),hx=q[0]-C.HX,hy=q[1]-C.HY,r=Math.hypot(hx,hy),y=Math.atan2(hy,hx)/D;if(r<88||r>112||y<-48||y>78)continue;if(!P3.reach(0,[q[0],q[1],8-HIGH],TIP,CLOSE,-75,-150,-30)||!P3.reach(0,[q[0],q[1],34-HIGH],TIP,CLOSE,-75,-150,-30))continue;out.push([net.cost[s.n],s])}
 return out.sort((a,b)=>a[0]-b[0]).map(o=>o[1])
}
/** Back out of the tray, last one first. */
function* giveBack(b){
 const s=b.s;st.what='Fetching number '+b.place;say('Number '+b.place+' next: '+b.est.toFixed(1)+' mm, back into the '+layerName(b.layer)+'.');b.out=true
 if(!s.kind.iron||!(yield* grab(s,s.p))){if(s.kind.iron)st.log.push('missed in the cup');st.byYou++;talk('Number '+b.place+' is one for your fingers.','robot',3);yield* swing(Q_LIFT);st.padUser='hand';yield* yours(s,lot.cups[b.place-1],lot.pad,'pad');if(live)notes();return}
 yield* over(lot.away,48);yield* handClear();st.what='Laying it on the pad';yield* release(lot.pad,'pad',3);s.p=[...lot.pad,3+s.kind.head/2];st.pad=s;yield* over(lot.away,48);st.padUser=null;if(live)notes()
}
function* job(){
 st.busy=true;if(live)marks();if(H.mode==='waiting'){st.stage=0;steps();say('Screw by screw. You lay each one on the pad.');H.mode='idle';nextOut()}
 for(const b of book)if(b.out&&b.s.where==='cup')b.out=false
 if(!(st.lost&&!st.held&&['table','falling'].includes(st.lost.where))){yield* goBack();yield* takeTool()}
 if(st.held){const s=st.held,b=book.find(k=>k.s===s);if(b&&!b.out){yield* release(lot.cups[b.place-1],'cup',4)}else if(b){yield* handClear();yield* release(lot.pad,'pad',3);st.pad=s;st.padUser=null}else if(s.odd){s.cup=ODD;s.known=true;yield* release(lot.cups[ODD],'cup',4)}else{const f=st.lost;st.lost=null;write(s,readLength(s),f?{found:true}:{});yield* release(lot.cups[s.cup],'cup',4)}}
 if(st.tool==='claw')yield* over(lot.away,48)
 while(H.mode!=='done'){
  if(st.tool!=='claw'&&(!st.lost||st.pad&&!H.back)){yield* goBack();yield* takeTool();yield* over(lot.away,48)}
  if(!H.back&&st.pad&&book.some(b=>b.s===st.pad)){const s=st.pad;yield* swing(Q_LIFT);if(H.mv>=1)yield* yours(s,s.p,lot.cups[s.cup],'cup');else yield;continue}
  if(!H.back&&st.pad){yield* putAway();continue}
  {const o=lot.strays.find(q=>q.swap&&q.known&&q.where==='cup');if(o&&!H.back){yield* swapBack(o);continue}}
  if(st.lost&&!['table','falling','floor','kept'].includes(st.lost.where))st.lost=null
  if(st.lost){yield* search();continue}
  if(!H.back&&H.mode==='wait'&&!H.resume&&H.mv>=1)nextOut()
  if(!H.back){
   if(H.resume&&H.mode==='wait'&&H.mv>=1&&book.filter(b=>!b.odd).length===screws.filter(s=>s.layer<=H.off).length){const f=H.resume;H.resume=null;f()}
  }else{const b=book.filter(k=>!k.out).sort((a,c)=>a.ord-c.ord).pop();if(b&&!st.pad&&!H.holds&&st.padUser!=='hand'&&H.mode!=='wait'){yield* giveBack(b);continue}}
  st.what='Waiting for the next one';yield
 }
 st.what='Putting the stick away';yield* stowTool();while(H.mv<1)yield;st.what='Done';st.busy=false;st.ended='done';result();if(live){marks();notes()}
}
function* halt(){st.what='Stopping';for(let n=0;st.padUser==='hand'&&n<840;n++)yield;if(st.padUser==='robot')st.padUser=null;yield* stowTool();sim.order=[0,0,0];while(!P3.still())yield;st.look=null;st.busy=false;st.what='Stopped';say('Stopped, with the stick on its back. You wait too. Press Go on to continue.');if(live)marks()}
/** Which hole has which screw now. */
function result(){
 const bad=[];for(const s of [...screws,...lot.strays])if(s.now&&Math.abs(s.len-s.now.len)>=1)bad.push({hole:s.now,s});const old=lot.strays.filter(s=>s.now&&Math.abs(s.len-s.now.len)<1)
 st.bad=bad;const left=screws.filter(s=>s.where==='table'||s.where==='floor'||s.where==='kept')
 st.card=bad.length?'Not perfect. '+bad.map(b=>'Hole '+b.hole.n+' ('+layerName(b.hole.layer)+') had a '+b.hole.len.toFixed(1)+' mm screw and now has one of '+b.s.len.toFixed(1)+' mm. '+(b.hole.felt?'You felt that it was wrong.':'Nobody noticed.')).join(' ')+(left.length?left.some(s=>s.where==='kept')?' You still have the right one.':' The right one is still lying about.':''):'All '+lot.count+' screws are back where they came from, or an equal one is.'
 if(old.length)st.card+=' Hole '+old.map(s=>s.now.n).join(' and ')+' has an old screw from the table that is as good as the same. Nobody noticed.'
 say('Back together in '+mmss(st.time)+'. '+st.card);talk(bad.length?'Hm, something is not right.':'It plays again. Thank you.','you',5)
}
const mmss=s=>Math.floor(s/60)+':'+String(Math.floor(s%60)).padStart(2,'0')
const rigidInv=m=>{const r=[m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0],t=[m[12],m[13],m[14]];return [...r,-(r[0]*t[0]+r[4]*t[1]+r[8]*t[2]),-(r[1]*t[0]+r[5]*t[1]+r[9]*t[2]),-(r[2]*t[0]+r[6]*t[1]+r[10]*t[2]),1]}
const rigidInv2=M=>{const s=Math.sign(M[0]*(M[5]*M[10]-M[6]*M[9])-M[4]*(M[1]*M[10]-M[2]*M[9])+M[8]*(M[1]*M[6]-M[2]*M[5]));const N=M.slice();if(s<0)for(const k of [8,9,10])N[k]*=-1;const I=rigidInv(N);return s<0?mul([1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,1],I):I}

app.tick=dt=>{
 st.n++;if(!st.busy)return;st.time+=dt;person(dt);fall(dt)
 if(st.n%8===0){refreshHands();const M=P3.robotBase(),iron=[];if(sim.arm){const f=mul(M,frames(0,sim.q[0])[2]);iron.push([at(f,st.tool==='claw'?TIP:[68,0,0]),at(f,[30,0,0]),9])}iron.push([at(M,[62,-68,40]),at(M,[62,68,40]),10]);for(const k of [0,1]){const f=mul(M,frames(k,sim.q[k])[2]),h=at(M,[C.HX,k?-C.HY:C.HY,40]),n=at(f,[0,0,0]);iron.push([h,n,14]);if(k||!sim.arm)iron.push([n,at(f,[60,0,0]),10])}let g=1e9;for(const a of iron)for(const c of H.caps)g=Math.min(g,segSeg(a[0],a[1],c[0],c[1])-a[2]-c[2]);st.gapNow=g;if(g<st.gap)st.gap=g;if(g<0&&st.log.length<20)st.log.push([st.time.toFixed(1),H.mode,st.what,st.padUser,g.toFixed(0)].join(' '))
  if(sim.bad.some(b=>b)||sim.q.some((q,i)=>!allowed(i,q))){st.joints++;st.log.push('J '+[st.time.toFixed(1),st.what,sim.q.map((q,i)=>allowed(i,q)?'':i+':'+q.map(x=>x.toFixed(1))).join(''),sim.bad.join()].join(' '))};for(const [i,f] of sim.feet.entries())if(!(sim.arm&&i===0))st.edge=Math.min(st.edge,TX-Math.abs(f[0]),TY-Math.abs(f[1]))}
}
// ================= the picture =================
const art={job:[],hands:[[],[]]},LEVELS=4
const keepList=[],putJ=(g,o)=>{const q=put(g,o);art.job.push(q);return q}
function lathe(prof,N=30){const P=[],I=[];for(const [r,z] of prof)for(let j=0;j<=N;j++){const t=j/N*2*Math.PI;P.push(Math.cos(t)*r,Math.sin(t)*r,z)}for(let k=0;k<prof.length-1;k++)for(let j=0;j<N;j++){const a=k*(N+1)+j,b=a+N+1;I.push(a,a+1,b,a+1,b+1,b)}const g={p:P,i:I};g.n=P3.normals(P,I,true);return g}
const smin=(a,b,k)=>{const h=Math.max(k-Math.abs(a-b),0)/k;return Math.min(a,b)-h*h*k*.25}
function boneD(p,b){const [a,c,ra,rb]=b,dx=c[0]-a[0],dy=c[1]-a[1],dz=c[2]-a[2],ex=p[0]-a[0],ey=p[1]-a[1],ez=p[2]-a[2];let t=(ex*dx+ey*dy+ez*dz)/(dx*dx+dy*dy+dz*dz||1);t=t<0?0:t>1?1:t;return Math.hypot(ex-dx*t,ey-dy*t,ez-dz*t)-ra-(rb-ra)*t}
/** A smooth surface where f(p)=0 inside the box lo..hi (surface nets). */
function skin(f,lo,hi,c){
 const [nx,ny,nz]=[0,1,2].map(k=>Math.ceil((hi[k]-lo[k])/c)+1),id=(x,y,z)=>(z*ny+y)*nx+x,F=new Float32Array(nx*ny*nz),V=new Int32Array(nx*ny*nz).fill(-1),P=[],N=[],I=[]
 for(let z=0;z<nz;z++)for(let y=0;y<ny;y++)for(let x=0;x<nx;){const v=f([lo[0]+x*c,lo[1]+y*c,lo[2]+z*c]),skip=Math.max(1,Math.floor(v/c*.6));for(let k=0;k<skip&&x<nx;k++)F[id(x++,y,z)]=v}
 const E=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]],grad=p=>norm([0,1,2].map(k=>{const a=p.slice(),b=p.slice();a[k]+=1;b[k]-=1;return f(a)-f(b)}))
 for(let z=0;z<nz-1;z++)for(let y=0;y<ny-1;y++)for(let x=0;x<nx-1;x++){
  const v=[];let m=0;for(let k=0;k<8;k++){v[k]=F[id(x+(k&1),y+(k>>1&1),z+(k>>2))];if(v[k]<0)m|=1<<k}if(!m||m===255)continue
  const s=[0,0,0];let q=0;for(const [a,b] of E)if((v[a]<0)!==(v[b]<0)){const t=v[a]/(v[a]-v[b]);for(let r=0;r<3;r++)s[r]+=(a>>r&1)+((b>>r&1)-(a>>r&1))*t;q++}
  const p=[lo[0]+(x+s[0]/q)*c,lo[1]+(y+s[1]/q)*c,lo[2]+(z+s[2]/q)*c];V[id(x,y,z)]=P.length/3;P.push(...p);N.push(...grad(p))}
 const quad=(a,b,d,e,flip)=>{if(a<0||b<0||d<0||e<0)return;flip?I.push(a,b,d,a,d,e):I.push(a,d,b,a,e,d)}
 for(let z=1;z<nz-1;z++)for(let y=1;y<ny-1;y++)for(let x=1;x<nx-1;x++){const a=F[id(x,y,z)]<0
  if(a!==F[id(x+1,y,z)]<0)quad(V[id(x,y-1,z-1)],V[id(x,y,z-1)],V[id(x,y,z)],V[id(x,y-1,z)],a)
  if(a!==F[id(x,y+1,z)]<0)quad(V[id(x-1,y,z-1)],V[id(x-1,y,z)],V[id(x,y,z)],V[id(x,y,z-1)],a)
  if(a!==F[id(x,y,z+1)]<0)quad(V[id(x-1,y-1,z)],V[id(x,y-1,z)],V[id(x,y,z)],V[id(x-1,y,z)],a)}
 return {p:P,n:N,i:I}
}
function handShape(u){const B=handBones(u),f=p=>{let d=1e9;for(let k=0;k<B.length;k++)d=smin(d,boneD(p,B[k]),k%4===0?12:k>15?9:2.5);return smin(d,boneD(p,[[-40,0,0],[14,0,0],25,24]),20)};return skin(f,[-40,-62,-118],[222,78,34],4.5)}
const along_=(a,b)=>{const z=norm(sub(b,a)),x=norm(cross(Math.abs(z[2])<.9?[0,0,1]:[1,0,0],z)),y=cross(z,x);return [...x,0,...y,0,...z,0,...a,1]}
const LOOK={steel:'#b9c0c4',brass:'#d3a84a',black:'#33363a'}
function room(){
 put(roundBox([-TX,-TY,-34],[TX,TY,0],9,3),{color:'#b98a5a',grain:[.0022,.03,.03],shine:.12});for(const [x,y] of [[-1,-1],[1,-1],[-1,1],[1,1]])put(box([x*(TX-70)-30,y*(TY-60)-30,-740],[x*(TX-70)+30,y*(TY-60)+30,-34]),{color:'#8f6a45',cast:false})
 put(box([-3000,-3000,-760],[3000,3000,-740]),{color:'#77807d',cast:false,shine:0})
}
function dress(){
 for(const o of art.job){const i=scene.objects.indexOf(o);if(i>=0)scene.objects.splice(i,1);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b]);gl.deleteVertexArray(o.mesh.vao)}art.job=[]
 const {w,d,at:c}=lot,M=mul(move(c[0],c[1],0),turnZ(lot.turn)),BODY_=['#c8553d','#3f7d8c','#d9a441','#5d6f52'][lot.tone],DARK='#2b2f33'
 // cutting mat, felt pad, the fan of numbered places
 putJ(roundBox([-165,-120,0],[165,120,2.2],2,1),{color:'#3e6b5c',model:M,shine:0});{const g=[];for(let x=-150;x<=150;x+=25)g.push(box([x-.4,-112,2.2],[x+.4,112,2.45]));for(let y=-100;y<=100;y+=25)g.push(box([-157,y-.4,2.2],[157,y+.4,2.45]));putJ(merge(g),{color:'#5f8d7d',model:M,cast:false,shine:0})}
 putJ(cylinder([...lot.pad,0],[...lot.pad,3],25,30),{color:'#e8e2d0',shine:0,grain:[.4,.4,.4]});putJ(P3.ring([...lot.pad,3],24,1.3,[0,0,1],36),{color:'#ef7d32',shine:0})
 {const P=[],I=[],N=24,a0=lot.fan[0]-12,a1=lot.fan[1]+12,rr=[72,130];for(const z of [0,2.6])for(let k=0;k<=N;k++)for(const r of rr){const a=(a0+(a1-a0)*k/N)*D;P.push(lot.hip[0]+Math.cos(a)*r,lot.hip[1]+Math.sin(a)*r,z)}const s=(N+1)*2;for(let k=0;k<N;k++){const q=s+2*k;I.push(q,q+1,q+2,q+1,q+3,q+2);for(const o of [0,1])I.push(2*k+o,s+2*k+o,2*k+2+o,s+2*k+o,s+2*k+2+o,2*k+2+o)}for(const k of [0,2*N])I.push(k,k+1,s+k,k+1,s+k+1,s+k);putJ({p:P,i:I},{color:'#eef0ea',shine:.1})}
 const cup=lathe([[0,2.8],[9,2.8],[9.9,9.5],[11.2,9.5],[11.4,0]],22);putJ(merge(lot.cups.slice(0,ODD).map(q=>P3.moved(cup,move(...q,0)))),{color:'#f7f8f4',shine:.15});putJ(P3.moved(cup,move(...lot.cups[ODD],0)),{color:'#ff9a76',shine:.15})
 // the radio: front shell with its insides, battery clip, board, back cover
 const W2=w/2,D2=d/2,sh=[box([-W2,-D2,0],[W2,D2,4]),box([-W2,-D2,4],[-W2+4,D2,25]),box([W2-4,-D2,4],[W2,D2,25]),box([-W2+4,-D2,4],[W2-4,-D2+4,25]),box([-W2+4,D2-4,4],[W2-4,D2,25])];for(const x of [-1,1])for(const y of [-1,1])sh.push(cylinder([x*(W2-10),y*(D2-10),4],[x*(W2-10),y*(D2-10),24],5,12))
 putJ(merge(sh),{color:BODY_,model:M,shine:.15});putJ(merge([cylinder([-W2+44,0,4],[-W2+44,0,11],30,28)]),{color:DARK,model:M});putJ(cylinder([-W2+44,0,11],[-W2+44,0,13.5],15,22),{color:'#a9b0b3',model:M,shine:.6});putJ(merge([cylinder([W2+.5,-D2+26,16],[W2+7,-D2+26,16],11,22),cylinder([W2+.5,D2-28,16],[W2+6,D2-28,16],8,20)]),{color:DARK,model:M,shine:.3});putJ(merge([cylinder([-W2+8,D2+4,28],[W2-22,D2+4,28],2,10),cylinder([W2-22,D2+4,28],[W2-19,D2+4,28],3.2,10),box([-W2+2,D2,22],[-W2+16,D2+7,33])]),{color:'#c6ccd0',model:M,shine:.7})
 art.cell=putJ(cylinder([W2-92,-6,12],[W2-38,-6,12],8,20),{color:'#a53f35',model:M,shine:.4});art.nub=putJ(cylinder([W2-38,-6,12],[W2-35,-6,12],3,12),{color:'#d9dcdd',model:M,shine:.6})
 art.part=[[putJ(merge([roundBox([-W2,-D2,25],[W2,D2,36],5,3)]),{color:BODY_,shine:.15}),putJ(merge([0,1,2,3,4,5].map(k=>box([-W2+20,-20+k*8,36],[-W2+68,-17+k*8,36.3]))),{color:DARK,cast:false,shine:0}),putJ(merge(screws.filter(s=>s.layer===0).map(s=>cylinder([...s.hole,35.9],[...s.hole,36.25],4,14))),{color:'#1c1f22',cast:false,shine:0})],
  [putJ(box([-W2+8,D2-34,20],[W2-8,D2-7,22]),{color:'#2f7a4d',shine:.25}),putJ(box([-W2+8,-D2+7,20],[W2-60,-D2+26,22]),{color:'#2f7a4d',shine:.25}),putJ(box([-W2+8,-D2+26,20],[-W2+18,D2-34,22]),{color:'#2f7a4d',shine:.25}),putJ(merge([box([-20,D2-30,22],[4,D2-14,25]),box([20,D2-28,22],[34,D2-16,24.5]),cylinder([46,D2-21,22],[46,D2-21,30],5,14),box([-W2+40,-D2+10,22],[-W2+56,-D2+20,25])]),{color:'#23272b'})],
  [putJ(merge([box([W2-80,-16,19],[W2-28,5,21]),box([W2-30,-16,4],[W2-28,5,20]),box([W2-80,-16,4],[W2-78,5,20])]),{color:'#aab1b4',shine:.6})]]
 // what else stands about
 for(const o of lot.solid.slice(1)){const m=move(o.c[0],o.c[1],0),h=o.hi[2]
  if(o.name==='mug'){putJ(lathe([[0,0],[36,0],[39,5],[39,h],[35,h],[34,8],[0,8]],34),{color:'#e9e2d2',model:m,shine:.35});putJ(tube([[38,0,h-18],[58,0,h-22],[64,0,h/2],[56,0,22],[38,0,20]],5.5,10),{color:'#e9e2d2',model:mul(m,turnZ(50)),shine:.35});putJ(cylinder([0,0,h-16],[0,0,h-14],34.5,28),{color:'#4a2f1f',model:m,shine:.5,cast:false})}
  else if(o.name==='tape')putJ(lathe([[20,0],[34,0],[34,h],[20,h],[20,0]],34),{color:'#d8c79c',model:m,shine:.4})
  else if(o.name==='tin'){putJ(lathe([[0,0],[38,0],[38,h],[36,h],[36,h-3],[0,h-3]],34),{color:'#4c6f94',model:m,shine:.4});putJ(P3.ring([0,0,h],37,1.6),{color:'#c9ced0',model:m,shine:.6})}
  else putJ(merge([tube([[-66,-15,6],[-20,-9,7],[4,0,7],[30,6,7],[66,4,7]],5.5,10),tube([[-66,15,6],[-20,9,7],[4,0,7],[30,-6,7],[66,-4,7]],5.5,10),cylinder([4,0,1],[4,0,13],9,18)]),{color:'#c0392f',model:m,shine:.3})}
 art.screw=new Map();for(const s of [...screws,...lot.strays]){const k=s.kind,r=k.head/2,g=lathe([[0,1.9],[r*.55,1.8],[r*.95,.9],[r,0],[k.shank/2,-.2],[k.shank/2,-s.len+1.4],[.4,-s.len]],14),x=merge([box([-r*.62,-.45,1.2],[r*.62,.45,2.02]),box([-.45,-r*.62,1.2],[.45,r*.62,2.02])]);art.screw.set(s,[putJ(g,{color:LOOK[k.look],shine:.7}),putJ(x,{color:'#17191b',cast:false,shine:0})])}
 art.skin=P3.lin(H.skin);art.shirt=P3.lin(H.shirt)
}
function movables(){
 for(let l=0;l<LEVELS;l++){const g=handShape(l/(LEVELS-1));for(const h of [0,1])art.hands[h].push(put(g,{color:'#c98f6b',shine:.05}))}
 const fore=lathe([[0,-8],[24,-4],[25.5,10],[28,60],[37,140],[43,200],[43,250],[0,258]],24),up_=lathe([[0,-34],[44,-32],[52,-20],[54,20],[52,120],[60,250],[54,282],[34,304],[0,312]],24);art.fore=[0,1].map(()=>put(fore,{color:'#c98f6b',shine:.03}));art.up=[0,1].map(()=>put(up_,{color:'#4d6f8f',shine:0,grain:[.1,.1,.1]}));art.cuff=[0,1].map(()=>put(P3.ring([0,0,-26],47,7,[0,0,1],24),{color:'#4d6f8f',shine:0}))
 art.driver=[put(lathe([[0,0],[1.6,0],[1.9,3],[1.9,56],[6,58],[9,66],[10,80],[8.6,92],[10,104],[10,150],[7,160],[0,162]],18),{color:'#e0a32e',shine:.4}),put(lathe([[0,-.2],[1.8,-.2],[2.1,3],[2.1,57],[0,57]],12),{color:'#aeb5b9',shine:.7})]
 art.stick=[put(merge([tube([[48,0,5],[70,0,5],[80,0,1],[91,0,-6]],3.4,12),cylinder([60,-13,5],[60,13,5],3.4,10)]),{color:'#2b2f33',shine:.3}),put(cylinder([89,0,-4.8],[98.8,0,-11.2],5,16),{color:'#c07a3a',shine:.5}),put(cylinder([98.4,0,-11],[100,0,-12],3.2,14),{color:'#dfe4e6',shine:.7})]
 const fc=frames(0,Q_CRADLE)[2],posts=[56,83].map(x=>{const p=at(fc,[x,0,5]);return box([p[0]-3.5,p[1]-3.5,58.8],[p[0]+3.5,p[1]+3.5,p[2]-3.4])});art.cradle=fc;art.fixed=put(merge([roundBox([-50,42,58.8],[50,64,66],3,2),...posts]),{color:'#2b2f33',shine:.2})
}
const LIE=lift(-90)[8]<0?-1:1                             // which way the tip points when a screw is laid down
const lying=(s,z)=>mul(mul(move(s.p[0],s.p[1],s.p[2]),turnZ(s.yaw)),mul(mul(move(s.len/2*LIE,0,0),lift(-90)),turnZ((s.roll||0)/D*1)))
function screwM(s){
 if(s.where==='hole'){const h=s.now||s,p=holeAt(h);const drop_=lot.on[h.layer]===1?0:-900;return drop_?null:move(p[0],p[1],p[2]+(s.lift||0))}
 if(s.where==='driver'){const t=driverTip();return move(t[0],t[1],t[2]-1.6)}
 if(s.where==='magnet'){const m=mul(P3.robotBase(),st.tool==='claw'?frames(0,sim.q[0])[2]:art.cradle),t=at(m,TIP);return st.tool==='claw'?move(t[0],t[1],t[2]-2):mul(m,mul(move(...TIP),lift(90)))}
 if(s.where==='fingers'){const g=at(H.M[s.fh],[112,14,-62]);return move(...g)}
 return s.where==='floor'||s.where==='kept'?null:lying(s)
}
const partM=k=>{const T=mul(move(lot.at[0],lot.at[1],0),turnZ(lot.turn));if(lot.on[k]===1)return T;const base=[25,20,4][k];if(H.part&&H.part.k===k){const c=H.arms[H.part.h].c,g=[c[0]-(H.part.h?26:-26),c[1]+34,c[2]+8];return mul(move(g[0],g[1],g[2]-[26,14,6][k]+(0)),turnZ(lot.turn))}const p=lot.partAt[k]||lot.parts[k];return mul(move(p[0]-(k===2?0:0),p[1],-base+.5),turnZ(lot.turn))}
function show(){
 if(art.seed!==st.seed){art.seed=st.seed;dress()}
 const B=P3.robotBase();art.fixed.model=B;const tm=mul(B,st.tool==='claw'?frames(0,sim.q[0])[2]:art.cradle);for(const o of art.stick)o.model=tm;art.stick[2].emit=st.magnet?1.4:0
 for(const h of [0,1]){const l=Math.round(H.arms[h].u*(LEVELS-1)),{W,E,S}=H.limb[h];art.hands[h].forEach((o,k)=>{o.visible=k===l;o.model=H.M[h];o.rgb=art.skin});art.fore[h].model=along_(W,E);art.fore[h].rgb=art.skin;art.up[h].model=along_(E,S);art.up[h].rgb=art.shirt;art.cuff[h].model=along_(E,S);art.cuff[h].rgb=art.shirt.map(v=>v*1.2)}
 {const a=H.arms[M_()],t=driverTip(),z=a.y,x=a.x,y=cross(z,x);for(const o of art.driver){o.visible=!!H.tool;o.model=[...x,0,...y,0,...z,0,...t,1]}}
 art.part.forEach((l,k)=>{const m=partM(k);for(const o of l)o.model=m});art.cell.rgb=P3.lin(lot.fixed?'#4f9a55':'#a53f35')
 for(const [s,l] of art.screw){const m=screwM(s);for(const o of l){o.visible=!!m;if(m)o.model=m}}
}
// ---- the page
const mid=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2]
const VIEWS={'The bench':()=>({az:-90+lot.side*40,el:36,dist:1500,at:[lot.side*90,-10,20]}),'The numbered places':()=>({az:-90+lot.side*52,el:46,dist:560,at:[...lot.cups[5],10]}),'The radio':()=>({az:-90-lot.side*30,el:42,dist:640,at:[...lot.at,20]}),'Over your shoulder':()=>({az:-90-lot.side*6,el:52,dist:1500,at:[lot.side*70,-40,0]}),'From above':()=>({az:-90,el:87,dist:1950,at:[0,0,0]})}
const cam={follow:false,name:'',shown:0}
const STEPS=['Back cover: screws out','Circuit board: screws out','Battery clip: screws out','New battery','Battery clip back on','Circuit board back in','Back cover back on']
function setView(n){Object.assign(view,VIEWS[n]());cam.name=n;cam.follow=false;if(stage.clientWidth<560)view.dist*=1.2;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels);s('#drop',st.dropNext);s('#wrong',st.wrongNext);$('#go').textContent=st.busy?'Working':H.mode!=='waiting'&&!st.ended?'Go on':st.ended?'Another radio, take it apart':'Take it apart';$('#go').disabled=st.busy&&!app.paused
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#views button').forEach(b=>b.setAttribute('aria-pressed',b.textContent===cam.name))
}
const say_steps=()=>STEPS.map((j,k)=>'<li class="'+(k<st.stage?'done':k===st.stage?'now':'')+'">'+j+'</li>').join('')
function steps(){if(live)$('#steps').innerHTML=say_steps()}
function notes(){if(!live)return;$('#book').innerHTML=book.length?'<table><tr><th>Place</th><th>From</th><th>Length</th><th></th></tr>'+book.map(b=>'<tr class="'+(b.out?'out':'')+'"><td>'+b.place+'</td><td>'+layerName(b.layer)+'</td><td>'+b.est.toFixed(1)+' mm</td><td>'+[b.found?'found':b.hand?'by hand':'',b.out?'back':''].filter(Boolean).join(', ')+'</td></tr>').join('')+'</table>':'<p>Nothing yet.</p>'}
function start(){if(st.busy)return;app.paused=false;if(st.ended){deal();if(live)setView(cam.name)}P3.run(job);if(live)marks()}
const stop=()=>{if(st.busy&&st.what!=='Stopping')P3.run(halt)}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;if(cam.follow)view.dist=Math.min(view.dist,900);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=start;$('#stop').onclick=()=>{stop();marks()};$('#another').onclick=()=>{deal();setView(cam.name)};$('#drop').onclick=()=>{st.dropNext=!st.dropNext;marks()};$('#wrong').onclick=()=>{st.wrongNext=!st.wrongNext;marks()}
 const l=(p,text,dx,dy)=>({p,text,dx,dy});scene.labels=[l(()=>[...lot.pad,3],'You lay each screw here',-60,60),l(()=>[...lot.cups[ODD],8],'11: not ours',40,40),l(()=>[...lot.at,36],'A small radio',-120,-60),l(()=>at(mul(P3.robotBase(),st.tool==='claw'?frames(0,sim.q[0])[2]:art.cradle),TIP),'Stick with a small magnet it can switch',30,-70),l(()=>lot.partAt[0]?[...lot.partAt[0],12]:null,'Back cover',-30,-50)]
}
app.frame=dt=>{
 show();const e=1-Math.exp(-dt/.45);if(cam.follow){const b=bodyPose(),to=[b[0],b[1],60];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-cam.shown>150){cam.shown=performance.now();const inn=book.filter(b=>!b.odd&&!b.out).length;$('#drop').disabled=$('#wrong').disabled=!st.busy||H.back;if(st.dropWas!==st.dropNext||st.wrongWas!==st.wrongNext){st.dropWas=st.dropNext;st.wrongWas=st.wrongNext;marks()}
  P3.stats([['In numbered places',inn+' of '+lot.count],['Dropped',st.drops],['Found by the robot',st.found],['Wrong size noticed',st.right],['Moves left to your hands',st.byYou+' of '+lot.count*2],['Feet to the table edge',st.edge<1e8?Math.round(st.edge/10)+' cm at least':'-'],['Time',mmss(st.time)],['Doing',st.what]])}
}
app.overlay=fg=>{
 const W=stage.clientWidth,h=stage.clientHeight,X=p=>P3.project(p);fg.textAlign='center';fg.textBaseline='middle'
 {const a=X([...lot.cups[0],10]),b=X([lot.cups[0][0]+12,lot.cups[0][1],10]),px=a&&b?Math.hypot(a[0]-b[0],a[1]-b[1]):0;if(px>5||view.dist<2000){fg.font='700 '+clamp(Math.round(px*.85),9,17)+'px system-ui';lot.cups.forEach((c,k)=>{const o=[c[0]-lot.hip[0],c[1]-lot.hip[1]],l=Math.hypot(...o),q=l>104?1:-1,s=X([c[0]+o[0]/l*q*19,c[1]+o[1]/l*q*19,3]);if(s){const full=book.some(b=>!b.out&&b.place===k+1);fg.fillStyle=k===ODD?'#a8401c':full?'#0f7a47':'#43504a';fg.fillText(k+1,s[0],s[1])}})}}
 if(st.seen&&st.lost&&st.busy&&st.lost.where!=='falling'){for(const c of st.seen){const s=X([...c.p,0]);if(!s)continue;fg.fillStyle=c.on?'#0f7a47':'#ffffff';fg.globalAlpha=c.on?.55:.35;fg.beginPath();fg.arc(s[0],s[1],c.on?2.6:1.8,0,7);fg.fill()}fg.globalAlpha=1
  if(!sim.arm){const e=X([...toWorld(sim.pose,EYE),HIGH+EYE[2]]);fg.strokeStyle='#0f7a47';fg.lineWidth=1.5;fg.setLineDash([5,5]);for(const a of [-SIGHT[0],SIGHT[0]]){const s=X([...toWorld(sim.pose,[EYE[0]+Math.cos(a*D)*SIGHT[1],Math.sin(a*D)*SIGHT[1]]),0]);if(e&&s){fg.beginPath();fg.moveTo(e[0],e[1]);fg.lineTo(s[0],s[1]);fg.stroke()}}fg.setLineDash([])}}
 const mark=(p,c)=>{const s=X(p);if(s){fg.strokeStyle=c;fg.lineWidth=2.5;fg.beginPath();fg.arc(s[0],s[1],13,0,7);fg.stroke()}}
 if(st.look&&st.look.where==='table')mark(st.look.p,'#0f7a47');if(st.ended&&st.bad.length){for(const s of screws)if(s.where==='table')mark(s.p,'#d0401c');for(const b of st.bad)mark(holeAt(b.hole),'#d0401c')}
 fg.textAlign='left';fg.font='600 14px system-ui'
 for(const t of st.talk){if(t.until<st.time&&!st.ended||t.until+6<st.time)continue;const b=bodyPose(),p=X(t.by==='you'?H.limb[M_()].W:[b[0],b[1],130]);if(!p)continue;const lines=[''],max=Math.min(230,W-40);for(const w of t.text.split(' ')){const l=lines[lines.length-1];if(l&&fg.measureText(l+' '+w).width>max)lines.push(w);else lines[lines.length-1]=l?l+' '+w:w}
  const w=Math.max(...lines.map(l=>fg.measureText(l).width))+22,H2=lines.length*19+13,x=clamp(p[0]-w/2,6,W-w-6),y=clamp(p[1]-H2-26,8,h-H2-20);fg.fillStyle=t.by==='you'?'#ffffff':'#94edbd';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,H2,10);fg.fill();fg.stroke();const q=clamp(p[0],x+16,x+w-16);fg.beginPath();fg.moveTo(q-7,y+H2-.8);fg.lineTo(q,y+H2+12);fg.lineTo(q+7,y+H2-.8);fg.fill();fg.stroke();fg.fillStyle='#10261c';lines.forEach((l,k)=>fg.fillText(l,x+11,y+16+k*19))}
}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined)
if(live){room();movables();scene.centre=[0,-60,40];scene.radius=820;scene.sky='#c9cfca';scene.sun=norm([-.35,.42,1]);Object.assign(view,{min:220,max:4200});page();app.speed=2;setView('The bench');steps();notes();P3.start()}
return {st,H,lot,screws,book,deal,start,stop,setView,sees,cam,
 report:()=>({seed:st.seed,t:Math.round(st.time),N:lot.count,mode:H.mode,back:H.back,what:st.what,placed:book.length,drops:st.drops,found:st.found,pointed:st.pointed,floor:st.floor,flags:st.flags,right:st.right,byYou:st.byYou,refused:st.refused,bad:st.bad&&st.bad.length,lost:st.lost&&st.lost.where,pad:!!st.pad,pu:st.padUser,gap:Math.round(st.gap),edge:Math.round(st.edge),joints:st.joints,walks:st.walks,ended:st.ended,log:st.log.join('|')})}
})()
if(typeof module!=='undefined'&&module)module.exports=BENCH

