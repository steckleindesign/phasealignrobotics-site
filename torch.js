'use strict'
// Holds the light: a sink cabinet, a trap to be taken apart, two hands at work, and a robot that keeps the work lit from low down.
// Loaded after rev-f-physics.js and play3d.js. mm, degrees, z up. The cabinet's back wall is y=0, its opening y=-DEEP, its floor z=0.
// What is worked out here: straight lines from the lamp to points on the work, past pipes, hands, bottles and the robot itself;
// how bright each point is; which place and which arm pose light it best; where a dropped nut bounces and rolls.
const TORCH=(()=>{
const {box,roundBox,cushion,cylinder,ring,tube,merge,view,scene,bot,app,TICK,mix,wrap,add,sub,mulS,cross,norm,len}=P3
const dt3=P3.dot,live=!!gl,put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,rgb:[0,0,0],mesh:{},...o,paint(){}})
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),chance=p=>rnd()<p,pick=a=>a[Math.floor(rnd()*a.length)]
const smooth=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)}

// ---- assumed numbers
const HALF=500,DEEP=600,HIGH=690                           // inside of the cabinet
const CD=80,BEAM=[24,58]                                   // lamp: candela in the middle of the beam; full to the first angle, nothing past the second
const FINE=700,SEE=200                                     // lux: plenty for fine work; enough to see by
const OK_=1/3,LIT=.45                                  // share of the full score that counts as lit well enough, and below which the robot looks for something better
const KEEP=30                                              // the lamp and the claw stay this far from hands and arms
const LAMP=[112,0,5],TORCHX=[46,110],CLW=13                // the torch in the claw: its glass, its length along the shin, how far the claw is closed
const Q_MAST=[18,40,-44,CLW],Q_NEAR=[18,30,-60,24]         // the torch in its holder over the front corner of the tray, and the claw just clear of it
const FOOT={x0:-130,x1:138,y0:-120,y1:120}                 // the floor the standing robot takes up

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
const HANDS={grip:{f:[25,40,25],thumb:[[18,26,-10],[46,32,-34],[70,22,-60],[90,12,-80]]},open:{f:[8,14,10],thumb:[[18,26,-8],[48,48,-20],[78,62,-26],[104,66,-30]]}}
const GRASP=[109,15,-50]                                   // where a gripped nut sits in the hand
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

// ---- one job: how the pipes run, what stands in the cabinet, where the person kneels
const lot={},st={},H={},nut={},torch={}
const seg=(a,b,r)=>[a,b,r]
function deal(s){
 st.seed=seed=(s??Math.floor(Math.random()*1e9))|0;for(let k=0;k<4;k++)rnd()
 const tx=between(-110,110),ty=-between(205,238),side=chance(.5)?1:-1,beta=(side>0?between(-25,40):180-between(-25,40)),zA=between(366,392),R=39
 const T=[tx,ty],e=[tx+2*R*Math.cos(beta*D),ty+2*R*Math.sin(beta*D)],zU=zA-between(50,66),zB=zA-between(4,14)
 Object.assign(lot,{T,e,side,beta,zA,zU,zB,R,sink:[[tx-between(180,230),-DEEP+110,490],[tx+between(180,230),-70,HIGH]]})
 // the bend that comes off, as a line of points: down from the nut, round, up, over and back to the wall
 const u=[Math.cos(beta*D),Math.sin(beta*D)],U=[[tx,ty,zA-4]];for(let k=0;k<=8;k++){const a=Math.PI*(1+k/8),x=R+R*Math.cos(a);U.push([tx+u[0]*x,ty+u[1]*x,zU+R*Math.sin(a)])}
 U.push([e[0],e[1],zB-22]);for(let k=1;k<=4;k++){const a=k/4*Math.PI/2;U.push([e[0],e[1]+22*(1-Math.cos(a)),zB-22+22*Math.sin(a)])}
 lot.nutB=[e[0],-92,zB];U.push([e[0],lot.nutB[1]+4,zB]);lot.U=U;lot.nutA=[tx,ty,zA]
 lot.fixed=[seg([tx,ty,494],[tx,ty,zA+8],20),seg([e[0],-84,zB],[e[0],4,zB],21),seg([tx,ty,474],[tx,ty,492],34)]
 const vx=[tx-between(95,130),tx+between(95,130)],hose=[];lot.valves=vx.map(x=>[x,-30,between(300,340)])
 lot.valves.forEach((v,k)=>{const top=[tx+(k?28:-28),-52,HIGH-10],b=between(35,75),pts=[];for(let i=0;i<=8;i++){const q=i/8;pts.push([v[0]+(top[0]-v[0])*q*q*(3-2*q)+Math.sin(q*Math.PI)*(k?18:-18),v[1]-10+(top[1]-v[1])*q-Math.sin(q*Math.PI)*b,v[2]+26+(top[2]-v[2]-26)*q])}hose.push(pts)})
 if(chance(.6)){const s2=chance(.5)?1:-1,pts=[];for(let i=0;i<=10;i++){const q=i/10;pts.push([s2*HALF+(tx+s2*22-s2*HALF)*q,-60+(ty+60)*q*q,150+Math.sin(q*Math.PI)*260+(445-150)*q])}lot.drain=pts}else lot.drain=null
 lot.hoses=hose
 lot.fixed.push(...hose.flatMap(p=>p.slice(1).map((q,i)=>seg(p[i],q,8))),...lot.valves.map(v=>seg([v[0],0,v[2]],[v[0],v[1]-14,v[2]],14)),...(lot.drain?lot.drain.slice(1).map((q,i)=>seg(lot.drain[i],q,13)):[]))
 // the washing-up bowl under the trap, and what lives in the cabinet
 lot.bowl={c:[(tx+e[0])/2+between(-12,12),clamp((ty+e[1])/2,-232,-175)],r:80,h:58}
 lot.things=[];const crowded=chance(.5)?1:-1
 for(const [kind,r,h] of [['spray',38,270],['bleach',44,250],['soap',34,215],['tin',42,130],['tabs',58,150],['roll',50,120]]){
  if(!chance(.72))continue
  for(let n=0;n<40;n++){const sd=chance(.72)?crowded:-crowded,back_=chance(.75),p=[sd*between(150,HALF-r-4),back_?-between(r+4,120):-between(r+30,DEEP-r-30)];if(!back_)p[0]=sd*(HALF-r-between(3,16))
   if(Math.hypot(p[0]-lot.bowl.c[0],p[1]-lot.bowl.c[1])<lot.bowl.r+r+10||lot.things.some(o=>Math.hypot(o.c[0]-p[0],o.c[1]-p[1])<o.r+r+5)||Math.abs(p[0]-e[0])<r+30&&p[1]>-150&&h>240)continue
   lot.things.push({kind,r,h,c:p,a:rnd()*360,tone:Math.floor(rnd()*3)});break}
 }
 lot.round=[...lot.things,{c:lot.bowl.c,r:lot.bowl.r,h:lot.bowl.h}]
 lot.still=[...lot.fixed,...lot.things.map(o=>seg([o.c[0],o.c[1],Math.min(o.r,o.h/2)],[o.c[0],o.c[1],o.h-Math.min(o.r,o.h/2)*.8],o.r*.9))]
 lot.boxes=[[...lot.sink],[[lot.bowl.c[0]-62,lot.bowl.c[1]-62,0],[lot.bowl.c[0]+62,lot.bowl.c[1]+62,lot.bowl.h]]]
 // the person: kneels a little to one side, uses one hand more than the other
 Object.assign(H,{px:clamp(tx+between(-120,120),-230,230),main:chance(.85)?1:-1,step:-1,mode:'waiting',t:0,left:0,grips:0,rate:0,arms:[null,null],trap:{on:1,m:[0,0,0]},newOn:false,skin:pick(['#c98f6b','#e0b08e','#8d5a3e','#b57a55']),shirt:pick(['#4d6f8f','#7d5a6b','#5b7a5e','#a0603c']),said:null,over:false})
 H.eye=[H.px,-DEEP-90,400];for(const h of [0,1])H.arms[h]=rest(h);H.goal=H.arms.map(a=>a);H.from=H.arms.map(a=>a);H.mv=1
 nut.at='hand';nut.show=false;nut.dropAt=chance(.75)?3:-1;nut.wait=false;nut.count=0;physics.clear();nut.body=null
 // the robot: put in by hand, near the opening, on the emptier side
 findFree();setPhysics()
 set.gait='Trot';set.rate=1.6;set.step=12;set.height=34;set.stance=0;P3.run(null)
 P3.teleport(...lot.home);torch.at='mast';torch.on=1
 Object.assign(st,{busy:false,ended:'',what:'Waiting',time:0,work:0,lit:0,lie:0,sum:0,lieSum:0,walks:0,moves:0,found:0,shown:0,gap:1e9,joints:0,q:{S:0,L:0,n:0},soft:1,poor:0,log:[],said:'',n:0,stage:-1,talk:null,tried:-1,wet:0,fail:''})
 refreshHands();lot.lying=layTorch();shapeJob();measure();say('The water is off and the trap has been emptied. You have put the robot in the cabinet, with the light in its holder. Press Hold the light.');steps();if(live)marks()
}
// ---- where the robot can stand
const rectGap=(pose,c)=>{const p=toBody(pose,c);return Math.hypot(Math.max(FOOT.x0-p[0],0,p[0]-FOOT.x1),Math.max(FOOT.y0-p[1],0,p[1]-FOOT.y1))}
const CORNERS=[[FOOT.x0,FOOT.y0],[FOOT.x1,FOOT.y0],[FOOT.x1,FOOT.y1],[FOOT.x0,FOOT.y1]]
function fits(pose,m=6){
 for(const c of CORNERS){const w=toWorld(pose,c);if(w[0]<-HALF+m||w[0]>HALF-m||w[1]>-m||w[1]<-DEEP+m)return false}
 for(const o of lot.round)if(rectGap(pose,o.c)<o.r+m)return false
 return true
}
/** Does the standing robot, with its holder, keep clear of hands and arms? */
function underArms(pose,m=KEEP,list=H.caps){
 const w=(x,y,z)=>[...toWorld(pose,[x,y]),z],pts=[[w(-60,-60,96),w(-60,60,96)],[w(60,-60,96),w(60,60,96)],[w(52,45,96),w(112,66,162)],[w(-60,0,96),w(60,0,96)]]
 return pts.every(([a,b])=>capsGap(a,b,list)>m)
}
const legOK=(a,b,m=4)=>{const n=Math.ceil(Math.max(Math.hypot(a[0]-b[0],a[1]-b[1])/20,Math.abs(wrap(b[2]-a[2]))/9))||1,da=wrap(b[2]-a[2]);for(let k=0;k<=n;k++){const s=k/n;if(!fits([a[0]+(b[0]-a[0])*s,a[1]+(b[1]-a[1])*s,a[2]+da*s],m))return false}return true}
const keyOf=(x,y,a)=>x+','+y+','+a
/** The cheapest walks from where it stands to every place, over a lattice of places 30 mm and 20 degrees apart. Cost in seconds. */
function explore(from,avoid,caps=H.caps){
 const S=lot.spots,n=S.length,cost=new Float32Array(n).fill(1e9),prev=new Int32Array(n).fill(-2),bad=new Int8Array(n),done=new Uint8Array(n),bins=[]
 const ok=k=>{if(!bad[k])bad[k]=!avoid||underArms(S[k],14,caps)?1:-1;return bad[k]>0},push=(k,c)=>{const b=Math.floor(c*4);(bins[b]=bins[b]||[]).push(k)}
 const sec=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])/52+Math.abs(wrap(a[2]-b[2]))/26
 S.forEach((s,k)=>{if(Math.hypot(s[0]-from[0],s[1]-from[1])<75&&Math.abs(wrap(s[2]-from[2]))<45&&legOK(from,s,1)){cost[k]=sec(from,s);prev[k]=-1;push(k,cost[k])}})
 for(let b=0;b<bins.length;b++)for(let i=0;bins[b]&&i<bins[b].length;i++){const k=bins[b][i];if(done[k])continue;done[k]=1;for(const m of lot.links[k])if(!done[m]&&ok(m)){const c=cost[k]+sec(S[k],S[m]);if(c<cost[m]-1e-4){cost[m]=c;prev[m]=k;push(m,c)}}}
 return {cost,prev,from}
}
function pathTo(net,k){
 const pts=[];for(let i=k;i>=0;i=net.prev[i])pts.push(lot.spots[i]);pts.push(net.from);pts.reverse()
 const out=[];for(let i=0;i<pts.length-1;){let j=pts.length-1;while(j>i+1&&!legOK(pts[i],pts[j],3))j--;out.push(pts[j]);i=j}return out
}
function findFree(){
 lot.spots=[]
 for(let x=-HALF+120;x<=HALF-120;x+=30)for(let y=-DEEP+125;y<=-120;y+=30)for(let a=0;a<360;a+=20)if(fits([x,y,a]))lot.spots.push([x,y,a])
 lot.spots.forEach((s,k)=>{s.n=k});const at_=new Map(lot.spots.map((s,k)=>[keyOf(...s),k]));lot.links=lot.spots.map(([x,y,a])=>[[x-30,y,a],[x+30,y,a],[x,y-30,a],[x,y+30,a],[x,y,(a+20)%360],[x,y,(a+340)%360]].map(q=>at_.get(keyOf(...q))).filter(k=>k!==undefined))
 const good=lot.spots.filter(p=>p[1]<-360&&Math.abs(wrap(p[2]-90))<=40);let best=null,bs=-1e9
 for(const p of good){const s=Math.abs(p[0]-lot.bowl.c[0])*.2-Math.abs(p[1]+430)*.4-Math.abs(wrap(p[2]-80))*.3+lot.spots.reduce((n,q)=>n+(Math.sign(q[0]-lot.bowl.c[0])===Math.sign(p[0]-lot.bowl.c[0])?1:0),0)*.5;if(s>bs){bs=s;best=p}}
 if(!best)return deal(st.seed+1);lot.home=best;lot.view=best[0]>lot.bowl.c[0]?-1:1
}

// ---- the arms: where hands are, from what they hold
const unit=(c,x,y)=>{x=norm(x);y=norm(sub(y,mulS(x,dt3(x,y))));return {c,x,y}}
const NONE=[0,0,0],mixPose=(a,b,t)=>unitU(mix(a.c,b.c,t),mix(a.x,b.x,t),mix(a.y,b.y,t),a.u+(b.u-a.u)*t),unitU=(c,x,y,u)=>({...unit(c,x,y),u})
/** h: 0 left hand, 1 right hand. Resting: just outside the opening. */
const rest=h=>unitU([H.px+(h?150:-150),-DEEP-60,235],[h?-.25:.25,1,.1],[h?-.5:.5,0,.85],.15)
/** The matrix of a hand from what it holds. mirror: the left hand. */
function handM(a,h){const z=cross(a.x,a.y),s=h?1:-1,g=[GRASP[0],GRASP[1],GRASP[2]*s],o=[0,1,2].map(k=>a.c[k]-a.x[k]*g[0]-a.y[k]*g[1]-z[k]*g[2]);return [...a.x,0,...a.y,0,...z.map(v=>v*s),0,...o,1]}
const UP_=290,FORE=258
function limb(h){                                          // wrist, elbow, shoulder
 const M=H.M[h],W=[M[12],M[13],M[14]],s=h?1:-1;let S=[H.px+s*200,-DEEP-400,470];const far=UP_+FORE-14
 {const d=sub(W,S),l=len(d);if(l>far)S=add(S,mulS(d,(l-far)/l))}
 const d=sub(W,S),l=len(d),n=mulS(d,1/l),a=(UP_*UP_-FORE*FORE+l*l)/(2*l),hgt=Math.sqrt(Math.max(0,UP_*UP_-a*a)),pole=norm(sub([s*.8,-.1,-.6],mulS(n,dt3([s*.8,-.1,-.6],n))))
 return {W,E:add(add(S,mulS(n,a)),mulS(pole,hgt)),S}
}
function refreshHands(){
 H.M=[0,1].map(h=>handM(H.arms[h],h));H.limb=[0,1].map(limb);H.caps=[]
 for(const h of [0,1]){
  const u=H.arms[h].u,B=u>.5?BONES_GRIP:BONES_OPEN,M=H.M[h],{W,E,S}=H.limb[h];for(const b of B)H.caps.push([at(M,b[0]),at(M,b[1]),(b[2]+b[3])/2])
  const m1=mix(W,E,.35);H.caps.push([W,m1,29],[m1,E,41],[E,S,50])
 }
 lot.trapCaps=H.trap.on>0?lot.U.slice(1).map((q,i)=>[add(lot.U[i],H.trap.m),add(q,H.trap.m),20]):[]
 lot.nutCaps=[...(H.trap.m[1]===0?[[[...lot.nutA.slice(0,2),lot.zA-11],[...lot.nutA.slice(0,2),lot.zA+11],27]]:[]),[[lot.nutB[0],lot.nutB[1]-11,lot.zB],[lot.nutB[0],lot.nutB[1]+11,lot.zB],27]]
}
// ---- the job in steps: where the hands go. v: a free choice of how to hold, made again at every new grip.
const JOB=[
 {name:'Undo the nut under the sink',at:'A',t:13},{name:'Undo the nut at the wall',at:'B',t:13},{name:'Take the bend off and empty it',at:'U',t:8,out:true},
 {name:'New nut and washer on the pipe',at:'E',t:13},{name:'Put the bend back',at:'U',t:8,back:true},{name:'Tighten the nut under the sink',at:'A',t:12},{name:'Tighten the nut at the wall',at:'B',t:12},{name:'Look for drips',at:'L',t:8}]
function holdA(h,v,c){const s=h?1:-1,f=(12+v[0]*50)*D,tilt=(v[1]-.35)*.7;return unitU(c,[-s*Math.sin(f),Math.cos(f),tilt],[0,0,v[2]<.72?1:-1],1)}
function holdB(h,v,c){const s=h?1:-1,f=(28+v[0]*30)*D;return unitU(c,[-s*Math.sin(f),Math.cos(f),(v[1]-.4)*.6],[s*(v[2]-.5)*.8,0,1],1)}
function chooseGrip(){
 const iron=metal();let best=null,bs=-1e9
 for(let n=0;n<12;n++){const g=someGrip(),keep=H.arms;H.arms=g;refreshHands();const see=visible().length;H.arms=keep;refreshHands();const d=Math.min(handGap(g[0],0,iron),handGap(g[1],1,iron),see*6);if(d>bs){bs=d;best=g}if(d>30)break}
 H.grips++;H.rock=0;H.eye=[H.px+between(-70,70),-DEEP-between(60,120),JOB[H.step].at==='E'?between(215,300):between(330,450)];reachTo(...best);H.next=between(9,15)
}
function someGrip(){
 const j=JOB[H.step],v=[rnd(),rnd(),rnd()],w=[rnd(),rnd(),rnd()],m=H.main>0?1:0,o=1-m,A=lot.nutA,B=lot.nutB,g=[null,null]
 const low=H.trap.on>0?add(A,[lot.R*Math.cos(lot.beta*D),lot.R*Math.sin(lot.beta*D),lot.zU-lot.zA-lot.R+6]):A
 if(j.at==='A'){g[m]=holdA(m,v,add(A,[0,0,w[1]*20]));g[o]=w[2]<.3?unitU([lot.T[0]+(o?70:-70),-DEEP+30,170],[o?-.5:.5,1,.3],[0,0,1],.3):holdA(o,[w[0]*.8+.2,.1+w[1]*.3,.2],w[2]<.7?low:[lot.T[0],lot.T[1],lot.zA+72])}
 else if(j.at==='B'){g[m]=holdB(m,v,add(B,[0,-2,14+w[1]*12]));const r=[lot.e[0],lot.e[1]+20,lot.zB];g[o]=w[2]<.4?rest(o):holdA(o,[w[0],.2,.3],w[2]<.7?low:r)}
 else if(j.at==='U'){const c=add(low,[0,0,6]),d=[Math.cos(lot.beta*D)*34,Math.sin(lot.beta*D)*34,14];const l=lot.side>0?0:1;g[l]=holdA(l,[.5+v[0]*.4,.05,.3],sub(c,[d[0],d[1],-18]));g[1-l]=holdA(1-l,[.5+w[0]*.4,.05,.3],add(c,[d[0],d[1],18]))}
 else if(j.at==='E'){g[m]=holdA(m,[v[0],.1+v[1]*.3,.2],[A[0],A[1],A[2]+22]);g[o]=w[2]<.4?rest(o):holdA(o,[w[0]*.7+.3,.5,.2],[A[0],A[1],A[2]+76])}
 else{g[0]=rest(0);g[1]=rest(1)}
 return g
}
const metal=()=>{                                          // the robot as a few lines: torch, arm, body, holder
 const M=P3.robotBase(),t=torch.at==='claw'||sim.arm?mul(M,frames(0,sim.q[0])[2]):mul(M,torch.rest),w=(x,y,z)=>at(M,[x,y,z]),out=[[at(t,LAMP),at(t,[34,0,5]),14],[w(-50,-50,50),w(-50,50,50),14],[w(50,-50,50),w(50,50,50),14],[w(-50,0,50),w(50,0,50),14],[w(52,45,60),w(112,66,122),6]]
 if(sim.arm)out.push([at(t,[34,0,5]),at(mul(M,frames(0,sim.q[0])[1]),[C.FEM,0,0]),16]);return out}
const handGap=(p,h,iron)=>{const M=handM(p,h),keep=H.M;H.M=[M,M];const l=limb(h);H.M=keep;let g=1e9;const parts=[[at(M,[0,0,0]),at(M,[90,0,0]),34],[at(M,[90,0,-10]),at(M,[140,0,-50]),38],[l.W,l.E,38]];for(const a of iron)for(const b of parts)g=Math.min(g,segSeg(a[0],a[1],b[0],b[1])-a[2]-b[2]);return g}
const BENDS=[[0,-1,0],[0,-.4,1],[0,-.8,2],[1,-.6,.6],[-1,-.6,.6],[1,-1,1.6],[-1,-1,1.6]]
/** How a hand gets from one pose to the next: the shortest of a few curves that keeps off the robot. */
function curve(p,q,h){
 const iron=metal(),l=Math.min(70,len(sub(q.c,p.c))*.3);let best=null,bs=-1e9
 for(const b of BENDS){const v=mulS(b,b===BENDS[0]?l:75);let g=1e9;for(let k=1;k<6;k++){const t=k/6,m=mixPose(p,q,t);m.c=add(m.c,mulS(v,Math.sin(t*Math.PI)));g=Math.min(g,handGap(m,h,iron))}if(g>30)return v;if(g>bs){bs=g;best=v}}
 return best
}
function reachTo(a,b,speed=420){
 H.via=[0,1].map(h=>H.carry?[0,0,0]:curve(H.arms[h],[a,b][h],h))
 H.from=H.arms.map(x=>x);H.goal=[a,b];H.mv=0;H.T=Math.max(.35,...[0,1].map(h=>len(sub(H.goal[h].c,H.from[h].c))/speed+.35*len(sub(H.goal[h].x,H.from[h].x))))
}
function setHands(){
 const t=smooth(0,1,H.mv),rock=H.mv>=1&&H.mode==='work'?H.rock:0
 H.arms=[0,1].map(h=>{const p=mixPose(H.from[h],H.goal[h],t);p.c=add(p.c,mulS(H.via?H.via[h]:NONE,Math.sin(t*Math.PI)))
  if(rock&&h===(H.main>0?1:0)){const j=JOB[H.step],ax=j&&j.at==='B'?[0,1,0]:[0,0,1],c=Math.cos(rock),s=Math.sin(rock),rt=v=>{const k=cross(ax,v),d=dt3(ax,v)*(1-c);return [0,1,2].map(i=>v[i]*c+k[i]*s+ax[i]*d)};p.x=rt(p.x);p.y=rt(p.y)}
  return p})
 if(H.carry)H.trap.m=H.trapFollow()
}
const talk=(t,by='you',s=3.4)=>{st.talk={text:t,by,until:st.time+s}}
/** The person. Works only as fast as the light allows; that rule is an assumption. */
function person(dt){
 if(H.mode==='waiting'||H.over)return
 if(H.mv<1){H.mv=Math.min(1,H.mv+dt/H.T);setHands();if(H.mv<1)return;if(H.after){const f=H.after;H.after=null;f();return}}
 const j=JOB[H.step]
 if(H.mode==='clear'){if(H.cleared){H.cleared=false;const f=H.then;H.then=null;f()}return}
 if(H.mode==='work'){
  H.rate=clamp((st.soft-.08)/(OK_-.08),0,1);H.left-=dt*H.rate;H.next-=dt;H.dark=H.rate<.3?(H.dark||0)+dt:0
  if(H.dark>2.6&&!(st.talk&&st.talk.until>st.time)){talk(pick(['I can’t see it.','My hand is in the light.','Bit more light, please.']),'you',2.6);H.dark=-6}
  if(j.at==='A'||j.at==='B'){H.rock=Math.sin(st.time*2.1)*.32*Math.min(1,H.rate+.15);setHands()}else if(j.at==='E'){H.rock=Math.sin(st.time*1.6)*.18*H.rate;setHands()}
  if(H.step===nut.dropAt&&H.left<j.t*.5){nut.dropAt=-1;drop();return}
  if(H.left<=0)return finishStep()
  if(H.next<=0&&(H.left>2||H.rate<.3))chooseGrip()
 }else if(H.mode==='nut'&&nut.wait==='take'){takeNut()}
}
function beginStep(){
 H.step++;if(H.step>=JOB.length){H.over=true;H.mode='done';return}
 const j=JOB[H.step];H.mode='work';H.left=j.t;H.dark=0;shapeJob();chooseGrip();st.stage=H.step;steps()
 if(j.back){const g=H.goal.slice();H.goal=H.arms.map(x=>x);H.mv=1;setHands();askWay(g,'The bend is going back in.',()=>{
  H.carry=true;H.trapFollow=trapCarry;H.mode='carry';H.trap.on=1;H.arms=g.map(p=>({...p,c:add(p.c,OUT)}));H.trap.m=OUT;H.base=g[0].c
  reachTo(...g.map(p=>({...p,c:add(p.c,DOWN)})),300);H.after=()=>{reachTo(g[0],g[1],150);H.after=()=>{H.carry=false;H.trap.m=[0,0,0];H.mode='work'}}})}
 say(j.name+'.')
}
const DOWN=[0,-14,-50],OUT=[0,-DEEP+20,-50]
/** Say what is coming, and wait until the robot has made room for it: every place the hands, the arms and the bend will pass. */
function askWay(g,words,then){
 H.mode='clear';H.cleared=false;H.then=then;talk(words);const keep=H.arms,M0=H.M,L0=H.limb,out=[]
 for(let k=0;k<=5;k++){const o=k<1?[0,0,0]:mix(DOWN,OUT,(k-1)/4);H.arms=g.map(p=>({...p,c:add(p.c,o)}));H.trap.on=1;const m=H.trap.m;H.trap.m=o;refreshHands();out.push(...H.caps.filter(c=>c[2]>12),...lot.trapCaps);H.trap.m=m}
 H.arms=keep;H.trap.on=JOB[H.step].back?0:1;refreshHands();H.sweep=out
}
const trapCarry=()=>sub(H.arms[0].c,H.base)
function finishStep(){
 const j=JOB[H.step]
 if(j.out){                                               // down off the pipes, then out through the opening. The robot is told first and gets out of the way.
  askWay(H.goal,'Taking it out now. Mind the light.',()=>{
   H.carry=true;H.base=H.goal[0].c;H.trapFollow=trapCarry;const g=H.goal,mv=o=>[{...g[0],c:add(g[0].c,o)},{...g[1],c:add(g[1].c,o)}];H.mode='carry';H.newOn=false
   reachTo(...mv(DOWN),150);H.after=()=>{reachTo(...mv(OUT),330);H.after=()=>{H.carry=false;H.trap.on=0;H.trap.m=[0,-2000,0];H.mode='pause';reachTo(rest(0),rest(1));H.after=()=>beginStep()}}})
  return
 }
 if(j.at==='E')H.newOn=true
 beginStep()
}
// ---- the points on the work that matter: on the nut and the pipe beside it, on the side the person sees
function shapeJob(){
 const j=JOB[Math.max(0,Math.min(JOB.length-1,H.step))],P=[],ringAt=(c,ax,r,offs)=>{const u=norm(cross(ax,Math.abs(ax[0])>.8?[0,1,0]:[1,0,0])),v=cross(ax,u);for(const [o,R] of offs)for(let k=0;k<12;k++){const a=(k+(o>0?.5:0))/12*2*Math.PI,n=add(mulS(u,Math.cos(a)),mulS(v,Math.sin(a)));P.push({p:add(add(c,mulS(ax,o)),mulS(n,R||r)),n})}}
 const face=c=>{for(let k=0;k<10;k++){const a=k/10*2*Math.PI;P.push({p:[c[0]+Math.cos(a)*24,c[1]-12,c[2]+Math.sin(a)*24],n:[0,-1,0]})}}   // the side of the wall nut that faces the opening
 const A=lot.nutA,B=lot.nutB
 if(j.at==='A')ringAt(A,[0,0,1],27.5,[[-6],[6],[26,20.5],[-24,20.5]])
 else if(j.at==='B'){ringAt(B,[0,1,0],27.5,[[-6],[6],[-26,20.5]]);face(B)}
 else if(j.at==='U'){face(B);ringAt(A,[0,0,1],27.5,[[0],[18,20.5]]);ringAt(B,[0,1,0],27.5,[[0]])}
 else if(j.at==='E'){ringAt([A[0],A[1],A[2]+4],[0,0,1],20.5,[[6],[20]]);for(let k=0;k<10;k++){const a=k/10*2*Math.PI;P.push({p:[A[0]+Math.cos(a)*17,A[1]+Math.sin(a)*17,A[2]+3],n:[0,0,-1],end:true})}}
 else{face(B);ringAt(A,[0,0,1],27.5,[[-8],[8]]);ringAt(B,[0,1,0],27.5,[[-8],[8]])}
 st.patch=P;st.centre=mulS(P.reduce((s,q)=>add(s,q.p),[0,0,0]),1/P.length)
}
// ---- light. E in lux at the points of the patch from a lamp at p looking along d: the straight line has to be free.
const strength=c=>{const a=Math.acos(clamp(c,-1,1))/D;return CD*(1-smooth(BEAM[0],BEAM[1],a))}
const DISC=[[0,0],[5,0],[-5,0],[0,5],[0,-5]]
/** Which points count now: seen by the person, and not under a finger. */
function visible(patch=st.patch){
 const e=H.eye;return patch.filter(q=>{const d=sub(e,q.p);if(!q.end&&!q.any&&dt3(d,q.n)<.12*len(d))return false;for(const c of H.caps)if(segSeg(q.p,q.p,c[0],c[1])<c[2]+2.5)return false;return true})
}
const walls_=()=>[...lot.still,...H.caps,...lot.trapCaps]
/** base: the robot's body frame, whose box can also stand in the way (null: leave it out). soft: use five points of the lamp's glass. */
function shine(p,d,pts,blocks,base,soft,rays){
 if(!pts.length)return {S:.5,L:0,n:0}
 {let c=[0,0,0];for(const q of pts)c=add(c,q.p);c=mulS(c,1/pts.length);let R=0;for(const q of pts)R=Math.max(R,len(sub(q.p,c)));blocks=blocks.filter(b=>segSeg(p,c,b[0],b[1])<b[2]+R+8)}      // only what is anywhere near the lines
 let S=0,L=0,n=0;const u=norm(cross(d,Math.abs(d[2])<.9?[0,0,1]:[1,0,0])),v=cross(d,u),src=soft?DISC:[[0,0]]
 for(const q of pts){
  let E=0,open=0
  for(const s of src){
   const o=[p[0]+u[0]*s[0]+v[0]*s[1],p[1]+u[1]*s[0]+v[1]*s[1],p[2]+u[2]*s[0]+v[2]*s[1]],r=sub(q.p,o),l=len(r),c=-dt3(r,q.n)/l;if(c<=.03)continue
   const I=strength(dt3(r,d)/l);if(I<.3)continue
   const e=add(q.p,mulS(q.n,3));let ok=true;for(const b of blocks)if(segSeg(o,e,b[0],b[1])<b[2]){ok=false;break}
   if(ok)for(const b of lot.boxes)if(hitsBox(o,e,b[0],b[1])){ok=false;break}
   if(ok&&base&&hitsBox(back(base,o),back(base,e),[-69,-76,0],[66,76,56]))ok=false
   if(ok){E+=I*c/(l*l)*1e6/src.length;open=1}
  }
  if(rays)rays.push([q.p,E]);S+=Math.min(E,FINE)/FINE;L+=E;n++
 }
 return n?{S:S/n,L:L/n,n}:{S:.5,L:0,n:0}
}
const nearCaps=(list,c,r)=>list.filter(b=>segSeg(c,c,b[0],b[1])-b[2]<r)
function lampNow(){
 if(torch.at==='claw'){const m=mul(P3.robotBase(),frames(0,sim.q[0])[2]);return {p:at(m,LAMP),d:[m[0],m[1],m[2]]}}
 const m=mul(P3.robotBase(),torch.rest);return {p:at(m,LAMP),d:[m[0],m[1],m[2]]}
}
torch.rest=frames(0,Q_MAST)[2]
/** A torch laid down once, as well as it can be for the first job, and never moved. It gets the same light and the same test. */
function layTorch(){
 let best=null,bs=-1;H.step=1;shapeJob();const pB=visible();H.step=0;shapeJob();const pA=visible(),pts=[...pA,...pB],bl=[...lot.fixed,...lot.trapCaps,...lot.still]
 for(let x=-HALF+40;x<=HALF-40;x+=60)for(let y=-DEEP+30;y<=-40;y+=60){
  const p=[x,y,45];if(lot.round.some(o=>Math.hypot(o.c[0]-x,o.c[1]-y)<o.r+25))continue
  for(const c of [lot.nutA,mix(lot.nutA,lot.nutB,.35),mix(lot.nutA,lot.nutB,.7),lot.nutB]){const d=sub(c,p),fl=Math.hypot(d[0],d[1]),el=Math.min(Math.atan2(d[2],fl),50*D),dir=[d[0]/fl*Math.cos(el),d[1]/fl*Math.cos(el),Math.sin(el)],a=shine(p,dir,pA,bl,null,false).S,b=shine(p,dir,pB,bl,null,false).S,s=a+b+(a>OK_*1.1)+(b>OK_*1.1);if(s>bs){bs=s;best={p,d:dir}}}
 }
 H.step=-1;return best
}
function measure(){
 const pts=visible(st.aimAt||st.patch),bl=walls_(),l=lampNow();st.rays=[];st.vis=pts;const q=shine(l.p,l.d,pts,bl,P3.robotBase(),true,st.rays);st.q=q;st.lampP=l.p
 return q
}

// ---- the arm poses that hold the torch, worked out once: where the lamp is and where it looks, in the body's frame
const POSES=(()=>{
 const out=[];for(let a=-60;a<=90;a+=15)for(let k=-32;k<=116;k+=12)for(let n=-100;n<=100;n+=12){
  const q=[a,k,n,CLW],pt=k-n;if(pt<-35||pt>100||!allowed(0,q))continue;const f=frames(0,q),p=at(f[2],LAMP);if(p[2]<-14)continue
  const back_=at(f[2],[34,0,5]);if([p,mix(p,back_,.4),mix(p,back_,.8)].some(w=>pointBox(w,[-69,-76,0],[72,76,60])<11||segSeg(w,w,[52,45,60],[116,74,122])<13))continue
  const kn=at(f[1],[C.FEM,0,0]);out.push({q,p,d:[f[2][0],f[2][1],f[2][2]],back:back_,kn})
 }return out})()
const LEAN=P3.leanFor(0,legs.map((_,i)=>home(i)))
const baseAt=pose=>{const b=toWorld(pose,LEAN);return mul(move(b[0],b[1],set.height),turnZ(pose[2]))}
/** Is the arm with the torch clear of hands (by KEEP), pipes, bottles, sink and walls? */
function armFree(M,o,blocks){
 const p=at(M,o.p),b=at(M,o.back),k=at(M,o.kn)
 for(const w of [p,b,k])if(w[0]<-HALF+16||w[0]>HALF-16||w[1]>-16||w[2]<14)return false
 if(capsGap(p,b,H.caps)<KEEP+10||capsGap(b,k,H.caps)<KEEP+16)return false
 for(const c of blocks)if(segSeg(p,b,c[0],c[1])-c[2]<16||segSeg(b,k,c[0],c[1])-c[2]<20)return false
 for(const [lo,hi] of lot.boxes)if(pointBox(p,lo,hi)<18||pointBox(b,lo,hi)<18||pointBox(mix(p,b,.5),lo,hi)<18)return false
 return true
}
/** The best arm poses from a given body frame. Returns [score, pose] or null. */
function bestArm(M,pts,centre,blocks,few,room=85){
 const c=back(M,centre),list=[]
 for(const o of POSES){const p=o.p,q=o.d,dx=c[0]-p[0],dy=c[1]-p[1],dz=c[2]-p[2],l2=dx*dx+dy*dy+dz*dz;if(l2<room*room||l2>220900)continue;const l=Math.sqrt(l2),cs=(dx*q[0]+dy*q[1]+dz*q[2])/l;if(cs<.83)continue;list.push([strength(cs)/CD*Math.min(1,(330/l)**2)*(1-.25*Math.abs(l-190)/280),o])}
 if(!list.length)return null
 list.sort((a,b)=>b[0]-a[0]);let best=null;const step=Math.max(1,Math.floor(list.length/few))
 for(let i=0;i<list.length;i+=step){const o=list[i][1],s=shine(at(M,o.p),dirOf(M,o.d),pts,blocks,M,false);if((!best||s.S>best[0])&&armFree(M,o,blocks0))best=[s.S,o]}
 return best
}
const dirOf=(M,d)=>[0,1,2].map(r=>M[r]*d[0]+M[4+r]*d[1]+M[8+r]*d[2])
let blocks0=[]
const thin=(pts,n)=>pts.length<=n?pts:pts.filter((_,i)=>i*n%pts.length<n)

// ---- what the robot does. Routines wait one tick at each yield.
const say=t=>{if(st.said!==t){st.said=t;const e=$('#task');if(e)e.textContent=t}}
const same=(a,b)=>Math.max(...a.map((v,k)=>Math.abs(v-b[k])))
/** Arm poses in between that touch neither the robot nor anything else. */
function* swing(o,rate=150){
 const M=P3.robotBase(),blocks=[...lot.still,...lot.trapCaps],a=sim.arm.q,ok=(u,v)=>{const n=Math.ceil(Math.max(...u.map((x,k)=>Math.abs(v[k]-x)))/7)||1;for(let i=1;i<=n;i++){const q=mix(u,v,i/n);if(!allowed(0,q))return false;const f=frames(0,q),p=at(M,at(f[2],LAMP)),b=at(M,at(f[2],[34,0,5]));if(p[2]<9||capsGap(p,b,H.caps)<16||capsGap(p,b,blocks)<9)return false}return true}
 if(ok(a,o)){yield* P3.arm(o,rate);return true}
 for(const v of [[a[0],60,-20],[o[0],60,-20],[45,60,-20],[45,40,-40],[a[0],20,-10],[o[0],20,-10],[45,88,0],[70,50,0],[10,50,-30]]){const via=[...v,o[3]];if(ok(a,via)&&ok(via,o)){yield* P3.arm(via,rate);yield* P3.arm(o,rate);return true}}
 return false
}
function* take(){                                          // lift one front foot and take the torch out of its holder
 if(torch.at==='claw')return
 yield* P3.freeLeg(0);yield* P3.armVia(Q_NEAR,170);yield* P3.arm([...Q_MAST.slice(0,3),24],110);yield* P3.arm(Q_MAST,120);torch.at='claw'
}
function* stow(){
 if(torch.at==='claw'){if(!(yield* swing(Q_MAST,190)))yield* P3.armVia(Q_MAST,170);torch.at='mast';yield* P3.arm([...Q_MAST.slice(0,3),24],120);yield* P3.arm(Q_NEAR,140)}
 if(sim.arm)yield* P3.plantLeg()
}
/** Look for the best way to light the points. First from where it stands; then, if that is poor, from every place it could walk to. */
function* improve(patch,centre,force){
 st.what='Working out where the light must go';st.tried=H.grips
 const pts=thin(visible(patch),14),blocks=()=>nearCaps(walls_(),centre,430);if(!pts.length)return false
 blocks0=[...lot.still,...lot.trapCaps]
 let here=null
 {const M=sim.arm?P3.robotBase():baseAt(sim.pose);here=underArms(sim.pose,18)?bestArm(M,pts,centre,blocks(),90):null;yield* P3.wait(.12)}
 const now=st.q.S
 let best=null
 if(!here||here[0]<LIT+.1){
  const bl=blocks();let n=0;const list=[],net=explore(sim.pose,true);yield
  for(const s of lot.spots){
   if(net.cost[s.n]>1e8)continue
   const d=Math.hypot(s[0]-centre[0],s[1]-centre[1]);if(d>430)continue;const p=toBody(s,centre);if(Math.abs(Math.atan2(p[1]-60,p[0]-70)/D)>100&&Math.hypot(p[0]-70,p[1]-60)>90)continue
   if(++n%6===0)yield
   if(!underArms(s))continue
   const r=bestArm(baseAt(s),thin(pts,8),centre,bl,14);if(!r)continue
   list.push([r[0]-net.cost[s.n]*.008,s])
  }
  list.sort((a,b)=>b[0]-a[0])
  for(const [,s] of list.slice(0,14)){yield;const r=bestArm(baseAt(s),pts,centre,bl,60);if(r&&(!best||r[0]-net.cost[s.n]*.008>best[0]-net.cost[best[1].n]*.008))best=[r[0],s]}
  if(best)best.push(pathTo(net,best[1].n))
 }
 const hv=here?here[0]:0
 if(best&&best[0]>hv+.16&&best[0]>now+.12){
  st.walks++;st.what='Moving to a better place';say('The light is blocked from here. It puts the torch in its holder and walks to where the lines are free.');yield* stow()
  for(const p of best[2])yield* P3.walk(p,90,5,3)
  yield* take();const r=bestArm(P3.robotBase(),thin(visible(patch),14),centre,blocks(),110);if(r)yield* swing(r[1].q)
 }else if(here&&(force||hv>now+.08||torch.at==='mast')){
  st.moves++;st.what='Moving the lamp';yield* take();const r=bestArm(P3.robotBase(),pts,centre,blocks(),110);if(r)yield* swing(r[1].q)
 }else return false
 st.poor=0;return true
}
/** Too near a hand: draw the arm in, then plan again. */
function* giveWay(){st.what='Giving way to your hand';const q=[45,40,-40,CLW];if(!(yield* swing(q,300)))yield* P3.armVia(Q_MAST,260);st.tried=-1}
const lampGap=()=>{if(torch.at!=='claw')return 1e9;const f=mul(P3.robotBase(),frames(0,sim.q[0])[2]);return capsGap(at(f,LAMP),at(f,[34,0,5]),H.caps)}
function* makeWay(){
 st.what='Making room';yield* stow();const all=[...H.sweep,...H.caps]
 if(!underArms(sim.pose,16,all)){
  const net=explore(sim.pose,true);yield;let b=-1;for(const s of lot.spots){if(net.cost[s.n]>1e8||b>=0&&net.cost[s.n]>=net.cost[b])continue;if(s.n%8===0)yield;if(underArms(s,24,all))b=s.n}
  if(b>=0){st.walks++;for(const p of pathTo(net,b))yield* P3.walk(p,90,5,3)}else st.fail='Once there was no room to step aside, so you had to lift the bend over it.'
 }
 H.cleared=true;yield
}
function* job(){
 st.busy=true;st.what='Starting';if(live)marks()
 if(H.mode==='waiting'){beginStep()}
 while(!H.over){
  if(nut.wait==='lost'){yield* helpNut();continue}
  if(H.mode==='clear'&&!H.cleared){yield* makeWay();continue}
  const settled=H.mv>=1,q=st.soft
  if(lampGap()<14){yield* giveWay();continue}
  if(torch.at==='mast'&&settled&&H.mode==='work'){if(!(yield* improve(st.patch,st.centre,true)))yield* P3.wait(.6);continue}
  if(settled&&H.mode==='work'&&q<LIT&&st.poor>.5&&(st.tried!==H.grips||st.poor>5)){if(!(yield* improve(st.patch,st.centre)))st.poor=.6;if(st.tried===H.grips&&st.poor>5)st.poor=0;continue}
  st.what=torch.at==='claw'?'Holding the light still':'Waiting';yield
 }
 st.what='Putting the light away';yield* stow();st.what='Done';st.ended='done';st.busy=false;st.stage=JOB.length;steps()
 say('Done in '+mmss(st.time)+'. The work was lit well enough '+pct(st.lit)+' of the time. A torch left lying would have managed '+pct(st.lie)+'. On average the work got '+mean(st.sum)+', against '+mean(st.lieSum)+' from that torch.'+(st.fail?' '+st.fail:''));talk('Dry. Thank you.','you',5);if(live)marks()
}
function* halt(){
 st.what='Stopping';if(nut.at==='claw'){yield* P3.armVia(Q_TRAY,150);yield* intoTray()}yield* stow();sim.order=[0,0,0];while(!P3.still())yield;st.busy=false;st.what='Stopped';say('Stopped, with the torch in its holder. The person waits. Press Hold the light to go on.');if(live)marks()}
const pct=v=>st.work>0?Math.round(v/st.work*100)+' %':'-',mmss=s=>Math.floor(s/60)+':'+String(Math.floor(s%60)).padStart(2,'0')

// ---- the nut that gets away: a ring of ten balls, 18 g, among boxes that stand for the cabinet
const boxAt=(lo,hi)=>physics.addBox({c:lo.map((v,k)=>(v+hi[k])/2),e:lo.map((v,k)=>(hi[k]-v)/2),grip:.35})
function setPhysics(){
 physics.boxes.length=0;const b=lot.bowl
 boxAt([-HALF-60,-DEEP,-10],[-HALF,60,400]);boxAt([HALF,-DEEP,-10],[HALF+60,60,400]);boxAt([-HALF,0,-10],[HALF,60,400]);boxAt([-HALF,-DEEP-30,-10],[HALF,-DEEP,16])      // the front edge has a low lip
 for(const o of lot.things)for(const a of [0,45]){const k=physics.addBox({c:[0,0,o.h/2],e:[o.r*.9,o.r*.42,o.h/2],grip:.35});physics.move(k,mul(move(o.c[0],o.c[1],0),turnZ(a)));const m=physics.addBox({c:[0,0,o.h/2],e:[o.r*.42,o.r*.9,o.h/2],grip:.35});physics.move(m,mul(move(o.c[0],o.c[1],0),turnZ(a)))}
 for(let k=0;k<12;k++){const w=physics.addBox({c:[b.r-4,0,b.h/2],e:[4,b.r*.27,b.h/2],grip:.3});physics.move(w,mul(move(b.c[0],b.c[1],0),turnZ(k*30)))}
 nut.robot=[physics.addBox({c:[0,0,27],e:[69,76,27],grip:.35}),...[0,1,2,3].map(()=>physics.addBox({c:[0,0,30],e:[14,14,34],grip:.5}))]
}
const NUT={r:24,h:18}
function drop(){
 if(nut.at!=='hand'||H.over)return
 const h=H.main>0?1:0,c=at(H.M[h],[117,15,-62]);physics.clear();const a=rnd()*Math.PI,balls=[];for(let k=0;k<10;k++){const t=k/10*2*Math.PI;balls.push([Math.cos(t)*18,Math.sin(t)*18,0,7])}
 const q=physics.unit([rnd()-.5,rnd()-.5,rnd()-.5,rnd()-.5]);nut.body=physics.addBody({x:[c[0],c[1]-10,c[2]-26],q,mass:18,inertia:[3900,3900,7200],balls,grip:.35,drag:.3,spin:.6})
 nut.body.v=[between(-420,420),between(-380,200),between(-100,260)];nut.body.w=[between(-9,9),between(-9,9),between(-9,9)];nut.at='loose';nut.show=true;nut.t=0;nut.wait='rolling';nut.count++;H.keep={mode:H.mode==='nut'?'work':H.mode};H.mode='nut';reachTo(rest(0),rest(1));talk(pick(['Oh no, the nut.','Dropped it. Where did it go?','Butterfingers.']))
}
function rollNut(dt){
 if(nut.at!=='loose'||!nut.body)return
 const M=P3.robotBase();physics.move(nut.robot[0],M);sim.feet.forEach((f,i)=>physics.move(nut.robot[i+1],move(f[0],f[1],0)))
 physics.step(dt);nut.t+=dt;const b=nut.body,v=Math.hypot(...b.v),w=Math.hypot(...b.w);nut.quiet=v<16&&w<1.2?(nut.quiet||0)+dt:0
 if(nut.wait==='rolling'&&(nut.quiet>.35||nut.t>7)){nut.wait='lost';b.v=[0,0,0];b.w=[0,0,0];nut.at='floor'}
}
const nutM=()=>nut.at==='claw'?mul(mul(P3.robotBase(),frames(0,sim.q[0])[2]),nut.hold):nut.at==='tray'?mul(P3.robotBase(),nut.hold):nut.at==='taken'?mul(H.M[nut.h],nut.hold):nut.body?physics.toMatrix(nut.body.x,nut.body.q):P3.ONE
const PG=[63,0,3.5],Q_TRAY=[40,104,-64,16]
/** Places from which the claw comes down on the near rim of the nut, one jaw inside the ring and one outside. */
function pickSpots(c,net){
 const out=[];for(const s of lot.spots){
  if(net.cost[s.n]>1e8)continue
  if(!underArms(s))continue;const M=baseAt(s),p=back(M,c),hx=p[0]-C.HX,hy=p[1]-C.HY,l=Math.hypot(hx,hy);if(l<70||l>150||p[0]<60)continue
  const t=[p[0]-hx/l*18,p[1]-hy/l*18,13-set.height],q=P3.reach(0,t,PG,24,-90,-125,-62),up=P3.reach(0,[t[0],t[1],t[2]+45],PG,24,-90,-130,-50);if(!q||!up)continue
  if(rectGap(s,c)<4&&toBody(s,c)[0]<125)continue
  out.push([net.cost[s.n],s])
 }
 return out.sort((a,b)=>a[0]-b[0]).map(o=>o[1])
}
function* intoTray(){yield* P3.arm([...Q_TRAY.slice(0,3),24],140);nut.hold=mul(move(8,4,47+NUT.h/2),turnZ(30));nut.at='tray';yield* P3.arm([40,96,-40,24],150)}
function* handOver(){
 st.found++;st.what='Holding still for your hand';say('The nut is on its tray. It stands still until your hand has gone.');talk('Here is your nut.','robot');nut.h=toWorld(sim.pose,[8,4])[0]>H.px?1:0
 nut.wait='take';while(nut.wait==='take'||nut.wait==='taking')yield
}
function* helpNut(){
 if(nut.at==='tray'){if(sim.arm)yield* P3.plantLeg();yield* handOver();return}
 const c=nut.body.x.slice(),flat=Math.abs(physics.turn(nut.body.q,[0,0,1])[2])>.9&&c[2]<14;let why=Math.hypot(c[0]-lot.bowl.c[0],c[1]-lot.bowl.c[1])<lot.bowl.r?'It is in the bowl.':!flat?'It is leaning on something and the claw cannot take it.':c[1]<-DEEP?'It fell out of the cabinet.':''
 if(!why){
  st.what='Going for the nut';say('The nut has stopped rolling. The torch goes into its holder, still on, so the claw is free.');yield* stow()
  let ok=false,net=explore(sim.pose,true);yield
  for(const s of pickSpots(c,net).slice(0,3)){
   const w=pathTo(net,s.n);yield
   for(const p of w)yield* P3.walk(p,80,4,2);yield* P3.freeLeg(0);const M=P3.robotBase(),p=back(M,c),hx=p[0]-C.HX,hy=p[1]-C.HY,l=Math.hypot(hx,hy),t=[p[0]-hx/l*18,p[1]-hy/l*18,13-set.height],q=P3.reach(0,t,PG,24,-90,-130,-55),up=P3.reach(0,[t[0],t[1],t[2]+45],PG,24,-90,-135,-45)
   if(!q||!up){yield* P3.plantLeg();net=explore(sim.pose,true);continue}
   st.what='Picking up the nut';yield* P3.armVia(up,150);yield* P3.arm(q,90);yield* P3.arm([...q.slice(0,3),16],120);nut.hold=mul(rigidInv(mul(P3.robotBase(),frames(0,sim.q[0])[2])),physics.toMatrix(nut.body.x,nut.body.q));nut.at='claw'
   yield* P3.arm([...up.slice(0,3),16],110);yield* P3.armVia(Q_TRAY,150);yield* intoTray();yield* P3.plantLeg();ok=true;break
  }
  if(ok){yield* handOver();return}
  why='There is no room for the robot to stand where it could reach it.'
 }
 // cannot fetch it: light it up instead
 st.shown++;st.log.push('nut: '+why+' '+c.map(Math.round));st.what='Lighting the nut for you';say(why+' So it lights the nut up and leaves the picking up to you.');talk(why.startsWith('It is in')?'It is in the bowl.':'I cannot get it. Look where I point.','robot')
 const spot=[];for(let k=0;k<8;k++)spot.push({p:[c[0]+Math.cos(k)*16,c[1]+Math.sin(k)*16,c[2]+9],n:[0,0,1],any:true});st.aimAt=spot
 const M=sim.arm?P3.robotBase():baseAt(sim.pose);blocks0=[...lot.still,...lot.trapCaps];if(bestArm(M,spot,c,walls_(),60,200)){yield* take();const r=bestArm(P3.robotBase(),spot,c,walls_(),110,200);if(r)yield* swing(r[1].q)}
 yield* P3.wait(.8);nut.h=c[0]>H.px?1:0;nut.wait='take';while(nut.wait==='take'||nut.wait==='taking')yield
 st.aimAt=null
}
const rigidInv=m=>{const r=[m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0],t=[m[12],m[13],m[14]];return [...r,-(r[0]*t[0]+r[4]*t[1]+r[8]*t[2]),-(r[1]*t[0]+r[5]*t[1]+r[9]*t[2]),-(r[2]*t[0]+r[6]*t[1]+r[10]*t[2]),1]}
function takeNut(){
 nut.wait='taking';const h=nut.h,m=nutM(),c=[m[12],m[13],m[14]+4],s=h?1:-1,g=[rest(0),rest(1)];g[h]=unitU(c,[-s*.25,.62,-.74],[-s,.1,-.1].map(v=>-v*1),.6)
 reachTo(g[0],g[1],330);H.after=()=>{nut.at='taken';refreshHands();nut.hold=mul(rigidInv2(H.M[h]),m);reachTo(rest(0),rest(1),330);H.after=()=>{nut.at='hand';nut.show=false;nut.wait=false;st.aimAt=null;H.mode='work';H.left=Math.max(H.left,3);if(H.step>=0&&!H.over){chooseGrip()}}}
}
const rigidInv2=M=>{const s=Math.sign(M[0]*(M[5]*M[10]-M[6]*M[9])-M[4]*(M[1]*M[10]-M[2]*M[9])+M[8]*(M[1]*M[6]-M[2]*M[5]));const N=M.slice();if(s<0)for(const k of [8,9,10])N[k]*=-1;const I=rigidInv(N);return s<0?mul([1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,1],I):I}

app.tick=dt=>{
 if(!st.busy&&!sim.arm&&H.mode!=='nut')return
 st.n++;if(st.busy)st.time+=dt
 rollNut(dt)
 if(st.busy||H.mv<1)person(dt)
 if(st.n%8===0){
  refreshHands()
  if(st.n%16===0){const q=measure();st.soft+=(q.S-st.soft)*(1-Math.exp(-16*dt/.35));const e=16*dt
   if(H.mode==='work'&&H.mv>=1&&st.busy&&q.n){st.poor=st.soft<LIT?st.poor+e:0;st.work+=e;st.sum+=q.L*e;if(q.S>=OK_)st.lit+=e;const l=shine(lot.lying.p,lot.lying.d,st.vis,walls_(),st.busy?P3.robotBase():null,false);st.lieNow=l.S;st.lieSum+=l.L*e;if(l.S>=OK_)st.lie+=e}
   const g_=lampGap();if(g_<8&&st.log.length<30)st.log.push([st.time.toFixed(1),H.mode,H.step,H.mv.toFixed(2),st.what,g_.toFixed(0)].join(' '));st.gap=Math.min(st.gap,g_);st.gapNow=lampGap();if(sim.bad.some(b=>b)||sim.q.some((q,i)=>!allowed(i,q)))st.joints++}
 }
}

// ================= the picture: its own renderer, because the light comes from the claw =================
// A ceiling light in the kitchen (one direction, with shadows), a little from everywhere, and the torch with real shadows.
const mine=[],putN=(g,o)=>{const q=P3.put(g,o);scene.objects.pop();mine.push(q);return q}
const persp_=(tx,ty,n,f)=>[1/tx,0,0,0,0,1/ty,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0],ortho_=(rx,ry,n,f)=>[1/rx,0,0,0,0,1/ry,0,0,0,0,-2/(f-n),0,0,0,-(f+n)/(f-n),1]
const look_=(e,t,up)=>{const f=norm(sub(t,e)),s=norm(cross(f,up)),u=cross(s,f);return [s[0],u[0],-f[0],0,s[1],u[1],-f[1],0,s[2],u[2],-f[2],0,-dt3(s,e),-dt3(u,e),dt3(f,e),1]}
const ROOMLIGHT=norm([.25,-.62,.78]),MAPS={room:[2048,2048],torch:[1536,1536]},maps={},NO=[0,0,0]
let pMain,pDepth,bodyParts
const brick=robot.meshes.findIndex(m=>m[0]==='brick')
function prog(vs,fs){const p=gl.createProgram();for(const [type,src] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s);if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(p,s)}gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p));const u={};return {p,u:n=>u[n]??(u[n]=gl.getUniformLocation(p,n))}}
function initLight(){
 pMain=prog(`layout(location=0) in vec3 vertex; layout(location=1) in vec3 normal;
 uniform mat4 model,vp; uniform float unit; out vec3 p,n,o;
 void main(){o=vertex*unit;vec4 w=model*vec4(o,1.);p=w.xyz;n=mat3(model)*normal;gl_Position=vp*w;}`,`precision highp float; precision highp sampler2DShadow;
 in vec3 p,n,o; out vec4 pixel;
 uniform vec3 color,eyepos,room,grain,lampP,lampD; uniform float smoothed,emit,shine,cd,day; uniform mat4 roomM,lampM; uniform sampler2DShadow roomS,lampS;
 float hash(vec3 q){return fract(sin(dot(q,vec3(127.1,311.7,74.7)))*43758.5453);}
 float noise(vec3 q){vec3 i=floor(q),f=fract(q);f=f*f*(3.-2.*f);
  return mix(mix(mix(hash(i),hash(i+vec3(1,0,0)),f.x),mix(hash(i+vec3(0,1,0)),hash(i+vec3(1,1,0)),f.x),f.y),mix(mix(hash(i+vec3(0,0,1)),hash(i+vec3(1,0,1)),f.x),mix(hash(i+vec3(0,1,1)),hash(i+vec3(1,1,1)),f.x),f.y),f.z);}
 float seen(sampler2DShadow s,mat4 m,vec3 q,float e,float b,float miss){vec4 l=m*vec4(q,1.);if(l.w<=0.)return miss;vec3 c=l.xyz/l.w*.5+.5;if(c.x<0.||c.x>1.||c.y<0.||c.y>1.||c.z>1.)return miss;float v=0.;for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)v+=texture(s,vec3(c.xy+vec2(x,y)*e,c.z-b));return v/9.;}
 void main(){
  vec3 V=normalize(eyepos-p),N=smoothed>.5?normalize(n):normalize(cross(dFdx(p),dFdy(p)));if(dot(N,V)<0.)N=-N;
  vec3 c=color;if(grain.x+grain.y+grain.z>0.)c*=.84+.22*(noise(o*grain)*.65+noise(o*grain*2.7)*.35);
  bool in_=p.y>-${DEEP}.&&p.z<${HIGH}.&&abs(p.x)<${HALF+20}.;
  float deep=in_?exp((-${DEEP}.-p.y)/230.):1.;
  vec3 l=(in_?vec3(.011,.013,.019)+vec3(.032,.034,.04)*deep:mix(vec3(.20,.19,.185),vec3(.34,.35,.37),  .5+.5*N.z)*.3)*(.85+.3*dot(N,normalize(vec3(.3,-.8,.3))))*day;
  float m=max(dot(N,room),0.);if(m>0.)m*=seen(roomS,roomM,p+N*3.,1.2/2048.,.0009,1.);
  l+=vec3(.13,.115,.10)*m*day+shine*.6*day*m*pow(max(dot(N,normalize(V+room)),0.),30.);
  vec3 d=p-lampP;float r=length(d);d/=r;float cs=-dot(d,N),an=degrees(acos(clamp(dot(d,lampD),-1.,1.)));
  if(cs>0.&&cd>.01&&r>6.){float I=cd*(1.-smoothstep(${BEAM[0]}.,${BEAM[1]}.,an));
   if(I>.01){float E=I*cs/(r*r+900.)*1e6*seen(lampS,lampM,p+N*1.6,1.1/1536.,.00012*(1.+60./r),0.);l+=vec3(1.,.95,.86)*(E*.0016+shine*E*.0024*pow(max(dot(N,normalize(V-d)),0.),30.));}}
  l+=vec3(1.,.95,.86)*cd*.00028*(in_?1.:.15);                                   // what the walls throw back
  l=c*l+c*emit;l=1.18*(1.-exp(-l*1.25));pixel=vec4(pow(l,vec3(1./2.2)),1.);}`)
 pDepth=prog(`layout(location=0) in vec3 vertex; uniform mat4 model,vp; uniform float unit; void main(){gl_Position=vp*model*vec4(vertex*unit,1.);}`,`precision highp float; void main(){}`)
 for(const [k,[w,h]] of Object.entries(MAPS)){
  const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,w,h);for(const [a,b] of [[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE],[gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE],[gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL]])gl.texParameteri(gl.TEXTURE_2D,a,b)
  const f=gl.createFramebuffer();gl.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,t,0);gl.drawBuffers([gl.NONE]);gl.readBuffer(gl.NONE);maps[k]={t,f,w,h}
 }
 gl.bindFramebuffer(gl.FRAMEBUFFER,null)
 const graphite={'#bd7558':'#41464b','#484644':'#303439','#e6cfaf':'#595f65','#b04a29':'#697077'}
 bodyParts=robot.meshes.map(([name,c,s],i)=>{const m=P3.upload({p:cpu[i].v,i:cpu[i].f});m.colors=[c,s,graphite[c]??c].map(P3.lin);return m})
}
function passN(q,kind,eye_){
 const one=(m,model,o,rgb_)=>{gl.uniformMatrix4fv(q.u('model'),false,model);gl.uniform1f(q.u('unit'),m.unit);if(q===pMain){gl.uniform3fv(q.u('color'),rgb_);gl.uniform1f(q.u('smoothed'),m.smooth?1:0);gl.uniform3fv(q.u('grain'),o?o.grain:NO);gl.uniform1f(q.u('emit'),o?o.emit:0);gl.uniform1f(q.u('shine'),o?o.shine:.16)}gl.bindVertexArray(m.vao);gl.drawElements(gl.TRIANGLES,m.count,m.type,0)}
 for(const o of mine){if(!o.visible)continue;if(q===pDepth?!o.cast||kind==='torch'&&o.torch||kind==='room'&&o.inside:o.shell||o.hide&&o.hide(eye_)||cam.lamp&&o.torch)continue;one(o.mesh,o.model,o,o.rgb)}
 const base=P3.robotBase(),f=sim.q.map((j,i)=>frames(i,j));for(const [id,i,g] of robot.rig)if(id!==brick)one(bodyParts[id],i<0?base:mul(base,f[i][g]),null,bodyParts[id].colors[P3.finish])
}
let VPnow=P3.ONE
function render(){
 const W=stage.clientWidth,H_=stage.clientHeight,L=lampNow();let eye_,VP
 if(cam.lamp){eye_=add(L.p,mulS(L.d,3));const t=Math.tan(39*D);VP=mul(persp_(t*Math.max(1,W/H_),t*Math.max(1,H_/W),4,3000),look_(eye_,add(eye_,L.d),Math.abs(L.d[2])>.96?[0,1,0]:[0,0,1]))}
 else{const a=view.az*D,e=clamp(view.el,-14,88)*D,t=Math.tan(view.fov*D/2);eye_=add(view.at,mulS([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)],view.dist));VP=mul(persp_(t*W/H_,t,Math.max(20,view.dist/40),view.dist*4+8000),look_(eye_,view.at,[0,0,1]))}
 VPnow=VP
 const mid=[0,-420,300],MM=mul(ortho_(1250,1250,10,5000),look_(add(mid,mulS(ROOMLIGHT,2500)),mid,[0,0,1])),tl=Math.tan(BEAM[1]*D),TM=mul(persp_(tl,tl,14,1700),look_(L.p,add(L.p,L.d),Math.abs(L.d[2])>.95?[0,1,0]:[0,0,1]))
 gl.disable(gl.BLEND);gl.enable(gl.DEPTH_TEST);gl.useProgram(pDepth.p);gl.enable(gl.POLYGON_OFFSET_FILL)
 const shadow=(k,M)=>{const m=maps[k];gl.bindFramebuffer(gl.FRAMEBUFFER,m.f);gl.viewport(0,0,m.w,m.h);gl.clear(gl.DEPTH_BUFFER_BIT);gl.uniformMatrix4fv(pDepth.u('vp'),false,M);passN(pDepth,k)}
 gl.polygonOffset(1.5,3);shadow('room',MM);gl.polygonOffset(1,2);shadow('torch',TM)
 gl.disable(gl.POLYGON_OFFSET_FILL);gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.viewport(0,0,canvas.width,canvas.height);gl.clearColor(.16,.165,.175,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 gl.useProgram(pMain.p);const u=pMain.u;gl.uniformMatrix4fv(u('vp'),false,VP);gl.uniformMatrix4fv(u('roomM'),false,MM);gl.uniformMatrix4fv(u('lampM'),false,TM);gl.uniform3fv(u('eyepos'),eye_);gl.uniform3fv(u('room'),ROOMLIGHT);gl.uniform3fv(u('lampP'),L.p);gl.uniform3fv(u('lampD'),L.d);gl.uniform1f(u('cd'),CD*torch.on);gl.uniform1f(u('day'),1)
 ;[['roomS','room'],['lampS','torch']].forEach(([n,k],i)=>{gl.activeTexture(gl.TEXTURE0+i);gl.bindTexture(gl.TEXTURE_2D,maps[k].t);gl.uniform1i(u(n),i)});passN(pMain,'',eye_);gl.activeTexture(gl.TEXTURE0);gl.bindVertexArray(null)
}
const projectN=p=>{const m=VPnow,x=m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12],y=m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13],w=m[3]*p[0]+m[7]*p[1]+m[11]*p[2]+m[15],W=stage.clientWidth,h=stage.clientHeight;return w>1?[W/2+x/w*W/2,h/2-y/w*h/2,w]:null}

// ---- shapes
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
const art={hands:[[],[]],job:[]},LEVELS=4
function handShape(u){const B=handBones(u),f=p=>{let d=1e9;for(let k=0;k<B.length;k++)d=smin(d,boneD(p,B[k]),k%4===0?12:k>15?9:2.5);return smin(d,boneD(p,[[-40,0,0],[14,0,0],25,24]),20)};return skin(f,[-40,-62,-118],[222,78,34],4.5)}
const glassy={shine:.5}
function room(){
 const W='#e8e6df',out=e=>e[1]<-DEEP-20
 // the cabinet: floor, back, sides that open up to a camera beside it, worktop
 putN(box([-HALF,-DEEP,-18],[HALF,0,0]),{color:'#cfc3ac',grain:[.004,.05,.05],shine:.05,inside:true});putN(box([-HALF,0,0],[HALF,14,HIGH]),{color:'#d9d2c2',shine:0,inside:true})
 for(const s of [-1,1])putN(box([Math.min(s*HALF,s*(HALF+18)),-DEEP,-18],[Math.max(s*HALF,s*(HALF+18)),14,HIGH]),{color:'#ddd6c6',shine:.02,hide:e=>e[0]*s>HALF-10})
 putN(merge([box([-HALF-520,-DEEP-30,HIGH+4],[HALF+520,14,HIGH+42])]),{color:'#7b5a3c',grain:[.003,.04,.05],shine:.2,hide:e=>e[2]>HIGH});putN(box([-HALF-520,-DEEP-30,HIGH+4],[HALF+520,14,HIGH+42]),{shell:true})
 // the cabinets either side, their doors, the plinth, the kitchen floor
 for(const s of [-1,1]){const a=Math.min(s*(HALF+18),s*(HALF+520)),b=Math.max(s*(HALF+18),s*(HALF+520));putN(box([a,-DEEP,-18],[b,14,HIGH]),{color:'#cfd6cf',shine:.04,hide:e=>!out(e)||Math.abs(e[0])>HALF+500});putN(roundBox([a+4,-DEEP-20,-14],[b-4,-DEEP,HIGH-4],4,2),{color:W,shine:.08,hide:e=>e[0]*s>HALF+500});putN(cylinder([s*(HALF+70),-DEEP-42,HIGH-150],[s*(HALF+70),-DEEP-42,HIGH-30],5,10),{color:'#a7aba9',shine:.6})
  // the open door of this cabinet
  const m=mul(move(s*(HALF+8),-DEEP-30,0),turnZ(s>0?-12:-168));putN(roundBox([0,s>0?-20:0,-14],[HALF-4,s>0?0:20,HIGH-4],4,2),{color:W,shine:.08,model:m,hide:e=>e[0]*s>300})}
 putN(box([-1100,-DEEP+50,-118],[1100,-DEEP+66,-18]),{color:'#4b4b48',shine:.02})
 const t1=[],t2=[];for(let i=-4;i<4;i++)for(let j=0;j<5;j++)(i+j&1?t1:t2).push(box([i*300+2,-DEEP+50-(j+1)*300,-130],[(i+1)*300-2,-DEEP+46-j*300,-118]));putN(merge(t1),{color:'#b8b2a5',shine:.12,cast:false});putN(merge(t2),{color:'#a9a294',shine:.12,cast:false});putN(box([-1300,-2200,-134],[1300,-500,-121]),{color:'#7d776c',cast:false,shine:0})
 putN(roundBox([-1,-1,-118],[1,1,-117],1),{color:'#000000',visible:false})
}
/** Everything that is different in every job. */
function dress(){
 for(const o of art.job){const i=mine.indexOf(o);if(i>=0)mine.splice(i,1);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b]);gl.deleteVertexArray(o.mesh.vao)}art.job=[]
 const add_=(g,o)=>{const q=putN(g,o);art.job.push(q);return q},PIPE={color:'#e9ebe8',shine:.25},STEEL={color:'#a9b0b3',shine:.7},[tx,ty]=lot.T,[lo,hi]=lot.sink
 add_(merge([roundBox(lo,[hi[0],hi[1],hi[2]+2],46,5),cylinder([tx,ty,474],[tx,ty,491],38,24)]),{...STEEL,color:'#8f979a',shine:.45,hide:e=>e[2]>HIGH+300})
 add_(merge([cylinder([tx,ty,lot.zA+4],[tx,ty,478],20,20),lathe_([tx,ty,468],[[20,-14],[31,-12],[31,6],[20,8]],10)]),PIPE)
 art.end=add_(ring([tx,ty,lot.zA+4],18,2.4,[0,0,1],22),{color:'#30353a'})
 add_(merge([cylinder([lot.e[0],-84,lot.zB],[lot.e[0],4,lot.zB],21,20),cylinder([lot.e[0],-7,lot.zB],[lot.e[0],0,lot.zB],38,24)]),PIPE)
 const nutG=(c,ax)=>{const N=9,g=lathe([[20,-11],[27.5,-11],[27.5,11],[20,11]],N),m=ax==='z'?move(...c):mul(move(...c),turnX(90));const h=P3.facet({p:g.p,i:g.i});return P3.moved(h,m)}
 art.trap=add_(tube(lot.U,20,16),PIPE);art.nutB=add_(nutG(lot.nutB,'y'),{color:'#f6f6f2',shine:.25});art.nutA=add_(nutG(lot.nutA,'z'),{color:'#f6f6f2',shine:.25});art.newA=add_(nutG(lot.nutA,'z'),{color:'#d0a54c',shine:.5})
 for(const h of lot.hoses)add_(tube(h,7,10),{color:'#b7bcbe',shine:.6,grain:[.5,.5,.5]})
 add_(merge(lot.valves.flatMap(v=>[cylinder([v[0],0,v[2]],[v[0],-34,v[2]],11,14),cylinder([v[0],-26,v[2]-6],[v[0],-26,v[2]+28],10,14),cylinder([v[0],-3,v[2]],[v[0],0,v[2]],24,20)])),STEEL)
 add_(merge(lot.valves.map(v=>P3.moved(cushion([0,0,0],[20,8,11],.7,1,10),move(v[0],-44,v[2])))),{color:'#c8402f',shine:.2})
 if(lot.drain)add_(tube(lot.drain,13,12),{color:'#8c9296',shine:.1,grain:[.6,.6,.6]})
 const b=lot.bowl;add_(P3.moved(lathe([[0,3],[b.r-20,3],[b.r-3,b.h-4],[b.r+5,b.h],[b.r+3,b.h-5],[b.r-1,b.h-7],[b.r-16,0],[0,0]],40),move(...b.c,0)),{color:'#4f86a8',shine:.25})
 add_(cylinder([...b.c,10],[...b.c,13],b.r-17,36),{color:'#5b6a68',shine:.9,cast:false})
 for(const o of lot.things){
  const m=mul(move(...o.c,0),turnZ(o.a)),P=(g,c,s=.25)=>add_(g,{color:c,shine:s,model:m}),r=o.r,h=o.h
  if(o.kind==='spray'){P(lathe([[0,0],[r,0],[r,h*.5],[r*.8,h*.62],[13,h*.74],[13,h*.8]]),['#4aa38a','#3f7fbf','#c9b13c'][o.tone],.4);P(merge([roundBox([-34,-13,h*.8],[26,13,h*.95],7,3),roundBox([-46,-6,h*.86],[-30,6,h*.94],3,2),tube([[-22,0,h*.82],[-30,0,h*.72],[-24,0,h*.62]],4.5,8)]),'#f2f2ee');P(lathe([[r+.5,h*.12],[r+.5,h*.42]]),'#f4efe2',.05)}
  else if(o.kind==='bleach'||o.kind==='soap'){P(lathe([[0,0],[r-3,0],[r,4],[r,h*.66],[r*.62,h*.82],[15,h*.86],[15,h*.88]]),o.kind==='soap'?['#7bbf55','#e08a3c','#d45f86'][o.tone]:'#e9edf0',.35);P(cylinder([0,0,h*.87],[0,0,h],17,18),o.kind==='soap'?'#f4f4f0':'#2f63a8');P(lathe([[r+.5,h*.15],[r+.5,h*.55]]),o.kind==='soap'?'#fbf7ea':'#2f63a8',.05)}
  else if(o.kind==='tin'){P(lathe([[0,0],[r,0],[r,h],[r-3,h],[r-3,h-3],[0,h-3]]),['#b9503c','#4c6f94','#c9a13f'][o.tone],.4);P(ring([0,0,h],r-1,1.8),'#c9ced0',.6)}
  else if(o.kind==='tabs'){P(roundBox([-r*.72,-r*.62,0],[r*.72,r*.62,h],3,2),['#d98a2b','#6b5aa8','#2f8f8a'][o.tone],.1);P(box([-r*.73,-r*.4,h*.3],[r*.73,r*.4,h*.7]),'#f7f3e6',0)}
  else{P(lathe([[18,0],[r,0],[r,h],[18,h],[18,0]]),'#f4f2ec',0)}
 }
 art.skin=P3.lin(H.skin);art.shirt=P3.lin(H.shirt)
}
const lathe_=(c,prof,N)=>P3.moved(lathe(prof,N),move(...c))
function movables(){
 for(let l=0;l<LEVELS;l++){const g=handShape(l/(LEVELS-1));for(const h of [0,1])art.hands[h].push(putN(g,{color:'#c98f6b',shine:.05}))}
 const fore=lathe([[0,-8],[24,-4],[25.5,10],[28,60],[37,140],[43,200],[43,250],[0,258]],24),up_=lathe([[0,-34],[44,-32],[52,-20],[54,20],[52,120],[60,250],[54,282],[34,304],[0,312]],24);art.fore=[0,1].map(()=>putN(fore,{color:'#c98f6b',shine:.03}));art.up=[0,1].map(()=>putN(up_,{color:'#4d6f8f',shine:0,grain:[.1,.1,.1]}));art.cuff=[0,1].map(()=>putN(P3.ring([0,0,-26],47,7,[0,0,1],24),{color:'#4d6f8f',shine:0}))
 art.torch=[putN(P3.moved(lathe([[0,TORCHX[0]-6],[7.6,TORCHX[0]-6],[8,TORCHX[0]],[8,84],[10.5,92],[10.5,TORCHX[1]],[8.6,TORCHX[1]],[8.6,TORCHX[1]-3],[0,TORCHX[1]-3]],20),mul(move(0,0,5),lift(-90))),{color:'#262a2e',shine:.5,torch:true}),putN(cylinder([TORCHX[1]-3,0,5],[TORCHX[1]-1.4,0,5],8.4,18),{color:'#fff4d8',emit:3,cast:false,shine:0,torch:true})]
 const m=torch.rest,g=at(m,[49,0,-5]),h=at(m,[57,0,-5]);art.mast=putN(merge([roundBox([40,36,56],[58,52,66],3,2),tube([[50,45,62],[56,47,84],[74,54,104],[96,62,112],add(g,[0,0,-9])],3.6,10),P3.ring(at(m,[47,0,5]),10,2.2,[m[0],m[1],m[2]],20)]),{color:'#2b2f33',shine:.3})
 art.nut=putN(P3.facet({p:lathe([[14,-9],[25,-9],[25,9],[14,9],[14,-9]],9).p,i:lathe([[14,-9],[25,-9],[25,9],[14,9],[14,-9]],9).i}),{color:'#d0a54c',shine:.5})
}
const along_=(a,b)=>{const z=norm(sub(b,a)),x=norm(cross(Math.abs(z[2])<.9?[0,0,1]:[1,0,0],z)),y=cross(z,x);return [...x,0,...y,0,...z,0,...a,1]}
function show(){
 if(art.seed!==st.seed){art.seed=st.seed;dress()}
 const B=P3.robotBase();art.mast.model=B;const tm=torch.at==='claw'?mul(B,frames(0,sim.q[0])[2]):mul(B,torch.rest);for(const o of art.torch)o.model=tm
 for(const h of [0,1]){
  const l=Math.round(H.arms[h].u*(LEVELS-1)),{W,E,S}=H.limb[h];art.hands[h].forEach((o,k)=>{o.visible=k===l;o.model=H.M[h];o.rgb=art.skin});art.fore[h].model=along_(W,E);art.fore[h].rgb=art.skin;art.up[h].model=along_(E,S);art.up[h].rgb=art.shirt;art.cuff[h].model=along_(E,S);art.cuff[h].rgb=art.shirt.map(v=>v*1.2)
 }
 const T=move(...H.trap.m),gone=H.trap.on<=0;for(const o of [art.trap,art.nutB]){o.visible=!gone;o.model=T}
 const late=H.step>=3;art.nutA.visible=!late&&!gone;art.nutA.model=H.trap.m[1]===0?P3.ONE:T;art.newA.visible=late&&!(nut.show&&H.step===3);art.newA.model=H.step===3&&H.mode==='work'?move(0,0,-3+3*(1-H.left/JOB[3].t)):P3.ONE
 art.nut.visible=nut.show;if(nut.show)art.nut.model=nutM()
}
// ---- the page
const mean=s=>st.work?Math.round(s/st.work/10)*10+' lux':'-'
const times_=n=>n+(n===1?' time':' times')
const VIEWS={'Into the cabinet':()=>({az:-90-lot.view*56,el:10,dist:1600,at:[-lot.view*30,-330,235]}),'The work':()=>({...nearLamp(),dist:700,at:[st.centre[0],st.centre[1],st.centre[2]-30]}),'From the side':()=>({az:lot.home[0]>lot.bowl.c[0]?-12:-168,el:13,dist:1900,at:[0,-330,230]}),'What the lamp sees':()=>({}),'From above':()=>({az:-90,el:80,dist:2300,at:[0,-330,100]})}
/** Beside the lamp's own line of sight, where the hands are least in the way. */
const nearLamp=()=>{const p=torch.at==='claw'?lampNow().p:[lot.home[0],lot.home[1],150],c=st.centre,a=Math.atan2(p[1]-c[1],p[0]-c[0])/D;return {az:a+(Math.sin((a+90)*D)>0?-16:16),el:-9}}
const cam={follow:false,lamp:false,name:'',shown:0,rays:false}
function setView(n){Object.assign(view,VIEWS[n]());cam.lamp=n==='What the lamp sees';cam.name=n;cam.follow=false;if(!cam.lamp&&stage.clientWidth<560)view.dist*=1.18;marks()}
function marks(){
 const s=(q,v)=>$(q).setAttribute('aria-pressed',v);$('#pause').textContent=app.paused?'Play':'Pause';s('#follow',cam.follow);s('#labels',scene.showLabels);s('#rays',cam.rays);$('#go').textContent=st.busy?'Working':H.step>=0&&!H.over?'Go on holding the light':'Hold the light';$('#go').disabled=st.busy&&!app.paused
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish));document.querySelectorAll('#views button').forEach(b=>b.setAttribute('aria-pressed',b.textContent===cam.name))
}
function steps(){if(live)$('#steps').innerHTML=JOB.map((j,k)=>'<li class="'+(k<st.stage?'done':k===st.stage&&!H.over?'now':'')+'">'+j.name+'</li>').join('')}
function start(){if(st.busy)return;app.paused=false;if(H.over)deal();P3.run(job);if(live)marks()}
function stop(){if(st.busy&&st.what!=='Stopping')P3.run(halt)}
function moveHands(){if(H.mode==='work'&&H.mv>=1&&st.busy){chooseGrip();return true}return false}
function dropNow(){if(H.mode==='work'&&H.mv>=1&&st.busy&&nut.at==='hand'){if(H.step===3)nut.dropAt=-1;drop();return true}return false}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView);P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam.follow=!cam.follow;cam.lamp=false;if(cam.follow)view.dist=Math.min(view.dist,1300);marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#rays').onclick=()=>{cam.rays=!cam.rays;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=start;$('#stop').onclick=()=>{stop();marks()};$('#another').onclick=()=>{deal();setView(cam.lamp?'Into the cabinet':cam.name)};$('#hands').onclick=moveHands;$('#drop').onclick=dropNow
 const L=(p,text,dx,dy)=>({p:()=>null,q:p,text,dx,dy});scene.labels=[];cam.labels=[L(()=>lampNow().p,'Torch',30,-46),L(()=>lot.nutA,'Nut under the sink',46,-50),L(()=>H.trap.on>0?lot.nutB:null,'Nut at the wall',50,40),L(()=>[...lot.bowl.c,lot.bowl.h],'Bowl for the last drops',70,40),L(()=>{const b=bodyPose();return [b[0],b[1],80]},'Nanobot',-150,-30),L(()=>lot.lying.p,'Where a torch left lying would be',60,90)]
}
app.frame=dt=>{
 const e=1-Math.exp(-dt/.45);if(cam.follow){const b=bodyPose(),to=[b[0]*.6+st.centre[0]*.4,b[1]*.6+st.centre[1]*.4,190];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}else if(cam.name==='The work'){view.at=view.at.map((x,k)=>x+(st.centre[k]-(k===2?30:0)-x)*e);if(view.el<0&&torch.at==='claw')view.az+=wrap(nearLamp().az-view.az)*e*.6}
 if(performance.now()-cam.shown>150){cam.shown=performance.now();$('#hands').disabled=$('#drop').disabled=!(H.mode==='work'&&st.busy);P3.stats([['Light on the work',st.q.n?Math.round(st.q.L/10)*10+' lux':'under your hand'],['Work lit well enough',pct(st.lit)+' of the time'],['Same, torch left lying',pct(st.lie)],['Average light, and torch left lying',mean(st.sum)+', '+mean(st.lieSum)],['Lamp to nearest hand',torch.at==='claw'&&st.gapNow<900?Math.max(0,Math.round(st.gapNow/5)*.5).toFixed(1)+' cm':'-'],['Lamp moved',times_(st.moves)],['Walked',times_(st.walks)],['Time',mmss(st.time)],['Doing',st.what]])}
}
app.overlay=fg=>{
 show();render();const W=stage.clientWidth,h=stage.clientHeight;fg.textBaseline='middle'
 if(cam.rays&&st.rays){const o=st.lampP&&!cam.lamp?projectN(lampNow().p):null;for(const [p,E] of st.rays){const s=projectN(p);if(!s)continue;const ok=E>=SEE;if(o){fg.strokeStyle=ok?'#94edbd':E>5?'#ffd257':'#ff7a52';fg.globalAlpha=ok?.75:.5;fg.lineWidth=1.2;fg.setLineDash(ok?[]:[4,5]);fg.beginPath();fg.moveTo(o[0],o[1]);fg.lineTo(s[0],s[1]);fg.stroke()}fg.globalAlpha=1;fg.setLineDash([]);fg.fillStyle=ok?'#94edbd':E>5?'#ffd257':'#ff7a52';fg.strokeStyle='#10261c';fg.beginPath();fg.arc(s[0],s[1],3.4,0,7);fg.fill();fg.stroke()}}
 if(scene.showLabels){fg.font='600 13px system-ui';for(const l of cam.labels){const p=l.q(),s=p&&projectN(p);if(!s)continue;const w=fg.measureText(l.text).width,x=clamp(s[0]+l.dx,6,W-w-14),y=clamp(s[1]+l.dy,14,h-14);fg.strokeStyle='#eef5f2';fg.lineWidth=1.5;fg.beginPath();fg.moveTo(s[0],s[1]);fg.lineTo(x+w/2+4,y);fg.stroke();fg.fillStyle='#eef5f2';fg.beginPath();fg.arc(s[0],s[1],3.5,0,7);fg.fill();fg.fillStyle='#ffffffe8';fg.fillRect(x-4,y-11,w+16,22);fg.fillStyle='#10261c';fg.fillText(l.text,x+4,y+1)}}
 const t=st.talk;if(t&&t.until>st.time){const b=bodyPose(),p=projectN(t.by==='you'?H.limb[H.main>0?1:0].E:[b[0],b[1],215])||[W/2,60];fg.font='600 14px system-ui';const lines=[''],max=Math.min(230,W-40);for(const w of t.text.split(' ')){const l=lines[lines.length-1];if(l&&fg.measureText(l+' '+w).width>max)lines.push(w);else lines[lines.length-1]=l?l+' '+w:w}
  const w=Math.max(...lines.map(l=>fg.measureText(l).width))+22,H2=lines.length*19+13,x=clamp(p[0]-w/2,6,W-w-6),y=clamp(p[1]-H2-26,8,h-H2-20);fg.fillStyle=t.by==='you'?'#ffffff':'#94edbd';fg.beginPath();fg.roundRect(x,y,w,H2,10);fg.fill();const q=clamp(p[0],x+16,x+w-16);fg.beginPath();fg.moveTo(q-7,y+H2-1);fg.lineTo(q,y+H2+12);fg.lineTo(q+7,y+H2-1);fg.fill();fg.fillStyle='#10261c';lines.forEach((l,k)=>fg.fillText(l,x+11,y+16+k*19))}
 if(cam.lamp){fg.font='600 14px system-ui';const s='The view from the lamp: what you cannot see from here is in shadow';fg.fillStyle='#0b100fd0';const w=Math.min(W-20,fg.measureText(s).width+20);fg.fillRect(10,10,w,28);fg.fillStyle='#eef5f2';fg.fillText(s,20,25,w-20)}
}
if(live){initLight();room();movables();bot.visible=false;scene.sky='#2a2b2e';scene.radius=10;Object.assign(view,{min:300,max:4200});page()}
const wants=typeof location!=='undefined'&&new URLSearchParams(location.search).get('seed')
deal(wants?+wants:undefined);if(live){app.speed=2;setView('Into the cabinet');steps();P3.start()}
return {_:{bestArm,baseAt,visible,walls_,shine,underArms,explore,thin,set blocks0(v){blocks0=v},capsGap},st,H,nut,lot,torch,deal,start,stop,moveHands,dropNow,setView,cam,lampNow,POSES,
 report:()=>({seed:st.seed,t:Math.round(st.time),step:H.step,mode:H.mode,what:st.what,lit:pct(st.lit),lie:pct(st.lie),lieL:mean(st.lieSum),lux:st.work?Math.round(st.sum/st.work):0,S:+st.soft.toFixed(2),walks:st.walks,moves:st.moves,nut:[nut.count,st.found,st.shown,nut.wait],gap:Math.round(st.gap),joints:st.joints,ended:st.ended})}
})()
if(typeof module!=='undefined'&&module)module.exports=TORCH
