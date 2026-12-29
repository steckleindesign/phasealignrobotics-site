'use strict'
// Dusting the baseboards: the room, the dust, the two dusters and the routine. Loaded after play3d.js.
// x east, y north, z up, mm. The room lies south-west of the inside corner. The robot keeps the wall on its left.
// Everything the robot does here goes through the same kinematics as the other pages: the gait places the feet, the claw's
// joints are solved from where the duster has to be, and every pose is checked against the design's limits and against the room.
const BASEBOARD=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,moved,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}})
const refresh=live?P3.refresh:()=>{}
let seed=11
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const I3=[[1,0,0],[0,1,0],[0,0,1]]
const rot=(M,v)=>[0,1,2].map(r=>M[r]*v[0]+M[4+r]*v[1]+M[8+r]*v[2])

// ---- the room
const T=16,BH=120,LEDGE=9                                  // baseboard: thickness, height, depth of the flat top ledge
const PROFILE=[[T,0],[T,96],[14,101],[10.5,116],[LEDGE,BH],[0,BH]]   // its cross-section: [distance from the wall, height]
const XE=2400,YS=1500,R3=650,WT=110                        // east wall, return wall (y=-YS), length of the return, wall thickness
const LANE=145,DET=240,COR=300                             // body centre to the board's face: wiping, stepped out, crossing the room
const PADX=75,PADMAX=148                                   // side pad: half its length, and how far its face sits from the body centre with nothing pressing on it
const FRONT=168,REAR=155                                   // how near the body centre may come to something ahead of it or behind it
const E=55,HEAD=12                                         // hand duster: its round head's centre is E past the tip of the claw; the head's radius
const FALL=.2                                              // share of the wiped dust shown falling to the floor (a guess)
// a run is one straight board. s: along it, d: out from its face into the room. start/end: how it meets the next board.
const mkRun=(i,name,o,a,L,start,end)=>{const t=[Math.round(Math.cos(a*D)),Math.round(Math.sin(a*D))];return {i,name,o,a,t,n:[t[1],-t[0]],L,start,end,cols:Math.ceil(L/10)}}
const runs=[mkRun(0,'long wall',[70,-T],0,XE-T-70,'flat','in'),mkRun(1,'desk wall',[XE-T,-T],-90,YS,'in','out'),mkRun(2,'short wall',[XE-T,-YS-T],0,R3+T,'out','flat')]
const wp=(r,s,d,z=0)=>[r.o[0]+r.t[0]*s+r.n[0]*d,r.o[1]+r.t[1]*s+r.n[1]*d,z]
const toRun=(r,p)=>{const x=p[0]-r.o[0],y=p[1]-r.o[1];return [x*r.t[0]+y*r.t[1],x*r.n[0]+y*r.n[1]]}
const lanePose=(r,s,d)=>{const p=wp(r,s,d);return [p[0],p[1],r.a]}
const mitre=(r,dd)=>[r.start==='flat'?0:r.start==='in'?dd-T:T-dd,r.end==='flat'?r.L:r.end==='in'?r.L+T-dd:r.L-T+dd]
const PIPE={s:1465,d:44,r:7.5}                             // radiator pipe, on the long wall
const DESK={s:[440,1340],legs:[[455,485],[1295,1325]],back:[25,55],front:[480,510],top:[705,735]}   // on the desk wall
const RUG=[880,-1680,XE-T-300,-T-215]
const solids=[]
function solid(name,lo,hi,kind='thing'){const a=lo.map((v,k)=>Math.min(v,hi[k])),b=lo.map((v,k)=>Math.max(v,hi[k])),s={name,kind,lo:a,hi:b,c:a.map((v,k)=>(v+b[k])/2),e:a.map((v,k)=>(b[k]-v)/2),u:I3};solids.push(s);return s}
const rbox=(r,s,d,z)=>{const a=wp(r,s[0],d[0]),b=wp(r,s[1],d[1]);return [[Math.min(a[0],b[0]),Math.min(a[1],b[1]),z[0]],[Math.max(a[0],b[0]),Math.max(a[1],b[1]),z[1]]]}
/** The board as it is drawn: the same outline as PROFILE with a bead and a hollow cut into it. */
const FACE=[[T,0],[T,83],[14.6,85],[14.6,87],[T,89],[T,95.5],[15.2,98],[14,101],[12.4,105.5],[11.3,111],[10.4,115.5],[LEDGE+.4,118],[LEDGE,BH],[0,BH]]
function extrude(r){
 const P=[],I=[]
 FACE.forEach(([dd,z])=>{const [a,b]=mitre(r,dd);P.push(...wp(r,a,dd-T,z),...wp(r,b,dd-T,z))})
 for(let k=0;k<FACE.length-1;k++){const q=2*k;I.push(q,q+1,q+2,q+1,q+3,q+2)}
 for(const e of [0,1])if(r[e?'end':'start']==='flat'){const o=P.length/3;P.push(...wp(r,e?r.L:0,-T,0));FACE.forEach(([dd,z])=>P.push(...wp(r,e?r.L:0,dd-T,z)));for(let k=1;k<FACE.length;k++)I.push(o,o+k,o+k+1)}
 return {p:P,i:I}
}
/** What the robot has to keep clear of. Looks are made in furnish(). */
function room(){
 const wall=(lo,hi)=>solid('wall',lo,hi,'wall')
 wall([0,0,0],[XE+WT,WT,2400]);wall([-870,0,2040],[0,WT,2400]);wall([-870,0,0],[-800,WT,2040]);wall([XE,-YS,0],[XE+WT,0,2400]);wall([XE,-YS,0],[XE+R3+70,-YS+WT,2400])
 for(const [lo,hi] of [[[0,-20,0],[70,0,2110]],[[-870,-20,0],[-800,0,2110]],[[-800,-20,2040],[0,0,2110]],[[XE+R3,-YS-20,0],[XE+R3+70,-YS,2110]],[[-10,0,0],[0,WT,2040]],[[-800,0,0],[-790,WT,2040]],[[-800,0,2030],[0,WT,2040]],[[XE+R3+70,-YS,0],[XE+R3+78,-YS+WT,2400]]])solid('door casing',lo,hi,'wall')
 for(const r of runs)solid('baseboard',...rbox(r,mitre(r,0),[-T,0],[0,BH]),'wall')
 const px=runs[0].o[0]+PIPE.s,py=-T-PIPE.d
 solid('radiator',[575,-114,260],[1500,-40,700]);solid('radiator pipe',[px-PIPE.r,py-PIPE.r,0],[px+PIPE.r,py+PIPE.r,286]);solid('radiator valve',[1498,py-12,280],[px+12,py+12,332])
 const R=runs[1],dk=(s,d,z)=>solid('desk',...rbox(R,s,d,z))
 for(const s of DESK.legs)for(const d of [DESK.back,DESK.front])dk(s,d,[0,DESK.top[0]])
 dk([DESK.legs[0][1],DESK.legs[1][0]],[32,46],[640,DESK.top[0]]);dk([DESK.legs[0][1],DESK.legs[1][0]],[489,503],[640,DESK.top[0]])
 for(const s of DESK.legs)dk([s[0]+8,s[1]-8],[DESK.back[1],DESK.front[0]],[640,DESK.top[0]])
 dk(DESK.s,[15,525],DESK.top)
 scene.centre=[1350,-800,200];scene.radius=2500
 if(live)furnish()
}
/** The dining room of an old house. */
function furnish(){
 const Q=DECOR,K=DECOR_STUDY,M=Q.M,low=e=>e[2]<1500,WALL='#8fa39a',PANEL='#ece6d8',OAK='#a87a4e',NUT='#7d5335'
 scene.sky='#e6e0d3';scene.sun=P3.norm([-.5,-.62,.86])
 K.herringbone({x0:-870,y0:-3700,x1:4300,y1:1250,color:OAK})
 // walls: north with a doorway at its west end, east, and the return that makes the outside corner and ends at a second door
 const N={from:[XE,0],to:[-870,0]},E_={from:[XE,-YS+1],to:[XE,0]},S_={from:[4300,-YS],to:[XE,-YS]},w={color:WALL,h:2400,t:WT,skirt:false,paper:'stripe',panel:0}
 Q.wall({...N,...w,openings:[{a:XE,b:XE+800,z0:0,z1:2040}]});Q.wall({...E_,...w});Q.wall({...S_,...w})
 Q.wall({from:[4300,-3700],to:[4300,-YS],h:2400,color:WALL});K.wainscot({...N,color:PANEL,runs:[[0,XE-70]]});K.wainscot({...E_,color:PANEL});K.wainscot({...S_,color:PANEL,runs:[[4300-XE-R3,4300-XE]],pw:560})
 K.casing({at:[0,0,0],x0:-800,x1:0,hide:e=>e[1]>0});Q.door({at:[3542,-YS,0],color:'#5f7a72'})
 put(merge(runs.map(extrude)),{color:'#f6f3ea',mat:'gloss',rough:.4})
 // the hall behind the doorway
 const north=e=>e[1]>1240
 Q.wall({from:[1500,1250],to:[-1700,1250],h:2400,color:'#d9b994'});Q.cabinet({at:[-420,1080,0],w:760,d:300,h:800,color:NUT,mat:'walnut',rows:[['d','d']],legs:480,hide:north});Q.plant({at:[-640,1080,800],h:420,r:70,kind:'trailing',color:'#e9e3d4',potMat:'ceramic',hide:north});Q.tableLamp({at:[-250,1080,800],h:400,on:true,color:'#b5654a',hide:north});Q.picture({at:[-430,1250,1640],w:420,h:540,art:'hills',hide:north});Q.rug({x0:-760,y0:180,x1:-60,y1:900,style:'stripes',c:['#d8cbb0','#8f4a3a','#54706c','#c79a4a']})
 // window over the radiator, the old radiator itself with its valve pipe coming up through the floor in front of the board
 const px=runs[0].o[0]+PIPE.s,py=-T-PIPE.d,iron='#5f5d57',nh=e=>e[1]>0
 K.curtained({at:[1050,0,985],w:940,h:1010,view:'street',curtains:'#e9dfc8',drop:-70,closed:.12,rod:'#6b4a31',hide:nh})
 K.columnRadiator({at:[1050,0,0],w:900,z0:260,z1:700,y0:-110,y1:-40,color:iron})
 put(merge([cylinder([px,py,0],[px,py,292],PIPE.r,16),cylinder([575,py,292],[575,0,292],PIPE.r,14),cylinder([1498,py,286],[px+4,py,286],PIPE.r,14)]),{color:'#d08a5c',mat:'gloss',rough:.3})
 put(merge([cylinder([1496,py,286],[1508,py,286],11,6),cylinder([px,py,277],[px,py,299],11,6),cylinder([575,py,286],[600,py,286],9,14)]),{...M.brass});put(Q.lathe(px,py,[[0,298],[8,298],[8,304],[11.8,308],[11,318],[11.8,330],[7,332],[0,332]],20),{color:'#efe9da',mat:'porcelain'});put(Q.lathe(px,py,[[0,0],[17,0],[16,3],[9,5],[0,5]],24),{...M.brass})
 // the writing table on the east wall, a little off the board as furniture does
 const R=runs[1],top=[],apX=[],apY=[],legs_=[],cap=[],bb=(s,d,z,r=2)=>roundBox(...rbox(R,s,d,z),r,1)
 for(const s of DESK.legs)for(const d of [DESK.back,DESK.front]){legs_.push(bb(s,d,[34,DESK.top[0]],3));cap.push(bb(s,d,[0,34],3))}
 apY.push(bb([DESK.legs[0][1],DESK.legs[1][0]],[32,46],[640,DESK.top[0]]),bb([DESK.legs[0][1],DESK.legs[1][0]],[489,503],[640,DESK.top[0]]));for(const s of DESK.legs)apX.push(bb([s[0]+8,s[1]-8],[DESK.back[1],DESK.front[0]],[640,DESK.top[0]]))
 const dr=[],kn=[];for(let k=0;k<3;k++){const a=DESK.legs[0][1]+12+k*266,p=wp(R,a+127,510,672);dr.push(bb([a,a+254],[502,508],[649,697]));kn.push(moved(Q.lathe(0,0,[[0,0],[7,0],[5,6],[10,10],[9,14],[0,15]],16),mul(move(p[0]+2,p[1],p[2]),Q.turnY(-90))))}
 put(merge(legs_),{...Q.wood(NUT,Q.Z,'walnut')});put(merge(apY),{...Q.wood(NUT,Q.Y,'walnut')});put(merge(apX),{...Q.wood(NUT,Q.X,'walnut')});put(merge(dr),{...Q.wood(Q.shade(NUT,.07),Q.Y,'walnut')});put(merge([...cap,...kn]),{...M.brass})
 put(roundBox(...rbox(R,DESK.s,[15,525],DESK.top),7,2),{...Q.wood(Q.shade(NUT,.05),Q.Y,'walnut')})
 {const b=rbox(R,[DESK.s[0]+330,DESK.s[1]-250],[250,500],[DESK.top[1],DESK.top[1]+1.2]);put(roundBox(...b,1,1),{color:'#46594f',mat:'leather'})}
 const H=DESK.top[1],lamp=wp(R,560,130,H),sock=wp(R,700,-T,300),d_=(s,d,z=0)=>wp(R,s,d,H+z)
 Q.tableLamp({at:lamp,h:440,on:true,color:'#c9a25a',mat:'brass'});scene.lamps.push({p:[lamp[0]-60,lamp[1],H+330],color:'#ffd49a',power:.75,reach:1500})
 Q.bookStack({at:d_(1190,130),turn:82,n:4});Q.flowers({at:d_(1020,120),h:330,color:'#e6ded0',c:['#e9b5a0','#f3efe2','#c9785a']});Q.mug({at:d_(1010,330),r:36,h:80,color:'#5f8088',drink:'#4a2f1f',turn:40})
 put(merge([0,1,2].map(k=>moved(box([-74,-105,k*.7],[74,105,k*.7+.6]),mul(move(...d_(870,350,1.3)),turnZ(84+k*7))))),{...M.paper});put(moved(merge([cylinder([0,-66,4],[0,58,4],4,12),cylinder([0,58,4],[0,72,4],2,8)]),mul(move(...d_(985,400,1)),turnZ(60))),{...M.black})
 Q.picture({at:[XE,-860,1560],turn:-90,w:600,h:720,art:'abstract',colors:['#c9785a','#d9b872','#6f8f8a','#32455a'],seed:4,hide:e=>e[0]>XE});for(const [y,a,h] of [[-380,'leaf',420],[-1330,'fruit',420]])Q.picture({at:[XE,y,1560],turn:-90,w:310,h,art:a,frame:'brass',hide:e=>e[0]>XE})
 Q.socket({at:sock,turn:-90,hide:e=>e[0]>XE});K.plug({at:[sock[0],sock[1],322],turn:-90,path:[[-20,-26,-86],[60,-20,-50],[118,-14,120],[130,-12,H-316],[120,-60,H-319]].map(p=>[p[0]*(lamp[1]-sock[1]<0?1:-1),p[1],p[2]])})
 Q.socket({at:[271,0,300],hide:nh});Q.socket({at:[150,0,1150],kind:'switch',hide:nh});Q.picture({at:[2010,0,1560],w:400,h:520,art:'hills',frame:'brass',hide:nh});Q.picture({at:[310,0,1560],w:300,h:400,art:'leaf',hide:nh});Q.clock({at:[2725,-YS,1640],r:170,color:'#6b4a31'})
 // the rug (flat: the robot walks over it) and the dining table on its free half. The table is left out when the camera looks from low down
 Q.rug({x0:RUG[0],y0:RUG[1],x1:RUG[2],y1:RUG[3],t:6.4,style:'persian',c:['#d8c6a4','#8f3d33','#2f4658','#d9b872'],fringe:false})
 const tx=1210,ty=-1290,z=7;K.roundTable({at:[tx,ty,z],r:400,h:733,color:NUT,hide:low});for(const [a,e] of [[-90,40],[178,30],[-140+180+45,0]].slice(0,2)){const c=Math.cos(a*D),q=Math.sin(a*D);Q.chair({at:[tx+c*(330+e),ty+q*(330+e),z],turn:a-90+180+180,color:NUT,mat:'walnut',pad:'#b0563c',hide:low})}
 Q.bowl({at:[tx,ty,740],r:120,h:64,color:'#e6ded0',hide:low});K.setting({at:[tx,ty-265,740],hide:low});K.setting({at:[tx-265,ty,740],turn:-90,hide:low});K.candlestick({at:[tx+170,ty+150,740],hide:low});K.candlestick({at:[tx+235,ty+95,740],h:190,hide:low})
 K.floorVent({at:[420,-1900,0],w:340,d:110});Q.sunbeam({at:[1350,-800],u:-250,z:620,w:1500,h:1500,far:2300,k:.55})
 Q.plant({at:[3960,-1760,0],h:1500,kind:'fig',r:150,color:'#e8e2d5',potMat:'ceramic'})
}
bot.ground=(x,y)=>x>RUG[0]&&x<RUG[2]&&y>RUG[1]&&y<RUG[3]?7:0

// ---- dust: an amount for every 10 mm of board and for five bands of its height. Band 0 is the top ledge.
const BANDS=[[BH,BH],[90,BH],[60,90],[30,60],[0,30]],WEIGHT=[1,.6,.25,.25,.35]
const dust=runs.map(r=>new Float32Array(r.cols*5)),fallen=runs.map(r=>new Float32Array(r.cols)),tally={start:1,now:1},films=[]
const pad={load:0,y:PADMAX,touch:false,parts:[]},wand={load:0,held:false,parts:[],trail:[]}
let dirty=true
function addDust(){
 let sum=0
 for(const r of runs)for(let c=0;c<r.cols;c++){for(let k=0;k<5;k++)sum+=dust[r.i][c*5+k]=WEIGHT[k]*(.65+.35*rnd());fallen[r.i][c]=rnd()<.3?.1:0}
 for(let c=0;c<7;c++){fallen[0][runs[0].cols-1-c]=fallen[1][c]=.9-c*.1;fallen[0][c]=.4}        // more collects in the corners
 tally.start=tally.now=sum;pad.load=wand.load=0;dirty=true
}
function wipe(ri,c,k,tool){
 const n=c*5+k,a=dust[ri][n];if(!(a>0))return
 dust[ri][n]=0;tally.now-=a;fallen[ri][c]=Math.min(1,fallen[ri][c]+a*FALL*.6);tool.load+=a*(1-FALL);dirty=true
}
const share=()=>1-tally.now/tally.start,percent=()=>{const p=share()*100;return (p>99.95?'100':p>=99?p.toFixed(1):Math.round(p))+' %'}
const colDone=(ri,c)=>{for(let k=0;k<5;k++)if(dust[ri][c*5+k]>0)return false;return true}
const doneLength=()=>runs.reduce((s,r)=>{for(let c=0;c<r.cols;c++)if(colDone(r.i,c))s+=Math.min(10,r.L-c*10);return s},0)
const total=runs.reduce((s,r)=>s+r.L,0)
function strip(r,c,pts,P,I){
 const o=P.length/3
 for(const [dd,z] of pts){const [lo,hi]=mitre(r,dd),a=c===0?lo:clamp(c*10,lo,hi),b=c===r.cols-1?hi:clamp(c*10+10,lo,hi);P.push(...wp(r,a,dd-T,z),...wp(r,b,dd-T,z))}
 for(let k=0;k<pts.length-1;k++){const q=o+2*k;I.push(q,q+1,q+2,q+1,q+3,q+2)}
}
function film(color,opt,fill){const P=[],list=[];fill((arr,n,th,shape)=>{const I=[];shape(P,I);list.push({arr,n,th,I})});const f={p:new Float32Array(P),list,obj:put({p:P,i:[0,0,0]},{color,cast:false,shine:0,dynamic:true,...opt})};films.push(f)}
function dustMeshes(){
 const each=fn=>{for(const r of runs)for(let c=0;c<r.cols;c++)fn(r,c)}
 const soft_=(s,k)=>1+.9*Math.sin(s*.31+k*2)+.7*Math.sin(s*.127+k)+.5*Math.sin(s*.73),HILL=[.4,1.1,1,.4]
 film('#8f897d',{mat:'wool'},add=>each((r,c)=>add(dust[r.i],c*5,.001,(P,I)=>{                          // a soft uneven layer
  const o=P.length/3,D3=[.5,3.4,6.6,LEDGE+.3];D3.forEach((dd,k)=>{const [lo,hi]=mitre(r,dd);for(const u of [0,5,10]){const s=clamp(u===10&&c===r.cols-1?1e9:u===0&&c===0?-1e9:c*10+u,lo,hi);P.push(...wp(r,s,dd-T,BH+.4+HILL[k]*Math.max(.1,soft_(c*10+u,k))))}});for(let k=0;k<3;k++)for(let j=0;j<2;j++){const q=o+3*k+j;I.push(q,q+1,q+4,q,q+4,q+3)}})))
 film('#a8a296',{mat:'paint',rough:1},add=>each((r,c)=>add(dust[r.i],c*5+1,.001,(P,I)=>strip(r,c,[[LEDGE+.2,BH+.3],[10.9,116.3],[14.5,101.3],[T+.5,96],[T+.5,90]],P,I))))
 film('#cfc9bc',{mat:'paint',rough:1},add=>each((r,c)=>{for(const k of [2,3,4])add(dust[r.i],c*5+k,.001,(P,I)=>strip(r,c,[[T+.5,BANDS[k][1]],[T+.5,Math.max(BANDS[k][0],.6)]],P,I))}))
 const speck=(p,sz,P,I)=>{const o=P.length/3,a=rnd()*3,ux=Math.cos(a)*sz,uy=Math.sin(a)*sz,k=.5+rnd()*.7;for(const [u,v] of [[-1,-1],[1,-1],[1,1],[-1,1]])P.push(p[0]+u*ux-v*uy*k,p[1]+u*uy+v*ux*k,p[2]);I.push(o,o+1,o+2,o,o+2,o+3)}
 film('#8a8478',{mat:'wool'},add=>each((r,c)=>{if(c*10+10<r.L&&rnd()<.45)add(dust[r.i],c*5,.001,(P,I)=>{const e=[2+rnd()*4,1.5+rnd()*3,1.2+rnd()*2],g=cushion([e[0]/2,e[1]/2,e[2]*.6],[e[0]*.72,e[1]*.6,e[2]*.8],1,1,3),o=P.length/3,q=wp(r,c*10+rnd()*6,-T+1.5+rnd()*3,BH+.6);for(let k=0;k<g.p.length;k+=3)P.push(q[0]+g.p[k],q[1]+g.p[k+1],q[2]+g.p[k+2]);for(const v of g.i)I.push(o+v)})}))
 film('#a59f92',{mat:'wool'},add=>each((r,c)=>{for(const th of [.08,.3,.55,.8])add(fallen[r.i],c,th,(P,I)=>{const s=c*10+rnd()*10;if(s<r.L-2)speck(wp(r,s,3+rnd()*rnd()*60,.8),.8+rnd()*1.2,P,I)})}))
}
function showDust(){dirty=false;for(const f of films){const I=[];for(const e of f.list)if(e.arr[e.n]>e.th)for(const v of e.I)I.push(v);if(live)refresh(f.obj.mesh,{p:f.p,i:I})}}

// ---- the two dusters. Side pad: a sprung microfibre pad on the robot's left that wipes the face and the ledge as it walks.
// Hand duster: a short wand with a round head, kept in a cradle on the tray; the front left claw takes it out for the places the pad cannot go.
const Q_CRADLE=[40,112,-72,15],Q_OPEN=[40,112,-72,24],Q_LIFT=[40,104,-64,15],WP=[70+E,0,5]
const BODY=[[[-69,-76.1,0],[66.5,76.1,54]],[[-59,-53,41.8],[59,53,58.8]],[[1.5,-51.1,0],[98.1,51.1,35.2]],[[54.5,-12.5,41.6],[70,12.5,64.6]]]
const asBox=(lo,hi,part)=>({c:lo.map((v,k)=>(v+hi[k])/2),u:I3,e:lo.map((v,k)=>(hi[k]-v)/2),part})
const bodyBoxes=BODY.map(([lo,hi])=>asBox(lo,hi,'body')),clipBoxes=[asBox([-50,42,57],[50,64,67],'clip'),asBox([-45,60,57],[45,134,67],'clip')]
const STEM=asBox([52,-3,2],[70+E-HEAD,3,8],'duster'),padBox=y=>asBox([-PADX,y-13,-29],[PADX,y+T,97],'pad'),OWN=[...bodyBoxes,...clipBoxes]
function tools(){
 const DARK='#2b2f33',fc=frames(0,Q_CRADLE)[2],posts=[58,70+E-18].map(x=>{const p=at(fc,[x,0,5]);return box([p[0]-3.5,p[1]-3.5,58.8],[p[0]+3.5,p[1]+3.5,p[2]-3])})
 wand.fixed=put(merge([roundBox([-50,42,58.8],[50,64,66],3,2),tube([[-40,56,62],[-40,128,62]],3.4),tube([[40,56,62],[40,128,62]],3.4),...posts]),{color:DARK,shine:.2})
 pad.parts.push(put(merge([roundBox([-58,PADMAX-13,50],[58,PADMAX-8,74],2,2),tube([[-40,PADMAX-50,62],[-40,PADMAX-10,62]],2.6),tube([[40,PADMAX-50,62],[40,PADMAX-10,62]],2.6)]),{color:DARK,shine:.2}))
 pad.cloth=put(merge([roundBox([-PADX,PADMAX-9,-29],[PADX,PADMAX,86.4],4,3),roundBox([-PADX,PADMAX-9,86.6],[PADX,PADMAX+T,96],3.5,3)]),{color:CLOTH,mat:'towel',scale:3});pad.parts.push(pad.cloth)
 wand.parts.push(put(merge([cylinder([50,0,5],[70+E-8,0,5],3,10),cylinder([64,-12,5],[64,12,5],3.6,10)]),{color:'#ff6a00',shine:.2}))
 wand.cloth=put(cushion(WP,[HEAD+1,HEAD,HEAD],1,1,10),{color:CLOTH,mat:'towel',scale:3});wand.parts.push(wand.cloth);wand.cradle=fc
}
const CLOTH='#79bccb',DIRTY='#8f8873'
const blend=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
function showTools(){
 const base=P3.robotBase(),pm=mul(base,move(0,pad.y-PADMAX,0)),wm=mul(base,wand.held?frames(0,sim.q[0])[2]:wand.cradle)
 wand.fixed.model=base;for(const o of pad.parts)o.model=pm;for(const o of wand.parts)o.model=wm
 for(const [t,cap] of [[pad,500],[wand,90]]){const c=blend(CLOTH,DIRTY,Math.min(1,t.load/cap)*.85);if(c!==t.cloth.color)t.cloth.paint(c)}
}
/** Wipes what the dusters touch right now, from where the robot really is. Called every tick. */
function touch(){
 const base=P3.robotBase(),c=at(base,[0,0,0]);pad.touch=false;let y=PADMAX
 for(const r of runs){
  const [s,d]=toRun(r,c),off=Math.abs(wrap(sim.pose[2]-r.a))
  if(off>8||d<110||s+PADX<0||s-PADX>r.L)continue
  y=Math.min(y,Math.max(d,125));if(d>PADMAX+.6)continue
  pad.touch=true;for(let col=Math.max(0,Math.ceil((s-PADX-5)/10));col<r.cols&&col*10+5<=s+PADX;col++)for(let k=0;k<5;k++)wipe(r.i,col,k,pad)
 }
 pad.y=y
 if(!wand.held)return
 const h=at(mul(base,frames(0,sim.q[0])[2]),WP)
 for(const r of runs){
  const [s,d]=toRun(r,h);if(s<-HEAD||s>r.L+T+HEAD||d>HEAD+2||d<-T-1)continue
  const cols=k=>{for(let col=Math.max(0,Math.ceil((s-14-5)/10));col<r.cols&&col*10+5<=s+14;col++)wipe(r.i,col,k,wand)}
  if(d<=4&&h[2]>=BH&&h[2]<=BH+HEAD+2)cols(0)
  if(d>=0&&h[2]<BH+4)for(let k=1;k<5;k++)if(Math.abs(h[2]-(BANDS[k][0]+BANDS[k][1])/2)<=16)cols(k)
 }
}

// ---- does the robot fit? Its parts as boxes in the room, tested against the room's boxes.
const inBox=(p,s,r)=>p[0]>s.lo[0]-r&&p[0]<s.hi[0]+r&&p[1]>s.lo[1]-r&&p[1]<s.hi[1]+r&&p[2]>s.lo[2]-r&&p[2]<s.hi[2]+r
const placed=(M,b,grow=0)=>({c:at(M,b.c),u:b.u.map(u=>rot(M,u)),e:grow?b.e.map(v=>v+grow):b.e,part:b.part})
const nearby=(p,rad)=>solids.filter(s=>p[0]>s.lo[0]-rad&&p[0]<s.hi[0]+rad&&p[1]>s.lo[1]-rad&&p[1]<s.hi[1]+rad)
const baseAt=(pose,L=[0,0])=>{const b=toWorld(pose,L),z=legs.reduce((t,_,i)=>t+bot.ground(...toWorld(pose,home(i)))/4,0);return mul(move(b[0],b[1],set.height+z),turnZ(pose[2]))}   // where the body would be, standing at a pose and leaning by L
/** The robot's boxes in the room. qs: joints of each leg (null leaves that leg out). */
function robotBoxes(M,qs,grow,padY=PADMAX){
 const out=[];qs.forEach((q,i)=>{if(q)for(const b of boxes(i,q)){b.part=legs[i];out.push(placed(M,b,grow))}})
 for(const b of bodyBoxes)out.push(placed(M,b,grow));out.push(placed(M,padBox(padY),0))
 if(wand.held&&qs[0])out.push(placed(mul(M,frames(0,qs[0])[2]),STEM,0));return out
}
/** Do two boxes overlap? s is square to the axes of the frame both are given in, so those three axes are tried first. */
function hit(b,s){for(let k=0;k<3;k++)if(Math.abs(b.c[k]-s.c[k])>b.e[0]*Math.abs(b.u[0][k])+b.e[1]*Math.abs(b.u[1][k])+b.e[2]*Math.abs(b.u[2][k])+s.e[k])return false;return boxHit(b,s)}
const bump=(list,near)=>{for(const b of list)for(const s of near)if(!(b.part==='pad'&&s.kind==='wall')&&hit(b,s))return [b.part,s.name];return null}
/** Is the arm, with the hand duster in its claw, clear of the room and of the robot itself? soft: how near the middle of the duster's soft head may come to anything. */
function armClear(M,q,near,soft=6,held=true){
 const f=frames(0,q)[2]
 if(held)for(let x=52;;x+=6){
  const head=x>=70+E-HEAD,p=at(f,[head?70+E:x,0,5]),w=at(M,p),r=head?soft:5
  for(const b of OWN)if(Math.abs(p[0]-b.c[0])<b.e[0]+r+2&&Math.abs(p[1]-b.c[1])<b.e[1]+r+2&&Math.abs(p[2]-b.c[2])<b.e[2]+r+2)return false
  for(const s of near)if(inBox(w,s,r))return false
  if(head)break
 }
 for(const b of boxes(0,q)){if(hit(b,clipBoxes[0])||hit(b,clipBoxes[1]))return false;const w=placed(M,b,2);for(const s of near)if(hit(w,s))return false}
 return true
}
/** Joint angles that put the hand duster's head at a point in the room: one answer for each way the ankle can fold, or null. */
function ik(M,w,near){
 const p=back(M,w),out=[null,null];let any=false
 ;[-1,1].forEach((bend,n)=>{const q=solve(0,p,WP,bend,15);if(q&&allowed(0,q)&&armClear(M,q,near)){out[n]=q;any=true}})
 return any?out:null
}
/** Where the head's centre has to be to wipe a cell: touching the board, pressed in a little. */
const HEIGHT=[0,104,75,45,17],along=(r,c,ds=0)=>clamp(c*10+5+ds,r.start==='in'?9:2,r.end==='in'?r.L-9:r.L-2)
function target(ri,c,k,ds=0){const r=runs[ri],s=along(r,c,ds);return k?wp(r,s,k===1?7:9,HEIGHT[k]):wp(r,s,-T+9,BH+9)}
const apart=(a,b)=>Math.max(...a.map((v,k)=>Math.abs(v-b[k])))
/** Arm poses that take the duster's head from a cell up the board and clear above its top edge, each one checked from the one before. */
function ladder(M,c,from,near){
 const r=runs[c[0]],s=along(r,c[1]),rungs=[],out=[];let q=from
 for(let k=c[2]-1;k>=1;k--)rungs.push(wp(r,s,k===1?7:9,HEIGHT[k]));rungs.push(wp(r,s,6,BH+26),wp(r,s,4,BH+48))
 for(const w of rungs){const a=ik(M,w,near);if(!a)continue;const best=a.filter(Boolean).sort((x,y)=>apart(x,q)-apart(y,q))[0];if(clearPath(M,q,best,near)){out.push(best);q=best}}
 return out
}
function clearPath(M,a,b,near,held=true){const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/4)||1;for(let k=1;k<n;k++){const q=mix(a,b,k/n);if(!allowed(0,q)||!armClear(M,q,near,2,held))return false}return true}
/** Arm poses to pass through from a to b with nothing touching, or null. */
function route(M,a,b,near,held=true){
 const memo=new Map(),ok=(u,v)=>{const k=u.join()+'>'+v.join();if(!memo.has(k))memo.set(k,clearPath(M,u,v,near,held));return memo.get(k)},free=v=>allowed(0,v)&&armClear(M,v,near,2,held),c=b[3]
 if(ok(a,b))return [b]
 const vias=[[a[0],a[1],b[2],c],[a[0],b[1],a[2],c],[b[0],a[1],a[2],c],[a[0],b[1],b[2],c],[b[0],a[1],b[2],c],[b[0],b[1],a[2],c],[a[0],80,-20,c],[b[0],80,-20,c],[45,60,0,c],[a[0],100,-40,c],[b[0],100,-40,c],[60,40,20,c],[a[0],60,0,c],[b[0],60,0,c],[a[0],60,-60,c],[b[0],60,-60,c],[40,104,-64,c]]   // one joint at a time, in each order, then some tucked poses
 for(const v of vias)if(free(v)&&ok(a,v)&&ok(v,b))return [v,b]
 for(const v of vias)if(free(v)&&ok(a,v))for(const w of vias)if(w!==v&&free(w)&&ok(v,w)&&ok(w,b))return [v,w,b]
 return null
}

// ---- where the pad cannot go, and where to stand to do those places by claw
const zones=[]
function zone(name,text,kind,parts,lanes){const z={name,text,kind,cells:[],lanes,stances:null};for(const [r,a,b] of parts)for(let c=0;c<r.cols;c++)if(c*10+5>a&&c*10+5<b)for(let k=0;k<5;k++)z.cells.push([r.i,c,k]);zones.push(z);return z}
const thing=(name,text,r,o0,o1)=>Object.assign(zone(name,text,'thing',[[r,o0-FRONT+PADX,o1+REAR-PADX]],[[r,Math.max(o0-340,r.i?DET:-1e9),Math.min(o1+340,r.i?1e9:r.L-DET),o0-340,o1+340]]),{run:r,stop:o0-FRONT,resume:o1+REAR})
const zPipe=thing('pipe','The radiator pipe is in the way of the pad.',runs[0],PIPE.s-PIPE.r,PIPE.s+PIPE.r)
const zCorner=Object.assign(zone('corner','The pad cannot reach into the corner.','corner',[[runs[0],runs[0].L-FRONT+PADX,1e9],[runs[1],-1e9,REAR-PADX]],[[runs[0],runs[0].L-480,runs[0].L-DET,runs[0].L-480,runs[0].L-140],[runs[1],DET,480,140,480]]),{run:runs[0],stop:runs[0].L-FRONT,resume:REAR})
const zLegs=DESK.legs.map((l,n)=>thing('leg'+n,'A desk leg stands 25 mm off the board.',runs[1],l[0],l[1]))
const stretches=[[0,PADX+1,zPipe.stop],[0,zPipe.resume,zCorner.stop],[1,REAR,zLegs[0].stop],[1,zLegs[0].resume,zLegs[1].stop],[1,zLegs[1].resume,runs[1].L+LANE],[2,-LANE,runs[2].L-PADX+5]]
const LEAN=P3.leanFor(0,legs.map((_,i)=>home(i)))
const standing=()=>legs.map((_,i)=>stand[i])
/** Can the robot stand at a pose, and get there from its hub on the stepped-out lane (turn on the spot, then slide in)? */
function canStand(r,s,pose,near){
 const hub=lanePose(r,s,DET),th=wrap(pose[2]-r.a)
 near=near.filter(o=>pose[0]>o.lo[0]-420&&pose[0]<o.hi[0]+420&&pose[1]>o.lo[1]-420&&pose[1]<o.hi[1]+420)
 if(bump(robotBoxes(baseAt(pose),standing(),4),near)||bump(robotBoxes(baseAt(pose,LEAN),[null,stand[1],stand[2],stand[3]],4),near))return false
 if(!route(baseAt(pose,LEAN),stand[0],Q_OPEN,near,false))return false
 for(let a=0;Math.abs(a)<Math.abs(th);a+=15*Math.sign(th))if(bump(robotBoxes(baseAt([hub[0],hub[1],r.a+a]),standing(),14),near))return false
 for(let k=0;k<5;k++)if(bump(robotBoxes(baseAt([hub[0]+(pose[0]-hub[0])*k/5,hub[1]+(pose[1]-hub[1])*k/5,pose[2]]),standing(),12),near))return false
 return true
}
function reachable(z,pose,near,pts){
 const M=baseAt(pose,LEAN),hip=at(M,[C.HX,C.HY,0]),got=[]
 near=near.filter(o=>hip[0]>o.lo[0]-200&&hip[0]<o.hi[0]+200&&hip[1]>o.lo[1]-200&&hip[1]<o.hi[1]+200)
 z.cells.forEach((c,n)=>{const w=pts[n],d=Math.hypot(w[0]-hip[0],w[1]-hip[1]);if(d<168&&d>40&&ik(M,w,near))got.push(n)})
 return got
}
/** Chooses the few standing places that between them reach the most of a zone. A generator, so the page can do it a little at a time. */
function* planner(z){
 const pts=z.cells.map(c=>target(...c)),mid=pts.reduce((s,p)=>[s[0]+p[0]/pts.length,s[1]+p[1]/pts.length],[0,0]),near=nearby(mid,700),cands=[],W=Math.ceil(pts.length/32)
 for(const [r,a,b,pa,pb] of z.lanes)for(let s=Math.ceil(pa/20)*20;s<=pb;s+=20)for(const th of TURNS)for(const dst of th?[160,175,190,205,220]:[LANE,160,175]){
  const p=wp(r,s,dst),pose=[p[0],p[1],r.a+th],hs=clamp(s,a,b);if(Math.hypot(p[0]-mid[0],p[1]-mid[1])>430)continue
  const got=reachable(z,pose,near,pts);yield
  if(got.length>=4&&canStand(r,hs,pose,near)){const bits=new Uint32Array(W);for(const n of got)bits[n>>5]|=1<<(n&31);cands.push({hub:{r:r.i,s:hs},pose,got,bits,cost:Math.abs(th)+Math.abs(s-hs)})}
 }
 // the best one, two or three of them together (every combination is tried); then any more that still add something
 const ones=v=>{v=v-(v>>>1&0x55555555);v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xF0F0F0F)*0x1010101>>>24},n=cands.length
 const top=[null,{n:0,set:[]},{n:0,set:[]},{n:0,set:[]}],tryIt=(count,set)=>{if(count>top[set.length].n)top[set.length]={n:count,set}};let seen=0
 for(let i=0;i<n;i++){
  const A=cands[i].bits;tryIt(cands[i].got.length,[i])
  for(let j=i+1;j<n;j++){
   const B=cands[j].bits;let c2=0;for(let w=0;w<W;w++)c2+=ones(A[w]|B[w]);tryIt(c2,[i,j])
   for(let k=j+1;k<n;k++){const Cb=cands[k].bits;let c3=0;for(let w=0;w<W;w++)c3+=ones(A[w]|B[w]|Cb[w]);tryIt(c3,[i,j,k])}
   if(++seen%40===0)yield
  }
 }
 let best=top[1];for(const t of [top[2],top[3]])if(t.n>best.n+3)best=t                      // one more standing place has to earn its time
 const picked=best.set.map(i=>cands[i]),left=new Set(z.cells.map((_,k)=>k));for(const c of picked)for(const k of c.got)left.delete(k)
 while(picked.length<5){let more=null,gain=2;for(const c of cands){const g=c.got.reduce((t,k)=>t+(left.has(k)?1:0),0);if(g>gain){gain=g;more=c}};if(!more)break;picked.push(more);for(const k of more.got)left.delete(k)}
 picked.sort((p,q)=>p.hub.r-q.hub.r||p.hub.s-q.hub.s)
 z.tried=n;z.missed=[...left].map(k=>z.cells[k]);z.stances=picked
}
const TURNS=[0,45,90,135]
function planZone(z){if(!z.stances){z.plan=z.plan||planner(z);while(!z.stances)z.plan.next()}return z.stances}
/** A few milliseconds of planning, for the page to call between frames until every zone is ready. */
function planSome(ms){const t=performance.now();for(const z of zones)while(!z.stances){z.plan=z.plan||planner(z);z.plan.next();if(performance.now()-t>ms)return false}return true}

// ---- moving about
const state={run:0,away:null,stage:-1,busy:false,time:0,what:'Waiting',spot:null,strokes:0,skipped:0,forced:0,log:[]}
const say=t=>{const e=$('#task');if(e&&state.said!==t){state.said=t;e.textContent=t}}
/** Walk along a run's lane to s, holding the body d from the board's face and square to it. Backwards if s is behind. */
function* follow(r,sTo,d,top=70){
 state.run=r.i
 for(let n=0;n<240*90;n++){
  const [s,dd]=toRun(r,sim.pose),ds=sTo-s,de=dd-d,da=wrap(r.a-sim.pose[2])
  if(Math.abs(ds)<3&&Math.abs(de)<2.5&&Math.abs(da)<1.5)break
  const va=Math.sign(ds)*Math.min(ds<0?Math.min(top,48):top,Math.abs(ds)*2.4+4),vl=clamp(de*2.4,-42,42),c=Math.cos(da*D),k=Math.sin(da*D)
  sim.order=P3.rein([va*c-vl*k,va*k+vl*c,clamp(da*2.2,-30,30)]);yield
 }
 sim.order=[0,0,0];while(!P3.still())yield
}
/** Turn on the spot to a heading. */
function* turn(a){
 const [x,y]=sim.pose
 for(let n=0;n<240*20;n++){const da=wrap(a-sim.pose[2]),e=toBody(sim.pose,[x,y]);if(Math.abs(da)<1.2&&Math.abs(sim.v[2])<5)break;sim.order=P3.rein([clamp(e[0]*2,-20,20),clamp(e[1]*2,-20,20),clamp(da*2.2,-55,55)]);yield}
 sim.order=[0,0,0];while(!P3.still())yield
}
/** Round the corner to the next run (or back to the one before), keeping d from both boards. */
function* nextRun(dir,d){
 const r=runs[state.run],q=runs[state.run+dir],inside=(dir>0?r.end:q.end)==='in'
 if(dir>0){yield* follow(r,inside?r.L-d:r.L+d,d,60);yield* turn(q.a)}
 else{yield* follow(r,inside?d:-d,d,60);yield* turn(q.a)}
 state.run=q.i
}
/** Put the duster away, stand on four feet, and get back onto a lane, from wherever a routine was stopped. */
function* recover(){
 sim.order=[0,0,0]
 if(sim.arm){const near=nearby(sim.pose,520);if(wand.held)yield* stow(near);yield* plant(near)}
 if(!sim.arm&&sim.leanAim)yield* P3.lean(null)
 if(state.away){const h=state.away;yield* P3.walk([h[0],h[1],sim.pose[2]],60,5,4);yield* turn(h[2]);state.away=null}
}
/** Go to a place on a run's lane from anywhere, crossing the room well clear of the walls and the furniture. */
function* travel(r,s,d){
 yield* recover()
 let c=runs[state.run];const [s0,d0]=toRun(c,sim.pose)
 if(c===r&&Math.abs(d0-d)<4&&stretches.some(([i,a,b])=>i===r.i&&Math.min(s,s0)>=a-4&&Math.max(s,s0)<=b+4)){yield* follow(r,s,d,60);return}
 state.what='Walking';yield* follow(c,s0,Math.max(COR,Math.min(d0,420)),45)
 while(state.run!==r.i)yield* nextRun(Math.sign(r.i-state.run),COR)
 yield* follow(r,s,COR,70);yield* follow(r,s,d,40)
}
// Every pose the arm passes through with the duster in its claw is remembered, so it can always back out the way it came.
const crumb=(q,anchor)=>{if(wand.held)wand.trail.push({q:q.slice(),anchor})}
function* glide(list,rate=150){for(const q of list){const a=sim.arm.q.slice(),t1=Math.max(.09,...a.map((v,k)=>Math.abs(q[k]-v)/rate));for(let t=0;t<t1;t+=TICK){sim.arm={...sim.arm,q:mix(a,q,t/t1)};yield}sim.arm={...sim.arm,q:q.slice()};crumb(q,false)}}
function* swing(q,rate=260){yield* P3.arm(q,rate);crumb(q,true)}
function* reachTo(M,q,near,held=true){const w=route(M,sim.arm.q,q,near,held);if(!w)return false;for(const v of w)yield* swing(v,210);return true}
function* pick(M,near){
 state.what='Taking the hand duster';say('Taking the hand duster out of its cradle on the tray.')
 if(!(yield* reachTo(M,Q_OPEN,near,false)))return false
 yield* P3.arm(Q_CRADLE,120);wand.held=true;wand.trail=[];yield* P3.wait(.12);yield* swing(Q_LIFT,160);return true
}
function* stow(near){
 const M=P3.robotBase(),t=wand.trail
 if(!(yield* reachTo(M,Q_LIFT,near)))for(let i=t.length-1,n=0;i>=0;i--){                 // no clear way from here: back out along the way it came
  if(apart(t[i].q,sim.arm.q)>.01)yield* glide([t[i].q],240)
  if(i&&t[i].anchor&&n++<3&&(yield* reachTo(M,Q_LIFT,near)))break
 }
 if(apart(sim.arm.q,Q_LIFT)>.5){state.forced++;state.log.push(['stow',sim.pose.map(Math.round),sim.arm.q.map(Math.round)]);yield* P3.armVia(Q_LIFT,200)}
 yield* P3.arm(Q_CRADLE,120);wand.held=false;yield* P3.arm(Q_OPEN,120)
}
/** Foot back on the floor, by a way that is clear of the room. */
function* plant(near){
 const from=sim.arm.from,M=P3.robotBase(),w=route(M,sim.arm.q,from,near,false)
 if(w){for(const v of w)yield* P3.arm(v,150);sim.arm=null;yield* P3.lean(null)}else{state.forced++;state.log.push(['plant',sim.pose.map(Math.round),sim.arm.q.map(Math.round)]);yield* P3.plantLeg()}
}
/** The strokes that wipe what is still dusty and within reach from where the robot stands now. */
function strokes(z,M,near){
 const out=[]
 for(let k=0;k<5;k++)for(const r of runs){
  const cells=z.cells.filter(c=>c[0]===r.i&&c[2]===k&&dust[r.i][c[1]*5+k]>0);if(!cells.length)continue
  const sol=cells.map(c=>ik(M,target(...c),near)||ik(M,target(...c,6),near)||ik(M,target(...c,-6),near)),count=n=>sol.reduce((t,q)=>t+(q&&q[n]?1:0),0),first=count(0)>=count(1)?0:1
  for(const n of [first,1-first]){
   let seg=null
   cells.forEach((c,j)=>{
    const q=sol[j]&&(n===first||!sol[j][first])?sol[j][n]:null,last=seg&&seg.q[seg.q.length-1]
    if(!q){seg=null;return}
    if(!seg||c[1]-seg.col>1||apart(q,last)>30||!clearPath(M,last,q,near)){seg={q:[],cells:[],col:c[1]};out.push(seg)}
    seg.q.push(q);seg.cells.push(c);seg.col=c[1]
   })
  }
 }
 return out
}
/** From its hub: turn, step in, free the claw, dust everything in reach, and come back. */
function* work(st,z){
 const r=runs[st.hub.r],hub=lanePose(r,st.hub.s,DET)
 state.away=hub;state.what='Stepping in';say(z.text+' Turning to face the board and stepping in.')
 yield* turn(st.pose[2]);yield* P3.walk(st.pose,60,1.5,.8)
 yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(st.pose,LEAN)));yield* P3.wait(.15)      // lean so the body is exactly where the plan put it
 const M=P3.robotBase(),near=nearby(sim.pose,520),list=strokes(z,M,near)
 if(list.length&&(yield* pick(M,near))){
  state.what='Dusting by claw';say(z.text+' Dusting it with the hand duster, standing on three feet.')
  let cur=null                                             // the cell the head is on, once it is at the board
  for(const s of list){
   const here=sim.arm.q,fwd=apart(s.q[0],here)<=apart(s.q[s.q.length-1],here),qs=fwd?s.q:s.q.slice().reverse(),cells=fwd?s.cells:s.cells.slice().reverse()
   if(cur&&apart(here,qs[0])<50&&clearPath(M,here,qs[0],near))yield* swing(qs[0],230)
   else{
    if(cur)for(const q of ladder(M,cur,here,near))yield* swing(q)      // up the board and off it
    const down=ladder(M,cells[0],qs[0],near).reverse()
    if(!(yield* reachTo(M,down.length?down[0]:qs[0],near))){state.skipped++;cur=null;continue}
    for(const q of down.slice(1))yield* swing(q)
    if(down.length)yield* swing(qs[0])
   }
   yield* glide(qs.slice(1));state.strokes++;cur=cells[cells.length-1]
  }
  if(cur)for(const q of ladder(M,cur,sim.arm.q,near))yield* swing(q)
  state.what='Putting the duster away';yield* stow(near)
 }
 yield* plant(near)
 state.what='Stepping back';yield* P3.walk([hub[0],hub[1],st.pose[2]],60,5,3);yield* turn(hub[2]);state.away=null
}
const dusty=z=>z.cells.some(c=>dust[c[0]][c[1]*5+c[2]]>0)
/** A place the pad cannot wipe. The robot arrives on the lane at z.stop and leaves on the lane at z.resume. */
function* doZone(z){
 const r=z.run,list=dusty(z)?planZone(z):[]
 state.what='Stepping out';say(z.text+' Stepping out from the wall.')
 if(z.kind==='corner'){
  const q=runs[r.i+1]
  for(const st of list.filter(s=>s.hub.r===r.i)){yield* follow(r,st.hub.s,DET,55);yield* work(st,z)}
  yield* follow(r,r.L-DET,DET,55);yield* turn(q.a);state.run=q.i
  for(const st of list.filter(s=>s.hub.r===q.i)){yield* follow(q,st.hub.s,DET,55);yield* work(st,z)}
  state.what='Walking';say('Backing into the corner to start the next wall.');yield* follow(q,z.resume,LANE,45)
 }else{
  yield* follow(r,z.stop,DET,45)
  for(const st of list){yield* follow(r,st.hub.s,DET,55);yield* work(st,z)}
  state.what='Walking';say('Walking round it and back to the wall.');yield* follow(r,z.resume,DET,60);yield* follow(r,z.resume,LANE,40)
 }
}
function* padRun(r,to,text){state.what='Wiping with the side pad';say(text);yield* follow(r,to,LANE,70)}
const STEPS=['Walk to the wall by the door','Long wall: walk along it, the side pad wipes the face and the top ledge','Radiator pipe: step round it, dust behind it by claw','Inside corner: dust it by claw','Under the desk: wipe between the legs, reach behind each by claw','Round the outside corner and along the short wall']
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
function* job(){
 state.busy=true;state.time=0;state.strokes=state.skipped=state.forced=0;state.spot=null
 phase(0);say('Walking to the start of the long wall.');yield* travel(runs[0],PADX+1,LANE)
 phase(1);yield* padRun(runs[0],zPipe.stop,'Walking along the long wall. The pad wipes the face and the top ledge together.')
 phase(2);yield* doZone(zPipe)
 phase(1);yield* padRun(runs[0],zCorner.stop,'On along the long wall, under the radiator.')
 phase(3);yield* doZone(zCorner)
 phase(4);yield* padRun(runs[1],zLegs[0].stop,'Along the desk wall.');yield* doZone(zLegs[0])
 yield* padRun(runs[1],zLegs[1].stop,'Under the desk, between its legs.');yield* doZone(zLegs[1])
 phase(5);yield* padRun(runs[1],runs[1].L+LANE,'To the end of the wall. The pad runs off the outside corner.')
 state.what='Turning the corner';say('Turning round the outside corner.');yield* turn(runs[2].a);state.run=2
 yield* padRun(runs[2],runs[2].L-PADX+5,'Along the short wall to the doorway.')
 state.what='Stepping away';yield* follow(runs[2],runs[2].L-PADX-60,COR,45)
 phase(6);state.busy=false;state.what='Done'
 say('Done in '+clock(state.time)+'. '+percent()+' of the dust is off the boards, and '+(doneLength()/1000).toFixed(2)+' of '+(total/1000).toFixed(2)+' m is clean from floor to ledge. What was knocked off lies on the floor by the wall, for a vacuum.')
}
/** Clean round one spot the visitor clicked. */
function* spotJob(ri,s){
 const r=runs[ri],z=zones.find(z=>z.cells.some(c=>c[0]===ri&&Math.abs(c[1]*10+5-s)<6))
 state.busy=true;state.time=0;phase(-1);say('Walking over to the spot you clicked.')
 if(z){yield* travel(z.run,z.stop,LANE);yield* doZone(z)}
 else{const [,a,b]=stretches.filter(t=>t[0]===ri).sort((p,q)=>Math.max(p[1]-s,s-p[2])-Math.max(q[1]-s,s-q[2]))[0];yield* travel(r,clamp(s-50,a,b),LANE);yield* padRun(r,clamp(s+50,a,b),'Wiping the spot you clicked with the side pad.')}
 state.what='Stepping away';yield* follow(runs[state.run],toRun(runs[state.run],sim.pose)[0],COR,45)
 state.busy=false;state.spot=null;state.what='Done';say('Done. Click another spot, or press Dust the baseboards for the whole job.')
}
function* halt(){state.what='Stopping';yield* recover();state.busy=false;state.spot=null;phase(-1);state.what='Stopped';say('Stopped. The robot has put the duster away and is standing on four feet.')}

// ---- checking: used by the tests, and cheap enough to leave running
const audit={on:false,n:0,count:0,hits:[],joints:0,pad:0}
function check_(){
 if(++audit.n%6)return
 const M=P3.robotBase(),h=bump(robotBoxes(M,sim.q,0,pad.y),nearby(sim.pose,600))
 if(h){audit.count++;if(audit.hits.length<40)audit.hits.push([Math.round(state.time*10)/10,...h,...sim.pose.map(Math.round),state.what])}
 if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))audit.joints++
 const pb=padBox(pad.y);for(let i=0;i<4;i++)if(boxes(i,sim.q[i]).some(b=>hit(b,pb))){audit.pad++;break}
}
app.tick=dt=>{touch();if(state.busy)state.time+=dt;if(audit.on)check_()}
/** Runs the simulation ahead without drawing (for tests). */
function step(sec){for(let t=0;t<sec;t+=TICK){if(app.job){const r=app.job.next();if(r.done)app.job=null}P3.stepRobot(TICK);app.tick(TICK)}return report()}
const report=()=>({time:Math.round(state.time),share:Math.round(share()*1000)/10,done:Math.round(doneLength()),total,what:state.what,busy:state.busy,pose:sim.pose.map(Math.round),strokes:state.strokes,skipped:state.skipped,forced:state.forced,hits:audit.count,joints:audit.joints,pad:audit.pad})

// ---- the page
const VIEWS={Room:{az:-126,el:20,dist:5350,at:[1430,-640,470]},'Long wall':{az:-108,el:13,dist:3900,at:[1130,-80,520]},Corner:{az:-133,el:21,dist:2500,at:[2180,-240,260]},'Under the desk':{az:-168,el:10,dist:2900,at:[2200,-900,380]},'From above':{az:-90,el:86,dist:6000,at:[1400,-800,0]}}
const cam={follow:false,auto:true,shown:0}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.follow=false;marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()}
 $('#follow').onclick=()=>{cam.follow=!cam.follow;cam.auto=true;if(cam.follow){view.dist=Math.min(view.dist,1500);view.el=17}marks()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(share()>.985){say('The boards are clean. Press Add dust to bring the dust back, then try again.');return}if(app.paused){app.paused=false}if(!cam.follow){cam.follow=true;cam.auto=true;view.dist=1500;view.el=17}marks();P3.run(job)}
 $('#stop').onclick=()=>{P3.run(halt)}
 $('#dust').onclick=()=>{addDust();if(!state.busy)say('Dust is back on every board.')}
 // a click (not a drag) on a board sends the robot there
 let down=null
 stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY,performance.now()]})
 stage.addEventListener('pointermove',e=>{if(down&&Math.hypot(e.clientX-down[0],e.clientY-down[1])>6)cam.auto=false})
 stage.addEventListener('pointerup',e=>{
  if(!down||Math.hypot(e.clientX-down[0],e.clientY-down[1])>5||performance.now()-down[2]>500){down=null;return}
  down=null;const b=stage.getBoundingClientRect(),hit=pickBoard(P3.ray(e.clientX-b.left,e.clientY-b.top));if(!hit)return
  if(state.busy&&state.spot===null){say('The whole job is running. Press Stop first to send the robot to one spot.');return}
  state.spot=hit;if(app.paused){app.paused=false;marks()}P3.run(()=>spotJob(hit[0],hit[1]))
 })
 scene.labels=[
  {p:wp(runs[0],300,0,BH),text:'Baseboard: 12 cm tall, 9 mm ledge on top',dx:-190,dy:70},{p:[runs[0].o[0]+PIPE.s,-T-PIPE.d,150],text:'Radiator pipe, 3.5 cm from the board',dx:-250,dy:-120},
  {p:wp(runs[0],runs[0].L,0,60),text:'Inside corner',dx:-70,dy:-190},{p:wp(runs[1],DESK.legs[1][0]+15,40,250),text:'Desk leg, 2.5 cm from the board',dx:-330,dy:120},
  {p:wp(runs[1],runs[1].L,0,BH),text:'Outside corner',dx:30,dy:70},{p:[35,-20,400],text:'Door casing',dx:-110,dy:-30},{p:[RUG[0]+300,RUG[3],7],text:'Rug edge',dy:44,dx:-30},
  {p:wp(runs[1],700,-T+9,330),text:'Socket and lamp cable',dx:50,dy:-150},
  {p:()=>at(P3.robotBase(),[0,pad.y,60]),text:'Side pad',dy:54,dx:30},{p:()=>at(mul(P3.robotBase(),wand.held?frames(0,sim.q[0])[2]:wand.cradle),WP),text:'Hand duster',dy:-64,dx:-130}]
 app.speed=2;marks();phase(-1);say('Press Dust the baseboards, or click a dusty board to send the robot to that spot.')
}
/** Where a line of sight meets the face of a board: [run, s] or null. */
function pickBoard(ray){
 let best=null
 for(const r of runs){
  const n=[r.n[0],r.n[1],0],den=ray.dir[0]*n[0]+ray.dir[1]*n[1];if(den>-1e-6)continue
  const t=-((ray.from[0]-r.o[0])*n[0]+(ray.from[1]-r.o[1])*n[1])/den,p=[0,1,2].map(k=>ray.from[k]+ray.dir[k]*t),s=toRun(r,p)[0]
  if(t>0&&p[2]>-10&&p[2]<BH+40&&s>0&&s<r.L&&(!best||t<best[2]))best=[r.i,s,t]
 }
 return best
}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
app.frame=dt=>{
 if(dirty)showDust();showTools()
 const b=at(P3.robotBase(),[0,0,0])
 if(cam.follow){
  const k=1-Math.exp(-dt/.4);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(70-view.at[2])*k]
  if(cam.auto)view.az+=wrap([-122,-150,-122][state.run]-view.az)*(1-Math.exp(-dt/1.2))      // stay on the room side of the wall being worked on
 }
 if(performance.now()-cam.shown>150){cam.shown=performance.now()
  P3.stats([['Baseboard done',(doneLength()/1000).toFixed(2)+' of '+(total/1000).toFixed(2)+' m'],['Dust removed',percent()],['Time',clock(state.time)],['Walking speed',Math.round(Math.hypot(sim.v[0],sim.v[1]))+' mm/s'],['Now',state.what]])}
}
app.overlay=fg=>{
 if(!state.spot)return
 const r=runs[state.spot[0]],p=P3.project(wp(r,state.spot[1],0,BH/2));if(!p)return
 fg.strokeStyle='#10261c';fg.lineWidth=4;fg.beginPath();fg.arc(p[0],p[1],13,0,7);fg.stroke();fg.strokeStyle='#9ad3b4';fg.lineWidth=2;fg.beginPath();fg.arc(p[0],p[1],13,0,7);fg.stroke()
}
room();seed=-1301552829;dustMeshes();seed=429950324;addDust();tools()
P3.teleport(420,-760,0)
Object.assign(view,VIEWS.Room,{at:VIEWS.Room.at.slice(),min:350,max:9000})
if(live){page();P3.start();const more=()=>{if(!planSome(10))setTimeout(more,16)};setTimeout(more,200)}
return {runs,zones,solids,dust,state,audit,step,report,job,spotJob,halt,addDust,planZone,share,doneLength,pad,wand,view:VIEWS,
 _:{ik,target,armClear,route,ladder,clearPath,robotBoxes,bump,nearby,baseAt,canStand,reachable,strokes,follow,travel,doZone,work,LEAN,wp,toRun,stretches}}
})()
