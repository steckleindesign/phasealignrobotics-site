'use strict'
// Tending a vegetable bed: the bed, its plants and weeds, the footstep planner and the routine. Loaded after play3d.js.
// x east along the rows, y north across them, z up, mm. The robot always faces east: it walks into a lane and backs out in its own footprints.
// In the bed it does not use the engine's trot. Every foothold is chosen on free soil first, and the legs are solved for it.
const GARDEN=(()=>{
const {box,roundBox,tube,cylinder,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{},Q=live?DECOR:null,YD=live?DECOR_YARD:null
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const R=(a,b)=>a+(b-a)*rnd(),gauss=()=>{let s=0;for(let k=0;k<6;k++)s+=rnd();return (s-3)/.707},pick=a=>a[Math.floor(rnd()*a.length)]
const hyp=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])
/** A copy of a shape already on the graphics card: same mesh, its own place and colour. */
function twin(o,color){if(!live)return put(null,{color});const c={...o,color,rgb:P3.lin(color),visible:true};c.paint=k=>{c.color=k;c.rgb=P3.lin(k)};scene.objects.push(c);return c}
function remove(list,free){for(const o of list){const k=scene.objects.indexOf(o);if(k>=0)scene.objects.splice(k,1);if(live&&free){gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}}list.length=0}
const scaled=(x,y,z,a,s)=>{const m=turnZ(a);for(let k=0;k<12;k++)m[k]*=s;m[12]=x;m[13]=y;m[14]=z;return m}
const inv=m=>{const o=[m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,0,0,0,1];for(let r=0;r<3;r++)o[12+r]=-(o[r]*m[12]+o[4+r]*m[13]+o[8+r]*m[14]);return o}

// ---- the ground: paving at 0, a bed whose soil is 2 cm higher behind a board, lawn round it
const BL=1300,ROWS=4,SOIL=20,BOARD=22,PATH=-560,HX=-190                 // bed length, rows, soil height, board height and width, west end of the paving, where the body stands before a lane
const bed={gap:260,W:1130,rows:[],lanes:[],a:[0,0,0,0]}
const SPACE={'Rows 28 cm':280,'Rows 24 cm':240,'Rows 19 cm':190}
const relief={nx:Math.ceil(BL/10)+1,z:new Float32Array(1)}      // soil heights every 10 mm
function lumps(){const nx=relief.nx,ny=Math.ceil(bed.W/10)+2;relief.z=new Float32Array(nx*ny);for(let j=0;j<ny;j++)for(let i=0;i<nx;i++)relief.z[j*nx+i]=soilAt(Math.min(i*10,BL),Math.min(j*10,bed.W))}
function ground(x,y){
 if(x>=0&&x<=BL&&y>=0&&y<=bed.W){const i=Math.min(relief.nx-2,x/10|0),j=y/10|0,u=x/10-i,v=y/10-j,k=j*relief.nx+i,z=relief.z;return (z[k]*(1-u)+z[k+1]*u)*(1-v)+(z[k+relief.nx]*(1-u)+z[k+relief.nx+1]*u)*v}
 return x>=-BOARD&&x<=BL+BOARD&&y>=-BOARD&&y<=bed.W+BOARD?BOARD:0
}
function soilAt(x,y){
 {
  const e=Math.min(1,Math.min(x,y,BL-x,bed.W-y)/70),a=bed.a
  return SOIL+e*(2.6*Math.sin(x*.021+a[0])*Math.sin(y*.026+a[1])+1.5*Math.sin(x*.052+a[2])*Math.cos(y*.047+a[3]))
 }
}
bot.ground=ground
const inBed=(x,y)=>x>0&&x<BL&&y>0&&y<bed.W

// ---- plants
const DIR=a=>[Math.cos(a),Math.sin(a)]
// each crop: spacing in the row, crown (the part that must not be trodden on), leaf spread, height. How they look: FLORA in play3d-decor-yard.js
const CROPS={
 lettuce:{name:'Lettuce',space:215,crown:13,spread:70,h:75},beetroot:{name:'Beetroot',space:115,crown:11,spread:55,h:120},carrot:{name:'Carrot',space:72,crown:7,spread:38,h:115},
 onion:{name:'Onion',space:100,crown:9,spread:26,h:165},marigold:{name:'Marigold',space:150,crown:10,spread:48,h:140},seedling:{name:'Spinach seedling',crown:12,spread:16,h:22}
}
const crops=[]                                             // {kind,x,y (where it grows),tx,ty (where you said it was planted),crown,h,m (moisture 0..1)}
const weeds=[],litter=[],props=[],fixed={},WEED={
 broad:{name:'fat hen',hold:1,color:'#86a96a'},grass:{name:'grass',hold:.9,color:'#a2b85a'},dandelion:{name:'dandelion',hold:1.6,color:'#5d8a3a'}
}
const ROOT=()=>merge([tube([[0,0,0],[2,1,-22],[-1,2,-46]],1.6,4),...[...Array(6)].map((_,k)=>{const d=DIR(k*1.05);return tube([[0,0,-4-k*4],[d[0]*9,d[1]*9,-13-k*5],[d[0]*14,d[1]*14,-24-k*5]],.7,3)})])
/** Height in mm of a weed that came up t days ago: slow for two weeks, then fast. */
const grown=t=>280/(1+Math.exp(-(t-33)/6.6))
/** The pull that uproots it, in newtons. Seedlings under 5 cm: about what was measured for young weeds. Taller ones: that curve carried on. */
const hold0=(h,sp)=>.15*Math.pow(h/10,1.5)*WEED[sp].hold
const LIMIT=4                                              // the most this robot's feet can pull with perfect grip
function addWeed(x,y,age,sp){
 const w={x,y,age,sp,q:R(.8,1.2),tough:clamp(1+.25*gauss(),.5,1.8),yaw:R(0,360),state:'grows',h:0,why:'',wet:0,parts:[]}
 w.h=grown(age)*w.q;w.parts=[twin(fixed[sp],WEED[sp].color),twin(fixed.root,'#d8cdb4')];showWeed(w);weeds.push(w);return w
}
const upright=w=>scaled(w.x,w.y,ground(w.x,w.y)-.5,w.yaw,w.h/100)
function showWeed(w,m){m=m||upright(w);for(const o of w.parts)o.model=m;w.parts[1].visible=!!w.up&&!w.snapped}
const held=w=>hold0(w.h,w.sp)*w.tough*(w.wet?.7:1)

// ---- the scene that stays
const soilN=[Math.round(BL/20)+1,60]
function soilMesh(){
 const [nx,ny]=soilN,P=[],I=[];for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const x=i*BL/(nx-1),y=j*bed.W/(ny-1);P.push(x,y,ground(clamp(x,.01,BL-.01),clamp(y,.01,bed.W-.01)))}
 for(let j=0;j<ny-1;j++)for(let i=0;i<nx-1;i++){const a=j*nx+i;I.push(a,a+1,a+nx,a+1,a+nx+1,a+nx)}
 return {p:P,n:P3.normals(P,I),i:I}
}
const WAND=100,TANK=150,DOSE=25,DRY=.35                    // wand tip along the shin, tank (ml), one drink (ml), moisture below which a plant gets one
const DISH=[-68,-206,0]                                    // the water dish
/** An oak leaf on the ground: lobed, curled at its ends, with a stalk. About 46 long, middle at the origin. */
function dryLeaf(){const n=20,P=[],I=[];for(let k=0;k<=n;k++){const u=k/n,w=13*Math.sin(Math.PI*Math.pow(u,.8))**.7*(.80+.24*Math.sin(u*26))+.6,x=-23+46*u,c=7*(u-.45)**2*3.2;for(const e of [-1,-.5,0,.5,1])P.push(x+Math.abs(e)*3,e*w,2+c+(e?Math.abs(e)*3.2:0)+Math.sin(u*9+e*2)*.8);if(k)for(let j=0;j<4;j++){const a=(k-1)*5+j;I.push(a,a+1,a+6,a,a+6,a+5)}}const g={p:P,i:I,n:P3.normals(P,I)};return merge([g,tube([[-22,0,4.5],[-30,1,3],[-38,4,2]],.8,5),tube([[-22,0,4.8],[0,0,2.9],[21,0,5.4]],.55,4)])}
function slugShape(){const n=22,m=10,P=[],I=[];for(let k=0;k<=n;k++){const u=k/n,x=-16+32*u,r=4.6*Math.pow(Math.sin(Math.PI*Math.pow(u*.94+.03,.8)),.6)*(u>.52&&u<.82?1.13:1),y=1.6*Math.sin(u*5);for(let j=0;j<m;j++){const a=j/m*6.283;P.push(x,y+Math.cos(a)*r,Math.max(.2,r*.75+Math.sin(a)*r*.95+(Math.sin(a)>0?.25*Math.sin(a*7+u*30):0)))}if(k)for(let j=0;j<m;j++){const a=(k-1)*m+j,b=(k-1)*m+(j+1)%m;I.push(a,b,b+m,a,b+m,a+m)}}const y=1.6*Math.sin(5);return merge([{p:P,i:I,n:P3.normals(P,I)},...[-1,1].flatMap(s=>[tube([[14,y+s*1.2,5.5],[18,y+s*2.4,10.5]],.6,5),P3.cushion([18,y+s*2.4,10.8],[1,1,1],1,1,4),tube([[15.5,y+s*.8,3],[18.5,y+s*1.4,3.6]],.45,4)])])}
/** A jagged dandelion leaf along direction a. */
function toothed(a,l,w,up,z0){const d=DIR(a),n=13,P=[],I=[];for(let k=0;k<=n;k++){const u=k/n,q=(w/2)*(u<.12?.16:(.25+.75*Math.sin(Math.PI*(.02+.8*u))**1.1)*(k>=n-2?1-.45*(k-n+2):k%2?1:.60))+.5,r=2+l*u*Math.cos(up*D),z=z0+l*(u*Math.sin(up*D)-.35*u*u),b=k%2?-l*.035:0;for(const e of [-1,0,1])P.push(d[0]*(r+(e?b:0))-d[1]*q*e,d[1]*(r+(e?b:0))+d[0]*q*e,z+(e?q*.22:0));if(k)for(const j of [0,1]){const o=(k-1)*3+j;I.push(o,o+1,o+4,o,o+4,o+3)}}return {p:P,i:I,n:P3.normals(P,I)}}
function yard(){
 seed=5
 if(!live){for(const k of [...Object.keys(WEED),'root','seedling','leaf','slug']){fixed[k]=put(null,{});fixed[k].visible=false}return}
 const first=scene.objects.length,north=e=>e[1]>2280,west=e=>e[0]<-2350,east=e=>e[0]>2850,south=e=>e[1]<-2300
 YD.daylight({sun:[-.5,-.42,.9],sky:'#cfe0e4'});scene.centre=[520,760,120];scene.radius=1950
 YD.backdrop({c:[300,300],seed:9,hills:['#b3c4c2','#9cb39a'],clouds:8})
 const pots=[[-430,1330,120,150],[-250,1420,85,105],[-440,1560,95,190]]
 // stone flags where the robot walks, gravel round the bed, lawn beyond
 YD.paving({x0:-1165,y0:-1400,x1:-24,y1:2300,z:0,w:285,l:380,gap:10,colors:['#c2baa9','#b4ac9b','#cbc3b2'],joint:'#6f6a4e',moss:.8,seed:4,tuft:10})
 put(box([-24,-420,-30],[1690,1475,-5]),{color:'#a89e8c',mat:'earth',cast:false});YD.gravel({x0:-18,y0:-412,x1:1684,y1:1475,z:()=>-5,n:9000,r:[5,11],base:null,where:(x,y)=>!(x>-30&&x<BL+30&&y>-30&&y<1168),seed:6})
 Q.piece({cast:false},to=>{const W=a=>Q.wood('#8d7557',a,'board');to(W(Q.X),roundBox([-24,-438,-20],[1708,-414,8],4,1));to(W(Q.Y),roundBox([1686,-414,-20],[1708,1476,8],4,1))})
 const off=(x,y)=>x>-1172&&x<-20?0:x>-30&&x<1712&&y>-442&&y<1480?0:1,L0={x0:-2400,y0:-2200,x1:2900,y1:2320}
 YD.turf({...L0,step:90,z:()=>-6,color:'#546f37',where:(x,y)=>off(x,y)||x<0});YD.grass({...L0,n:60000,z:()=>-5,where:(x,y)=>off(x,y)*(y<-1500||x>2450||x<-1900?.5:1),h:[22,40],w:[2.8,4.4],seed:3})
 YD.grass({x0:-1240,y0:-1400,x1:-1166,y1:2300,n:1500,z:()=>-4,h:[30,55],w:[3,4.4],seed:5,dry:.06});YD.grass({x0:-30,y0:-520,x1:1790,y1:-440,n:1100,z:()=>-4,h:[30,55],w:[3,4.4],seed:7});YD.fineGrass({x0:-24,y0:-1500,x1:2300,y1:-520,n:21000,z:()=>-5,where:off,h:[20,36],w:[2.4,3.6],bent:.15,tile:1170,near:4200,seed:11});YD.fineGrass({x0:-1900,y0:-500,x1:-1172,y1:2200,n:12000,z:()=>-5,where:off,h:[20,36],w:[2.4,3.6],bent:.15,tile:1400,near:4200,seed:12});YD.lawnFlowers({...L0,where:off,z:()=>4,clover:12,daisies:110,seed:4})
 // round it: fence, hedges, trees, a shed
 YD.fence({from:[2900,2320],to:[-2400,2320],h:1080,color:'#a18a70',seed:3,hide:north});YD.hedge({x0:2800,y0:-2300,x1:3150,y1:2300,h:1000,s:52,seed:5,hide:east,flowers:'#f2eee4'});YD.hedge({x0:-2750,y0:-2300,x1:-2400,y1:2300,h:900,s:62,seed:7,hide:west,cast:false});YD.hedge({x0:-2400,y0:-2650,x1:3000,y1:-2300,h:850,s:70,seed:8,hide:south,cast:false})
 YD.farTrees({list:[[-1700,3500,3000,950],[200,3900,3500,1150],[1900,3400,2700,850],[3500,3300,3400,1100],[4300,1200,3300,1100],[4200,-900,2900,950]],seed:3,hide:e=>e[1]>2600||e[0]>3200})
 YD.shed({at:[2180,1880,-4],w:1050,d:760,h:1300,color:'#7f978e',hide:north});YD.waterButt({at:[1510,2010,-4],r:180,h:640});YD.tools({at:[-780,2300,0],kinds:['rake','spade','hoe'],gap:210});YD.birdTable({at:[2420,-250,-4],h:1150,turn:20})
 // two high beds behind and beside the one the robot tends
 YD.raisedBed({x0:60,y0:1490,x1:1290,y1:2070,h:290,z:-4,seed:4});YD.raisedBed({x0:1850,y0:60,x1:2430,y1:1240,h:290,z:-4,seed:6})
 const T=252;YD.flora([['beans',330,1800,T,{h:1300,r:200}],['tomato',700,1850,T,{h:800}],['tomato',930,1800,T,{h:860}],['tomato',1150,1860,T,{h:780}],['marigold',560,1580,T],['marigold',720,1570,T,{color:'#f0b83a'}],['marigold',1190,1590,T],['cabbage',880,1610,T,{r:95}],['cabbage',1050,1600,T,{r:100,color:'#8fae8e'}],['lettuce',160,1580,T,{r:85}],['lettuce',430,1570,T,{r:80,color:'#8a5a52'}],
  ...[180,460,740,1020].flatMap((y,k)=>[['cabbage',1990,y+20,T,{r:120,color:k%2?'#7fa588':'#8a6f8c'}],[k%2?'beet':'carrot',2170,y,T,{r:k%2?62:46}],[k%2?'beet':'carrot',2180,y+140,T,{r:k%2?58:50}],['lavender',2330,y+60,T,{h:230}]])],{seed:4})
 Q.plant({at:[-960,2060,0],h:1000,r:150,kind:'olive',color:'#b8734c',seed:4});Q.plant({at:[-1080,1700,0],h:420,r:110,kind:'fern',seed:2})
 // pots, taller than the claw can reach into
 pots.forEach(([x,y,r,h],k)=>Q.piece({at:[x,y,0]},to=>{Q.pot(to,r/1.09,h,['#b9683f','#c27a4c','#ad6040'][k]);const q=Q.randoms(k+3);if(k===0)YD.FLORA.hosta(to,0,0,h*.86,q,{h:150});else if(k===1)YD.FLORA.daisy(to,0,0,h*.86,q,{h:170});else YD.FLORA.rose(to,0,0,h*.86,q,{h:300,color:'#d9707c'})}))
 YD.wateringCan({at:[-860,1080,0],color:'#6f9690'})
 // the dish the robot fills its tank from
 put(Q.lathe(DISH[0],DISH[1],[[0,0],[40,0],[42,1.5],[51,9],[56,15],[56.5,16.4],[55,16.8],[52,14],[47,6.5],[38,3.4],[0,3.2]],48),{color:'#ece8dc',mat:'ceramic'});put(Q.lathe(DISH[0],DISH[1],[[55.2,16.9],[56.6,16.5],[56.7,15.2]],48),{color:'#4d6f8a',mat:'ceramic',cast:false});put(Q.disc(DISH[0],DISH[1],8.5,48.5,40),{color:'#8fb4c0',mat:'glass',rough:.06,cast:false})
 YD.pack(first)
 // shapes shared by all weeds of a kind, each 100 high
 const lf=(a,up,p,l,w,dr=.3)=>Q.leaf(p,[Math.cos(a)*Math.cos(up),Math.sin(a)*Math.cos(up),Math.sin(up)],l,w,dr,.22,4)
 const S={broad:()=>merge([tube([[0,0,-3],[1,0,45]],1.3,6),tube([[1,0,45],[0,1,92]],.9,5),...[...Array(13)].map((_,k)=>lf(k*2.4,.35+.02*k,[0,0,12+k*6.4],36-k*1.9,19-k*1)),...[...Array(5)].map((_,k)=>lf(k*1.257,.9,[0,1,90],11,6))]),
  grass:()=>merge([...Array(15)].map((_,k)=>{const a=k*2.4+.3,l=78+34*((k*.618)%1),up=52+32*((k*.38)%1);return Q.leaf([DIR(a)[0]*2,DIR(a)[1]*2,0],[Math.cos(a)*Math.cos(up*D),Math.sin(a)*Math.cos(up*D),Math.sin(up*D)],l,5.2,.32,.4,6)})),
  dandelion:()=>merge([...Array(12)].map((_,k)=>toothed(k*2.4,70+28*((k*.618)%1),21,14+38*(k/12),1)))}
 for(const k in WEED){fixed[k]=put(S[k](),{color:WEED[k].color,mat:'foliage'});fixed[k].visible=false}
 fixed.root=put(ROOT(),{color:'#d8cdb4',mat:'rawwood'});fixed.seedling=put(merge([tube([[0,0,-2],[0,0,7]],1.1,5),lf(.4,.25,[0,0,6],15,6),lf(3.54,.25,[0,0,6],15,6),...[0,1,2,3].map(k=>lf(k*1.57+1.2,.75,[0,0,7],17-k,9.5,.25))]),{color:'#5b9c4a',mat:'foliage'})
 fixed.leaf=put(dryLeaf(),{color:'#b5702c',mat:'leaf'});fixed.slug=put(slugShape(),{color:'#5a4030',mat:'leather',rough:.22})
 for(const k in fixed)fixed[k].visible=false
}

// ---- a new garden
const perBed=[],prints={P:[],I:[],obj:null,dirty:false}
let layout='Rows 24 cm'
function disc(x,y,r){const P=[x,y,ground(x,y)+.7],I=[],n=20;for(let k=0;k<n;k++){const d=DIR(k/n*2*Math.PI),q=r*(1+.10*Math.sin(k*2.3+x)+.09*Math.sin(k*1.26+y));const a=clamp(x+d[0]*q,.5,BL-.5),b=clamp(y+d[1]*q,.5,bed.W-.5);P.push(a,b,ground(a,b)+.6);I.push(0,1+k,1+(k+1)%n)}return {p:P,i:I}}
const wetness=m=>{const a=[142,112,82],b=[58,41,29],t=clamp(m*1.25,0,1);return '#'+a.map((v,k)=>Math.round(v+(b[k]-v)*t).toString(16).padStart(2,'0')).join('')}
function addCrop(kind,tx,ty,off){
 const K=CROPS[kind],a=rnd()*6.3,s=off??Math.abs(gauss()*3.5),c={kind,tx,ty,x:clamp(tx+Math.cos(a)*s,25,BL-25),y:clamp(ty+Math.sin(a)*s,20,bed.W-20),size:R(.82,1.15),m:0,parts:[],gone:false,stray:s>25}
 c.crown=K.crown*(kind==='seedling'?1:c.size);c.h=K.h*c.size;c.spread=K.spread*c.size;crops.push(c);return c
}
function newGarden(s){
 seed=s??Math.floor(Math.random()*2**31);bed.seed=seed
 remove(perBed,true);for(const w of weeds)remove(w.parts);for(const l of litter)remove(l.parts);for(const c of crops)remove(c.parts,c.kind!=='seedling')
 weeds.length=litter.length=crops.length=0
 const g=bed.gap=SPACE[layout];bed.W=Math.round(g*(ROWS-.5)+165);bed.a=[0,1,2,3].map(()=>R(0,6.3));lumps()
 bed.rows=[...Array(ROWS)].map((_,j)=>g*(j+.5)+20);bed.lanes=bed.rows.map(y=>y-g/2).concat(bed.rows[ROWS-1]+g/2);bed.lanes[0]=Math.max(bed.lanes[0],20)
 const kinds=['lettuce','beetroot','carrot','onion','marigold'].sort(()=>rnd()-.5),dry=R(.2,.55)
 bed.kinds=kinds.slice(0,ROWS)
 bed.rows.forEach((y,j)=>{const K=CROPS[kinds[j]],e=K.space*R(.94,1.08);for(let x=70+R(0,40);x<BL-45;x+=e)if(rnd()>.07)addCrop(kinds[j],x+gauss()*4,y+gauss()*5)})
 // low seedlings sown between the rows, in no order: the body passes over them, the feet must not come down on them
 for(let j=0;j<ROWS;j++)for(let k=0,n=Math.round(R(4,8)),t=0;k<n&&t<200;t++){const x=R(110,BL-60),y=bed.lanes[j]+R(-g*.36,g*.36);if(y<30||crops.some(c=>Math.hypot(c.tx-x,c.ty-y)<c.crown+(c.kind==='seedling'?80:42)))continue;addCrop('seedling',x,y);k++}
 if(rnd()<.5){const s=crops.filter(c=>c.kind==='seedling');if(s.length){const c=pick(s),a=R(0,6.3),d=R(30,42),x=c.tx+d*Math.cos(a),y=c.ty+d*Math.sin(a);if(x>30&&x<BL-30&&y>25&&y<bed.W-25&&!crops.some(o=>o!==c&&Math.hypot(o.x-x,o.y-y)<30)){c.x=x;c.y=y;c.stray=true}}}
 // moisture: patches of wetter and drier soil. The robot checks a plant every 16 cm or so of row, not every one.
 const wv=[0,1,2,3].map(()=>R(0,6.3));for(const c of crops)c.m=clamp(dry+.13*Math.sin(c.x*.008+wv[0])+.13*Math.sin(c.y*.009+c.x*.004+wv[1])+gauss()*.05,.04,.95)
 bed.rows.forEach((y,j)=>{let last=-1e9;for(const c of crops)if(c.kind===kinds[j]&&c.x-last>155){c.spot=true;last=c.x}})
 // weeds of every age, a few of them old
 const n=Math.round(R(15,25)),old=Math.round(R(2,4))
 for(let k=0,t=0;k<n+old&&t<900;t++){
  const o=k>=n,x=R(40,BL-40),y=o?pick(bed.rows)+R(-.17,.17)*g:R(30,bed.W-30);if(y<20||y>bed.W-20||crops.some(c=>Math.hypot(c.x-x,c.y-y)<(rnd()<.12?10:20)+c.crown)||weeds.some(w=>Math.hypot(w.x-x,w.y-y)<24))continue
  addWeed(x,y,o?R(29,44):R(7,24),pick(['broad','broad','grass','grass','dandelion']));k++
 }
 for(let k=0,m=Math.round(R(2,5));k<m;k++)addLitter('leaf');for(let k=0,m=Math.round(R(0,3));k<m;k++)addLitter('slug')
 dress();time.day=0;time.hist=[];score(true);clearPlans()
}
function addLitter(kind){
 for(let t=0;t<200;t++){const x=R(60,BL-60),y=R(50,bed.W-50);if(crops.some(c=>Math.hypot(c.x-x,c.y-y)<c.crown+28)||weeds.some(w=>Math.hypot(w.x-x,w.y-y)<34)||litter.some(w=>Math.hypot(w.x-x,w.y-y)<60))continue
  const l={kind,x,y,a:R(0,360),state:'lies',h:8,s:kind==='leaf'?R(.8,1.2):R(.8,1.15),parts:[twin(fixed[kind],kind==='leaf'?pick(['#b5702c','#9a4f24','#c79a3c']):pick(['#5a4030','#7a5a3c']))]};showLitter(l);litter.push(l);return l}
}
const showLitter=(l,m)=>{for(const o of l.parts)o.model=m||scaled(l.x,l.y,ground(l.x,l.y)+.5,l.a,l.s)}
function dress(){
 if(!live){for(const c of crops){c.patch=put(null,{color:wetness(c.m)});c.parts.push(c.patch);c.shown=c.m;if(c.kind==='seedling'){const o=twin(fixed.seedling,'#5b9c4a');o.model=scaled(c.x,c.y,ground(c.x,c.y),c.x*7,c.size);c.leaf=o;c.parts.push(o)}}prints.P=[];prints.I=[];prints.dirty=true;prints.obj=put(null,{});tracks.obj=put(null,{});tracks.obj.visible=false;tracks.made=false;return}
 const W=bed.W,b=BOARD,q=Q.randoms(bed.seed%99991),first=scene.objects.length;perBed.push(put(soilMesh(),{color:'#785a40',mat:'earth',cast:false}))
 // the boards: rounded, screwed to a block in every corner, nothing higher than the board itself
 perBed.push(...Q.piece({},to=>{const c=['#a3805a','#ae8a62','#987550'],m=BL*.52;to(Q.wood(c[0],Q.X,'board'),roundBox([-b,-b,-10],[m-1,0,b],4,2),roundBox([m+1,W,-10],[BL+b,W+b,b],4,2));to(Q.wood(c[1],Q.X,'board'),roundBox([m+1,-b,-10],[BL+b,0,b],4,2),roundBox([-b,W,-10],[m-1,W+b,b],4,2));to(Q.wood(c[2],Q.Y,'board'),roundBox([-b,1,-10],[0,W-1,b],4,2),roundBox([BL,1,-10],[BL+b,W-1,b],4,2));to(Q.wood('#8c6b49',Q.X,'board'),...[[0,0],[BL-34,0],[0,W-34],[BL-34,W-34]].map(([x,y])=>roundBox([x,y,-10],[x+34,y+34,b-1],3,1)))
  to(Q.M.steel,...[-b+11,m-22,m+22,BL+b-11].flatMap(x=>[-b/2,W+b/2].map(y=>Q.disc(x,y,b+.4,3.6,10))),...[24,W/3,W*2/3,W-24].flatMap(y=>[-b/2,BL+b/2].map(x=>Q.disc(x,y,b+.4,3.6,10))))}))
 perBed.push(...YD.clods({x0:9,y0:9,x1:BL-9,y1:W-9,z:(x,y)=>ground(x,y)-.4,n:1500,r:[1.6,6],color:'#6b4f38',seed:bed.seed%1000}),...YD.gravel({x0:-18,y0:W+b+4,x1:BL+30,y1:1180,z:()=>-5,n:Math.round((1160-W-b)*9),r:[5,11],base:null,seed:8}),...YD.labels(bed.rows.map(y=>[BL-13,y,SOIL-2]),{cast:false}))
 // the plants of the rows, all of one kind and colour in one shape
 perBed.push(...Q.piece({},to=>{const tint={lettuce:['#86b34d','#93bb58','#8a5750'],marigold:['#ee9a22','#e9762b','#f3c33a']};for(const c of crops)if(c.kind!=='seedling'){const t=tint[c.kind];YD.FLORA[c.kind==='beetroot'?'beet':c.kind](to,c.x,c.y,ground(c.x,c.y)-1,q,{r:c.spread*(c.kind==='lettuce'?1.02:1),...(t?{color:t[Math.floor(q()*3)]}:{})})}}))
 YD.pack(first);perBed.length=0;perBed.push(...scene.objects.slice(first))
 for(const c of crops){
  c.patch=put(disc(c.x,c.y,c.kind==='seedling'?24:36),{color:wetness(c.m),mat:'earth',cast:false});c.parts.push(c.patch);c.shown=c.m
  if(c.kind==='seedling'){const o=twin(fixed.seedling,'#5b9c4a');o.model=scaled(c.x,c.y,ground(c.x,c.y),c.x*7,c.size);c.leaf=o;c.parts.push(o)}
 }
 prints.P=[];prints.I=[];prints.dirty=true
 prints.obj=put({p:[0,0,0,0,0,0,0,0,0],i:[0,1,2]},{color:'#4c3524',mat:'earth',cast:false,dynamic:true});perBed.push(prints.obj)
 tracks.obj=put({p:[0,0,0,0,0,0,0,0,0],i:[0,1,2]},{color:'#c9502a',cast:false,shine:0,emit:.15,dynamic:true});perBed.push(tracks.obj);tracks.obj.visible=false;tracks.made=false
}
// what a cart as wide as this robot would do in the same lanes: two wheels 3 cm wide, 18 cm apart
const tracks={obj:null,made:false,half:90,w:30}
const wheeled=()=>crops.filter(c=>!c.gone&&planned().some(L=>L.depth>0&&c.x<L.depth+110&&Math.abs(Math.abs(c.y-L.y)-tracks.half)<tracks.w/2+c.crown*.7))
function makeTracks(){
 const P=[],I=[];for(const L of planned())if(L.depth>0)for(const s of [-1,1])for(let x=-420;x<Math.min(BL-4,L.depth+110);x+=20){const y=L.y+s*tracks.half,o=P.length/3;for(const [a,b] of [[x,-1],[x+20,-1],[x+20,1],[x,1]]){const yy=y+b*tracks.w/2;P.push(a,yy,ground(a,yy)+1.6)}I.push(o,o+1,o+2,o,o+2,o+3)}
 if(I.length)refresh(tracks.obj.mesh,{p:P,i:I});tracks.made=true
}
function print(x,y,r){if(!inBed(x,y)||prints.I.length>30000)return;const d=disc(x,y,r*.9),o=prints.P.length/3;for(let k=0;k<d.p.length;k+=3)prints.P.push(d.p[k],d.p[k+1],d.p[k+2]+.25);for(const v of d.i)prints.I.push(v+o);prints.dirty=true}

// ---- footsteps. Each foot as a round patch: its middle, fixed to the shin, and its radius.
const FOOTR=[15,15,9,9],FMID=legs.map((_,i)=>{const f=frames(i,stand[i]),z=lowest(i,stand[i]),pts=[];for(const [id,,g] of footParts[i])for(const p of cpu[id].hull){const w=at(f[g],p);if(w[2]<z+4)pts.push(w)}const lo=[0,1].map(k=>Math.min(...pts.map(p=>p[k]))),hi=[0,1].map(k=>Math.max(...pts.map(p=>p[k])));return back(f[2],[(lo[0]+hi[0])/2,(lo[1]+hi[1])/2,z])})
const H=31,CLEAR=5,memo=new Map()
/** Joints for foot i at a point in the body's frame, or null if the leg cannot stand there. Remembered on a 2 mm grid. */
function legAt(i,x,y,z){const X=Math.round(x/2),Y=Math.round(y/2),Z=Math.round(z/2),k=i+4*(X+200)+4e3*(Y+200)+4e6*(Z+200);let q=memo.get(k);if(q===undefined){q=place(i,[X*2,Y*2,Z*2]);q=allowed(i,q)?q:null;memo.set(k,q)}return q}
/** Height of the body above a set of footholds: 31 mm over their average, less where one foot is much lower than the rest. */
const bodyZ=F=>{const g=F.map(f=>ground(f[0],f[1]));return Math.min((g[0]+g[1]+g[2]+g[3])/4+H,Math.min(...g)+38)}
const stands=(b,F,i,z=bodyZ(F))=>legAt(i,F[i][0]-b[0],F[i][1]-b[1],ground(F[i][0],F[i][1])-z)
/** Where the middle of foot i is on the ground when its foot point is at f and the body at b. */
function sole(i,b,f,q){const m=frames(i,q)[2],p=at(m,FMID[i]);return [b[0]+p[0],b[1]+p[1]]}
/** How far point c is inside the triangle of the feet other than i. */
const turnOf=(a,b,d)=>(b[0]-a[0])*(d[1]-a[1])-(b[1]-a[1])*(d[0]-a[0]),REST=[[1,2,3],[0,2,3],[0,1,3],[0,1,2]]
function margin(F,i,c){const r=REST[i],s=Math.sign(turnOf(F[r[0]],F[r[1]],F[r[2]]))||1;let m=1e9;for(let k=0;k<3;k++){const a=F[r[k]],b=F[r[(k+1)%3]];m=Math.min(m,s*turnOf(a,b,c)/hyp(a,b))}return m}
function freeSoil(c,r,near){
 if(c[0]>-BOARD-r-2&&c[0]<-BOARD+r*.8)return false         // not half on the board at the edge of the bed
 if(c[0]>-BOARD-r){const out=Math.max(-c[1],c[1]-bed.W);if(out>BOARD-r*.8&&out<BOARD+r+2||c[0]>BL-r-6)return false}
 for(const p of near)if((c[0]-p.x)**2+(c[1]-p.y)**2<(p.crown+r+CLEAR)**2)return false
 return true
}
const RISE=Float32Array.from({length:257},(_,k)=>Math.sin(Math.PI*k/256)**.7),rise=s=>RISE[Math.round(clamp(s,0,1)*256)],glideS=s=>{s=clamp((s-.12)/.76,0,1);return s*s*(3-2*s)}
const ARCS=[[14,0],[20,0],[14,16],[24,24],[32,14],[32,34]]   // ways to swing a foot: how high, and how far it bows outwards
/** Where a swinging foot is, s from 0 to 1. It rises early if the next foothold is higher, and drops late if it is lower. */
function swingAt(i,a,b,s,[high,bow]){
 const za=ground(a[0],a[1]),zb=ground(b[0],b[1]),t=clamp(zb>za?s*2.6:(s-.62)*2.6,0,1),g=glideS(s)
 return [a[0]+(b[0]-a[0])*g,a[1]+(b[1]-a[1])*g+SY[i]*bow*Math.sin(Math.PI*clamp(s,0,1)),za+(zb-za)*t+high*rise(s)]
}
function swingClear(i,a,b,arc,all){const x0=Math.min(a[0],b[0])-26,x1=Math.max(a[0],b[0])+26,y0=Math.min(a[1],b[1])-60,y1=Math.max(a[1],b[1])+60,near=[];for(const p of all)if(p.x>x0&&p.x<x1&&p.y>y0&&p.y<y1)near.push(p);if(!near.length)return true;for(let k=1;k<12;k++){const [x,y,z]=swingAt(i,a,b,k/12,arc);for(const p of near)if(z-SOIL<p.h-2&&(x-p.x)**2+(y-p.y)**2<(p.crown+9)**2)return false}return true}
const HOME=legs.map((_,i)=>home(i)),ORDER=[2,0,3,1]        // rear left, front left, rear right, front right
/** Is the body, standing at b, clear of the firm plants beside and ahead of it? */
const bodyFree=(b,hard)=>{for(const o of hard)if(Math.abs(o.y-b[1])<78+o.r*.75&&o.x>b[0]-74-o.r&&o.x<b[0]+100+o.r)return false;return true}
const GRID=[];for(let x=-36;x<=36;x+=6)for(let y=-36;y<=30;y+=6)GRID.push([x,y,Math.hypot(x,y*1.15)]);GRID.sort((a,b)=>a[2]-b[2])
/** Things the body cannot pass over: anything firm that stands higher than its belly. */
const tall=()=>[...crops.filter(c=>!c.gone&&c.h>H-4).map(c=>({x:c.x,y:c.y,r:c.crown})),...weeds.filter(w=>w.state!=='gone'&&w.h>75).map(w=>({x:w.x,y:w.y,r:5,weed:w}))]
/** Ways to move foot i from stance s: up to `most` of them, the best kept strides first. X: where the middle of the body should be heading. */
function stepsFor(s,i,X,y,near,most){
 const side=SY[i],F=s.F,z0=bodyZ(F),g=F.map(f=>ground(f[0],f[1])-z0),leans=[],out=[],ok=c=>{for(let k=0;k<4;k++)if(!legAt(k,F[k][0]-c[0],F[k][1]-c[1],g[k]))return false;return true}
 for(const ly of [0,8,14,20,26,32])for(const lx of [0,-8,8,-16,16,-24,24]){const c=[X+lx,y-side*ly];if(margin(F,i,c)>=11&&bodyFree(c,near.hard)&&ok(c))leans.push([c,Math.hypot(lx,ly)+.3*hyp(c,s.b)])}
 if(!leans.length)return out
 leans.sort((p,q)=>p[1]-q[1])
 for(const [dx,dy] of GRID){
  const f=[X+HOME[i][0]+20+dx,y+HOME[i][1]+side*dy];if(f[0]<F[i][0]+4)continue
  if(out.some(o=>hyp(o.F[i],f)<14)||!freeSoil([f[0]+FOFF[i][0],f[1]+FOFF[i][1]],FOOTR[i],near)||hyp(f,F[i])>95)continue
  const F2=F.map((g,k)=>k===i?f:g),z1=bodyZ(F2)
  for(const [c] of leans.slice(0,5)){
   const q=stands(c,F2,i,z1);if(!q)continue;const m=sole(i,c,f,q);if(!freeSoil(m,FOOTR[i],near)||(m[0]>-BOARD)!==(f[0]>-BOARD))continue
   const q0=legAt(i,F[i][0]-c[0],F[i][1]-c[1],g[i]);if(!q0||!freeSoil(sole(i,c,F[i],q0),FOOTR[i],near))continue      // the same hold again on the way out, with the body where it will be then
   if(!F2.every((_,k)=>stands(c,F2,k,z1)))continue
   const arc=ARCS.find(v=>swingClear(i,F[i],f,v,near)&&[.15,.3,.5,.7,.85].every(u=>{const w=swingAt(i,F[i],f,u,v);return legAt(i,w[0]-c[0],w[1]-c[1],w[2]-(z0+(z1-z0)*glideS(u)))}));if(!arc)continue
   out.push({b:c,F:F2,i,arc,mid:s.mid.map((v,k)=>k===i?m:v),from:s});break
  }
  if(out.length>=most)break
 }
 return out
}
/** Plans a way into a lane (a generator, so the page can do it a little at a time): a list of stances, each reached from the one before by moving one foot. A handful of ways are carried along
 *  at once, so a foot that gets boxed in does not end the plan. It goes on until no way is left or the end is near. */
function* walkPlan(y,far,x0=HX,tune=[10,4,.04,26,12,14]){
 const near=crops.filter(c=>!c.gone&&Math.abs(c.y-y)<190),hard=tall().filter(o=>Math.abs(o.y-y)<78+o.r*.75-8),WIDE=tune[5]||7
 near.hard=tall().filter(o=>Math.abs(o.y-y)<135)
 let stop=far,wall=null;for(const o of hard)if(o.x>-60&&o.x-o.r-104<stop){stop=o.x-o.r-104;wall=o}
 const F0=HOME.map(h=>[x0+h[0],y+h[1]]),first={b:[x0,y],F:F0,mid:F0.map((f,i)=>sole(i,[x0,y],f,stands([x0,y],F0,i))),x:x0,n:0}
 const along=s=>(s.F[0][0]+s.F[1][0]+s.F[2][0]+s.F[3][0])/4-(HOME[0][0]+HOME[1][0]+HOME[2][0]+HOME[3][0])/4
 let front=[first],best=first
 for(let n=0;n<400&&best.x<stop-6;n++){
  const next=[];yield
  for(const s of front){
   const turn=ORDER[(ORDER.indexOf(s.i??1)+1)%4]
   for(const i of [turn,...[0,1,2,3].filter(k=>k!==turn&&k!==s.i)])for(const adv of i===turn?[tune[4],tune[4]/2,0]:[4])for(const o of stepsFor(s,i,Math.min(stop,s.x+adv),y,near,i===turn?3:1)){
    // rank: how far along, less how far the feet are from where a steady walk would have them at this point of its cycle
    const x=along(o),at0=ORDER.indexOf(i);let odd=0;o.F.forEach((f,k)=>{const d=f[0]-HOME[k][0]-x-tune[0]*(1.5-(at0-ORDER.indexOf(k)+4)%4),e=f[1]-y-HOME[k][1];odd+=d*d+.8*e*e})
    o.x=x;o.n=s.n+1;o.off=(s.off||0)*.75+(i===turn?0:tune[1]);o.rank=x-tune[2]*odd-o.off;next.push(o)
   }
  }
  if(!next.length)break
  next.sort((a,b)=>b.rank-a.rank);front=[];for(const o of next){if(!front.some(p=>p.F.every((f,k)=>hyp(f,o.F[k])<9)))front.push(o);if(front.length>=WIDE)break}
  if(front[0].x>best.x)best=front.reduce((a,b)=>b.x>a.x?b:a)
  else if(n-best.n>14)break
 }
 const S=[];for(let s=best;s;s=s.from)S.unshift({b:s.b,F:s.F,i:s.i,arc:s.arc,mid:s.mid})
 return {y,S,depth:best.x,far,wall:best.x>=stop-10&&stop<far?wall:null,short:best.x<Math.min(stop,far)-40}
}
const FOFF=legs.map((_,i)=>{const q=place(i,[...HOME[i],-H]),p=at(frames(i,q)[2],FMID[i]);return [p[0]-HOME[i][0],p[1]-HOME[i][1]]})
const FAR=BL-150
let plans=null,planner=null
function clearPlans(){plans=planner=null;tracks.made=false}
function* planAll(){
 const out=[];for(const [j,y] of bed.lanes.entries()){let best=null;for(const [dy,x0] of [[0,0],[-6,-7],[7,5],[0,-13],[-13,3],[13,-4]]){const p=yield* walkPlan(y+dy,FAR,HX+x0);if(!best||p.depth>best.depth+30)best=p;if(best.depth>FAR-30||best.wall)break};best.j=j;out.push(best)}
 plans=out
}
/** Works on the footstep plans for ms milliseconds. True once they are ready. */
function planSome(ms){const t=performance.now();if(!plans){planner=planner||planAll();while(!plans){planner.next();if(performance.now()-t>ms)return false}};return true}
const planned=()=>{planSome(1e9);return plans}

// ---- what the claw can reach from a stance
const GRIPP=[66,0,6],TIP=[WAND,0,5],OPEN=58,SHUT=17,QCR=[40,112,-72,15],QCO=[40,112,-72,40],QUP=[40,98,-56,15]
const bodyAt=(b,F)=>move(b[0],b[1],bodyZ(F))
const LEANS=[];for(let x=-24;x<=24;x+=8)for(let y=-32;y<=32;y+=8)LEANS.push([x,y,Math.hypot(x,y)]);LEANS.sort((a,b)=>a[2]-b[2])
/** Body places for stance s from which leg i can be lifted: balanced on the other three, every leg within its limits. */
function leansFor(s,i){
 const key='L'+i;if(s[key])return s[key];const out=[],hard=tall().filter(o=>Math.abs(o.x-s.F[0][0])<300&&Math.abs(o.y-s.F[0][1])<300),c=s.F.reduce((t,f)=>[t[0]+f[0]/4,t[1]+f[1]/4],[0,0])
 for(const [x,y] of LEANS){const b=[c[0]+x,c[1]+y];if(margin(s.F,i,b)>=14&&bodyFree(b,hard)&&s.F.every((_,k)=>stands(b,s.F,k)))out.push(b);if(out.length>7)break}
 return s[key]=out
}
const clawAt=(M,i,w,claw)=>P3.reach(i,back(M,w),GRIPP,claw,-90,-122,-52)
const wandAt=(M,w)=>P3.reach(0,back(M,w),TIP,15,-90,-125,-42)
const canClaw=(M,i,x,y)=>{const z=ground(x,y);return clawAt(M,i,[x,y,z+7],OPEN)&&clawAt(M,i,[x,y,z+34],OPEN)}
const canWand=(M,x,y)=>{const z=ground(x,y);return wandAt(M,[x,y,z-9])&&wandAt(M,[x,y,z+20])}
/** Where the wand goes in beside a plant: on the robot's side of it, clear of its crown and of its neighbours. */
function besideOf(c,y){for(const a of [-90,-60,-120,-30,-150]){const d=c.crown+13,p=[c.x+d*Math.cos(a*D),c.y+d*Math.sin(a*D)*(c.y>=y?1:-1)];if(inBed(p[0],p[1])&&!crops.some(o=>o!==c&&!o.gone&&Math.hypot(o.x-p[0],o.y-p[1])<o.crown+7))return p}return null}
/** Fewest stops: picks, again and again, the stance and leg that serve the most things not yet served. */
function stops(L,items,can,legsUsed){
 const left=new Set(items),out=[],opts=[]
 L.S.forEach((s,k)=>{if(s.b[0]<HX+30)return;for(const i of legsUsed)for(const b of leansFor(s,i)){const M=bodyAt(b,s.F),hip=at(M,[C.HX,SY[i]*C.HY,0]),got=items.filter(t=>{const d=Math.hypot(t.px-hip[0],t.py-hip[1]);return d<132&&d>24&&can(M,i,t.px,t.py)});if(got.length)opts.push({k,i,b,got})}})
 while(left.size){let best=null,n=0;for(const o of opts){const g=o.got.reduce((s,t)=>s+(left.has(t)?1:0),0);if(g>n){n=g;best=o}}if(!best)break;out.push({...best,got:best.got.filter(t=>left.has(t))});for(const t of best.got)left.delete(t)}
 return {out,left:[...left]}
}
/** What the robot thinks it sees: everything green that is not where you said you planted something is a weed. */
function sprouts(){
 const list=[]
 for(const w of weeds)if(w.state==='grows'&&w.h>5)list.push({w,x:w.x,y:w.y,h:w.h,kind:w.sp})
 for(const c of crops)if(!c.gone&&c.stray)list.push({c,x:c.x,y:c.y,h:c.h,kind:'broad'})
 for(const s of list){const p=crops.reduce((m,c)=>c.gone||s.c===c&&!s.c?m:Math.min(m,Math.hypot(c.tx-s.x,c.ty-s.y)-(c.kind==='seedling'?0:c.crown*.3)),1e9);s.near=p<24
  s.hid=!!s.w&&s.w.h<26&&crops.some(c=>c.kind==='lettuce'&&Math.hypot(c.x-s.x,c.y-s.y)<c.spread*.72)}
 return list
}

// ---- moving
const state={busy:false,time:0,what:'Waiting',said:'',lane:null,k:0,swing:null,terrain:false,air:null,stage:-1,steps:0,trod:0,bumped:0,bad:0,slip:0,snapped:0,pulled:0,wrong:0,litter:0,drinks:0,ml:0,probes:0,tank:TANK,left:[],spot:null,hold:null,wand:false,flow:0,refills:0}
const say=t=>{if(state.said!==t){state.said=t;const e=$('#task');if(e)e.textContent=t}}
const tray=[]
function* shiftTo(b,v=95){const a=sim.pose.slice(),T=Math.max(.06,Math.hypot(b[0]-a[0],b[1]-a[1])/v);for(let t=0;t<T;t+=TICK){const u=t/T,e=u*u*(3-2*u);sim.pose=[a[0]+(b[0]-a[0])*e,a[1]+(b[1]-a[1])*e,0];yield}sim.pose=[b[0],b[1],0]}
function* swing(i,to,T=.36,arc=ARCS[1]){
 const from=sim.feet[i].slice(0,2),w=state.swing={i,from,to};state.air=i
 for(let t=0;t<T;t+=TICK){const p=swingAt(i,from,to,t/T,arc);p[2]-=bot.z;sim.feet[i]=p;w.s=t/T;yield}
 sim.feet[i]=[to[0],to[1],ground(to[0],to[1])-bot.z];state.air=null;state.swing=null;land(i);yield
}
/** A foot has come down: keep the score honest. */
function land(i){
 state.steps++;const M=P3.robotBase(),c=at(mul(M,frames(i,sim.q[i])[2]),FMID[i]);print(c[0],c[1],FOOTR[i])
 for(const p of crops)if(!p.gone&&Math.hypot(p.x-c[0],p.y-c[1])<p.crown+FOOTR[i]-1){state.trod++;p.trod=true}
}
/** One stance on (or back) along the planned way. */
function* hop(d){
 const S=state.lane.S,to=S[state.k+d],i=d>0?to.i:S[state.k].i,b=d>0?to.b:S[state.k].b
 yield* shiftTo(b);yield* swing(i,to.F[i],.3,(d>0?to:S[state.k]).arc);state.k+=d
}
function* goTo(k){while(state.k!==k)yield* hop(Math.sign(k-state.k))}
/** From wherever the gait left the feet to the exact stance the plan starts from. */
function* square(L){
 state.lane=L;state.k=0;state.terrain=true;const s=L.S[0]
 for(const i of ORDER)if(hyp(sim.feet[i],s.F[i])>1.5){const F=sim.feet.map(f=>f.slice()),o=[[0,0],...LEANS].map(v=>[s.b[0]+v[0],s.b[1]+v[1]]).find(b=>margin(F,i,b)>=11&&F.every((_,k)=>stands(b,F,k))&&stands(b,F.map((f,k)=>k===i?s.F[i]:f),i));if(o)yield* shiftTo(o);yield* swing(i,s.F[i],.26)}
 yield* shiftTo(s.b)
}
function* outOf(){if(!state.lane)return;yield* mend();yield* goTo(0);yield* shiftTo(state.lane.S[0].b);state.lane=null;state.terrain=false;sim.pose[2]=0}
/** Finish a step that was interrupted. */
function* mend(){const w=state.swing;if(w){const S=state.lane?state.lane.S:null,on=w.s>.5,to=on?w.to:w.from;yield* swing(w.i,to,.24);if(S&&on){for(const d of [1,-1])if(S[state.k+d]&&(d>0?S[state.k+d].i:S[state.k].i)===w.i&&hyp(S[state.k+d].F[w.i],w.to)<.5){state.k+=d;break}}}}
function* walkTo(p){sim.order=null;yield* P3.walk([p[0],p[1],0],80,4,2.5);sim.order=[0,0,0]}

// ---- the claw and the wand
function* lift1(i,b){yield* shiftTo(b,60);sim.arm={leg:i,q:sim.q[i].slice(),from:sim.q[i].slice()};yield* P3.wait(.08)}
function* plant(){
 if(!sim.arm)return;const i=sim.arm.leg,f=sim.feet[i],b=back(P3.robotBase(),[f[0],f[1],ground(f[0],f[1])+30]),up=place(i,b)
 if(allowed(i,up))yield* P3.armVia([...up.slice(0,3),sim.arm.q[3]],210)
 yield* P3.arm(sim.arm.from,170);sim.arm=null;yield* P3.wait(.05)
}
function* takeWand(){yield* P3.armVia(QCO,220);yield* P3.arm(QCR,160);state.wand=true;yield* P3.wait(.1);yield* P3.arm(QUP,200)}
function* stowWand(){yield* P3.armVia(QUP,220);yield* P3.arm(QCR,160);state.wand=false;yield* P3.arm(QCO,160)}
const drops=[null,null]
function dropPoses(i){
 if(drops[i])return drops[i];const l=[]
 for(let h=10;h<=60;h+=5)for(let k=88;k<=116;k+=4)for(let a=-90;a<=-40;a+=5){const q=[h,k,a,SHUT],f=frames(i,q)[2],p=at(f,[GRIPP[0],0,10]);if(p[0]>14&&p[0]<46&&Math.abs(p[1])>16&&Math.abs(p[1])<42&&p[2]>96&&p[2]<128&&allowed(i,q)&&allowed(i,[h,k,a,OPEN]))l.push(q)}
 return drops[i]=l.sort((a,b)=>Math.abs(a[1]-104)-Math.abs(b[1]-104))
}
const clawM=i=>mul(P3.robotBase(),frames(i,sim.q[i])[2])
/** Lift what the claw holds over the tray and let go. */
function* toTray(i,name){
 const t=state.hold;let way=null,q=null;for(const d of dropPoses(i).slice(0,30)){way=P3.armPath(i,sim.arm.q,d);if(way){q=d;break}}
 if(way)for(const w of way)yield* P3.arm(w,230);yield* P3.wait(.06);if(q)yield* P3.arm([...q.slice(0,3),OPEN],200)
 letGo(true);yield* P3.wait(.12)
}
function letGo(inTray){
 const t=state.hold;if(!t)return;state.hold=null;const m=t.parts[0].model
 if(!inTray){t.fall={v:0};t.state=t.sp?'gone':'lies';t.dead=!!t.sp||!!t.crown;return}
 const n=tray.length,x=n%4,slot=[10+x*12+R(-3,3),-34+(n*29)%69+R(-3,3),47+Math.floor(n/9)*6];tray.push(t);t.fall={v:0,slot,from:back(P3.robotBase(),[m[12],m[13],m[14]]),t:0,yaw:R(0,360)};t.state='gone'
}
/** A thing let go of: into the tray, or back onto the ground. */
function falling(dt){
 const B=P3.robotBase()
 for(const t of tray){const f=t.fall,s=(t.sp?t.h/100:t.s||t.size||1),m=mul(turnZ(f.yaw),t.kind==='leaf'?P3.ONE:lift(-82));f.t=Math.min(1,f.t+dt/.22);const e=f.t*f.t,p=[0,1].map(k=>f.from[k]+(f.slot[k]-f.from[k])*f.t);for(let k=0;k<12;k++)m[k]*=s;m[12]=p[0]-(t.sp?m[8]*50:0);m[13]=p[1]-(t.sp?m[9]*50:0);m[14]=f.from[2]+(f.slot[2]-f.from[2])*e;for(const o of t.parts)if(o!==t.patch)o.model=mul(B,m)}
}
const roomy=(M,i,x,y,up)=>{const z=ground(x,y);return [clawAt(M,i,[x,y,z+up],OPEN)||clawAt(M,i,[x,y,z+34],OPEN),clawAt(M,i,[x,y,z+7],OPEN)]}
/** Pull one sprout, or give up on it. */
function* pull(i,s){
 const M=P3.robotBase(),[pre,low]=roomy(M,i,s.x,s.y,46);if(!pre||!low)return false
 state.what='Weeding';yield* P3.armVia(pre,230);yield* P3.arm(low,130);yield* P3.arm([...low.slice(0,3),SHUT],240)
 const t=s.w||s.c,need=s.w?held(s.w):.6*t.size,est=hold0(s.h,s.kind)
 let f=0;const lo=P3.robotBase(),z=ground(s.x,s.y)
 for(;f<Math.min(need,LIMIT);f+=2.6*TICK){state.force=f;const q=clawAt(lo,i,[s.x,s.y,z+7+2.2*f/LIMIT],SHUT);if(q)sim.arm={...sim.arm,q};yield}   // the pull builds up before anything gives
 state.force=0
 if(need>=LIMIT){state.slip++;say('The root holds. The claw slipped off, so this one is on your list.');mark(s,'too strong');yield* P3.arm(low,240);yield* P3.arm(pre,200);return true}
 const snap=s.w&&rnd()<.03+.05*need*(s.w.sp==='dandelion'?1.8:1)
 if(s.c){state.wrong++;t.gone=true;t.leaf.visible=true}else{t.state='held';t.up=true;t.snapped=snap}
 if(snap){state.snapped++;const r=addWeed(t.x,t.y,4,t.sp);r.h=2.5;r.stump=true;showWeed(r)}
 state.pulled++;grabbed(t,i)
 yield* P3.arm([...pre.slice(0,3),SHUT],200);yield* toTray(i);return true
}
function grabbed(t,i){const m=t.sp?upright(t):t.leaf?t.leaf.model:t.parts[0].model;t.rel=mul(inv(clawM(i)),m);t.arm=i;state.hold=t}
function mark(s,why){const t=s.w||s.c;if(s.w&&!t.why)t.why=why}
function* fetch(i,l){
 const M=P3.robotBase(),[pre,low]=roomy(M,i,l.x,l.y,40);if(!pre||!low){return false}
 state.what=l.kind==='leaf'?'Picking up a leaf':'Lifting off a slug';yield* P3.armVia(pre,230);yield* P3.arm(low,130);yield* P3.arm([...low.slice(0,3),SHUT+5],240)
 if(l.kind==='slug'&&rnd()<.25){yield* P3.arm(low,240);say('The slug slipped out of the claw. Once more.');yield* P3.wait(.3);yield* P3.arm([...low.slice(0,3),SHUT+3],200)}
 l.state='held';grabbed(l,i);yield* P3.arm([...pre.slice(0,3),SHUT+5],200);yield* toTray(i);state.litter++;return true
}
/** Push the wand's two pins into the soil by a plant, read them, and give it a drink if it is dry. */
function* probe(it){
 const M=P3.robotBase(),c=it.c,z=ground(it.px,it.py),up=wandAt(M,[it.px,it.py,z+36])||wandAt(M,[it.px,it.py,z+20]),low=wandAt(M,[it.px,it.py,z-9]);if(!up||!low)return
 state.what='Checking the soil';yield* P3.armVia(up,230);yield* P3.arm(low,150);yield* P3.wait(.45);state.probes++;c.read=c.m
 if(c.m<DRY){
  if(state.tank<DOSE){c.thirsty=true;say('This one is dry, but the tank is empty.')}
  else{say('Dry soil by this '+CROPS[c.kind].name.toLowerCase()+'. Giving it '+DOSE+' ml.');state.what='Watering';for(let t=0;t<1.5;t+=TICK){const d=DOSE*TICK/1.5;state.tank-=d;state.ml+=d;c.m=Math.min(1,c.m+.38*TICK/1.5);state.flow=1;for(const w of it.wets)w.wet=1;yield}state.flow=0;state.drinks++;c.thirsty=false}
 }
 yield* P3.arm(up,170)
}
function* refill(){
 state.what='Filling the tank';say('Filling its tank at the dish.');yield* walkTo([HX-6,-300]);const F=sim.feet.map(f=>f.slice(0,2)),b=leansFor({F},0)[0];if(!b)return
 state.terrain=true;yield* lift1(0,b);yield* takeWand();const M=P3.robotBase()
 let q=null,u=null;for(let r=0;r<44&&!q;r+=6)for(let a=0;a<360&&!q;a+=45){const p=[DISH[0]+r*Math.cos(a*D),DISH[1]+r*Math.sin(a*D)];q=wandAt(M,[...p,7]);u=q&&wandAt(M,[...p,34]);if(!u)q=null}
 if(q){yield* P3.armVia(u,220);yield* P3.arm(q,150);while(state.tank<TANK){state.tank=Math.min(TANK,state.tank+22*TICK);yield}state.refills++;yield* P3.arm(u,170)}
 yield* stowWand();yield* plant();yield* shiftTo([HX-6,-300]);state.terrain=false
}

// ---- the job
const STEPS=['Step into a lane, every foot on free soil','Pull the young weeds, lift off leaves and slugs','Back out in its own footprints, checking the soil and watering','Next lane, filling the tank when it runs low','Tell you what it left for you']
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
/** Shares the things to do out over the lanes: each to the first lane it can be reached from. */
function errands(){
 const Ls=planned(),todo=Ls.map(()=>({pick:[],probe:[]})),items=[]
 state.left=[]
 for(const s of sprouts()){
  if(s.hid)continue
  if(s.near){mark(s,'too close to a plant');continue}
  if(hold0(s.h,s.kind)>LIMIT*1.25){mark(s,'too big');continue}
  items.push({s,px:s.x,py:s.y})
 }
 for(const l of litter)if(l.state==='lies'&&!l.dead)items.push({l,px:l.x,py:l.y})
 let rest=items
 for(const L of Ls){if(!rest.length)break;const near=rest.filter(t=>Math.abs(t.py-L.y)<190),r=stops(L,near,canClaw,[0,1]);todo[L.j].pick=r.out;const done=new Set(r.out.flatMap(o=>o.got));rest=rest.filter(t=>!done.has(t))}
 for(const t of rest)if(t.s)mark(t.s,'out of reach')
 let dry=crops.filter((c,k)=>!c.gone&&c.spot)
 for(const L of Ls){const near=dry.filter(c=>c.y>L.y-60&&c.y-L.y<200).map(c=>{const p=besideOf(c,L.y);return p&&{c,px:p[0],py:p[1],wets:weeds.filter(w=>Math.hypot(w.x-c.x,w.y-c.y)<45)}}).filter(Boolean),r=stops(L,near,(M,i,x,y)=>canWand(M,x,y),[0]);todo[L.j].probe=r.out.sort((a,b)=>b.k-a.k);const done=new Set(r.out.flatMap(o=>o.got.map(t=>t.c)));dry=dry.filter(c=>!done.has(c))}
 state.unprobed=dry.length
 return todo
}
function* lane(L,todo){
 const deep=Math.max(0,...todo.pick.map(o=>o.k),...todo.probe.map(o=>o.k));if(!deep)return
 state.what='Walking to the lane';say('Walking to '+(L.j<ROWS?'the lane beside the '+CROPS[bed.kinds[L.j]].name.toLowerCase()+' row.':'the last lane.'));phase(L.j?3:0);yield* walkTo(L.S[0].b);yield* square(L)
 phase(0);say('Stepping into the lane. Each foot has its place on free soil before it is lifted.')
 for(const o of todo.pick.sort((a,b)=>a.k-b.k)){
  if(state.k!==o.k){state.what='Stepping between the plants';if(state.pulled||state.litter)say('On between the plants. '+(todo.pick.length-todo.pick.indexOf(o))+' more stop'+(todo.pick.length-todo.pick.indexOf(o)>1?'s':'')+' in this lane.');yield* goTo(o.k)}
  const live=o.got.filter(t=>t.s?(t.s.w?t.s.w.state==='grows':!t.s.c.gone):t.l.state==='lies');if(!live.length)continue
  phase(1);yield* lift1(o.i,o.b)
  for(const t of live.sort((a,b)=>a.px-b.px)){
   if(t.s){say(t.s.h>45?'A bigger one. Pulling as hard as its feet can hold.':'Nothing was planted here, so it is a weed. Pulling it while it is small.');yield* pull(o.i,t.s)}
   else if(!(yield* fetch(o.i,t.l)))say('The slug has crawled out of reach. Leaving it.')
  }
  yield* plant()
 }
 if(todo.probe.length){
  phase(2);yield* goTo(Math.max(state.k,todo.probe[0].k))
  for(const o of todo.probe){
   if(state.tank<DOSE){say('The tank is empty, so it goes straight out.');state.cut=(state.cut||0)+1;break}
   if(state.k!==o.k){state.what='Backing out';say('Backing out in its own footprints and checking the soil on the way.');yield* goTo(o.k)}
   yield* lift1(0,o.b);yield* takeWand();for(const t of o.got.sort((a,b)=>b.px-a.px))if(!t.c.gone)yield* probe(t);yield* stowWand();yield* plant()
  }
 }
 state.what='Backing out';say('Backing out. It never has to turn round between the rows.');yield* outOf()
}
function* job(){
 state.busy=true;yield* tidy();Object.assign(state,{time:0,steps:0,trod:0,bumped:0,bad:0,slip:0,snapped:0,pulled:0,wrong:0,litter:0,drinks:0,ml:0,probes:0,refills:0,cut:0});for(const w of weeds)w.why=''
 state.what='Planning';say('Working out where every foot can go.');while(!planSome(5))yield
 const todo=errands(),Ls=planned();let gave=0
 for(const L of Ls){if(state.tank<DOSE*4&&todo[L.j].probe.length)yield* refill();if(L.depth<120&&bed.lanes[L.j]>0)gave++;yield* lane(L,todo[L.j])}
 phase(4);state.what='Walking home';yield* walkTo([-330,-60]);state.busy=false;state.what='Done';phase(5);score()
 const yours=weeds.filter(w=>w.state==='grows'&&w.why),hid=weeds.filter(w=>w.state==='grows'&&!w.why&&!w.stump).length,by=k=>yours.filter(w=>w.why===k).length,why=[['too big','too big to pull'],['too strong','held on when it pulled'],['too close to a plant','too close to a plant to touch'],['out of reach','out of reach']].map(([k,t])=>by(k)?by(k)+' '+t:'').filter(Boolean).join(', ')
 say('Done in '+clock(state.time)+'. '+(state.pulled-state.wrong)+' weeds pulled'+(state.snapped?', '+state.snapped+' of them snapped off and will grow back':'')+'. '+(yours.length?'For you: '+why+'. ':'')+(hid?hid+' hidden under leaves or too small, which it did not see. ':'')+(state.wrong?state.wrong+' of your own seedlings had come up out of place and '+(state.wrong>1?'were':'was')+' pulled by mistake. ':'')+(state.drinks?state.drinks+(state.drinks>1?' dry plants':' dry plant')+' got a drink. ':'')+(gave?gave+(gave>1?' lanes were':' lane was')+' too tight to step into. ':'')+state.steps+' footsteps, '+(state.trod||'none')+' on a plant.')
}
/** Out of whatever a stopped routine left behind, back on four feet on the path. */
function* tidy(){yield* settle();yield* outOf();sim.order=null}
function* settle(){sim.order=[0,0,0];state.flow=0;state.force=0;if(state.hold)letGo(false);if(sim.arm){if(state.wand)yield* stowWand();yield* plant()}yield* mend()}
function* halt(){state.what='Stopping';yield* settle();sim.order=null;while(!P3.still())yield;state.busy=false;phase(-1);state.what='Stopped';say(state.lane?'Stopped, standing on four feet between the rows. Press Tend the garden and it backs out first and starts again.':'Stopped.')}
function* home_(){state.busy=true;state.what='Walking home';yield* tidy();yield* walkTo([-330,-60]);state.busy=false;state.what='Waiting'}

// ---- four weeks at a glance: the same weeds, with and without a small visit every day
const time={day:0,hist:[],run:null}
const big=l=>l.filter(w=>w.h>50).length
function score(first){if(first){time.a=null;time.hist=[]}drawChart()}
/** Two copies of the garden as numbers: one with a daily visit, one without. The picture shows the chosen one. */
function month(visit){
 clearPlans();const L=planned(),reach=(w,l)=>L.some(p=>Math.abs(w.y-p.y)<150&&w.x<p.depth+140)
 const copy=()=>weeds.filter(w=>w.state==='grows').map(w=>({src:w,x:w.x,y:w.y,age:w.age,sp:w.sp,q:w.q,tough:w.tough,h:w.h}))
 const A={weeds:copy(),m:crops.map(c=>c.m),pulled:0},B={weeds:copy(),m:crops.map(c=>c.m)}
 time.run={visit,A,B,t:0,reach};time.day=0;time.hist=[[big(A.weeds),big(B.weeds)]];state.what='28 days';say(visit?'Four weeks with a visit every day. The robot is not shown working here: the same rules are applied once a day.':'Four weeks with nobody weeding.')
}
function dayPass(){
 const {A,B,visit,reach}=time.run;time.day++
 const rain=rnd()<.09?R(.15,.5):0,fresh=[];for(let k=0,n=Math.floor(R(0,3));k<n;k++)fresh.push({x:R(30,BL-30),y:R(25,bed.W-25),age:0,sp:pick(['broad','grass','dandelion','broad','grass']),q:R(.8,1.2),tough:clamp(1+.25*gauss(),.5,1.8),h:0})
 for(const W of [A,B]){for(const f of fresh)if(!crops.some(c=>Math.hypot(c.x-f.x,c.y-f.y)<c.crown+8))W.weeds.push({...f});for(const w of W.weeds){w.age++;w.h=grown(w.age)*w.q}crops.forEach((c,k)=>{W.m[k]=clamp(W.m[k]-R(.03,.06)+rain,.03,.95)})}
 // the visit: everything it can see, reach and pull; two tanks of water for the driest
 A.weeds=A.weeds.filter(w=>{if(w.h<6||!reach(w)||crops.some(c=>!c.gone&&Math.hypot(c.tx-w.x,c.ty-w.y)<24))return true;const f=hold0(w.h,w.sp)*w.tough;if(f>LIMIT)return true;A.pulled++;if(rnd()<.03+.05*f){w.age=4;w.h=grown(4);return true}return false})
 crops.map((c,k)=>k).filter(k=>A.m[k]<DRY&&crops[k].kind!=='seedling').sort((p,q)=>A.m[p]-A.m[q]).slice(0,10).forEach(k=>{A.m[k]+=.38})
 time.hist.push([big(A.weeds),big(B.weeds)]);showMonth()
 if(time.day>=28){const a=time.hist[28],dry=m=>m.filter((v,k)=>v<.2&&crops[k].kind!=='seedling').length;say('After 28 days: '+a[0]+' weeds over 5 cm with a daily visit, '+a[1]+' without. Very dry plants: '+dry(A.m)+' with, '+dry(B.m)+' without. '+(visit?'':'Now press Tend the garden: most of these are too big for the robot.'));state.what='Day 28';time.run=null;clearPlans()}
}
function showMonth(){
 const W=time.run.visit?time.run.A:time.run.B;for(const w of weeds)if(!w.dead&&w.state==='grows')remove(w.parts);for(let k=weeds.length-1;k>=0;k--)if(weeds[k].state==='grows')weeds.splice(k,1)
 for(const v of W.weeds){const w=addWeed(v.x,v.y,v.age,v.sp);w.q=v.q;w.tough=v.tough;w.h=Math.max(1,v.h);showWeed(w)}
 crops.forEach((c,k)=>{c.m=W.m[k]});drawChart()
}
function drawChart(){
 const c=$('#chart');if(!live||!c)return;const d=Math.min(devicePixelRatio||1,2),w=c.clientWidth,h=c.clientHeight;if(!w)return;c.width=w*d;c.height=h*d;const g=c.getContext('2d');g.setTransform(d,0,0,d,0,0);g.clearRect(0,0,w,h)
 const H1=time.hist,top=Math.max(20,...H1.flat()),X=k=>30+k/28*(w-40),Y=v=>h-22-v/top*(h-36);g.font='12px system-ui';g.fillStyle='#8fa39b';g.strokeStyle='#2a3932';g.lineWidth=1
 for(const v of [0,Math.round(top/2),top]){g.beginPath();g.moveTo(30,Y(v));g.lineTo(w-10,Y(v));g.stroke();g.textAlign='right';g.fillText(v,25,Y(v)+4)}
 g.textAlign='center';for(const k of [0,7,14,21,28])g.fillText(k?'day '+k:'now',clamp(X(k),42,w-24),h-6)
 for(const [n,col] of [[1,'#e08a5c'],[0,'#86c5a4']]){g.strokeStyle=col;g.lineWidth=2.5;g.beginPath();H1.forEach((v,k)=>{k?g.lineTo(X(k),Y(v[n])):g.moveTo(X(k),Y(v[n]))});g.stroke()}
}

// ---- the parts the robot carries (none of them built): a small tank at the back of the tray, and the wand
const kit={}
function tools(){
 kit.tank=put(merge([roundBox([-55,-49,44],[-4,49,70],5,2),cylinder([-30,0,70],[-30,0,75],11,16)]),{color:'#dfe9ea',shine:.4});kit.level=put(box([-3.8,-44,0],[-3,44,1]),{color:'#4f9fc0',cast:false,shine:.4})
 const f=frames(0,QCR)[2],p=at(f,[92,0,5]);kit.fork=put(merge([box([p[0]-4,p[1]-4,69],[p[0]+4,p[1]+4,p[2]-3])]),{color:'#2b2f33'})
 kit.wand=put(merge([cylinder([48,0,5],[WAND-14,0,5],3.4,10),cylinder([WAND-16,0,5],[WAND-10,0,5],6,12)]),{color:'#2b2f33',shine:.2});kit.pins=put(merge([cylinder([WAND-12,-3,5],[WAND+4,-3,5],1,6),cylinder([WAND-12,3,5],[WAND+4,3,5],1,6)]),{color:'#d5d8da',shine:.8})
 kit.hose=put(tube([[0,0,0],[1,0,0],[2,0,0],[3,0,0],[4,0,0],[5,0,0],[6,0,0]],2,6),{color:'#6fa9b8',dynamic:true,shine:.3});kit.drip=put(cylinder([0,0,0],[0,0,14],1.6,6),{color:'#7cc4de',emit:.3,cast:false});kit.cradle=f
}
function showKit(){
 const B=P3.robotBase(),W=mul(B,state.wand?frames(0,sim.q[0])[2]:kit.cradle);for(const o of [kit.tank,kit.fork])o.model=B
 const L=mul(B,move(0,0,45));for(let k=0;k<3;k++)L[8+k]*=22*clamp(state.tank/TANK,.02,1);kit.level.model=L
 kit.wand.model=kit.pins.model=W;const a=at(B,[-30,0,75]),b=at(W,[50,0,8]),u=at(B,[-20,18,130]),pts=[];for(let k=0;k<7;k++){const t=k/6;pts.push([0,1,2].map(j=>(1-t)**2*a[j]+2*t*(1-t)*u[j]+t*t*b[j]))}
 if(live)refresh(kit.hose.mesh,tube(pts,2,6));kit.drip.visible=state.flow>0;if(state.flow){const t=at(W,[WAND-8,0,5]);kit.drip.model=move(t[0],t[1],t[2]-13)}
}

// ---- every tick
let n=0
const audit={on:true,claw:0,body:[]}
app.tick=dt=>{
 if(state.busy)state.time+=dt
 set.height=state.terrain?clamp(bodyZ(sim.feet)-bot.z,28,H):H
 if(state.terrain)for(let i=0;i<4;i++)if(state.air!==i)sim.feet[i][2]=ground(sim.feet[i][0],sim.feet[i][1])-bot.z
 if(state.hold){const t=state.hold,m=mul(clawM(t.arm),t.rel);for(const o of t.parts)if(o!==t.patch)o.model=m}
 for(const l of litter)if(l.kind==='slug'&&l.state==='lies'&&!l.dead&&!time.run){l.a+=gauss()*.6*dt*20;const d=DIR(l.a*D),x=l.x+d[0]*.35*dt,y=l.y+d[1]*.35*dt;if(x>30&&x<BL-30&&y>30&&y<bed.W-30){l.x=x;l.y=y}else l.a+=90*dt;if(n%24===0)showLitter(l)}
 if(++n%12===0){
  for(const t of [...weeds,...litter,...crops])if(t.fall&&!t.fall.slot&&t.dead){const m=t.parts[t.parts.length-1].model;const g=ground(m[12],m[13]);t.fall.v+=9810*dt*12;const z=Math.max(g+4,m[14]-t.fall.v*dt*12);for(const o of t.parts)if(o!==t.patch){o.model=o.model.slice();o.model[14]=z}if(z<=g+4)t.fall=null}
  if(sim.bad.some(b=>b))state.bad++
  if(state.lane){const b=bodyPose();for(const c of crops)if(!c.gone&&c.h>H-4&&!c.hit&&c.x>b[0]-70-c.crown&&c.x<b[0]+98+c.crown&&Math.abs(c.y-b[1])<76+c.crown*.7){c.hit=true;state.bumped++}}
 }
 falling(dt)
 if(time.run){time.run.t+=dt;if(time.run.t>.42){time.run.t=0;dayPass()}}
}
const report=()=>({seed:bed.seed,time:Math.round(state.time),what:state.what,busy:state.busy,steps:state.steps,trod:state.trod,bumped:state.bumped,bad:state.bad,weeds:weeds.filter(w=>w.state==='grows').length,pulled:state.pulled,snapped:state.snapped,slip:state.slip,wrong:state.wrong,litter:state.litter+'/'+litter.length,probes:state.probes,drinks:state.drinks,ml:Math.round(state.ml),refills:state.refills,depth:plans&&plans.map(p=>Math.round(p.depth)).join(),pose:sim.pose.map(Math.round),said:state.said})
const step=s=>{P3.skip(s);return report()}

// ---- the page
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
const VIEWS={Garden:{az:-116,el:19,dist:2750,at:[260,330,80]},'Between the rows':{az:-166,el:11,dist:1500,at:[330,430,60]},'From the side':{az:-90,el:14,dist:2700,at:[560,430,70]},'From above':{az:-90,el:86,dist:3300,at:[520,480,0]}}
const cam={follow:false,shown:0}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#wheels').setAttribute('aria-pressed',tracks.obj.visible)
 for(const [sel,on] of [['#speeds',t=>t==='×'+app.speed],['#rows',t=>t===layout]])document.querySelectorAll(sel+' button').forEach(b=>b.setAttribute('aria-pressed',on(b.textContent)))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function fresh(){P3.run(null);sim.arm=null;state.hold=null;state.wand=false;state.swing=null;state.air=null;state.lane=null;state.terrain=false;state.flow=0;tray.length=0;time.run=null;state.busy=false;Object.assign(state,{tank:TANK,time:0,steps:0,trod:0,pulled:0,litter:0,drinks:0,ml:0,wrong:0,what:'Waiting'});newGarden();P3.teleport(-330,-60,0);phase(-1);say('A new bed, with new weeds. Press Tend the garden.')}
function labels(){
 const big=weeds.find(w=>w.h>120),stray=crops.find(c=>c.stray),slug=litter.find(l=>l.kind==='slug')
 scene.labels=[...bed.kinds.map((k,j)=>({p:[BL-30,bed.rows[j],60],text:CROPS[k].name,dx:20,dy:-20})),{p:[DISH[0],DISH[1],10],text:'Water dish',dx:-90,dy:40},{p:()=>at(P3.robotBase(),[-30,0,72]),text:'Tank, 150 ml',dx:-130,dy:-50},{p:()=>at(mul(P3.robotBase(),state.wand?frames(0,sim.q[0])[2]:kit.cradle),TIP),text:'Watering wand with two pins',dx:40,dy:-70},...(big?[{p:()=>big.state==='grows'?[big.x,big.y,big.h]:null,text:'Old weed: too big to pull',dx:30,dy:-50}]:[]),...(slug?[{p:()=>slug.state==='lies'?[slug.x,slug.y,24]:null,text:'Slug',dx:24,dy:-30}]:[]),{p:[-440,1560,230],text:'Pots: too tall for its claw',dx:-60,dy:-60}]
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.follow=false;marks()});P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 P3.buttons('#rows',Object.keys(SPACE),n=>{layout=n;fresh();labels();marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 const follow=()=>{cam.follow=true;view.dist=Math.min(view.dist,1250);view.el=31;view.az=-38}
 $('#follow').onclick=()=>{if(cam.follow)cam.follow=false;else follow();marks()}
 $('#go').onclick=()=>{if(time.run)return;app.paused=false;if(!cam.follow)follow();marks();if(!state.busy)clearPlans();P3.run(job)}
 $('#stop').onclick=()=>{time.run=null;P3.run(halt)};$('#again').onclick=()=>{fresh();labels();marks()}
 const m=v=>()=>{if(state.busy){say('It is at work. Press Stop first.');return}app.paused=false;cam.follow=false;Object.assign(view,VIEWS.Garden,{at:VIEWS.Garden.at.slice()});marks();P3.run(function*(){yield* home_();month(v)})};$('#with').onclick=m(true);$('#without').onclick=m(false)
 $('#wheels').onclick=()=>{tracks.obj.visible=!tracks.obj.visible;if(tracks.obj.visible){if(!tracks.made)makeTracks();const w=wheeled();say('Red: where the wheels of a cart as wide as this robot would run in the same lanes. They would go over '+w.length+' plants.')}marks()}
 app.speed=2;phase(-1);labels();marks();say('Press Tend the garden.')
}
app.frame=dt=>{
 showKit();if(prints.dirty){prints.dirty=false;if(prints.I.length)refresh(prints.obj.mesh,{p:prints.P,i:prints.I});prints.obj.visible=prints.I.length>0}
 for(const c of crops)if(Math.abs(c.m-c.shown)>.02){c.shown=c.m;c.patch.paint(wetness(c.m))}
 if(cam.follow){const b=at(P3.robotBase(),[20,0,0]),k=1-Math.exp(-dt/.5);view.at=view.at.map((v,j)=>v+((j<2?b[j]:55)-v)*k)}
 if(performance.now()-cam.shown>200){cam.shown=performance.now();const left=weeds.filter(w=>w.state==='grows').length
  P3.stats([['Weeds pulled',state.pulled-state.wrong],['Weeds left',left],['Footsteps',state.steps],['Plants stepped on',state.trod],['Plants watered',state.drinks+' ('+Math.round(state.ml)+' ml)'],['Leaves and slugs',state.litter],time.run||time.day?['Day',time.day]:['Time',clock(state.time)],['Now',state.what]])}
}
app.overlay=fg=>{
 for(const w of weeds)if(w.state==='grows'&&w.why&&(scene.showLabels||!state.busy)){const p=P3.project([w.x,w.y,ground(w.x,w.y)+Math.min(w.h,60)*.5]);if(!p)continue;fg.strokeStyle='#fff';fg.lineWidth=4;fg.beginPath();fg.arc(p[0],p[1],11,0,7);fg.stroke();fg.strokeStyle='#e07a2e';fg.lineWidth=2.2;fg.beginPath();fg.arc(p[0],p[1],11,0,7);fg.stroke()}
 if(state.force>.4&&state.hold===null&&sim.arm){const p=P3.project(at(clawM(sim.arm.leg),GRIPP));if(p){fg.font='600 14px system-ui';const t=state.force.toFixed(1)+' N';fg.fillStyle='#ffffffe0';fg.fillRect(p[0]+16,p[1]-34,54,22);fg.fillStyle='#10261c';fg.fillText(t,p[0]+22,p[1]-22)}}
}
yard();tools();newGarden(live?undefined:1);P3.teleport(-330,-60,0)
Object.assign(view,VIEWS.Garden,{at:VIEWS.Garden.at.slice(),min:300,max:6000})
if(live){page();P3.start();const more=()=>{if(!state.lane&&!time.run)planSome(6);setTimeout(more,plans?400:20)};setTimeout(more,300)}
return {crops,weeds,litter,bed,state,report,step,job,halt,month,newGarden,planned,errands,sprouts,time,tray,wheeled,fresh,SPACE,view:VIEWS,cam,set layout(v){layout=v},_:{walkPlan,stands,margin,legAt,ground,clearPlans,HOME,FOFF,HX,leansFor,stops,canClaw,FAR}}
})()
