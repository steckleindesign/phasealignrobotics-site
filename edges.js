'use strict'
// Trimming the strips a lawn mower leaves: the lawn, its edges, every blade of grass in the strips, the cutter and the routine. Loaded after play3d.js.
// x east, y north, z up, mm. The robot stands facing an edge on three feet and swings a small guarded cutter with its left front leg, like a scythe.
// Grass is cut only where the cutter's head really passes, at the height it is really held.
const EDGES=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{},Q=live?DECOR:null,YD=live?DECOR_YARD:null
let seed=1
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const R=(a,b)=>a+(b-a)*rnd(),pick=a=>a[Math.floor(rnd()*a.length)],hyp=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]),DIR=a=>[Math.cos(a),Math.sin(a)]
function remove(list){for(const o of list){const k=scene.objects.indexOf(o);if(k>=0)scene.objects.splice(k,1);if(live){gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}}list.length=0}

// ---- the lawn and its edges
const X0=-1050,X1=1450,Y0=-700,Y1=700                      // paving south of Y0, wall at Y1
const TRIM=40,HEAD=18,GUARD=22,NEAR=120                    // cutting height, cutting radius of the round head, its radius with the guard, how near a thing may come
const WEEK=26                                              // how much grass grows in a week, mm
const lot={a:[0,0],tree:null,post:null,bed:null}
const ground0=(x,y)=>y<Y0?-3:3.2*Math.sin(x*.0052+lot.a[0])+2.6*Math.sin(y*.006+x*.002+lot.a[1])
bot.ground=(x,y)=>(y<Y0?-3:ground0(x,y))+state.up
const edges=[]
/** An edge: s runs along it, d is the distance out from it into the lawn. */
const straight=(name,label,o,t,n,L)=>({name,label,L,closed:false,at:(s,d)=>[o[0]+t[0]*s+n[0]*d,o[1]+t[1]*s+n[1]*d],n:()=>n})
const round=(name,label,c,r,a0,L,closed,out=1)=>({name,label,L,closed,r,c,at:(s,d)=>{const a=a0+s/r;return [c[0]+Math.cos(a)*(r+out*d),c[1]+Math.sin(a)*(r+out*d)]},n:s=>{const a=a0+s/r;return [Math.cos(a)*out,Math.sin(a)*out]}})
function layEdges(){
 const T=lot.tree,P=lot.post,B=lot.bed;edges.length=0
 edges.push(straight('path','the path',[lot.px,Y0],[1,0],[0,1],lot.pl),straight('wall','the wall',[lot.wx,Y1],[1,0],[0,-1],lot.wl),
  round('bed','the flower bed',B.c,B.r,Math.PI-lot.bl/2/B.r,lot.bl,false),round('tree','the tree',T.c,T.r,-1.2,2*Math.PI*T.r,true),round('post','the fence post',P.c,P.r,-1.2,2*Math.PI*P.r,true))
 edges.forEach((e,k)=>{e.k=k;e.open=k===0||k===2;e.cols=Math.ceil(e.L/10)})
}
// ---- grass: one blade is a bent strip with five points. The picture shows one blade where a real lawn has two or three.
const blades=[],meshes=[],cells=new Map(),key=(x,y)=>(Math.floor(x/30)+500)*2000+Math.floor(y/30)+500
const SHADES=['#6f9d42','#84b04f','#5c8a38'],NP=7,UC=[0,.5,1,1]                 // a cut blade ends flat
function write(b){
 const m=meshes[b.m],p=m.p,o=b.o*NP*3,h=b.h,H=Math.max(b.H,h),w=b.w/2,c=b.dx,s=b.dy,top=h*(b.flat&&!b.cut?.8:1)
 for(let k=0;k<4;k++){const u=b.cut?UC[k]:k/3,v=u*h/H,l=b.lean*v*v*H,z=b.z+top*(u-(b.cut?0:.10*b.lean*u*u)),q=k===3?0:w*(b.cut?1-.35*v:[1,.95,.72][k]),e=o+k*6;p[e]=b.x+c*l-s*q;p[e+1]=b.y+s*l+c*q;p[e+2]=z;if(k<3){p[e+3]=b.x+c*l+s*q;p[e+4]=b.y+s*l-c*q;p[e+5]=z}}
 m.dirty=true
}
const FACES=[0,1,2,1,3,2,2,3,4,3,5,4,4,5,6]
/** Which way the parts of a blade seem to face: its foot out of the sun, so that it is dark down there, its tip towards the sky. */
function shine(list){const s=scene.sun,l=Math.hypot(s[0],s[1])||1,x=-s[1]/l*.9,y=s[0]/l*.9,N=new Float32Array(list.length*NP*3);list.forEach((b,k)=>{const u=b.dx*.2,v=b.dy*.2;[[x*.22,y*.22,.9],[x*.22,y*.22,.9],[x*.1+u,y*.1+v,.95],[x*.1+u,y*.1+v,.95],[u,v,1],[u,v,1],[u,v,1]].forEach((n,j)=>N.set(n,(k*NP+j)*3))});return N}
function sow(){
 blades.length=0;cells.clear();meshes.length=0
 for(const e of edges){
  const base=meshes.length;for(let k=0;k<SHADES.length;k++)meshes.push({list:[],p:null,obj:null,dirty:true,col:SHADES[k]})
  e.blades=[];const wide=s=>58+12*Math.sin(s*.011+lot.a[0])+6*Math.sin(s*.03),tufts=[...Array(Math.round(e.L/170))].map(()=>[R(0,e.L),R(10,55),R(9,18)]),tall=[...Array(4)].map(()=>[R(0,e.L),R(60,160),R(10,45)])
  const n=Math.round(e.L*(e.closed?74+e.r*0:70)*.021)
  for(let k=0;k<n;k++){
   const s=R(0,e.L),d=2+rnd()**1.15*(wide(s)-2),q=e.at(s,d);if(e.closed&&rnd()>(1+d/e.r)/(1+70/e.r))continue
   const flat=tufts.some(t=>Math.hypot(s-t[0],d-t[1])<t[2]),bump=tall.reduce((m,t)=>m+t[2]*Math.exp(-(((s-t[0])/t[1])**2)),0),a=R(0,6.283)
   const b={e:e.k,s,d,x:q[0],y:q[1],z:ground0(q[0],q[1])-1,h:R(62,98)+bump-d*.25,lean:flat?R(.5,.8):R(.05,.42),dx:Math.cos(a),dy:Math.sin(a),w:R(3,4.6),flat,cut:false,seen:0,m:base+k%3}
   b.H=b.h;const m=meshes[b.m];b.o=m.list.length;m.list.push(b);blades.push(b);e.blades.push(b);const c=key(b.x,b.y);if(!cells.has(c))cells.set(c,[]);cells.get(c).push(b)
  }
 }
 for(const m of meshes){const I=[];m.p=new Float32Array(m.list.length*NP*3);m.list.forEach((b,k)=>{write(b);for(const f of FACES)I.push(f+k*NP)});m.obj=put({p:m.p,n:live?shine(m.list):null,i:I},{color:m.col,mat:'blade',cast:false,dynamic:true});perLot.push(m.obj)}
 tally()
}
// clippings: little pieces that fall where they were cut and stay there as mulch
const CLIPS=900,clips=[],clip={p:new Float32Array(CLIPS*15),n:0,obj:null,dirty:true}
function drop(b,l){const k=clip.n++%CLIPS;clips[k]={x:b.x+b.dx*4,y:b.y+b.dy*4,z:b.z+TRIM+l/2,v:0,a:R(0,6.3),l:Math.min(l,34)/2,w:b.w/2,tip:R(.6,1.5),d:[R(-14,14),R(-14,14)]}}
function fallClips(dt){for(let k=0;k<clips.length;k++){const c=clips[k];if(!c||c.v===null)continue;const g=ground0(c.x,c.y)+16;c.v+=dt*1800;c.z-=c.v*dt;c.x+=c.d[0]*dt;c.y+=c.d[1]*dt;c.tip*=1-dt*4;if(c.z<g){c.z=g;c.v=null}const d=DIR(c.a),u=Math.cos(c.tip),h=Math.sin(c.tip),o=k*15,p=clip.p,w=c.w*.9,y=c.l*.22;for(const [j,a,q,r] of [[0,-1,w,-y],[1,-1,-w,-y],[2,.05,w,y],[3,.05,-w,y],[4,1,0,-y]]){const e=o+j*3;p[e]=c.x+d[0]*c.l*a*u-d[1]*q;p[e+1]=c.y+d[1]*c.l*a*u+d[0]*q;p[e+2]=c.z+c.l*h*a+r}clip.dirty=true}}

// ---- how good it is
const score={m:0,even:0,left:0,total:0,cut:0}
const fine=b=>b.h<=TRIM+9
function tally(){
 let ok=0,done=0;for(const e of edges){const n=new Uint16Array(e.cols),g=new Uint16Array(e.cols);for(const b of e.blades){const c=Math.min(e.cols-1,b.s/10|0),f=fine(b);if(f)ok++;if(b.d<6&&!e.open)continue;n[c]++;if(f)g[c]++};e.done=0;for(let c=0;c<e.cols;c++)if(g[c]>=n[c]*.8)e.done+=Math.min(10,e.L-c*10);done+=e.done;}
 score.m=done/1000;score.total=edges.reduce((s,e)=>s+e.L,0)/1000;score.even=ok/blades.length;score.left=blades.length-ok
}

// ---- the garden around it
const perLot=[]
// what stays when there is a new garden: the house, the path, the borders and what is far away
function yard(){
 const first=scene.objects.length,north=e=>e[1]>Y1-15,south=e=>e[1]<-1640,west=e=>e[0]<-2700,east=e=>e[0]>2960
 YD.daylight({sun:[-.5,-.52,.86],sky:'#cfe0e4'});YD.backdrop({c:[100,-200],seed:6,clouds:8})
 YD.paving({x0:-2700,y0:-1600,x1:3000,y1:Y0-4,z:-3,w:115,l:230,pattern:'basket',colors:['#b3a48e','#a89884','#beb09b','#9d8f7e'],joint:'#6b6449',moss:.6,seed:4})
 YD.paving({x0:-2480,y0:Y0-4,x1:-1560,y1:170,z:-3,w:306,l:460,pattern:'grid',dir:'y',colors:['#beb5a4','#b1a897','#c8bfae'],moss:.7,seed:5})
 // the house: a high foot of bricks, boards above it, a door at the side path
 YD.house({at:[0,Y1+28,0],x0:-2700,x1:3000,h:2700,color:'#dfe3dc',plinth:668,seed:5,hide:north,pipe:2820,brick:{colors:['#a4604a','#b0705a','#955242','#b98069','#8b5648']},openings:[{kind:'door',x:-2020,z:302,w:900,h:2060,color:'#b88a3e'},{x:-260,z:1010,w:980,h:1200,shutters:'#55707c'},{x:1540,z:1010,w:980,h:1200,shutters:'#55707c'}]})
 YD.steps({at:[-2020,Y1+6,-3],w:1000,n:2,d:270,h:152,hide:north,cast:false});YD.lantern({at:[-1440,Y1+8,1760],hide:north,on:true});YD.hoseReel({at:[2420,Y1-8,820],drop:820,hide:north})
 YD.bench({at:[2380,430,0],turn:0,w:1100,hide:north});Q.plant({at:[-1440,560,-3],h:820,r:125,kind:'olive',color:'#b9b2a4',potMat:'ceramic',seed:5});Q.plant({at:[-2580,60,-3],h:420,r:110,kind:'fern',seed:3});YD.wateringCan({at:[-1480,250,-3],turn:-35,color:'#8a9a7a'})
 // beyond the path: a strip of lawn, lavender, a white fence and the neighbours' trees
 YD.turf({x0:-2700,y0:-2650,x1:3000,y1:-1600,z:()=>-2,step:190,color:'#546f37'});YD.grass({x0:-2700,y0:-2620,x1:3000,y1:-1602,n:15000,h:[20,38],w:[3,4.6],seed:6})
 YD.flora([...Array(15)].map((_,k)=>[['lavender','fescue','lavender','salvia'][k%4],-2350+k*350,-1760+20*Math.sin(k*3),-2,{h:[280,210,250,340][k%4]}]),{seed:3,hide:south,cast:false})
 YD.fence({from:[-2700,-2640],to:[3000,-2640],style:'picket',paint:true,color:'#f3efe4',h:780,hide:south,cast:false});YD.fence({from:[3010,-2640],to:[3010,Y1],h:1080,color:'#a18a70',seed:3,hide:east})
 YD.hedge({x0:-3160,y0:-2650,x1:-2720,y1:1300,h:1000,s:56,seed:7,hide:west,cast:false})
 YD.farTrees({list:[[-1900,-4600,3000,1000],[300,-5200,3400,1150],[2400,-4500,2800,900],[4300,-1500,3200,1050],[4600,500,3500,1150],[-4500,-1400,3300,1100],[-4700,900,3000,1000]],seed:4,hide:e=>e[1]<-2700||e[0]>3300||e[0]<-3300})
 YD.pack(first)
}
/** What is laid out anew with each garden: the lawn, the flower bed, the tree and the post. */
function build(){
 if(!live)return
 const first=scene.objects.length,{tree:T,post:P,bed:B}=lot,sd=lot.seed%9973+1,q=Q.randoms(sd),far=(x,y,c,r)=>hyp([x,y],c)>r
 const half=lot.bl/2/B.r+.03,offBed=(x,y)=>{const d=hyp([x,y],B.c);return d>B.r+56||(d>B.r+3&&Math.abs(Math.PI-Math.abs(Math.atan2(y-B.c[1],x-B.c[0])))>half)},clear=(x,y)=>far(x,y,T.c,T.r+56)&&far(x,y,P.c,P.r+56)&&offBed(x,y)&&(y>Y0+58||x<lot.px-20||x>lot.px+lot.pl+20)&&(y<Y1-58||x<lot.wx-20||x>lot.wx+lot.wl+20)
 // the lawn: soil and thatch, its cut edge along the path, short mown blades
 YD.turf({x0:-1560,y0:Y0,x1:3000,y1:Y1+10,z:(x,y)=>ground0(x,Math.max(y,Y0))-.5,step:70,color:'#546f37'});YD.turf({x0:-2700,y0:Y0-4,x1:-2480,y1:Y1+10,z:()=>-2,step:200,color:'#546f37'});YD.turf({x0:-2480,y0:160,x1:-1560,y1:Y1+10,z:()=>-2,step:200,color:'#546f37'})
 {const p=[],i=[];for(let k=0;k<=64;k++){const x=-1560+k*71.25;p.push(x,Y0,ground0(x,Y0)-1.4,x,Y0-5,-30);if(k){const o=2*k-2;i.push(o,o+1,o+2,o+1,o+3,o+2)}}put({p,i},{color:'#6b5338',mat:'earth',cast:false})}
 YD.grass({x0:-1560,y0:Y0+2,x1:3000,y1:Y1-3,n:40000,z:ground0,where:(x,y)=>clear(x,y)?(x>1900?.6:1):0,h:[24,42],w:[2.8,4.4],seed:sd,patch:300});YD.grass({x0:-2700,y0:190,x1:-1560,y1:Y1-3,n:3500,h:[24,42],w:[3,4.6],where:(x,y)=>Math.abs(x+2020)<520?0:1,seed:sd+1})
 YD.fineGrass({x0:-1300,y0:Y0+2,x1:1300,y1:Y1-3,n:26000,z:ground0,where:(x,y)=>clear(x,y)?1:0,h:[20,38],w:[2.4,3.6],bent:.15,tile:1300,near:4400,seed:sd+2});YD.lawnFlowers({x0:-1500,y0:Y0+80,x1:2900,y1:Y1-80,z:(x,y)=>ground0(x,y)+8,where:(x,y)=>clear(x,y)?1:0,clover:7,daisies:46,seed:sd+3})
 // the flower bed: a ring of bricks on edge, soil, low plants outside and high ones in the middle
 {const E=[[],[],[]],n=Math.round(2*Math.PI*(B.r-28)/112);for(let k=0;k<n;k++){const a=k/n*2*Math.PI,x=B.c[0]+Math.cos(a)*(B.r-27),y=B.c[1]+Math.sin(a)*(B.r-27);if(y<Y0+20||y>Y1-20)continue;E[Math.floor(q()*3)].push(P3.moved(roundBox([-26,-53,-12],[25,53,34-q()*2],5,2),mul(move(x,y,0),turnZ(a/D+(q()-.5)*1.6))))}E.forEach((g,k)=>g.length&&put(merge(g),{color:['#b98e72','#a87a60','#c49d82'][k],mat:'brick'}))
  put(Q.sheet(56,10,(u,v)=>{const a=u*2*Math.PI,r=(B.r-48)*(1-v),x=B.c[0]+Math.cos(a)*r,y=clamp(B.c[1]+Math.sin(a)*r,Y0+2,Y1-2);return [x,y,17+26*Math.min(1,v*3)+(v<.99&&v>.01?9*(YD.noise(x/55,y/55)-.5):0)]}),{color:'#5d4433',mat:'earth',cast:false});YD.clods({x0:B.c[0]-B.r,y0:Y0+10,x1:B.c[0]+B.r,y1:Y1-10,z:(x,y)=>17+26*Math.min(1,Math.max(0,1-hyp([x,y],B.c)/(B.r-48))*3),n:700,r:[3,9],color:'#584030',where:(x,y)=>!far(x,y,B.c,B.r-60)})
  const L=[],ring_=(r,step,kinds,z)=>{const n=Math.round(6.283*r/step);for(let k=0;k<n;k++){const a=(k+.3*q())/n*6.283,x=B.c[0]+Math.cos(a)*r,y=B.c[1]+Math.sin(a)*r;if(y<Y0+90||y>Y1-90)continue;const [f,o]=kinds[k%kinds.length];L.push([f,x+(q()-.5)*24,y+(q()-.5)*24,z,o])}}
  ring_(B.r-128,165,[['lavender',{h:185}],['hosta',{h:120}],['daisy',{h:170}],['fescue',{h:150}],['marigold',{r:52}]],24);ring_(B.r-275,185,[['tulip',{h:250,color:'#d8506a'}],['daisy',{h:240}],['salvia',{h:270}],['tulip',{h:260,color:'#eeb23c'}]],36);ring_(B.r-430,240,[['rose',{h:380,color:'#dd7f8e'}],['salvia',{h:360,color:'#7f62b4'}],['rose',{h:360,color:'#f0d2b4'}]],42);YD.flora(L,{seed:sd+4})}
 // the tree and the post, no wider at the ground than the robot's plan has them
 YD.tree({at:T.c,r:T.r*.86,flare:1.16,h:1500,R:850,H:1050,leaves:5200,s:80,top:1240,seed:sd%50+1,color:'#7b6551'})
 Q.piece({at:[...P.c,0]},to=>{const w=Q.wood('#9a8062',Q.Z,'board');to(w,Q.lathe(0,0,[[P.r,-10],[P.r,700],[P.r-3,714],[P.r-12,720],[0,720]],26));to(Q.M.steel,...[250,268].map(z=>P3.ring([0,0,z],P.r+.4,1.5,[0,0,1],26)),...[-1,1].map(s=>Q.disc(s*48,-34,721,5,10)));to(Q.wood('#8a7054',Q.X,'board'),roundBox([-68,-60,718],[68,60,726],2,1));YD.nestBox(to,0,0,726,{h:122})})
 YD.pack(first);perLot.push(...scene.objects.slice(first))
}
function newLot(s){
 seed=s??Math.floor(Math.random()*2**31);lot.seed=seed;remove(perLot);clips.length=0;clip.n=0;clip.p.fill(0)
 lot.a=[R(0,6.3),R(0,6.3)];lot.tree={c:[R(-640,-470),R(-60,140)],r:R(82,112)};lot.post={c:[R(140,290),R(-20,170)],r:R(34,46)};lot.bed={c:[R(1330,1400),R(-90,90)],r:R(600,660)}
 lot.pl=Math.round(R(70,95))*10;lot.px=R(-860,-560);lot.wl=Math.round(R(70,95))*10;lot.wx=R(-860,-480);lot.bl=Math.round(R(70,90))*10
 layEdges();build();clip.obj=put({p:clip.p,n:live?new Float32Array(CLIPS*15).map((_,k)=>[.25,.1,1][k%3]):null,i:[...Array(CLIPS).keys()].flatMap(k=>[0,1,2,1,3,2,2,3,4].map(f=>f+k*5))},{color:'#a3c566',mat:'blade',cast:false,dynamic:true});perLot.push(clip.obj);sow();spots()
}
function growWeek(){for(const b of blades){const g=WEEK*R(.6,1.35);b.h+=g;b.H=Math.max(b.H,b.h);b.cut=b.cut&&b.h<TRIM+4;if(b.cut===false&&b.lean<.1)b.lean=R(.05,.4);b.flat=b.flat||rnd()<.02;b.seen=0;write(b)}for(const s of stances)s.done=false;tally()}

// ---- the cutter: a round head with a comb round its front. Gaps of 5 mm between the guard's fingers, the blade behind them.
const E=125,TIP=[E,0,4],LEVEL=-40,TILT=11,QCR=[40,112,-72,15],QCO=[40,112,-72,42],QUP=[40,98,-56,15]
const LF=mul(move(...TIP),lift(-LEVEL)),kit={on:false,held:false,phase:0,spin:0,parts:[]}
function tools(){
 const add=(g,o,m=LF)=>{const x=put(g,o);x.local=m;kit.parts.push(x);return x},f=[];for(let k=0;k<13;k++){const a=(k-6)*.262,d=DIR(a);f.push(tube([[d[0]*11,d[1]*11,3],[d[0]*(GUARD-1),d[1]*(GUARD-1),2.2],[d[0]*(GUARD-1),d[1]*(GUARD-1),-2.2],[d[0]*11,d[1]*11,-3]],.75,5))}
 add(merge([cylinder([0,0,3],[0,0,13],14,22),cylinder([0,0,-6],[0,0,-3],12,18),...f]),{color:'#e8892f',mat:'gloss',rough:.42})
 const t=[];for(let k=0;k<15;k++){const a=(k-7)*.24,d=DIR(a),s=[-d[1],d[0]];t.push({p:[d[0]*8-s[0]*3,d[1]*8-s[1]*3,.6,d[0]*8+s[0]*3,d[1]*8+s[1]*3,.6,d[0]*HEAD,d[1]*HEAD,.6,d[0]*8-s[0]*3,d[1]*8-s[1]*3,-.6,d[0]*8+s[0]*3,d[1]*8+s[1]*3,-.6,d[0]*HEAD,d[1]*HEAD,-.6],i:[0,1,2,3,5,4]})}
 kit.blade=add(merge([cylinder([0,0,-1],[0,0,1],9,16),...t]),{color:'#cfd4d6',mat:'steel'})
 add(merge([tube([[48,0,5],[88,0,7],[E-14,0,9]],6.5,10),roundBox([72,-10,-3],[104,10,17],5,2)]),{color:'#33383b',mat:'plastic'},P3.ONE);kit.lamp=add(cushion([88,0,19],[4,4,3],1,1,7),{color:'#4ad07f',emit:.9,cast:false},P3.ONE)
 const q=at(frames(0,QCR)[2],[86,0,5]);kit.fork=put(merge([box([q[0]-5,q[1]-5,45],[q[0]+5,q[1]+5,q[2]-7])]),{color:'#33383b',mat:'plastic'});kit.cradle=frames(0,QCR)[2]
}
function showKit(dt){
 const B=P3.robotBase(),W=mul(B,kit.held?frames(0,sim.q[0])[2]:kit.cradle);kit.fork.model=B
 kit.spin+=((kit.on?1:0)-kit.spin)*(kit.on?.2:1);if(kit.on)kit.phase+=dt*63
 for(const o of kit.parts)o.model=mul(W,o===kit.blade?mul(o.local,turnZ(7*Math.sin(kit.phase))):o.local)
 const c=kit.on?'#4ad07f':state.alarm?'#ff3b2f':'#8a9490';if(kit.lamp.color!==c)kit.lamp.paint(c)
}
/** Where the head is, and what it cuts there in this instant. */
const headAt=()=>at(mul(P3.robotBase(),frames(0,sim.q[0])[2]),TIP)
let passNo=1,hard=.6
function mow(dt){
 kit.load=0;if(!kit.on||!kit.held)return
 const h=headAt(),cx=Math.floor(h[0]/30),cy=Math.floor(h[1]/30)
 for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++){
  const c=cells.get((cx+i+500)*2000+cy+j+500);if(!c)continue
  for(const b of c){
   const z=h[2]-b.z;if(b.h<=z+1.5)continue;const t=Math.min(1,z/b.H),l=b.lean*t*t*b.H,x=b.x+b.dx*l-h[0],y=b.y+b.dy*l-h[1];if(x*x+y*y>HEAD*HEAD||z<6)continue
   if(b.seen===passNo)continue;if(!b.cut&&rnd()<(b.flat?hard:.025)){b.seen=passNo;continue}                          // slipped past the comb: lying flat, or bent away
   const was=b.h;b.h=z+R(-1.5,2);b.cut=true;write(b);if(was-b.h>5){score.cut++;kit.load++;state.joule+=.009*LEAVES}if(was-b.h>7)drop(b,was-b.h)
  }
 }
}
const LEAVES=2.5                                           // real leaves for each blade drawn

// ---- standing places along the edges
const HX=79,HY=63.8,REACH=123,SIDE=20,PITCH=150,HOME=legs.map((_,i)=>home(i)),H=40
const stances=[]
function spots(){
 stances.length=0
 for(const e of edges){
  const n=Math.max(1,Math.ceil((e.L-(e.closed?0:16))/(e.closed?165*e.r/(e.r+55):e.r?140:PITCH)))
  for(let k=0;k<n;k++){const s=(k+.5)/n*e.L,nn=e.n(s),a=Math.atan2(-nn[1],-nn[0])/D,p=e.at(s,33),l=[-Math.sin(a*D),Math.cos(a*D)];stances.push({e:e.k,k,s,half:e.L/n/2+7,pose:[p[0]+nn[0]*(REACH+HX)-l[0]*(HY-SIDE),p[1]+nn[1]*(REACH+HX)-l[1]*(HY-SIDE),a],done:false,skips:0})}
 }
}
const memo=new Map(),margin=(F,i,c)=>{const p=F.filter((_,k)=>k!==i),o=(a,b,d)=>(b[0]-a[0])*(d[1]-a[1])-(b[1]-a[1])*(d[0]-a[0]),s=Math.sign(o(p[0],p[1],p[2]))||1;let m=1e9;for(let k=0;k<3;k++)m=Math.min(m,s*o(p[k],p[(k+1)%3],c)/hyp(p[k],p[(k+1)%3]));return m}
const SPOTS=[];for(let x=-32;x<=32;x+=8)for(let y=-32;y<=16;y+=8)SPOTS.push([x,y])
/** Places the body can lean to, over the three feet that stay down (body frame), with every leg inside its limits. */
function leans(){const F=sim.feet.map(f=>toBody(sim.pose,f)),c=[0,1].map(k=>(F[1][k]+F[2][k]+F[3][k])/3);return SPOTS.map(v=>[v[0],v[1]]).filter(v=>margin(F,0,v)>=13&&F.every((f,i)=>i===0||allowed(i,place(i,[f[0]-v[0],f[1]-v[1],-H]))))}
/** Joints that hold the head at a point with the cutter level to within a few degrees. */
function hold(M,w,tilt=TILT,near=null){const far=q=>near?Math.max(...q.map((v,k)=>Math.abs(v-near[k]))):Math.abs(P3.pitch(q)-LEVEL);const p=back(M,w);let best=null;for(const bend of [-1,1]){const q=solve(0,p,TIP,bend,15);if(q&&allowed(0,q)&&Math.abs(P3.pitch(q)-LEVEL)<=tilt&&(!best||far(q)<far(best)))best=q}return best}
const lawnZ=(x,y)=>ground0(x,y)+TRIM
/** One swing along the edge at distance d: the body lean that reaches most of it, and the joints all the way along. */
function swath(st,d,list){
 const e=edges[st.e],n=Math.ceil(st.half/5);let best=null
 for(const v of list){const o=toWorld(sim.pose,v),M=mul(move(o[0],o[1],H+bot.z),turnZ(sim.pose[2])),q=[];for(let k=-n;k<=n;k++){const s=st.s+k/n*st.half,w=e.at(e.closed?s:clamp(s,4,e.L-4),d);q.push(hold(M,[w[0],w[1],lawnZ(...w)]))}
  let a=0,run=[0,0];for(let k=0;k<=q.length;k++)if(!q[k]){if(k-a>run[1]-run[0])run=[a,k];a=k+1}
  const len=run[1]-run[0],sc=len-.05*Math.hypot(...v);if(len>3&&(!best||sc>best.sc))best={v,q:q.slice(...run),d,u:[...Array(len)].map((_,k)=>(run[0]+k-n)/n*st.half),sc,full:len/q.length}}
 return best
}

// ---- things in the way
const guest={kind:null,x:0,y:0,vx:0,vy:0,r:0,objs:{},t:0,dist:1e9}
const KINDS={ball:{r:52,name:'a toy ball'},hand:{r:46,name:'a hand'},hedgehog:{r:62,name:'a hedgehog'}}
function guests(){
 const hide=o=>{o.visible=false;return o}
 if(!live){guest.objs.ball=[put(null)];guest.objs.hand=[put(null)];guest.objs.hedgehog=[put(null)];for(const k in guest.objs)guest.objs[k].forEach(hide);return}
 const add=(k,g,o)=>(guest.objs[k]=guest.objs[k]||[]).push(hide(put(g,o)))
 /** A round body along a line of points; r: [half width, half height] at each. */
 const loft=(L,r,seg=16)=>{const p=[],i=[],n=[];L.forEach((c,k)=>{const d=P3.norm(P3.sub(L[Math.min(k+1,L.length-1)],L[Math.max(k-1,0)])),s=P3.norm(P3.cross([0,0,1],d)),u=P3.cross(d,s);for(let j=0;j<seg;j++){const a=j/seg*6.2832,x=Math.cos(a)*r[k][0],y=Math.sin(a)*r[k][1];for(let e=0;e<3;e++)p.push(c[e]+s[e]*x+u[e]*y)}if(k)for(let j=0;j<seg;j++){const a=(k-1)*seg+j,b=(k-1)*seg+(j+1)%seg;i.push(a,b,b+seg,a,b+seg,a+seg)}});return {p,i,n:P3.normals(p,i)}}
 // a toy ball of six coloured panels, 104 across
 {const wedge=k=>{const p=[],n=[],i=[],m=8,h=20;for(let a=0;a<=m;a++)for(let b=0;b<=h;b++){const u=(k+a/m)*Math.PI/3,v=b/h*Math.PI,s=52-.7*Math.exp(-((Math.min(a,m-a)*1.6)**2)),d=[Math.sin(v)*Math.cos(u),Math.sin(v)*Math.sin(u),Math.cos(v)];p.push(d[0]*s,d[1]*s,52+d[2]*s);n.push(...d);if(a&&b){const o=(a-1)*(h+1)+b-1;i.push(o,o+1,o+h+2,o,o+h+2,o+h+1)}}return {p,n,i}},O={mat:'gloss',rough:.32};add('ball',merge([wedge(0),wedge(3)]),{color:'#d2473a',...O});add('ball',merge([wedge(1),wedge(4)]),{color:'#f5ead0',...O});add('ball',merge([wedge(2),wedge(5)]),{color:'#3f7f9c',...O});add('ball',merge([Q.lathe(0,0,[[0,103.8],[8,103.4],[9,102.4]],18),Q.lathe(0,0,[[9,1.6],[8,.6],[0,.2]],18)]),{color:'#f5ead0',...O})}
 // a hand that reaches in, palm down, with a sleeve
 {const f=(y,l,w,z)=>loft([[22,y*.86,z],[34,y,z+3],[34+l*.40,y*1.10,z+4],[34+l*.70,y*1.15,z-3],[34+l*.93,y*1.17,z-11],[34+l*.995,y*1.175,z-13],[34+l*1.02,y*1.175,z-13.6]],[[w*1.1,w*.9],[w*1.1,w],[w*.98,w*.92],[w*.95,w*.86],[w*.80,w*.70],[w*.46,w*.42],[.4,.4]],12),nail=(y,l,w,z)=>P3.moved(cushion([0,0,0],[w*.62,w*.5,1.2],.8,.9,7),mul(move(34+l*.86,y*1.165,z-7.6+w*.70),lift(34)))
  const F=[[-27,47,8.6,23],[-9.5,58,9.2,24.5],[9,55,9,24],[26,41,7.8,22]];add('hand',merge([loft([[-120,0,81],[-80,0,55],[-52,0,36],[-34,0,28],[-14,0,25],[8,0,24],[26,0,23],[36,0,22],[41,0,21]],[[25,21],[24,19],[25,17],[30,16.5],[37,16],[40,15.5],[39,13],[33,9],[14,4]],22),...F.map(a=>f(...a)),loft([[-34,-18,25],[-16,-34,23],[2,-46,19],[18,-54,15],[30,-58,12],[35,-60,11]],[[13,12],[12.5,11.5],[10.5,10],[9.5,8.6],[6.5,6],[.4,.4]],12)]),{color:'#cf9a7a',mat:'skin'})
  add('hand',merge(F.map(a=>nail(...a))),{color:'#e8bfa8',mat:'gloss',rough:.4});const n=16,L=[],r=[];for(let k=0;k<=n;k++){const u=k/n,w=1+.045*Math.sin(k*2.3)+.03*Math.sin(k*4.1);L.push([-112-220*u,0,80+200*u]);r.push([(33+7*u)*w,(30+8*u)*w])}add('hand',loft(L,r,22),{color:'#4c6c86',mat:'linen'});add('hand',loft([[-106,0,74.5],[-108,0,76],[-126,0,92],[-130,0,96],[-131,0,97]],[[30,27],[34.5,31.5],[35.5,32.5],[34.5,31.5],[31,28]],22),{color:'#40596f',mat:'linen'})}
 // a hedgehog: 124 long, a coat of spines, a pointed face
 {const sp=[[],[]];for(let k=0;k<620;k++){const a=k*2.39996,t=Math.acos(1-(k+.5)/620*1.02),n=[Math.sin(t)*Math.cos(a),Math.sin(t)*Math.sin(a),Math.cos(t)];if(n[0]>.66+.1*Math.sin(k))continue;const b=[n[0]*54,n[1]*42,13+n[2]*41],d=P3.norm([n[0]-.42+.3*(rnd()-.5),n[1]+.3*(rnd()-.5),n[2]+.12]),s=P3.norm(P3.cross(d,[0,0,1])),u=P3.cross(s,d),w=1.5,l=15+4*rnd(),p=[];for(let j=0;j<3;j++){const q=j*2.094,x=Math.cos(q)*w,y=Math.sin(q)*w;p.push(b[0]+s[0]*x+u[0]*y,b[1]+s[1]*x+u[1]*y,b[2]+s[2]*x+u[2]*y)}p.push(b[0]+d[0]*l,b[1]+d[1]*l,b[2]+d[2]*l);sp[k%2].push({p,i:[0,1,3,1,2,3,2,0,3]})}
  add('hedgehog',cushion([0,0,14],[55,43,40],1,1,16),{color:'#54402f',mat:'fur'});sp.forEach((g,k)=>add('hedgehog',merge(g),{color:['#a48d6d','#7a6449'][k],mat:'flat'}));add('hedgehog',merge([loft([[34,0,20],[48,0,19.5],[60,0,18],[70,0,16.5],[79,0,16],[84,0,16.4],[86,0,16.6]],[[30,24],[27,21],[20,17],[12.5,11.5],[7,7],[4,4],[.3,.3]],16),...[-1,1].map(s=>cushion([50,s*20,35],[3.5,6.5,7],.9,1,7)),...[[38,24],[38,-24],[-30,24],[-30,-24]].map(([x,y])=>cushion([x,y,2.5],[10,6,4],.9,.9,6))]),{color:'#b89a7c',mat:'fur'});add('hedgehog',merge([cushion([86,0,17.5],[4,4.2,3.6],1,1,8),...[-1,1].map(s=>cushion([66,s*12.5,25],[2.9,2.9,2.9],1,1,8))]),{color:'#1b1715',mat:'gloss',rough:.15})}
}
function invite(kind,x,y){
 for(const k in guest.objs)for(const o of guest.objs[k])o.visible=k===kind
 guest.kind=kind;guest.t=0;if(!kind)return;guest.r=KINDS[kind].r
 const h=kit.held?headAt():[...toWorld(sim.pose,[240,60]),0],e=state.st?edges[state.st.e].n(state.st.s):[0,1],side=[-e[1],e[0]],aim=x===undefined
 if(aim){const s=rnd()<.5?-1:1,go=kind==='hand'?.3:0;const from=[h[0]+side[0]*s*430+e[0]*(60+go*300),h[1]+side[1]*s*430+e[1]*(60+go*300)];x=from[0];y=clamp(from[1],Y0-200,Y1-guest.r-4);const d=hyp([x,y],h),end=d-guest.r-(kind==='hedgehog'?70:55),v=kind==='ball'?Math.sqrt(2*150*end):kind==='hand'?130:55;guest.vx=(h[0]-x)/d*v;guest.vy=(h[1]-y)/d*v;guest.go=end}
 else guest.vx=guest.vy=guest.go=0
 guest.x=x;guest.y=y;guest.a=Math.atan2(guest.vy||0,guest.vx||1)/D;guest.roll=0;guest.near=1e9
}
function moveGuest(dt){
 if(!guest.kind)return;guest.t+=dt;let v=Math.hypot(guest.vx,guest.vy)
 if(v>0&&!guest.drag){const st=Math.min(v*dt,guest.go);guest.x+=guest.vx/v*st;guest.y+=guest.vy/v*st;guest.go-=st;guest.roll+=st;if(guest.kind==='ball'){const n=Math.max(0,v-150*dt);guest.vx*=n/v;guest.vy*=n/v}if(guest.go<=.5)guest.vx=guest.vy=0}
 if(guest.kind==='hedgehog'&&!guest.drag&&!v&&guest.t>11){guest.leaving=true;const a=(guest.a+180)*D;guest.a+=180;guest.vx=Math.cos(a)*60;guest.vy=Math.sin(a)*60;guest.go=900;guest.t=-1e3}
 if(guest.kind==='hedgehog'&&guest.t<0&&guest.go<=1)invite(null)
 if(guest.kind==='hand'&&!guest.drag&&guest.t>9)invite(null)
 if(guest.kind){const m=mul(move(guest.x,guest.y,Math.max(-3,ground0(guest.x,guest.y))),turnZ(guest.a));for(const o of guest.objs[guest.kind])o.model=guest.kind==='ball'?mul(mul(m,move(0,0,52)),mul(lift(-guest.roll/52/D),move(0,0,-52))):m}
}
/** How far the nearest thing that is not grass is from the guard, in mm. */
const gapTo=p=>{if(!guest.kind)return 1e9;let g=Math.hypot(guest.x-p[0],guest.y-p[1])-guest.r-GUARD;if(guest.kind==='hand'){const d=DIR(guest.a*D),t=clamp(-((p[0]-guest.x)*d[0]+(p[1]-guest.y)*d[1]),30,330);g=Math.min(g,Math.hypot(guest.x-d[0]*t-p[0],guest.y-d[1]*t-p[1])-38-GUARD)}return g}

// ---- the safety watch: runs every tick, before anything else
const state={busy:false,time:0,what:'Waiting',said:'',stage:-1,st:null,alarm:null,stops:0,last:null,up:0,lifted:0,dark:false,first:null,joule:0,cutTime:0,again:0}
const say=t=>{if(state.said!==t){state.said=t;const e=$('#task');if(e)e.textContent=t}}
function stopBlade(why){if(kit.on||(kit.held&&!state.alarm)){if(kit.on)state.stops++;state.last={why,gap:guest.kind?Math.round(gapTo(headAt())):null,ran:kit.on};kit.on=false}state.alarm=why}
function watch(dt){
 if(state.lifted){const T=state.liftT=(state.liftT||0)+dt,u=T<1?T:T<3.2?1:Math.max(0,4.2-T);state.up=130*u*u*(3-2*u);sim.tilt=[9*u,6*u];if(T>.02)stopBlade('lifted');if(T>4.2){state.lifted=0;state.liftT=0;state.up=0;sim.tilt=[0,0]}}
 if(state.dark&&kit.on)stopBlade('dark')
 if(kit.held&&guest.kind){const g=gapTo(headAt());guest.near=Math.min(guest.near,g);if(g<NEAR){stopBlade(guest.kind)}else if(state.alarm===guest.kind&&g>NEAR+25)state.alarm=null}
 else if(state.alarm&&state.alarm in KINDS)state.alarm=null
}
const clearNow=()=>!state.alarm

// ---- moving about: a coarse grid of the lawn, kept clear of the tree, the post, the bed and the wall
const G=70,NX=Math.ceil((X1-X0)/G),NY=Math.ceil((Y1-Y0+500)/G),cell=p=>[clamp(Math.round((p[0]-X0)/G),0,NX),clamp(Math.round((p[1]-Y0+400)/G),0,NY)],spot=c=>[X0+c[0]*G,Y0-400+c[1]*G]
const open=(p,r=178)=>p[1]<Y1-r-12&&hyp(p,lot.tree.c)>lot.tree.r+r&&hyp(p,lot.post.c)>lot.post.r+r&&hyp(p,lot.bed.c)>lot.bed.r+r&&!(guest.kind&&!guest.go&&hyp(p,[guest.x,guest.y])<guest.r+r)
const openLine=(a,b)=>{const n=Math.ceil(hyp(a,b)/25)||1;for(let k=1;k<n;k++)if(!open(mix(a,b,k/n)))return false;return true}
function wayTo(a,b){
 if(openLine(a,b))return [b];const s=cell(a),g=cell(b),id=c=>c[0]*1000+c[1],from=new Map([[id(s),null]]),cost=new Map([[id(s),0]]),q=[s];let hit=null
 while(q.length){let k=0;for(let j=1;j<q.length;j++)if(cost.get(id(q[j]))+hyp(q[j],g)<cost.get(id(q[k]))+hyp(q[k],g))k=j;const c=q.splice(k,1)[0];if(c[0]===g[0]&&c[1]===g[1]){hit=c;break}
  for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++){const n=[c[0]+i,c[1]+j],t=cost.get(id(c))+Math.hypot(i,j);if(!i&&!j||n[0]<0||n[1]<0||n[0]>NX||n[1]>NY||(!open(spot(n))&&!(n[0]===g[0]&&n[1]===g[1]))||t>=(cost.get(id(n))??1e9))continue;cost.set(id(n),t);from.set(id(n),c);q.push(n)}}
 if(!hit)return null;const p=[];for(let c=hit;c;c=from.get(id(c)))p.unshift(spot(c));p[0]=a;p[p.length-1]=b
 const out=[];let k=0;while(k<p.length-1){let j=p.length-1;while(j>k+1&&!openLine(p[k],p[j]))j--;out.push(p[j]);k=j}return out
}
const inWay=p=>guest.kind&&hyp(sim.pose,[guest.x,guest.y])<guest.r+185&&(p[0]-sim.pose[0])*(guest.x-sim.pose[0])+(p[1]-sim.pose[1])*(guest.y-sim.pose[1])>0
function* hold1(p){sim.order=[0,0,0];let t=0;while(inWay(p)&&!state.liftedNow){t+=TICK;if(t>2)say('Something is in front of it. Waiting for it to go.');yield}sim.order=null}
function* go(pose,home1=false){
 const off=()=>state.lifted||state.liftedNow||(state.dark&&!home1),quit=function*(){sim.order=[0,0,0];while(state.lifted||!P3.still())yield;return false}
 sim.order=null;let w=wayTo(sim.pose,pose);if(!w)return false
 for(const [k,p] of w.entries()){const last=k===w.length-1,far=hyp(sim.pose,p)>420,a=last&&!far?pose[2]:Math.atan2(p[1]-sim.pose[1],p[0]-sim.pose[0])/D
  if(far||!last){for(let n=0;n<240*60;n++){if(off())return yield* quit();if(inWay(p))yield* hold1(p);if(P3.drive([p[0],p[1],a],85,last?160:45,400))break;yield}}
 }
 for(let n=0;n<240*40;n++){if(off())return yield* quit();if(inWay(pose))yield* hold1(pose);if(P3.drive(pose,70,4,1.6))break;yield}
 sim.order=[0,0,0];while(!P3.still())yield;return true
}

// ---- the arm
const EASE=t=>t*t*(3-2*t)
function* shiftLean(v){const a=(sim.leanAim||[0,0]).slice(),T=Math.max(.1,hyp(a,v)/60);for(let t=0;t<T;t+=TICK){sim.leanAim=mix(a,v,EASE(t/T));yield}sim.leanAim=v.slice();yield* P3.wait(.14)}
function* takeCutter(v){yield* shiftLean(v);sim.arm={leg:0,q:sim.q[0].slice(),from:sim.q[0].slice(),at:v};const f=toBody(sim.pose,sim.feet[0]),up=place(0,[f[0]-v[0],f[1]-v[1],26-H]);if(allowed(0,up))yield* P3.arm(up,220);yield* P3.armVia(QCO,230);yield* P3.arm(QCR,170);kit.held=true;yield* P3.wait(.08);yield* P3.arm(QUP,210)}
/** Joints with the head up and drawn back from the edge, over a point on it. */
function backed(h,near){const st=state.st;if(!st)return null;const e=edges[st.e],n=e.closed||e.r?DIR(Math.atan2(h[1]-e.c[1],h[0]-e.c[0])):e.n(0),M=P3.robotBase();for(const [b,u] of [[45,40],[35,40],[45,25],[30,30],[25,15],[18,10],[10,30]]){const q=hold(M,[h[0]+n[0]*b,h[1]+n[1]*b,h[2]+u],60,near);if(q&&Math.max(...q.map((v,k)=>Math.abs(v-near[k])))<50)return q}return null}
/** Moves the head in a straight line, without changing over to the other way the knee can bend. */
function* line(q,rate){const M=P3.robotBase(),a=at(mul(M,frames(0,sim.arm.q)[2]),TIP),b=at(mul(M,frames(0,q)[2]),TIP);for(let k=1;k<8;k++){const w=hold(M,mix(a,b,k/8),75,sim.arm.q);if(w&&Math.max(...w.map((v,j)=>Math.abs(v-sim.arm.q[j])))<30)yield* gently(w,rate)}yield* gently(q,rate)}
/** Blade off: draw the head back from the edge first, so that it cannot swing into the wall, the tree or the post. */
function* withdraw(rate=170){if(!kit.held||!state.st)return;const h=headAt(),e=edges[state.st.e],d=e.r?hyp(h,e.c)-e.r:(h[0]-e.at(0,0)[0])*e.n(0)[0]+(h[1]-e.at(0,0)[1])*e.n(0)[1];if(d>95)return;const q=backed(h,sim.arm.q);if(q)yield* line(q,rate)}
/** Moves the arm, but never nearer to a thing that is already close: it holds still until that is gone. */
const KEEP=60,tips=q=>{const M=mul(P3.robotBase(),frames(0,q)[2]);return [at(M,TIP),at(M,[60,0,0])]}
const nearest=q=>Math.min(...tips(q).map(gapTo))
function* gently(q,rate){
 const a=sim.arm.q.slice(),T=Math.max(.04,Math.max(...a.map((v,k)=>Math.abs(q[k]-v)))/rate);let held=0
 for(let t=TICK;t<T+TICK;t+=TICK){
  const n=mix(a,q,EASE(Math.min(1,t/T)))
  while(guest.kind){const g=nearest(n);if(g>=KEEP||g>=nearest(sim.arm.q)-.001)break;held+=TICK;if(held>2)say('Standing still, blade off. It will not move its arm past '+KINDS[guest.kind].name+'. Take it away: press its button again, or drag it.');yield}
  sim.arm={...sim.arm,q:n};yield
 }
}
function* gentlyVia(q,rate){for(const w of P3.armPath(0,sim.arm.q,q)||[q])yield* gently(w,rate)}
/** The shin points straight out while the ankle folds over, so that is done with the arm turned aside, along the edge. */
const ASIDE=82,folded=()=>sim.arm.q[2]<0
function* fold(rate=230){if(folded()){yield* gently(QUP,rate);return}yield* withdraw(rate);const q=sim.arm.q;yield* gently([ASIDE,q[1],q[2],q[3]],rate);yield* gently([ASIDE,...QUP.slice(1)],rate);yield* gently(QUP,rate)}
function* unfold(q,rate=230){if(folded()){yield* gently([ASIDE,...QUP.slice(1)],rate);yield* gently([ASIDE,...q.slice(1)],rate)}yield* gently(q,rate)}
function* stowCutter(){kit.on=false;yield* fold();yield* gently(QCR,170);kit.held=false;yield* gently(QCO,170)}
function* plant(){if(!sim.arm)return;const v=sim.arm.at;if(v&&hyp(sim.leanAim||[0,0],v)>.5)yield* shiftLean(v);yield* gentlyVia(sim.arm.from,200);sim.arm=null;yield* P3.lean(null)}
const NEEDS=2.4                                            // blades a tick the little motor can take before it has to go slower
/** Swing the running cutter along one swath. It slows down where the grass is thick, and stops at once for anything that is not grass. */
function* cut(sw,rev){
 const q=rev?sw.q.slice().reverse():sw.q;yield* shiftLean(sw.v)
 yield* withdraw();const M=P3.robotBase(),h=at(mul(M,frames(0,q[0])[2]),TIP),over=backed(h,q[0])
 yield* unfold(over||q[0]);if(!clearNow())return false
 kit.on=true;state.what='Trimming';yield* P3.wait(.15);if(over)yield* line(q[0],110);if(!clearNow())return false;yield* P3.arm(q[0],90);let slow=0
 for(let k=1;k<q.length;k++){
  const T=5/(45/(1+slow));for(let t=0;t<T;t+=TICK){if(!clearNow()){sim.order=[0,0,0];return false}sim.arm={...sim.arm,q:mix(q[k-1],q[k],t/T)};slow+=((kit.load||0)*.9-slow)*TICK*5;state.cutTime+=TICK;yield}
 }
 kit.on=false;yield* withdraw();return true
}
/** The blades still standing at one place, as [along the edge, out from it]. */
const standing=st=>{const e=edges[st.e],out=[];for(const b of e.blades){let u=b.s-st.s;if(e.closed)u-=e.L*Math.round(u/e.L);if(Math.abs(u)<st.half-4&&b.d>(e.open?2:6)&&b.d<64&&!fine(b))out.push([u,b.d])}return out}
const missed=st=>standing(st).length
/** The parts of the swaths that pass over the blades still standing. */
function again(st,sws){const m=standing(st),out=[];for(const sw of sws){const near=m.filter(b=>sws.every(o=>Math.abs(b[1]-sw.d)<=Math.abs(b[1]-o.d))).map(b=>b[0]);if(!near.length)continue;const lo=Math.min(...near)-16,hi=Math.max(...near)+16,k=sw.u.map((u,i)=>u>=lo&&u<=hi?i:-1).filter(i=>i>=0);if(k.length>2)out.push({...sw,q:sw.q.slice(k[0],k[k.length-1]+1)})}return out}
/** Everything at one standing place. Returns false if something was in the way. */
function* work(st){
 const e=edges[st.e];state.st=st;state.what='Walking';if(!(yield* go(st.pose)))return false
 if(state.dark||state.lifted)return false
 const list=leans(),sws=(e.open?[44,13]:[52,GUARD+3]).map(d=>swath(st,d,list)).filter(Boolean);if(!sws.length){st.done=true;st.none=true;return true}
 phase(1);state.what='Taking the cutter';yield* takeCutter(sws[0].v);phase(2);say('Standing on three feet and swinging the cutter along '+e.label+'.')
 let ok=true,rev=sws[0].q.length&&false
 for(let round=0;round<3&&ok;round++){
  let list=sws;if(round){const n=missed(st);if(n<5)break;list=again(st,sws);if(!list.length)break;state.again+=n;phase(3);say('Some blades were lying flat and slipped past. Going back for them from the other side.')}
  passNo++;hard=round?.35:.6;for(const sw of list){ok=yield* cut(sw,rev);if(!ok)break;rev=!rev}
 }
 if(!ok)ok=yield* waitClear(st)
 while(state.lifted)yield
 state.what='Putting the cutter away';yield* stowCutter();yield* plant();if(ok)st.done=true;tally();return ok
}
/** Blade off, arm drawn back. Wait for whatever it is to go away. */
function* waitClear(st){
 const why=state.alarm;if(why==='lifted'||why==='dark'){phase(4);say(why==='dark'?'It is getting dark. Blade off, putting the cutter away.':'Picked up. Blade off.');return false}
 state.what='Stopped for safety';phase(4);const gap=state.last&&state.last.gap;say((state.last&&!state.last.ran?'The blade stays off. ':'Blade off. ')+(KINDS[why]?KINDS[why].name[0].toUpperCase()+KINDS[why].name.slice(1):'Something')+' came near'+(gap>0?', '+(gap/10).toFixed(0)+' cm from the guard':'')+'. The arm holds still. It starts again only when nothing is near.')

 for(let t=0,c=0;t<14;t+=TICK){c=nearest(sim.arm.q)>NEAR+60?c+TICK:0;if(state.lifted||state.dark)return false;if(c>1.5){state.alarm=null;st.skips=0;return false}yield}
 state.alarm=null;st.skips++;say('It is still there. Doing another stretch first, and coming back to this one.');return false
}

// ---- the job
const STEPS=['Walk to an edge and stand facing it','Take the cutter out of the tray','Swing it along the edge, two swaths','Look for blades it missed and go back for them','Stop at once if anything but grass comes near']
const phase=n=>{if(state.stage===n)return;state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':''})}
function next(){
 const open=stances.filter(s=>!s.done&&s.skips<3);if(!open.length)return null
 let pool=state.first!==null?open.filter(s=>s.e===state.first):[];if(!pool.length){state.first=null;const here=state.st&&open.filter(s=>s.e===state.st.e&&!s.skips);pool=here&&here.length?here:open.some(s=>!s.skips)?open.filter(s=>!s.skips):open}
 return pool.reduce((a,b)=>hyp(a.pose,sim.pose)+a.skips*2000<=hyp(b.pose,sim.pose)+b.skips*2000?a:b)
}
function* job(){
 yield* settle();if(state.dark){state.what='Waiting for daylight';say('Not in the dark. Hedgehogs and other small animals are out then, so it trims only by day.');state.busy=false;return}
 state.busy=true;state.alarm=null;for(const s of stances){s.skips=0;if(!s.none&&missed(s)>=8)s.done=false}
 for(let st=next();st;st=next()){
  phase(0);const e=edges[st.e];if(!state.st||state.st.e!==st.e)say('Walking to '+e.label+'.')
  const ok=yield* work(st);if(state.liftedNow||(!ok&&(state.lifted||state.dark)))break;if(!ok&&!state.alarm&&!(yield* reachable(st)))st.skips++
 }
 yield* settle()
 if(state.liftedNow)return put_down()
 if(state.dark){state.what='Going home';say('It is getting dark. Blade off, and home: small animals are out at night.');yield* go(BASE,true);state.busy=false;state.what='Waiting for daylight';phase(-1);return}
 state.what='Walking home';yield* go(BASE,true);if(state.liftedNow)return put_down();state.busy=false;state.what='Done';phase(-1);tally();const left=stances.filter(s=>!s.done)
 say('Done in '+clock(state.time)+': '+score.m.toFixed(1)+' of '+score.total.toFixed(1)+' m trimmed, about '+Math.round(rate())+' m an hour. '+Math.round(score.even*100)+' % of the blades are at the right height. '+(left.length?left.length+' places are still blocked. ':'')+'What is left lies flat, or stands so close to '+(score.left?'an edge that the guard keeps the blade off it.':'nothing at all.'))
}
function put_down(){state.liftedNow=false;state.busy=false;state.alarm=null;phase(-1);tally();state.what='Stopped';say('It was picked up, so it stopped. It does not start again by itself. Press Trim the edges.')}
function* reachable(st){return !!wayTo(sim.pose,st.pose)}
const rate=()=>state.time>5?(score.m-(state.m0||0))/state.time*3600:0
function* settle(){sim.order=[0,0,0];kit.on=false;while(state.lifted)yield;if(sim.arm){if(kit.held)yield* stowCutter();yield* plant()}if(sim.leanAim)yield* P3.lean(null);while(!P3.still())yield}
function* halt(){state.what='Stopping';yield* settle();sim.order=null;state.alarm=null;state.busy=false;phase(-1);state.what='Stopped';say('Stopped. Blade off, cutter in the tray, standing on four feet.')}
const BASE=[-860,-430,0]

// ---- every tick
let n=0
const audit={joints:0,wall:0,air:0}
app.tick=dt=>{
 watch(dt);moveGuest(dt);mow(dt);fallClips(dt);if(state.busy)state.time+=dt
 if(++n%16===0){if(sim.bad.some(b=>b))audit.joints++;if(kit.held){const h=headAt();if(h[1]>Y1-GUARD+.5||hyp(h,lot.tree.c)<lot.tree.r+GUARD-.5||hyp(h,lot.post.c)<lot.post.r+GUARD-.5)audit.wall++;if(kit.on&&h[2]-ground0(h[0],h[1])>TRIM+48)audit.air++}if(!state.busy)set.height=34;else set.height=H}
 if(n%72===0&&state.busy)tally()
}
const report=()=>({seed:lot.seed,time:Math.round(state.time),what:state.what,busy:state.busy,m:+score.m.toFixed(2),total:+score.total.toFixed(2),even:+(score.even*100).toFixed(1),left:score.left,again:state.again,stops:state.stops,last:state.last,places:stances.filter(s=>s.done).length+'/'+stances.length,none:stances.filter(s=>s.none).length,rate:Math.round(rate()),joule:Math.round(state.joule),bad:audit.joints,wall:audit.wall,air:audit.air,pose:sim.pose.map(Math.round),said:state.said})

// ---- the page
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
const VIEWS={Lawn:{az:-108,el:17,dist:2500,at:[-500,-230,180]},Path:{az:-60,el:18,dist:1500,at:[-300,-640,40]},Tree:{az:-70,el:20,dist:1500,at:[-540,40,60]},'Flower bed':{az:-150,el:22,dist:1800,at:[720,0,50]},'From above':{az:-90,el:87,dist:3700,at:[60,0,0]}}
const cam={follow:false,auto:true,shown:0,night:0}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#dark').textContent=state.dark?'Make it day':'Let it get dark'
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function begin(){state.time=0;state.stops=0;state.again=0;state.joule=0;state.cutTime=0;tally();state.m0=score.m;state.st=null;state.liftedNow=false;P3.run(job)}
function fresh(s){P3.run(null);sim.arm=null;kit.on=kit.held=false;invite(null);Object.assign(state,{busy:false,time:0,stops:0,again:0,alarm:null,st:null,first:null,lifted:0,up:0,liftT:0,what:'Waiting',joule:0,m0:0});newLot(s);P3.teleport(...BASE);phase(-1);labels()}
function labels(){
 const mid=(k,d,z)=>{const e=edges[k];return [...e.at(e.L*.5,d),z]}
 scene.labels=[{p:mid(0,30,70),text:'Path edge',dx:-30,dy:60},{p:mid(1,40,80),text:'Along the wall',dx:-60,dy:-70},{p:mid(2,30,70),text:'Flower bed border',dx:-190,dy:50},{p:[...lot.tree.c,420],text:'Tree',dx:40},{p:[...lot.post.c,520],text:'Fence post',dx:40},{p:()=>at(mul(P3.robotBase(),kit.held?frames(0,sim.q[0])[2]:kit.cradle),TIP),text:'Cutter, 5 mm gaps in its guard',dx:50,dy:-80}]
}
const follow=()=>{cam.follow=true;cam.auto=true;view.dist=Math.min(view.dist,1150);view.el=27}
function onLawn(ray){const t=-ray.from[2]/ray.dir[2];return t>0?[ray.from[0]+ray.dir[0]*t,ray.from[1]+ray.dir[1]*t]:null}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});cam.follow=false;marks()});P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()};$('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#follow').onclick=()=>{if(cam.follow)cam.follow=false;else follow();marks()}
 $('#go').onclick=()=>{if(!stances.some(s=>!s.none&&missed(s)>=8)){say('The edges are trimmed. Let it grow a week, or press New garden.');return}app.paused=false;if(!cam.follow)follow();marks();begin()}
 $('#stop').onclick=()=>P3.run(halt);$('#again').onclick=()=>{fresh();say('A new garden, with new edges.');marks()}
 $('#week').onclick=()=>{if(state.busy){say('It is at work. Press Stop first.');return}growWeek();say('A week later: the grass is about '+(WEEK/10).toFixed(1)+' cm longer.')}
 for(const k of ['ball','hand','hedgehog'])$('#'+k).onclick=()=>{app.paused=false;if(guest.kind===k){invite(null);say('Gone again.')}else invite(k);marks()}
 $('#lift').onclick=()=>{if(state.lifted)return;app.paused=false;state.lifted=1;state.liftT=0;state.liftedNow=state.busy;if(!state.busy)say('Picked up and put down again.');marks()}
 $('#dark').onclick=()=>{state.dark=!state.dark;if(!state.busy)say(state.dark?'Dark now. It will not start until it is light.':'Daylight.');marks()}
 // drag the thing in the way about; click an edge to have it trimmed first
 app.onGrab=ray=>{const p=onLawn(ray);if(p&&guest.kind&&hyp(p,[guest.x,guest.y])<guest.r+45){guest.drag=true;guest.vx=guest.vy=guest.go=0;if(guest.t<0)guest.t=0;return true}return false}
 app.onDrag=ray=>{const p=onLawn(ray);if(p&&guest.kind){guest.x=clamp(p[0],-1400,1500);guest.y=clamp(p[1],Y0-300,Y1-guest.r)}};app.onDrop=()=>{guest.drag=false;guest.t=Math.min(guest.t,4)}
 let down=null;stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY,performance.now()]});stage.addEventListener('pointermove',e=>{if(down&&Math.hypot(e.clientX-down[0],e.clientY-down[1])>6&&!guest.drag)cam.auto=false})
 stage.addEventListener('pointerup',e=>{
  const d=down;down=null;if(!d||Math.hypot(e.clientX-d[0],e.clientY-d[1])>5||performance.now()-d[2]>500)return;const b=stage.getBoundingClientRect(),p=onLawn(P3.ray(e.clientX-b.left,e.clientY-b.top));if(!p)return
  let best=null;for(const g of edges)for(let s=0;s<=g.L;s+=20){const q=hyp(p,g.at(s,30));if(q<130&&(!best||q<best[1]))best=[g,q]}
  if(best){state.first=best[0].k;if(state.busy)say('Next: '+best[0].label+'.');else{app.paused=false;if(!stances.some(s=>s.e===state.first&&!s.none&&missed(s)>=8)){say('That edge is trimmed already.');state.first=null;return}if(!cam.follow)follow();marks();begin()}}
 })
 app.speed=2;phase(-1);marks();say('Press Trim the edges, or click an edge to do that one first.')
}
app.frame=dt=>{
 showKit(dt);for(const m of meshes)if(m.dirty){m.dirty=false;if(live)refresh(m.obj.mesh,{p:m.p})};if(clip.dirty&&live){clip.dirty=false;refresh(clip.obj.mesh,{p:clip.p})}
 if(cam.follow){
  const b=at(P3.robotBase(),[110,30,0]),k=1-Math.exp(-dt/.5);view.at=view.at.map((v,j)=>v+((j<2?b[j]:45)-v)*k)
  if(cam.auto)view.az+=wrap(sim.pose[2]+122-view.az)*(1-Math.exp(-dt/1.4))
 }
 cam.night+=((state.dark?1:0)-cam.night)*(1-Math.exp(-dt/.6))
 if(performance.now()-cam.shown>200){cam.shown=performance.now();P3.stats([['Trimmed',score.m.toFixed(2)+' of '+score.total.toFixed(1)+' m'],['Evenness',Math.round(score.even*100)+' %'],['Time',clock(state.time)],['Speed',rate()>0?Math.round(rate())+' m/hour':'0 m/hour'],['Safety stops',state.stops],['Blade',kit.on?'running':'off'],['Now',state.what]])}
}
app.overlay=fg=>{
 const W=stage.clientWidth,h=stage.clientHeight;if(cam.night>.01){fg.fillStyle='rgba(8,14,42,'+(.62*cam.night)+')';fg.fillRect(0,0,W,h)}
 if(kit.held&&(kit.on||state.alarm)){const c=headAt(),P=[];for(let k=0;k<=40;k++){const d=DIR(k/40*2*Math.PI),p=P3.project([c[0]+d[0]*(NEAR+GUARD),c[1]+d[1]*(NEAR+GUARD),c[2]-TRIM+8]);if(p)P.push(p)}fg.beginPath();P.forEach((p,k)=>k?fg.lineTo(p[0],p[1]):fg.moveTo(p[0],p[1]));fg.lineWidth=state.alarm?3:1.5;fg.strokeStyle=state.alarm?'#ff4a36':'#ffffffb0';fg.setLineDash(state.alarm?[]:[6,6]);fg.stroke();fg.setLineDash([])}
}
if(live)yard();tools();guests();newLot(live?undefined:1);P3.teleport(...BASE);labels()
scene.centre=[250,-60,120];scene.radius=1750
Object.assign(view,VIEWS.Lawn,{at:VIEWS.Lawn.at.slice(),min:260,max:7000})
if(live){page();P3.start()}
return {edges,blades,stances,state,kit,guest,score,lot,report,job,halt,begin,fresh,newLot,growWeek,invite,missed,cam,view:VIEWS,audit,_:{leans,swath,hold,go,wayTo,work,headAt}}
})()
