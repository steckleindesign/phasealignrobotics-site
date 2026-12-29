'use strict'
// Trimming the strips a lawn mower leaves: the lawn, its edges, every blade of grass in the strips, the cutter and the routine. Loaded after play3d.js.
// x east, y north, z up, mm. The robot stands facing an edge on three feet and swings a small guarded cutter with its left front leg, like a scythe.
// Grass is cut only where the cutter's head really passes, at the height it is really held.
const EDGES=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},...o,paint(c){this.color=c}})
const refresh=live?P3.refresh:()=>{}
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
const SHADES=['#6d9a3f','#7fae4b','#5c8a38']
function write(b){
 const m=meshes[b.m],p=m.p,o=b.o*15,h=b.h,H=Math.max(b.H,h),t=h/H,l1=b.lean*(t*.5)**2*H,l2=b.lean*t*t*H,w=b.w/2,wt=b.cut?w*(1-.55*t):0,c=b.dx,s=b.dy,z=b.z
 p[o]=b.x-s*w;p[o+1]=b.y+c*w;p[o+2]=z;p[o+3]=b.x+s*w;p[o+4]=b.y-c*w;p[o+5]=z
 const wm=w*(1-.35*t);p[o+6]=b.x+c*l1-s*wm;p[o+7]=b.y+s*l1+c*wm;p[o+8]=z+h*.5;p[o+9]=b.x+c*l1+s*wm;p[o+10]=b.y+s*l1-c*wm;p[o+11]=z+h*.5
 p[o+12]=b.x+c*l2-s*wt;p[o+13]=b.y+s*l2+c*wt;p[o+14]=z+h*(b.flat&&!b.cut?.8:1);m.dirty=true
}
const FACES=[0,1,2,1,3,2,2,3,4]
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
 for(const m of meshes){const I=[];m.p=new Float32Array(m.list.length*15);m.list.forEach((b,k)=>{write(b);for(const f of FACES)I.push(f+k*5)});m.obj=put({p:m.p,i:I},{color:m.col,cast:false,shine:0,dynamic:true});perLot.push(m.obj)}
 tally()
}
// clippings: little pieces that fall where they were cut and stay there as mulch
const CLIPS=420,clips=[],clip={p:new Float32Array(CLIPS*9),n:0,obj:null,dirty:true}
function drop(b,l){const k=clip.n++%CLIPS;clips[k]={x:b.x+b.dx*4,y:b.y+b.dy*4,z:b.z+TRIM+l/2,v:0,a:R(0,6.3),l:Math.min(l,34)/2,w:b.w/2,tip:R(.6,1.5),d:[R(-14,14),R(-14,14)]}}
function fallClips(dt){for(let k=0;k<clips.length;k++){const c=clips[k];if(!c||c.v===null)continue;const g=ground0(c.x,c.y)+16;c.v+=dt*1800;c.z-=c.v*dt;c.x+=c.d[0]*dt;c.y+=c.d[1]*dt;c.tip*=1-dt*4;if(c.z<g){c.z=g;c.v=null}const d=DIR(c.a),u=Math.cos(c.tip),h=Math.sin(c.tip),o=k*9,p=clip.p;p[o]=c.x-d[0]*c.l*u;p[o+1]=c.y-d[1]*c.l*u;p[o+2]=c.z-c.l*h;p[o+3]=c.x+d[0]*c.l*u;p[o+4]=c.y+d[1]*c.l*u;p[o+5]=c.z+c.l*h;p[o+6]=c.x-d[1]*c.w*1.6;p[o+7]=c.y+d[0]*c.w*1.6;p[o+8]=c.z;clip.dirty=true}}

// ---- how good it is
const score={m:0,even:0,left:0,total:0,cut:0}
const fine=b=>b.h<=TRIM+9
function tally(){
 let ok=0,done=0;for(const e of edges){const n=new Uint16Array(e.cols),g=new Uint16Array(e.cols);for(const b of e.blades){const c=Math.min(e.cols-1,b.s/10|0),f=fine(b);if(f)ok++;if(b.d<6&&!e.open)continue;n[c]++;if(f)g[c]++};e.done=0;for(let c=0;c<e.cols;c++)if(g[c]>=n[c]*.8)e.done+=Math.min(10,e.L-c*10);done+=e.done;}
 score.m=done/1000;score.total=edges.reduce((s,e)=>s+e.L,0)/1000;score.even=ok/blades.length;score.left=blades.length-ok
}

// ---- the garden around it
const perLot=[]
function petal(a,l,w,up,z0,r0=0){const d=DIR(a),s=[-d[1],d[0]],P=[];for(const [t,q] of [[0,.3],[.5,1],[1,.15]]){const rr=r0+l*t*Math.cos(up),z=z0+l*(t*Math.sin(up)-.25*t*t);P.push(d[0]*rr-s[0]*w*q,d[1]*rr-s[1]*w*q,z,d[0]*rr+s[0]*w*q,d[1]*rr+s[1]*w*q,z)}return {p:P,i:[0,1,2,1,3,2,2,3,4,3,5,4]}}
const shift=(g,x,y,z)=>{const p=g.p.slice();for(let k=0;k<p.length;k+=3){p[k]+=x;p[k+1]+=y;p[k+2]+=z}return {p,i:g.i,n:g.n}}
function build(){
 const add=(g,o)=>{const x=put(g,o);perLot.push(x);return x},{tree:T,post:P,bed:B}=lot
 // lawn: a gently uneven sheet, and short mown blades on it
 {const Pn=[],I=[],nx=56,ny=30;for(let j=0;j<=ny;j++)for(let i=0;i<=nx;i++){const x=-1900+i*80,y=j===0?Y0:Y0+(j/ny)*2100;Pn.push(x,y,ground0(x,y)-1.5)}for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const a=j*(nx+1)+i;I.push(a,a+1,a+nx+1,a+1,a+nx+2,a+nx+1)}add({p:Pn,n:P3.normals(Pn,I),i:I},{color:'#5f7f3a',grain:[.03,.03,.03],cast:false,shine:0})}
 {const Pn=[],I=[];for(let i=0;i<=56;i++){const x=-1900+i*80;Pn.push(x,Y0,ground0(x,Y0+.01)-1.4,x,Y0-5,-30);if(i){const o=2*i-2;I.push(o,o+1,o+2,o+1,o+3,o+2)}}add({p:Pn,i:I},{color:'#6b5338',cast:false,shine:0})}
 const clear=(x,y)=>y>Y0+58&&y<Y1-58&&hyp([x,y],T.c)>T.r+56&&hyp([x,y],P.c)>P.r+56&&hyp([x,y],B.c)>B.r+56
 for(const [col,n] of [['#6f9d42',5200],['#83b04f',4200],['#5e8a3a',3600]]){const Pn=[],I=[];for(let k=0;k<n;k++){const x=R(-1500,X1),y=R(Y0+20,Y1);if(!clear(x,y)&&!(x<lot.wx-20&&y>Y1-70)&&!(x>lot.wx+lot.wl+20&&y>Y1-70&&hyp([x,y],B.c)>B.r+56)&&!(y<Y0+70&&(x<lot.px-20||x>lot.px+lot.pl+20)&&hyp([x,y],B.c)>B.r+56))continue;const d=DIR(R(0,6.3)),h=R(25,42),t=R(0,.5)*h,z=ground0(x,y)-1,o=Pn.length/3;Pn.push(x-d[1]*2.2,y+d[0]*2.2,z,x+d[1]*2.2,y-d[0]*2.2,z,x+d[0]*t,y+d[1]*t,z+h);I.push(o,o+1,o+2)}add({p:Pn,i:I},{color:col,cast:false,shine:0})}
 // path
 const slabs=[[],[]];for(let x=-1900,k=0;x<2300;x+=300,k++)for(let y=Y0-900,j=0;y<Y0-10;y+=300,j++)slabs[(k*3+j*5)%7%2].push(roundBox([x+3,y+3,-26],[x+297,Math.min(y+297,Y0-4),-3],3,1));slabs.forEach((g,k)=>add(merge(g),{color:['#b9b3a6','#a9a497'][k],grain:[.03,.03,.03],cast:false,shine:.03}));add(box([-1900,Y0-900,-30],[2300,Y0-1,-9]),{color:'#77725f',cast:false,shine:0})
 // brick wall
 const br=[[],[],[]];for(let r=0,z=-8;z<620;z+=72,r++)for(let x=-1900+(r%2)*110;x<2300;x+=220)br[Math.floor(rnd()*3)].push(box([x,Y1+2,z],[Math.min(x+210,2300),Y1+100,z+63]));br.forEach((g,k)=>add(merge(g),{color:['#a5583f','#b4674a','#944c38'][k],grain:[.04,.04,.04],shine:.02}));add(box([-1900,Y1+5,-20],[2300,Y1+96,634]),{color:'#b9b2a3',shine:0});add(box([-1900,Y1-8,634],[2300,Y1+112,668]),{color:'#c6bda9',grain:[.02,.02,.02],shine:.02})
 // flower bed with a low brick edging
 const E=[],F=[[],[],[],[]],n=Math.round(2*Math.PI*(B.r-28)/112);for(let k=0;k<n;k++){const a=k/n*2*Math.PI,c=Math.cos(a),s=Math.sin(a),q=[B.c[0]+c*(B.r-27),B.c[1]+s*(B.r-27)];if(q[1]<Y0+20||q[1]>Y1-20)continue;E.push(P3.moved(roundBox([-26,-53,-12],[25,53,34],4,1),mul(move(q[0],q[1],0),turnZ(a/D))))}
 add(merge(E),{color:'#b07a5c',grain:[.05,.05,.05],shine:.03});{const Pn=[B.c[0],B.c[1],26],I=[];for(let k=0;k<48;k++){const a=k/48*2*Math.PI;Pn.push(B.c[0]+Math.cos(a)*(B.r-48),clamp(B.c[1]+Math.sin(a)*(B.r-48),Y0+2,Y1-2),18);I.push(0,1+k,1+(k+1)%48)}add({p:Pn,i:I},{color:'#5d4331',grain:[.08,.08,.08],cast:false,shine:0})}
 for(let k=0;k<54;k++){const a=R(2.2,4.1),r=B.r-R(95,520),x=B.c[0]+Math.cos(a)*r,y=clamp(B.c[1]+Math.sin(a)*r,Y0+90,Y1-90),h=R(60,230),kind=1+Math.floor(rnd()*3),q=[];F[0].push(shift(tube([[0,0,15],[R(-8,8),R(-8,8),15+h]],2.2,4),x,y,0));for(let j=0;j<8;j++)F[0].push(shift(petal(R(0,6.3),R(40,75),R(7,12),R(.4,1.2),18+R(0,h*.5)),x,y,0));for(let j=0;j<9;j++)F[kind].push(shift(petal(j*.7,R(18,26),6.5,.45,15+h),x,y,0))}
 F.forEach((g,k)=>g.length&&add(merge(g),{color:['#4f8042','#d8567a','#f0b53a','#8a6fc4'][k],shine:.04}))
 // tree and post
 const tr=[];for(let k=0;k<26;k++){const z=k*46-12,sw=1+.55*Math.exp(-(z+12)/70)*.45;for(let j=0;j<20;j++){const a=j/20*2*Math.PI,w=T.r*(1-k*.006)*sw*(1+.035*Math.sin(a*5+k*.3)+.03*Math.sin(a*9-k*.5));tr.push(T.c[0]+Math.cos(a)*Math.min(w,z<60?T.r*1.0:w),T.c[1]+Math.sin(a)*Math.min(w,z<60?T.r:w),z)}}
 {const I=[];for(let k=0;k<25;k++)for(let j=0;j<20;j++){const a=k*20+j,b=k*20+(j+1)%20;I.push(a,b,a+20,b,b+20,a+20)}add({p:tr,i:I,n:P3.normals(tr,I)},{color:'#7b6350',grain:[.09,.09,.012],shine:0})}
 {const z=25*46-14,I=[],Pn=[T.c[0],T.c[1],z];for(let j=0;j<20;j++)Pn.push(tr[1500+j*3],tr[1501+j*3],tr[1502+j*3]);for(let j=0;j<20;j++)I.push(0,1+j,1+(j+1)%20);add({p:Pn,i:I},{color:'#c9a877',shine:0})}
 add(cylinder([...P.c,-10],[...P.c,720],P.r,18),{color:'#94795a',grain:[.08,.08,.01],shine:0});add(merge([box([P.c[0]-70,P.c[1]-62,720],[P.c[0]+70,P.c[1]+62,850]),{p:[P.c[0]-85,P.c[1]-78,850,P.c[0]+85,P.c[1]-78,850,P.c[0]+85,P.c[1]+78,850,P.c[0]-85,P.c[1]+78,850,P.c[0],P.c[1]-78,930,P.c[0],P.c[1]+78,930],i:[0,1,4,2,3,5,0,4,3,3,4,5,1,2,4,2,5,4]}]),{color:'#6f8f9a',shine:.05});add(cylinder([P.c[0]-71,P.c[1],790],[P.c[0]-70,P.c[1],790],17,14),{color:'#23282a'})
}
function newLot(s){
 seed=s??Math.floor(Math.random()*2**31);lot.seed=seed;remove(perLot);clips.length=0;clip.n=0;clip.p.fill(0)
 lot.a=[R(0,6.3),R(0,6.3)];lot.tree={c:[R(-640,-470),R(-60,140)],r:R(82,112)};lot.post={c:[R(140,290),R(-20,170)],r:R(34,46)};lot.bed={c:[R(1330,1400),R(-90,90)],r:R(600,660)}
 lot.pl=Math.round(R(70,95))*10;lot.px=R(-860,-560);lot.wl=Math.round(R(70,95))*10;lot.wx=R(-860,-480);lot.bl=Math.round(R(70,90))*10
 layEdges();build();clip.obj=put({p:clip.p,i:[...Array(CLIPS*3).keys()]},{color:'#8fb757',cast:false,shine:0,dynamic:true});perLot.push(clip.obj);sow();spots()
}
function growWeek(){for(const b of blades){const g=WEEK*R(.6,1.35);b.h+=g;b.H=Math.max(b.H,b.h);b.cut=b.cut&&b.h<TRIM+4;if(b.cut===false&&b.lean<.1)b.lean=R(.05,.4);b.flat=b.flat||rnd()<.02;b.seen=0;write(b)}for(const s of stances)s.done=false;tally()}

// ---- the cutter: a round head with a comb round its front. Gaps of 5 mm between the guard's fingers, the blade behind them.
const E=125,TIP=[E,0,4],LEVEL=-40,TILT=11,QCR=[40,112,-72,15],QCO=[40,112,-72,42],QUP=[40,98,-56,15]
const LF=mul(move(...TIP),lift(-LEVEL)),kit={on:false,held:false,phase:0,spin:0,parts:[]}
function tools(){
 const add=(g,o,m=LF)=>{const x=put(g,o);x.local=m;kit.parts.push(x);return x},f=[];for(let k=0;k<13;k++){const a=(k-6)*.262,d=DIR(a);f.push(tube([[d[0]*11,d[1]*11,3],[d[0]*(GUARD-1),d[1]*(GUARD-1),2.2],[d[0]*(GUARD-1),d[1]*(GUARD-1),-2.2],[d[0]*11,d[1]*11,-3]],.75,5))}
 add(merge([cylinder([0,0,3],[0,0,13],14,22),cylinder([0,0,-6],[0,0,-3],12,18),...f]),{color:'#e8892f',shine:.25})
 const t=[];for(let k=0;k<15;k++){const a=(k-7)*.24,d=DIR(a),s=[-d[1],d[0]];t.push({p:[d[0]*8-s[0]*3,d[1]*8-s[1]*3,.6,d[0]*8+s[0]*3,d[1]*8+s[1]*3,.6,d[0]*HEAD,d[1]*HEAD,.6,d[0]*8-s[0]*3,d[1]*8-s[1]*3,-.6,d[0]*8+s[0]*3,d[1]*8+s[1]*3,-.6,d[0]*HEAD,d[1]*HEAD,-.6],i:[0,1,2,3,5,4]})}
 kit.blade=add(merge([cylinder([0,0,-1],[0,0,1],9,16),...t]),{color:'#dfe4e6',shine:.9})
 add(merge([tube([[48,0,5],[88,0,7],[E-14,0,9]],6.5,10),roundBox([72,-10,-3],[104,10,17],5,2)]),{color:'#33383b',shine:.2},P3.ONE);kit.lamp=add(cushion([88,0,19],[4,4,3],1,1,7),{color:'#4ad07f',emit:.9,cast:false},P3.ONE)
 const q=at(frames(0,QCR)[2],[86,0,5]);kit.fork=put(merge([box([q[0]-5,q[1]-5,45],[q[0]+5,q[1]+5,q[2]-7])]),{color:'#33383b'});kit.cradle=frames(0,QCR)[2]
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
 guest.objs.ball=[hide(put(cushion([0,0,52],[52,52,52],1,1,16),{color:'#d8412f',shine:.35})),hide(put(P3.ring([0,0,52],51.2,3.2,[.3,.2,1],36),{color:'#f6e7c4',shine:.3}))]
 const fin=(x,l)=>tube([[34,x,22],[34+l*.55,x*1.08,20],[34+l,x*1.1,11]],8,9);guest.objs.hand=[hide(put(merge([cushion([0,0,24],[42,38,15],.7,.9,14),fin(-26,46),fin(-9,56),fin(9,54),fin(26,40),tube([[-14,-30,22],[14,-52,18],[34,-58,12]],9,9),tube([[-32,0,28],[-90,0,60],[-210,0,170]],26,14)]),{color:'#d9a07c',shine:.1})),hide(put(tube([[-150,0,112],[-320,0,272]],37,14),{color:'#4a6d8f',shine:0}))]
 const sp=[];for(let k=0;k<230;k++){const u=rnd(),a=R(0,6.283),t=Math.acos(1-u*.98),n=[Math.sin(t)*Math.cos(a),Math.sin(t)*Math.sin(a),Math.cos(t)];if(n[0]>.72)continue;const b=[n[0]*56,n[1]*43,12+n[2]*42],d=P3.norm([n[0]-.35,n[1],n[2]+.1]),s=P3.norm(P3.cross(d,[0,0,1]));sp.push({p:[b[0]-s[0]*1.8,b[1]-s[1]*1.8,b[2],b[0]+s[0]*1.8,b[1]+s[1]*1.8,b[2],b[0]+d[0]*17,b[1]+d[1]*17,b[2]+d[2]*17],i:[0,1,2]})}
 guest.objs.hedgehog=[hide(put(cushion([0,0,14],[56,43,40],1,1,14),{color:'#5b4634',shine:0})),hide(put(merge(sp),{color:'#a08a6c',shine:0})),hide(put(merge([cushion([56,0,17],[26,20,18],1,1,10),cushion([80,0,16],[8,8,7],1,1,8)]),{color:'#b59574',shine:0})),hide(put(merge([cushion([83,0,18],[4,4,4],1,1,7),cushion([66,12,26],[3,3,3],1,1,6),cushion([66,-12,26],[3,3,3],1,1,6)]),{color:'#1d1a18',shine:.6}))]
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
const VIEWS={Lawn:{az:-112,el:34,dist:3700,at:[60,-20,40]},Path:{az:-60,el:18,dist:1500,at:[-300,-640,40]},Tree:{az:-70,el:20,dist:1500,at:[-540,40,60]},'Flower bed':{az:-150,el:22,dist:1800,at:[720,0,50]},'From above':{az:-90,el:87,dist:3700,at:[60,0,0]}}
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
tools();guests();newLot(live?undefined:1);P3.teleport(...BASE);labels()
scene.sky='#cfe0e4';scene.centre=[100,0,60];scene.radius=1500;scene.sun=P3.norm([-.45,-.5,.95])
Object.assign(view,VIEWS.Lawn,{at:VIEWS.Lawn.at.slice(),min:260,max:7000})
if(live){page();P3.start()}
return {edges,blades,stances,state,kit,guest,score,lot,report,job,halt,begin,fresh,newLot,growWeek,invite,missed,cam,view:VIEWS,audit,_:{leans,swath,hold,go,wayTo,work,headAt}}
})()
