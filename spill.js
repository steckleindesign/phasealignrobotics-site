'use strict'
// Cleaning up a spill: the kitchen, the liquid, the pads and the routine. Loaded after play3d.js.
// x east, y north, z up, mm. The cabinet doors are the plane y=0, the kickboard under them is at y=50.
// The liquid is a height field on a 5 mm grid: it runs downhill, stops where its edge is thinner than its contact angle allows,
// follows the grout lines, soaks into the pads and leaves a film. Nothing in it is scripted, and its volume is kept.
const SPILL=(()=>{
const {box,roundBox,tube,cylinder,ring,merge,moved,view,scene,bot,app,TICK,mix,wrap}=P3
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,color:'#cccccc',...o,paint(c){this.color=c}})
let seed=(Date.now()^0x5f3759df)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const pick=a=>a[Math.floor(rnd()*a.length)],hyp=Math.hypot

// ---- the floor grid
const DX=5,X0=-1300,Y0=-1450,NI=540,NJ=300,N=NI*NJ,KICK=50           // the grid ends at the kickboard
const TILE=300,GX=20,GROUT=1.2                                       // tiles with 5 mm grout lines, 1.2 mm deep
const LIQUIDS={
 water:{name:'Water',edge:2.0,visc:1.0,solids:0,sticky:false},                 // edge: thickness (mm) at which its edge stops, from its contact angle on glazed tile
 juice:{name:'Orange juice',edge:1.75,visc:2.2,solids:.11,sticky:true},        // solids: mg per mm3 (sugar and so on) that stay behind when it dries
 milk:{name:'Milk',edge:1.4,visc:2.0,solids:.125,sticky:true}
}
const hgt=new Float64Array(N),sol=new Float64Array(N),zed=new Float32Array(N),edge=new Float32Array(N),fx=new Float32Array(N),fy=new Float32Array(N)
const grout=new Uint8Array(N),wall=new Uint8Array(N),ever=new Uint8Array(N),passed=new Uint8Array(N),out=new Float32Array(N),tex=new Float32Array(N*4)
const cellAt=(x,y)=>{const i=Math.floor((x-X0)/DX),j=Math.floor((y-Y0)/DX);return i<0||j<0||i>=NI||j>=NJ?-1:j*NI+i}
const liquid={kind:'water',spilled:0,added:0,air:0,pour:null,awake:0,bb:[0,0,0,0],slope:[0,0],want:0}
const FREE=.1                                                        // mm: thicker than this counts as liquid, thinner as film
let clockSim=0,floorDirty=true

function layFloor(){
 const a=rnd()*2*Math.PI,s=.0008+rnd()*.0028;liquid.slope=[Math.cos(a)*s,Math.sin(a)*s]
 const tiles=new Map(),nz=[];for(let k=0;k<70*50;k++)nz.push(rnd())
 const smooth=(x,y)=>{const u=x/45,v=y/45,i=Math.floor(u),j=Math.floor(v),f=u-i,g=v-j,a=f*f*(3-2*f),b=g*g*(3-2*g),n=(p,q)=>nz[((q%50+50)%50)*70+((p%70)+70)%70];return (n(i,j)*(1-a)+n(i+1,j)*a)*(1-b)+(n(i,j+1)*(1-a)+n(i+1,j+1)*a)*b}
 for(let j=0;j<NJ;j++)for(let i=0;i<NI;i++){
  const k=j*NI+i,x=X0+(i+.5)*DX,y=Y0+(j+.5)*DX,u=x-GX,v=y,ti=Math.floor(u/TILE),tj=Math.floor(v/TILE),key=ti+','+tj
  if(!tiles.has(key))tiles.set(key,[(rnd()-.5)*.4,(rnd()-.5)*.0014,(rnd()-.5)*.0014])
  const t=tiles.get(key),lx=u-ti*TILE,ly=v-tj*TILE;grout[k]=lx<DX||ly<DX?1:0
  zed[k]=x*liquid.slope[0]+y*liquid.slope[1]+(grout[k]?-GROUT:t[0]+(lx-150)*t[1]+(ly-150)*t[2])
  edge[k]=.74+.52*smooth(x,y)
 }
}
const h0=(a,b)=>(a>b?a:b)<.6
/** One step of the liquid: gravity pushes it from high to low through every cell side; the thin layer drags on the floor; a dry cell is only entered when the edge is thick enough. Only the part that moves is worked out. */
function flow(dt){
 const L=LIQUIDS[liquid.kind],nu=3*L.visc*dt,g=dt*9810/DX,dd=dt/DX,rub=1+1.2*dt,Le=L.edge,[i0,i1,j0,j1]=liquid.bb;if(i1<i0)return 0
 const ia=Math.max(1,i0-1),ib=Math.min(NI-3,i1+1),ja=Math.max(1,j0-1),jb=Math.min(NJ-3,j1+1);let a0=NI,a1=-1,b0=NJ,b1=-1,fast=0
 for(let j=ja;j<=jb;j++)for(let k=j*NI+ia,e=j*NI+ib;k<=e;k++)for(let n=0;n<2;n++){
  const m=n?k+NI:k+1,F=n?fy:fx,ha=hgt[k],hb=hgt[m];if(ha<.12&&hb<.12||wall[k]||wall[m]){F[k]=0;continue}
  let d=zed[k]+ha-zed[m]-hb;const y=grout[k]&&grout[m]?.05:h0(ha,hb)?.03:.006,z=F[k]===0?y*2.5:y;if(d<z&&d>-z){if(F[k]>-.02&&F[k]<.02||F[k]===0){F[k]=0;continue}d=0}else d-=d>0?y:-y      // a thin layer clings: it takes a small slope to move it, more to start it
  const q=F[k]+g*(ha>hb?ha:hb)*d,u=q>0?k:m,w=q>0?m:k,h=q>0?ha:hb
  if(h<(grout[u]?.16:.28)){F[k]=0;continue}
  if(hgt[w]<FREE&&(grout[w]?h<(grout[u]?.45:.7):zed[u]+h-zed[w]<Le*edge[w]*(ever[w]?.8:1))){F[k]=0;continue}
  const v=q/(rub+nu/(h*h));F[k]=v*dd<1e-4&&v*dd>-1e-4?0:v
 }
 for(let j=ja;j<=jb+1;j++)for(let k=j*NI+ia,e=j*NI+ib+1;k<=e;k++){
  const h=hgt[k];if(h<.05){out[k]=1;continue}
  const r=fx[k],l=fx[k-1],t=fy[k],b=fy[k-NI],o=((r>0?r:0)+(l<0?-l:0)+(t>0?t:0)+(b<0?-b:0))*dd;out[k]=o>h?h/o:1
 }
 for(let j=ja;j<=jb;j++)for(let i=ia,k=j*NI+ia;i<=ib;i++,k++)for(let n=0;n<2;n++){
  const f=n?fy[k]:fx[k];if(f===0)continue
  const m=n?k+NI:k+1,a=f>0?k:m,w=f>0?m:k,v=(f>0?f:-f)*out[a]*dd;if(!(v>0)||hgt[a]<=0)continue
  const c=sol[a]/hgt[a]*v;hgt[a]-=v;hgt[w]+=v;sol[a]-=c;sol[w]+=c;if(hgt[a]<0)hgt[a]=0;if(hgt[w]>FREE)ever[w]=1
  if(v>fast)fast=v;if(v>3e-3){if(i<a0)a0=i;if(i>a1)a1=i;if(j<b0)b0=j;if(j>b1)b1=j}
 }
 liquid.bb=a1<0?[0,-1,0,-1]:[a0-2,a1+2,b0-2,b1+2];floorDirty=true;return fast
}
function wake(x,y,r){const i=Math.floor((x-X0)/DX),j=Math.floor((y-Y0)/DX),n=Math.ceil(r/DX),b=liquid.bb;if(b[1]<b[0])liquid.bb=[Math.max(1,i-n),Math.min(NI-2,i+n),Math.max(1,j-n),Math.min(NJ-2,j+n)];else liquid.bb=[Math.max(1,Math.min(b[0],i-n)),Math.min(NI-2,Math.max(b[1],i+n)),Math.max(1,Math.min(b[2],j-n)),Math.min(NJ-2,Math.max(b[3],j+n))];liquid.awake=Math.max(liquid.awake,2.5)}
function addAt(x,y,r,v,push){                                         // v mm3 into a disc, with a push for the flow
 const cells=[];for(let u=-r;u<=r;u+=DX)for(let w=-r;w<=r;w+=DX)if(u*u+w*w<=r*r+1){const k=cellAt(x+u,y+w);if(k>=0&&!wall[k])cells.push(k)}
 if(!cells.length)return 0
 for(const k of cells){const d=v/cells.length/(DX*DX);hgt[k]+=d;sol[k]+=d*LIQUIDS[liquid.kind].solids;ever[k]=1;if(push){fx[k]+=push[0]*d;fy[k]+=push[1]*d}}
 wake(x,y,r+DX);return v
}
/** Volumes in ml: as liquid on the floor, as film. */
const amounts={free:0,film:0,solids:0,wet:0}
function tallyFloor(){let a=0,b=0,s=0,w=0;for(let k=0;k<N;k++){const h=hgt[k];if(h>FREE){a+=h;w++}else b+=h;s+=sol[k]}amounts.free=a*DX*DX/1000;amounts.film=b*DX*DX/1000;amounts.solids=s*DX*DX;amounts.wet=w*DX*DX/100}

// ---- pads: 11 cm squares of quilted microfibre with a loop on top
const PS=110,PN=11,PCELL=10,PTH=6,CAP=60,FULL=50,PMASS=15              // side (mm), cells, thickness, ml before it drips, ml at which the robot swaps it, grams dry. All assumed.
const CELLCAP=CAP*1000/(PN*PN),MU=.8,PRESS=1.7                         // friction of a wet pad on tile, and the share of the robot's weight (N) on the foot that drags it: assumed
const TOP=14                                                         // the claw holds the loop this far above the underside
const GRIPAT=[66,0,3]
const pads=[],held={pad:null,cup:false}
const padLoad=p=>{let s=0;for(let k=0;k<PN*PN;k++)s+=p.V[k];return s/1000}
const padForce=p=>MU*((PMASS+padLoad(p))*.00981+PRESS)
function padFloor(p,dt){
 if(p.pos[2]>1.5)return
 const c=Math.cos(p.yaw*D),s=Math.sin(p.yaw*D),R=PS*.7072,i0=Math.max(1,Math.floor((p.pos[0]-R-X0)/DX)),i1=Math.min(NI-2,Math.ceil((p.pos[0]+R-X0)/DX)),j0=Math.max(1,Math.floor((p.pos[1]-R-Y0)/DX)),j1=Math.min(NJ-2,Math.ceil((p.pos[1]+R-Y0)/DX))
 let moved_=0,stir=false;const A=DX*DX,kFast=1-Math.exp(-5*dt),kGrout=1-Math.exp(-(.9+3*p.press)*dt),kLay=1-Math.exp(-20*dt),kMix=1-Math.exp(-4*dt)
 for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){
  const x=X0+(i+.5)*DX-p.pos[0],y=Y0+(j+.5)*DX-p.pos[1],u=c*x+s*y+PS/2,v=-s*x+c*y+PS/2;if(u<0||v<0||u>=PS||v>=PS)continue
  const k=j*NI+i;if(wall[k])continue
  const n=Math.floor(v/PCELL)*PN+Math.floor(u/PCELL),V=p.V[n],f=V/CELLCAP,h=hgt[k],film=grout[k]?.03+.05*f:.002+.008*f*f;passed[k]=1
  if(h>film){
   const room=Math.max(0,CELLCAP-V),q=Math.min((h-film)*(grout[k]?kGrout:kFast)*Math.min(1,(1-f)*4)*A,room*.5);if(q>0){const m=sol[k]*A*q/(h*A);hgt[k]-=q/A;sol[k]-=m/A;p.V[n]+=q;p.S[n]+=m;moved_+=q;if(h>FREE)stir=true}
  }else if(V>20&&!grout[k]){const q=Math.min((film-h)*kLay*A,V*.2),m=p.S[n]*q/V;hgt[k]+=q/A;sol[k]+=m/A;p.V[n]-=q;p.S[n]-=m}
  // a wet pad and the film under it share what is dissolved in them; a dry pad on a dried film does nothing
  if(V>20&&hgt[k]>.0008){const cp=p.S[n]/p.V[n],give=(sol[k]*A-cp*hgt[k]*A)*kMix;if(give>0||p.S[n]>-give){sol[k]-=give/A;p.S[n]+=give}}
 }
 // the liquid spreads sideways through the cloth
 const w=Math.min(.2,4*dt);for(let a=0;a<PN;a++)for(let b=0;b<PN;b++){const n=a*PN+b;for(const m of [b+1<PN?n+1:-1,a+1<PN?n+PN:-1])if(m>=0){const d=(p.V[n]-p.V[m])*w,src=d>0?n:m,g=p.V[src]>0?p.S[src]*Math.abs(d)/p.V[src]*Math.sign(d):0;p.V[n]-=d;p.V[m]+=d;p.S[n]-=g;p.S[m]+=g}}
 if(stir)wake(p.pos[0],p.pos[1],R+DX);p.rate=p.rate*.9+.1*moved_/1000/dt;if(moved_>0)floorDirty=true;p.fresh=true
}

// ---- the kitchen
const START=[620,-1000,150],MAT={x0:236,x1:1202,y0:-150,y1:-20,cy:-85,n:8,pitch:120,first:300},spotX=k=>MAT.first+k*MAT.pitch   // place 0 is the dish with the damp pad
const chair={c:[-300,-500],a:20,half:185,r:17,obj:null},cup={pos:[0,0],a:0,side:1,tip:0,r:37,len:96,gone:false,obj:null}
const chairLegs=()=>[[-1,-1],[1,-1],[1,1],[-1,1]].map(([u,v])=>{const c=Math.cos(chair.a*D),s=Math.sin(chair.a*D),x=u*chair.half,y=v*chair.half;return [chair.c[0]+c*x-s*y,chair.c[1]+s*x+c*y]})
function room(){                                                      // a country kitchen: green fronts, oak worktop, white sink under the window, cream cooker
 const Q=DECOR,K=DECOR_KITCHEN,W=620,GREEN='#74897a',OAK='#b98a5c',north=e=>e[1]>W-10,on=908
 // the floor: the tiles and grout lines are those of the liquid's grid
 Q.tiles({x0:GX-10*TILE+DX/2,y0:-12*TILE+DX/2,x1:GX+10*TILE+DX/2,y1:KICK+6,w:TILE,gap:DX,color:'#c3b8a4',grout:'#8f8675',vary:.075,mat:'stone',seed:9})
 Q.wall({from:[2760,W],to:[-2690,W],h:2500,color:'#ece4d2',skirt:false,hide:north});Q.wall({from:[-2690,W],to:[-2690,-3500],h:2500,color:'#ece4d2'});Q.wall({from:[2760,-3500],to:[2760,W],h:2500,color:'#ece4d2'})
 // base cabinets with a recessed kickboard (at y=50, where the liquid's grid ends)
 K.units({at:[-1800,0,0],set:KICK,color:GREEN,grip:'cup',metal:'brass',d:600,list:[{w:550,kind:'drawers'},{w:800,kind:'sinkdoors',drop:196},{w:450,kind:'door'},{w:600,kind:'drawers'},{w:600,kind:'doors'},{w:300,kind:'door'},{w:600,kind:'gap'},{w:300,kind:'door',hinge:'r'}]})
 K.units({at:[-2400,-6,0],set:KICK+6,h:2150,d:606,color:GREEN,grip:'bar',metal:'brass',cornice:true,list:[{w:600,kind:'doors'}]})
 K.worktop({x0:-1800,x1:-1238,y0:-26,y1:W,z:on,color:OAK,seed:4});K.worktop({x0:-462,x1:1499,y0:-26,y1:W,z:on,color:OAK,seed:6});K.worktop({x0:2101,x1:2400,y0:-26,y1:W,z:on,color:OAK,seed:7});K.worktop({x0:-1238,x1:-462,y0:470,y1:W,z:on,color:OAK,seed:8})
 K.sink({at:[-850,215,on-3],w:774,d:470,deep:185,kind:'belfast',front:18});K.tap({at:[-850,535,on],style:'bridge',metal:'brass',h:300,reach:180});K.soap({at:[-1130,540,on],color:'#c9785a'})
 K.range({at:[1800,-26,0],w:596,h:on,color:'#efe7d6',metal:'brass'});K.teaTowel({at:[1720,-78,on-28-118-34],w:210,front:360,back:300,stripes:['#b0563c','#b0563c'],check:false});K.pan({at:[1660,150,on+22],color:'#c0603f',kind:'pot',r:98,h:96,lid:true,turn:20});K.kettle({at:[1950,440,on+22],color:'#e9e0cc',turn:-140})
 K.tiles({at:[0,W,0],x0:-1800,x1:2400,z0:on,z1:1440,w:130,h:65,color:'#e9e2d0',vary:.07,wob:1.4,holes:[[-1395,-305,1140,1500]]})
 K.hood({at:[1800,W,1560],w:640,kind:'box',color:'#ece4d2',up:940})
 K.units({at:[-60,W-340,0],wall:true,z0:1460,h:2150,d:340,color:GREEN,grip:'knob',metal:'brass',cornice:true,pelmet:true,list:[{w:460,kind:'door'},{w:560,kind:'open',shelves:2},{w:460,kind:'door',hinge:'r'}]})
 for(const [z,k] of [[1478,0],[1706,1],[1932,2]]){if(k===0){K.plates({at:[620,W-150,z],n:7,r:112,color:'#f1ece0',rim:'#5f7f8f'});K.bowls({at:[840,W-150,z],n:3,colors:['#e6dcc6','#6f8f8a','#c9785a']})}else if(k===1){K.jug({at:[560,W-150,z],h:150,color:'#5f7f8f',turn:-150});for(let j=0;j<3;j++)Q.mug({at:[690+j*92,W-150,z],color:['#e9e2d2','#c9785a','#e9e2d2'][j],turn:-60})}else{K.canister({at:[580,W-150,z],h:140,lid:'wood'});K.canister({at:[720,W-150,z],h:120,r:52,color:'#c9d2c8',lid:'wood'});Q.bookStack({at:[860,W-170,z],n:2})}}
 // the window over the sink, a short curtain on a rod, herbs on the sill
 Q.window({at:[-850,W,1240],w:960,h:900,view:'garden',seed:5,hide:north})
 Q.piece({at:[-850,W-52,1240],cast:false,hide:north},to=>{to({color:'#f2e9d5',mat:'linen'},...[-1,1].map(s=>P3.moved(Q.sheet(60,8,(u,v)=>[s*(20+u*445),Math.sin(u*58)*(7+4*v)+Math.sin(u*23)*3,455-v*420]),P3.ONE)));to({color:'#b0563c',mat:'linen'},...[-1,1].map(s=>Q.sheet(60,1,(u,v)=>[s*(20+u*445),Math.sin(u*58)*11+Math.sin(u*23)*3-1,75-v*14])));to(Q.M.brass,cylinder([-490,0,462],[490,0,462],6,10),...[-1,1].map(s=>P3.cushion([s*494,0,462],[11,11,11],1,1,8)))})
 Q.plant({at:[-1230,W-50,1240],h:230,r:46,kind:'herb',seed:2});Q.plant({at:[-1110,W-48,1240],h:190,r:42,kind:'herb',seed:5,color:'#e8e2d5',potMat:'ceramic'});Q.plant({at:[-470,W-50,1240],h:240,r:46,kind:'herb',seed:7})
 // shelves left of the window with the good plates, a rail with spoons on the right
 K.shelf({at:[-1560,W,1560],w:460,d:190,color:OAK});K.shelf({at:[-1560,W,1900],w:460,d:190,color:OAK});K.jar({at:[-1720,W-95,1588],fill:'#d9b27a',lid:'wood',label:'#7f8f98'});K.jar({at:[-1615,W-95,1588],fill:'#8a5a34',lid:'wood',h:150,label:'#7f8f98'});K.jar({at:[-1505,W-95,1588],fill:'#c9a259',lid:'wood',h:120,label:'#7f8f98'});K.jar({at:[-1405,W-95,1588],fill:'#7a8a4c',lid:'wood',h:140,label:'#7f8f98'})
 K.jug({at:[-1690,W-95,1928],h:170,color:'#e9e2d2',rim:'#5f7f8f',turn:-150});K.bowls({at:[-1540,W-95,1928],n:4,r:66,colors:['#c9785a','#e6dcc6','#6f8f8a','#e6dcc6']});Q.plant({at:[-1410,W-95,1928],h:200,r:52,kind:'trailing',seed:3})
 K.rail({at:[1130,W-7,1385],w:560,hang:['ladle','turner','spoon','whisk']})
 K.canister({at:[-380,510,on],r:62,h:170});K.canister({at:[-235,520,on],r:54,h:140});K.canister({at:[-110,525,on],r:47,h:112});K.boards({at:[180,W-8,on],dx:[0,90]});K.utensils({at:[1340,480,on],color:'#7f9aa0'})
 K.loaf({at:[640,250,on],turn:-14});Q.piece({at:[640,250,on]},to=>{to(Q.M.steel,moved(Q.plate([[-150,-9],[60,-9],[82,-3],[86,9],[-150,9]],0,1.8),mul(move(-40,-150,2),turnZ(8))));to(Q.wood('#5a3d28',Q.X,'walnut'),moved(roundBox([-270,-10,0],[-150,10,16],5,2),mul(move(-40,-150,0),turnZ(8))))})
 K.fruit({at:[1010,330,on],list:[[0,0,0,39,'#c4452f'],[82,14,0,37,'#b8542f'],[36,70,0,36,'#a9b04a','pear']]});K.bottle({at:[1220,520,on],fill:'#b8a23c'});K.knifeBlock({at:[-1640,470,on],turn:14});Q.plant({at:[2250,420,on],h:360,r:70,kind:'fern'});K.toaster({at:[-1400,440,on],turn:-8,color:'#7f9aa0'})
 // the farmhouse table at the west end (its legs are obstacles: same places, same width)
 Q.piece({},to=>{const P=Q.wood('#b07f4e',Q.Y,'pine'),q=Q.randoms(5);for(let k=0;k<7;k++){const a=-2430+k*1090/7;to(Q.wood(Q.shade('#b07f4e',(q()-.5)*.14),Q.Y,'pine'),roundBox([a+(k?1:0),-1830,715],[a+1090/7-(k<6?1:0),-720,748],4,2))}
  const leg={color:'#e6dcc8',mat:'paint',rough:.5};to(leg,box([-2380,-1764,600],[-1390,-1738,715]),box([-2380,-812,600],[-1390,-786,715]),box([-2364,-1770,600],[-2336,-780,715]),box([-1434,-1770,600],[-1406,-780,715]))
  for(const [x,y] of [[-1420,-1750],[-1420,-800],[-2350,-1750],[-2350,-800]])to(leg,Q.lathe(x,y,[[0,0],[17,0],[20,6],[18,40],[24,70],[30,150],[32,260],[27,380],[20,420],[30,436],[31,452],[21,466],[25,500],[0,500]],26),roundBox([x-32,y-32,496],[x+32,y+32,715],4,2))})
 const tb=748;Q.throwOver({at:[-1885,-1275,tb-6],turn:90,x0:-150,x1:150,path:[[-560,-90],[-556,6],[-500,6],[0,6],[500,6],[556,6],[560,-90]],color:'#d9cdb2',stripes:'#b0563c'})
 Q.flowers({at:[-1900,-1290,tb+4],h:380,color:'#e9e2d2',c:['#f3efe2','#e0b13f','#d9785f']});Q.bowl({at:[-1640,-1020,tb]});K.jug({at:[-2050,-990,tb],h:180,color:'#5f7f8f'});Q.bookStack({at:[-1600,-1560,tb],turn:20,n:2});Q.mug({at:[-1540,-1330,tb],color:'#7f9aa0',drink:'#4a2f1f',turn:-40})
 Q.basket({at:[-2100,-300,0],r:180,h:260,fill:null});K.pendant({at:[-1885,-1275,1660],style:'dome',color:'#5a7566',cord:640,r:190})
 // chair: turned legs where the plan has them, ladder back, woven rush seat; in its own frame
 const h=chair.half,WD='#a8774a',legM=Q.wood(WD,Q.Z,'oak'),g=[],tp=[],rush=[]
 for(const [u,v] of [[-1,-1],[1,-1]])g.push(moved(Q.lathe(0,0,[[0,0],[13,0],[16.5,14],[17,200],[14,226],[18,238],[14,250],[19,330],[17,420],[14,466],[12,474],[0,476]],18),[1,0,0,0,0,1,0,0,-u*6/430,-v*6/430,1,0,u*h,v*h,0,1]))
 for(const u of [-1,1]){g.push(moved(Q.lathe(0,0,[[0,0],[13,0],[16.5,14],[17,430],[0,430]],18),[1,0,0,0,0,1,0,0,-u*6/430,-6/430,1,0,u*h,h,0,1]));tp.push(tube([[u*(h-6),h-6,425],[u*(h-9),h+8,600],[u*(h-14),h+40,850]],15,12),Q.lathe(u*(h-14.6),h+43,[[0,846],[14,850],[9,862],[15,874],[14,888],[7,897],[0,898]],16))}
 for(const z of [292,350])for(const [a,b] of [[[-1,-1],[1,-1]],[[-1,1],[1,1]]])tp.push(tube([[a[0]*(h-4),a[1]*(h-4),z],[0,a[1]*(h-4),z],[b[0]*(h-4),b[1]*(h-4),z]],8,8));for(const u of [-1,1])tp.push(tube([[u*(h-4),-h+4,322],[u*(h-4),h-4,322]],8,8))
 for(const [z,e] of [[560,46],[670,50],[782,58]]){const y=h+2+(z-430)*.085;tp.push(moved(Q.sheet(16,6,(s,t)=>{const x=(s-.5)*2*(h-16),b=Math.cos(s*Math.PI-Math.PI/2);return [x,14*b,t*(e+12*b*(z>700?1:.4))]}),move(0,y-4,z)),moved(Q.sheet(16,6,(s,t)=>{const x=(s-.5)*2*(h-16),b=Math.cos(s*Math.PI-Math.PI/2);return [x,14*b+11,t*(e+12*b*(z>700?1:.4))]}),move(0,y-4,z)),tube([...Array(13)].map((_,k)=>{const s=k/12,b=Math.cos(s*Math.PI-Math.PI/2);return [(s-.5)*2*(h-16),y+1.5+14*b,z+e+12*b*(z>700?1:.4)]}),5.6,6),tube([...Array(13)].map((_,k)=>{const s=k/12,b=Math.cos(s*Math.PI-Math.PI/2);return [(s-.5)*2*(h-16),y+1.5+14*b,z]}),5.6,6))}
 const S=h+22,rushSide=(k,dark)=>{const T=turnZ(k*90),p=[];for(let j=0;j<17;j++){const d=j/17,e=S*(1-d),z=456-7*(1-(1-d)*(1-d))+Math.sin(j*2.1)*.6;p.push(moved(tube([[-e+4,-e+6,z-5],[-e*.5,-e+5,z-5.5],[e*.5,-e+5,z-5.5],[e-4,-e+6,z-5]],6.6,6),T))}return p}
 rush.push(...[0,1,2,3].flatMap(k=>rushSide(k)));const under=P3.puff?[]:[Q.puff([-S+3,-S+3,430],[S-3,S-3,449],9,1,1,0,3)]
 chair.obj=put(merge(g),{...legM});chair.top=put(merge(tp),{...Q.wood(WD,Q.X,'oak'),hide:seatInTheWay});chair.seat=put(merge(rush),{color:'#cfae74',mat:'wicker',hide:seatInTheWay});chair.under=put(merge(under),{color:'#a98a56',mat:'wicker',hide:seatInTheWay})
 // laundry mat: ribbed, with a sewn edge, as thin as before; and the dish with the damp pad, white enamel with a blue rim
 const mx=MAT.x0+130,rib=[];for(let x=mx+16;x<MAT.x1-14;x+=9)rib.push(box([x,MAT.y0+13,1.6],[x+5,MAT.y1-13,2.5]))
 put(roundBox([mx,MAT.y0,0],[MAT.x1,MAT.y1,2],1,1),{color:'#3f5866',mat:'denim'});put(merge(rib),{color:'#54707f',mat:'knit',cast:false});put(tube(K.rrect((mx+MAT.x1)/2,MAT.cy,MAT.x1-mx-8,MAT.y1-MAT.y0-8,12,2),3,8,true),{color:'#e6d9bf',mat:'cotton'})
 put(roundBox([dish.x-dish.hx,dish.y-dish.hy,0],[dish.x+dish.hx,dish.y+dish.hy,1.5],.7,1),{color:'#f4f3ee',mat:'porcelain'});put(tube(K.rrect(dish.x,dish.y,dish.hx*2-4,dish.hy*2-4,12,2.2),2.8,10,true),{color:'#2f5674',mat:'porcelain'})
 dish.obj=put(roundBox([dish.x-dish.hx+4,dish.y-dish.hy+4,1.4],[dish.x+dish.hx-4,dish.y+dish.hy-4,3],1.4,1),{color:'#b9d3da',mat:'glass',cast:false})
 // the plastic mug: axis along +x from its base at 0 to its mouth, handle towards +y; red outside, cream inside
 const ax=Q.turnY(90),skin=(p,c,rough=.3)=>put(moved(Q.lathe(0,0,p,44),ax),{color:c,mat:'plastic',rough}),red='#d2452e',grip=[];for(let k=0;k<=14;k++){const t=k/14,a=(-90+180*t)*D;grip.push([50+27*Math.sin(a),38+25*Math.pow(Math.cos(a),.72),0])}grip[0][1]=33;grip[14][1]=36
 cup.objs=[skin([[0,1.5],[24,1.5],[25,0],[31,0],[34,3],[35.4,14],[39.6,91],[39.6,91],[40,95],[38.8,96]],red),skin([[38.8,96],[37.4,95],[37,91],[33,14],[30,5],[0,4]],'#f1e6d0'),put(tube(grip,5,10),{color:red,mat:'plastic',rough:.3}),skin([[36.9,42],[37.4,43],[38.1,55],[37.8,56]],'#f1e6d0')]
 cup.obj=cup.objs[0]
 scene.centre=[-150,-600,300];scene.radius=2450;scene.sky='#e9e3d5';scene.sun=P3.norm([-.5,-.62,1.05]);scene.floorlight=[.30,.262,.215]
}
/** The seat is left out of the picture (its shadow stays) while it is between the camera and what it looks at. */
function seatInTheWay(e){if(view.dist>2300)return false;const a=view.at,k=(445-a[2])/(e[2]-a[2]);if(!(k>0&&k<1))return false;const q=toBody([...chair.c,chair.a],[a[0]+(e[0]-a[0])*k,a[1]+(e[1]-a[1])*k]);return Math.abs(q[0])<chair.half+110&&Math.abs(q[1])<chair.half+110}
const cupAxis=()=>[Math.cos(cup.a*D),Math.sin(cup.a*D)],HANDLE=48     // the mug rolls until its handle rests on the floor, half way along it
const handleAt=()=>{const [c,s]=cupAxis(),o=cup.side*Math.cos(30*D)*64;return [cup.pos[0]+c*HANDLE-s*o,cup.pos[1]+s*HANDLE+c*o,9]}
function cupModel(){
 const t=clamp(cup.tip,0,1),up=(1-t)*90,roll=-cup.side*30*t+(cup.wob||0)          // t: 0 standing, 1 on its side
 return mul(mul(move(cup.pos[0],cup.pos[1],(cup.r+1)*Math.sin(t*Math.PI/2)),turnZ(cup.a)),mul([Math.cos(up*D),0,Math.sin(up*D),0,0,1,0,0,-Math.sin(up*D),0,Math.cos(up*D),0,0,0,0,1],turnX(cup.side>0?roll:roll+180)))
}

// ---- pads on the robot, on the mat and on the floor
const DECK=[30,25,80],COL='#8cc4d6'                                // the middle of the stack on the tray, and the height of the lowest pad's underside (body frame)
const NPADS=8,Q3={open:42,shut:13}
function makePads(){
 const g=roundBox([-PS/2,-PS/2,0],[PS/2,PS/2,PTH],2.6,3),lp=merge([ring([0,0,PTH+5],7,1.7,[0,1,0],18),roundBox([-9,-4,PTH-.6],[9,4,PTH+.9],.7,1)]),hem=tube(DECOR_KITCHEN.rrect(0,0,PS-1,PS-1,4,PTH*.5),2,6,true)
 for(let k=1;k<=NPADS;k++)pads.push({k,where:'tray',pos:[0,0,0],yaw:0,V:new Float64Array(PN*PN),S:new Float64Array(PN*PN),press:0,rate:0,off:0,fresh:true,obj:put(g,{color:COL,mat:'velvet'}),hem:put(hem,{color:'#3f7183',mat:'cotton',cast:false}),loop:put(lp,{color:'#e8622a',mat:'cotton'})})
 deckObj=put(merge([roundBox([DECK[0]-50,DECK[1]-50,DECK[2]-5],[DECK[0]+50,DECK[1]+50,DECK[2]-.5],3,2),...[[-13,-18],[49,44],[-13,44],[49,-18]].map(([x,y])=>cylinder([x,y,44],[x,y,DECK[2]-3],4,8))]),{color:'#2b2f33',mat:'plastic'})
}
let deckObj
const trayPads=()=>pads.filter(p=>p.where==='tray'),level=p=>p.k-1
function restock(){for(const p of pads){p.V.fill(0);p.S.fill(0);p.where='tray';p.press=p.rate=p.off=0;p.fresh=true;p.used=false;p.wipe=''}
 dish.left=DAMP;held.pad=null;held.cup=false}
const DAMP=14,dish={left:14,x:MAT.first,y:MAT.cy,hx:62,hy:44,obj:null}   // ml of clean water in the dish, for damping one pad

// ---- spilling
function spill(x,y,opts={}){
 const w=liquid,kind=choice.kind==='random'?pick(Object.keys(LIQUIDS)):choice.kind,ml=choice.ml||Math.round(150+rnd()*100)
 hgt.fill(0);sol.fill(0);fx.fill(0);fy.fill(0);ever.fill(0);passed.fill(0);wall.fill(0);tried.fill(0);layFloor()
 for(const [lx,ly] of chairLegs())for(let u=-20;u<=20;u+=2.5)for(let v=-20;v<=20;v+=2.5)if(hyp(u,v)<chair.r){const k=cellAt(lx+u,ly+v);if(k>=0)wall[k]=1}
 Object.assign(w,{kind,want:ml,spilled:0,added:0,air:0,awake:1,bb:[0,-1,0,-1]});footload.fill(0)
 let a=opts.a??rnd()*360;if(y>-140)a=wrap(-90+(rnd()-.5)*150);cup.side=rnd()<.5?1:-1
 // the mug must not land in a chair leg or the cabinets
 for(let n=0;n<40;n++){const c=Math.cos(a*D),s=Math.sin(a*D),pts=[-10,30,70,110].map(d=>[x-c*(130-d),y-s*(130-d)]);if(pts.every(p=>p[1]<-60&&chairLegs().every(l=>hyp(p[0]-l[0],p[1]-l[1])>85)))break;a=rnd()*360}
 cup.a=wrap(a);cup.pos=[x-Math.cos(a*D)*125,y-Math.sin(a*D)*125];cup.tip=0;cup.gone=false;cup.moved=cup.soft=false
 w.pour={t:-.55,left:ml*1000,total:ml*1000,x,y,a}
 state.wet=state.trace=0;state.bad=0;state.missed=null;state.time=0;state.stuck=false;state.swaps=0;state.peak=0;state.log=[];restock();tallyFloor()
}
function pourStep(dt){
 const w=liquid,p=w.pour;if(!p)return;p.t+=dt;cup.tip=clamp((p.t+.4)/.4,0,1);cup.tip*=cup.tip;cup.wob=p.t>0?Math.sin(p.t*14)*7*Math.exp(-p.t*2.6):0
 if(p.t<0)return
 const c=Math.cos(p.a*D),s=Math.sin(p.a*D);if(!p.drops){p.drops=true;const n=5+Math.floor(rnd()*9);for(let k=0;k<n;k++){const b=(p.a+(rnd()-.5)*110)*D,d=130+rnd()*210,v=50+rnd()*rnd()*380,x=p.x+Math.cos(b)*d,y=p.y+Math.sin(b)*d;if(y<KICK-10&&cellAt(x,y)>=0){const q=addAt(x,y,v>150?DX*1.5:DX*.5,v);p.left-=q;w.spilled+=q/1000}}}
 let v=Math.min(p.left,p.total*2.1*Math.exp(-p.t/.55)*dt+p.total*.03*dt);if(p.left<p.total*.004)v=p.left
 const x=p.x-c*20,y=p.y-s*20,q=addAt(x,y,27,v,[c*420,s*420]);p.left-=q;w.spilled+=q/1000;if(p.left<=1e-6||!q){w.pour=null;state.settle=2.2}
}

function dipping(p,dt){
 if(dish.left<=0||p.pos[2]>3||Math.abs(p.pos[0]-dish.x)>90||Math.abs(p.pos[1]-dish.y)>90)return
 const c=Math.cos(p.yaw*D),s=Math.sin(p.yaw*D),got=[];for(let a=0;a<PN;a++)for(let b=0;b<PN;b++){const u=(b+.5)*PCELL-PS/2,v=(a+.5)*PCELL-PS/2;if(Math.abs(p.pos[0]+c*u-s*v-dish.x)<dish.hx-3&&Math.abs(p.pos[1]+s*u+c*v-dish.y)<dish.hy-3)got.push(a*PN+b)}
 if(!got.length)return;const q=Math.min(dish.left,got.length*.12*dt);dish.left-=q;liquid.added+=q;for(const n of got)p.V[n]+=q*1000/got.length;p.fresh=true
}

/** A pad (or anything else on the floor plan) that runs into the light mug shoves it along. */
function shove(b){
 if(cup.gone||held.cup||liquid.pour)return
 for(const o of cupBoxes(cup.pos,cup.a)){
  let best=null,apart=false
  for(const e of [b,o])for(const k of [0,90]){
   const a=(e.a+k)*D,n=[Math.cos(a),Math.sin(a)],d=(o.c[0]-b.c[0])*n[0]+(o.c[1]-b.c[1])*n[1]
   const w=[b,o].reduce((t,q)=>t+q.h[0]*Math.abs(Math.cos(q.a*D-a))+q.h[1]*Math.abs(Math.sin(q.a*D-a)),0),g=w-Math.abs(d);if(g<=0){apart=true;break}
   if(!best||g<best.g)best={g,n,s:d<0?-1:1}
  }
  if(apart||best.g<.2)continue
  const to=[cup.pos[0]+best.n[0]*best.s*best.g,cup.pos[1]+best.n[1]*best.s*best.g];if(cupBoxes(to,cup.a).some(q=>blocked(q,0,true,[],circlesNow())))continue
  cup.pos=to;state.shoved=(state.shoved||0)+best.g
 }
}

// ---- what the robot's feet touch
const footload=new Float64Array(4),footS=new Float64Array(4),wasUp=[false,false,false,false],wetNow=[false,false,false,false]
function feetTouch(){
 for(let i=0;i<4;i++){
  const armed=sim.arm&&sim.arm.leg===i;if(armed||sim.air[i]){wasUp[i]=true;wetNow[i]=false;continue}
  const f=sim.feet[i],landed=wasUp[i];wasUp[i]=false;let top=0,dirt=0,kk=-1
  for(const [u,v] of [[0,0],[8,0],[-8,0],[0,8],[0,-8],[6,6],[-6,6],[6,-6],[-6,-6]]){const k=cellAt(f[0]+u,f[1]+v);if(k<0)continue;if(!grout[k]&&hgt[k]>top){top=hgt[k];kk=k}if(sol[k]>dirt||hgt[k]>.002)dirt=1}
  if(top>FREE){if(!wetNow[i]){wetNow[i]=true;state.wet++;state.log.push(['wet',Math.round(state.time),i,state.what,sim.pose.map(Math.round)])}
   const q=Math.min(40-footload[i],hgt[kk]*DX*DX*.5);if(q>0){const m=sol[kk]*q/hgt[kk];hgt[kk]-=q/(DX*DX);sol[kk]-=m/(DX*DX);footload[i]+=q;footS[i]+=m}}
  else{wetNow[i]=false;if(landed){if(dirt)state.trace++
   if(footload[i]>.5){const k=cellAt(f[0],f[1]);if(k>=0&&!wall[k]){const q=footload[i]*.35,m=footS[i]*.35,at_=[];for(const u of [-2,-1,0,1,2])for(const v of [-2,-1,0,1,2])if(u*u+v*v<6){const n=k+u+v*NI;if(n>=0&&n<N&&!wall[n])at_.push(n)}for(const n of at_){hgt[n]+=q/at_.length/(DX*DX);sol[n]+=m/at_.length/(DX*DX)}footload[i]-=q;footS[i]-=m;floorDirty=true}}}}
 }
}

// ---- where the arm can put a pad: in the frame of the robot's pose, claw standing on the pad
const HIPX=C.HX,HIPY=C.HY,LEANOUT=P3.leanFor(0,[0,1,2,3].map(i=>home(i)))
function armAt(x,y,z,claw,last){                                      // joints that put the claw at x, y (body frame) and z above the floor
 let best=null;for(const bend of [-1,1]){const q=solve(0,[x,y,z-sim.h],GRIPAT,bend,claw);if(!q||!allowed(0,q))continue;const p=q[1]-q[2];if(p<-140||p>30)continue;const c=last?Math.max(Math.abs(q[1]-last[1]),Math.abs(q[2]-last[2])):Math.abs(p+75);if(!best||c<best.c)best={q,c}}
 return best&&best.q
}
sim.h=set.height
const SPOTS=[];for(let r=36;r<=90;r+=9)for(let a=-25;a<=90;a+=5){const x=HIPX+Math.cos(a*D)*r,y=HIPY+Math.sin(a*D)*r
 if(!armAt(x,y,TOP,Q3.shut))continue
 const c=Math.cos(a*D),s=Math.sin(a*D),fr=home(1),u=c*(fr[0]-x)+s*(fr[1]-y),v=-s*(fr[0]-x)+c*(fr[1]-y);if(hyp(Math.max(0,Math.abs(u)-PS/2),Math.max(0,Math.abs(v)-PS/2))<16)continue
 const air=!!armAt(x-LEANOUT[0],y-LEANOUT[1],TOP,Q3.shut)&&!!armAt(x-LEANOUT[0],y-LEANOUT[1],TOP+34,Q3.shut);SPOTS.push({x,y,r,a,air})}
const riding=(a,r)=>({x:HIPX+Math.cos(a*D)*r,y:HIPY+Math.sin(a*D)*r,a,r}),REST=riding(0,63),RIDES=[REST,riding(40,63),riding(-22,72),riding(80,60),riding(0,81),riding(40,81)].map(q=>{while(q.r>45&&[0,45,90,135,180,225,270,315].some(b=>!armAt(q.x-14*Math.cos(b*D),q.y-14*Math.sin(b*D),TOP,Q3.shut)))q=riding(q.a,q.r-3);return q})      // in reach also while the body sways
const MB={x0:-20,y0:-60,n:36,m:40,s:10},reachMask=new Uint8Array(MB.n*MB.m)
for(const p of SPOTS){const c=Math.cos(p.a*D),s=Math.sin(p.a*D);for(let u=-52;u<=52;u+=6.5)for(let v=-52;v<=52;v+=6.5){const x=p.x+c*u-s*v,y=p.y+s*u+c*v,i=Math.floor((x-MB.x0)/10),j=Math.floor((y-MB.y0)/10);if(i>=0&&j>=0&&i<MB.n&&j<MB.m)reachMask[i*MB.m+j]=1}}

// ---- what is in the way. Circles and boxes on the floor plan.
const cupBoxes=(pos,a)=>{const c=Math.cos(a*D),s=Math.sin(a*D),o=cup.side*54;return [{c:[pos[0]+c*48,pos[1]+s*48],a,h:[49,39]},{c:[pos[0]+c*48-s*o,pos[1]+s*48+c*o],a,h:[29,16]}]}
function things(skip,pad){
 const r=[{c:[dish.x,dish.y],a:0,h:[dish.hx,dish.hy]}];if(!cup.gone&&skip!=='cup'&&!(pad&&cup.soft))r.push(...cupBoxes(cup.pos,cup.a))
 for(const p of pads)if((p.where==='mat'||p.where==='floor'||p.where==='lost')&&skip!==p)r.push({c:[p.pos[0],p.pos[1]],a:p.yaw,h:[PS/2,PS/2]})
 return r
}
const TABLE=[[-1420,-800,34],[-1420,-1750,34]]
/** Does a box on the floor plan (centre, angle, half sizes) come within m of anything? low: the pad, which fits under the cabinets and whose soft edge gives a few millimetres. */
function blocked(b,m,low,boxes_,circles){
 const c=Math.cos(b.a*D),s=Math.sin(b.a*D),ey=Math.abs(s)*b.h[0]+Math.abs(c)*b.h[1],ex=Math.abs(c)*b.h[0]+Math.abs(s)*b.h[1]
 if(b.c[1]+ey+(low?Math.min(m,1):m)>(low?KICK+9:-4)||b.c[1]-ey<Y0+10||b.c[0]-ex<X0+10||b.c[0]+ex>X0+NI*DX-10)return true
 for(const q of circles){const x=q[0]-b.c[0],y=q[1]-b.c[1],u=Math.max(0,Math.abs(c*x+s*y)-b.h[0]),v=Math.max(0,Math.abs(-s*x+c*y)-b.h[1]);const g=q[2]+(low?m-6:m);if(u*u+v*v<g*g)return true}
 for(const o of boxes_){                                             // separating axes of two rectangles
  const x=o.c[0]-b.c[0],y=o.c[1]-b.c[1],co=Math.cos(o.a*D),so=Math.sin(o.a*D),cd=Math.abs(c*co+s*so),sd=Math.abs(c*so-s*co)
  if(Math.abs(c*x+s*y)>b.h[0]+o.h[0]*cd+o.h[1]*sd+m||Math.abs(-s*x+c*y)>b.h[1]+o.h[0]*sd+o.h[1]*cd+m||Math.abs(co*x+so*y)>o.h[0]+b.h[0]*cd+b.h[1]*sd+m||Math.abs(-so*x+co*y)>o.h[1]+b.h[0]*sd+b.h[1]*cd+m)continue
  return true
 }
 return false
}
const circlesNow=()=>[...chairLegs().map(l=>[l[0],l[1],chair.r]),...TABLE]
const ROBOTBOX={c:[-3,-5],h:[126,118]}
const inPose=(p,x,y)=>{const o=toWorld(p,[x,y]);return o}
const robotAt=p=>({c:inPose(p,...ROBOTBOX.c),a:p[2],h:ROBOTBOX.h}),padAt=(p,s)=>({c:inPose(p,s.x,s.y),a:p[2]+s.a,h:[PS/2,PS/2]})

// ---- finding the way: x, y and heading on a lattice, 30 mm and 22.5 degrees
let riding_=RIDES[0]
const armBox=(p,q)=>({c:inPose(p,(HIPX+q.x)/2,(HIPY+q.y)/2),a:p[2]+q.a,h:[q.r/2+6,30]}),carryBlocked=(p,q,m,bx,ci)=>blocked(padAt(p,q),m,true,bx,ci)||blocked(armBox(p,q),m,false,bx,ci)
const GS=30,GX0=-1200,GY0=-1320,GNX=84,GNY=42,GT=16,GN=GNX*GNY*GT,TH=360/GT
const okState=new Uint8Array(GN),costs=new Float64Array(GN),prev=new Int32Array(GN),nearWet=new Uint8Array(N)
const stateOf=p=>{const i=clamp(Math.round((p[0]-GX0)/GS),0,GNX-1),j=clamp(Math.round((p[1]-GY0)/GS),0,GNY-1),t=((Math.round(p[2]/TH)%GT)+GT)%GT;return (i*GNY+j)*GT+t}
const poseOf=s=>{const t=s%GT,q=(s-t)/GT,j=q%GNY,i=(q-j)/GNY;return [GX0+i*GS,GY0+j*GS,wrap(t*TH)]}
const HOMES=[0,1,2,3].map(i=>home(i))
/** Shortest times from where the robot stands to every place it can stand, keeping its feet out of the liquid. carry: 'pad', 'cup' or nothing. */
function* explore(carry,force){
 const bx=things(carry==='cup'?'cup':held.pad),bp=bx,ci=circlesNow(),me=robotAt(sim.pose),bn=bx.filter(b=>!blocked(me,2,false,[b],[])),R=liquid.awake>0?7:5               // keep further off while it still moves

 nearWet.fill(0);for(let k=0;k<N;k++)if(hgt[k]>FREE&&!grout[k]){const i=k%NI,j=(k-i)/NI;for(let a=-R;a<=R;a++)for(let b=-R;b<=R;b++)if(a*a+b*b<=R*R+2&&i+a>=0&&i+a<NI&&j+b>=0&&j+b<NJ)nearWet[k+a+b*NI]=1}
 yield
 const feet=[];for(let t=0;t<GT;t++){const c=Math.cos(t*TH*D),s=Math.sin(t*TH*D);feet.push(HOMES.map(h=>[c*h[0]-s*h[1],s*h[0]+c*h[1]]))}
 for(let i=0;i<GNX;i++){for(let j=0;j<GNY;j++)for(let t=0;t<GT;t++){
  const p=[GX0+i*GS,GY0+j*GS,t*TH],n=(i*GNY+j)*GT+t;let v=1
  if(blocked(robotAt(p),13,false,bx,ci))v=hyp(p[0]-sim.pose[0],p[1]-sim.pose[1])<(force?400:bn.length<bx.length?260:75)&&!blocked(robotAt(p),2,false,bn,ci)?5:0      // squeezing out of a tight place it is already in
  else if(carry==='pad'&&carryBlocked(p,riding_,5,bp,ci))v=force||hyp(p[0]-sim.pose[0],p[1]-sim.pose[1])<46?4:0
  else if(carry==='cup'&&cupBoxes(inPose(p,cup.rel[0],cup.rel[1]),p[2]+cup.rel[2]).some(b=>blocked(b,4,true,bx,ci)))v=4
  else for(let f=carry?1:0;f<4;f++){const k=cellAt(p[0]+feet[t][f][0],p[1]+feet[t][f][1]);if(k<0){v=0;break}if(nearWet[k]){v=2;break}if(sol[k]>.0004||hgt[k]>.004)v=3}      // 2: a foot in the liquid, 3: a foot on a damp or sticky trace
  okState[n]=v
 }if(i%10===9)yield}
 costs.fill(1e9);prev.fill(-1);const s0=stateOf(sim.pose),heap=[[0,s0]];costs[s0]=0
 const push=(c,s)=>{let i=heap.length;heap.push([c,s]);while(i){const q=(i-1)>>1;if(heap[q][0]<=c)break;heap[i]=heap[q];i=q}heap[i]=[c,s]}
 const pop=()=>{const r=heap[0],l=heap.pop();if(heap.length){let i=0;for(;;){let a=2*i+1;if(a>=heap.length)break;if(a+1<heap.length&&heap[a+1][0]<heap[a][0])a++;if(heap[a][0]>=l[0])break;heap[i]=heap[a];i=a}heap[i]=l}return r}
 const step=carry?GS/72:GS/105,turnT=carry?TH/36:TH/60,DIRS=[[1,0],[1,1],[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1]];let n=0
 while(heap.length){
  const [c,s]=pop();if(c>costs[s])continue;if(++n%2500===0)yield
  const t=s%GT,q=(s-t)/GT,j=q%GNY,i=(q-j)/GNY
  const go=(m,w)=>{const v=okState[m];if(!v)return;if(v===2)w+=40;else if(v>3)w+=25;else if(v===3)w+=.35;const d=c+w;if(d<costs[m]){costs[m]=d;prev[m]=s;push(d,m)}}
  go(q*GT+(t+1)%GT,turnT);go(q*GT+(t+GT-1)%GT,turnT)
  for(let d=0;d<8;d++){const a=i+DIRS[d][0],b=j+DIRS[d][1];if(a<0||b<0||a>=GNX||b>=GNY)continue
   const rel=Math.cos((d*45-t*TH)*D),l=d&1?1.414:1,m=(a*GNY+b)*GT+t                       // rel: 1 forwards, -1 backwards
   let w=step*l*(carry?1.35-.35*Math.min(1,Math.max(-1,-rel*1.0))+(rel>.4?1.2:0):1.18-.18*rel)
   if(carry==='pad'){const p=poseOf(m),k=cellAt(...inPose(p,REST.x,REST.y));if(k>=0&&passed[k])w*=.72}                // drag along the same lane as before: one trace to wipe, not five
   go(m,w)}
 }
}
const pathTo=s=>{const r=[];for(let k=s;k>=0;k=prev[k])r.push(poseOf(k));return r.reverse()}
/** What there is to gain on the floor, in blocks of 15 mm. */
const BL=3,BNI=Math.ceil(NI/BL),BNJ=Math.ceil(NJ/BL),tried=new Uint8Array(BNI*BNJ)
const worth={
 soak:k=>hgt[k]>FREE&&!grout[k]?hgt[k]*.025:hgt[k]>.35?hgt[k]*.02:0,                      // ml
 damp:k=>!passed[k]&&(sol[k]>(grout[k]?.004:.0005))?.25:0,                                               // cm2
 dry:k=>!passed[k]&&(hgt[k]>(grout[k]?.08:.0011))?.25:0
}
function blocks(kind){const f=worth[kind],m=new Map();for(let k=0;k<N;k++){const w=f(k);if(!w)continue;const i=k%NI,j=(k-i)/NI;if(X0+i*DX>MAT.x0-10&&Y0+j*DX>MAT.y0-6)continue;const b=Math.floor(j/BL)*BNI+Math.floor(i/BL);if(tried[b]>1)continue;m.set(b,(m.get(b)||0)+w)}
 return [...m].map(([b,w])=>[X0+(b%BNI+.5)*BL*DX,Y0+(Math.floor(b/BNI)+.5)*BL*DX,w])}
/** Where the pad can ride for the next walk: places it can slide to from here without meeting anything, else where it is. */
const rides=()=>{const l=RIDES.filter(q=>slideOK(here(),q));l.push(here());return l}
/** The best place to stand next: the most liquid (or area) in reach of the arm for the time it takes. */
function* bestStance(kind,carry,room_){
 if(!carry)return yield* stanceFor(kind,carry,room_)
 let n=0;for(const q of rides()){if(n++>3)break;riding_=q;const b=yield* stanceFor(kind,carry,room_);if(b){b.ride=q;return b}}
 return null
}
function* stanceFor(kind,carry,room_){
 yield* explore(carry);const bl=blocks(kind);if(!bl.length)return null
 let lo=[1e9,1e9],hi=[-1e9,-1e9];for(const b of bl)for(const k of [0,1]){lo[k]=Math.min(lo[k],b[k]);hi[k]=Math.max(hi[k],b[k])}
 let best=null,n=0;const least=kind==='soak'?.12:12
 for(let i=0;i<GNX;i++)for(let j=0;j<GNY;j++){
  const x=GX0+i*GS,y=GY0+j*GS;if(x<lo[0]-330||x>hi[0]+330||y<lo[1]-330||y>hi[1]+330)continue
  if(++n%60===0)yield
  for(let t=0;t<GT;t++){
   const s=(i*GNY+j)*GT+t,v=okState[s];if(v!==1&&v!==3||costs[s]>38)continue
   const c=Math.cos(t*TH*D),q=Math.sin(t*TH*D);let g=0
   for(const b of bl){const dx=b[0]-x,dy=b[1]-y,u=Math.floor((c*dx+q*dy-MB.x0)/10),w=Math.floor((-q*dx+c*dy-MB.y0)/10);if(u>=0&&w>=0&&u<MB.n&&w<MB.m&&reachMask[u*MB.m+w])g+=b[2]}
   if(g<least)continue;const val=Math.min(g,room_)/(costs[s]+(kind==='soak'?14:9));if(!best||val>best.val)best={val,s,gain:g}
  }
 }
 if(best&&kind!=='soak'&&best.val<1)best=null               // a few scraps at the far end are not worth the walk
 if(best){best.path=pathTo(best.s);best.pose=poseOf(best.s)}
 return best
}

// ---- moving
const state={what:'Waiting',said:'',busy:false,time:0,wet:0,trace:0,bad:0,stage:-1,stuck:false,swaps:0,peak:0,settle:0,log:[],missed:null}
const choice={kind:'random',ml:0}
const say=t=>{if(state.said!==t){state.said=t;$('#task').textContent=t}}
GAITS.Drag={off:[.5,0,.3333,.6667],duty:.67,lean:12,lead:.08,rate:1.1}              // the claw on the pad stays down and slides; the other three feet step one at a time, evenly spaced
const gait=n=>{set.gait=n;set.rate=GAITS[n].rate}
/** Follow a path of poses. */
function* go(path,carry){
 gait(carry?'Drag':'Trot');const end=path[path.length-1],top=carry?74:110,tt=carry?38:58
 const carrying=held.pad&&hold.on
 if(carrying){const h=here();if(hyp(h.x-riding_.x,h.y-riding_.y)>2)yield* slideTo(riding_,90)}
 for(let k=0,n=0;n<240*150;n++){
  for(;k<path.length-1;k++){const p=path[k],d=hyp(p[0]-sim.pose[0],p[1]-sim.pose[1]);if(d>13||Math.abs(wrap(p[2]-sim.pose[2]))>6)break}
  if(k>=path.length-1)break
  const p=path[k],e=toBody(sim.pose,p),d=hyp(...e),da=wrap(p[2]-sim.pose[2]),v=Math.min(top,d*4+8);sim.order=P3.rein([d>3?e[0]*v/d:0,d>3?e[1]*v/d:0,clamp(da*3,-tt,tt)]);yield
 }
 yield* P3.walk(end,carry?40:60,4,1.8);gait('Trot')
}
/** The claw follows a point given in the frame of the robot's pose. x, y, z (above the floor), and it stays there while the body leans or walks. */
const hold={on:false,x:0,y:0,z:0,miss:0,off:0,lost:0}
function follow(){if(!hold.on||!sim.arm)return;const q=armAt(hold.x-sim.lean[0],hold.y-sim.lean[1],hold.z,sim.arm.q[3],sim.arm.q);if(q){sim.arm.q=q;return}
 hold.miss++;const u=HIPX,v=HIPY,x=hold.x-sim.lean[0]-u,y=hold.y-sim.lean[1]-v;for(let d=.5;d<40;d+=d<6?.5:2)for(let b=0;b<360;b+=22.5){const q=armAt(u+x+d*Math.cos(b*D),v+y+d*Math.sin(b*D),hold.z,sim.arm.q[3],sim.arm.q);if(q){sim.arm.q=q;hold.off=Math.max(hold.off,d);return}}hold.lost++}      // just out of reach: as near as the arm gets
const tip=()=>at(mul(P3.robotBase(),frames(0,sim.q[0])[2]),GRIPAT)
function* slide(to,speed=70,safe=null){                               // move the claw over the floor round its hip, so that it never comes too near it
 const a0=Math.atan2(hold.y-HIPY,hold.x-HIPX)/D,r0=hyp(hold.x-HIPX,hold.y-HIPY),T=Math.max(.05,Math.max(Math.abs(to.r-r0),Math.abs(to.a-a0)*D*Math.max(r0,to.r))/speed)
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),e=T>.6?u*u*(3-2*u):u,r=r0+(to.r-r0)*e,a=(a0+(to.a-a0)*e)*D;hold.x=HIPX+Math.cos(a)*r;hold.y=HIPY+Math.sin(a)*r;yield}
}
const inReach=(r,a)=>!!armAt(HIPX+Math.cos(a*D)*r,HIPY+Math.sin(a*D)*r,TOP,Q3.shut)
const slideOK=(from,to)=>{const bx=things(held.pad,true),ci=circlesNow();for(let k=1;k<=8;k++){const r=from.r+(to.r-from.r)*k/8,a=from.a+(to.a-from.a)*k/8;if(!inReach(r,a)||blocked(padAt(sim.pose,{x:HIPX+Math.cos(a*D)*r,y:HIPY+Math.sin(a*D)*r,a}),1,true,bx,ci))return false}return true}
/** Slide there, or, where a chair leg is in the way, draw the pad in, go round on the near side and out again. False if there is no way: a chair leg cannot be lifted over. */
function* slideTo(s,v){
 const h=here();if(slideOK(h,s)){yield* slide(s,v);return true}
 for(const r of [81,72,63,54,45,36]){const a={r,a:h.a},b={r,a:s.a};if(slideOK(h,a)&&slideOK(a,b)&&slideOK(b,s)){yield* slide(a,v);yield* slide(b,v);yield* slide(s,v);return true}}
 return false
}
const here=()=>({x:hold.x,y:hold.y,r:hyp(hold.x-HIPX,hold.y-HIPY),a:Math.atan2(hold.y-HIPY,hold.x-HIPX)/D})
function* sinkTo(z,rate=60){const a=hold.z,T=Math.max(.05,Math.abs(z-a)/rate);for(let t=0;t<T;t+=TICK){hold.z=a+(z-a)*Math.min(1,(t+TICK)/T);yield}}
function* jaw(a){const q=sim.arm.q[3],T=.35;for(let t=0;t<T;t+=TICK){sim.arm.q=[...sim.arm.q.slice(0,3),q+(a-q)*Math.min(1,(t+TICK)/T)];yield}}
/** Where the claw's pose for a point on the tray is. Folded back over the body, so it is solved here and not by the floor routine. */
function overTray(x,y,z,claw){
 const dx=HIPX-x,dy=HIPY-y,r=hyp(dx,dy),yaw=Math.atan2(dy,dx)/D,X=-r-C.XK,Z=z-C.HB-C.KZ,a=C.FEM,b=hyp(GRIPAT[0],GRIPAT[2]),tp=Math.atan2(GRIPAT[2],GRIPAT[0]),c=(X*X+Z*Z-a*a-b*b)/(2*a*b);if(Math.abs(c)>1)return null
 let best=null;for(const e of [-1,1]){const bd=e*Math.acos(c);let k=(Math.atan2(Z,X)-Math.atan2(b*Math.sin(bd),a+b*Math.cos(bd)))/D;k=wrap(k);const q=[yaw,k,(tp-bd)/D,claw];if(allowed(0,q))best=q}
 return best
}
/** Foot back on the floor, on a dry spot that is not on the pad. */
function* putFootDown(){
 if(!sim.arm)return;hold.on=false;yield* P3.lean(LEANOUT)
 const bx=things(null).filter(b=>hyp(b.c[0]-sim.pose[0],b.c[1]-sim.pose[1])<420);let best=null
 for(const [x,y] of [HOMES[0],[97,92],[90,104],[80,112],[100,60],[118,40],[70,118],[112,112],[96,30]]){
  const w=toWorld(sim.pose,[x,y]),q=place(0,[x-LEANOUT[0],y-LEANOUT[1],-sim.h]);if(!q||!allowed(0,q))continue
  const on=bx.some(b=>{const c=Math.cos(b.a*D),s=Math.sin(b.a*D),u=w[0]-b.c[0],v=w[1]-b.c[1];return Math.abs(c*u+s*v)<b.h[0]+12&&Math.abs(-s*u+c*v)<b.h[1]+12});let wet=0;for(let u=-12;u<=12;u+=6)for(let v=-12;v<=12;v+=6){const k=cellAt(w[0]+u,w[1]+v);if(k>=0&&hgt[k]>FREE&&!grout[k])wet++}
  const cost=(on?50:0)+wet*4+hyp(x-HOMES[0][0],y-HOMES[0][1])*.05;if(!best||cost<best.cost)best={cost,q,w,x,y}
 }
 const up=place(0,[best.x-LEANOUT[0],best.y-LEANOUT[1],-sim.h+26]);if(up&&allowed(0,up))yield* P3.armVia([up[0],up[1],up[2],24],150)
 yield* P3.arm([best.q[0],best.q[1],best.q[2],24],110);sim.feet[0]=[best.w[0],best.w[1],0];sim.from[0]=sim.feet[0].slice();sim.arm=null;yield* P3.lean(null);yield* P3.wait(.15)
}
/** Take the top pad off the stack and set it down at a place in front, straight onto the liquid. */
function* padFromTray(spot,text){
 const p=trayPads().sort((a,b)=>b.k-a.k)[0];state.what='Taking a clean pad';say('Standing on three feet. One front claw takes a clean pad off the stack on its back.')
 yield* P3.freeLeg(0);yield* P3.lean(LEANOUT);const n=trayPads().length-1,z=DECK[2]+n*(PTH-.5)+TOP
 const above=a=>{for(let d=16;d>0;d-=2){const q=overTray(DECK[0],DECK[1],z+d,a);if(q)return q}return overTray(DECK[0],DECK[1],z,a)};yield* P3.armVia(above(Q3.open),210);yield* P3.arm(overTray(DECK[0],DECK[1],z,Q3.open),90);yield* jaw(Q3.shut)
 p.where='claw';held.pad=p;p.off=-sim.q[0][0];p.used=true;state.swaps++
 yield* P3.arm(above(Q3.shut),120)
 hold.x=spot.x;hold.y=spot.y;hold.z=TOP+34;const q=armAt(spot.x-LEANOUT[0],spot.y-LEANOUT[1],hold.z,Q3.shut);yield* P3.armVia(q,190)
 state.what='Laying the pad';say(text||'It lays the pad on the edge of the spill from above, so that nothing is pushed ahead of it.')
 hold.on=true;yield* sinkTo(TOP,70);yield* P3.lean(null)
}
/** Let go of what the claw holds, draw the claw in while the body leans back over the other three feet, and stand on four feet again. */
function* letGo(where){
 yield* jaw(Q3.open);if(held.pad){held.pad.where=where;held.pad.press=0;held.pad=null}held.cup=false;yield* sinkTo(hold.z+30,110)
 const h=here(),a=sim.lean.slice(),T=.7;for(let t=0;t<T;t+=TICK){const u=t/T,e=u*u*(3-2*u),r=h.r+(Math.min(h.r,58)-h.r)*e;hold.x=HIPX+Math.cos(h.a*D)*r;hold.y=HIPY+Math.sin(h.a*D)*r;sim.leanAim=mix(a,LEANOUT,e);yield}
 yield* putFootDown()
}
const loadNow=()=>held.pad?padLoad(held.pad):0
function under(sp,f){const b=padAt(sim.pose,sp),c=Math.cos(b.a*D),s=Math.sin(b.a*D);let g=0;for(let u=-50;u<=50;u+=5)for(let v=-50;v<=50;v+=5){const k=cellAt(b.c[0]+c*u-s*v,b.c[1]+s*u+c*v);if(k>=0&&!wall[k])g+=f(k)}return g*(110*110)/(21*21*25)}
const freeSpots=air=>{const bx=things(held.pad,!air),ci=circlesNow();return SPOTS.filter(s=>(!air||s.air)&&!blocked(padAt(sim.pose,s),2,true,bx,ci))}
/** Mark what could not be got from here, so that it is not tried for ever. */
function giveUpNear(kind){const f=worth[kind];for(let k=0;k<N;k++)if(f(k)){const i=k%NI,j=(k-i)/NI,q=toBody(sim.pose,[X0+(i+.5)*DX,Y0+(j+.5)*DX]),u=Math.floor((q[0]-MB.x0)/10),w=Math.floor((q[1]-MB.y0)/10);if(u>=0&&w>=0&&u<MB.n&&w<MB.m&&reachMask[u*MB.m+w])mark.add(Math.floor(j/BL)*BNI+Math.floor(i/BL))}for(const b of mark)tried[b]=Math.min(9,tried[b]+1);mark.clear()}
const mark=new Set()
/** Soak up what is in reach from here: put the pad where the most liquid is, wait, press, move on. */
function* soakHere(){
 for(let n=0;n<14&&loadNow()<FULL;n++){
  const from=here();let best=null;for(const s of freeSpots(false)){const g=under(s,worth.soak)-hyp(s.x-from.x,s.y-from.y)*.004;if(g>.15&&(!best||g>best.g)&&(hyp(s.x-from.x,s.y-from.y)<4||slideOK(from,s)))best={g,s}}
  if(!best)break
  state.what='Soaking it up';say('The pad soaks up '+LIQUIDS[liquid.kind].name.toLowerCase()+'. The robot stands on the dry side and works from the edge inwards.')
  yield* slide(best.s,60)
  for(let t=0;t<3.2&&loadNow()<FULL;t+=.25){yield* P3.wait(.25);if(t>.5&&held.pad.rate<.8)break}
  if(n%2===0){state.what='Pressing the pad';for(let t=0;t<.35;t+=TICK){held.pad.press=t/.35;yield}const w=here(),k=w.r>54?1:0;if(k)yield* P3.lean([12*Math.cos(w.a*D),12*Math.sin(w.a*D)]);yield* P3.wait(.45);if(k)yield* P3.lean(null);held.pad.press=0}
 }
 giveUpNear('soak')
}
/** Wipe everything in reach from here in arcs, like a windscreen wiper. */
function* wipeHere(kind){
 const f=worth[kind];state.what=kind==='damp'?'Damp wipe':'Dry wipe'
 for(const r of [90,63,36]){
  const free=freeSpots(false).filter(s=>s.r===r);let runs=[],last=null;for(const s of free){if(!last||s.a-last.a>5.1)runs.push([]);runs[runs.length-1].push(s);last=s}
  runs=runs.map(q=>{let a=0,b=q.length-1;while(a<=b&&under(q[a],f)<1.2)a++;while(b>=a&&under(q[b],f)<1.2)b--;return q.slice(a,b+1)}).filter(q=>q.length)
  for(const q of runs){const h=here(),fwd=Math.abs(q[0].a-h.a)<=Math.abs(q[q.length-1].a-h.a),a=fwd?q[0]:q[q.length-1],b=fwd?q[q.length-1]:q[0]
   if(yield* slideTo(a,130))yield* slide(b,95)}
 }
 giveUpNear(kind)
}
/** Can the claw, open and with the body leaned back, come down on a pad lying there? */
const canRegrip=(x,y)=>[34,18,0].every(d=>[-4,0,4].every(e=>armAt(x+e-LEANOUT[0],y-LEANOUT[1],TOP+d,Q3.open)&&armAt(x-LEANOUT[0],y+e-LEANOUT[1],TOP+d,Q3.open)))
/** Take hold again of the pad it let go of when it was stopped. It has not walked since. */
function* regrip(p){
 const l=toBody(sim.pose,p.pos);yield* P3.freeLeg(0);yield* P3.lean(LEANOUT);let q=null,up=34;for(;up>6&&!q;up-=4)q=armAt(l[0]-sim.lean[0],l[1]-sim.lean[1],TOP+up,Q3.open);if(!q||!armAt(l[0]-sim.lean[0],l[1]-sim.lean[1],TOP,Q3.open)){yield* putFootDown();return false}
 yield* P3.armVia(q,190);hold.x=l[0];hold.y=l[1];hold.z=TOP+up+4;hold.on=true;yield* sinkTo(TOP,80);yield* jaw(Q3.shut)
 p.off=wrap(p.yaw-sim.pose[2]-sim.q[0][0]);p.where='claw';held.pad=p;yield* P3.lean(null);return true
}
/** Take a clean pad to the dish of water and let it soak that up. */
function* dampPad(){
 yield* explore('');const by=dish.y-dish.hy-138,x=dish.x+HIPY,g=stateOf([x,-360,90]);if(costs[g]>8e5)return false
 yield* go(pathTo(g),false);yield* P3.walk([x,by,90],50,2.5,1.2)
 const s=SPOTS.filter(s=>s.air&&s.a===0).sort((a,b)=>b.r-a.r)[0];yield* padFromTray(s,'It lays a clean pad into the dish of water.')
 state.what='Wetting the pad';yield* slide({r:88,a:0},50);for(let t=0;t<4&&dish.left>.3;t+=.1)yield* P3.wait(.1);yield* P3.wait(.8);yield* slide(REST,60);gait('Drag');yield* P3.walk([x,-360,90],40,6,3);gait('Trot');return true
}
/** Drag the pad in the claw to the next free place on the mat, walking backwards so that the feet go ahead of its trace. */
function* toMat(){
 const p=held.pad;if(!p)return;let k=1;while(k<MAT.n-1&&pads.some(q=>q.where==='mat'&&Math.abs(q.pos[0]-spotX(k))<60))k++
 state.what='Dragging the pad away';const g=padLoad(p)
 say('Swapping the pad: it holds '+Math.round(g)+' ml and weighs '+Math.round(g+PMASS)+' g. The robot drags it to the laundry mat, walking backwards, ahead of the thin trace the pad leaves.');state.peak=Math.max(state.peak,padForce(p))
 const x=spotX(k)+HIPY,goal=stateOf([x,-360,90]);let way=null
 for(const force of [false,true]){for(const q of rides()){riding_=q;yield* explore('pad',force);if(costs[goal]<8e5&&(!way||costs[goal]<way.c-3))way={c:costs[goal],q,path:pathTo(goal)};if(way&&way.c<hyp(sim.pose[0]-x,sim.pose[1]+360)/72*1.5+8)break}if(way)break}
 if(!way){state.log.push(['no way',Math.round(state.time),sim.pose.map(Math.round)]);yield* letGo('floor');p.where='lost';state.boxed=true;return}      // never walk through the furniture
 riding_=way.q;yield* go(way.path,true);yield* slideTo(REST,60)
 state.what='Leaving the pad on the mat';gait('Drag');yield* P3.walk([x,-360,90],40,4,1.5);yield* P3.walk([x,MAT.cy-178,90],40,2.5,1.2);gait('Trot')
 yield* slide({r:88,a:0},60);yield* P3.lean([12,0]);yield* letGo('mat');yield* P3.walk([sim.pose[0],-345,90],60,8,4)
}
const footWet=w=>{for(let u=-12;u<=12;u+=6)for(let v=-12;v<=12;v+=6){const k=cellAt(w[0]+u,w[1]+v);if(k<0||hgt[k]>FREE&&!grout[k])return true}return false}
/** Pull the mug out of the spill by its handle, if there is a place to stand with dry feet from which the claw reaches it. */
function* moveCup(){
 yield* explore('');let best=null;const h=handleAt(),bx=things(null),ci=circlesNow()
 for(let t=0;t<GT;t++)for(let a=-20;a<=75;a+=9.5)for(let r=58;r<=89;r+=5){
  const lx=HIPX+Math.cos(a*D)*r,ly=HIPY+Math.sin(a*D)*r,c=Math.cos(t*TH*D),q=Math.sin(t*TH*D),p=[h[0]-c*lx+q*ly,h[1]-q*lx-c*ly,wrap(t*TH)],n=stateOf(p);let near=null
  for(const [u,v] of [[0,0],[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1],[2,0],[-2,0],[0,2],[0,-2]]){const m=n+(u*GNY+v)*GT;if(m>=0&&m<GN&&(okState[m]===1||okState[m]===3)&&costs[m]<38&&(!near||costs[m]+hyp(u,v)*.4<near.c))near={m,c:costs[m]+hyp(u,v)*.4}}
  if(!near||best&&near.c+Math.abs(a)*.02>=best.c||blocked(robotAt(p),2,false,bx,ci)||HOMES.some(f=>footWet(inPose(p,...f))))continue
  if(!armAt(lx,ly,h[2],Q3.shut)||!armAt(lx-LEANOUT[0],ly-LEANOUT[1],h[2]+26,Q3.open)||!armAt(lx-LEANOUT[0],ly-LEANOUT[1],h[2],Q3.open))continue
  best={c:near.c+Math.abs(a)*.02,m:near.m,p}
 }
 if(!best)return false
 phase(2);state.what='Moving the mug';say('The mug’s handle is in reach now. The robot goes to it on the dry side.')
 yield* go([...pathTo(best.m),best.p],false);const l=toBody(sim.pose,h);yield* P3.freeLeg(0);yield* P3.lean(LEANOUT)
 const ready=(z,c)=>armAt(l[0]-sim.lean[0],l[1]-sim.lean[1],z,c),q=ready(h[2]+26,Q3.open);if(!q||!ready(h[2],Q3.open)){yield* putFootDown();return false}
 yield* P3.armVia(q,180);hold.x=l[0];hold.y=l[1];hold.z=h[2]+26;hold.on=true;yield* sinkTo(h[2],60);yield* jaw(Q3.shut+5);held.cup=true;cup.rel=[...toBody(sim.pose,cup.pos),wrap(cup.a-sim.pose[2])];yield* P3.lean(null)
 say('It has the mug by the handle and pulls it backwards, clear of the spill.')
 yield* explore('cup');const bx2=things('cup');let goal=null
 for(let s=0;s<GN;s++){if(okState[s]!==1&&okState[s]!==3||costs[s]>60)continue;const w=poseOf(s),c=toWorld(w,[cup.rel[0]+Math.cos(cup.rel[2]*D)*48,cup.rel[1]+Math.sin(cup.rel[2]*D)*48]);if(c[1]>-90||c[0]>MAT.x0-140&&c[1]>-640||(goal&&costs[s]>=goal.c))continue      // not under the cabinets, nor in front of the mat
  if(blocked({c,a:w[2]+cup.rel[2],h:[56,70]},12,false,bx2,ci))continue;let near=false;for(let a=0;a<360&&!near;a+=20)for(const r of [0,60,120,170]){const k=cellAt(c[0]+Math.cos(a*D)*r,c[1]+Math.sin(a*D)*r);if(k>=0&&(hgt[k]>FREE||ever[k])){near=true;break}}
  if(!near&&!footWet(inPose(w,...HOMES[0]))&&!footWet(inPose(w,97,92)))goal={c:costs[s],s}}
 if(goal)yield* go(pathTo(goal.s),true)
 yield* letGo('');cup.moved=true;tried.fill(0);gait('Trot');yield* backOff();return true
}
/** One step away from what was just put down. */
function* backOff(){const p=sim.pose.slice(),w=inPose(p,-70,-20);if(!blocked(robotAt([w[0],w[1],p[2]]),6,false,things(null),circlesNow()))yield* P3.walk([w[0],w[1],p[2]],60,8,5)}

// ---- the job. It looks at the floor before every move, so it can be stopped and started again at any point.
const STEPS=['Lay a pad on the edge of the spill, press it, move inwards','Swap the pad when it is full: drag it to the laundry mat','Pull the mug out of the way once its handle is in reach','Wet a clean pad in the dish and wipe off the sticky film','Wipe dry']
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k===n?'now':k<n&&n>2&&(k!==2||cup.moved)||k===2&&cup.moved?'done':'';li.hidden=k===3&&!LIQUIDS[liquid.kind].sticky})}
function* job(){
 state.busy=true;state.boxed=false;app.paused=false;markButtons();hold.on=!!held.pad;const L=LIQUIDS[liquid.kind];tried.fill(0);state.stuck=false
 state.what='Looking';say('Looking at the spill, and waiting until it has stopped spreading.');for(let t=0;t<20&&(liquid.pour||liquid.awake>0);t+=TICK)yield;yield* P3.wait(.4)
 let out_=false
 for(let round=0;round<30;round++){
  phase(0);tallyFloor();if(!cup.moved&&!held.pad&&!pads.some(p=>p.where==='floor')){yield* moveCup();phase(0)}
  const loose=pads.find(p=>p.where==='floor');if(loose&&loose.wipe)break                 // stopped while wiping: go on with that pad below
  if(amounts.free<.4&&!held.pad&&!loose)break
  if(!held.pad&&loose){state.what='Picking up a pad';say('Picking up the pad it left on the floor.');if(!(yield* regrip(loose))){loose.where='lost';continue}}
  let worked=false
  while(loadNow()<FULL-3){
   if(!held.pad&&!trayPads().length){out_=true;break}
   state.what='Choosing where to stand';const b=yield* bestStance('soak',held.pad?'pad':'',FULL-loadNow());if(!b)break
   state.what='Walking';if(!held.pad)say('Walking to the next dry place at the edge of the spill.');yield* go(b.path,!!held.pad)
   if(!held.pad){const s=freeSpots(true).map(s=>[under(s,worth.soak),s]).sort((x,y)=>y[0]-x[0])[0];if(!s||s[0]<.1){giveUpNear('soak');continue}yield* padFromTray(s[1])}
   yield* soakHere();worked=true
  }
  if(held.pad){phase(1);yield* toMat();if(state.boxed)break}else if(!worked){tallyFloor();if(!cup.moved&&!cup.soft&&amounts.free>1&&trayPads().length>1){cup.soft=true;tried.fill(0);say('The mug’s handle cannot be reached with dry feet, so the pad nudges the mug along.');continue}break}
  if(out_)break
 }
 if(!state.boxed)for(const kind of L.sticky?['damp','dry']:['dry']){
  const loose=pads.find(p=>p.where==='floor');if(loose&&loose.wipe==='dry'&&kind==='damp')continue
  phase(kind==='damp'?3:4);passed.fill(0);tried.fill(0);if(loose){state.what='Picking up a pad';say('Picking up the pad it left on the floor.');if(!(yield* regrip(loose)))loose.where='lost'}
  if(kind==='damp'&&!held.pad){if(!trayPads().length||dish.left<5)continue;state.what='Walking';say('Dried '+L.name.toLowerCase()+' stays sticky, so a dry pad is not enough. The robot wets a clean pad in the dish of water by the mat.');if(!(yield* dampPad()))continue;passed.fill(0)}
  for(let n=0;n<40;n++){
   const b=yield* bestStance(kind,held.pad?'pad':'',260);if(!b)break
   if(!held.pad&&!trayPads().length){out_=true;break}
   state.what='Walking';yield* go(b.path,!!held.pad)
   if(!held.pad){const s=freeSpots(true).map(s=>[under(s,worth[kind]),s]).sort((x,y)=>y[0]-x[0])[0];if(!s){giveUpNear(kind);continue}yield* padFromTray(s[1])}
   held.pad.wipe=kind;say(kind==='damp'?'Damp wipe: the water in the pad loosens the sticky film and the pad takes it up.':'Dry wipe: taking up the last thin film.');yield* wipeHere(kind)
  }
  if(held.pad)yield* toMat();if(state.boxed)break
 }
 state.what='Stepping away';yield* explore('');{let s=-1,c=1e9;for(let q=0;q<GN;q++)if(okState[q]===1&&costs[q]<8e5){const p=poseOf(q),d=hyp(p[0]-START[0],p[1]-START[1])/90+costs[q]*.2+Math.abs(wrap(p[2]-150))*.01;if(d<c){c=d;s=q}}if(s>=0)yield* go(pathTo(s),false)}
 tallyFloor();phase(5);state.busy=false;state.what='Done'
 const left=amounts.free,used=pads.filter(p=>p.used).length
 say((left<1?'Done in ':'Stopped after ')+clock(state.time)+'. '+(left<1?'The liquid is up':left.toFixed(1)+' ml is still on the floor'+(out_?' and the clean pads have run out':', where the pad could not get to'))+': '+used+' pads used, '+amounts.film.toFixed(1)+' ml left as film'+(L.sticky?', '+Math.round(amounts.solids)+' mg of sticky residue out of '+(liquid.spilled*L.solids).toFixed(0)+' g':'')+'. '+(state.boxed?'It found no way past the furniture with its last pad and left it on the floor. ':'')+(L.sticky&&!pads.some(p=>p.wipe==='damp')?'The damp wipe was not done, so the floor is still sticky. ':'')+(state.wet?state.wet+' time'+(state.wet>1?'s':'')+' a foot touched liquid.':'No foot touched liquid.')+(pads.some(p=>p.where==='lost')?' One pad could not be picked up again and is still on the floor.':'')+' The pads on the mat are for a person to wash.')
}
function* halt(){
 state.what='Stopping';sim.order=[0,0,0];while(!P3.still())yield
 if(sim.arm){
  if(held.pad||held.cup){
   if(!hold.on){                                                    // the pad is in the air on its way over: carry on to the floor
    yield* P3.lean(LEANOUT);const s=freeSpots(true).sort((a,b)=>under(b,worth.soak)-under(a,worth.soak))[0]||REST;hold.x=s.x;hold.y=s.y;hold.z=TOP+34;const q=armAt(s.x-LEANOUT[0],s.y-LEANOUT[1],hold.z,Q3.shut);if(q)yield* P3.armVia(q,190);hold.on=true}
   if(held.pad&&hold.z>TOP)yield* sinkTo(TOP,80);{const h=here(),l=SPOTS.filter(s=>s.air&&s.r<=63&&canRegrip(s.x,s.y)&&slideOK(h,s)).sort((a,b)=>hyp(a.x-h.x,a.y-h.y)-hyp(b.x-h.x,b.y-h.y));if(l.length)yield* slide(l[0],70);else if(h.r>58)yield* slide({r:58,a:h.a},70)}yield* letGo('floor')
  }else{hold.on=false;yield* putFootDown()}
 }else yield* P3.lean(null)
 hold.on=false;gait('Trot');state.busy=false;state.what='Stopped';phase(-1);say('Stopped. The robot stands on four feet. Press Clean it up to carry on from here.')
}

// ---- every tick
let liqT=0,tallyT=0
app.tick=dt=>{
 clockSim+=dt;if(state.busy)state.time+=dt
 follow()
 const M=P3.robotBase()
 if(held.pad){const p=held.pad,t=at(mul(M,frames(0,sim.q[0])[2]),GRIPAT),q=sim.q[0],fold=q[1]-q[2]>90||q[1]-q[2]<-160;p.pos=[t[0],t[1],Math.max(0,t[2]-TOP)]
  if(!fold){const o=wrap(p.off),n=o-90*Math.round(o/90);p.off=n-clamp(n,-60*dt,60*dt)}p.yaw=wrap(sim.pose[2]+q[0]+p.off)}
 if(held.cup){const w=toWorld(sim.pose,cup.rel);cup.pos=[w[0],w[1]];cup.a=wrap(sim.pose[2]+cup.rel[2])}
 liqT+=dt
 if(liqT>=1/120-1e-9){
  const h=liqT;liqT=0;if(liquid.pour)pourStep(h)
  if(liquid.awake>0||liquid.pour){const v=flow(h);liquid.awake=v>.03?Math.max(liquid.awake,2.5):liquid.bb[1]<liquid.bb[0]?0:liquid.awake-h;if(liquid.awake<=0){fx.fill(0);fy.fill(0);liquid.bb=[0,-1,0,-1]}}
  if(held.pad){padFloor(held.pad,h);dipping(held.pad,h)}
  if(held.pad&&held.pad.pos[2]<70&&liqT===0)shove({c:held.pad.pos,a:held.pad.yaw,h:[PS/2,PS/2]})
  feetTouch()
 }
 if((tallyT+=dt)>.5){                                                // drying: thin films and the surface of the liquid lose water to the air
  const e=4e-5*tallyT;tallyT=0;let s=0;for(let k=0;k<N;k++)if(hgt[k]>0){const q=Math.min(hgt[k],e);hgt[k]-=q;s+=q}liquid.air+=s*DX*DX/1000;floorDirty=true;tallyFloor()
 }
 if(audit.on)check_()
}
const inPads=()=>pads.reduce((s,p)=>s+padLoad(p),0),inFeet=()=>footload.reduce((a,b)=>a+b,0)/1000
const balance_=()=>{tallyFloor();return {spilled:liquid.spilled,added:liquid.added,floor:amounts.free,film:amounts.film,pads:inPads(),air:liquid.air,feet:inFeet(),sum:amounts.free+amounts.film+inPads()+liquid.air+inFeet()}}
// checks for the tests: does any part of the robot pass through something, are all joints inside their limits
const audit={on:false,n:0,hits:{},joints:0}
function check_(){
 if(++audit.n%12)return
 const M=P3.robotBase(),ci=circlesNow(),note_=w=>{const k=w+' / '+state.what;audit.hits[k]=(audit.hits[k]||0)+1}
 if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))audit.joints++
 for(let i=0;i<4;i++)for(const b of boxes(i,sim.q[i])){const c=at(M,b.c),r=Math.max(...[0,1].map(k=>Math.abs(M[k]*b.u[0][0]+M[4+k]*b.u[0][1])*b.e[0]*.7));for(const l of ci)if(hyp(c[0]-l[0],c[1]-l[1])<l[2]+Math.min(...b.e))note_('leg '+i+' in a chair leg');if(c[1]>0&&c[2]>100||c[1]>KICK)note_('leg '+i+' in the cabinet')
  if(!cup.gone&&!held.cup&&liquid.pour===null){const x=toBody([cup.pos[0],cup.pos[1],cup.a],c);if(x[0]>0&&x[0]<96&&Math.abs(x[1])<34&&c[2]<72)note_('leg '+i+' in the mug')}}
 if(held.pad&&held.pad.pos[2]<100&&held.pad.pos[0]<220&&blocked({c:held.pad.pos,a:held.pad.yaw,h:[PS/2-5,PS/2-5]},0,true,things(held.pad),ci))note_('pad in '+(blocked({c:held.pad.pos,a:held.pad.yaw,h:[PS/2-5,PS/2-5]},0,true,[],ci)?'chair or kickboard':'mug, pads or dish'))
}

// ---- drawing the liquid and the wet pads: own shaders, laid over the engine's picture with its depth and its shadow map
let art=null
function initArt(){
 const K=DECOR_KITCHEN,make=K.program
 const floor_=make(`layout(location=0) in vec2 v; uniform mat4 viewproj; uniform vec4 area; out vec3 p; out vec2 t;
 void main(){t=v;p=vec3(area.xy+v*area.zw,.35);gl_Position=viewproj*vec4(p,1.);}`,`precision highp float; in vec3 p; in vec2 t; out vec4 o; uniform sampler2D field; uniform vec2 size; uniform vec3 tint,thin; uniform float body,sticky; ${K.SHADE}
 vec4 soft(vec2 uv){vec2 q=uv*size-.5,f=fract(q);q-=f;vec2 a=f*f,b=a*f,w0=(1.-f)*(1.-f)*(1.-f)/6.,w1=(4.-6.*a+3.*b)/6.,w2=(1.+3.*f+3.*a-3.*b)/6.,w3=b/6.,g0=w0+w1,g1=w2+w3,h0=(q-.5+w1/g0+.0)/size+.0/size,h1=(q+1.5+w3/g1)/size;
  return (texture(field,h0+vec2(0.))*g0.x+texture(field,vec2(h1.x,h0.y))*g1.x)*g0.y+(texture(field,vec2(h0.x,h1.y))*g0.x+texture(field,h1)*g1.x)*g1.y;}
 float n1(vec2 q){return fract(sin(dot(q,vec2(127.1,311.7)))*43758.5453);}
 vec3 around(vec3 d){                                                 // what a wet floor mirrors: the cabinets, the worktop, the sink, the cooker, the wall and window, or the room behind
  vec3 c=mix(vec3(.52,.46,.38),vec3(.90,.87,.80),smoothstep(-.1,.7,d.z));
  if(d.y>.02){float k=-p.y/d.y,z=d.z*k,x=p.x+d.x*k;bool oven=x>1500.&&x<2100.;if(z<100.)c=vec3(.03,.045,.035);else if(z<870.){float s=smoothstep(3.,7.,abs(fract(x/300.+.0)-.5)*300.);c=oven?vec3(.62,.56,.45):vec3(.14,.21,.155)*mix(.45,1.,s);if(!oven&&x>-1235.&&x<-465.&&z>690.)c=vec3(.80,.79,.76);}else if(z<908.)c=vec3(.40,.24,.11);else{float k2=(615.-p.y)/d.y;z=d.z*k2;x=p.x+d.x*k2;c=vec3(.74,.69,.58);if(z>1240.&&z<2140.&&x>-1330.&&x<-370.&&abs(x+850.)>16.)c=vec3(1.75,1.95,2.1);}}
  return c;}
 void main(){
  vec4 f=soft(t);vec2 e=1./size;float h=f.x,w=smoothstep(.20,.55,h);
  if(w<.002&&f.y<.0004&&f.z<.0002)discard;
  vec2 g=vec2(soft(t+vec2(e.x*.7,0.)).x-soft(t-vec2(e.x*.7,0.)).x,soft(t+vec2(0.,e.y*.7)).x-soft(t-vec2(0.,e.y*.7)).x);
  vec2 rip=(vec2(N4(p.xy/900.).r,N4(p.yx/870.+.37).r)-.5)*.022*w;                 // a liquid on a floor is never quite level
  vec3 V=normalize(eye-p),Nn=normalize(vec3(-g*.42+rip,1.));
  // small bubbles, most of them near the edge
  float bub=0.;if(sticky>.5){vec2 q=p.xy/11.,i=floor(q);float r=n1(i);if(r>.985-.16*smoothstep(1.9,1.0,h)){vec2 m=vec2(n1(i+7.),n1(i+13.))*.6+.2,d=(fract(q)-m)*11.;float R=.7+1.7*n1(i+3.),l=length(d);if(l<R&&h>.7){bub=1.;Nn=normalize(vec3(d/R*.9,1.-.5*l/R));bub=smoothstep(R*.62,R*.95,l);}}}
  float pw=length(sun);vec3 S=sun/pw;float s=litAt(p,S.z),occ=occAt(),nv=max(dot(Nn,V),.001),F=.025+.975*pow(1.-nv,5.);
  vec3 R=reflect(-V,Nn);R.z=abs(R.z);vec3 H=normalize(S+V);float nh=max(dot(Nn,H),0.),glint=(pow(nh,1400.)*22.+pow(nh,160.)*1.1)*s*pw;
  float dep=1.-exp(-max(h,0.)*body),pulp=(N4(p.xy/70.).a-.5)*.10+(N4(p.xy/420.).r-.5)*.12;
  vec3 bodyc=mix(thin,tint,smoothstep(.25,1.,dep))*(1.+pulp*(sticky>.5?1.:0.))*lightOn(normalize(vec3(-g*1.1+rip,1.)),s,mix(1.,occ,.7));
  float ab=dep*w,rim=w*(1.-smoothstep(.5,1.5,h));
  vec3 c=bodyc*ab;float a=ab+(1.-ab)*(.20+.22*rim)*w;                  // body colour over the floor, and a wet floor is darker
  // the light that the curved edge throws on the floor beside it, and the thin shadow on the other side
  float side=dot(normalize(g+1e-5),normalize(S.xy))*min(1.,length(g)*1.6);c+=thin*max(side,0.)*rim*s*.30;c*=1.-.45*max(-side,0.)*rim;
  float up_=soft(t+normalize(S.xy)*vec2(7.)/(size*5.)).x,cast_=(1.-w)*smoothstep(.35,1.3,up_)*s*.34;a=a+(1.-a)*cast_;               // the liquid has a height: it throws a narrow shadow
  // film: a damp trace, and the sticky residue of juice or milk (both drawn stronger than real ones look)
  float st=.70+.38*N4(p.xy/620.).r+.30*(N4(p.xy/90.).a-.5),fa=(1.-exp(-f.y*95.))*.22*st*(1.-w),ra=(1.-exp(-f.z*620.))*.42*st*(1.-w)*sticky;
  c=c*(1.-fa)+vec3(.20,.185,.16)*fa*.5;a=a+(1.-a)*fa;c=c*(1.-ra)+mix(thin,tint,.25)*lightOn(vec3(0,0,1),s,occ)*.8*ra;a=a+(1.-a)*ra;
  float wetK=max(w,.30*(1.-exp(-f.y*90.)));c+=(around(R)*F*1.9*mix(1.,occ,.6)+sunlight*glint*.9+lampsOn(p,Nn)*F)*wetK;c+=thin*bub*.10*w;a=min(1.,a+F*wetK*.9);
  o=vec4(pow(tone(max(c/max(a,.001),0.)*exposure),vec3(1./2.2))*a,a);
 }`)
 const cloth=make(`layout(location=0) in vec2 v; layout(location=1) in float wet; uniform mat4 viewproj,model; uniform float half_,top; out vec3 p,n,o,no; out float w; out vec2 t;
 void main(){t=v;w=wet;float b=pow(max(0.,(1.-v.x*v.x)*(1.-v.y*v.y)),.25);o=vec3(v*half_*.985,top+.35*b);vec4 q=model*vec4(o,1.);p=q.xyz;no=vec3(0,0,1);n=mat3(model)*no;gl_Position=viewproj*q;}`,`precision highp float; in vec3 p,n,o,no; in float w; in vec2 t; out vec4 pixel; uniform vec3 dry,tint,grain; uniform vec4 mA; uniform float body,byuv,smoothed; ${K.SHADE}
 void main(){vec3 color=dry,V=normalize(eye-p),N=normalize(n);if(dot(N,V)<0.)N=-N;
${P3.SURFACE}
  vec2 u=t*3.;vec2 q=fract(u+.5)-.5;vec2 g=.5-abs(q);float seam=smoothstep(.10,.0,min(g.x,g.y)),hem=smoothstep(.90,.915,max(abs(t.x),abs(t.y)));     // quilted in squares, a hem all round
  vec2 st=step(vec2(.5),fract(o.xy/3.4));float line=smoothstep(.022,.010,min(g.x,g.y))*(g.x<g.y?st.y:st.x);
  N=normalize(N+vec3(q*vec2(smoothstep(.5,.15,g.x)+.25,smoothstep(.5,.15,g.y)+.25)*.9*(1.-hem),0.)*n.z);
  float soak=smoothstep(.02,.40,w);vec3 wetc=mix(c*.40,tint*(.80+.35*(c.g/max(dry.g,.01)-1.)),body);c=mix(c,wetc,soak)*(1.-.24*seam*(1.-hem));c=mix(c,c*1.45+.02,line*.7*(1.-hem));c=mix(c,vec3(.17,.33,.42)*mix(1.,.6,soak)*(.8+.4*cav),hem);
  float occ=occAt();vec3 S=normalize(sun);float s=litAt(p+n*1.2,max(dot(N,S),0.));
  vec3 l=c*lightOn(N,s,occ)*mix(cav,1.,.4)+c*lampsOn(p,N)+shine(N,V,mix(.95,.34,soak),vec3(.035),s,occ)*mix(.25,1.,soak);
  pixel=pixelOf(l);}`)
 const buf=(d,use=gl.STATIC_DRAW)=>{const b=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,b);gl.bufferData(gl.ARRAY_BUFFER,d,use);return b}
 const fv=gl.createVertexArray();gl.bindVertexArray(fv);buf(new Float32Array([0,0,1,0,0,1,1,1]));gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,2,gl.FLOAT,false,0,0)
 const grid=[],idx=[];for(let a=0;a<=PN;a++)for(let b=0;b<=PN;b++)grid.push(b/PN*2-1,a/PN*2-1);for(let a=0;a<PN;a++)for(let b=0;b<PN;b++){const q=a*(PN+1)+b;idx.push(q,q+1,q+PN+1,q+1,q+PN+2,q+PN+1)}
 const gb=buf(new Float32Array(grid)),ib=gl.createBuffer();gl.bindVertexArray(null);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,ib);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(idx),gl.STATIC_DRAW)
 for(const p of pads){p.vao=gl.createVertexArray();gl.bindVertexArray(p.vao);gl.bindBuffer(gl.ARRAY_BUFFER,gb);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,2,gl.FLOAT,false,0,0);p.wb=buf(new Float32Array((PN+1)*(PN+1)),gl.DYNAMIC_DRAW);gl.enableVertexAttribArray(1);gl.vertexAttribPointer(1,1,gl.FLOAT,false,0,0);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,ib)}
 gl.bindVertexArray(null)
 const field=gl.createTexture();gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,field);gl.texStorage2D(gl.TEXTURE_2D,1,gl.RGBA16F,NI,NJ);for(const [k,v] of [[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],[gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE]])gl.texParameteri(gl.TEXTURE_2D,k,v);gl.activeTexture(gl.TEXTURE0)
 art={floor:floor_,cloth,fv,field,count:idx.length}
}
const TINT={water:[.40,.50,.54],juice:[.86,.25,.008],milk:[.93,.90,.82]},THIN={water:[.60,.70,.72],juice:[1.,.52,.06],milk:[.88,.86,.80]},BODY={water:.06,juice:1.15,milk:4}
function paintWet(){
 if(!art)return
 const L=DECOR_KITCHEN.lens()
 if(floorDirty){floorDirty=false;let j0=NJ,j1=-1
  for(let k=0,q=0;k<N;k++,q+=4){const h=hgt[k],g=h>FREE?h:0,fl=h>FREE?.1:h,s=sol[k];if(tex[q]!==g||tex[q+1]!==fl||tex[q+2]!==s){tex[q]=g;tex[q+1]=grout[k]?fl*.1:fl;tex[q+2]=grout[k]?s*.1:s;const j=(k/NI)|0;if(j<j0)j0=j;if(j>j1)j1=j}}
  // where a cell is dry but its neighbours are not, the picture is smoothed in the shader
  if(j1>=j0){gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,art.field);gl.pixelStorei(gl.UNPACK_ALIGNMENT,4);gl.texSubImage2D(gl.TEXTURE_2D,0,0,j0,NI,j1-j0+1,gl.RGBA,gl.FLOAT,tex.subarray(j0*NI*4,(j1+1)*NI*4));gl.activeTexture(gl.TEXTURE0)}}
 const kind=liquid.kind,common=P=>{gl.useProgram(P.p);gl.uniformMatrix4fv(P.u('viewproj'),false,L.VP);DECOR_KITCHEN.shadeUp(P,L);gl.uniform3fv(P.u('tint'),TINT[kind])}
 common(art.cloth);gl.uniform1f(art.cloth.u('half_'),PS/2);gl.uniform1f(art.cloth.u('top'),PTH);gl.uniform3fv(art.cloth.u('dry'),P3.lin(COL));gl.uniform4fv(art.cloth.u('mA'),[2,.35,.7,1]);gl.uniform3fv(art.cloth.u('grain'),[0,0,0]);gl.uniform1f(art.cloth.u('byuv'),0);gl.uniform1f(art.cloth.u('smoothed'),1);gl.uniform1f(art.cloth.u('body'),{water:.0,juice:.72,milk:.6}[kind])
 gl.uniform3fv(art.cloth.u('tint'),THIN[kind]);
 for(const p of pads){if(p.where==='tray'&&level(p)!==trayPads().length-1)continue
  if(p.fresh){p.fresh=false;const w=new Float32Array((PN+1)*(PN+1));for(let a=0;a<=PN;a++)for(let b=0;b<=PN;b++){let s=0,c=0;for(const [i,j] of [[a,b],[a-1,b],[a,b-1],[a-1,b-1]])if(i>=0&&j>=0&&i<PN&&j<PN){s+=p.V[i*PN+j];c++}w[a*(PN+1)+b]=s/c/CELLCAP}gl.bindBuffer(gl.ARRAY_BUFFER,p.wb);gl.bufferData(gl.ARRAY_BUFFER,w,gl.DYNAMIC_DRAW)}
  gl.uniformMatrix4fv(art.cloth.u('model'),false,p.obj.model);gl.bindVertexArray(p.vao);gl.drawElements(gl.TRIANGLES,art.count,gl.UNSIGNED_SHORT,0);}
 common(art.floor);gl.uniform3fv(art.floor.u('thin'),THIN[kind]);gl.uniform4f(art.floor.u('area'),X0,Y0,NI*DX,NJ*DX);gl.uniform2f(art.floor.u('size'),NI,NJ);gl.uniform1i(art.floor.u('field'),1);gl.uniform1f(art.floor.u('body'),BODY[kind]);gl.uniform1f(art.floor.u('sticky'),kind==='water'?0:1)
 gl.enable(gl.BLEND);gl.blendFuncSeparate(gl.ONE,gl.ONE_MINUS_SRC_ALPHA,gl.ZERO,gl.ONE);gl.depthMask(false);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(-1,-2);gl.bindVertexArray(art.fv);gl.drawArrays(gl.TRIANGLE_STRIP,0,4)
 gl.disable(gl.POLYGON_OFFSET_FILL);gl.depthMask(true);gl.disable(gl.BLEND);gl.bindVertexArray(null)
}

// ---- the page
const VIEWS={Kitchen:{az:-106,el:19,dist:4900,at:[-110,-250,560]},Spill:{az:-104,el:33,dist:1750,at:[0,0,20],spill:true},'Low down':{az:-68,el:11,dist:1700,at:[0,0,60],spill:true},'From above':{az:-90,el:86,dist:3300,at:[-60,-650,0]},'Laundry mat':{az:-118,el:28,dist:1900,at:[640,-190,30]}}
const look={follow:false,shown:0}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
const centre=()=>{let x=0,y=0,m=0;for(let k=0;k<N;k++)if(ever[k]){x+=k%NI;y+=(k/NI)|0;m++}return m?[X0+(x/m+.5)*DX,Y0+(y/m+.5)*DX]:[-300,-400]}
function setView(n){const v=VIEWS[n];Object.assign(view,{az:v.az,el:v.el,dist:v.dist,at:v.at.slice()});if(v.spill){const c=centre();view.at=[c[0],c[1],v.at[2]]}look.follow=false;markButtons()}
function markButtons(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',look.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed))
 document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
 document.querySelectorAll('#liquids button').forEach(b=>b.setAttribute('aria-pressed',b.textContent===(choice.kind==='random'?'Any':LIQUIDS[choice.kind].name)))
 document.querySelectorAll('#amounts button').forEach(b=>b.setAttribute('aria-pressed',b.textContent===(choice.ml?choice.ml+' ml':'Any')))
}
/** A new random start: another chair position, another place, another floor, another mug. */
function fresh(quiet){
 const r=rnd(),near=r<.38,x=-820+rnd()*760,y=near?-45-rnd()*70:-330-rnd()*480
 chair.a=rnd()*360;const c=rnd()<.62&&!near?1:0;let ok=false
 for(let n=0;n<400&&!ok;n++){                                              // the chair: with one leg in or beside the spill, or somewhere else
  if(c){const b=rnd()*360*D,d=60+rnd()*80,k=(chair.a+45+90*Math.floor(rnd()*4))*D,h=chair.half*Math.SQRT2;chair.c=[x+Math.cos(b)*d-Math.cos(k)*h,y+Math.sin(b)*d-Math.sin(k)*h]}
  else chair.c=[-950+rnd()*900,-820+rnd()*420]
  ok=chair.c[1]<-290&&chair.c[1]>-1000&&chair.c[0]<330&&chair.c[0]>-1000&&chairLegs().every(l=>l[1]<-34&&hyp(l[0]-x,l[1]-y)>(c?45:200)&&!(l[0]>80&&l[1]>-650))       // and not in front of the mat
 }
 if(!ok){chair.a=12;chair.c=[x<-450?-60:-800,-780]}
 P3.run(null);hold.on=false;gait('Trot');P3.teleport(...START);spill(x,y);settleChair();state.busy=false;phase(-1);state.what='Waiting';if(!quiet)afterSpill()
}
const settleChair=()=>{chair.obj.model=chair.top.model=chair.seat.model=chair.under.model=mul(move(chair.c[0],chair.c[1],0),turnZ(chair.a))}
const afterSpill=()=>say(liquid.want+' ml of '+LIQUIDS[liquid.kind].name.toLowerCase()+' on the floor. Press Clean it up.')
function clickFloor(r){
 if(r.dir[2]>-1e-3)return;const t=-r.from[2]/r.dir[2],x=r.from[0]+r.dir[0]*t,y=r.from[1]+r.dir[1]*t
 if(y>30||y<-1150||x<-1000||x>1100)return
 if(state.busy){say('The robot is working. Press Stop first, then spill somewhere else.');return}
 if(x>MAT.x0-260&&y>-460){say('Not on the laundry mat, please. Click on the open floor.');return}
 if(chairLegs().some(l=>hyp(l[0]-x,l[1]-y)<45)){say('That is a chair leg. Click a little beside it.');return}
 P3.run(null);hold.on=false;if(sim.arm||hyp(sim.pose[0]-x,sim.pose[1]-y)<480||hyp(sim.pose[0]-START[0],sim.pose[1]-START[1])>5)P3.teleport(...START);if(hyp(START[0]-x,START[1]-y)<480)P3.teleport(-900,-1150,20)
 spill(x,Math.min(y,-20));phase(-1);state.what='Waiting';afterSpill();if(app.paused){app.paused=false;markButtons()}
}
function page(){
 P3.buttons('#views',Object.keys(VIEWS),setView)
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);markButtons()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);markButtons()})
 P3.buttons('#liquids',['Any','Water','Orange juice','Milk'],n=>{choice.kind={Any:'random',Water:'water','Orange juice':'juice',Milk:'milk'}[n];markButtons();if(!state.busy){fresh();if(app.paused)app.paused=false;markButtons()}})
 P3.buttons('#amounts',['Any','150 ml','200 ml','250 ml'],n=>{choice.ml=parseInt(n)||0;markButtons();if(!state.busy){fresh();if(app.paused)app.paused=false;markButtons()}})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;markButtons()}
 $('#follow').onclick=()=>{look.follow=!look.follow;if(look.follow){view.dist=Math.min(view.dist,1500);view.el=Math.max(view.el,24)}markButtons()}
 $('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;markButtons()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=()=>{if(state.busy)return;tallyFloor();if(state.stage===5){say('This one is done. Press Spill again for a new one.');return}if(!look.follow){look.follow=true;view.dist=1650;view.el=30}P3.run(job);markButtons()}
 $('#stop').onclick=()=>{if(!state.busy){say('The robot is not working.');return}P3.run(halt)}
 $('#again').onclick=()=>{fresh();if(app.paused)app.paused=false;if(look.follow||view.at){look.follow=false;setView('Kitchen')}markButtons()}
 let down=null
 stage.addEventListener('pointerdown',e=>{down=[e.clientX,e.clientY,performance.now()]})
 stage.addEventListener('pointerup',e=>{if(down&&hyp(e.clientX-down[0],e.clientY-down[1])<5&&performance.now()-down[2]<500&&e.button===0){const b=stage.getBoundingClientRect();clickFloor(P3.ray(e.clientX-b.left,e.clientY-b.top))}down=null})
 scene.labels=[{text:'Laundry mat for used pads',p:[spotX(5),MAT.cy,4],dx:-40,dy:60},{text:'Dish with a little water',p:[spotX(0),MAT.cy,4],dx:-170,dy:52},{text:'Clean pads',p:()=>at(P3.robotBase(),[DECK[0],DECK[1],DECK[2]+trayPads().length*PTH]),dx:30,dy:-60},
  {text:'Mug, plastic',p:()=>[cup.pos[0],cup.pos[1],60],dx:-140,dy:-50},{text:'Kickboard, set back 5 cm',p:[-640,30,60],dx:-60,dy:-90},{text:'Chair leg',p:()=>[...chairLegs()[0],180],dx:40,dy:-20},{text:'Grout line, 1.2 mm deep',p:[GX-900+2,-1050,0],dx:-60,dy:50}]
 for(const l of scene.labels){const p=l.p;l.p=()=>{const q=typeof p==='function'?p():p,s=P3.project(q);return s&&s[0]>0&&s[1]>0&&s[0]<stage.clientWidth&&s[1]<stage.clientHeight?q:null}}      // no labels for what is outside the picture
 app.speed=4;markButtons()
}
function showThings(){
 const M=P3.robotBase();deckObj.model=M;{const m=cupModel();for(const o of cup.objs)o.model=m}
 for(const p of pads){
  if(p.where==='tray'){p.obj.model=p.hem.model=p.loop.model=mul(M,move(DECK[0],DECK[1],DECK[2]+level(p)*(PTH-.5)))
   p.loop.visible=level(p)===trayPads().length-1}
  else{p.obj.model=p.hem.model=p.loop.model=mul(move(p.pos[0],p.pos[1],p.pos[2]+(p.where==='mat'?2:0)),turnZ(p.yaw));p.loop.visible=true}
 }
}
app.frame=dt=>{
 showThings()
 if(look.follow){const b=at(P3.robotBase(),[90,0,0]),k=1-Math.exp(-dt/.6);view.at=[view.at[0]+(b[0]-view.at[0])*k,view.at[1]+(b[1]-view.at[1])*k,view.at[2]+(40-view.at[2])*k]}
 if(performance.now()-look.shown>200){look.shown=performance.now()
  const b=balance_(),s=liquid.kind==='water';dish.obj.visible=dish.left>.5
  P3.stats([['On the floor',b.floor.toFixed(1)+' ml'],['In the pads',b.pads.toFixed(1)+' ml'],['Left as film',b.film.toFixed(1)+' ml'],['Dried into the air',b.air.toFixed(1)+' ml'],...(s?[]:[['Sticky residue',(amounts.solids/1000).toFixed(amounts.solids<1000?2:1)+' g']]),['Pads used',pads.filter(p=>p.used).length+' of '+pads.length],['Wet footsteps',state.wet],['Pull on the pad',held.pad&&held.pad.pos[2]<2?padForce(held.pad).toFixed(1)+' N':'0 N'],['Time',clock(state.time)],['Now',state.what]])
  $('#balance').textContent='Spilled '+b.spilled.toFixed(1)+' ml'+(b.added<.05?'':', plus '+b.added.toFixed(1)+' ml of clean water from the dish')+'. Floor, film, pads, feet and air add up to '+b.sum.toFixed(1)+' ml.'
 }
}
app.overlay=()=>{paintWet();DECOR_KITCHEN.clearPass()}
const report=()=>{const b=balance_();return {what:state.what,busy:state.busy,t:Math.round(state.time),kind:liquid.kind,want:liquid.want,floor:+b.floor.toFixed(2),film:+b.film.toFixed(2),pads:+b.pads.toFixed(1),err:+(b.sum-b.spilled-b.added).toFixed(4),solids:Math.round(amounts.solids),used:pads.filter(p=>p.used).length,wet:state.wet,trace:state.trace,area:Math.round(amounts.wet),miss:hold.miss,cup:cup.moved,peak:+state.peak.toFixed(2)}}
{const all=DECOR_KITCHEN.gather();room();all.join([chair.obj,chair.top,chair.seat,chair.under,cup.obj,cup.objs,dish.obj])}makePads();if(live)initArt();bot.ground=()=>0
page();fresh(true);for(let k=0;k<240*7;k++)app.tick(TICK);afterSpill()
Object.assign(view,{min:350,max:7000});setView('Kitchen');P3.start()
return {state,choice,liquid,hgt,sol,pads,held,hold,cup,chair,audit,SPOTS,report,balance:balance_,fresh,job,halt,setView,look,spill,settleChair,set seed(v){seed=v|0},reachMask,explore,costs,okState,poseOf,stateOf}
})()
