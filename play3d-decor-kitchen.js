'use strict'
// Kitchens for the 3D pages: fitted cabinets, sinks, taps, cookers, small appliances, crockery, food, and clear glass.
// Loaded after play3d-decor.js, same style: DECOR_KITCHEN.kettle({at:[x,y,z],turn:degrees,...}). mm, z up, pieces face -y.
// Clear things (glasses, jars, panes, splinters) are drawn after the picture is finished: call DECOR_KITCHEN.clearPass() from app.overlay.
const DECOR_KITCHEN=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,normals,merge,moved,facet,put,sub,add,mulS,norm,cross}=P3
const {M,X,Y,Z,wood,shade,blend,randoms,turnY,piece,lathe,sheet,puff,mould,plate,disc,taper,leaf,pillow}=DECOR
/** Places a turned shape so that its axis points at the viewer (-y). */
const out=(x,y,z)=>mul(move(x,y,z),turnX(90))
const lying=(x,y,z,a=0)=>mul(mul(move(x,y,z),turnZ(a)),turnY(90))            // a turned shape lying down, its axis along the direction a
const paintOf=(color,rough=.42)=>({color,mat:'paint',rough})
const METAL={brass:M.brass,steel:M.steel,chrome:M.chrome,black:M.iron,copper:{color:'#c07a52',mat:'brass',rough:.22},nickel:{color:'#c3bfb6',mat:'metal',rough:.24}}

// ---- more shapes
/** A loop of points: a rectangle with round corners. n points per corner. */
const rrect=(cx,cy,w,d,r,z,n=5)=>{const p=[];r=Math.max(.01,Math.min(r,w/2,d/2));for(const [a,b,s] of [[1,-1,-90],[1,1,0],[-1,1,90],[-1,-1,180]])for(let j=0;j<=n;j++){const t=(s+j*90/n)*D;p.push([cx+a*(w/2-r)+r*Math.cos(t),cy+b*(d/2-r)+r*Math.sin(t),z])}return p}
/** A skin over loops of points (all with the same number). Two equal loops one after the other make a sharp edge. cap: closes the last loop, base: the first. */
function loft(loops,cap=true,base=false){
 const n=loops[0].length,parts=[];let run=[loops[0]]
 const same=(a,b)=>a.every((p,k)=>Math.abs(p[0]-b[k][0])+Math.abs(p[1]-b[k][1])+Math.abs(p[2]-b[k][2])<1e-6)
 const flush=()=>{if(run.length<2)return;const p=[],i=[];for(const l of run)for(let k=0;k<=n;k++)p.push(...l[k%n]);for(let a=0;a<run.length-1;a++)for(let k=0;k<n;k++){const q=a*(n+1)+k,w=q+n+1;i.push(q,q+1,w+1,q,w+1,w)}parts.push({p,i,n:normals(p,i,true)})}
 for(let k=1;k<loops.length;k++){if(same(loops[k-1],loops[k])){flush();run=[loops[k]]}else run.push(loops[k])}flush()
 const lid=(l,s)=>{const c=[0,1,2].map(k=>l.reduce((t,p)=>t+p[k],0)/n),p=[...c],i=[];for(const q of l)p.push(...q);for(let k=0;k<n;k++)i.push(0,1+k,1+(k+1)%n);const d=norm(cross(sub(l[0],c),sub(l[Math.floor(n/4)],c)));return {p,i,n:p.map((_,k)=>d[k%3]*s)}}
 if(cap)parts.push(lid(loops[loops.length-1],1));if(base)parts.push(lid(loops[0],-1))
 return merge(parts)
}
/** Four slopes round a sunken panel in a front (x-z plane): from the frame's inner edge at depth y to w further in at depth y+d. */
const slopes=(x0,x1,z0,z1,y,w,d)=>({p:[x0,y,z0,x1,y,z0,x1,y,z1,x0,y,z1,x0+w,y+d,z0+w,x1-w,y+d,z0+w,x1-w,y+d,z1-w,x0+w,y+d,z1-w],i:[0,1,5,0,5,4,1,2,6,1,6,5,2,3,7,2,7,6,3,0,4,3,4,7]})
/** Bricks or tiles on a wall that faces -y, their faces at y-t. holes: [[x0,x1,z0,z1],...] */
function wallTiles(to,o){
 const {x0,x1,z0,z1,y=0,w=150,h=75,t=7,gap=3,color='#efeae0',vary=.05,offset=true,seed=3,holes=[],grout='#cfc8ba',mat='ceramic',b=null,wob=.6}=o,q=randoms(seed),T=[-1,-.35,.3,1].map(k=>shade(color,k*vary)),A=T.map(()=>[]),B=[]
 const free=(a,c,e,f)=>{let L=[[a,c,e,f]];for(const g of holes)L=L.flatMap(([p,r,s,u])=>{if(g[0]>=r||g[1]<=p||g[2]>=u||g[3]<=s)return [[p,r,s,u]];const R=[];if(g[0]>p)R.push([p,g[0],s,u]);if(g[1]<r)R.push([g[1],r,s,u]);if(g[2]>s)R.push([Math.max(p,g[0]),Math.min(r,g[1]),s,g[2]]);if(g[3]<u)R.push([Math.max(p,g[0]),Math.min(r,g[1]),g[3],u]);return R});return L}
 to({color:grout,mat:'concrete',cast:false},...free(x0,x1,z0,z1).map(([a,c,e,f])=>box([a,y-t+2,e],[c,y,f])))
 for(let j=0,z=z0;z<z1-1;z+=h,j++)for(let x=x0-(offset&&j%2?w/2:0);x<x1;x+=w)for(const [a,c,e,f] of free(Math.max(x0,x+gap/2),Math.min(x1,x+w-gap/2),z+gap/2,Math.min(z1,z+h-gap/2))){if(c-a<5||f-e<5)continue;const v=1.6,d=()=>(q()-.5)*wob,k=y-t;(b&&(Math.round((x-x0)/w)+j)%2?B:A[Math.floor(q()*4)]).push({p:[a,k+3,e,c,k+3,e,c,k+3,f,a,k+3,f,a+v,k+d(),e+v,c-v,k+d(),e+v,c-v,k+d(),f-v,a+v,k+d(),f-v],i:[4,5,6,4,6,7,0,1,5,0,5,4,1,2,6,1,6,5,2,3,7,2,7,6,3,0,4,3,4,7]})}
 A.forEach((g,k)=>g.length&&to({color:T[k],mat,cast:false,...(o.rough?{rough:o.rough}:{})},g));if(B.length)to({color:b,mat,cast:false},B)
}

// ---- cabinets
/** A handle on a front whose face is at y; x,z its middle; up: it stands. kinds bar, cup, knob, bow, lip. */
function handle(to,kind,metal,x,y,z,up=false,len=150){
 const m=METAL[metal]||metal,R=(a,b,c)=>up?[x+c,y+b,z+a]:[x+a,y+b,z+c]
 if(kind==='bar')to(m,cylinder(R(-len/2-14,-30,0),R(len/2+14,-30,0),5.4,12),...[-1,1].flatMap(s=>[cylinder(R(s*len/2,2,0),R(s*len/2,-30,0),4,10),moved(lathe(0,0,[[0,0],[7.5,0],[7.5,2],[4,3.4]],14),out(...R(s*len/2,0,0)))]))
 else if(kind==='bow')to(m,tube([...Array(11)].map((_,k)=>{const u=k/10*2-1;return R(u*len/2,-27*(1-u**6)-1,0)}),5,9),...[-1,1].map(s=>moved(lathe(0,0,[[0,0],[9,0],[9,2.5],[5,4]],14),out(...R(s*len/2,0,0)))))
 else if(kind==='cup'){const w=len*.33,h=30;to(m,sheet(18,7,(u,v)=>{const a=u*Math.PI,b=v*Math.PI/2;return [x+w*Math.cos(a),y-27*Math.sin(a)*Math.sin(b)-1,z-12+h*Math.sin(a)*Math.cos(b)]}),tube([...Array(15)].map((_,k)=>{const a=k/14*Math.PI;return [x+w*Math.cos(a),y-27*Math.sin(a)-1,z-12]}),1.7,6),tube([...Array(15)].map((_,k)=>{const a=k/14*Math.PI;return [x+(w+3)*Math.cos(a),y-1,z-12+(h+3)*Math.sin(a)]}),3,6))}
 else if(kind==='knob')to(m,moved(lathe(0,0,[[0,0],[9,0],[9,2],[5.5,4],[5.5,13],[14,19],[15.5,24],[13,29],[6,31],[0,31]],18),out(x,y,z)))
 else if(kind==='lip')to(m,roundBox([x-len/2,y-13,z-3],[x+len/2,y+4,z],1.2,1),roundBox([x-len/2,y-13,z-13],[x+len/2,y-10,z],1.2,1))
}
/** One door or drawer front. Its face lies at y, its back at y+t. styles shaker, flat, bead (boards). */
function front(to,x0,x1,z0,z1,o={}){
 const {style='shaker',color='#7f9486',y=0,t=20,rail=58,mat=null}=o,c=mat||paintOf(color),R=Math.min(rail,(z1-z0)*.27,(x1-x0)*.27)
 if(style==='flat'){to(c,roundBox([x0,y,z0],[x1,y+t,z1],1.8,2));return}
 const a=x0+R,b=x1-R,e=z0+R,f=z1-R;to(c,roundBox([x0,y,z0],[a,y+t,z1],1.6,1),roundBox([b,y,z0],[x1,y+t,z1],1.6,1),roundBox([a-1,y,z0],[b+1,y+t,e],1.6,1),roundBox([a-1,y,f],[b+1,y+t,z1],1.6,1))
 to(c,slopes(a,b,e,f,y,style==='bead'?4:7,8),box([a,y+8,e],[b,y+t-2,f]))
 if(style==='bead'){const n=Math.max(2,Math.round((b-a)/62)),d={color:shade(color,-.32),mat:'paint',rough:.6};for(let k=1;k<n;k++){const x=a+(b-a)*k/n;to(d,box([x-1.4,y+7.6,e+4],[x+1.4,y+9,f-4]))}}
}
/** A run of base cabinets; at: the left end of the run on the floor, in the plane of the doors. The doors' faces are at y=0, the kickboard at y=set.
 *  list: [{w, kind:'doors'|'door'|'drawers'|'open'|'gap'|'dish'|'sinkdoors', split:[...], hinge:'l'|'r'}], wall:true: wall units (no kickboard) from z0 to h. */
function units(o){
 const {list,h=870,d=580,plinth=100,set=50,z0=o.wall?0:plinth,color='#7f9486',style='shaker',metal='brass',grip='bar',doorGrip=null,inside=null,ends=true,plinthColor=null,kick=true,mat=null}=o,g=1.6,W=list.reduce((s,u)=>s+u.w,0)
 return piece(o,to=>{
  const F={style,color,mat},carc=paintOf(shade(color,-.42),.8),side=mat||paintOf(shade(color,-.04)),lin_=inside||paintOf('#e9e4d8',.6);let x=0
  if(kick&&!o.wall)to(paintOf(plinthColor||shade(color,-.3),.55),box([0,set,0],[W,set+16,z0]))
  if(ends)to(side,box([0,6,z0],[5,d,h]),box([W-5,6,z0],[W,d,h]))
  for(const u of list){const a=x+g,b=x+u.w-g;x+=u.w;if(u.kind==='gap')continue
   if(u.kind==='open'){to(lin_,box([a,4,z0],[a+18,d,h]),box([b-18,4,z0],[b,d,h]),box([a,4,z0],[b,d,z0+18]),box([a,4,h-18],[b,d,h]),box([a,d-10,z0],[b,d,h]));const n=u.shelves??1;for(let k=1;k<=n;k++){const z=z0+(h-z0)*k/(n+1);to(lin_,box([a+18,14,z-9],[b-18,d-10,z+9]))}continue}
   const drop=u.drop||0,H=h-drop;if(u.kind==='sinkdoors')to(carc,box([a,20,z0],[b,d,h-Math.max(250,drop)]),box([a,20,z0],[b,34,H]),box([a,20,z0],[a+14,d,h]),box([b-14,20,z0],[b,d,h]));else to(carc,box([a,20,z0],[b,d,h]))
   if(u.kind==='drawers'){const s=u.split||[.26,.37,.37];let z=h;s.forEach((k,j)=>{const top=z-g,bot=z-(h-z0)*k+g;z-=(h-z0)*k;front(to,a,b,bot,top,{...F,rail:j===0||top-bot<200?38:52,...(u.style?{style:u.style}:{})});const zz=grip==='cup'?(top+bot)/2+6:grip==='lip'?top+1:top-Math.min(46,(top-bot)/2);if(u.w>700&&grip!=='lip')for(const e of [.25,.75])handle(to,grip,metal,a+(b-a)*e,0,zz);else handle(to,grip,metal,(a+b)/2,0,zz,false,grip==='lip'?140:u.w>420?150:110)})}
   else if(u.kind==='dish'){front(to,a,b,z0,h-g,{...F,style:u.style||style});handle(to,grip==='cup'?'bar':grip,metal,(a+b)/2,0,h-46,false,grip==='lip'?140:u.w*.6)}
   else{const n=u.kind==='door'?1:2,w=(b-a+2*g)/n,k=doorGrip||(grip==='cup'?'knob':grip);for(let j=0;j<n;j++){const p=a+j*w,q=p+w-2*g;front(to,p,q,z0,H-g,F);const s=n===2?(j?-1:1):u.hinge==='r'?-1:1,hx=s>0?q-29:p+29,hz=o.wall?z0+(k==='knob'?52:120):H-(k==='knob'?58:130);if(k==='lip')handle(to,k,metal,(p+q)/2,0,o.wall?z0+12:H-g+1,false,90);else handle(to,k,metal,hx,0,hz,true,150)}}
  }
  if(o.cornice)to(mat||paintOf(shade(color,.03)),mould([[0,0],[10,0],[14,8],[32,30],[40,34],[40,52],[0,52]].map(([p,q])=>[p,q]),[W+2,8,h-2],[-2,8,h-2]).p.length?moved(mould([[0,0],[10,0],[14,8],[32,30],[40,34],[40,52],[0,52]],[W,0,0],[0,0,0]),mul(move(0,8,h-2),[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1])):[],box([0,8,h],[W,d,h+48]))
  if(o.pelmet)to(mat||paintOf(shade(color,-.03)),roundBox([0,-2,z0-34],[W,18,z0],3,1))
 })
}
/** A worktop from x0..x1, y0..y1 with its top at z, thickness t; hole [x0,x1,y0,y1]. kind 'oak' (glued staves), 'stone', 'marble'. */
function worktop(o){
 const {x0,x1,y0,y1,z,t=38,color='#b98a5c',kind='oak',hole=null,seed=4}=o,W=kind==='oak',m=W?wood(color,X,'oak'):{color,mat:kind},parts=[]
 const strip=(a,b,c,d)=>b-a>1&&d-c>1&&parts.push(roundBox([a,c,z-t],[b,d,z],W?3.5:4.5,2))
 if(hole){strip(x0,hole[0],y0,y1);strip(hole[1],x1,y0,y1);parts.push(box([hole[0]-5,y0+3,z-t],[hole[1]+5,hole[2],z-.05]),box([hole[0]-5,hole[3],z-t],[hole[1]+5,y1,z-.05]),roundBox([hole[0]-6,y0,z-t],[hole[1]+6,y0+14,z],W?3.5:4.5,2))}else strip(x0,x1,y0,y1)
 return piece({at:[0,0,0],hide:o.hide},to=>{to(m,parts)
  if(W){const q=randoms(seed),T=[-.11,-.04,.03,.10].map(k=>shade(color,k)),B=T.map(()=>[]);for(let y=y0+6;y<y1-6;y+=42)for(let x=x0+5-q()*400;x<x1-5;){const l=300+q()*520,a=Math.max(x,x0+5),b=Math.min(x+l,x1-5),c=y+.5,d=Math.min(y+41.5,y1-4);x+=l;const cells=hole&&d>hole[2]&&c<hole[3]?[[a,Math.min(b,hole[0])],[Math.max(a,hole[1]),b]]:[[a,b]];for(const [e,f] of cells)if(f-e>4&&!(hole&&d>hole[2]-1&&c<hole[3]+1&&e<hole[1]&&f>hole[0]))B[Math.floor(q()*4)].push({p:[e+.5,c,z+.12,f-.5,c,z+.12,f-.5,d,z+.12,e+.5,d,z+.12],i:[0,1,2,0,2,3]})}B.forEach((g,k)=>g.length&&to({...wood(T[k],X,'oak'),cast:false},g))}
 })
}

// ---- water
/** A sink let into a worktop whose top is at z=0. kind 'steel' or 'belfast' (white, its front shows: then it reaches from y -d/2-front). */
const sink=o=>piece(o,to=>{const {w=540,d=400,deep=180,kind='steel',front:fr=0}=o,m=kind==='steel'?M.steel:M.porcelain,c=kind==='steel'?{...m}:m
 if(kind==='steel'){to(c,loft([rrect(0,0,w+34,d+34,34,0),rrect(0,0,w+32,d+32,33,2.6),rrect(0,0,w+6,d+6,30,2.6),rrect(0,0,w,d,28,-1),rrect(0,0,w-8,d-8,34,-deep*.75),rrect(0,0,w-34,d-34,40,-deep+6),rrect(0,0,w-90,d-90,40,-deep),rrect(0,0,60,60,30,-deep-3)]))}
 else to(c,loft([rrect(0,-fr/2,w,d+fr,16,-deep-36),rrect(0,-fr/2,w,d+fr,16,-10),rrect(0,-fr/2,w-4,d+fr-4,16,-3),rrect(0,-fr/2,w-12,d+fr-12,14,0),rrect(0,0,w-46,d-46+fr*.5,22,0),rrect(0,0,w-54,d-54,24,-7),rrect(0,0,w-62,d-62,34,-deep*.8),rrect(0,0,w-110,d-110,40,-deep)],true,true))
 to(M.chrome,moved(lathe(0,0,[[45,0],[44,3],[30,3.4],[27,0],[0,-1]],26),move(0,0,-deep+.5)));to(M.black,...[...Array(6)].map((_,k)=>moved(disc(0,0,0,3.4,8),move(Math.cos(k)*14,Math.sin(k)*14,-deep+1))))
})
/** A tap on the worktop. styles swan, bridge (two cross handles), pull (black or steel, straight). reach towards -y. */
const tap=o=>piece(o,to=>{const {style='swan',metal='chrome',h=330,reach=190}=o,m=METAL[metal],arc=(r,x,z0,top)=>{const p=[[x,0,z0]];for(let k=0;k<=14;k++){const a=k/14*Math.PI;p.push([x,-r+r*Math.cos(a),top-r+r*Math.sin(a)])}p.push([x,-2*r,top-r-46]);return p}
 if(style==='bridge'){for(const s of [-1,1]){const x=s*90;to(m,lathe(x,0,[[0,0],[27,0],[27,5],[17,10],[13,20],[13,62],[18,68],[18,84],[12,90],[9,104],[0,104]],22));to(m,...[0,90].map(a=>moved(cylinder([-30,0,0],[30,0,0],4.6,10),mul(move(x,0,112),turnZ(a+20)))),...[0,90,180,270].map(a=>cushion([x+Math.cos((a+20)*D)*31,Math.sin((a+20)*D)*31,112],[7,7,7],1,1,7)));to(M.porcelain,lathe(x,0,[[0,106],[11,106],[11,117],[0,119]],16))}
  to(m,cylinder([-90,0,56],[90,0,56],9,14),lathe(0,0,[[0,40],[15,40],[17,56],[15,74],[10,80],[0,80]],18),tube(arc(reach/2,0,70,h),9.5,14),lathe(0,-reach,[[12,h-reach/2-60],[12,h-reach/2-44],[9.5,h-reach/2-40]],16))}
 else if(style==='pull'){to(m,lathe(0,0,[[0,0],[27,0],[27,4],[21,7],[21,150],[0,150]],24),tube([[0,0,140],[0,0,h-50],[0,-14,h-16],[0,-46,h],[0,-reach,h]],13,14),cylinder([0,-reach+16,h-8],[0,-reach+16,h-44],14,16),tube([[18,0,96],[48,0,104],[92,-6,130]],6,10))}
 else{to(m,lathe(0,0,[[0,0],[26,0],[26,5],[19,12],[17,70],[13,78],[13,90],[0,90]],24),tube(arc(reach/2,0,80,h),11,14),lathe(0,-reach,[[13.5,h-reach/2-62],[13.5,h-reach/2-42],[11,h-reach/2-38]],16),cylinder([14,0,46],[40,0,46],9,14),tube([[38,0,46],[46,0,60],[60,-4,104]],5,10),cushion([61,-4,107],[7,7,7],1,1,8))}
})

// ---- cooking
/** Gas burner with its iron grate, on a surface at z=0. */
function burner(to,x,y,r=46){to(M.iron,lathe(x,y,[[0,0],[r+9,0],[r+7,5],[r-6,8],[r-6,13],[r-14,17],[0,18]],24));to(M.brass,lathe(x,y,[[r-8,8],[r-5,8],[r-5,12],[r-8,12]],24))}
const grate=(x0,y0,x1,y1,c)=>{const z=32,g=[tube([[x0,y0,z],[x1,y0,z],[x1,y1,z],[x0,y1,z]],5,6,true)];for(const [x,y] of [[x0,y0],[x1,y0],[x1,y1],[x0,y1]])g.push(cylinder([x,y,0],[x,y,z],5,8));for(const [x,y] of c)for(let k=0;k<4;k++){const a=k*Math.PI/2+Math.PI/4;const e=[clamp(x+Math.cos(a)*150,x0,x1),clamp(y+Math.sin(a)*150,y0,y1)];g.push(tube([[x+Math.cos(a)*16,y+Math.sin(a)*16,z+2],[e[0],e[1],z]],4.4,6))}return g}
const knobShape=(to,x,y,z,r=19,turn=0,m=M.black,mark='#f2efe6')=>{const T=mul(out(x,y,z),turnZ(turn));to(m,moved(lathe(0,0,[[0,0],[r+5,0],[r+5,3],[r,5],[r-1.5,22],[r-4,25],[0,25.5]],24),T),moved(roundBox([-3.2,-r+2,20],[3.2,r-2,31],2,1),T));to({color:mark,mat:'paper'},moved(box([-1,r*.25,30.6],[1,r-4,31.4]),T))}
/** A cooker: oven with a window, knobs, hob. at: middle of its front on the floor. w,h,d; hob 'gas' or 'glass'. */
const range=o=>piece(o,to=>{const {w=600,h=900,d=600,color='#e9e3d4',hob='gas',metal='brass',plinth=60,knobs=5,dials=null,rough=.22,window='#14181a'}=o,c={color,mat:'gloss',rough},m=METAL[metal],H=h-28,z1=H-118
 to(c,box([-w/2+3,18,plinth],[w/2-3,d,H]));to(M.black,box([-w/2+16,40,0],[w/2-16,d-10,plinth]))
 to(c,roundBox([-w/2+2,-4,H-112],[w/2-2,30,H],8,2),roundBox([-w/2+4,0,plinth+4],[w/2-4,24,plinth+96],7,2));to(m,roundBox([-w/2+1,-9,H-1],[w/2-1,20,H+5],3,1))
 for(let k=0;k<knobs;k++)knobShape(to,-w/2+58+(w-116)*k/(knobs-1),-4,H-56,18,dials?dials[k]||0:0,metal==='brass'?M.iron:M.black)
 to(c,loft([rrect(0,0,w-10,z1-plinth-104,16,0),rrect(0,0,w-10,z1-plinth-104,16,20),rrect(0,0,w-18,z1-plinth-112,14,25),rrect(0,0,w-120,z1-plinth-230,20,25),rrect(0,0,w-126,z1-plinth-236,18,20)].map(l=>l.map(([x,y,z])=>[x,20-z,y+(z1+plinth+100)/2-4])),false))
 const g0=(z1+plinth+100)/2-4,gw=(w-126)/2,gh=(z1-plinth-236)/2;to({color:window,mat:'glass',rough:.06},box([-gw-4,1,g0-gh-4],[gw+4,8,g0+gh+4]));to(M.steel,...[-.35,.2].map(u=>tube([[-gw+12,.6,g0+gh*u],[gw-12,.6,g0+gh*u]],1.5,5)))
 to(m,cylinder([-w/2+46,-52,z1-34],[w/2-46,-52,z1-34],8,14),...[-1,1].flatMap(s=>[cylinder([s*(w/2-72),-4,z1-34],[s*(w/2-72),-52,z1-34],6,10),cushion([s*(w/2-46),-52,z1-34],[9,9,9],1,1,8)]))
 to(m,cylinder([-54,-24,plinth+68],[54,-24,plinth+68],5,10),...[-1,1].map(s=>cylinder([s*44,0,plinth+68],[s*44,-24,plinth+68],4,8)))
 if(hob==='gas'){to(M.steel,loft([rrect(0,d/2,w-4,d-8,8,H),rrect(0,d/2,w-4,d-8,8,h-8),rrect(0,d/2,w-10,d-14,8,h-4),rrect(0,d/2,w-44,d-50,14,h-4),rrect(0,d/2,w-54,d-60,14,h-10)]));const T=move(0,0,h-10),B=[[-w*.25,d*.28,40],[w*.25,d*.28,52],[-w*.25,d*.72,46],[w*.25,d*.72,34]],q=[];burnerSet(q,B);for(const [mm,s] of q)to(mm,s.map(g=>moved(g,T)));to(M.iron,...[[-w/2+34,-6],[6,w/2-34]].flatMap(([a,b],k)=>grate(a,46,b,d-46,B.filter(b_=>(b_[0]>0)===!!k)).map(g=>moved(g,T))))}
 else if(hob==='glass'){to({color:'#15181b',mat:'glass',rough:.07},roundBox([-w/2+2,2,H],[w/2-2,d-4,h],4,2));if(o.rings!==false)to({color:'#6a7076',mat:'metal'},...[[-.24,.28,82],[.24,.28,102],[-.24,.72,96],[.24,.72,72]].flatMap(([x,y,r])=>[ring([x*w,y*d,h+.2],r,.9,[0,0,1],40),ring([x*w,y*d,h+.2],r*.6,.6,[0,0,1],32)]))}
})
const burnerSet=(q,B)=>{const to=(m,...s)=>q.push([m,s.flat()]);for(const [x,y,r] of B)burner(to,x,y,r)}
/** A cooker hood on the wall; at: middle, on the wall, at the height of its lower edge. kind 'chimney' or 'box' (painted, country style). */
const hood=o=>piece(o,to=>{const {w=600,d=480,up=950,color=null,kind='chimney'}=o,m=color?paintOf(color):M.steel
 if(kind==='chimney')to(m,loft([rrect(0,-d/2,w,d,6,0),rrect(0,-d/2,w,d,6,52),rrect(0,-d/2,w,d,6,52),rrect(0,-130,260,240,6,250),rrect(0,-130,260,240,6,250),rrect(0,-130,260,240,6,up)],true,true))
 else{to(m,loft([rrect(0,-d/2,w,d,8,0),rrect(0,-d/2,w,d,8,70),rrect(0,-d/2,w-10,d-10,8,78),rrect(0,-d*.42,w*.86,d*.84,8,150),rrect(0,-d*.33,w*.66,d*.66,8,330),rrect(0,-d*.30,w*.6,d*.6,8,up)],true,true));to(wood(o.beam||'#a8774a',X),roundBox([-w/2-16,-d-14,-6],[w/2+16,6,46],6,2))}
 to(M.black,box([-w/2+30,-d+40,-3],[w/2-30,-40,1]));to(M.steel,...[...Array(14)].map((_,k)=>box([-w/2+34,-d+48+k*(d-100)/14,-4.4],[w/2-34,-d+48+k*(d-100)/14+12,-3])));to({color:'#fff2cf',mat:'flat',emit:o.on?1.3:.25,cast:false},...[-1,1].map(s=>moved(disc(0,0,0,22,18),move(s*w*.3,-d*.75,-5))))
 if(kind==='chimney')to(M.black,...[-2,-1,0,1,2].map(k=>moved(lathe(0,0,[[0,0],[7,0],[7,3],[0,4]],14),out(k*26,-d,26))))
})
/** A saucepan, a pan or a casserole, standing at z=0. kind 'sauce','pan','pot'. handle direction by turn. */
const pan=o=>piece(o,to=>{const {r=90,h=100,color=null,mat='steel',kind='sauce',lid=false,inside=null}=o,m=color?{color,mat:mat==='steel'?'ceramic':mat}:M.steel
 to(m,lathe(0,0,[[0,0],[r-8,0],[r-1,5],[r,12],[r,h-3],[r+3,h],[r-1,h+1],[r-4,h-2],[r-4,9],[r-10,5],[0,4]],36));if(inside)to({color:inside,mat:'glass',rough:.2},disc(0,0,h*.7,r-4,30))
 if(kind==='pot'){to(m,...[-1,1].map(s=>tube([[s*(r-2),-28,h*.78],[s*(r+24),-24,h*.80],[s*(r+24),24,h*.80],[s*(r-2),28,h*.78]],6,9)))}else{const hh=kind==='pan'?h*.75:h-14;to(m,roundBox([r-3,-13,hh-12],[r+16,13,hh+6],3,1));to(o.woodHandle?wood('#7a5230',X,'walnut'):M.black,tube([[r+12,0,hh],[r+50,0,hh+10],[r+175,0,hh+30]],9,10),cushion([r+178,0,hh+30],[11,10,9],1,1,8))}
 if(lid){to(m,lathe(0,0,[[r+2,h+1],[r+2,h+5],[r*.9,h+10],[r*.4,h+20],[0,h+23]],36));to(color?M.brass:M.black,lathe(0,0,[[0,h+20],[8,h+22],[7,h+32],[16,h+38],[16,h+46],[9,h+50],[0,h+51]],18))}
})
/** Pans one on top of the other, biggest at the bottom. */
const panStack=o=>piece(o,to=>{const {n=4,r=125,color='#c0603f'}=o;let z=0;for(let k=0;k<n;k++){const q=r*(1-.17*k),h=q*.62;const c={color:shade(color,k*.13),mat:'ceramic'};to(c,lathe(0,0,[[0,z],[q-8,z],[q,z+8],[q,z+h-3],[q+3,z+h],[q-3,z+h],[q-5,z+h*.4],[0,z+h*.4]],36),...[-1,1].map(s=>tube([[s*(q-2),-24,z+h*.74],[s*(q+20),-20,z+h*.76],[s*(q+20),20,z+h*.76],[s*(q-2),24,z+h*.74]],5,8)));z+=h*.80}to(M.brass,lathe(0,0,[[0,z+2],[7,z+4],[6,z+14],[14,z+20],[13,z+27],[0,z+30]],18));to({color:shade(color,n*.12),mat:'ceramic'},lathe(0,0,[[r*(1-.17*(n-1))+2,z-2],[r*.4,z+3],[0,z+4]],34))})

// ---- appliances
/** A tall fridge with two doors; at: middle of its front on the floor (door faces at y=0). gap: space under it. z: height of the join. stuff: magnets and notes. */
const fridge=o=>piece(o,to=>{const {w=596,h=1846,d=590,gap=22,join=700,color='#dfe2e1',metal='steel',mat='metal',rough=.32,hinge='r',stuff=true,seed=2,top=true}=o,c={color,mat,rough},s=hinge==='r'?-1:1,q=randoms(seed)
 to({color:shade(color,-.08),mat:'paint',rough:.4},roundBox([-w/2+3,62,gap+4],[w/2-3,d,h-4],8,2));to({color:'#8d9393',mat:'rubber'},box([-w/2+14,50,gap+12],[w/2-14,63,h-14]))
 for(const [a,b] of [[gap+4,join-4],[join+4,h]])to(c,puff([-w/2,0,a],[w/2,52,b],12,1.2,1,0,5))
 const hx=s*(w/2-46);for(const [a,b] of [[join-320,join-60],[join+60,join+480]])handle(to,'bar',metal,hx,0,(a+b)/2,true,b-a-40)
 to(M.black,...[[-1,60],[1,60],[-1,d-50],[1,d-50]].map(([x,y])=>lathe(x*(w/2-45),y,[[0,0],[20,0],[20,8],[12,10],[12,gap+8],[0,gap+8]],14)))
 if(stuff){const B=(x,z,w_,h_,col,tilt=0,mat='paper')=>to({color:col,mat},moved(box([-w_/2,-1.6,-h_/2],[w_/2,-.6,h_/2]),mul(move(x,0,z),turnY(tilt)))),mag=(x,z,col,r=13)=>to({color:col,mat:'gloss'},moved(lathe(0,0,[[0,0],[r,0],[r,4],[r-3,7],[0,7.5]],18),out(x,-1,z)));const x=-s*70,z=join+560
  B(x-60,z+150,150,200,'#f6f1e4',-3);for(let k=0;k<7;k++)B(x-70+(k%3)*4,z+215-k*21,96-(k*29)%44,3,'#7f8f98',-3);mag(x-62,z+240,'#c4553f')
  B(x+105,z+170,130,96,'#fbf8f0',4);B(x+105,z+168,114,80,'#9cc3d4',4);to({color:'#79a566',mat:'paper'},moved(box([-57,-2.2,-40],[57,-1.4,-14]),mul(move(x+105,0,z+168),turnY(4))));to({color:'#e8b94c',mat:'paper'},moved(disc(0,0,0,13,18),out(x+76,-2.4,z+192)));mag(x+104,z+212,'#e0b13f',11)
  B(x+30,z-30,170,120,'#fdfaf2',-2);for(const [a,b,r,k] of [[-40,-10,22,'#d9785f'],[6,6,18,'#5f8fa0'],[46,-14,20,'#e0b13f']]){to({color:k,mat:'paper'},moved(disc(0,0,0,r,20),out(x+30+a,-2.2,z-30+b)));to({color:'#5d8a50',mat:'paper'},moved(box([a-2,-2.1,-54],[a+2,-1.7,b-r]),move(x+30,0,z-30)))}mag(x-30,z+22,'#5f8a5a',10);mag(x+92,z+20,'#5f8a5a',10)
  ;[['#c4553f',-150,-120],['#e0b13f',-112,-126],['#4f7f8f',150,40]].forEach(([k,a,b],j)=>mag(x+a,z+b,k,9+j*2))}
})
/** A kettle. kind 'stove' (enamel, bow handle) or 'electric' (steel jug on its base). */
const kettle=o=>piece(o,to=>{const {color='#c2452d',kind='stove'}=o
 if(kind==='stove'){to({color,mat:'ceramic'},lathe(0,0,[[0,0],[88,0],[98,6],[102,22],[98,60],[80,104],[56,126],[44,130],[0,130]],40),tube([[80,0,62],[116,0,84],[140,0,128],[158,0,140]],15,14),lathe(0,0,[[46,128],[46,133],[34,142],[0,147]],30));to(M.black,lathe(0,0,[[0,144],[7,146],[6,154],[14,160],[14,168],[8,173],[0,174]],18),cylinder([157,0,139.5],[159,0,140.6],10,12));to(M.steel,tube([[-62,0,112],[-70,0,160],[-52,0,212],[-20,0,232]],4.5,9),tube([[62,0,112],[70,0,160],[52,0,212],[20,0,232]],4.5,9),lathe(0,0,[[88,-.2],[100,5],[101,8]],40));to(wood('#8a5c38',X,'walnut'),tube([[-44,0,221],[-20,0,232],[20,0,232],[44,0,221]],11,12))}
 else{const c=color==='steel'?M.steel:{color,mat:'gloss',rough:.3};to(M.black,lathe(0,0,[[0,0],[84,0],[86,5],[84,18],[78,22],[0,22]],34),tube([[-60,40,8],[-110,70,5],[-170,110,4],[-190,170,4]],3.4,6));to(c,lathe(0,0,[[0,22],[78,22],[80,28],[78,70],[66,180],[62,204],[58,208],[0,208]],38));to(M.black,lathe(0,0,[[58,206],[56,214],[30,222],[10,224],[0,224]],30),tube([[60,0,196],[96,0,200],[116,0,176],[116,0,90],[104,0,60],[76,0,52]],10,10),roundBox([98,-11,186],[122,11,200],4,2));to(c,moved(plate([[-26,0],[26,0],[8,38],[-8,38]],0,16),mul(move(-50,0,188),turnZ(90))));to({color:'#8fb9c4',mat:'glass',rough:.08},...[-1].map(s=>roundBox([-10,s*75,70],[10,s*70,160],3,1)))}
})
const toaster=o=>piece(o,to=>{const {color='#e9e3d4',metal='chrome',toast=false}=o,w=280,d=165,h=190,c={color,mat:'gloss',rough:.22};to(c,loft([rrect(0,0,w-10,d-10,46,8),rrect(0,0,w,d,52,20),rrect(0,0,w,d,52,h-46),rrect(0,0,w-14,d-14,48,h-16),rrect(0,0,w-46,d-46,34,h-2),rrect(0,0,w-70,d-70,20,h)],true,true));to(M.black,...[-22,22].map(y=>roundBox([-96,y-11,h-3],[96,y+11,h+.8],3,1)),...[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>cylinder([a*104,b*50,0],[a*104,b*50,10],10,10)));to(METAL[metal],lathe(0,0,[],3).p?ring([0,0,0],0,0,[0,0,1],3):[],...[-22,22].map(y=>tube([[-96,y-12,h+.6],[96,y-12,h+.6],[96,y+12,h+.6],[-96,y+12,h+.6]],1.6,6,true)),box([w/2-1,-3,58],[w/2+1.4,3,138]),roundBox([w/2-2,-15,118],[w/2+20,15,132],4,2),moved(lathe(0,0,[[0,0],[17,0],[17,8],[13,12],[0,12.5]],20),mul(mul(move(w/2-3,0,42),turnZ(90)),turnX(90))));if(toast)to({color:'#c68a4a',mat:'terracotta'},...[-22,22].map(y=>breadSlice(0,y,h+18)))})
/** A slice of bread standing in the x-z plane. */
const breadSlice=(x,y,z,s=1)=>{const p=[];for(const [a,b] of [[-46,-50],[46,-50],[48,12],[58,26],[52,46],[26,56],[-26,56],[-52,46],[-58,26],[-48,12]])p.push([a*s,b*s]);return moved(plate(p,-7*s,7*s),out(x,y,z))}

// ---- on the worktop
/** A clear jar with what is in it and a lid. fill: colour; fillMat: grain of the content. h,r. */
const jar=o=>{const {r=44,h=130,fill='#d9b27a',level=.72,lid='wood',fillMat='soil',label=null}=o,a=piece(o,to=>{to({color:fill,mat:fillMat,rough:.8},lathe(0,0,[[0,4],[r-5,4],[r-4,8],[r-4,h*level],[r-9,h*level+3],[0,h*level+5]],26));if(lid==='wood')to(wood('#b98a5c',X),lathe(0,0,[[0,h-4],[r-5,h-4],[r-5,h+2],[r+1,h+2],[r+1,h+14],[r-3,h+17],[0,h+17]],28));else to(METAL[lid]||{color:lid,mat:'gloss'},lathe(0,0,[[0,h-2],[r-3,h-2],[r-1,h],[r-1,h+13],[r-4,h+16],[0,h+16]],28));if(label){to({color:'#f6f1e4',mat:'paper',cast:false},sheet(10,2,(u,v)=>{const t=(-90+(u-.5)*74)*D;return [(r+.5)*Math.cos(t),(r+.5)*Math.sin(t),h*.28+v*h*.30]}));to({color:label,mat:'paper',cast:false},sheet(8,1,(u,v)=>{const t=(-90+(u-.5)*46)*D;return [(r+.9)*Math.cos(t),(r+.9)*Math.sin(t),h*.42+v*h*.045]}))}})
 clear(lathe(0,0,[[r-3,1],[r,5],[r,h*.92],[r-4,h]],26),{...o,tint:'#dcebe8'});return a}
/** Tins that stand in a row, enamel with a coloured rim. */
const canister=o=>piece(o,to=>{const {r=58,h=150,color='#efe9da',rim='#3f5a63',lid='enamel'}=o;to({color,mat:'ceramic'},lathe(0,0,[[0,0],[r-2,0],[r,3],[r,h],[r-2,h+1],[0,h+1]],34));to({color:rim,mat:'ceramic'},ring([0,0,h],r+.4,2.2,[0,0,1],34),ring([0,0,3],r+.2,2,[0,0,1],34));if(lid==='wood')to(wood('#a8774a',X),lathe(0,0,[[0,h],[r+2,h],[r+2,h+14],[r-3,h+17],[0,h+17]],30));else{to({color,mat:'ceramic'},lathe(0,0,[[r+2,h-8],[r+2,h+5],[r-6,h+14],[0,h+17]],34));to({color:rim,mat:'ceramic'},lathe(0,0,[[0,h+15],[7,h+16],[6,h+24],[13,h+29],[12,h+35],[0,h+37]],18))}})
const knifeBlock=o=>piece(o,to=>{const {color='#8a5c38'}=o,T=mul(move(0,30,0),turnX(-24)),n=5;to(wood(color,Z,'walnut'),moved(roundBox([-55,-60,14],[55,50,210],7,2),T),roundBox([-55,-70,0],[55,70,16],4,1));for(let k=0;k<n;k++){const x=-38+(k%3)*38,y=k<3?-32:14,l=k<3?112:90;to(M.black,moved(puff([x-8,y-12,218],[x+8,y+12,210+l],7,1,k+1,0,3),T));to(M.steel,moved(roundBox([x-7,y-11,206],[x+7,y+11,220],3,1),T),...[.35,.7].map(u=>moved(lathe(0,0,[[0,0],[2.6,0],[2.6,1.4],[0,1.6]],8),mul(T,mul(move(x-8.4,y,214+l*u),turnY(-90))))))}})
/** Chopping boards leaning against the wall behind them (the wall at y=0 of the piece). */
const boards=o=>piece(o,to=>{const L=o.list||[[260,380,'#b98a5c','r'],[200,300,'#8f6440','h']];let y=-6;L.forEach(([w,h,c,s],k)=>{const T=mul(move((o.dx||[0,70,-60])[k]||0,y-h*.17-16,0),turnX(-10)),m=wood(c,Z,k%2?'walnut':'oak');y-=26;if(s==='r')to(m,moved(lathe(0,0,[[0,0],[w/2-4,0],[w/2,3],[w/2,15],[w/2-4,18],[0,18]],44),mul(mul(T,move(0,0,w/2)),turnX(90))),moved(roundBox([-20,-18,w-8],[20,0,w+110],8,2),T));else to(m,moved(roundBox([-w/2,-18,0],[w/2,0,h],14,3),T),moved(roundBox([-20,-18,h-6],[20,0,h+84],8,2),T));to(M.black,moved(disc(0,0,0,7,14),mul(T,out(0,-18.4,s==='r'?w+82:h+58))))})})
const spoonShape=(l=300,bowl=24,k='spoon')=>k==='spoon'?[taper(0,0,0,l,4,6.5),cushion([0,0,-bowl*.9],[bowl,5.5,bowl*1.3],1,1,10)]:k==='turner'?[taper(0,0,0,l,4,6.5),roundBox([-30,-2.4,-80],[30,2.4,6],2,1)]:k==='whisk'?[cylinder([0,0,110],[0,0,l],8,12),...[0,45,90,135].map(a=>tube([...Array(13)].map((_,j)=>{const t=j/12*2*Math.PI-Math.PI/2,r=26*Math.cos(t)*(1-.35*Math.sin(t));return [Math.cos(a*D)*r,Math.sin(a*D)*r,50-60*Math.sin(t)*-1]}),1.2,4))]:[taper(0,0,0,l,4,6),lathe(0,0,[[0,-52],[24,-44],[36,-24],[38,-4],[34,-4],[22,-38],[0,-46]],18)]
/** A crock with wooden spoons, a turner and a whisk. */
const utensils=o=>piece(o,to=>{const {color='#e6dcc6',r=62,h=150}=o;to({color,mat:'ceramic'},lathe(0,0,[[0,0],[r-6,0],[r,6],[r,h*.4],[r-3,h-8],[r+3,h],[r-3,h],[r-8,h-10],[r-8,20],[0,18]],34));to({color:shade(color,-.35),mat:'ceramic'},ring([0,0,h*.72],r-1.4,2,[0,0,1],34));['spoon','turner','ladle','spoon','whisk'].forEach((k,j)=>{const a=j*72+20,T=mul(mul(mul(move(Math.cos(a*D)*22,Math.sin(a*D)*22,310+(j*37)%50),turnZ(a)),turnY(12+j%2*4)),turnY(180)),g=spoonShape(300,22,k).map(s=>moved(s,T));to(k==='ladle'||k==='whisk'?M.steel:wood(['#c39a63','#a8774a','#8f6440'][j%3],Z),g)})})
/** A rail on the wall with things on hooks. at: its middle on the wall. */
const rail=o=>piece({cast:true,...o},to=>{const {w=700,metal='brass',hang=['ladle','turner','spoon','whisk','mug']}=o,m=METAL[metal],n=hang.length;to(m,cylinder([-w/2,-42,0],[w/2,-42,0],6,12),...[-1,1].flatMap(s=>[cylinder([s*(w/2-40),0,0],[s*(w/2-40),-42,0],5,10),cushion([s*w/2,-42,0],[9,9,9],1,1,8),moved(lathe(0,0,[[0,0],[17,0],[17,4],[8,8]],18),out(s*(w/2-40),0,0))]));hang.forEach((k,j)=>{const x=-w/2+80+(w-160)*(n>1?j/(n-1):.5);to(m,tube([[x,-48,5],[x,-42,8],[x,-35,2],[x,-36,-20],[x,-42,-34],[x,-50,-30]],2,6));if(k==='mug'){const T=mul(mul(move(x,-46,-92),turnZ(90)),turnY(68));to({color:o.mug||'#c9785a',mat:'ceramic'},moved(lathe(0,0,[[0,0],[34,0],[38,4],[40,80],[37,82],[35,78],[34,8],[0,6]],28),mul(T,move(-20,0,-30))),moved(tube([[38,0,62],[62,0,58],[62,0,24],[36,0,18]],5,8),mul(T,move(-20,0,-30))))}else if(k==='pan'){const T=out(x,-20,-300);to(M.iron,moved(lathe(0,0,[[0,0],[84,0],[98,26],[101,26],[87,-4],[0,-4]],34),T),moved(roundBox([-9,90,2],[9,270,14],4,1),T))}else{const g=spoonShape(230,22,k).map(s=>moved(s,move(x,-46,-262)));to(k==='spoon'||k==='turner'?wood('#a8774a',Z):M.steel,g,tube([[x-5,-46,-30],[x,-46,-24],[x+5,-46,-30],[x,-46,-36]],1.6,5,true))}})})
/** A tea towel hung over a bar that runs along x at the origin. w width, front and back lengths. stripes: colours. */
const teaTowel=o=>piece(o,to=>{const {w=230,front:a=420,back=330,color='#f3eee2',stripes=['#b0563c'],r=10,seed=1,check=false}=o,L=a+back+Math.PI*r,f=(u,v,e=0)=>{const s=v*L,x=(u-.5)*w*(1-.10*Math.sin(v*Math.PI*.9)*0-.06*Math.abs(v-.55)*-1);let y,z;if(s<a){y=-r-e;z=-(a-s)}else if(s<a+Math.PI*r){const t=(s-a)/r;y=-(r+e)*Math.cos(t);z=(r+e)*Math.sin(t)}else{y=r+e;z=-(s-a-Math.PI*r)}const k=Math.min(1,Math.abs(z)/140),fold=(Math.sin(u*15+seed)*7+Math.sin(u*27+seed*2+z*.004)*3)*k;return [x+Math.sin(z*.01+seed)*3*k,y+(s<a?-Math.abs(fold)*.8-2*k:Math.min(0,fold*.3)),z]}
 to({color,mat:'cotton'},sheet(44,46,(u,v)=>f(u,v)));for(const [k,c] of stripes.entries())for(const p of [30+k*26,L-44-k*26])to({color:c,mat:'cotton'},sheet(44,2,(u,v)=>f(u,(p+v*13)/L,.9)));if(check)for(const c of stripes)for(let k=1;k<6;k++)to({color:blend(c,color,.35),mat:'cotton'},sheet(2,40,(u,v)=>f(k/6+(u-.5)*.035,v,.7)));to({color:shade(color,-.08),mat:'cotton'},tube([...Array(23)].map((_,k)=>f(k/22,0,.4)),1.5,5),tube([...Array(23)].map((_,k)=>f(k/22,1,.4)),1.5,5))})
/** A board shelf on brackets; at: middle of its back edge on the wall. items: put by the caller on z=at[2]+28. */
const shelf=o=>piece(o,to=>{const {w=800,d=200,color='#a8774a',bracket='black'}=o;to(wood(color,X),roundBox([-w/2,-d,0],[w/2,0,28],4,2));for(const s of [-1,1]){const x=s*(w/2-90);if(bracket==='wood')to(wood(color,Y),moved(plate([[0,0],[-d*.8,0],[-d*.72,-20],[-24,-130],[0,-150]],-11,11),[0,1,0,0,1,0,0,0,0,0,1,0,x,0,0,1]).p.length?bracketWood(x,d):[]);else to(METAL[bracket],roundBox([x-10,-6,-150],[x+10,0,0],2,1),roundBox([x-10,-d*.86,-7],[x+10,0,0],2,1),tube([[x,-d*.8,-5],[x,-d*.5,-46],[x,-22,-98],[x,-4,-140]],4,8))}})
const bracketWood=(x,d)=>{const c=[[0,0],[-d*.82,0],[-d*.80,-22],[-d*.45,-52],[-30,-110],[-24,-150],[0,-150]],p=[],i=[],n=c.length;for(const e of [-10,10])for(const [y,z] of c)p.push(x+e,y,z);for(let k=1;k<n-1;k++)i.push(0,k,k+1,n,n+k+1,n+k);for(let k=0;k<n;k++){const j=(k+1)%n;i.push(k,j,n+j,k,n+j,n+k)}return {p,i}}
/** Plates standing in a row or lying in a pile. */
const plates=o=>piece(o,to=>{const {n=5,r=125,color='#f3efe6',rim=null,stand=false}=o;for(let k=0;k<n;k++){const g=lathe(0,0,[[0,0],[r*.55,0],[r*.6,3],[r*.96,15],[r,17],[r*.97,18.5],[r*.62,7],[0,6]],36),T=stand?mul(mul(move(k*24,0,r),turnY(78)),move(0,0,0)):move(0,0,k*7.5);to({color:Array.isArray(color)?color[k%color.length]:color,mat:'ceramic'},moved(g,T));if(rim)to({color:rim,mat:'ceramic'},moved(ring([0,0,16.6],r-1,1.6,[0,0,1],36),T))}})
const bowls=o=>piece(o,to=>{const {n=3,r=74,colors=['#c9785a','#e6dcc6','#6f8f8a']}=o;for(let k=0;k<n;k++){const z=k*19;to({color:colors[k%colors.length],mat:'ceramic'},lathe(0,0,[[0,z],[r*.42,z],[r*.44,z+5],[r*.78,z+22],[r*.97,z+52],[r,z+58],[r-4,z+58],[r*.73,z+27],[r*.36,z+10],[0,z+9]],34))}})
/** A drinking glass; h, r; drink colour and how full. */
const glass=o=>{const {r=34,h=108,drink=null,level=.7,tint='#d7eae8'}=o;clear(lathe(0,0,[[0,1],[r*.84,1],[r*.88,4],[r,h-2],[r-1,h],[r-2.6,h-2],[r*.80,11],[0,9]],28),{...o,tint});return drink?piece(o,to=>{const q=r*.80,e=r-3,z=11+(h-14)*level;to({color:drink,mat:'glass',rough:.12},lathe(0,0,[[0,11],[q-.5,11],[q+(e-q)*level-.4,z],[0,z]],26))}):[]}
/** A bottle of oil or vinegar. */
const bottle=o=>{const {r=32,h=270,fill='#b8a23c',cork=true,label='#f3ead2'}=o,k=h/270;clear(lathe(0,0,[[0,1],[r-2,1],[r,5],[r,150*k],[r*.86,172*k],[12,200*k],[11,246*k],[13,248*k],[13,256*k]],26),{...o,tint:'#cfe0cc'});return piece(o,to=>{to({color:fill,mat:'glass',rough:.1},lathe(0,0,[[0,4],[r-3,4],[r-3,148*k],[0,149*k]],24));if(cork)to(wood('#c39a63',Z,'rawwood'),lathe(0,0,[[0,250*k],[10,250*k],[12,272*k],[0,273*k]],16));if(label)to({color:label,mat:'paper',cast:false},sheet(12,2,(u,v)=>{const t=(-90+(u-.5)*130)*D;return [(r+.5)*Math.cos(t),(r+.5)*Math.sin(t),(46+v*62)*k]}))})}
const fruitShape=(x,y,z,r,kind='apple')=>kind==='pear'?lathe(x,y,[...Array(19)].map((_,k)=>{const t=k/18*Math.PI,q=Math.sin(t),c=(1-Math.cos(t))/2;return [k===18?0:r*Math.pow(q,.8)*(1-.52*Math.pow(c,1.6)),z+r*2.35*c]}),24):kind==='orange'?cushion([x,y,z+r*.96],[r,r,r*.96],1,1,12):lathe(x,y,[...Array(19)].map((_,k)=>{const t=k/18*Math.PI,q=Math.sin(t);return [k===18?0:r*Math.pow(q,.86)*(1+.05*Math.cos(t+Math.PI)),z+r*(.92-.86*Math.cos(t))-r*.24*Math.exp(-q*q*14)*(t>1.5?1:-.5)]}),26)
const lemons=(to,L)=>L.forEach(([x,y,z,r,c,k])=>{to({color:c,mat:k==='orange'?'leather':'leaf',rough:.38},fruitShape(x,y,z,r,k));if(k!=='orange')to({color:'#5d432c',mat:'rawwood'},tube([[x,y,z+r*(k==='pear'?2.3:1.6)],[x+3,y+2,z+r*(k==='pear'?2.6:2.05)]],1.5,5));else to({color:'#6a7a42',mat:'leaf'},lathe(x,y,[[0,z+r*1.93],[r*.11,z+r*1.92],[0,z+r*1.96]],8))})
const fruit=o=>piece(o,to=>lemons(to,o.list))
/** A loaf, partly sliced, on a board. */
const loaf=o=>piece(o,to=>{const {board='#b98a5c',crust='#b5763a'}=o;to(wood(board,X),roundBox([-190,-110,0],[190,110,18],8,2));const n=30,g=sheet(n,18,(u,v)=>{const a=v*2*Math.PI,x=-60+u*200,e=Math.pow(Math.max(0,1-Math.pow(Math.max(0,(u-.55)/.45),2.6)),.45),c=Math.cos(a),s=Math.sin(a);return [x,c*52*e*(1+.03*Math.sin(u*30)),18+Math.max(0,46*e+s*(s>0?50:46)*e)+(s>.2?3*Math.sin(u*38+c*2)*e:0)]});to({color:crust,mat:'terracotta'},g);to({color:'#f0dcb4',mat:'terracotta'},moved(plate([...Array(22)].map((_,k)=>{const a=k/22*2*Math.PI;return [Math.cos(a)*50,46+Math.sin(a)*(Math.sin(a)>0?47:43)]}),0,1.5),mul(mul(move(-61,0,18),turnZ(-90)),turnX(90))));for(const [x,t] of [[-104,64],[-132,74]]){const T=mul(mul(move(x,0,20),turnY(-t)),mul(turnZ(-90),turnX(90)));const c=[...Array(22)].map((_,k)=>{const a=k/22*2*Math.PI;return [Math.cos(a)*50,46+Math.sin(a)*46]});to({color:crust,mat:'terracotta'},moved(plate(c,0,11),T));to({color:'#f0dcb4',mat:'terracotta'},moved(plate(c.map(([p,q])=>[p*.93,(q-46)*.93+46]),-.6,11.6),T))}})
const paperRoll=o=>piece(o,to=>{to(wood('#b98a5c',X),lathe(0,0,[[0,0],[74,0],[76,4],[74,16],[0,16]],32),cylinder([0,0,14],[0,0,290],8,12),cushion([0,0,298],[14,14,12],1,1,9));to({color:'#f7f4ec',mat:'towel'},lathe(0,0,[[20,17],[56,17],[58,20],[58,250],[56,253],[20,253]],34),sheet(4,10,(u,v)=>[58+Math.sin(v*2)*2,-u*34,250-v*232]))})
/** Washing-up things: a bottle with a pump, a brush, a sponge. */
const soap=o=>{const {color='#8fb59a',clearBottle=false}=o;return piece(o,to=>{to({color,mat:'gloss',rough:.18},lathe(0,0,[[0,0],[30,0],[33,4],[33,104],[26,122],[14,130],[14,140],[0,140]],28));to({color:'#f6f1e4',mat:'paper',cast:false},sheet(12,2,(u,v)=>{const t=(-90+(u-.5)*120)*D;return [33.5*Math.cos(t),33.5*Math.sin(t),28+v*52]}));to(M.black,cylinder([0,0,138],[0,0,150],15,16),cylinder([0,0,150],[0,0,172],4,8),roundBox([-11,-11,170],[11,11,180],4,1),tube([[0,-4,175],[0,-30,175],[0,-38,168]],4,8));if(o.sponge!==false){to({color:'#e3c04f',mat:'knit'},roundBox([54,-36,0],[126,8,22],6,2));to({color:'#5f8a5a',mat:'carpet'},roundBox([54,-36,21],[126,8,29],4,1))}})}
/** A pendant lamp on its cord; at: middle of the shade's lower edge; ceiling: cord length. style 'dome','glass','cone','rattan'. */
const pendant=o=>piece({cast:false,...o},to=>{const {r=150,color='#3f5a53',cord=700,on=true,style='dome'}=o,m={color,mat:'gloss',rough:.3},in_={color:on?'#fff0cd':'#f4eee0',mat:'flat',emit:on?.8:.1};if(style==='dome'){to(m,lathe(0,0,[[r,0],[r*.98,r*.16],[r*.80,r*.55],[r*.45,r*.86],[r*.18,r*.96],[r*.16,r*1.12],[0,r*1.14]],44));to(in_,lathe(0,0,[[r-2,1],[r*.96,r*.16],[r*.78,r*.53],[r*.43,r*.84],[0,r*.9]],44))}else if(style==='rattan'){const G=[];for(let k=0;k<12;k++){const u=k/11,q=r*Math.sqrt(1-Math.pow(u*.94,2.2));G.push(ring([0,0,u*r*.95],q,3.4,[0,0,1],40))}for(let k=0;k<26;k++){const a=k/26*2*Math.PI;G.push(tube([...Array(8)].map((_,j)=>{const u=j/7,q=r*Math.sqrt(1-Math.pow(u*.94,2.2));return [Math.cos(a)*q,Math.sin(a)*q,u*r*.95]}),2,4))}to({color,mat:'wicker'},G)}else to(m,lathe(0,0,[[r,0],[r*.24,r*.8],[r*.2,r],[0,r*1.02]],40)),to(in_,lathe(0,0,[[r-3,1],[r*.22,r*.78],[0,r*.8]],40));to({color:'#fff3d6',mat:'flat',emit:on?1.4:.2},cushion([0,0,r*.36],[r*.20,r*.20,r*.24],1,1,10));to(M.brass,cylinder([0,0,r*.56],[0,0,r*.98],r*.11,16),cylinder([0,0,r*1.0],[0,0,r*1.2],7,10));to(M.black,cylinder([0,0,r*1.1],[0,0,r+cord],2.6,6));to(M.brass,moved(lathe(0,0,[[0,0],[46,0],[44,12],[0,20]].map(([a,b])=>[a,-b]),24),move(0,0,r+cord)))})
/** A pedal bin. */
const bin=o=>piece(o,to=>{const {r=140,h=420,color='#d8d2c4'}=o;to({color,mat:'gloss',rough:.3},lathe(0,0,[[0,14],[r-4,14],[r,20],[r,h-50],[r-3,h-48]],40),lathe(0,0,[[r+3,h-46],[r+3,h-26],[r*.92,h-10],[r*.5,h],[0,h+2]],40));to(M.black,lathe(0,0,[[0,0],[r+2,0],[r+4,5],[r+2,18],[0,18]],40),lathe(0,0,[[r-1,h-50],[r+1,h-48],[r-1,h-45]],40));to(M.steel,roundBox([-32,-r-44,6],[32,-r+6,16],4,2),tube([[-44,r-4,h-70],[-44,r+16,h-60],[-44,r+4,h-34]],5,6),tube([[44,r-4,h-70],[44,r+16,h-60],[44,r+4,h-34]],5,6))})

// ---- the breakfast table
const cutlery=o=>piece(o,to=>{const m=o.metal?METAL[o.metal]:M.steel,L=o.list||['knife'];L.forEach((k,j)=>{const x=j*24,h=[roundBox([x-4.4,-96,1],[x+4.4,-14,5],2,1)];if(k==='knife')h.push(moved(plate([[-5,-14],[6,-14],[8,10],[8,64],[2,88],[-5,92]],0,1.7),move(x,0,2)));else{h.push(tube([[x,-20,3.4],[x,20,6],[x,44,8]],3,6));if(k==='spoon')h.push(cushion([x,66,8],[15,25,3.4],1,1,9));else h.push(roundBox([x-11,42,6],[x+11,60,9],2,1),...[-9,-3,3,9].map(e=>roundBox([x+e-1.5,56,6.5],[x+e+1.5,92,9],1,1)))}to(m,h)})})
const croissant=o=>piece(o,to=>{to({color:o.color||'#c98a45',mat:'terracotta',rough:.55},sheet(48,14,(u,v)=>{const a=(u-.5)*3.0,r=38,w=(1-Math.pow(Math.abs(u-.5)*2,1.7))*25+4,b=v*2*Math.PI,k=1+.13*Math.pow(Math.abs(Math.sin(u*Math.PI*7)),.6);return [Math.sin(a)*(r+Math.cos(b)*w*k*.8),-Math.cos(a)*(r+Math.cos(b)*w*k*.8)+r*.4,Math.max(0,w*.86+Math.sin(b)*w*k)]}))})
const eggCup=o=>piece(o,to=>{const {color='#6f8f8a',egg='#e8c9a4'}=o;to({color,mat:'ceramic'},lathe(0,0,[[0,0],[21,0],[21,3],[9,10],[8,18],[20,30],[24,44],[21,44],[17,32],[0,26]],24));to({color:egg,mat:'paint',rough:.55},cushion([0,0,50],[20.5,20.5,26],1,1,14))})
/** A plate of toast. */
const toastPlate=o=>piece(o,to=>{to({color:o.color||'#f3efe6',mat:'ceramic'},lathe(0,0,[[0,0],[62,0],[66,3],[100,13],[103,15],[100,16.5],[68,7],[0,6]],36));for(const [x,y,z,a] of [[-14,4,14,12],[20,-8,27,-26]]){const T=mul(mul(move(x,y,z),turnZ(a)),turnX(x>0?-88+0:-90));const c=(s,m,k)=>to(m,moved(breadSlice(0,0,0,s),mul(T,move(0,k,0))));c(.82,{color:'#b5763a',mat:'terracotta'},0);c(.76,{color:'#dcae6c',mat:'terracotta'},-.8);if(x>0)c(.60,{color:o.jam||'#a8323a',mat:'glass',rough:.18},-3)}})
/** A bowl with something in it. */
const fullBowl=o=>piece(o,to=>{const {r=76,h=54,color='#6f98a8',fill='#efe2c8',bits=null,seed=3}=o,q=randoms(seed);to({color,mat:'ceramic'},lathe(0,0,[[0,0],[r*.44,0],[r*.46,5],[r*.8,h*.42],[r*.98,h*.9],[r,h],[r-4,h],[r*.76,h*.5],[0,h*.2]],36));to({color:fill,mat:'porcelain',rough:.35},lathe(0,0,[[r*.88,h*.72],[r*.5,h*.76],[0,h*.77]],30));if(bits)for(let k=0;k<26;k++){const a=k*2.4,s=r*.74*Math.sqrt(k/26);to({color:bits[k%bits.length],mat:'leather'},cushion([Math.cos(a)*s,Math.sin(a)*s,h*.77+q()*3],[7+q()*3,6+q()*3,4],1,1,6))}})
const jug=o=>piece(o,to=>{const {color='#efe6d2',h=170,fill=null,rim=null}=o,k=h/170;const g=lathe(0,0,[[0,0],[42,0],[46,4],[60,48],[58,84],[42,120],[40,142],[48,168],[45,170],[37,144],[39,120],[0,110]].map(([a,b])=>[a*k,b*k]),36);for(let j=0;j<g.p.length;j+=3){const x=g.p[j],y=g.p[j+1],z=g.p[j+2];if(z>130*k&&x<0){const w=Math.max(0,1-Math.abs(y)/(26*k))*(z-130*k)/(40*k);g.p[j]-=22*k*w}}to({color,mat:'ceramic'},g,tube([[42*k,0,146*k],[78*k,0,150*k],[92*k,0,112*k],[80*k,0,66*k],[57*k,0,52*k]],7*k,10));if(rim)to({color:rim,mat:'ceramic'},ring([0,0,60*k],59.6*k,1.8,[0,0,1],36));if(fill)to({color:fill,mat:'porcelain'},disc(0,0,134*k,39*k,28))})
const napkin=o=>piece(o,to=>{const {color='#c9785a',w=130,d=130}=o;to({color,mat:'linen'},sheet(16,16,(u,v)=>[(u-.5)*w,(v-.5)*d,3+1.6*Math.sin(u*9+v*4)*u*(1-u)*4]),moved(sheet(16,16,(u,v)=>[(u-.5)*w,(v-.5)*d,3+1.5*Math.sin(u*7+v*6)*v]),mul(move(8,6,3),turnZ(7))));to({color:shade(color,.35),mat:'cotton'},tube([[-w/2+11,-d/2+11,4.4],[w/2-11,-d/2+11,4.4],[w/2-11,d/2-11,4.4],[-w/2+11,d/2-11,4.4]],1,4,true))})

// ---- under the sink
/** A cleaning bottle. kind 'spray' (trigger head), 'flat' (squeeze bottle), 'can', 'jug' (big, with a grip). body colour, cap colour; label: plain, with two bars of colour. r,h: the round space it fills. */
const cleaner=o=>piece(o,to=>{const {kind='spray',r=38,h=250,color='#4f9aa8',cap='#f3f0e8',label='#f6f3ea',mark='#4f7f8f'}=o,c={color,mat:'plastic',rough:.26},C={color:cap,mat:'plastic',rough:.4},w=r*2
 const lab=(rx,ry,z0,z1,span=120)=>{const f=(e,s,a,b)=>sheet(16,2,(u,v)=>{const t=(-90+(u-.5)*s)*D,k=Math.pow(Math.abs(Math.cos(t)),.7)*Math.sign(Math.cos(t)),q=Math.pow(Math.abs(Math.sin(t)),.7)*Math.sign(Math.sin(t));return [(rx+e)*k,(ry+e)*q,a+(b-a)*v]});to({color:label,mat:'paper',cast:false},f(.6,span,z0,z1));const d=z1-z0;to({color:mark,mat:'paper',cast:false},f(1.1,span*.7,z0+d*.58,z0+d*.76),f(1.1,span*.98,z0,z0+d*.12));to({color:shade(mark,.45),mat:'paper',cast:false},f(1.1,span*.5,z0+d*.36,z0+d*.41),f(1.1,span*.4,z0+d*.26,z0+d*.31))}
 const oval=(rx,ry,z)=>[...Array(32)].map((_,k)=>{const a=k/32*2*Math.PI,s=v=>Math.sign(v)*Math.pow(Math.abs(v),.7);return [rx*s(Math.cos(a)),ry*s(Math.sin(a)),z]})
 if(kind==='spray'){const b=h-78,x=r*.96,y=r*.66;to(c,loft([oval(x*.9,y*.9,0),oval(x,y,5),oval(x,y,b*.55),oval(x*.86,y*.9,b*.72),oval(x*.62,y*.8,b*.88),oval(13,13,b),oval(13,13,b+8)],true,true));lab(x,y,b*.10,b*.50);to(C,lathe(0,0,[[0,b+4],[17,b+4],[17,b+24],[13,b+27],[0,b+27]],20),...[...Array(14)].map((_,k)=>box([-1,16.4,b+5],[1,17.8,b+23])).map((g,k)=>moved(g,turnZ(k*360/14))));const T=move(0,0,b+26);to(C,moved(loft([rrect(4,0,22,20,6,0),rrect(2,0,24,20,7,16),rrect(-6,0,50,22,8,26),rrect(-6,0,56,22,8,42),rrect(-2,0,44,16,7,50)],true,true),T));to({color:mark,mat:'plastic'},moved(tube([[-22,0,28],[-30,0,14],[-28,0,-2],[-34,0,-16]],5,8),T),moved(cylinder([-34,0,36],[-44,0,36],8,14),T))}
 else if(kind==='flat'){const b=h-34,x=r*.98,y=r*.6;to(c,loft([oval(x*.92,y*.9,0),oval(x,y,5),oval(x,y,b*.3),oval(x*.84,y*.94,b*.52),oval(x,y,b*.76),oval(x*.8,y*.86,b*.92),oval(14,14,b),oval(14,14,b+4)],true,true));lab(x,y,b*.08,b*.36);to(C,lathe(0,0,[[0,b],[17,b],[18,b+3],[16,b+20],[8,b+24],[6,b+34],[0,b+34]],20))}
 else if(kind==='can'){to(c,lathe(0,0,[[0,0],[r-3,0],[r,3],[r,h-34],[r-2,h-30],[r*.62,h-20],[r*.62,h-20]],32));lab(r,r,h*.14,h*.62,140);to(M.steel,ring([0,0,2],r-.6,2,[0,0,1],32),ring([0,0,h-31],r-.8,2,[0,0,1],32));to(C,lathe(0,0,[[r*.66,h-26],[r*.70,h-24],[r*.66,h-3],[r*.6,h],[0,h]],28))}
 else{const b=h-30;to(c,loft([rrect(0,0,w*.94,r*1.3,14,0),rrect(0,0,w,r*1.4,16,5),rrect(0,0,w,r*1.4,16,b*.62),rrect(-w*.12,0,w*.70,r*1.1,16,b*.84),rrect(-w*.22,0,36,36,17,b),rrect(-w*.22,0,34,34,16,b+4)],true,true),tube([[w*.36,0,b*.60],[w*.42,0,b*.80],[w*.18,0,b*.90],[-w*.06,0,b*.90]],8,10));lab(r*.99,r*.70,b*.10,b*.54,110);to(C,moved(lathe(0,0,[[0,0],[20,0],[21,3],[20,26],[17,29],[0,29]],22),move(-w*.22,0,b+1)))}})

/** Shapes of the plumbing, in the world's own places. nut(p,axis,r,h): a ribbed plastic nut round p. pipe(path,r). hose(path,r): returns [tube, wires] of a braided hose. valve(to,p,o): a chrome angle valve on the wall behind it (+y). */
const plumb={
 turnTo(d){const a=norm(d),z=Math.atan2(a[1],a[0])/D,t=Math.acos(clamp(a[2],-1,1))/D;return mul(turnZ(z),turnY(t))},
 at:(p,d)=>mul(move(...p),plumb.turnTo(d)),
 nut(p,d,r=31,h=24,n=16){const L=[];for(const [z,k] of [[-h/2,.90],[-h/2+3,1],[h/2-3,1],[h/2,.90]])L.push([...Array(n*4)].map((_,j)=>{const a=j/(n*4)*2*Math.PI,q=r*k*(j%4<2?1:.93);return [Math.cos(a)*q,Math.sin(a)*q,z]}));return moved(loft(L,true,true),plumb.at(p,d))},
 collar:(p,d,r,h=6)=>moved(lathe(0,0,[[0,-h/2],[r-1,-h/2],[r,-h/2+1],[r,h/2-1],[r-1,h/2],[0,h/2]],30),plumb.at(p,d)),
 /** A smooth curve through points, as many points. */
 curve(P,n=8){const o=[],g=k=>P[clamp(k,0,P.length-1)];for(let k=0;k<P.length-1;k++)for(let j=0;j<n;j++){const t=j/n,a=g(k-1),b=g(k),c=g(k+1),d=g(k+2);o.push([0,1,2].map(m=>.5*(2*b[m]+(c[m]-a[m])*t+(2*a[m]-5*b[m]+4*c[m]-d[m])*t*t+(3*b[m]-a[m]-3*c[m]+d[m])*t*t*t)))}o.push(P.at(-1));return o},
 hose(P,r=6.5,o={}){const path=plumb.curve(P,o.n||9),W=[],A=[];let l=0;const F=path.map((p,k)=>{const d=norm(sub(path[Math.min(path.length-1,k+1)],path[Math.max(0,k-1)]));let u=norm(cross(d,Math.abs(d[2])<.9?[0,0,1]:[1,0,0]));if(k)l+=Math.hypot(...sub(p,path[k-1]));return {p,u,v:cross(d,u),l}})
  for(let k=1;k<F.length;k++){const q=F[k-1].u,d=F[k];const w=norm(sub(q,mulS(norm(cross(d.u,d.v)),q[0]*cross(d.u,d.v)[0]+q[1]*cross(d.u,d.v)[1]+q[2]*cross(d.u,d.v)[2])));d.v=cross(norm(cross(d.u,d.v)),w);d.u=w}
  const S=(s)=>{let k=1;while(k<F.length-1&&F[k].l<s)k++;const a=F[k-1],b=F[k],t=(s-a.l)/(b.l-a.l||1);return {p:a.p.map((v,m)=>v+(b.p[m]-v)*t),u:a.u.map((v,m)=>v+(b.u[m]-v)*t),v:a.v.map((v,m)=>v+(b.v[m]-v)*t)}},ns=o.strands||5,step=o.step||r*.9
  for(const s of [-1,1])for(let j=0;j<ns;j++){const pts=[];for(let x=0;x<=l;x+=step){const q=S(x),a=j/ns*2*Math.PI+s*x/(r*1.5);pts.push([0,1,2].map(m=>q.p[m]+(q.u[m]*Math.cos(a)+q.v[m]*Math.sin(a))*(r+.25)))}W.push(tube(pts,o.wire||.75,3))}
  return [tube(path,r,10),merge(W)]},
 valve(to,p,o={}){const [x,y,z]=p,m=METAL[o.metal||'chrome'],w=o.wall??y+60;to(m,moved(lathe(0,0,[[0,0],[27,0],[26,4],[12,7],[10,8],[10,w-y],[0,w-y]],26),mul(move(x,w,z),turnX(90))),cylinder([x,y+4,z-15],[x,y+4,z+18],10,16),plumb.nut([x,y+4,z+24],[0,0,1],11.5,13,6),moved(lathe(0,0,[[0,0],[9,0],[9,14],[6,16],[6,24],[0,24]],16),mul(move(x,y,z),turnX(90))));to(o.handle?{color:o.handle,mat:'plastic',rough:.3}:m,moved(loft([.86,1,1,.8].map((k,j)=>[...Array(32)].map((_,i)=>{const a=i/32*2*Math.PI,r=19*k*(1+.09*Math.cos(a*4));return [Math.cos(a)*r,Math.sin(a)*r,[0,3,13,16][j]]})),true,true),mul(move(x,y-22,z),turnX(90))))}
}
/** A sports shoe along x (toe at +x), in a space l by w, 95 high at the heel. */
const shoe=(to,o={})=>{const {l=276,w=94,h=94,color='#40566e',sole='#ece6d8',lace='#f2eee2'}=o,W=x=>{const u=clamp((x+l/2)/l,0,1);return w/2*(.80-.16*Math.sin(clamp((u-.12)/.5,0,1)*Math.PI)+.22*Math.sin(clamp((u-.42)/.58,0,1)*Math.PI*.78))*Math.pow(Math.min(1,Math.min(u,1-u)*7+.02),.42)},O=(k,z,e=0)=>[...Array(48)].map((_,j)=>{const t=j/48*2*Math.PI,x=-Math.cos(t)*l/2*k;return [x,Math.sign(Math.sin(t))*Math.max(.2,W(x/k)*k+e)*(Math.abs(Math.sin(t))>1e-6?1:0),z+(x>l*.3?(x-l*.3)*.10:0)]})
 to({color:sole,mat:'rubber',rough:.6},loft([O(.96,0),O(1,4),O(1,20),O(.985,24)],true,true));to({color:shade(color,-.25),mat:'rubber'},loft([O(1.004,8,.6),O(1.004,12,.6)],false))
 const top=x=>{const u=(x+l/2)/l;return u<.40?h-6*Math.sin(u/.4*Math.PI):Math.max(40,h-(u-.40)*l*.42)-(u>.86?(u-.86)*l*.55:0)},n=40,up=sheet(n,22,(u,v)=>{const x=-l/2+4+u*(l-8),a=Math.PI*v,b=W(x)*.97,H=top(x)-20,e=Math.pow(Math.abs(Math.sin(a)),.62);return [x,Math.cos(a)*b*(1-.18*Math.sin(a)*(u<.42?1:.5)),20+H*e]});to({color,mat:'linen'},up)
 to({color:shade(color,-.55),mat:'cotton'},moved(cushion([0,0,0],[52,25,5],1,1,16),mul(move(-l*.27,0,h-1.5),turnY(-2))));to({color:shade(color,.18),mat:'cotton'},tube([...Array(24)].map((_,k)=>{const a=k/24*2*Math.PI;return [-l*.27+54*Math.cos(a),27*Math.sin(a),h-1-3*Math.cos(a*2)]}),4.4,7,true));to({color:lace,mat:'cotton'},...[0,1,2,3,4].flatMap(k=>{const x=-2+k*15,z=top(x)+1.5;return [tube([[x-3,-24,z-10],[x,0,z+1],[x+6,24,z-13]],2.1,5),tube([[x-3,24,z-10],[x,0,z+1.6],[x+6,-24,z-13]],2.1,5)]}),tube([[-4,0,top(-4)+3],[-14,-20,top(-4)+6],[-4,-32,top(-4)-6],[-2,-8,top(-4)+4]],1.8,5),tube([[-4,0,top(-4)+3],[-14,20,top(-4)+6],[-4,32,top(-4)-6],[-2,8,top(-4)+4]],1.8,5))
 to({color:shade(color,.30),mat:'linen'},...[-1,1].map(s=>tube([[-l*.42,s*W(-l*.42)*.98,44],[-l*.2,s*(W(-l*.2)+1),36],[l*.02,s*(W(0)+.5),46],[l*.12,s*(W(l*.12)-4),54]],3,6)))}

// ---- fewer objects: shapes that never move and have the same surface become one
/** const g=gather(); ...build a room...; g.join(keep) joins what was put into the scene in between. keep: objects that the page moves, hides or paints later. */
function gather(){
 if(!gl)return {join(){}}
 const start=P3.scene.objects.length,data=new Map(),now={},bind=gl.bindBuffer,fill=gl.bufferData
 gl.bindBuffer=(t,b)=>{now[t]=b;bind.call(gl,t,b)};gl.bufferData=(t,d,u)=>{if(now[t]&&typeof d!=='number')data.set(now[t],d);fill.call(gl,t,d,u)}
 /** groups: lists of shapes that always move together (a door, a shoe). near: how far apart two shades may be (sum of red, green and blue, 0..3). They are joined within their list, in their own frame, and the list is changed. */
 return {join(keep=[],groups=[],near=.13){
  delete gl.bindBuffer;delete gl.bufferData;const no=new Set([keep,groups].flat(9)),fn=new Map(),names=new Map(),id=h=>{if(!h)return 0;if(fn.has(h))return fn.get(h);let r='';try{for(let x=-9500;x<=9500;x+=475)for(let y=-9500;y<=9500;y+=475)for(const z of [60,700,1900,4200])r+=h([x+3,y+7,z])?1:0}catch(e){r='f'+fn.size}if(!names.has(r))names.set(r,names.size+1);fn.set(h,names.get(r));return names.get(r)}
  const work=(list,own)=>{const sets=new Map()
   for(const o of list){const m=o.mesh,M=o.model,g0=o.grain||[0,0,0];if(m.moving||o.byuv||o.quilt||o.glow||!own&&!o.visible||o.dynamic||!data.has(m.pb)||m.unit!==1)continue
    let g=g0;if(!own&&o.surface[0][0]===1&&g0.some(v=>v)){const L=g0.indexOf(Math.min(...g0)),d=[M[4*L],M[4*L+1],M[4*L+2]].map(Math.abs),k=d.indexOf(Math.max(...d));if(d[k]<.999)continue;const hi=Math.max(...g0),lo=Math.min(...g0);g=[hi,hi,hi];g[k]=lo}
    // shades that nobody can tell apart count as one
    const F=o.surface.flat(),key=[F[0],F[1],F[2],F[4],F[5],g,m.smooth,o.cast,o.emit,id(o.hide),own?[...M].map(v=>v.toFixed(3))+'/'+!!o.kid+!!o.head+o.visible:''].join('|'),dark=o.rgb.map(v=>Math.pow(v,1/2.2));if(!sets.has(key))sets.set(key,[]);const L=sets.get(key),off=e=>e.c.reduce((t,v,k)=>t+Math.abs(v-dark[k]),0),q=L.filter(e=>Math.abs(e.r-F[3])<near&&off(e)<(o.emit?.02:near)).sort((a,b)=>off(a)-off(b))[0];if(q)q.l.push(o);else L.push({o,g,r:F[3],c:dark,l:[o]})}
   for(const {o,g,l} of [...sets.values()].flat()){if(l.length<2)continue;const p=[],n=[],i=[]
    for(const q of l){const M=own?P3.ONE:q.model,a=data.get(q.mesh.pb),b=q.mesh.nb&&data.get(q.mesh.nb),c=data.get(q.mesh.ib),k0=p.length/3;for(let k=0;k<a.length;k+=3){const x=a[k],y=a[k+1],z=a[k+2];p.push(M[0]*x+M[4]*y+M[8]*z+M[12],M[1]*x+M[5]*y+M[9]*z+M[13],M[2]*x+M[6]*y+M[10]*z+M[14]);if(b){const u=b[k],v=b[k+1],w=b[k+2];n.push(M[0]*u+M[4]*v+M[8]*w,M[1]*u+M[5]*v+M[9]*w,M[2]*u+M[6]*v+M[10]*w)}}for(let k=0;k<c.length;k++)i.push(c[k]+k0)
     for(const e of ['pb','nb','ub','ib'])if(q.mesh[e])gl.deleteBuffer(q.mesh[e]);gl.deleteVertexArray(q.mesh.vao)}
    const gone=new Set(l);P3.scene.objects.splice(0,Infinity,...P3.scene.objects.filter(q=>!gone.has(q)));const q=P3.put(n.length?{p,n,i}:{p,i},{color:o.color,cast:o.cast,emit:o.emit,shine:o.shine,hide:o.hide,grain:g});q.surface=o.surface;q.rgb=o.rgb
    if(own){for(const e of ['kid','head','small','visible','model'])if(o[e]!==undefined)q[e]=o[e];list.splice(0,Infinity,...list.filter(e=>!gone.has(e)),q)}}}
  work(P3.scene.objects.slice(start).filter(o=>!no.has(o)),false);for(const l of groups)work(l,true)
 }}
}

// ---- clear glass: drawn over the finished picture, with its depth
const CLEAR=[];let glassProg=null
/** Adds something clear to the scene. o: at, turn, tip, model, tint, a (how strongly the glass itself shows, .1), visible, hide(eye), dynamic. */
function clear(g,o={}){
 let m=o.model;if(!m){m=mul(move(...(o.at||[0,0,0])),turnZ(o.turn||0));if(o.tip)m=mul(m,turnX(o.tip));if(o.roll)m=mul(m,turnY(o.roll))}
 const obj={mesh:gl?P3.upload(g,o.dynamic):null,model:m,tint:P3.lin(o.tint||'#d7eae8'),a:o.a??.10,edge:o.edge??.55,sparkle:o.sparkle??1,visible:o.visible!==false,hide:o.hide};CLEAR.push(obj);return obj
}
function lens(){                                             // the engine's camera, worked out again
 const v=P3.view,a=v.az*D,e=clamp(v.el,2,88)*D,eye=add(v.at,mulS([Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)],v.dist)),n=Math.max(20,v.dist/40),f=v.dist*4+8000,t=1/Math.tan(v.fov*D/2),asp=stage.clientWidth/stage.clientHeight
 const F=norm(sub(v.at,eye)),s=norm(cross(F,[0,0,1])),u=cross(s,F),d=(p,q)=>p[0]*q[0]+p[1]*q[1]+p[2]*q[2]
 const R=P3.scene.radius,up=Math.abs(P3.scene.sun[2])>.95?[0,1,0]:[0,0,1],C=P3.scene.centre,E=add(C,mulS(P3.scene.sun,R*2)),f2=norm(sub(C,E)),s2=norm(cross(f2,up)),u2=cross(s2,f2)
 const LP=mul([1/R,0,0,0,0,1/R,0,0,0,0,-2/(R*4-10),0,0,0,-(R*4+10)/(R*4-10),1],[s2[0],u2[0],-f2[0],0,s2[1],u2[1],-f2[1],0,s2[2],u2[2],-f2[2],0,-d(s2,E),-d(u2,E),d(f2,E),1])
 return {eye,LP,VP:mul([t/asp,0,0,0,0,t,0,0,0,0,(f+n)/(n-f),-1,0,0,2*f*n/(n-f),0],[s[0],u[0],-F[0],0,s[1],u[1],-F[1],0,s[2],u[2],-F[2],0,-d(s,eye),-d(u,eye),d(F,eye),1])}
}
const ROOM=`vec3 room(vec3 R,float r){vec3 c=mix(floorlight*.75,sky*.8,smoothstep(-.25,.2,R.z));c=mix(c,skylight*1.15,smoothstep(.25,.95,R.z));
  vec3 s=normalize(vec3(sun.xy,.42*length(sun.xy)+.0001)),x=normalize(vec3(-s.y,s.x,0.));float w=.05+r*.55;
  float win=smoothstep(.34+w,.34-w,abs(dot(R,x)))*smoothstep(.36+w,.36-w,abs(R.z-.42))*step(0.,dot(R,s))*(1.-smoothstep(.02,.05+r*.2,.018-abs(dot(R,x)))*(1.-r));return c+sunlight*win*1.5*(1.-.75*r);}
 vec3 tone(vec3 l){float Y=dot(l,vec3(.2126,.7152,.0722));l=max(mix(vec3(Y),l,.95),0.);l=mix(l,.55+.45*(1.-exp(-(l-.55)/.45)),step(.55,l));return mix(l,l*l*(3.-2.*l),.22*step(l,vec3(1.)));}
`
/** The light of the scene as uniforms, for a page's own shader: vec3 sun,sky,skylight,floorlight,sunlight,eye; float exposure; int lamps; vec4 lampP[6]; vec3 lampC[6]. */
const LIGHTS='uniform vec3 sun,sky,skylight,floorlight,sunlight,eye; uniform float exposure; uniform int lamps; uniform vec4 lampP[6]; uniform vec3 lampC[6];\n'
function lightUp(P,eye){const S=P3.scene,L=S.lamps.slice(0,6);gl.uniform3fv(P.u('sun'),S.sun);gl.uniform3fv(P.u('sky'),P3.lin(S.sky));for(const k of ['skylight','floorlight','sunlight'])gl.uniform3fv(P.u(k),S[k]);gl.uniform3fv(P.u('eye'),eye);gl.uniform1f(P.u('exposure'),S.exposure);gl.uniform1i(P.u('lamps'),L.length);if(L.length){gl.uniform4fv(P.u('lampP'),L.flatMap(l=>[...l.p,l.reach??1800]));gl.uniform3fv(P.u('lampC'),L.flatMap(l=>P3.lin(l.color||'#ffd9a0').map(v=>v*(l.power??1))))}}
/** The engine's light for a page's own shader: LIGHTS, soft shadow litAt(p,facing), darkness in corners occAt(), lightOn(N,lit,occ), shine(N,V,rough,F0,lit,occ), noise N4, room() and tone(). Set with shadeUp(P,lens()). Draw from app.overlay, when the engine's pictures are still bound. */
const SHADE=LIGHTS+`uniform highp sampler2DShadow shadow; uniform sampler2D depths,ao,noises; uniform mat4 lightproj; uniform vec2 screen; uniform float farK; uniform int best;
 const vec2 DISC[16]=vec2[](vec2(.05,.02),vec2(-.42,.12),vec2(.10,-.50),vec2(.13,.42),vec2(-.326,-.406),vec2(-.840,-.074),vec2(-.696,.457),vec2(-.203,.621),vec2(.962,-.195),vec2(.473,-.480),vec2(.519,.767),vec2(.185,-.893),vec2(.507,.064),vec2(.896,.412),vec2(-.322,-.933),vec2(-.792,-.598));
 vec4 N4(vec2 q){return texture(noises,q);}
 float litAt(vec3 p,float fg){vec4 l=lightproj*vec4(p,1.);vec3 s=l.xyz/l.w*.5+.5;float v=1.;if(s.x>0.&&s.x<1.&&s.y>0.&&s.y<1.&&s.z<1.){float b=.0006+.0022*(1.-fg),e=1./2048.,an=6.283*fract(52.9829*fract(dot(gl_FragCoord.xy,vec2(.06711,.00584))));mat2 R=mat2(cos(an),sin(an),-sin(an),cos(an));float w=2.2;
  if(best>0){float d=0.,m=0.;for(int i=4;i<14;i++){float z=texture(depths,s.xy+R*DISC[i]*e*14.).r;if(z<s.z-b*1.5){d+=z;m++;}}if(m<.5)w=0.;else w=clamp((s.z-d/m)*farK,1.1,13.);}
  if(w>0.){v=0.;for(int i=0;i<16;i++)v+=texture(shadow,vec3(s.xy+R*DISC[i]*e*w,s.z-b*(1.+w*.12)));v/=16.;}}return v;}
 float occAt(){return best>0?texture(ao,gl_FragCoord.xy/screen).r:1.;}
 vec3 lampsOn(vec3 p,vec3 N){vec3 s=vec3(0);for(int i=0;i<lamps;i++){vec3 d=lampP[i].xyz-p;float r=length(d);d/=r;float f=pow(clamp(1.-pow(r/lampP[i].w,2.),0.,1.),2.)/(1.+pow(r/(lampP[i].w*.22),2.));s+=lampC[i]*f*(max(dot(N,d),0.)*.85+.15);}return s;}
 vec3 lightOn(vec3 N,float lit,float occ){float pw=length(sun);vec3 S=sun/max(pw,1e-4);return (mix(floorlight,skylight,.5+.5*N.z)+sky*.10*(1.-abs(N.z))+skylight*.16*max(dot(N.xy,normalize(S.xy+.0001)),0.))*occ+sunlight*pw*max(dot(N,S),0.)*lit*mix(1.,occ,.35);}
`+ROOM+`
 vec3 shine(vec3 N,vec3 V,float rough,vec3 F0,float lit,float occ){float pw=length(sun);vec3 S=sun/max(pw,1e-4),R=reflect(-V,N),H=normalize(S+V);float nv=max(dot(N,V),.001),f=max(dot(N,S),0.),al=rough*rough,nh=max(dot(N,H),0.),dn=nh*nh*(al*al-1.)+1.,D=al*al/(3.1416*dn*dn+1e-5),vis=.25/mix(nv*f+.02,1.,al*.5+.3);vec3 F=F0+(max(vec3(1.-rough),F0)-F0)*pow(1.-nv,5.);
  return room(R,rough)*F*mix(1.,occ,.8)*(1.-.55*rough)+sunlight*pw*min(D*vis,24.)*F*f*lit;}
 vec4 pixelOf(vec3 l){return vec4(pow(tone(l*exposure),vec3(1./2.2)),1.);}
`
function shadeUp(P,L){const S=P3.scene;lightUp(P,L.eye);gl.uniform1i(P.u('shadow'),0);gl.uniform1i(P.u('ao'),5);gl.uniform1i(P.u('noises'),6);gl.uniform1i(P.u('depths'),7);gl.uniformMatrix4fv(P.u('lightproj'),false,L.LP);gl.uniform2f(P.u('screen'),gl.canvas.width,gl.canvas.height);gl.uniform1f(P.u('farK'),S.radius*3.6);gl.uniform1i(P.u('best'),P3.quality)}
function program(vs,fs){const p=gl.createProgram();for(const [t,s] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const o=gl.createShader(t);gl.shaderSource(o,'#version 300 es\n'+s);gl.compileShader(o);if(!gl.getShaderParameter(o,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(o));gl.attachShader(p,o)}gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p));const u={};return {p,u:n=>u[n]??(u[n]=gl.getUniformLocation(p,n))}}
function clearPass(){
 const list=CLEAR.filter(o=>o.visible&&o.mesh);if(!list.length||!gl)return
 if(!glassProg)glassProg=program(`layout(location=0) in vec3 v; layout(location=1) in vec3 n; uniform mat4 viewproj,model; out vec3 p,N; void main(){vec4 w=model*vec4(v,1.);p=w.xyz;N=mat3(model)*n;gl_Position=viewproj*w;}`,
  `precision highp float; in vec3 p,N; out vec4 o; uniform vec3 tint; uniform float body,edge,smooth_,sparkle; ${LIGHTS}${ROOM}
  void main(){vec3 V=normalize(eye-p),n=smooth_>.5?normalize(N):normalize(cross(dFdx(p),dFdy(p)));if(dot(n,V)<0.)n=-n;
   float nv=max(dot(n,V),.001),F=.04+.96*pow(1.-nv,5.),pw=length(sun);vec3 S=sun/max(pw,1e-4),H=normalize(S+V),R=reflect(-V,n);
   float g=pow(max(dot(n,H),0.),420.)*9.+pow(max(dot(n,H),0.),60.)*.25;
   vec3 up=mix(floorlight,skylight,.5+.5*n.z)+sky*.12,sp=room(R,.05)*F*1.25+sunlight*pw*g*sparkle;
   float a=clamp(body+edge*pow(1.-nv,2.2),0.,.92);vec3 c=tint*(up+sunlight*pw*.35)*1.05;
   for(int i=0;i<lamps;i++){vec3 d=lampP[i].xyz-p;float r=length(d);d/=r;float f=pow(clamp(1.-pow(r/lampP[i].w,2.),0.,1.),2.)/(1.+pow(r/(lampP[i].w*.22),2.));vec3 h=normalize(d+V);sp+=lampC[i]*f*(pow(max(dot(n,h),0.),220.)*5.*sparkle+F*.4);c+=tint*lampC[i]*f*.25;}
   vec3 l=tone((c*a+sp)*exposure);float A=clamp(a+F*.55+g*.4,0.,1.);o=vec4(pow(max(l/max(A,.001),0.),vec3(1./2.2))*A,A);o.rgb=min(o.rgb,vec3(1.));}`)
 const L=lens(),P=glassProg;gl.useProgram(P.p);gl.uniformMatrix4fv(P.u('viewproj'),false,L.VP);lightUp(P,L.eye)
 gl.enable(gl.BLEND);gl.blendFuncSeparate(gl.ONE,gl.ONE_MINUS_SRC_ALPHA,gl.ZERO,gl.ONE);gl.depthMask(false);gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(-1,-1)
 const far=o=>{const m=o.model;return Math.hypot(m[12]-L.eye[0],m[13]-L.eye[1],m[14]-L.eye[2])};for(const o of list.sort((a,b)=>far(b)-far(a))){if(o.hide&&o.hide(L.eye))continue
  gl.uniformMatrix4fv(P.u('model'),false,o.model);gl.uniform3fv(P.u('tint'),o.tint);gl.uniform1f(P.u('body'),o.a);gl.uniform1f(P.u('edge'),o.edge);gl.uniform1f(P.u('sparkle'),o.sparkle);gl.uniform1f(P.u('smooth_'),o.mesh.smooth?1:0);gl.bindVertexArray(o.mesh.vao);gl.drawElements(gl.TRIANGLES,o.mesh.count,o.mesh.type,0)}
 gl.disable(gl.POLYGON_OFFSET_FILL);gl.depthMask(true);gl.disable(gl.BLEND);gl.bindVertexArray(null)
}
return {out,lying,METAL,paintOf,rrect,loft,wallTiles,tiles:o=>piece({cast:false,...o},to=>wallTiles(to,o)),handle,front,units,worktop,sink,tap,burner,grate,knobShape,range,hood,pan,panStack,fridge,kettle,toaster,breadSlice,jar,canister,knifeBlock,boards,spoonShape,utensils,rail,teaTowel,shelf,plates,bowls,glass,bottle,fruit,fruitShape,loaf,paperRoll,soap,pendant,bin,
 cutlery,croissant,eggCup,toastPlate,fullBowl,jug,napkin,cleaner,plumb,shoe,gather,clear,CLEAR,clearPass,lens,ROOM,LIGHTS,SHADE,shadeUp,lightUp,program}
})()
