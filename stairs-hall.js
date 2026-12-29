'use strict'
// The entrance hall with the staircase for the stairs page. Loaded after play3d.js, play3d-decor.js and play3d-decor-hall.js, before stairs.js.
// STAIRHALL.build({n,rise,going,width,radius}): x uphill, y from the wall (0) towards the banister (width), z up, mm. The front edge of step k is at x=(k-1)*going, its top at z=k*rise;
// the landing is step n+1. Steps, landing and hall floor are exactly flat and bare, the risers upright and flush with the edges, the edges a quarter circle of the given radius.
// Nothing stands in front of the wall's face (y=0) lower than 800 above the steps, and nothing beside the steps rises above them except the banister (balusters, posts, handrail), which is left
// out of the picture whenever it would stand between the viewer and the robot, or between the viewer and what is looked at.
const STAIRHALL=(()=>{
const {box,roundBox,tube,cylinder,cushion,merge,moved,facet,normals,put,scene,view}=P3,off={}
function build(o={}){
 const Q=DECOR,H=DECOR_HALL,M=Q.M,{n:N=5,rise:R=180,going:G=280,width:W=840,radius:r=11,landing:LD=1250}=o
 const X6=N*G,TOP=(N+1)*R,far=X6+LD,X0=-2500,YE=2300,WB=-30,FACE=W+74,END=W+100,BY=W+60,HT=3650
 const WALL='#c3cbc4',PANEL='#ece6d7',OAK='#a88a60',RAIL='#7a4b2b',DOOR='#54707a',S=R/G
 const raw=x=>R+x*S,clampZ=(x,a,lo)=>clamp(raw(x)+a,lo,TOP+lo)                  // the line over the edges of the steps; the same line a up, level at lo over the hall floor and over the landing
 const kinks=(a,lo,x0,x1)=>{const p=(lo-a-R)/S,q=(TOP+lo-a-R)/S;return [x0,...[p,q].filter(x=>x>x0+1&&x<x1-1),x1].map(x=>[x,clampZ(x,a,lo)])}
 // ---- what is left out of the picture, and when
 const robotAt=()=>{try{return at(P3.robotBase(),[0,0,0])}catch(e){return view.at}}
 const between=(e,p)=>{if(e[1]<=BY+20||p[1]>=W)return false;const t=(e[1]-BY)/(e[1]-p[1]),x=e[0]+(p[0]-e[0])*t,z=e[2]+(p[2]-e[2])*t;return x>-230&&z<raw(Math.max(x,-60))+1250}
 const G_={wall:e=>off.wall||e[1]<WB,back:e=>off.back||e[0]>far,front:e=>off.front||e[0]<X0,side:e=>off.side||e[1]>YE,banister:e=>off.banister||between(e,view.at)||between(e,robotAt())||e[2]>TOP+1500&&e[1]>W-300&&Math.abs(e[0]-view.at[0])<700,
  hall:()=>!!off.hall,stairs:()=>!!off.stairs,floor:()=>!!off.floor}
 // ---- shapes
 /** A bar with the outline prof [[y,dz],...] along the line path [[x,z],...]; its ends and bends are upright. */
 const along=(prof,path,smooth=false)=>{const p=[],i=[],n=prof.length;for(const [x,z] of path)for(const [y,d] of prof)p.push(x,y,z+d);for(let k=0;k<path.length-1;k++)for(let j=0;j<n;j++){const a=k*n+j,b=k*n+(j+1)%n;i.push(a,a+n,b,b,a+n,b+n)}
  for(const s of [0,(path.length-1)*n])for(let j=2;j<n;j++)i.push(s,s+j-1,s+j);const g={p,i};if(smooth){g.n=normals(p,i,true);return g}return facet(g)}
 /** The outline prof [[x,z],...] (bulging outwards) drawn along y. */
 const across=(prof,y0,y1)=>{const p=[],i=[],n=prof.length;for(const y of [y0,y1])for(const [x,z] of prof)p.push(x,y,z);for(let j=0;j<n;j++){const b=(j+1)%n;i.push(j,b,j+n,b,b+n,j+n)}for(const s of [0,n])for(let j=2;j<n;j++)i.push(s,s+j-1,s+j);return facet({p,i})}
 const flat=(P,y,dir=-1)=>{const p=P.flatMap(([x,z])=>[x,y,z]),i=[];for(let j=2;j<P.length;j++)i.push(0,j-1,j);return {p,n:P.flatMap(()=>[0,dir,0]),i}}
 const step=(k,x1,y0,y1,t=28)=>{const x=(k-1)*G,z=k*R,arc=[];for(let j=0;j<=6;j++){const a=j/6*Math.PI/2;arc.push([x+r-r*Math.cos(a),z-r+r*Math.sin(a)])}
  // the rounded edge with smooth shading, the rest flat
  const p=[],n=[],i=[];for(const y of [y0,y1])for(let j=0;j<=6;j++){const a=j/6*Math.PI/2;p.push(arc[j][0],y,arc[j][1]);n.push(-Math.cos(a),0,Math.sin(a))}for(let j=0;j<6;j++)i.push(j,j+1,j+7,j+1,j+8,j+7)
  return [{p,n,i},across([[x,z-t],...arc,[x1,z],[x1,z-t]],y0,y1)]}
 let seed=7;const rnd=()=>(seed=(seed*16807)%2147483647)/2147483647
 const out={}
 H.batch(()=>{
 // ================= the stairs =================
 {const st={hide:G_.stairs},tones=[OAK,Q.shade(OAK,-.09),Q.shade(OAK,.07)],T=[[],[],[]];
  for(let k=1;k<=N;k++)T[(k*2)%3].push(...step(k,k*G,0,END-14),roundBox([(k-1)*G+1,END-22,k*R-28],[k*G+6,END,k*R],9,3))
  T.forEach((l,k)=>l.length&&put(merge(l),{...Q.wood(tones[k],Q.Y,'floorwood'),...st}))
  const RS={color:'#f1ecdf',mat:'gloss',rough:.5,...st},rs=[];for(let k=1;k<=N+1;k++)rs.push(box([(k-1)*G,0,(k-1)*R],[(k-1)*G+20,FACE,k*R-29]));put(merge(rs),RS)
  put(merge(Array.from({length:N+1},(_,k)=>box([k*G+1.5,0,(k+1)*R-31],[k*G+19,FACE,(k+1)*R-26]))),{color:'#4a3a2a',mat:'flat',cast:false,...st})
  // the landing: a front board like a step, planks behind it
  put(merge(step(N+1,X6+140,0,END-14)),{...Q.wood(OAK,Q.Y,'floorwood'),...st});const L=[[],[],[]];for(let y=0,k=0;y<FACE;y+=(FACE+12)/8,k++){let x=X6+140.8;while(x<far){const e=Math.min(far,x+500+rnd()*700);L[Math.floor(rnd()*3)].push(box([x,y+.8,TOP-28],[e-1.4,y+(FACE+12)/8-.8,TOP]));x=e}}
  L.forEach((l,k)=>l.length&&put(merge(l),{...Q.wood(tones[k],Q.X,'floorwood'),...st}));put(roundBox([X6+1,END-24,TOP-28],[far,END,TOP],9,3),{...Q.wood(OAK,Q.X,'floorwood'),...st})
  // the side under the steps: panels, a cupboard door, a board that follows the slope, a scroll under the end of every step
  const P={color:PANEL,mat:'gloss',rough:.5,...st},side=[];for(let k=1;k<=N;k++)side.push(box([(k-1)*G,W-10,0],[k*G,FACE,k*R-28]));side.push(box([X6,W-10,0],[far,FACE,TOP-28]));put(merge(side),P)
  const low=x=>Math.min(raw(x)-R-120,TOP-R-60),bead=[],bars=[];const xb=(60+R+120-R)/S,xt=(TOP-R-60+120)/S
  bead.push(along([[FACE,-14],[FACE+7,-12],[FACE+12,-4],[FACE+12,3],[FACE+6,9],[FACE+6,14],[FACE,16]],[[(150+120)/S,150],[xt,low(xt)],[far,low(far)]]))
  bead.push(roundBox([-4,FACE-2,0],[far,FACE+16,128],4,2),roundBox([-4,FACE-2,120],[far,FACE+9,146],4,2))
  const frame=(P_,d=9.5)=>{const y=FACE+1;bars.push(tube(P_.map(([x,z])=>[x,y,z]),d,8,true));}
  const z0=205,zt=x=>low(x)-62;for(const [a,b] of [[760,1040],[1110,X6+30]])frame([[a,z0],[b,z0],[b,zt(b)],[a,zt(a)]]);frame([[X6+940,z0],[far-70,z0],[far-70,zt(far)],[X6+940,zt(far)]])
  put(merge(bead),P);put(merge(bars),P)
  {const a=X6+160,b=X6+800,z=zt(far)+22;put(merge([roundBox([a,FACE,158],[b,FACE+16,z],5,2)]),P);const l=[];for(const [d,q] of [[58,9],[84,5]])l.push(tube([[a+d,FACE+16,158+d],[b-d,FACE+16,158+d],[b-d,FACE+16,z-d],[a+d,FACE+16,z-d]],q,8,true));put(merge(l),P);put(merge([moved(Q.lathe(0,0,[[0,0],[9,0],[8,10],[16,20],[17,28],[11,35],[0,36]],20),mul(move(a+32,FACE+16,500),turnX(-90)))]),{...M.brass,...st});put(merge([200,z-60].map(v=>cylinder([b+3,FACE+12,v-34],[b+3,FACE+12,v+34],6,10))),{...M.brass,...st})}
  const sc=[];for(let k=1;k<=N;k++){const x=(k-1)*G,z=k*R-28,c=[];for(let j=0;j<=30;j++){const t=j/30,a=-1.2+t*6.6,q=30*(1-t*.78);c.push([x+66+q*Math.cos(a)*1.15,FACE+3,z-40-q*Math.sin(a)*.9])}sc.push(tube([...H.curve([[x+G-26,FACE+3,z-14],[x+190,FACE+3,z-20],[x+130,FACE+3,z-42],[x+96,FACE+3,z-22]],6),...c],5,6));sc.push(roundBox([x+2,FACE-2,z-14],[x+G,FACE+8,z],3,2))}put(merge(sc),P)}
 // ================= the banister =================
 {const b={hide:G_.banister,cast:false},w={color:'#f3eee2',mat:'gloss',rough:.42,...b},RH=905,bal=[]
  const spin=(x,z0,z1)=>{const h=z1-z0,a=z0+150,c=z1-170,L=c-a,q=[[13,0],[18,.02],[18,.045],[12,.07],[13,.10],[21,.20],[22.5,.27],[19,.38],[13.5,.55],[11,.78],[10.5,.90],[15,.925],[15,.95],[11,.97],[14,1]];return [roundBox([x-17,BY-17,z0],[x+17,BY+17,a],2.5,1),roundBox([x-15,BY-15,c],[x+15,BY+15,z1],2.5,1),Q.lathe(x,BY,q.map(([r_,t])=>[r_,a+t*L]),12)]}
  for(let k=1;k<=N;k++)for(const d of [.27,.77]){const x=(k-1+d)*G;if(k===1&&d<.2)continue;bal.push(...spin(x,k*R,raw(x)-R+RH))}
  for(let x=X6+175;x<far-60;x+=140)bal.push(...spin(x,TOP,TOP+RH-20));put(merge(bal),w)
  const post=(x,z0,h)=>[roundBox([x-46,BY-46,z0],[x+46,BY+46,z0+h],5,2),roundBox([x-54,BY-54,z0],[x+54,BY+54,z0+190],6,2),roundBox([x-58,BY-58,z0+h],[x+58,BY+58,z0+h+20],6,2),roundBox([x-50,BY-50,z0+h+18],[x+50,BY+50,z0+h+34],6,2),...[[0,1],[0,-1],[1,0],[-1,0]].map(([u,v])=>{const c=[[-1,0],[1,0],[1,1],[-1,1]].map(([s,t])=>[x+u*46+(u?0:s*27),BY+v*46+(v?0:s*27),z0+250+t*(h-330)]);return tube(c,4.5,6,true)})]
  const xn=-52,xk=X6+50;put(merge([...post(xn,0,raw(xn)+RH-R+70),...post(xk,TOP,RH+110)]),w);put(merge([[xn,raw(xn)+RH-R+104],[xk,TOP+RH+144]].map(([x,z])=>Q.lathe(x,BY,[[0,0],[30,0],[24,10],[20,18],[34,32],[45,54],[45,72],[34,92],[16,104],[0,107]].map(([a,c])=>[a,z+c]),26))),{...Q.wood(RAIL,Q.Z),...b})
  const hr=[[-24,-26],[-26,-10],[-33,2],[-33,15],[-22,27],[0,32],[22,27],[33,15],[33,2],[26,-10],[24,-26]].map(([y,d])=>[BY+y,d]);put(merge([along(hr,[[xn+44,raw(xn+44)-R+RH+18],[xk-44,raw(xk-44)-R+RH+18]],true),along(hr,[[xk+44,TOP+RH],[far,TOP+RH]],true)]),{...Q.wood(RAIL,Q.X),...b})}
 // ================= the wall beside the steps: panels that follow the slope, a rail on brackets =================
 {const h={hide:G_.wall,cast:false};Q.wall({from:[X0,WB],to:[far,WB],h:HT,color:WALL,skirt:false,hide:G_.wall})
  const P={color:PANEL,mat:'gloss',rough:.5,...h},sk=[60,125],cap=[700,900],Zs=x=>clampZ(x,...sk),Zc=x=>clampZ(x,...cap),xs=[X0,(sk[1]-sk[0]-R)/S,(cap[1]-cap[0]-R)/S,(TOP+sk[1]-sk[0]-R)/S,(TOP+cap[1]-cap[0]-R)/S,far].sort((a,b)=>a-b)
  const p=[],i=[];xs.forEach((x,k)=>{p.push(x,-14,Math.max(0,Zs(x)-60),x,-14,Zc(x));if(k)i.push(2*k-2,2*k-1,2*k,2*k-1,2*k+1,2*k)});put({p,n:p.map((_,k)=>k%3===1?1:0),i},P)
  put(merge([along([[-16,-Math.min(400,TOP)],[-1,-400],[-1,-26],[-5,-16],[-5,-9],[-11,0],[-16,0]],kinks(...sk,X0,far)),along([[-14,-40],[-4,-34],[-2,-14],[14,-6],[16,6],[8,12],[-30,14],[-30,-20]],kinks(...cap,X0,far))]),P)
  const fr=[];for(const [a,b,k] of [[X0+70,-330,5],[-250,X6+190,4],[X6+270,far-70,2]]){const w=(b-a+80)/k;for(let j=0;j<k;j++){const x0=a+j*w,x1=x0+w-80,mid=xs.filter(x=>x>x0+4&&x<x1-4),X=[x0,...mid,x1];for(const [d,q] of [[0,9.5]]){const lo=X.map((x,m)=>{const e=m?m===X.length-1?-d:0:d;return [x+e,-13,Zs(x+e)+85+d]}),hi=X.map((x,m)=>{const e=m?m===X.length-1?-d:0:d;return [x+e,-13,Zc(x+e)-105-d]}).reverse();fr.push(tube([...lo,...hi],q,8,true))}}}
  put(merge(fr),P)
  const z=x=>raw(x)-R+RH_,RH_=905,a=-120,b=X6+90,pts=[[a-52,-6,z(a-52)],[a-46,16,z(a-46)],[a-26,40,z(a-26)],[a+10,50,z(a+10)],[a+90,50,z(a+90)],[b-60,50,z(b-60)],[b,50,z(b)-8],[b+120,50,z(b)+6],[b+330,50,z(b)+6],[b+372,34,z(b)+6],[b+380,-4,z(b)+6]];put(tube(H.curve(pts,5),21,14),{...Q.wood(RAIL,Q.X),...h})
  put(merge([0,X6*.33,X6*.66,X6-10,b+290].map(x=>{const q=x>b?z(b)+6:z(x);return [moved(Q.lathe(0,0,[[0,0],[27,0],[27,5],[14,12],[0,12]],20),mul(move(x,-14,q-70),turnX(-90))),tube(H.curve([[x,-6,q-70],[x,28,q-72],[x,49,q-54],[x,50,q-20]],5),6.5,9)]}).flat()),{...M.brass,...h})
  // pictures that rise with the steps
  const pic=[[-330,300,380,'leaf'],[90,400,320,'hills'],[520,300,390,'abstract'],[930,410,310,'lines'],[1340,300,380,'fruit']];pic.forEach(([x,w,hh,art],k)=>Q.picture({at:[x,WB,clampZ(x,1270,1450)],turn:180,w,h:hh,art,frame:k%2?'#5b3d28':'#2f2b27',seed:k+3,hide:G_.wall}))
  // coats over a bench at the foot
  const RK={at:[-1650,WB,1700],turn:180,w:900,hooks:[-.38,-.12,.12,.36],color:'#a9744a',hide:G_.wall};H.coatRack({...RK,metal:'brass'});H.coat({at:H.hook(RK,0),turn:180,style:'coat',color:'#8a5a4c',k:.92,seed:3,hide:G_.wall});H.coat({at:H.hook(RK,1),turn:180,style:'denim',color:'#5b7387',k:.8,seed:5,hide:G_.wall});H.scarf({at:H.hook(RK,2),turn:180,color:'#d0a34a',stripe:'#f3ead6',len:600,w:84,hide:G_.wall});H.tote({at:H.hook(RK,3),turn:180,color:'#e6dcc6',print:'#54707a',w:270,h:310,hide:G_.wall})
  H.bench({at:[-1650,160,0],turn:180,w:980,d:300,h:440,shelf:120,side:26,color:'#b07c4c',cushion:'#6c8587',padT:36,hide:G_.wall});for(const [k,kind,c] of [[0,'runner','#d8d3c6'],[1,'runner','#d8d3c6'],[3,'loafer','#6a4030'],[4,'loafer','#6a4030'],[6,'ankle','#a9683c'],[7,'ankle','#a9683c']])H.shoe({at:[-2055+k*108,160,120],turn:90,kind,side:k%2,len:262,color:c,hide:G_.wall})
  H.sconce({at:[X6+620,WB,TOP+1690],turn:180,hide:G_.wall})}
 // ================= behind the landing: a door above, a window over a table in the passage =================
 {const h={hide:G_.back},DY=W/2;Q.wall({from:[far,WB],to:[far,YE],h:HT,color:WALL,skirt:false,hide:G_.back,openings:[{a:DY-WB-420,b:DY-WB+420,z0:TOP,z1:TOP+2050},{a:1230-WB,b:2030-WB,z0:1060,z1:2160}]})
  Q.piece({at:[far,DY,TOP],turn:-90,cast:false,...h},to=>{H.casing(to,840,2050);H.leafParts(to,{w:826,h:2040,color:DOOR,top:'panels',metal:'brass',knob:true,kick:false})})
  put(merge([box([far-14,WB,TOP],[far,DY-510,TOP+125]),box([far-14,DY+510,TOP],[far,W+40,TOP+125]),roundBox([far-18,FACE,0],[far,YE,146],5,2)]),{color:PANEL,mat:'gloss',rough:.5,cast:false,...h})
  Q.window({at:[far,1630,1060],turn:-90,w:800,h:1100,bars:[2,3],view:'garden',curtains:'#e7dcc4',closed:.02,drop:-90,hide:G_.back})
  // the table: lamp, bowl of keys, letters, flowers
  const cx=far-195,cy=1610,hl={hide:G_.hall};Q.piece({at:[cx,cy,0],turn:-90,...hl},to=>{const V=Q.wood('#9a683f',Q.Z),A=Q.wood('#a5714a',Q.X);to(A,roundBox([-500,-165,772],[500,165,800],7,2),roundBox([-452,-140,690],[452,-122,772],3,1),roundBox([-452,122,690],[452,140,772],3,1),roundBox([-452,-130,190],[452,130,210],4,1));to(V,...[-1,1].flatMap(u=>[-1,1].map(v=>Q.taper(u*438,v*120,0,772,13,21))));for(const s of [-1,1])to(A,roundBox([s*225-205,-144,700],[s*225+205,-134,764],3,1));to(M.brass,...[-1,1].map(s=>moved(Q.lathe(0,0,[[0,0],[6,0],[6,9],[12,13],[12,20],[0,25]],14),mul(move(s*225,-144,732),turnX(90)))))})
  Q.tableLamp({at:[cx+20,cy+350,800],h:470,r:135,color:'#5d8079',on:true,...hl});H.keyBowl({at:[cx-40,cy+60,800],color:'#c98a4b',...hl});Q.flowers({at:[cx+10,cy-330,800],h:360,color:'#e9e4d6',c:['#d98f6a','#f0e3c0','#8aa3b0'],n:12,seed:5,...hl})
  Q.piece({at:[cx-50,cy-110,800],turn:-70,...hl},to=>{let z=0;for(const [k,c] of ['#f4f1e8','#dfe8ee','#dfc092'].entries()){H.into(to,H.envelopeParts(220,112,2.4,{paper:c,stamp:['#b8443a','#2f6f8f','#5a8a4a'][k],window:k===1,seed:k+2}),mul(move(k*9,k*7,z+1.6),turnZ(k*11-8)));z+=3}})
  Q.piece({at:[cx,cy+200,210],turn:-90,...hl},to=>to({color:'#6c8587',mat:'linen'},roundBox([-150,-105,0],[150,105,170],10,2),roundBox([-154,-109,168],[154,109,190],6,2)));Q.bookStack({at:[cx,cy-190,210],turn:-80,n:5,...hl});Q.plant({at:[far-250,2110-0,0],kind:'fig',h:1500,r:145,potH:270,color:'#e4dac6',potMat:'ceramic',seed:6,...hl})}
 // ================= the wall opposite, and the front door =================
 {Q.wall({from:[far,YE],to:[X0,YE],h:HT,color:WALL,panel:860,panelColor:PANEL,hide:G_.side});Q.mirror({at:[600,YE,1580],w:720,h:980,hide:G_.side});Q.picture({at:[-500,YE,1600],w:420,h:520,art:'photo',frame:'#5b3d28',hide:G_.side});
  Q.wall({from:[X0,YE],to:[X0,WB],h:HT,color:WALL,hide:G_.front,openings:[{a:YE-1530,b:YE-650,z0:0,z1:2062}]});Q.piece({at:[X0,1090,0],turn:90,cast:false,hide:G_.front},to=>{H.casing(to,880,2062,{sill:5});H.leafParts(to,{w:866,h:2040,color:DOOR,top:'arch',slot:1040,view:'garden'})})
  H.doormat({x0:X0+60,y0:700,x1:X0+560,y1:1480,h:7,color:'#a88455',border:'#4b3b2b',n:2600,hide:G_.hall});H.umbrellaStand({at:[X0+170,1830,0],r:80,h:540,color:'#4c585e',umbrellas:['#a4483a','#2f4658'],hide:G_.hall})}
 // ================= the hall floor: eight-sided cream tiles with a small dark square between them, a dark border =================
 {const A=250,c=62,g=1.6,cut=(P,rc)=>{for(const [ax,v,s] of [[0,rc[0],1],[0,rc[2],-1],[1,rc[1],1],[1,rc[3],-1]]){const q=[];for(let k=0;k<P.length;k++){const a=P[k],b=P[(k+1)%P.length],da=s*(a[ax]-v),db=s*(b[ax]-v);if(da>=0)q.push(a);if(da>=0!==db>=0){const t=da/(da-db);q.push([a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t])}}P=q;if(P.length<3)return null}return P}
  const cream=[[],[],[]],dark=[],bd=120,parts_=[[X0+bd,bd,0,YE-bd],[0,FACE+18+bd,far-bd,YE-bd]]
  const tile=(P,l)=>{const m=[P.reduce((s,p)=>s+p[0],0)/P.length,P.reduce((s,p)=>s+p[1],0)/P.length],p=[],i=[],n=P.length;for(const [d,z] of [[g+1.2,0],[g,-1.4],[g,-6]])for(const v of P){const u=[m[0]-v[0],m[1]-v[1]],L=Math.hypot(...u)||1;p.push(v[0]+u[0]/L*d*1.1,v[1]+u[1]/L*d*1.1,z)}for(let k=2;k<n;k++)i.push(0,k-1,k);for(let j=0;j<2;j++)for(let k=0;k<n;k++){const a=j*n+k,b=j*n+(k+1)%n;i.push(a,a+n,b,b,a+n,b+n)}l.push(facet({p,i}))}
  for(const rc of parts_)for(let u=Math.floor(rc[0]/A)-1;u*A<rc[2]+A;u++)for(let v=Math.floor(rc[1]/A)-1;v*A<rc[3]+A;v++){const x=u*A,y=v*A,o8=[[c,0],[A-c,0],[A,c],[A,A-c],[A-c,A],[c,A],[0,A-c],[0,c]].map(p=>[x+p[0],y+p[1]]),P=cut(o8,rc);if(P)tile(P,cream[Math.floor(rnd()*3)]);const D4=cut([[x-c,y],[x,y-c],[x+c,y],[x,y+c]],rc);if(D4)tile(D4,dark)}
  const strip=(x0,y0,x1,y1)=>{const ax=x1-x0>y1-y0,n=Math.max(1,Math.round((ax?x1-x0:y1-y0)/250));for(let k=0;k<n;k++){const a=k/n,b=(k+1)/n,l=ax?[x0+(x1-x0)*a,y0,x0+(x1-x0)*b,y1]:[x0,y0+(y1-y0)*a,x1,y0+(y1-y0)*b];tile([[l[0],l[1]],[l[2],l[1]],[l[2],l[3]],[l[0],l[3]]],dark)}}
  strip(X0,0,0,bd);strip(X0,YE-bd,far,YE);strip(X0,bd,X0+bd,YE-bd);strip(0,FACE+18,far,FACE+18+bd);strip(far-bd,FACE+18+bd,far,YE-bd)
  const f={hide:G_.floor,cast:false,mat:'tile'};['#e6dcc8','#ded3bd','#ebe3d2'].forEach((k,j)=>put(merge(cream[j]),{color:k,rough:.36,...f}));put(merge(dark),{color:'#4d5b61',rough:.36,...f});put(merge([box([X0,WB,-14],[0,YE,-2.4]),box([0,FACE,-14],[far,YE,-2.4])]),{color:'#a59a86',hide:G_.floor,cast:false,mat:'concrete'})}
 // ================= a lamp over the landing =================
 Q.piece({at:[X6+520,W/2,TOP+1960],cast:false,hide:G_.back},to=>{to(M.brass,tube([[0,0,230],[0,0,700]],3.4,8),Q.lathe(0,0,[[0,232],[34,228],[40,206],[40,196],[0,196]],24));to({color:'#ffe9c4',mat:'glass',emit:.62,cast:false},Q.lathe(0,0,[[0,-62],[50,-52],[92,-12],[108,44],[98,110],[66,164],[38,198],[0,198]],36))})
 },1.7)
 // ================= light: low sun through the front door and over the steps, lamps at the back =================
 scene.centre=[X6*.4,W*.6,520];scene.radius=2150;scene.sky='#e4e2d8';scene.sun=P3.norm([-.68,.56,.80]);scene.sunlight=[1.12,1.0,.84];scene.skylight=[.42,.45,.48];scene.floorlight=[.285,.255,.22]
 scene.lamps.push({p:[X6+520,W/2,TOP+1950],color:'#ffd9a0',power:.9,reach:2600},{p:[X6+620,120,TOP+1800],color:'#ffd9a0',power:.5,reach:1700},{p:[far-190,1960,1150],color:'#ffd9a0',power:.7,reach:1700})
 Q.sunbeam({u:0,z:1750,w:1250,h:1700,far:2300,k:.5,at:[X6*.42,W*.5]})
 for(const k of Object.keys(G_))out[k]=scene.objects.filter(o=>o.hide===G_[k])
 return {...out,hide:(k,on=true)=>{off[k]=on},views:{Hall:{az:162,el:20,dist:4900,at:[240,570,700]},Side:{az:97,el:9,dist:3600,at:[620,420,620]},'From the foot':{az:176,el:13,dist:2600,at:[250,420,520]},'Down the stairs':{az:20,el:33,dist:3300,at:[560,420,620]},'From above':{az:180,el:80,dist:5200,at:[300,700,300]}}}
}
return {build}
})()
if(typeof module!=='undefined'&&module)module.exports=STAIRHALL
