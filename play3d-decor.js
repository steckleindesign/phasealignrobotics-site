'use strict'
// Rooms, furniture and small things for the 3D pages, modelled in detail. Loaded after play3d.js, before the page's own script. mm, z up.
// Every piece is a function that puts itself into the scene:  DECOR.sofa({at:[x,y,z],turn:degrees,w:1900,fabric:'#8a9a8b'})
//   at: the middle of the piece on the floor (wall pieces: the middle, on the wall's surface). Pieces face -y; turn rotates them about z.
//   every option object may also carry put() options for all of its parts: hide, cast, visible, ...
//   returned: the list of objects put into the scene (each has .model, .visible, .paint)
// Nothing in here is an obstacle by itself. The page's own plan of the room decides where the robot can go: place pieces where that plan has them.
const DECOR=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,normals,merge,moved,facet,put,sub,add,mulS,norm,cross,len}=P3
const turnY=a=>{const c=Math.cos(a*D),s=Math.sin(a*D);return [c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]}
const randoms=s=>()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const hex=c=>'#'+c.map(v=>Math.round(clamp(v,0,1)*255).toString(16).padStart(2,'0')).join('')
/** A colour made lighter (k>0) or darker (k<0). */
const shade=(c,k)=>hex(rgb(c).map(v=>k>0?v+(1-v)*k:v*(1+k)))
const blend=(a,b,t)=>{const p=rgb(a),q=rgb(b);return hex(p.map((v,k)=>v+(q[k]-v)*t))}

// ---- materials: colour and surface together. Wood wants a grain whose smallest number is the direction the wood runs in.
const X=[.002,.04,.04],Y=[.04,.002,.04],Z=[.04,.04,.002]
const wood=(color,dir=X,mat='oak')=>({color,mat,grain:dir})
const M={
 white:{color:'#f4f1ea',mat:'gloss',rough:.45},trim:{color:'#f3efe6',mat:'gloss',rough:.42},black:{color:'#24272a',mat:'plastic'},steel:{color:'#b9bdbf',mat:'steel'},chrome:{color:'#d5d8da',mat:'chrome'},brass:{color:'#c9a259',mat:'brass'},
 iron:{color:'#2f3336',mat:'iron'},porcelain:{color:'#f6f5f1',mat:'porcelain'},glass:{color:'#d8e6e6',mat:'glass'},paper:{color:'#f3eee2',mat:'paper'},leaf:{color:'#4b7a45',mat:'leaf'},soil:{color:'#4a3426',mat:'soil'},
}
// ---- the collector: shapes of the same material become one object
function piece(o,build){
 const {at:p=[0,0,0],turn=0,tip=0,roll=0,scale=1}=o,pass={};for(const k of ['hide','cast','visible','glow','tint'])if(o[k]!==undefined)pass[k]=o[k]
 let m=mul(move(...p),turnZ(turn));if(tip)m=mul(m,turnX(tip));if(roll)m=mul(m,turnY(roll))
 const bins=new Map(),out=[],to=(mat,...shapes)=>{const key=JSON.stringify(mat);if(!bins.has(key))bins.set(key,[mat,[]]);for(const s of shapes.flat())if(s)bins.get(key)[1].push(s)}
 build(to);for(const [mat,list] of bins.values()){let g=merge(list);if(scale!==1)g={...g,p:g.p.map(v=>v*scale)};out.push(put(g,{...mat,model:m,...pass}))}
 return out
}
// ---- more shapes
/** A turned shape about the z axis through (x,y). profile: [[radius,z],...] from the bottom up (inside back down for a vessel). Corners sharper than 40 degrees stay sharp. */
function lathe(x,y,profile,seg=28){
 const P=[],N=[],I=[],d=[];for(let k=0;k<profile.length-1;k++){const a=profile[k],b=profile[k+1],l=Math.hypot(b[0]-a[0],b[1]-a[1])||1;d.push([(b[1]-a[1])/l,-(b[0]-a[0])/l])}
 for(let k=0;k<d.length;k++){
  const soft=(a,b)=>a&&b&&a[0]*b[0]+a[1]*b[1]>.76?norm([a[0]+b[0],a[1]+b[1],0]):b,n0=soft(d[k-1],d[k]),n1=soft(d[k+1],d[k]),o=P.length/3
  for(const [q,n] of [[profile[k],n0],[profile[k+1],n1]])for(let j=0;j<=seg;j++){const a=j/seg*2*Math.PI,c=Math.cos(a),s=Math.sin(a);P.push(x+q[0]*c,y+q[0]*s,q[1]);N.push(n[0]*c,n[0]*s,n[1])}
  for(let j=0;j<seg;j++){const a=o+j,b=a+seg+1;I.push(a,a+1,b+1,a,b+1,b)}
 }
 return {p:P,n:N,i:I}
}
/** A sheet from a function: f(u,v) -> [x,y,z], u and v from 0 to 1. */
function sheet(nu,nv,f){
 const p=[],i=[];for(let b=0;b<=nv;b++)for(let a=0;a<=nu;a++)p.push(...f(a/nu,b/nv))
 for(let b=0;b<nv;b++)for(let a=0;a<nu;a++){const k=b*(nu+1)+a,q=k+nu+1;i.push(k,k+1,q+1,k,q+1,q)}
 return {p,i,n:normals(p,i)}
}
/** A stuffed block: rounded edges, sides that swell by bulge, and small folds towards the seams. */
function puff(lo,hi,r,bulge=10,seed=1,fold=2,n=9){
 const c=[0,1,2].map(k=>(lo[k]+hi[k])/2),h=[0,1,2].map(k=>(hi[k]-lo[k])/2);r=Math.min(r,h[0],h[1],h[2]);const P=[],I=[],q0=randoms(seed),ph=[q0()*9,q0()*9,q0()*9]
 const axis=k=>{const a=[],e=h[k]-r;for(let j=3;j>0;j--)a.push(-e-r*Math.tan(j/3*Math.PI/4));for(let j=0;j<=n;j++)a.push(-e+2*e*j/n);for(let j=1;j<=3;j++)a.push(e+r*Math.tan(j/3*Math.PI/4));return a}
 for(let f=0;f<6;f++){const k=f>>1,s=f&1?1:-1,u=(k+1)%3,v=(k+2)%3,au=axis(u),av=axis(v),base=P.length/3,w=av.length
  for(const a of au)for(const b of av){const q=[0,0,0];q[k]=s*h[k];q[u]=a;q[v]=b;const e=q.map((x,j)=>clamp(x,-(h[j]-r),h[j]-r)),d=norm(sub(q,e)),U=a/h[u],V=b/h[v],m=Math.max(0,1-U*U)*Math.max(0,1-V*V)
   const edge=(1-m)*m*4,w_=fold*edge*Math.sin(a*.045+ph[k]+Math.sin(b*.02)*2)*Math.sin(b*.05+ph[u]);const g=bulge*Math.pow(m,.7)+w_;for(let j=0;j<3;j++)P.push(c[j]+e[j]+d[j]*r+(j===k?s*g:0))}
  for(let a=0;a<au.length-1;a++)for(let b=0;b<w-1;b++){const i0=base+a*w+b,i1=i0+w;s>0?I.push(i0,i1,i1+1,i0,i1+1,i0+1):I.push(i0,i1+1,i1,i0,i0+1,i1+1)}}
 return {p:P,i:I,n:normals(P,I,true)}
}
/** The cord sewn round a block's edge, at height z (a rounded rectangle). */
const piping=(x0,y0,x1,y1,z,r=30,t=3.2)=>{const a=[];for(const [cx,cy,s] of [[x1-r,y0+r,-90],[x1-r,y1-r,0],[x0+r,y1-r,90],[x0+r,y0+r,180]])for(let j=0;j<=5;j++){const w=(s+j*18)*D;a.push([cx+r*Math.cos(w),cy+r*Math.sin(w),z])}return tube(a,t,6,true)}
/** A pillow standing on its edge in the x-z plane, middle at the origin, or lying (flat:true). Pointed corners, creases, a cord round the edge. */
function pillow(w,h,t,o={}){
 const n=26,q=randoms(o.seed||3),a=q()*6,b=q()*6,sq=v=>v*(1-.055*(1-0)),F=(s,u,v)=>{
  const U=u*2-1,V=v*2-1,pin=.07,x=w/2*U*(1-pin*(1-V*V)*Math.abs(U)**3),y=h/2*V*(1-pin*(1-U*U)*Math.abs(V)**3),e=Math.pow(Math.max(0,1-U**4)*Math.max(0,1-V**4),.55),r=Math.hypot(U,V),an=Math.atan2(V,U)
  const cr=(1-e)*e*4*(Math.sin(an*9+a)+Math.sin(an*14+b))*t*.018,dent=o.dent?-o.dent*t*Math.exp(-(U*U*5+V*V*7)):0,k=s*(t/2*e+cr+dent*.5);return o.flat?[x,y,k]:[x,k,y]}
 const A=sheet(n,n,(u,v)=>F(o.flat?1:-1,u,v)),B=sheet(n,n,(u,v)=>F(o.flat?-1:1,1-u,v)),g=[A,B]
 if(o.cord!==false){const L=[];for(let k=0;k<n;k++)L.push(F(1,k/n,0));for(let k=0;k<n;k++)L.push(F(1,1,k/n));for(let k=0;k<n;k++)L.push(F(1,1-k/n,1));for(let k=0;k<n;k++)L.push(F(1,0,1-k/n));g.push(tube(L,2.6,5,true))}
 return merge(g)
}
/** A moulding: profile [[out,up],...] drawn along the line a->b; out points to the left of a->b. */
function mould(profile,a,b){
 const d=norm(sub(b,a)),o=[-d[1],d[0],0],P=[],I=[],n=profile.length;for(const e of [a,b])for(const [x,z] of profile)P.push(e[0]+o[0]*x,e[1]+o[1]*x,e[2]+z)
 for(let k=0;k<n-1;k++)I.push(k,k+n,k+1,k+1,k+n,k+n+1);for(let k=1;k<n-1;k++){I.push(0,k,k+1);I.push(n,n+k+1,n+k)}
 return {p:P,i:I}
}
/** A flat plate from a convex outline [[x,y],...] between heights z0 and z1. */
function plate(pts,z0,z1){const n=pts.length,p=[],i=[];for(const z of [z0,z1])for(const [x,y] of pts)p.push(x,y,z);for(let k=1;k<n-1;k++)i.push(0,k+1,k,n,n+k,n+k+1);for(let k=0;k<n;k++){const j=(k+1)%n;i.push(k,j,n+j,k,n+j,n+k)}return {p,i}}
const disc=(x,y,z,r,seg=24)=>{const p=[x,y,z],n=[0,0,1],i=[];for(let k=0;k<seg;k++){const a=k/seg*2*Math.PI;p.push(x+r*Math.cos(a),y+r*Math.sin(a),z);n.push(0,0,1);i.push(0,1+k,1+(k+1)%seg)}return {p,n,i}}
/** A leg that gets thinner downwards. */
const taper=(x,y,z0,z1,r0,r1,dx=0,dy=0,seg=14)=>{const P=[],N=[],I=[];for(const [z,r,k] of [[z0,r0,1],[z1,r1,0]])for(let j=0;j<=seg;j++){const a=j/seg*2*Math.PI;P.push(x+dx*k+r*Math.cos(a),y+dy*k+r*Math.sin(a),z);N.push(Math.cos(a),Math.sin(a),0)}for(let j=0;j<seg;j++)I.push(j,j+1,seg+2+j,j,seg+2+j,seg+1+j);return merge([{p:P,n:N,i:I},disc(x,y,z1,r1,seg),disc(x+dx,y+dy,z0,r0,seg)])}

// ---- the shell of a room
/** Wooden boards with small gaps, five tones, on the area x0,y0..x1,y1 with the top at z (0). dir 'x' or 'y'; pattern 'planks' or 'herringbone'. */
function planks(o){
 const {x0,y0,x1,y1,z=0,w=120,l=1300,color='#b98a5c',dir='x',seed=5,vary=.10,pattern='planks',gap=1.6}=o,q=randoms(seed),T=[-1,-.45,0,.4,.85].map(k=>shade(color,k*vary)),bins=T.map(()=>({x:[],y:[]}))
 const board=(ax,ay,bx,by,d)=>{const X0=Math.max(ax,x0),Y0=Math.max(ay,y0),X1=Math.min(bx,x1),Y1=Math.min(by,y1);if(X1-X0<3||Y1-Y0<3)return;const e=1.4,g=gap/2,p=[],zz=[z-1.4,z],b=[[X0+g,Y0+g,X1-g,Y1-g],[X0+g+e,Y0+g+e,X1-g-e,Y1-g-e]];b.forEach(([a,c,f,h],k)=>{for(const [x,y] of [[a,c],[f,c],[f,h],[a,h]])p.push(x,y,zz[k])})
  bins[Math.floor(q()*5)][d].push({p,i:[4,5,6,4,6,7,0,1,5,0,5,4,1,2,6,1,6,5,2,3,7,2,7,6,3,0,4,3,4,7]})}
 if(pattern==='herringbone'){                                // blocks l by w, straight to the room, in the zigzag of a fishbone floor
  const m=Math.max(2,Math.round((o.l||w*5)/w)),L=m*w,n=Math.ceil(Math.max(x1-x0,y1-y0)/w)+m+2;for(let i=-n;i<n;i++)for(let j=-n;j<n;j++){const k=((i-j)%(2*m)+2*m)%(2*m);if(k===0)board(x0+i*w,y0+j*w,x0+i*w+L,y0+j*w+w,'x');else if(k===2*m-1)board(x0+i*w,y0+j*w,x0+i*w+w,y0+(j+m)*w,'y')}
 }else if(dir==='x'){for(let y=y0,k=0;y<y1;y+=w,k++)for(let x=x0-l*((k*.37+q()*.2)%1);x<x1;){const s=l*(.62+.5*q());board(x,y,x+s,y+w,'x');x+=s}}
 else for(let x=x0,k=0;x<x1;x+=w,k++)for(let y=y0-l*((k*.37+q()*.2)%1);y<y1;){const s=l*(.62+.5*q());board(x,y,x+w,y+s,'y');y+=s}
 const out=[put(box([x0,y0,z-12],[x1,y1,z-1.3]),{color:shade(color,-.62),mat:'rawwood',grain:X,cast:false})]
 bins.forEach((b,k)=>{for(const d of ['x','y'])if(b[d].length)out.push(put(facet(merge(b[d])),{color:T[k],mat:o.mat||'floorwood',grain:d==='x'?X:Y,cast:false,...(o.hide?{hide:o.hide}:{})}))})
 return out
}
/** Tiles with soft edges and sunken grout. pattern 'square', 'offset' (half a tile shifted), 'checker' (second colour b) or 'hex'. */
function tiles(o){
 const {x0,y0,x1,y1,z=0,w=300,h=o.w||300,color='#e4ddd0',b=null,grout='#b9b1a4',gap=4,seed=4,vary=.045,pattern='square',mat='tile'}=o,q=randoms(seed),T=[-1,-.4,.2,.8].map(k=>shade(color,k*vary)),A=T.map(()=>[]),B=[],e=2
 const cell=(X0,Y0,X1,Y1,list)=>{X0=Math.max(X0,x0);Y0=Math.max(Y0,y0);X1=Math.min(X1,x1);Y1=Math.min(Y1,y1);if(X1-X0<4||Y1-Y0<4)return;const p=[];[[X0,Y0,X1,Y1,z-2],[X0+e,Y0+e,X1-e,Y1-e,z]].forEach(([a,c,f,g,k])=>{for(const [x,y] of [[a,c],[f,c],[f,g],[a,g]])p.push(x,y,k)});list.push({p,i:[4,5,6,4,6,7,0,1,5,0,5,4,1,2,6,1,6,5,2,3,7,2,7,6,3,0,4,3,4,7]})}
 if(pattern==='hex'){const r=w/2,H=r*Math.sqrt(3)/2;for(let i=0,x=x0;x<x1+r;x+=r*1.5,i++)for(let y=y0+(i%2?H:0);y<y1+H;y+=2*H){if(x<x0+r*.4||x>x1-r*.4||y<y0+H*.5||y>y1-H*.5)continue;const c=[];for(const [k,zz] of [[r-gap/2,z-2],[r-gap/2-e,z]])for(let j=0;j<6;j++)c.push(x+k*Math.cos(j*Math.PI/3),y+k*Math.sin(j*Math.PI/3),zz);const I=[6,7,8,6,8,9,6,9,10,6,10,11];for(let j=0;j<6;j++){const n=(j+1)%6;I.push(j,n,6+n,j,6+n,6+j)}(b&&q()<.12?B:A[Math.floor(q()*4)]).push({p:c,i:I})}}
 else for(let j=0,y=y0;y<y1;y+=h,j++)for(let i=0,x=x0-(pattern==='offset'&&j%2?w/2:0);x<x1;x+=w,i++)cell(x+gap/2,y+gap/2,x+w-gap/2,y+h-gap/2,pattern==='checker'&&(i+j)%2?B:A[Math.floor(q()*4)])
 const more=o.hide?{hide:o.hide}:{},out=[put(box([x0,y0,z-12],[x1,y1,z-1.6]),{color:grout,mat:'concrete',cast:false,...more})]
 A.forEach((g,k)=>g.length&&out.push(put(facet(merge(g)),{color:T[k],mat,cast:false,...more})));if(B.length)out.push(put(facet(merge(B)),{color:b||shade(color,-.4),mat,cast:false,...more}))
 return out
}
const SKIRT=[[0,0],[16,0],[16,78],[13,86],[13,92],[8,100],[0,102]],CROWN=[[0,0],[8,0],[12,10],[30,34],[52,52],[60,56],[60,70],[0,70]],CASING=[0,1]
/** A wall along the line from->to (its room side is on the left of that direction). openings: [{a,b,z0,z1}] measured along the line. It disappears when the camera is behind it.
 *  color, h, t (thickness), skirt, crown, panel: height of wainscot panelling with its own colour, paper:'stripe' for wallpaper */
function wall(o){
 const {from:[ax,ay],to:[bx,by],h=2500,t=90,color='#dcd9cc',skirt=true,crown=true,openings=[],panel=0,panelColor='#f1eee5'}=o,L=Math.hypot(bx-ax,by-ay),turn=Math.atan2(by-ay,bx-ax)/D,n=[-(by-ay)/L,(bx-ax)/L]
 const hide=o.hide===undefined?(e=>(e[0]-ax)*n[0]+(e[1]-ay)*n[1]<10):o.hide,cut=openings.slice().sort((p,q)=>p.a-q.a),solid=[];let x=0
 for(const c of cut){if(c.a>x)solid.push([x,c.a,0,h]);if(c.z0>0)solid.push([c.a,c.b,0,c.z0]);if((c.z1??h)<h)solid.push([c.a,c.b,c.z1,h]);x=Math.max(x,c.b)}if(x<L)solid.push([x,L,0,h])
 const runs=[];x=0;for(const c of cut)if(!(c.z0>0)){if(c.a-60>x)runs.push([x,c.a-60]);x=c.b+60}if(x<L)runs.push([x,L])
 return piece({at:[ax,ay,o.z||0],turn,hide,cast:o.cast||false,visible:o.visible},to=>{
  to({color,mat:'paint'},solid.map(([a,b,z0,z1])=>box([a,-t,z0],[b,0,z1])));to({color:shade(color,-.25),mat:'plaster'},box([0,-t,h],[L,0,h+3]))
  if(o.paper==='stripe')to({color:shade(color,-.06),mat:'paint'},solid.flatMap(([a,b,z0,z1])=>{const s=[];for(let u=Math.ceil(a/140)*140;u<b-70;u+=140)s.push(box([u,0,Math.max(z0,panel)],[u+70,.8,z1]));return s}))
  if(skirt)to(M.trim,runs.map(([a,b])=>mould(SKIRT,[a,0,0],[b,0,0])))
  if(crown)to(M.trim,mould(CROWN,[0,0,h-70],[L,0,h-70]))
  if(panel){const s={color:panelColor,mat:'gloss',rough:.5};to(s,solid.filter(r=>r[2]<panel).map(([a,b,z0,z1])=>box([a,0,z0],[b,6,Math.min(z1,panel)])),runs.map(([a,b])=>mould([[0,0],[18,0],[24,12],[24,22],[0,26]],[a,0,panel],[b,0,panel])))
   for(const [a,b] of runs){const k=Math.max(1,Math.round((b-a)/520)),w=(b-a)/k;for(let j=0;j<k;j++){const p=a+j*w+60,q=a+(j+1)*w-60,z0=165,z1=panel-70;to(s,box([p,6,z0],[q,13,z0+16]),box([p,6,z1-16],[q,13,z1]),box([p,6,z0],[p+16,13,z1]),box([q-16,6,z0],[q,13,z1]))}}}
 })
}
/** What is seen through a window or a door: sky, hills, trees, roofs. view 'garden', 'street', 'night'. A shallow picture w by h, facing -y, its lower left corner at the origin. */
function outside(to,w,h,view='garden',seed=2){
 const q=randoms(seed),night=view==='night',lit=night?.35:.62,s=(c,e=lit)=>({color:c,mat:'flat',rough:1,emit:e,shine:0,cast:false}),clip=(x,r)=>clamp(x,r,w-r)
 const sky=night?['#141f38','#1b2a48','#263a5c']:['#a9cfe8','#bfdcec','#d9eaee'];sky.forEach((c,k)=>to(s(c,night?.5:.8),box([0,40-k,h*(1-(k+1)/3)],[w,42-k,h*(1-k/3)])))
 const flat=(x,z,rx,rz,y)=>{const c=[];for(let k=0;k<20;k++){const a=k/20*2*Math.PI;c.push([clamp(x+rx*Math.cos(a)*(1+.06*Math.sin(a*5+x)),0,w),clamp(z+rz*Math.sin(a)*(1+.06*Math.cos(a*4+z)),0,h)])}const g=plate(c,0,1),p=[];for(let k=0;k<g.p.length;k+=3)p.push(g.p[k],y-g.p[k+2],g.p[k+1]);return {p,i:g.i}}
 if(!night)for(let k=0;k<3;k++)to(s('#f6f8f6',.85),flat(q()*w,h*(.72+.2*q()),w*(.10+.1*q()),h*.035,35))
 to(s(night?'#1a2a35':'#9dbb9a'),flat(w*.3,0,w*.75,h*.34,33),flat(w*.95,0,w*.6,h*.28,33))
 if(view==='street'||night)for(let k=0;k<3;k++){const x=w*(.02+.34*k),b=w*.27,z=h*(.30+.14*q()),c=night?'#222b36':['#d9c3a8','#c98f78','#b9c2c0'][k];to(s(c),box([clamp(x,0,w),29,0],[clamp(x+b,0,w),31,z]));to(s(night?'#161c24':'#7c5b4c'),{p:[clamp(x-12,0,w),28,z,clamp(x+b+12,0,w),28,z,clamp(x+b/2,0,w),28,z+h*.12],i:[0,1,2]});for(const a of [.2,.6])to(s(night?'#ffd98a':'#eef4f5',night?1:.7),box([clamp(x+b*a,0,w),27,z*.5],[clamp(x+b*(a+.22),0,w),28.5,z*.78]))}
 for(let k=0;k<5;k++){const x=q()*w,z=h*(.20+.22*q()),r=w*(.09+.08*q());to(s(night?'#111c1f':'#6d5138',.4),box([clamp(x-5,0,w),25,0],[clamp(x+5,0,w),26,z]));to(s(night?'#16262a':['#5f8f58','#6d9d62','#4f7d4d'][k%3],lit*.8),flat(clip(x,r*.5),z+r*.4,r,r*1.1,24-k*.5),flat(clip(x+r*.5,r*.3),z+r*.1,r*.7,r*.7,23.6-k*.5))}
 to(s(night?'#142024':'#79a566'),flat(w*.5,-h*.04,w*.8,h*.15,18))
}
/** A window with frame, bars, sill, a view, and curtains if wanted. at: middle of its lower edge on the wall. w,h of the opening. curtains: colour or null; blind: colour or null; closed 0..1 */
function windowSet(o){
 const {w=1200,h=1200,bars=[2,2],view='garden',curtains=null,closed=.25,blind=null,rod='#5a4433',sill=true,drop=null}=o
 return piece({cast:false,...o},to=>{
  const f=46;to(M.trim,roundBox([-w/2-70,-22,-60],[-w/2,0,h+70],4,1),roundBox([w/2,-22,-60],[w/2+70,0,h+70],4,1),roundBox([-w/2-84,-28,h],[w/2+84,0,h+84],4,1))
  if(sill)to(M.trim,roundBox([-w/2-96,-92,-26],[w/2+96,0,0],7,2),roundBox([-w/2-70,-18,-92],[w/2+70,0,-26],4,1))
  to(M.white,box([-w/2,-20,0],[-w/2+f,0,h]),box([w/2-f,-20,0],[w/2,0,h]),box([-w/2,-20,0],[w/2,0,f]),box([-w/2,-20,h-f],[w/2,0,h]))
  for(let k=1;k<bars[0];k++){const x=-w/2+w*k/bars[0];to(M.white,box([x-13,-17,0],[x+13,0,h]))}for(let k=1;k<bars[1];k++){const z=h*k/bars[1];to(M.white,box([-w/2,-15,z-11],[w/2,0,z+11]))}
  to(M.brass,roundBox([-9,-30,h*.5-40],[9,-16,h*.5+40],4,2))
  const g=[];outside((m,...s)=>g.push([m,s]),w-30,h-30,view,o.seed||2);for(const [m,s] of g)to(m,s.map(a=>moved(a,[1,0,0,0,0,.14,0,0,0,0,1,0,-w/2+15,-7,15,1])))
  if(curtains){const top=h+150,bot=drop??-900,L=w/2+230,part=(side)=>{const wide=230+closed*(w/2),n=84,lay=(u)=>{const x=side*(L-u*wide),k=Math.sin(u*wide/ (30-8*closed)+side)*.8+Math.sin(u*wide/19+1)*.2;return [x,k]};return sheet(n,14,(u,v)=>{const [x,k]=lay(u),z=top+(bot-top)*v,a=10+30*Math.min(1,v*1.4);return [x+Math.sin(v*5+u*9)*4*v,-138+k*a*(side>0?1:1),z+(v===1?Math.sin(u*40)*3:0)]})}
   to({color:curtains,mat:'linen'},part(-1),part(1));to({color:rod,mat:'gloss',rough:.35},tube([[-L-60,-138,top+14],[L+60,-138,top+14]],12,12),lathe(0,0,[[0,0]],3),cushion([-L-74,-138,top+14],[24,24,24],1,1,8),cushion([L+74,-138,top+14],[24,24,24],1,1,8),...[-L+30,L-30].map(x=>roundBox([x-9,-144,top-6],[x+9,0,top+26],3,1)))
   const R=[];for(const s of [-1,1])for(let k=0;k<8;k++)R.push(ring([s*(L-10-k*(230+closed*w/2-20)/7),-138,top+10],17,2.4,[1,0,0],14));to(M.brass,R)}
  if(blind){const low=h*(1-(o.lowered??.35)),S=[];for(let z=h-10;z>low;z-=27)S.push(moved(box([-w/2+20,-13,-1],[w/2-20,13,1]),mul(move(0,-34,z),turnX(24))));to({color:blind,mat:'gloss',rough:.5},S,roundBox([-w/2+10,-58,h-12],[w/2-10,-10,h+34],5,2),roundBox([-w/2+20,-46,low-14],[w/2-20,-22,low+2],4,1));to(M.paper,...[-.3,.3].map(k=>tube([[w*k,-34,h],[w*k,-34,low]],1.5,4)))}
 })
}
/** A panelled door in its casing. at: middle of the threshold on the wall. open: degrees (the leaf swings to +y side unless inward). glazed: a window in the upper half. */
function door(o){
 const {w=820,h=2030,color='#f1ede3',open=0,handle='brass',glazed=false,side=1,t=42}=o,H=handle==='black'?M.iron:handle==='steel'?M.steel:M.brass
 return piece({cast:false,...o},to=>{
  to(M.trim,...[-1,1].flatMap(s=>[roundBox(s<0?[-w/2-82,-30,0]:[w/2+4,-30,0],s<0?[-w/2-4,0,h+4]:[w/2+82,0,h+4],5,1),roundBox(s<0?[-w/2-82,-38,0]:[w/2+66,-38,0],s<0?[-w/2-66,0,h+80]:[w/2+82,0,h+80],4,1)]),roundBox([-w/2-82,-32,h+4],[w/2+82,0,h+82],5,1),roundBox([-w/2-92,-46,h+82],[w/2+92,0,h+100],4,1))
  const leaf=[],T=mul(mul(move(side*-w/2,open?18:-13,0),turnZ(side*open*(o.inward?-1:1))),move(side*w/2,0,0)),p=(m,...g)=>to(m,g.map(s=>moved(s,T))),c={color,mat:'gloss',rough:.4},W=w/2-3,d={color:shade(color,-.05),mat:'gloss',rough:.4}
  const rows=glazed?[[150,820],[980,1880]]:[[150,700],[830,1290],[1420,1880]],cols=glazed?[[-W+110,W-110]]:[[-W+100,-34],[34,W-100]]
  p(c,box([-W,0,4],[cols[0][0],t,h-3]),box([cols.at(-1)[1],0,4],[W,t,h-3]));if(cols.length>1)p(c,box([cols[0][1],0,4],[cols[1][0],t,h-3]));let z=4;for(const [a,b] of [...rows,[h-3,h]]){for(const [x0,x1] of cols)p(c,box([x0,0,z],[x1,t,Math.min(a,h-3)]));z=b}
  rows.forEach(([a,b],k)=>cols.forEach(([x0,x1])=>{if(glazed&&k===1){const g=[];outside((m,...s)=>g.push([m,s]),x1-x0,b-a,o.view||'garden',o.seed||6);for(const [m,s] of g)p(m,...s.map(q=>moved(q,[1,0,0,0,0,.14,0,0,0,0,1,0,x0,7,a,1])));p(c,box([(x0+x1)/2-9,2,a],[(x0+x1)/2+9,30,b]),box([x0,2,(a+b)/2-9],[x1,30,(a+b)/2+9]))}else{p(d,box([x0,10,a],[x1,t-10,b]));p(c,roundBox([x0+34,5,a+34],[x1-34,t-5,b-34],6,1))}
   for(const e of [[[x0,2,a],[x1,10,a+10]],[[x0,2,b-10],[x1,10,b]],[[x0,2,a],[x0+10,10,b]],[[x1-10,2,a],[x1,10,b]]])p(d,box(...e))}))
  const hx=side*(W-62);p(H,moved(lathe(0,0,[[0,-2],[26,-2],[26,5],[20,8],[9,9],[9,44],[0,44]],20),mul(move(hx,0,985),turnX(90))),tube([[hx,-42,985],[hx-side*20,-50,985],[hx-side*112,-50,985]],8.5,10),moved(lathe(0,0,[[0,-2],[17,-2],[17,4],[0,5]],16),mul(move(hx,0,905),turnX(90))));p(M.black,box([hx-2,-5.6,896],[hx+2,-5,910]))
  p(H,...[230,1000,1790].map(z=>cylinder([-side*W,-5,z-45],[-side*W,-5,z+45],7,10)))
 })
}
// ---- small things on walls
const socket=o=>piece({cast:false,...o},to=>{const n=o.gang||1;for(let k=0;k<n;k++){const x=(k-(n-1)/2)*74;to(M.white,roundBox([x-36,-9,-58],[x+36,0,58],5,2));if(o.kind==='switch')to({color:'#fbfaf6',mat:'gloss',rough:.3},moved(roundBox([-16,-6,-32],[16,3,32],2,1),mul(move(x,-10,0),turnX(5))));else for(const z of [22,-22]){to({color:'#e9e5db',mat:'plastic'},roundBox([x-17,-11,z-15],[x+17,-6,z+15],6,2));to(M.black,box([x-8,-11.5,z-4],[x-5.5,-10.5,z+6]),box([x+5.5,-11.5,z-4],[x+8,-10.5,z+5]),moved(disc(0,0,0,2.6,10),mul(move(x,-11.6,z-9),turnX(90))))}}})
/** A ribbed water radiator under a window. */
const radiator=o=>piece(o,to=>{const {w=900,h=560,color='#f1eee6'}=o,m={color,mat:'gloss',rough:.35},n=Math.round(w/62);for(let k=0;k<n;k++){const x=-w/2+(k+.5)*w/n;to(m,...[-62,-98,-134].map(y=>roundBox([x-17,y-13,110],[x+17,y+13,h],12,2)),roundBox([x-w/n/2,-150,h-70],[x+w/n/2,-46,h-34],14,2),roundBox([x-w/n/2,-150,130],[x+w/n/2,-46,166],14,2))}for(const x of [-w/2+31,w/2-31])to(m,roundBox([x-12,-145,0],[x+12,-51,120],8,1));to(M.chrome,tube([[w/2,-98,148],[w/2+48,-98,148],[w/2+48,-98,0]],9,10));to(M.white,cylinder([w/2+48,-98,148],[w/2+48,-98,225],19,16))})
/** A framed picture. art: 'abstract','leaf','hills','lines','photo','fruit'. at: middle of the picture on the wall. */
function picture(o){
 const {w=420,h=540,frame='#4a3728',mount='#f6f2e8',art='abstract',colors=['#c9785a','#e0b765','#6f8f8a','#32455a'],seed=1}=o,q=randoms(seed*77+5)
 return piece({cast:false,...o},to=>{
  const f=18,W=w/2,H=h/2,fm=frame==='brass'?M.brass:{color:frame,mat:'gloss',rough:.35},m=Math.min(w,h)*.13,IW=W-f-m,IH=H-f-m,s=(c)=>({color:c,mat:'paper'}),L=(g,y)=>{const p=[];for(let k=0;k<g.p.length;k+=3)p.push(g.p[k],-y-g.p[k+2]*.4,g.p[k+1]);return {p,i:g.i}},cl=(x,z)=>[clamp(x,-IW,IW),clamp(z,-IH,IH)]
  for(const [a,b] of [[[-W,-26,-H],[W,0,-H+f]],[[-W,-26,H-f],[W,0,H]],[[-W,-26,-H],[-W+f,0,H]],[[W-f,-26,-H],[W,0,H]]])to(fm,roundBox(a,b,4,1))
  to(s(mount),box([-W+f,-14,-H+f],[W-f,-8,H-f]));const blob=(x,z,rx,rz,n=22,wob=0)=>{const c=[];for(let k=0;k<n;k++){const a=k/n*2*Math.PI,r=1+wob*Math.sin(a*3+x);c.push(cl(x+rx*r*Math.cos(a),z+rz*r*Math.sin(a)))}return plate(c,0,1)}
  const bg=c=>to(s(c),L(plate([[-IW,-IH],[IW,-IH],[IW,IH],[-IW,IH]],0,1),14.4))
  if(art==='abstract'){bg(shade(mount,-.05));for(let k=0;k<5;k++)to(s(colors[k%colors.length]),L(blob((q()-.5)*IW*1.3,(q()-.5)*IH*1.3,IW*(.25+.4*q()),IH*(.18+.3*q()),26,.12),15+k*.5))
  }else if(art==='leaf'){bg('#eee9da');const N=7;to(s(colors[2]),L(plate([[-2,-IH*.9],[2,-IH*.9],[2,IH*.7],[-2,IH*.7]],0,1),15));for(let k=0;k<N;k++)for(const e of [-1,1]){const z=-IH*.55+k*IH*1.25/N,l=IW*(.75-.07*k),c=[];for(let j=0;j<=12;j++){const u=j/12;c.push([e*u*l,z+u*l*.55+Math.sin(u*Math.PI)*l*.16])}for(let j=11;j>0;j--){const u=j/12;c.push([e*u*l,z+u*l*.55-Math.sin(u*Math.PI)*l*.16])}to(s(k%2?colors[2]:shade(colors[2],-.2)),L(plate(e>0?c.reverse():c,0,1),15.6))}
  }else if(art==='hills'){bg('#f0dfc2');to(s('#e8a45f'),L(blob(IW*.25,IH*.42,IW*.2,IW*.2),15));[[.25,'#b9c7b4'],[-.05,'#7fa08f'],[-.4,'#4f7568']].forEach(([z,c],k)=>{const a=[];for(let j=0;j<=24;j++){const x=-IW+2*IW*j/24;a.push([x,clamp(IH*(z+.12*Math.sin(j*.45+k*2)+.05*Math.sin(j*.9+k)),-IH,IH)])}for(let j=0;j<24;j++)to(s(c),L(plate([[a[j][0],-IH],[a[j+1][0],-IH],a[j+1],a[j]],0,1),15.6+k*.5))})
  }else if(art==='lines'){bg(shade(mount,-.03));for(let k=0;k<9;k++){const z=-IH*.8+k*IH*.2;to(s(colors[k%colors.length]),L(plate([[-IW*.85,z],[IW*(.2+.6*q()),z],[IW*(.2+.6*q()),z+IH*.07],[-IW*.85,z+IH*.07]],0,1),15))}
  }else if(art==='fruit'){bg('#dfe5dc');to(s('#b98a5c'),L(plate([[-IW,-IH],[IW,-IH],[IW,-IH*.35],[-IW,-IH*.35]],0,1),15));[[-.35,-.2,'#d98a3d'],[.05,-.16,'#c4553f'],[.4,-.22,'#d9b44a'],[-.1,.1,'#7f9a4b']].forEach(([x,z,c],k)=>to(s(c),L(blob(IW*x,IH*z,IW*.26,IW*.27),15.6+k*.4)))
  }else{bg('#cfe0e6');to(s('#8fae86'),L(plate([[-IW,-IH],[IW,-IH],[IW,-IH*.1],[-IW,-IH*.1]],0,1),15));for(const [x,r,c] of [[-.3,.2,'#c4785a'],[.25,.17,'#46566b']])to(s(c),L(blob(IW*x,-IH*.35,IW*r*1.4,IH*.38),15.6)),to(s('#d6a07c'),L(blob(IW*x,IH*.18,IW*r,IW*r),16.2))}
  to({color:'#ffffff',mat:'glass',visible:true},[]) // the glass itself is left out: it would hide the picture
 })
}
const clock=o=>piece({cast:false,...o},to=>{const r=o.r||150,f=o.color||'#2f3336',T=turnX(90);to({color:f,mat:'gloss',rough:.35},moved(lathe(0,0,[[r-6,0],[r,4],[r+12,14],[r+14,24],[r+6,32],[r-4,30],[r-6,16]],40),T));to(M.paper,moved(disc(0,0,14,r-4,40),T));const h=o.time||[10,9],m=(a,l,w,z)=>moved(roundBox([-w,-l*.16,0],[w,l,2.4],1,1),mul(mul(T,move(0,0,z)),turnZ(-a)));to(M.black,...[...Array(12)].map((_,k)=>moved(box([-(k%3?2:4),r-(k%3?22:32),0],[k%3?2:4,r-12,2]),mul(mul(T,move(0,0,14)),turnZ(-30*k)))),m((h[0]%12+h[1]/60)*30,r*.5,5,17),m(h[1]*6,r*.76,3.4,20));to({color:'#c4553f',mat:'plastic'},moved(cylinder([0,0,20],[0,0,27],7,14),T))})
/** A mirror. */
const mirror=o=>piece({cast:false,...o},to=>{const {w=500,h=700,round=false,frame='#c9a259'}=o,T=turnX(90),fm=frame==='#c9a259'?M.brass:{color:frame,mat:'gloss'};if(round){to(fm,moved(ring([0,0,10],w/2,11,[0,0,1],44),T));to({color:'#c9d6d8',mat:'chrome',rough:.09},moved(disc(0,0,10,w/2,44),T))}else{to(fm,...[[[-w/2-16,-24,-h/2-16],[w/2+16,0,-h/2]],[[-w/2-16,-24,h/2],[w/2+16,0,h/2+16]],[[-w/2-16,-24,-h/2],[-w/2,0,h/2]],[[w/2,-24,-h/2],[w/2+16,0,h/2]]].map(b=>roundBox(...b,5,2)));to({color:'#c9d6d8',mat:'chrome',rough:.09},box([-w/2,-10,-h/2],[w/2,-4,h/2]))}})

// ---- soft floor things
/** A rug x0,y0..x1,y1 (thickness t up to z). style 'border','stripes','persian','diamonds','plain','round','shag'; colours c: [ground, second, third, fourth]; fringe on the short ends. */
function rug(o){
 const {x0,y0,x1,y1,z=0,t=6,style='border',c=['#d9cdb6','#7f9a92','#b0563c','#33475c'],fringe=true,seed=3}=o,T=z+t,mat=o.mat||'carpet',m=k=>({color:c[k%c.length],mat,cast:false}),long=x1-x0>y1-y0,q=randoms(seed)
 return piece({cast:false},to=>{
  if(style==='round'){const x=(x0+x1)/2,y=(y0+y1)/2,R=Math.min(x1-x0,y1-y0)/2;to(m(0),lathe(x,y,[[R,z],[R,T-2],[R-3,T],[0,T]],56));for(let r=R-26,k=0;r>30;r-=30,k++)to({color:shade(c[k%4===3?1:0],k%2?-.09:.03),mat,cast:false},ring([x,y,T-3],r,9,[0,0,1],56));return}
  const body=roundBox([x0,y0,z-2],[x1,y1,T],3,2);to(m(0),body);let h=T;const st=(k,a,b,d,e,up=.7)=>{a=Math.max(a,x0+4);b=Math.max(b,y0+4);d=Math.min(d,x1-4);e=Math.min(e,y1-4);if(d>a&&e>b)to(m(k),box([a,b,T-1],[d,e,T+up]))},frame=(k,i,w,up)=>{st(k,x0+i,y0+i,x1-i,y0+i+w,up);st(k,x0+i,y1-i-w,x1-i,y1-i,up);st(k,x0+i,y0+i,x0+i+w,y1-i,up);st(k,x1-i-w,y0+i,x1-i,y1-i,up)}
  const dia=(k,x,y,rx,ry,up)=>to(m(k),plate([[x-rx,y],[x,y-ry],[x+rx,y],[x,y+ry]],T-1,T+up)),cx=(x0+x1)/2,cy=(y0+y1)/2,W=x1-x0,H=y1-y0
  if(style==='border'){frame(1,46,16);frame(1,74,7);frame(2,96,5,.6)}
  if(style==='stripes'){const n=Math.round((long?W:H)/74);for(let k=0;k<n;k++){const a=(k+.12)/n,b=(k+(k%3?.5:.78))/n,j=1+k%3;long?st(j,x0+a*W,y0,x0+b*W,y1):st(j,x0,y0+a*H,x1,y0+b*H)}}
  if(style==='diamonds'){const g=Math.min(W,H)/5,a=Math.round(W/g),b=Math.round(H/g);frame(1,24,10);for(let i=0;i<a;i++)for(let j=0;j<b;j++){const x=x0+(i+.5)*W/a,y=y0+(j+.5)*H/b;dia(1+(i+j)%2,x,y,W/a*.40,H/b*.40,.7);dia(0,x,y,W/a*.25,H/b*.25,1.1);dia(3,x,y,W/a*.10,H/b*.10,1.5)}}
  if(style==='persian'){frame(1,18,64);frame(3,14,5,1);frame(3,82,5,1);frame(2,96,14,.9);for(const [a,b,n] of [[x0,x1,Math.round(W/92)],[y0,y1,Math.round(H/92)]])for(let k=0;k<n;k++){const u=a+(k+.5)*(b-a)/n;for(const e of [0,1])if(a===x0&&b===x1){dia(k%2?2:0,u,e?y1-50:y0+50,24,20,1.2);dia(3,u,e?y1-50:y0+50,9,8,1.6)}else{dia(k%2?2:0,e?x1-50:x0+50,u,20,24,1.2);dia(3,e?x1-50:x0+50,u,8,9,1.6)}}
   const R=Math.min(W,H)*.30;dia(1,cx,cy,W*.30,H*.32,.8);dia(2,cx,cy,W*.235,H*.25,1.1);dia(0,cx,cy,W*.15,H*.16,1.4);dia(3,cx,cy,W*.07,H*.075,1.7);for(const [a,b] of [[-1,-1],[1,-1],[1,1],[-1,1]]){const x=cx+a*(W/2-150),y=cy+b*(H/2-150);if(Math.abs(x-cx)>R*.5){dia(1,x,y,58,58,.9);dia(3,x,y,30,30,1.2);dia(0,x,y,12,12,1.5)}}for(let k=0;k<46;k++){const x=cx+(q()-.5)*(W-320),y=cy+(q()-.5)*(H-320);if(Math.abs(x-cx)/(W*.31)+Math.abs(y-cy)/(H*.33)>1.1)dia(1+Math.floor(q()*3),x,y,11,11,.8)}}
  if(style==='shag'){const P=[],I=[],n=Math.min(9000,W*H/260);for(let k=0;k<n;k++){const x=x0+6+q()*(W-12),y=y0+6+q()*(H-12),a=q()*7,l=9+q()*9,dx=Math.cos(a)*l*.6,dy=Math.sin(a)*l*.6,s=P.length/3;P.push(x-dy*.25,y+dx*.25,T-3,x+dy*.25,y-dx*.25,T-3,x+dx,y+dy,T+l*.7);I.push(s,s+1,s+2)}to({color:shade(c[0],.12),mat:'wool',cast:false},{p:P,i:I})}
  if(fringe&&style!=='shag'){const F=[],s=long?H:W;for(let k=0;k<s/11;k++)for(const e of [0,1]){const u=(k+.5)*11+(q()-.5)*4,b=(q()-.5)*16,l=26+q()*12;const p=long?[[e?x1-2:x0+2,y0+u,z+2.5],[e?x1+l:x0-l,y0+u+b,z+1]]:[[x0+u,e?y1-2:y0+2,z+2.5],[x0+u+b,e?y1+l:y0-l,z+1]];F.push(tube(p,1.7,4))}to({color:shade(c[0],.18),mat:'cotton',cast:false},F)}
 })
}
/** A throw blanket laid over an arm or a back: path [[y,z],...] is the surface it follows, x0..x1 its width. */
const throwOver=o=>piece(o,to=>{const {path,x0,x1,color='#c9785a',stripes=null,seed=1}=o,L=[0];for(let k=1;k<path.length;k++)L.push(L[k-1]+Math.hypot(path[k][0]-path[k-1][0],path[k][1]-path[k-1][1]));const all=L.at(-1),on=s=>{let k=1;while(k<L.length-1&&L[k]<s)k++;const t=(s-L[k-1])/(L[k]-L[k-1]||1);return [path[k-1][0]+(path[k][0]-path[k-1][0])*t,path[k-1][1]+(path[k][1]-path[k-1][1])*t]}
 const f=(u,v,e=0)=>{const s=v*all,a=on(Math.max(0,s-22)),b=on(Math.min(all,s+22)),p=[(a[0]+b[0])/2,(a[1]+b[1])/2],d=norm([b[0]-a[0],b[1]-a[1],0]),w=6+e+4*Math.sin(u*17+v*5+seed)+3*Math.sin(u*31-v*9)+(v<.12||v>.88?6*Math.sin(u*24+seed):0);return [x0+(x1-x0)*(u+.012*Math.sin(v*9+seed)),p[0]-d[1]*w,p[1]+d[0]*w]}
 to({color,mat:'knit'},sheet(40,40,(u,v)=>f(u,v)));if(stripes)for(const v of [.06,.1,.9,.94])to({color:stripes,mat:'knit'},sheet(40,2,(u,k)=>f(u,v+k*.02,1.2)));const F=[];for(let k=0;k<=34;k++)for(const v of [0,1]){const p=f(k/34,v),q=f(k/34,v?.985:.015),d=norm(sub(p,q));F.push(tube([p,add(p,add(mulS(d,30),[Math.sin(k*3)*5,0,0]))],1.8,4))}to({color:shade(color,.15),mat:'cotton'},F)})

// ---- seats
/** A sofa: plinth on turned legs, separate seat and back cushions with sewn edges, rolled-soft arms, throw pillows. w outside width, d depth, seat height, back height. pillows: colours. */
function sofa(o={}){
 const {w=1900,d=880,seat=430,back=820,arm=600,armW=150,fabric='#8b9a90',legs='#4a3426',n=w>1650?3:2,pillows=['#c9785a','#e6d9bf']}=o,mat=o.mat||'linen'
 return piece(o,to=>{
  const f={color:fabric,mat},x0=-w/2,x1=w/2,y0=-d/2,y1=d/2,in0=x0+armW,in1=x1-armW,cw=(in1-in0)/n,dark={color:shade(fabric,-.14),mat}
  to(f,puff([x0+8,y0+34,118],[x1-8,y1,seat-128],16,2,1,.5),puff([x0+20,y1-170,seat-140],[x1-20,y1,back-20],52,6,2,1.5))
  for(const [a,b,s] of [[x0,in0,3],[in1,x1,4]]){to(f,puff([a,y0+14,112],[b,y1-10,arm],Math.min(56,armW*.42),6,s,1.4));const R=Math.min(56,armW*.42),on=(x,z)=>{const ex=Math.max(0,R-Math.min(x-a,b-x)),ez=Math.max(0,R-(arm-z)),e=Math.min(R*.98,Math.hypot(ex,ez));return [x,y0+13+R-Math.sqrt(R*R-e*e),z]};to(dark,tube([on(a+16,150),on(a+16,arm-60),on(a+20,arm-36),on(a+36,arm-19),on((a+b)/2,arm-15),on(b-36,arm-19),on(b-20,arm-36),on(b-16,arm-60),on(b-16,150)],3,6))}
  for(let k=0;k<n;k++){const a=in0+k*cw+3,b=a+cw-6;to(f,puff([a,y0,seat-132],[b,y1-190,seat],34,13,10+k,2.4));to(dark,piping(a+7,y0+7,b-7,y1-198,seat-13,34),piping(a+7,y0+7,b-7,y1-198,seat-119,34))
   const T=mul(move((a+b)/2,y1-176,seat+4),turnX(-11));to(f,moved(puff([-cw/2+4,-88,0],[cw/2-4,62,back-seat+46],46,20,20+k,3.4),T));const c=[];for(const p of [[-1,0],[1,0],[1,1],[-1,1]])c.push(p);to(dark,moved(piping(-cw/2+13,9,cw/2-13,back-seat+38,0,42),mul(mul(T,move(0,-76,0)),turnX(90))))}
  to(wood(legs,Z,'walnut'),...[[x0+80,y0+80],[x1-80,y0+80],[x0+80,y1-70],[x1-80,y1-70]].map(([x,y])=>taper(x,y,0,122,13,25,Math.sign(x)*14,Math.sign(y)*14)))
  pillows.forEach((c,k)=>{if(!c)return;const s=k%2?1:-1,x=s*(in1-150-Math.floor(k/2)*300),T=mul(mul(mul(move(x,y1-330,seat+205),turnZ(s*-16)),turnX(-20)),turnY(s*(k>1?-4:9)));to({color:c,mat:k%2?'knit':'linen'},moved(pillow(430,430,170,{seed:k+3}),T))})
 })
}
const armchair=o=>sofa({w:860,d:860,n:1,armW:140,pillows:['#d9b65a'],...o})
/** A dining chair, seat 450 high, bent back with spindles. */
function chair(o={}){const {color='#9a6a40',seat=450,h=860,pad=null,mat='oak',style='spindle'}=o,W=wood(color,Z,mat),S=wood(color,Y,mat);return piece(o,to=>{
 to(S,sheet(16,16,(u,v)=>{const x=(u-.5)*2,y=(v-.5)*2,r=1-.06*y;return [x*215*r*(1-.10*y*y*Math.abs(x)**3),y*208*(1-.10*x*x*Math.abs(y)**3),seat-9*Math.max(0,1-x*x*1.3)*Math.max(0,1-y*y*1.3)]}),puff([-212,-206,seat-32],[212,206,seat-2],14,0,1,0,2))
 to(W,...[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>taper(a*165,b*158,0,seat-28,13,20,a*34,b*(b>0?46:22))));to(wood(color,X,mat),tube([[-186,-150,170],[186,-150,170]],9,8),tube([[-190,172,150],[190,172,150]],9,8));to(wood(color,Y,mat),tube([[-187,-160,215],[-190,186,205]],9,8),tube([[187,-160,215],[190,186,205]],9,8))
 const top=(u)=>[-205+410*u,196+34*Math.sin(u*Math.PI)+66,h-14*(1-Math.sin(u*Math.PI))];const rail=[...Array(13)].map((_,k)=>top(k/12));to(wood(color,X,mat),tube(rail,17,10),tube(rail.map(([x,y,z])=>[x*.985,y-2,z-26]),14,10));to(W,...[0,1/6,2/6,.5,4/6,5/6,1].map((u,k)=>tube([[(-1+2*u)*168,176+10*Math.sin(u*Math.PI),seat-8],[(-1+2*u)*186,214+22*Math.sin(u*Math.PI),(seat+h)/2],top(u)],k===0||k===6?13:8,8)))
 if(pad)to({color:pad,mat:'linen'},moved(pillow(385,370,56,{flat:true,seed:4}),move(0,-8,seat+18)))
})}
const stool=o=>{const {h=450,r=165,color='#b98a5c'}=o;return piece(o,to=>{to(wood(color,X),lathe(0,0,[[0,h-34],[r-14,h-34],[r,h-26],[r,h-8],[r-9,h],[r*.6,h-3],[0,h-7]],36));to(wood(color,Z),...[45,135,225,315].map(a=>taper(Math.cos(a*D)*r*.62,Math.sin(a*D)*r*.62,0,h-32,12,18,Math.cos(a*D)*r*.3,Math.sin(a*D)*r*.3)));to(wood(shade(color,-.08),X),ring([0,0,h*.32],r*.84,8,[0,0,1],28))})}

// ---- tables and cabinets
/** A table. w,d,h; legs 'taper','square','hairpin'; shelf: a lower shelf; drawer. The top's surface is at h exactly. */
function table(o={}){const {w=1100,d=600,h=430,color='#a8774a',legs='taper',top=28,shelf=false,drawer=0,mat='oak',inset=70,lr=22}=o,A=w>=d?X:Y;return piece(o,to=>{
 to(wood(color,A,mat),roundBox([-w/2,-d/2,h-top],[w/2,d/2,h],7,2));const ap=legs==='hairpin'?0:Math.min(74,h*.14),s=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>[a*(w/2-inset),b*(d/2-inset),a,b]),low=shade(color,-.07)
 if(ap)to(wood(low,X,mat),...[-1,1].map(e=>roundBox([-w/2+inset,e*(d/2-inset)-10,h-top-ap],[w/2-inset,e*(d/2-inset)+10,h-top],3,1)));if(ap)to(wood(low,Y,mat),...[-1,1].map(e=>roundBox([e*(w/2-inset)-10,-d/2+inset,h-top-ap],[e*(w/2-inset)+10,d/2-inset,h-top],3,1)))
 if(legs==='hairpin')to(M.iron,...s.flatMap(([x,y,a,b])=>[tube([[x-a*50,y,h-top],[x+a*14,y+b*14,6],[x,y-b*50,h-top]],5.5,8),roundBox([x-46,y-46,h-top-5],[x+46,y+46,h-top],2,1)]));else to(wood(low,Z,mat),...s.map(([x,y,a,b])=>legs==='square'?roundBox([x-lr,y-lr,0],[x+lr,y+lr,h-top],5,2):taper(x,y,0,h-top,lr*.6,lr,a*(o.splay??16),b*(o.splay??16))))
 if(shelf){const z=h*.3,n=Math.round((d-2*inset)/46);for(let k=0;k<n;k++){const y=-d/2+inset+(k+.5)*(d-2*inset)/n;to(wood(color,X,mat),roundBox([-w/2+inset,y-17,z],[w/2-inset,y+17,z+14],4,1))}}
 for(let k=0;k<drawer;k++){const a=-w/2+inset+20+k*(w-2*inset-20)/drawer,b=a+(w-2*inset-20)/drawer-20;to(wood(color,X,mat),roundBox([a,-d/2+inset-14,h-top-ap+8],[b,-d/2+inset+4,h-top-6],3,1));to(M.brass,moved(lathe(0,0,[[0,0],[6,0],[6,14],[13,18],[13,24],[8,28],[0,29]],16),mul(move((a+b)/2,-d/2+inset-14,h-top-ap/2),turnX(90))))}
})}
/** A cabinet with drawers and doors. rows: from the top, each a list of cells: 'd' drawer, 'o' open, 'c' door. */
function cabinet(o={}){const {w=1000,d=420,h=780,color='#b98552',front=null,rows=[['d','d'],['c','c']],split=null,legs=110,mat='oak',knob='brass',back=true}=o;return piece(o,to=>{
 const c=wood(color,X,mat),v=wood(color,Z,mat),t=20,z0=legs,F=front?{color:front,mat:'gloss',rough:.45}:wood(shade(color,.05),X,mat),K=knob==='black'?M.iron:knob==='wood'?wood(shade(color,-.3),X,'walnut'):M.brass
 to(c,roundBox([-w/2-10,-d/2-14,h-24],[w/2+10,d/2,h],6,2),box([-w/2,-d/2+4,z0],[w/2,d/2,z0+t]));to(v,box([-w/2,-d/2+4,z0],[-w/2+t,d/2,h-24]),box([w/2-t,-d/2+4,z0],[w/2,d/2,h-24]));if(back)to(wood(shade(color,-.25),X,mat),box([-w/2,d/2-10,z0],[w/2,d/2,h-24]))
 if(legs>40)to(wood(shade(color,-.2),Z,mat),...[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>taper(a*(w/2-60),b*(d/2-55),0,z0,12,21,a*16,b*14)));else to(M.black,box([-w/2+20,-d/2+44,0],[w/2-20,d/2,z0]))
 const H=h-24-z0-t,hs=split||rows.map(()=>1/rows.length);let z=h-24
 rows.forEach((r,k)=>{const zh=H*hs[k],a=z-zh;if(k)to(c,box([-w/2+t,-d/2+6,z-8],[w/2-t,d/2-8,z+8]));r.forEach((e,j)=>{const cw=(w-2*t)/r.length,x0=-w/2+t+j*cw+3,x1=x0+cw-6,b0=a+11,b1=z-11;if(j)to(v,box([x0-11,-d/2+6,a],[x0+5,d/2-8,z]));if(e==='o')return
   if(e==='d'){to(F,roundBox([x0,-d/2-6,b0],[x1,-d/2+12,b1],3,1));if(front)to({color:shade(front,-.05),mat:'gloss',rough:.45},roundBox([x0+20,-d/2-9,b0+16],[x1-20,-d/2-5,b1-16],2,1));for(const q of x1-x0>520?[.27,.73]:[.5])to(K,moved(lathe(0,0,[[0,0],[7,0],[6,13],[14,18],[14,25],[8,29],[0,30]],16),mul(move(x0+(x1-x0)*q,-d/2-8,(b0+b1)/2),turnX(90))))}
   else{const f=44;to(front?F:{...F,grain:Z},box([x0,-d/2-8,b0],[x0+f,-d/2+12,b1]),box([x1-f,-d/2-8,b0],[x1,-d/2+12,b1]));to(F,box([x0+f,-d/2-8,b0],[x1-f,-d/2+12,b0+f]),box([x0+f,-d/2-8,b1-f],[x1-f,-d/2+12,b1]),box([x0+f,-d/2-1,b0+f],[x1-f,-d/2+8,b1-f]));const kx=j%2?x0+f/2:x1-f/2;to(K,moved(lathe(0,0,[[0,0],[7,0],[6,13],[14,18],[14,25],[8,29],[0,30]],16),mul(move(kx,-d/2-8,b1-(b1-b0)*.28),turnX(90))))}});z=a})
})}
/** Books standing in a row from x=0 to x=w (spines to -y), some leaning, with bands on the spines. to: a collector. */
function books(to,x,y,z,w,o={}){const q=randoms(o.seed||Math.round(x*7+z)),C=o.colors||['#8c3f35','#2f4d5c','#d9c7a0','#4f6b54','#c98a4b','#5a4a68','#e8e2d3','#29333d','#a8553f','#7f98a3'],end=x+w;let lean=0;while(x<end-16){const t=15+q()*30,h=(o.h||235)*(.72+.28*q()),d=(o.d||165)*(.82+.18*q());if(x+t>end)break;if(q()<(o.gaps??.05)){x+=30+q()*60;continue}const c=C[Math.floor(q()*C.length)],T=mul(move(x,y,z),turnY(lean)),P=g=>moved(g,T);to({color:c,mat:'cloth'},P(roundBox([0,0,0],[t-1,d,h],Math.min(4,t*.2),1)));to(M.paper,P(box([2.5,4,h-1],[t-3.5,d-1,h+.4])));if(q()<.7){const b={color:q()<.5?'#e6d3a0':shade(c,.55),mat:'paper'},u=h*(.62+.2*q());to(b,P(box([1.5,-.7,u],[t-2.5,1,u+(q()<.4?26:4)])),P(box([1.5,-.7,h*.12],[t-2.5,1,h*.12+4])))}x+=t}}
const bookStack=o=>piece(o,to=>{const n=o.n||3,q=randoms(o.seed||4),C=o.colors||['#2f4d5c','#c98a4b','#e8e2d3','#8c3f35'];let z=0;for(let k=0;k<n;k++){const w=230-k*18+q()*20,d=165-k*10+q()*14,t=18+q()*20,T=mul(move(0,0,z),turnZ((q()-.5)*24));to({color:C[k%C.length],mat:'cloth'},moved(merge([roundBox([-w/2,-d/2,0],[w/2,d/2,3],1.2,1),roundBox([-w/2,-d/2,t-3],[w/2,d/2,t],1.2,1),roundBox([-w/2,d/2-4,0],[w/2,d/2,t],1.8,1)]),T));to(M.paper,moved(box([-w/2+4,-d/2+4,3],[w/2-4,d/2-3,t-3]),T));z+=t}})
/** An open shelf unit with things in it. */
function bookshelf(o={}){const {w=800,d=300,h=1800,n=5,color='#a8774a',mat='oak',fill=true,seed=2}=o,q=randoms(seed);return piece(o,to=>{
 const t=22;to(wood(color,Z,mat),roundBox([-w/2,-d/2,0],[-w/2+t,d/2,h],3,1),roundBox([w/2-t,-d/2,0],[w/2,d/2,h],3,1));to(wood(shade(color,-.22),Z,mat),box([-w/2+t,d/2-9,40],[w/2-t,d/2,h]));to(wood(color,X,mat),roundBox([-w/2-8,-d/2-8,h-6],[w/2+8,d/2,h+20],5,2),box([-w/2+t,-d/2+22,0],[w/2-t,-d/2+40,60]))
 const step=(h-70)/n;for(let k=0;k<n;k++){const z=60+k*step;to(wood(color,X,mat),roundBox([-w/2+t,-d/2+4,z],[w/2-t,d/2-8,z+t],3,1));if(!fill)continue;const s=z+t,m=k%3,W=w-2*t-20,x=-w/2+t+10,H=Math.min(235,step-t-26)
  if(m===0)books(to,x,-d/2+36,s,W*(.72+.2*q()),{seed:seed*31+k,h:H});else if(m===1){books(to,x,-d/2+36,s,W*.45,{seed:seed*17+k,h:H});to({color:['#c9785a','#6f8f8a','#e6dcc6'][k%3],mat:'ceramic'},lathe(x+W*.68,-10,[[0,s],[42,s],[58,s+34],[52,s+78],[24,s+110],[21,s+132],[27,s+140],[20,s+138],[17,s+112],[0,s+100]],28))}
  else{books(to,x+W*.42,-d/2+36,s,W*.55,{seed:seed*13+k,h:H});to(M.brass,...[0].map(()=>roundBox([x+20,-20,s],[x+140,-8,s+Math.min(170,H)],4,1)));to(M.paper,box([x+30,-22,s+10],[x+130,-19,s+Math.min(160,H-10)]));to({color:'#8fae9e',mat:'paper'},box([x+42,-23,s+24],[x+118,-21,s+Math.min(120,H-40)]))}}
})}
/** A flat television, on its stand or on the wall (wall:true). */
const tv=o=>piece(o,to=>{const {w=1100}=o,h=w*.565,z=o.wall?0:70;to(M.black,roundBox([-w/2,-14,z],[w/2,20,z+h],6,2));to({color:'#0d1114',mat:'glass',rough:.08},box([-w/2+9,-15.5,z+14],[w/2-9,-13,z+h-9]));if(!o.wall)to(M.black,...[-1,1].map(s=>tube([[s*w*.32,-100,5],[s*w*.32,0,z+14],[s*w*.32,100,5]],6,8)))})

// ---- lamps
const shadeOf=(x,y,z0,z1,r0,r1,on)=>[{color:on?'#ffe6bb':'#efe4cd',mat:'linen',emit:on?.62:.05,cast:false},[lathe(x,y,[[r0,z0],[r1,z1],[r1-4,z1],[r0-4,z0],[r0,z0]],40)]]
/** Standing lamp. on: lights up (add a light yourself: P3.scene.lamps.push({p,color,power,reach})). */
const floorLamp=o=>piece(o,to=>{const {h=1560,on=false,style='shade'}=o;if(style==='tripod')to(wood('#a8774a',Z),...[90,210,330].map(a=>taper(Math.cos(a*D)*30,Math.sin(a*D)*30,0,h-330,9,14,Math.cos(a*D)*230,Math.sin(a*D)*230)));else{to(M.iron,lathe(0,0,[[0,0],[138,0],[140,8],[130,16],[22,24],[13,40],[0,40]],36),cylinder([0,0,24],[0,0,h-150],8.5,14))}to(M.brass,lathe(0,0,[[0,h-345],[15,h-345],[17,h-325],[10,h-310],[10,h-250],[0,h-250]],18));const [m,g]=shadeOf(0,0,h-320,h,200,150,on);to(m,g);to({color:'#fff3d6',mat:'flat',emit:on?1:.1},cushion([0,0,h-190],[34,34,44],1,1,10));to(M.brass,ring([0,0,h-2],150,2.6,[0,0,1],36),ring([0,0,h-318],200,2.6,[0,0,1],36))})
const tableLamp=o=>piece(o,to=>{const {h=430,on=false,color='#6f8f8a',mat='ceramic'}=o,k=h/430;to({color,mat},lathe(0,0,[[0,0],[62,0],[66,6],[60,14],[48,22],[74,70],[78,110],[58,158],[24,186],[18,200],[0,200]].map(([r,z])=>[r*k,z*k]),34));to(M.brass,cylinder([0,0,198*k],[0,0,262*k],7,12));const [m,g]=shadeOf(0,0,240*k,h,142*k,98*k,on);to(m,g);to({color:'#fff3d6',mat:'flat',emit:on?1:.1},cushion([0,0,315*k],[24,24,32],1,1,8));to(M.brass,ring([0,0,h-1],98*k,2,[0,0,1],30),ring([0,0,241*k],142*k,2,[0,0,1],30));to(M.black,tube([[50*k,40*k,4],[120*k,90*k,3],[160*k,160*k,3]],2.4,5))})

// ---- plants
const pot=(to,r,h,color,mat='terracotta')=>{to({color,mat},lathe(0,0,[[0,0],[r*.70,0],[r*.74,4],[r*.95,h*.80],[r*1.06,h*.80],[r*1.09,h*.84],[r*1.09,h*.98],[r*1.04,h],[r*.96,h],[r*.93,h*.88],[0,h*.88]],34));to(M.soil,cushion([0,0,h*.87],[r*.92,r*.92,7],1,1,12));if(mat==='terracotta')to({color:shade(color,-.1),mat},lathe(0,0,[[0,0],[r*.98,0],[r*1.06,14],[r*1.02,14],[r*.94,5],[0,5]],34))}
/** One leaf: from p along direction d (length l), width w, drooping, folded along its middle. */
function leaf(p,d,l,w,droop=.5,fold=.25,n=7){const side=norm(cross(d,[0,0,1])),P=[],I=[];for(let j=0;j<=n;j++){const u=j/n,b=w*Math.pow(Math.sin(Math.PI*Math.pow(u,.72)),.85)*.5+.4,c=[p[0]+d[0]*l*u,p[1]+d[1]*l*u,p[2]+d[2]*l*u-droop*l*u*u];for(const e of [-1,0,1])P.push(c[0]+side[0]*b*e,c[1]+side[1]*b*e,c[2]+(e?fold*b:0)+side[2]*b*e)}for(let j=0;j<n;j++)for(const k of [0,1]){const a=j*3+k;I.push(a,a+1,a+4,a,a+4,a+3)}return {p:P,i:I,n:normals(P,I)}}
/** A pot plant. kind 'monstera','snake','fig','fern','trailing','olive','succulent','herb'; h its height above the floor or the shelf; r the pot's radius */
function plant(o={}){const {kind='monstera',h=900,r=130,color='#c08263',potMat='terracotta',seed=1}=o,q=randoms(seed*91+3),ph=o.potH||r*1.75;return piece(o,to=>{
 pot(to,r,ph,color,potMat);const G=(c)=>({color:c,mat:'leaf'}),g=['#3f6f44','#4f8350','#6a9a58'],top=ph*.88,H=h-top,L=[[],[],[]],stem=[],pick=()=>L[Math.floor(q()*3)]
 if(kind==='snake')for(let k=0;k<13;k++){const a=k*2.4,s=r*.55*Math.sqrt(k/13),l=H*(.55+.45*q()),lx=Math.cos(a)*(.05+.12*q()),ly=Math.sin(a)*(.05+.12*q()),w=r*.34,n=9,P=[],I=[],tw=q()*3;for(let j=0;j<=n;j++){const u=j/n,b=w*.5*(1-Math.pow(u,5))*(.75+.35*Math.sin(u*2.6)),an=a+tw+u*.7,c=[Math.cos(a)*s+lx*l*u*u,Math.sin(a)*s+ly*l*u*u,top+l*u];for(const e of [-1,0,1])P.push(c[0]+Math.cos(an)*b*e+(e?0:Math.sin(an)*b*.3),c[1]+Math.sin(an)*b*e-(e?0:Math.cos(an)*b*.3),c[2])}for(let j=0;j<n;j++)for(const e of [0,1]){const t=j*3+e;I.push(t,t+1,t+4,t,t+4,t+3)}pick().push({p:P,i:I,n:normals(P,I)})}
 else if(kind==='monstera')for(let k=0;k<20;k++){const a=k*2.4+q()*.4,e=.30+1.05*Math.sqrt(1-k/20),l=H*(.40+.42*q()),b=[Math.cos(a)*Math.cos(e),Math.sin(a)*Math.cos(e),Math.sin(e)],tip=[b[0]*l*.8,b[1]*l*.8,top+b[2]*l];stem.push(tube([[Math.cos(a)*14,Math.sin(a)*14,top],[b[0]*l*.35,b[1]*l*.35,top+l*.55*Math.max(.5,b[2]+.2)],tip],Math.max(2.4,H*.004),6))
  const s=H*(.13+.07*q()),tilt=-.25-.5*q(),d=norm([b[0]+.001,b[1],tilt]),sd=norm(cross(d,[0,0,1])),up=norm(cross(sd,d)),P=[],I=[],n=48,half=[]          // a heart with slits between the ribs
  for(let j=0;j<=n;j++){const u=j/n,an=(u-.5)*2*Math.PI*.93,c=Math.cos(an),rad=s*(.70+.30*c+.12*Math.exp(-((Math.abs(an)-2.5)**2)*3)),v=Math.abs(u-.5)*2,slit=v>.14&&v<.80&&j%6===0?.52:1;half.push([c*rad*slit+s*.25,Math.sin(an)*rad*.92*slit])}
  const pt=(x,y)=>[0,1,2].map(m=>tip[m]+d[m]*x+sd[m]*y+up[m]*(-.10*x*x/s+.22*Math.abs(y)-.16*y*y/s));for(let j=0;j<=6;j++)P.push(...pt(s*1.25*j/6,0));half.forEach(([x,y])=>P.push(...pt(x,y)))
  for(let j=0;j<n;j++){const m=clamp(Math.round((half[j][0]+half[j+1][0])/2/(s*1.25)*6),0,5);I.push(m,7+j,8+j);const m2=clamp(Math.round((half[j+1][0]+half[Math.min(n,j+2)][0])/2/(s*1.25)*6),0,5);if(m2!==m)I.push(m,8+j,m2)}pick().push({p:P,i:I,n:normals(P,I)})}
 else if(kind==='fig'||kind==='olive'){const small=kind==='olive',tw=[[0,0,top]];for(let j=1;j<=6;j++)tw.push([Math.sin(j*1.1)*14,Math.cos(j*.9)*12,top+H*.72*j/6]);stem.push(tube(tw,small?9:12,8));const nb=small?16:9;for(let k=0;k<nb;k++){const a=k*2.4,z=top+H*(.38+.5*k/nb),l=H*(.30-.14*k/nb),b=norm([Math.cos(a),Math.sin(a),.75]),s=[Math.sin(z*.02)*12,Math.cos(z*.02)*10,z],e=add(s,mulS(b,l));stem.push(tube([s,add(s,add(mulS(b,l*.5),[0,0,l*.08])),e],small?3.4:5,5));const m=small?18:7;for(let j=0;j<m;j++){const u=.25+.75*j/m,p=add(s,mulS(b,l*u)),an=a+j*2.4;pick().push(leaf(p,norm([Math.cos(an),Math.sin(an),.3+.4*q()]),small?H*.055:H*.21,small?H*.016:H*.12,.35,.2,small?3:6))}}}
 else if(kind==='fern')for(let k=0;k<30;k++){const a=k*2.4,e=.35+.9*q(),l=H*(.7+.5*q()),d=[Math.cos(a)*Math.cos(e),Math.sin(a)*Math.cos(e),Math.sin(e)],n=11,s=norm(cross(d,[0,0,1]));for(let j=1;j<n;j++){const u=j/n,p=[d[0]*l*u,d[1]*l*u,top+d[2]*l*u-.55*l*u*u],w=l*.17*Math.sin(Math.PI*Math.min(1,u*.9+.14));for(const t of [-1,1])pick().push(leaf(p,norm(add(mulS(s,t),mulS(d,.5))),w,w*.34,.25,.1,2))}}
 else if(kind==='trailing')for(let k=0;k<16;k++){const a=k*2.4,l=H*(.6+.9*q())+(o.trail||0)*q(),P=[];for(let j=0;j<=9;j++){const u=j/9,rr=r*(.4+.9*Math.min(1,u*2.2));P.push([Math.cos(a+u*.3)*rr,Math.sin(a+u*.3)*rr,top+60*Math.sin(Math.min(1,u*2)*Math.PI)*.8-(u>.35?(u-.35)*l*1.4:0)])}stem.push(tube(P,1.8,4));for(let j=1;j<=9;j++)for(const t of [0,1]){const an=a+j*2+t*2.6;pick().push(leaf(P[j],norm([Math.cos(an),Math.sin(an),.2]),34+22*q(),28+14*q(),.5,.12,4))}}
 else if(kind==='succulent')for(let k=0;k<34;k++){const u=k/34,a=k*2.4,e=1.35-1.15*u,l=r*(.35+.6*u);pick().push(leaf([0,0,top],[Math.cos(a)*Math.cos(e),Math.sin(a)*Math.cos(e),Math.sin(e)],l,l*.52,-.15,.5,4))}
 else for(let k=0;k<26;k++){const a=k*2.4,s=r*.75*Math.sqrt(k/26),l=H*(.6+.4*q()),b=[Math.cos(a)*s,Math.sin(a)*s,top],e=[b[0]*1.35,b[1]*1.35,top+l];stem.push(tube([b,e],1.8,4));for(let j=1;j<7;j++){const an=a+j*2.1;pick().push(leaf(add(b,mulS(sub(e,b),j/6)),norm([Math.cos(an),Math.sin(an),.35]),H*.17,H*.09,.3,.2,4))}}
 L.forEach((l,k)=>l.length&&to(G(g[k]),l));if(stem.length)to({color:kind==='fig'||kind==='olive'?'#7a5f45':'#5d8a50',mat:'leaf'},stem)
})}
/** Cut flowers in a vase. */
const flowers=o=>piece(o,to=>{const {h=380,color='#6f98a8',c=['#f3efe2','#e9b5a0','#d9785f'],n=11,seed=1}=o,q=randoms(seed*7+1),v=h*.5;to({color,mat:'ceramic'},lathe(0,0,[[0,0],[v*.24,0],[v*.40,v*.35],[v*.32,v*.75],[v*.17,v*.92],[v*.22,v],[v*.18,v],[v*.13,v*.9],[0,v*.8]],30));for(let k=0;k<n;k++){const a=k*2.4,s=Math.sqrt(k/n)*h*.36,z=h*(.95-.3*k/n+.08*q()),p=[Math.cos(a)*s,Math.sin(a)*s,z];to({color:'#5d8a50',mat:'leaf'},tube([[0,0,v*.7],[p[0]*.5,p[1]*.5,(v+z)/2],p],2,5),leaf([p[0]*.6,p[1]*.6,(v+z)*.55],norm([Math.cos(a),Math.sin(a),.4]),h*.16,h*.05,.4));const C={color:c[k%c.length],mat:'leaf',rough:.8},pt=[];for(let j=0;j<10;j++){const b=j*2.4,e=.25+.5*(j%2);pt.push(leaf(p,norm([Math.cos(b),Math.sin(b),e]),h*.075,h*.05,.1,.3,3))}to(C,pt);to({color:'#e6b84a',mat:'cloth'},cushion([p[0],p[1],p[2]+4],[h*.018,h*.018,h*.014],1,1,6))}})

// ---- small things
const mug=o=>piece(o,to=>{const {r=40,h=92,color='#e9e2d2',drink=null}=o;to({color,mat:'ceramic'},lathe(0,0,[[0,0],[r*.82,0],[r*.94,4],[r,h*.25],[r,h-3],[r-2,h],[r-5,h-3],[r-5,10],[0,8]],32),tube([[r-3,0,h*.80],[r+17,0,h*.82],[r+26,0,h*.62],[r+22,0,h*.36],[r-2,0,h*.24]],5.4,8));if(drink)to({color:drink,mat:'glass'},disc(0,0,h-16,r-5))})
const bowl=o=>piece(o,to=>{const {r=130,h=70,color='#7f9a92',fruit=true}=o;to({color,mat:'ceramic'},lathe(0,0,[[0,0],[r*.42,0],[r*.44,7],[r*.75,h*.34],[r*.97,h*.85],[r,h],[r-5,h],[r*.72,h*.44],[r*.35,14],[0,12]],40));if(fruit){const F=[['#c4452f',0,0],['#e08b2f',1,0],['#9aa94a',2,0],['#d9a63a',3,0],['#c4452f',4,0],['#e08b2f',5,1]];for(const [c,k,t] of F){const a=k*2*Math.PI/5,s=t?0:r*.47,q=r*.30,z=t?h+q*.75:h*.42+q*.7;to({color:c,mat:'leaf',rough:.4},lathe(Math.cos(a)*s,Math.sin(a)*s,[[0,z-q*.86],[q*.4,z-q*.9],[q*.85,z-q*.5],[q,z],[q*.86,z+q*.55],[q*.42,z+q*.86],[q*.12,z+q*.72],[0,z+q*.70]],20));to({color:'#5d432c',mat:'rawwood',grain:Z},tube([[Math.cos(a)*s,Math.sin(a)*s,z+q*.7],[Math.cos(a)*s+3,Math.sin(a)*s,z+q*1.1]],1.6,5))}}})
/** A woven basket. */
const basket=o=>piece(o,to=>{const {r=190,h=280,color='#c39a63',handles=true,fill=null}=o,n=Math.round(h/13);for(let k=0;k<n;k++){const z=6+k*13,s=r*(.84+.16*Math.sin(Math.min(1,k/n*1.2)*1.5));to({color:shade(color,k%2?-.08:.05),mat:'wicker'},ring([0,0,z],s,7.4,[0,0,1],40))}const V=[];for(let k=0;k<30;k++){const a=k/30*2*Math.PI,P=[];for(let j=0;j<=6;j++){const u=j/6,s=r*(.84+.16*Math.sin(Math.min(1,u*1.2)*1.5))+(j+k)%2*5-1;P.push([Math.cos(a)*s,Math.sin(a)*s,4+u*(h-8)])}V.push(tube(P,4,5))}to({color:shade(color,-.16),mat:'wicker'},V,ring([0,0,h],r,9,[0,0,1],44));to({color:shade(color,-.3),mat:'wicker'},disc(0,0,8,r*.83));if(handles)to({color:shade(color,-.12),mat:'leather'},...[1,-1].map(s=>tube([[s*r*1.0,-48,h-14],[s*r*1.10,-42,h+36],[s*r*1.10,42,h+36],[s*r*1.0,48,h-14]],8,8)));if(fill)to({color:fill,mat:'knit'},sheet(24,24,(u,v)=>{const a=u*2*Math.PI,s=v*r*.95;return [Math.cos(a)*s,Math.sin(a)*s,h-10+46*(1-v*v)+10*Math.sin(a*3+v*7)*v*(1-v)*4]}))})
const candle=o=>piece(o,to=>{const {r=36,h=80,color='#efe6d2',on=false}=o;to({color:o.glass||'#c9a27f',mat:'ceramic'},lathe(0,0,[[0,0],[r,0],[r+2,4],[r+2,h],[r-2,h],[r-2,h-16],[0,h-17]],28));to(M.black,cylinder([0,0,h-18],[0,0,h-4],1.2,6));if(on)to({color:'#ffcf70',mat:'flat',emit:1.6,cast:false},cushion([0,0,h+8],[4,4,12],1,1,8))})
const laptop=o=>piece(o,to=>{const {open=105,color='#b9bdbf'}=o,T=mul(move(0,110,9),turnX(open-180+90-90+0));to({color,mat:'metal'},roundBox([-160,-110,0],[160,110,14],6,2));to(M.black,...[...Array(4)].map((_,k)=>roundBox([-140,-10+k*24,13.4],[140,10+k*24,15],2,1)));to({color:shade(color,-.1),mat:'metal'},roundBox([-52,-98,13.4],[52,-28,14.6],3,1));const L=mul(move(0,112,12),turnX(open));to({color,mat:'metal'},moved(roundBox([-160,0,-6],[160,214,0],5,2),L));to({color:o.screen||'#7fa6bd',mat:'glass',emit:.4},moved(box([-150,9,0],[150,206,1]),L))})
const magazines=o=>piece(o,to=>{const C=o.colors||['#d9785f','#f0e8d8','#5f8fa0'];C.forEach((c,k)=>{const T=mul(move(k*9,k*6,k*6),turnZ(k*13-10));to({color:c,mat:'print',rough:.35},moved(roundBox([-105,-140,0],[105,140,5.4],1.5,1),T));to(M.paper,moved(box([-80,70,5.2],[80,110,5.9]),T),moved(box([-80,-110,5.2],[10,-96,5.9]),T));to({color:shade(c,-.3),mat:'print'},moved(box([-80,-80,5.2],[80,55,5.8]),T))})})
const tray=o=>piece(o,to=>{const {w=360,d=240,color='#6b4a31'}=o;to(wood(color,X,'walnut'),roundBox([-w/2,-d/2,0],[w/2,d/2,9],4,1),roundBox([-w/2,-d/2,0],[w/2,-d/2+10,34],4,1),roundBox([-w/2,d/2-10,0],[w/2,d/2,34],4,1),roundBox([-w/2,-d/2,0],[-w/2+10,d/2,34],4,1),roundBox([w/2-10,-d/2,0],[w/2,d/2,34],4,1))})
/** Sun through a window: soft bright panes on the floor and walls, a little less sun elsewhere. u: sideways place, z: height of the lowest pane's edge, w,h: size, far: distance of the window plane from the scene's centre. */
const sunbeam=o=>{P3.scene.panes={u:0,z:700,w:1500,h:1300,far:2200,cols:2,rows:2,k:.6,...o}}

return {M,X,Y,Z,wood,shade,blend,randoms,turnY,piece,lathe,sheet,puff,piping,pillow,mould,plate,disc,taper,leaf,outside,books,pot,shadeOf,
 planks,tiles,wall,window:windowSet,door,socket,radiator,picture,clock,mirror,rug,throwOver,sofa,armchair,chair,stool,table,cabinet,bookshelf,bookStack,tv,floorLamp,tableLamp,plant,flowers,mug,bowl,basket,candle,laptop,magazines,tray,sunbeam}
})()
