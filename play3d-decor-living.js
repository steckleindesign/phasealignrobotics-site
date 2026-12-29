'use strict'
// More pieces for the living-room pages (lift, nap, charge, find, fall, pills), in the same way as play3d-decor.js. Loaded after it. mm, z up.
// Seats here are given by the box they fill (x0..x1, y0..y1), because in these pages the plan of the room is fixed and the robot walks close by.
const DECOR_LIVING=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,merge,moved,norm,sub,add,mulS}=P3
const {M,X,Y,Z,wood,shade,blend,randoms,turnY,piece,lathe,sheet,puff,piping,pillow,plate,disc,taper,books}=DECOR
const T=(x,y,z,a=0)=>mul(move(x,y,z),turnZ(a))
/** A fishbone floor: blocks l by w (l a whole number of w), straight to the room, five tones. */
function herringbone(o){
 const {x0,y0,x1,y1,z=0,w=112,l=w*6,color='#c69a68',seed=5,vary=.09,gap=1.4}=o,m=Math.round(l/w),q=randoms(seed),tone=[-1,-.45,0,.4,.85].map(k=>shade(color,k*vary)),bins=tone.map(()=>[[],[]]),nx=Math.ceil((x1-x0)/w),ny=Math.ceil((y1-y0)/w)
 const board=(ax,ay,bx,by,d)=>{const X0=Math.max(ax,x0),Y0=Math.max(ay,y0),X1=Math.min(bx,x1),Y1=Math.min(by,y1);if(X1-X0<3||Y1-Y0<3)return;const e=1.3,g=gap/2,p=[];[[X0+g,Y0+g,X1-g,Y1-g,z-1.4],[X0+g+e,Y0+g+e,X1-g-e,Y1-g-e,z]].forEach(([a,c,f,h,k])=>{for(const [x,y] of [[a,c],[f,c],[f,h],[a,h]])p.push(x,y,k)});bins[Math.floor(q()*5)][d].push({p,i:[4,5,6,4,6,7,0,1,5,0,5,4,1,2,6,1,6,5,2,3,7,2,7,6,3,0,4,3,4,7]})}
 for(let i=-m;i<=nx;i++)for(let j=-m;j<=ny;j++){const k=((i-j)%(2*m)+2*m)%(2*m);if(k===0)board(x0+i*w,y0+j*w,x0+(i+m)*w,y0+(j+1)*w,0);else if(k===2*m-1)board(x0+i*w,y0+j*w,x0+(i+1)*w,y0+(j+m)*w,1)}
 const out=[P3.put(box([x0,y0,z-12],[x1,y1,z-1.3]),{color:shade(color,-.62),mat:'rawwood',grain:X,cast:false})];bins.forEach((b,k)=>b.forEach((g,d)=>{if(g.length)out.push(P3.put(P3.facet(merge(g)),{color:tone[k],mat:'floorwood',grain:d?Y:X,cast:false}))}));return out
}
/** A sofa or armchair that fills x0..x1, y0..y1 exactly, facing -y. seat: height of its seat. walk: the seat is nearly flat, for a robot to walk on.
 *  armL, armR: width of each arm (0: none). arm: their height. style 'track' (upright) or 'roll' (scrolled). wings, buttons, skirt colour of the cord: cord. n: cushions. gap: air below. */
function couch(o){
 const {x0,x1,y0,y1,seat=430,back=830,arm=600,armL=130,armR=130,n=2,gap=100,backD=230,fabric='#8b9a90',legs='#4a3426',legIn=62,legR=20,brassFeet=false,style='track',wings=false,buttons=false,walk=false,lean=-9,loose=true,cord=null,legless=false,seatTone=null}=o,mat=o.mat||'linen'
 return piece(o,to=>{
  const f={color:fabric,mat},dark={color:cord||shade(fabric,-.16),mat},s={color:seatTone||fabric,mat},in0=x0+armL,in1=x1-armR,cw=(in1-in0)/n,a0=armL?14:3,a1=armR?14:3,by=y1-backD
  to(f,puff([x0+a0,y0+28,gap],[x1-a1,y1-6,seat-124],14,1,1,.5),puff([x0+a0+4,y1-Math.min(150,backD*.7),seat-150],[x1-a1-4,y1,back-(loose?24:0)],44,4,2,1.4))
  to(dark,tube([[x0+a0+4,y0+27,gap+14],[x1-a1-4,y0+27,gap+14]],2.6,6))
  for(const [a,b,w,e] of [[x0,in0,armL,1],[in1,x1,armR,-1]]){if(!w)continue
   if(style==='roll'){const r=Math.min(w*.5,78),c=(a+b)/2,z=arm-r,L=y1-24-y0
    to(f,puff([a+w*.12,y0+16,gap],[b-w*.12,y1-14,z+r*.3],26,3,e+3,1),moved(lathe(0,0,[[0,0],[r-16,0],[r-6,3],[r-1,10],[r,20],[r,L-20],[r-6,L-4],[0,L]],30),mul(move(c,y1-22,z),turnX(90))))
    to(dark,moved(ring([0,0,0],r-9,3,[0,0,1],30),mul(move(c,y0+3,z),turnX(90))),moved(lathe(0,0,[[0,0],[11,0],[10,5],[5,8],[0,9]],16),mul(move(c,y0+3,z),turnX(90))),tube([[a+w*.12+23,y0+15,gap+23],[a+w*.12+23,y0+15,z-r*.6]],2.6,6),tube([[b-w*.12-23,y0+15,gap+23],[b-w*.12-23,y0+15,z-r*.6]],2.6,6))
   }else{to(f,puff([a,y0+8,gap],[b,y1-10,arm],Math.min(46,w*.4),4,e+3,1.2));const q=Math.min(46,w*.4)*.86;to(dark,tube([[a+q,y0+7,gap+q],[a+q,y0+6,arm-q-12],[a+q+12,y0+6,arm-q],[b-q-12,y0+6,arm-q],[b-q,y0+6,arm-q-12],[b-q,y0+7,gap+q],[a+q,y0+7,gap+q]],2.6,6))}}
  const bulge=walk?3:11,topZ=walk?seat-2.5:seat-6
  for(let k=0;k<n;k++){const a=in0+k*cw+2,b=a+cw-4;to(s,puff([a,y0,seat-130],[b,by+30,topZ],walk?26:34,bulge,10+k,walk?.7:2));to(dark,piping(a+7,y0+6,b-7,by+22,topZ-(walk?9:13),30,2.8),piping(a+7,y0+6,b-7,by+22,seat-118,30,2.8))
   if(loose){const h=back-seat+20,D_=mul(move((a+b)/2,by+44,seat-2),turnX(lean));to(f,moved(puff([-cw/2+5,-64,0],[cw/2-5,64,h],42,buttons?8:16,20+k,2.8),D_));to(dark,moved(piping(-cw/2+13,9,cw/2-13,h-9,0,38,2.8),mul(mul(D_,move(0,-46,0)),turnX(90))))
    if(buttons)for(const u of cw>700?[-.3,0,.3]:[-.24,.24])for(const v of [.38,.72])to(dark,moved(cushion([u*cw,-73,v*h],[11,5,11],1,1,8),D_))}}
  if(!loose&&buttons)for(let k=0;k<3*n;k++)for(const v of [.45,.75])to(dark,cushion([in0+(k+.5+(v>.6?.0:.0))*(in1-in0)/(3*n),y1-Math.min(150,backD*.7)-3,seat+(back-seat)*v],[12,5,12],1,1,8))
  if(wings)for(const [a,b] of [[x0+10,x0+Math.max(78,armL*.62)],[x1-Math.max(78,armR*.62),x1-10]])to(f,puff([a,by-70,arm-60],[b,y1-30,back-34],30,5,6,1.4)),to(dark,tube([[(a+b)/2,by-70,arm-20],[(a+b)/2,by-73,back-90],[(a+b)/2,by-30,back-36],[(a+b)/2,y1-70,back-32]],2.6,6))
  if(!legless)for(const [x,y] of [[x0+legIn,y0+legIn],[x1-legIn,y0+legIn],[x0+legIn,y1-legIn],[x1-legIn,y1-legIn]]){to(wood(legs,Z,'walnut'),taper(x,y,brassFeet?18:0,gap+4,legR*.68,legR));if(brassFeet)to(M.brass,taper(x,y,0,20,legR*.6,legR*.72))}
 })
}
/** A pillow leaning on something: at its lower edge, back: how far it leans, turn. */
const cushionAt=o=>piece(o,to=>{const {s=420,t=150,color='#c9785a',mat='linen',lean=-20,roll=0,seed=3,stripe=null}=o,W=mul(mul(move(0,0,s*.47),turnX(lean)),turnY(roll));to({color,mat},moved(pillow(s,s*(o.ratio||1),t,{seed}),W));if(stripe)to({color:stripe,mat},...[-.26,-.2,.2,.26].map(u=>moved(sheet(2,20,(a,v)=>{const x=s*u+a*s*.025,q=Math.abs(v*2-1),e=Math.pow(Math.max(0,1-Math.abs(2*x/s)**4)*Math.max(0,1-q**4),.55);return [x,-t/2*e-1.2,(v-.5)*s*.93]}),W)))})
// ---- small things that lie about. Each is modelled round its own middle, lower side at z=0 unless said; pages move them by their model.
/** A remote control, len along x. */
const remote=o=>piece(o,to=>{const {l=148,w=38,h=14,color='#25282c'}=o,a=l/2,b=w/2;to({color,mat:'plastic'},roundBox([-a,-b,0],[a,b,h*.8],Math.min(6,h*.4),3));to({color:shade(color,.1),mat:'plastic',rough:.3},roundBox([-a+4,-b+3,h*.6],[a-4,b-3,h*.92],2.4,2));const z=h*.92
 to({color:'#c23a2c',mat:'rubber'},cylinder([a-13,0,z-1],[a-13,0,z+1.4],w*.11,16));to({color:'#6d7579',mat:'rubber'},...[0,1,2,3].flatMap(k=>[-1,0,1].map(e=>roundBox([-a+14+k*l*.085-w*.09,e*w*.27-w*.08,z-1],[-a+14+k*l*.085+w*.09,e*w*.27+w*.08,z+1.3],1.2,1))));to({color:'#8d9599',mat:'metal'},ring([a*.42,0,z+.2],w*.27,w*.045,[0,0,1],26));to({color:'#4d5458',mat:'rubber'},cylinder([a*.42,0,z-1],[a*.42,0,z+1.2],w*.14,18),...[-1,1].map(e=>roundBox([a*.02-4,e*w*.25-5,z-1],[a*.02+9,e*w*.25+5,z+1.4],2,1)))})
/** A phone lying on its back, len along x, its underside at z=0. */
const phone=o=>piece(o,to=>{const {l=150,w=74,h=9,color='#2c5b80',screen=true}=o,a=l/2,b=w/2;to({color:shade(color,-.1),mat:'metal'},roundBox([-a,-b,.4],[a,b,h-.4],Math.min(4,h*.45),3));to({color,mat:'glass',rough:.16},roundBox([-a+2.4,-b+2.4,0],[a-2.4,b-2.4,1.2],.6,1));to({color:shade(color,-.3),mat:'metal'},...[-1,1].map(e=>roundBox([a*.1,e*(b-.3)-.7,h*.4],[a*.34,e*(b-.3)+.7,h*.66],.6,1)));to({color:shade(color,.05),mat:'metal'},roundBox([-a+8,b-34,-1.6],[-a+42,b-7,.6],1.6,1));to({color:'#0c0f12',mat:'glass'},...[[-a+16,b-15],[-a+16,b-27],[-a+32,b-21]].map(([x,y])=>cylinder([x,y,-2.2],[x,y,0],5,16)))
 if(screen){to({color:'#0d1115',mat:'glass',rough:.07},roundBox([-a+3,-b+3,h-1],[a-3,b-3,h],.4,1));to({color:'#272d33',mat:'plastic'},cylinder([-a+11,0,h-.4],[-a+11,0,h+.12],2.2,12))}})
/** A photograph in a frame that stands on a shelf. w,h; people: how many. */
const photo=o=>piece(o,to=>{const {w=130,h=170,frame='#c9a259',back='#b9cdd2',people=2,seed=1}=o,q=randoms(seed*31),R=turnX(-10),P=(m,...g)=>to(m,g.map(s=>moved(s,R))),fm=frame==='#c9a259'?M.brass:{color:frame,mat:'gloss',rough:.35},e=11,a=w/2
 P(fm,roundBox([-a,-7,0],[a,7,e],2.4,1),roundBox([-a,-7,h-e],[a,7,h],2.4,1),roundBox([-a,-7,0],[-a+e,7,h],2.4,1),roundBox([a-e,-7,0],[a,7,h],2.4,1));P(M.paper,box([-a+e,-3,e],[a-e,4,h-e]));const m=11;P({color:back,mat:'print',rough:.4},box([-a+e+m,-3.6,e+m],[a-e-m,-2,h-e-m]))
 const W=w-2*e-2*m,H=h-2*e-2*m,z0=e+m,skins=['#d9a583','#b57f5c','#e6bb9a','#8d5d42'],cl=['#c4785a','#46566b','#e6dcc6','#6f8f8a'],flat=(x,z,rx,rz,y)=>{const c=[];for(let k=0;k<18;k++){const t=k/18*2*Math.PI;c.push([Math.min(W/2,Math.max(-W/2,x+rx*Math.cos(t))),Math.min(z0+H,Math.max(z0,z+rz*Math.sin(t)))])}const g=plate(c,0,.8),p=[];for(let k=0;k<g.p.length;k+=3)p.push(g.p[k],y-g.p[k+2],g.p[k+1]);return {p,i:g.i}}
 P({color:shade(back,-.25),mat:'print',rough:.4},flat(0,z0,W*.7,H*.3,-3.7));for(let k=0;k<people;k++){const x=(k-(people-1)/2)*W*.36,s=.85+.3*q(),c=Math.floor(q()*4),r=W*(people>1?.13:.17)*s,z=z0+H*.52*s;P({color:cl[(k+seed)%4],mat:'print',rough:.4},flat(x,z0,r*1.75,H*.42*s,-4));P({color:skins[c],mat:'print',rough:.4},flat(x,z,r,r*1.2,-4.6));P({color:['#3b2a20','#7a5a3a','#cfcac0'][(k+seed)%3],mat:'print',rough:.4},flat(x,z+r*.75,r*1.02,r*.62,-5.1))}
 to({color:'#5d4a3a',mat:'cloth'},moved(box([-14,4,6],[14,7,h*.62]),mul(move(0,2,0),turnX(16))))})
/** A soft house slipper, 260 long, toe towards +x, sole on z=0. s: 1 or -1 (left or right). l: its length. */
function slipper(o){
 const {l=260,color='#7b8fa6',lining='#f1ece0',sole='#5a4639',s=1}=o,k=l/260;return piece(o,to=>{
  const out=u=>{const x=-130+260*u,w=u<.5?36+6*Math.sin(u*Math.PI):42*Math.sqrt(Math.max(0,1-((u-.5)/.5)**2.6))+3*Math.sin(u*Math.PI);return [x,w,5*s*Math.sin(u*Math.PI)*(u>.4?1:.4)]},rim=(z,g=0)=>{const a=[];for(let j=0;j<=20;j++){const [x,w,c]=out(.02+.96*j/20);a.push([x*k,(c-w-g)*k,z])}for(let j=20;j>=0;j--){const [x,w,c]=out(.02+.96*j/20);a.push([x*k,(c+w+g)*k,z])}return a}
  const slab=(z0,z1,g)=>{const A=rim(z0,g),B=rim(z1,g),n=A.length,p=[...A.flat(),...B.flat()],i=[];for(let j=0;j<n;j++){const q=(j+1)%n;i.push(j,q,n+q,j,n+q,n+j)}for(let j=0;j<20;j++){const a=j,b=j+1,c=n-2-j,d=n-1-j;i.push(n+a,n+b,n+c,n+a,n+c,n+d,a,c,b,a,d,c)}return {p,i}}
  to({color:sole,mat:'rubber'},slab(0,9*k,2));to({color:shade(sole,.25),mat:'cotton'},tube(rim(10*k,2),2*k,5,true));to({color:lining,mat:'wool'},slab(9*k,15*k,-3))
  const up=(a,b,h0,g)=>sheet(18,14,(u,v)=>{const [x,w,c]=out(a+(b-a)*u),t=(v-.5)*Math.PI,H=(h0+(1-h0)*Math.sin(Math.min(1,(1-u)*1.9)*Math.PI/2))*50+g;return [x*k,(c+Math.sin(t)*(w+g))*k,(9+Math.max(0,Math.cos(t))**.7*H)*k]})
  to({color,mat:'cloth'},up(.44,.985,.30,0));to({color:lining,mat:'wool'},up(.45,.97,.26,-4));{const p=[];for(let v=0;v<=16;v++){const [x,w,c]=out(.44),t=(v/16-.5)*Math.PI;p.push([x*k,(c+Math.sin(t)*w)*k,(9+Math.max(0,Math.cos(t))**.7*50)*k])}to({color:lining,mat:'wool'},tube(p,6*k,8))}
  to({color,mat:'cloth'},sheet(24,3,(u,v)=>{const a=(u-.5)*Math.PI*1.25+Math.PI,x=-88+44*Math.cos(a)*1.0,y=39*Math.sin(a);return [x*k,(y+0)*k,(9+v*22*(1-.5*Math.abs(u*2-1)))*k]}))})
}
/** A small round side table. h, r. */
const sideTable=o=>piece(o,to=>{const {h=520,r=220,color='#a8774a',base='wood'}=o;to(wood(color,X),lathe(0,0,[[0,h-24],[r-12,h-24],[r,h-14],[r,h-5],[r-6,h],[0,h]],44));if(base==='metal')to(M.iron,cylinder([0,0,8],[0,0,h-22],11,14),lathe(0,0,[[0,0],[r*.72,0],[r*.72,5],[r*.68,9],[14,14],[0,14]],36));else to(wood(shade(color,-.1),Z),...[90,210,330].map(a=>taper(Math.cos(a*D)*r*.45,Math.sin(a*D)*r*.45,0,h-22,10,16,Math.cos(a*D)*r*.38,Math.sin(a*D)*r*.38)))})
/** A standing lamp whose foot has the radius r (the floor lamp of DECOR needs 140). rs: the shade's lower radius. Returned: the parts; .shade is the shade. */
const slimLamp=o=>{const {h=1560,r=80,rs=180,on=true,metal='brass'}=o,out=piece(o,to=>{const m=M[metal];to(m,lathe(0,0,[[0,0],[r-2,0],[r,3],[r,11],[r-5,15],[24,20],[13,34],[0,34]],36),cylinder([0,0,20],[0,0,h-150],7.5,14),ring([0,0,h-312],rs,2.2,[0,0,1],40),ring([0,0,h-2],rs*.72,2.2,[0,0,1],40),...[0,120,240].map(a=>tube([[0,0,h-20],[Math.cos(a*D)*rs*.71,Math.sin(a*D)*rs*.71,h-4]],1.8,5)));to(M.black,tube([[r*.7,0,5],[r+60,30,4],[r+120,120,4]],2.6,5))}),S=DECOR.shadeOf(0,0,h-312,h,rs,rs*.72,on);out.shade=P3.put(merge(S[1]),{...S[0],model:T(...(o.at||[0,0,0]))});out.push(out.shade);return out}
/** A wall clock without hands, r its radius: the page turns the hands itself (hourHand, minuteHand: up from the middle, facing -y). */
const clockFace=o=>piece({cast:false,...o},to=>{const {r=150,color='#2f3336',face='#f6f2e9'}=o,R=turnX(90);to(color==='brass'?M.brass:{color,mat:'gloss',rough:.35},moved(lathe(0,0,[[r-6,0],[r,4],[r+12,14],[r+14,24],[r+6,32],[r-4,30],[r-6,16]],48),R));to({color:face,mat:'paper'},moved(disc(0,0,14,r-4,48),R));to(M.black,...Array.from({length:60},(_,k)=>{const l=k%5?7:k%15?20:28,w=k%5?.8:k%15?2.2:3.4;return moved(box([-w,r-12-l,14],[w,r-12,15.4]),mul(R,turnZ(-6*k)))}))})
const hourHand=(r=150)=>roundBox([-5,-3,-r*.1],[5,-.6,r*.5],1,1),minuteHand=(r=150)=>roundBox([-3.2,-6,-r*.12],[3.2,-3.6,r*.78],1,1)
/** Gives an object that is already in the scene another surface (a figure's shirt, for instance). */
const surface=(o,mat,rough)=>{const S=P3.MATS[mat];o.surface=[[S.k,S.s,S.b||0,rough??S.r],[S.m||0,S.sheen||0,1,0]];return o}
/** An open book lying on its back. */
const openBook=o=>piece(o,to=>{const {w=300,d=210,color='#8c3f35'}=o;to({color,mat:'cloth'},roundBox([-w/2-4,-d/2-4,0],[w/2+4,d/2+4,3],1.4,1));for(const s of [-1,1]){to(M.paper,sheet(14,4,(u,v)=>[s*u*w/2,(v-.5)*d*(s>0?1:-1),4+15*Math.sin(Math.min(1,u*3.2)*Math.PI/2)*(1-.55*u)]));to({color:'#8a8578',mat:'print'},...Array.from({length:9},(_,k)=>sheet(8,1,(u,v)=>[s*(18+u*(w/2-38-(k===8?50:0))),(d*.36-k*d*.085+v*2.6*s)*1,4.7+15*Math.sin(Math.min(1,((18+u*(w/2-38))/(w/2))*3.2)*Math.PI/2)*(1-.55*(18+u*(w/2-38))/(w/2))])))}})
/** Spectacles, folded open, lying down. */
const glasses=o=>piece(o,to=>{const c=o.color||'#4a3428';to({color:c,mat:'plastic'},...[-1,1].flatMap(s=>[ring([s*31,0,19],21,2,[0,1,0],26),tube([[s*52,0,24],[s*60,12,24],[s*58,70,20],[s*54,118,6]],1.9,6)]),tube([[-11,0,22],[0,-3,25],[11,0,22]],2,6))})
/** Joins the still shapes in the scene from index `first` on that look the same into one each, so that fewer have to be drawn. keep: objects, lists or tables of objects the page changes later. */
function join(first,...keep){
 const S=P3.scene.objects,held=new Set(),walk=(v,d)=>{if(!v||typeof v!=='object'||d>6)return;if(v.mesh){held.add(v);return}if(ArrayBuffer.isView(v)||v instanceof Element)return;for(const e of Array.isArray(v)?v:Object.values(v))walk(e,d+1)};walk(keep,0)
 const hides=new Map([[undefined,0]]),bins=new Map(),FREE=new Set([0,4,9])
 for(const o of S.slice(first)){if(held.has(o)||o.mesh.moving||o.mesh.unit!==1||o.glow||!o.visible)continue;if(!hides.has(o.hide))hides.set(o.hide,hides.size)
  const plain=FREE.has(o.surface[0][0]),key=JSON.stringify([o.color,o.surface,o.grain,o.emit,o.cast,o.quilt,!!o.ghost,o.mesh.smooth,hides.get(o.hide),plain?0:[0,1,2,4,5,6,8,9,10].map(k=>+o.model[k].toFixed(4))]);bins.has(key)?bins.get(key).push(o):bins.set(key,[o])}
 const gone=new Set(),read=(target,b,A)=>{gl.bindBuffer(target,b);const a=new A(gl.getBufferParameter(target,gl.BUFFER_SIZE)/A.BYTES_PER_ELEMENT);gl.getBufferSubData(target,0,a);return a}
 for(const l of bins.values()){if(l.length<2)continue;const a=l[0],m0=a.model,p=[],n=a.mesh.smooth?[]:null,i=[]
  for(const o of l){const M=o.model,m=o.mesh;gl.bindVertexArray(null);const q=read(gl.ARRAY_BUFFER,m.pb,Float32Array),w=n&&read(gl.ARRAY_BUFFER,m.nb,Float32Array);gl.bindVertexArray(m.vao);const e=read(gl.ELEMENT_ARRAY_BUFFER,m.ib,m.type===gl.UNSIGNED_INT?Uint32Array:Uint16Array);gl.bindVertexArray(null)
   // the way from this shape's own frame into that of the first one (both are turned and shifted only)
   const R=[],t=[0,1,2].map(k=>M[12+k]-m0[12+k]),T=[0,1,2].map(j=>m0[4*j]*t[0]+m0[4*j+1]*t[1]+m0[4*j+2]*t[2]);for(let c=0;c<3;c++)for(let j=0;j<3;j++)R[3*c+j]=m0[4*j]*M[4*c]+m0[4*j+1]*M[4*c+1]+m0[4*j+2]*M[4*c+2]
   const base=p.length/3;for(let k=0;k<q.length;k+=3)for(let j=0;j<3;j++)p.push(R[j]*q[k]+R[3+j]*q[k+1]+R[6+j]*q[k+2]+T[j]);if(n)for(let k=0;k<w.length;k+=3)for(let j=0;j<3;j++)n.push(R[j]*w[k]+R[3+j]*w[k+1]+R[6+j]*w[k+2]);for(const v of e)i.push(v+base)}
  for(const o of l){gl.deleteVertexArray(o.mesh.vao);for(const b of [o.mesh.pb,o.mesh.nb,o.mesh.ub,o.mesh.ib])if(b)gl.deleteBuffer(b);if(o!==a)gone.add(o)}
  a.mesh=P3.put(n?{p,n,i}:{p,i}).mesh;S.pop()}
 for(let k=S.length-1;k>=first;k--)if(gone.has(S[k]))S.splice(k,1)
 return gone.size
}
/** Somebody sitting, facing -y: at the middle of the seat [x,y,height]. The other options are those of FIGURE.make; hands and nod (looking down) may be given. */
function sitter({at:[x,y,z],hands,nod=0,feetX=108,feetY=-438,...o}){
 const p=(a,b,c)=>[x+a,y+b,z+c],lap=s=>({to:p(s*92,-235,205),pole:[s*.8,.5,-.4],dir:[-s*.4,-.9,-.16],palm:[0,0,-1]}),hold=(hands||[lap(1),lap(-1)]).map(h=>h.own?{...h,to:p(...h.to)}:h),w=FIGURE.make(o);w.build()
 w.pose({at:p(0,0,98),up:P3.norm([0,.10,1]),lat:[1,0,0],upC:P3.norm([0,.16,1]),latC:[1,0,0],upH:P3.norm([0,-.1-nod,1]),latH:[1,0,0],sh:[[0,0,0],[0,0,0]],hands:hold,feet:[1,-1].map(q=>({to:p(q*feetX,feetY,78-z),pole:[q*.12,-1,.7],dir:[q*.12,-1,-.06]}))});return w
}
return {herringbone,slimLamp,clockFace,hourHand,minuteHand,surface,couch,cushionAt,remote,phone,photo,slipper,sideTable,openBook,glasses,T,join,sitter}
})()
