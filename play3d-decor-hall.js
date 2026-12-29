'use strict'
// Bathroom, laundry and hall for the 3D pages: shoes, coats, front doors, letters, sanitary ware, towels, washing machine.
// Loaded after play3d-decor.js and before the page's own script. Same rules as there: mm, z up, pieces face -y, `at` on the floor or on the wall's surface, turn about z.
// Parts for moving things: the *Parts functions return a list of [material, shape] in the thing's own frame; put them with DECOR_HALL.set(list,{model,...}).
const DECOR_HALL=(()=>{
const {box,roundBox,tube,cylinder,ring,cushion,normals,merge,moved,facet,put,sub,add,mulS,cross,len}=P3,norm=P3.norm,Q=DECOR
const {M,X,Y,Z,wood,shade,blend,randoms,turnY,piece,lathe,sheet,puff,piping,pillow,mould,plate,disc,taper}=DECOR
const lerp=(a,b,t)=>a+(b-a)*t,soft=u=>{u=clamp(u,0,1);return u*u*(3-2*u)}
/** Collects shapes by material without putting them into the scene. */
function parts(build){const bins=new Map(),to=(mat,...s)=>{const key=JSON.stringify(mat);if(!bins.has(key))bins.set(key,[mat,[]]);for(const g of s.flat(3))if(g)bins.get(key)[1].push(g)};build(to);return [...bins.values()].filter(b=>b[1].length).map(([m,l])=>[m,merge(l)])}
const set=(list,o={})=>list.map(([m,g])=>put(g,{...m,...o}))
const into=(to,list,T)=>{for(const [m,g] of list)to(m,T?moved(g,T):g)}
/** A closed tube-like shape from rings: f(j,a) -> [x,y,z], j ring 0..n, a angle 0..2pi. */
const loftF=(n,seg,f)=>{const p=[],i=[];for(let j=0;j<=n;j++)for(let k=0;k<=seg;k++)p.push(...f(j/n,k/seg*2*Math.PI));for(let j=0;j<n;j++)for(let k=0;k<seg;k++){const a=j*(seg+1)+k,b=a+seg+1;i.push(a,a+1,b+1,a,b+1,b)}return {p,i,n:normals(p,i,true)}}
/** Smooth curve through points (any dimension), n steps between two. */
const curve=(P,n=6,closed=false)=>{const m=P.length,o=[],g=k=>closed?P[(k+m)%m]:P[clamp(k,0,m-1)];for(let k=0;k<(closed?m:m-1);k++)for(let j=0;j<n;j++){const t=j/n,[a,b,c,d]=[g(k-1),g(k),g(k+1),g(k+2)];o.push(b.map((_,q)=>.5*(2*b[q]+(c[q]-a[q])*t+(2*a[q]-5*b[q]+4*c[q]-d[q])*t*t+(3*b[q]-a[q]-3*c[q]+d[q])*t*t*t)))}if(!closed)o.push(P[m-1].slice());return o}
/** Table lookup with straight lines between: T=[[x,v],...] rising x. */
const table=(T,x)=>{if(x<=T[0][0])return T[0][1];for(let k=1;k<T.length;k++)if(x<=T[k][0])return lerp(T[k-1][1],T[k][1],(x-T[k-1][0])/(T[k][0]-T[k-1][0]));return T.at(-1)[1]}

// ================================================================ shoes
// A shoe's own frame: x towards the toes, y to its left, z up from the floor, origin under its middle.
const KIND={trainer:{w:.355,H:72,S:28},runner:{w:.35,H:66,S:32},child:{w:.385,H:50,S:20},loafer:{w:.34,H:54,S:16},ankle:{w:.355,H:102,S:26},boot:{w:.37,H:112,S:34,shaft:235}}
const OUTLINE=[[-.5,0],[-.47,.21],[-.37,.32],[-.2,.31],[0,.34],[.18,.44],[.32,.43],[.43,.31],[.485,.15],[.5,-.03],[.47,-.2],[.4,-.36],[.27,-.49],[.12,-.5],[-.02,-.43],[-.2,-.35],[-.37,-.33],[-.47,-.2]]
const CUT=55*D
/** The curves of a shoe (the same as on the page shoes, which also computes with them). side 1: left foot, 0: right. */
function last(kind,L,side){
 const K=KIND[kind],W=K.w*L,S=K.S,H=K.H,m=side?1:-1,raw=curve(OUTLINE,3,true).map(p=>[p[0]*L,p[1]*W]),top=H/Math.sin(CUT)*1.02,toe=kind==='child'?40:kind==='loafer'?42:kind==='boot'||kind==='ankle'?62:50
 return {kind,K,L,W,S,H,raw,M:p=>[p[0],m*p[1],p[2]],ridge:x=>{const t=clamp((x/L-.02)/.36,0,1);return top*(1-t)+toe*t-(top-toe)*.16*Math.sin(t*Math.PI)*(kind==='loafer'?1.5:1)},cut:x=>{const t=clamp((x/L+.04)/.17,0,1);return CUT+(Math.PI/2-CUT)*t*t*(3-2*t)}}
}
const STYLE={
 trainer:{sole:'#f3f0e8',out:'#c99a63',lace:'#faf8f2',mat:'cloth'},runner:{sole:'#f1f2f0',out:'#33383c',lace:'#f4f5f2',mat:'cotton'},child:{sole:'#fbfaf5',out:'#e8e2d4',lace:'#fbfaf5',mat:'cloth'},
 loafer:{sole:'#4a3022',out:'#2a211d',mat:'leather'},ankle:{sole:'#5b4030',out:'#2c2420',lace:'#c9a566',mat:'leather'},boot:{sole:'#2b2b2c',out:'#1b1b1c',lace:'#b9854a',mat:'leather'}}
/** All parts of one shoe. g: from last(), or the page's own shape with the same curves; color: of the upper; o: second (overlays), sole, lace. */
function shoeParts(g,color,o={}){
 const {L,W,S,H,M:mir}=g,kind=g.kind||o.kind,st={...STYLE[kind],...o},lea=st.mat==='leather',flip=mir([0,1,0])[1]<0,second=o.second||(kind==='trainer'?shade(color,lea?-.2:-.28):kind==='runner'?shade(color,-.35):kind==='child'?blend(color,'#ffffff',.55):shade(color,-.22))
 // the outline by arc length: s 0 heel, .5 toe, 1 heel again; the left foot's inner... s<.5 is y>0 before mirroring
 const n=g.raw.length;let iT=0;g.raw.forEach((p,k)=>{if(p[0]>g.raw[iT][0])iT=k});const run=l=>{const a=[0];for(let k=1;k<l.length;k++)a.push(a[k-1]+Math.hypot(l[k][0]-l[k-1][0],l[k][1]-l[k-1][1]));return l.map((p,k)=>[a[k]/a.at(-1)*.5,p])},A=run(g.raw.slice(0,iT+1)),B=run([g.raw[0],...g.raw.slice(iT).reverse()])
 const pick=(l,s)=>{let k=1;while(k<l.length-1&&l[k][0]<s)k++;const [a,p]=l[k-1],[b,q]=l[k],t=(s-a)/(b-a);return [lerp(p[0],q[0],t),lerp(p[1],q[1],t)]},path=s=>{s=((s%1)+1)%1;return s<=.5?pick(A,s):pick(B,1-s)}
 const sAt=(e,x)=>{const l=e>0?A:B;let a=0,b=.5;for(let k=0;k<18;k++){const m=(a+b)/2;pick(l,m)[0]<x?a=m:b=m}return e>0?a:1-a}
 const E=x=>x<.125*L?g.cut(x):Math.PI/2
 // the upper: up from the sole (u=0) to the rim or the middle line (u=1). A little fuller at the sides than a quarter circle.
 const F=(s,u)=>{const [x,y]=path(s),th=u*E(x),ax=clamp(x,-.42*L,.33*L),c=1-Math.cos(th),f=1+.05*Math.sin(clamp(u,0,1)*Math.PI),dip=x<.1*L&&kind!=='boot'?u*u*u*(-5*Math.exp(-(((x/L+.16)/.10)**2))+(kind==='loafer'?2:6)*Math.exp(-(((x/L+.5)/.07)**2))):0;return [x+(ax-x)*c,y*(1-c)*f,S-1+(g.ridge(Math.max(ax,-.3*L))-S+1)*Math.sin(th)+dip]}
 const Nn=(s,u)=>{const e=.004,a=sub(F(s+e,u),F(s-e,u)),v0=Math.min(u,.97),b=sub(F(s,v0+.02),F(s,Math.max(0,v0-.02)));let c=norm(cross(a,b));const p=F(s,u);if(c[0]*(p[0]-0*L)*.2+c[1]*p[1]+c[2]*(p[2]-S*.5)<0)c=mulS(c,-1);return c}
 const P=(s,u,d=0)=>mir(d?add(F(s,u),mulS(Nn(s,u),d)):F(s,u))
 const fix=q=>{if(flip){const i=q.i.slice();for(let k=0;k<i.length;k+=3)[i[k+1],i[k+2]]=[i[k+2],i[k+1]];q={...q,i}}return {...q,n:normals(q.p,q.i,true)}}
 const edge=(t,m)=>t<=0?[0,0]:t>=m?[1,0]:[(t-1)/(m-2),1]
 /** A piece of material sewn on: s from s0 to s1, u from lo(s) to hi(s), d thick with a rounded edge. */
 const patch=(s0,s1,lo,hi,d=1.8,a=14,b=8)=>fix(sheet(a+2,b+2,(p,q)=>{const [i,e]=edge(Math.round(p*(a+2)),a+2),[j,f]=edge(Math.round(q*(b+2)),b+2),s=lerp(s0,s1,i),l=typeof lo==='function'?lo(i):lo,h=typeof hi==='function'?hi(i):hi;return P(s,lerp(l,h,j),e&&f?d:-.4)}))
 // the same by station x and distance from the middle line
 const Q=(e,x,y,d=0)=>{const s=sAt(e,x),w=Math.abs(path(s)[1])||1,th=Math.acos(clamp(y/w,-1,1));return P(s,clamp(th/E(x),0,1),d)}
 const band=(e,x0,x1,y0,y1,d=2,a=12,b=5)=>{const h=sheet(a+2,b+2,(p,q)=>{const [i,k]=edge(Math.round(p*(a+2)),a+2),[j,f]=edge(Math.round(q*(b+2)),b+2);return Q(e,lerp(x0,x1,i),lerp(typeof y0==='function'?y0(i):y0,typeof y1==='function'?y1(i):y1,j),k&&f?d:-.4)});return fix(e>0?h:{...h,i:h.i.map((v,k)=>h.i[k%3===1?k+1:k%3===2?k-1:k])})}
 const stitch=(f,m,d=2.1,w=.55)=>{const p=[],i=[];for(let k=0;k<m;k++){const a=f((k+.15)/m,d),b=f((k+.75)/m,d),t=norm(sub(b,a)),c=mulS(norm(cross(t,norm(sub(a,mir([.05*L,0,S]))))),w),o=p.length/3;p.push(...add(a,c),...sub(a,c),...sub(b,c),...add(b,c));i.push(o,o+1,o+2,o,o+2,o+3)}return {p,i,n:normals(p,i)}}
 const out=(k)=>{const a=g.raw[(k+n-1)%n],b=g.raw[(k+1)%n];return norm([b[0]-a[0],b[1]-a[1],0])},spring=x=>6*Math.pow(clamp((x/L-.30)/.2,0,1),2)+2*Math.pow(clamp((-x/L-.40)/.1,0,1),2)
 /** Side of the sole: rings [z, how far out]. low rings follow the lifted toe. */
 const belt=(R,capTop)=>{const p=[],i=[];R.forEach(([z,q])=>g.raw.forEach((c,k)=>{const t=out(k);p.push(...mir([c[0]+t[1]*q,c[1]-t[0]*q,z+spring(c[0])*clamp(1-z/S,0,1)]))}));for(let r=0;r<R.length-1;r++)for(let k=0;k<n;k++){const a=r*n+k,b=r*n+(k+1)%n;i.push(a,b,b+n,a,b+n,a+n)}if(capTop){const r=(R.length-1)*n,c=p.length/3;p.push(...mir([0,0,R.at(-1)[0]]));for(let k=0;k<n;k++)i.push(c,r+k,r+(k+1)%n)}return fix({p,i})}
 const under=(z,q)=>{const p=[...mir([0,0,z])],i=[];g.raw.forEach((c,k)=>{const t=out(k);p.push(...mir([c[0]+t[1]*q,c[1]-t[0]*q,z+spring(c[0])]))});for(let k=0;k<n;k++)i.push(0,1+(k+1)%n,1+k);return fix({p,i})}
 const wide=(e,x)=>Math.abs(path(sAt(e,x))[1])
 const lug=(x0,x1,y0,y1,z1,sk=0)=>{const p=[];for(const z of [0,z1])for(const [x,y] of [[x0,y0],[x1,y0],[x1,y1],[x0,y1]])p.push(...mir([x+sk*Math.abs(y),y,z+spring(x)]));return facet({p,i:[0,2,1,0,3,2,4,5,6,4,6,7,0,1,5,0,5,4,1,2,6,1,6,5,2,3,7,2,7,6,3,0,4,3,4,7]})}
 return parts(to=>{
  const up={color,mat:st.mat,scale:lea?.5:.8},ov={color:second,mat:kind==='child'?'cloth':'leather',scale:.45},mid={color:st.sole,mat:'rubber'},bot_={color:st.out,mat:'rubber'},lin={color:o.lining||(lea?'#b58f66':kind==='trainer'?'#d9d2c4':'#4b5258'),mat:lea?'leather':'cotton',scale:.6},thr={color:lea?shade(st.lace||color,.15):st.lace,mat:'cotton'},met=thr
  // the skin of the upper, and what is inside
  to(up,fix(sheet(72,12,(a,b)=>P(a,b))))
  const rimS=[];for(let k=0;k<=60;k++){const s=(sAt(-1,.118*L)-1)+(sAt(1,.118*L)+1-sAt(-1,.118*L))*k/60;rimS.push(s)}
  const rim=rimS.map(s=>P(s,1,-1));to(kind==='loafer'?ov:lin,tube([...rim,rim[0]],kind==='loafer'?1.7:kind==='child'?3:3.6,7))
  to(lin,fix(sheet(60,5,(a,b)=>{const s=rimS[Math.round(a*60)],r=F(s,1),f=path(s),t=soft(b);return mir([lerp(r[0],f[0]*.94-.01*L,t),lerp(r[1]*.93,f[1]*.86,t),lerp(r[2]-1,S+3,b)])})))
  to(lin,fix((()=>{const p=[...mir([0,0,S+4])],i=[];g.raw.forEach(c=>p.push(...mir([c[0]*.95,c[1]*.92,S+4])));for(let k=0;k<n;k++)i.push(0,1+k,1+(k+1)%n);return {p,i}})()))
  // the sole
  if(kind==='trainer'||kind==='child'){
   to(mid,belt([[3,.5],[4,2.2],[S*.62,2.6],[S*.66,1.6],[S*.72,1.6],[S*.76,2.8],[S-1.5,2.4],[S,.6]]));to(bot_,belt([[1.4,-1],[2,1.6],[4.4,1.8]]),under(1.6,-1));to(ov,belt([[S*.655,1.9],[S*.725,1.9]]))
   to(mid,patch(.5-.085,.5+.085,0,.34,2.6,16,5))
  }else if(kind==='runner'){
   to(mid,(()=>{const q=belt([[5,0],[7,3],[S*.45,4.2],[S*.55,2.2],[S*.66,3.4],[S+3,3.0],[S+5,.6]]);return q})());to(bot_,belt([[1.6,-1],[2.4,2],[6.4,2.4],[7,.8]]),under(1.8,-1));to(ov,belt([[S*.47,3.2],[S*.56,2.9]]))
  }else if(kind==='loafer'){
   to(mid,belt([[S-7,1.2],[S-6,3.0],[S-1.5,3.0],[S,1]]));to(bot_,belt([[4,-1],[4.6,1],[S-7,1.2]]),under(4.2,-1))
  }else{
   to(mid,belt([[S*.45,1],[S*.5,3],[S-5,3.2],[S-4,4.4],[S-1,4.4],[S,1.5]]));to(bot_,belt([[3,0],[4,2.4],[S*.45,2.6],[S*.5,1.6]]),under(3.2,0))
   to(thr,stitch((t,d)=>{const s=t,c=path(s),e=path(s+.004),v=norm([e[0]-c[0],e[1]-c[1],0]);return mir([c[0]+v[1]*3.3,c[1]-v[0]*3.3,S+.4])},74,0,.7))
  }
  const T=[];if(kind==='loafer'){for(const e of [1,-1])for(let x=-.48*L;x<-.20*L;x+=.07*L)T.push(lug(x,x+.071*L,0,e*(wide(e,Math.max(x+.03*L,-.475*L))-1),6))}
  else{const big=kind==='boot'||kind==='ankle',step=big?15:8.5;for(let x=-.47*L;x<.46*L;x+=step)for(const e of [1,-1]){if(!big&&Math.abs(x/L+.12)<.035)continue;const w=wide(e,clamp(x+step*.3,-.49*L,.49*L))-4;if(w<8)continue;if(big){T.push(lug(x,x+step*.62,e*w*.55,e*w,4.5));T.push(lug(x+step*.4,x+step*.95,0,e*w*.42,4.5))}else T.push(lug(x,x+step*.55,e*1.2,e*w,2.4,.16))}}
  to(bot_,T)
  // what is sewn on
  const sx=(e,x)=>{const s=sAt(e,x*L);return e<0&&s>.5?s:s},laced=kind==='trainer'||kind==='runner'||kind==='ankle'||kind==='boot'
  if(kind!=='loafer'){
   to(ov,patch(-.115,.115,0,t=>.98-.42*Math.pow(Math.abs(t*2-1),2.2),1.7,18,7));to(thr,stitch((t,d)=>P(lerp(-.108,.108,t),.93-.42*Math.pow(Math.abs(t*2-1),2.2),d),30))
   if(kind==='runner'||kind==='ankle'||kind==='boot')to(ov,patch(.5-.13,.5+.13,0,t=>.36+.34*Math.sin(t*Math.PI),1.6,22,6)),to(thr,stitch((t,d)=>P(lerp(.5-.122,.5+.122,t),.33+.34*Math.sin(t*Math.PI),d),36))
   if(kind==='trainer')to(thr,stitch((t,d)=>P(lerp(.5-.105,.5+.105,t),.22+.60*Math.sin(t*Math.PI),.5),34)),to(thr,stitch((t,d)=>P(lerp(.5-.112,.5+.112,t),.22+.66*Math.sin(t*Math.PI),.5),34))
   to(ov,[0,1].map(()=>null));to(ov,moved(roundBox([-3,-8,-13],[3,8,13],2.6,2),mul(move(...P(0,.97,2)),turnY(-16))))
   if(kind==='runner')for(const e of [1,-1])to(mid,patchSlant(e,-.20,.105,.5)),to(ov,patchSlant(e,-.05,.04,.74))
   if(kind==='trainer')for(const e of [1,-1])to(ov,patchSlant(e,-.04,.055,.78))
  }
  function patchSlant(e,x,w=.028,hi=.74){const h=sheet(5,11,(a,b)=>{const i=a<.1?0:a>.9?1:(Math.round(a*5)-1)/3,j=clamp((b*11-1)/9,0,1),edge_=a<.1||a>.9||b<.05||b>.95,s=sAt(e,(x+w*i+.085*j)*L);return P(s,lerp(.02,hi,j),edge_?-.3:1.5)});return fix(e>0?h:{...h,i:h.i.map((v,k)=>h.i[k%3===1?k+1:k%3===2?k-1:k])})}
  if(laced){
   const y0=t=>lerp(.085,.05,t)*W,y1=t=>lerp(.24,.20,t)*W,xa=.05*L,xb=.33*L,N=kind==='ankle'?4:5
   for(const e of [1,-1]){to(kind==='trainer'||lea?up:ov,band(e,xa,xb,y0,y1,2.6));to(thr,stitch((t,d)=>Q(e,lerp(xa+4,xb-3,t),lerp(.215,.178,t)*W,d),26,3.0))}
   // the tongue: a padded strip under the laces that stands up out of the opening
   const tz=(x)=>g.ridge(x)+(x<.1*L?(.1*L-x)*.34:0),tg=(top)=>sheet(16,8,(a,b)=>{const x=lerp(.33*L,(lea?-.045:-.03)*L,a),y=(b*2-1)*lerp(.10,.24,soft(a*1.3))*W,ed=Math.pow(Math.max(0,1-Math.pow(Math.abs(b*2-1),4)),.5)*Math.pow(Math.max(0,1-Math.pow(a,14)),.5);return mir([x+(1-ed)*0,y,tz(x)-Math.abs(y)*Math.abs(y)*.012+(top?1.4+3.6*ed*soft(a*1.4):-2.5*ed)])})
   to(kind==='runner'?up:lea?ov:{...up,color:shade(color,.10)},fix(tg(true)),fix(tg(false)))
   const eye=[],lac=[],r=kind==='boot'?2.5:kind==='ankle'?1.7:2.2,X_=k=>lerp(.085,.305,1-k/(N-1))*L,yE=k=>lerp(.165,.125,1-k/(N-1))*W   // k 0: at the toe
   for(let k=0;k<N;k++)for(const e of [1,-1]){const p=Q(e,X_(k),yE(k),3.0),q=Q(e,X_(k),yE(k),6),d=norm(sub(q,p));eye.push(moved(ring([0,0,0],r+1.0,.9,[0,0,1],12),mul(move(...p),frameZ(d))))}
   const mid_=(x,d)=>mir([x,0,g.ridge(x)+(x<.1*L?(.1*L-x)*.34:0)+d]),flat_=(pts,rr)=>{const q=tube(pts,rr,6);return q}
   for(let k=0;k<N;k++){const a=Q(1,X_(k),yE(k),3.6),b=Q(-1,X_(k),yE(k),3.6);lac.push(flat_([sub(a,[0,0,2]),add(a,[0,0,1.2]),mid_(X_(k),6.4),add(b,[0,0,1.2]),sub(b,[0,0,2])],r));if(k<N-1){const c=Q(-1,X_(k+1),yE(k+1)*.7,3.2),d=Q(1,X_(k+1),yE(k+1)*.7,3.2);lac.push(flat_([a,mid_((X_(k)+X_(k+1))/2,5.0),c],r*.9),flat_([b,mid_((X_(k)+X_(k+1))/2,6.0),d],r*.9))}}
   const kn=mid_(X_(N-1)-1,9.5),J=o.bow===false?0:1
   if(J){lac.push(cushion(kn,[5,6,4],1,1,8));for(const e of [1,-1]){const w=W*.30,h=x=>x;lac.push(tube(curve([kn,add(kn,[7,e*w*.55,3]),add(kn,[3,e*w*1.08,-4]),add(kn,[-6,e*w*1.12,-9]),add(kn,[-8,e*w*.6,-1]),kn].map(h),5),r*.95,6));lac.push(tube(curve([kn,add(kn,[10,e*w*.40,2]),add(kn,[24,e*w*.78,-7]),add(kn,[33,e*w*1.02,-19])],5),r*.9,6))}}
   to(thr,lac);to(met,eye)
  }
  if(kind==='child'){                                       // two straps that stick
   for(const [x,w] of [[.10,.052],[.215,.046]]){const f=(a,b,d)=>{const e=b<.5?1:-1,y=Math.abs(b*2-1)*lerp(.40,.40,a)*W;const X_=(x+(a-.5)*w*2)*L;return over(Q(e,X_,Math.min(y,wide(e,x*L)*.93),d),X_)},over=(p,x)=>[p[0],p[1],Math.max(p[2],g.ridge(x)+(x<.1*L?(.1*L-x)*.3:0)-p[1]*p[1]*.012+(Math.abs(p[1])<.25*W?6.5:0))]
    to(ov,fix(sheet(6,22,(a,b)=>{const ed=a<.05||a>.95||b<.02||b>.98;return f(a,b,ed?0:3.2)})));to(thr,stitch((t,d)=>f(.14,lerp(.06,.94,t),3.5),16),stitch((t,d)=>f(.86,lerp(.06,.94,t),3.5),16))}
   to(ov,band(1,.0,.0,0,0,0,1,1).p.length?null:null)
   const tg=top=>fix(sheet(10,8,(a,b)=>{const x=lerp(.2*L,-.045*L,a),y=(b*2-1)*.23*W,ed=Math.sqrt(Math.max(0,1-Math.pow(b*2-1,4)))*Math.sqrt(Math.max(0,1-Math.pow(a,12)));return mir([x,y,g.ridge(x)+(x<.1*L?(.1*L-x)*.3:0)-y*y*.012+(top?1+3*ed:-2*ed)])}));to({...up,color:shade(color,-.12)},tg(true),tg(false))
  }
  if(kind==='loafer'){
   // the U-shaped seam round the top of the toe, the strap across with its slot, a stitched welt
   const s0=sAt(1,.125*L),s1=sAt(-1,.125*L),pt=(t,d,v=0)=>P(lerp(s0,s1,t),.60+.05*Math.sin(t*Math.PI)-v,d)
   const l=[];for(let k=0;k<=44;k++)l.push(pt(k/44,.9));to(ov,tube(l,1.7,6));for(let k=3;k<42;k++){to(ov,tube([pt(k/44,.6),pt(k/44,.5,.13)],.8,4))}
   to(ov,fix(sheet(7,26,(a,b)=>{const e=b<.5?1:-1,x=lerp(.075,.165,a)*L,y=Math.abs(b*2-1)*.44*W,ed=a<.05||a>.95||b<.02||b>.98;return Q(e,x,Math.min(y,wide(e,x)*.95),ed?0:2.6)})));to(bot_,fix(sheet(3,6,(a,b)=>Q(b<.5?1:-1,lerp(.108,.132,a)*L,Math.abs(b*2-1)*.085*W,3.1))))
   to(thr,stitch((t,d)=>{const b=t*2-1,e=b<0?1:-1;return Q(e,.083*L,Math.abs(b)*.40*W,2.9)},26),stitch((t,d)=>{const b=t*2-1,e=b<0?1:-1;return Q(e,.157*L,Math.abs(b)*.40*W,2.9)},26),stitch((t,d)=>{const c=path(t),e=path(t+.004),v=norm([e[0]-c[0],e[1]-c[1],0]);return mir([c[0]+v[1]*2.4,c[1]-v[0]*2.4,S+.3])},70,0,.6))
   to(ov,patch(-.09,.09,0,t=>.96-.5*Math.pow(Math.abs(t*2-1),2),1.4,14,6))
  }
  if(kind==='boot'){                                        // the padded shaft with a fur edge
   const sh=g.K.shaft,cx=-.2*L,q=randoms(5),R=t=>[lerp(66,62,t),lerp(53,54,t)],f=(j,a)=>{const z=lerp(H*.62,sh-20,j),[rx,ry]=R(j),pad=3.6*Math.pow(Math.abs(Math.sin(j*Math.PI*4)),.6),front=soft(1-j*2.2)*Math.max(0,Math.cos(a))*12;return mir([cx+(rx+pad+front-3)*Math.cos(a),(ry+pad-3)*Math.sin(a),z])}
   to({color,mat:'cotton',rough:.6},fix(loftF(40,32,f)));to({color:'#ddd2bc',mat:'cotton'},fix(loftF(12,40,(j,a)=>{const b=j*2*Math.PI,r=10+1.8*Math.sin(a*17+b*3)+1.2*Math.sin(a*29);return mir([cx+(58+Math.cos(b)*r*.9)*Math.cos(a),(50+Math.cos(b)*r*.9)*Math.sin(a),sh-10+Math.sin(b)*(r+5)+2.2*Math.sin(a*23+b*5)])})))
   to(lin,loftF(3,24,(j,a)=>mir([cx+54*Math.cos(a)*(1-j*.1),46*Math.sin(a)*(1-j*.1),sh-10-j*110])));to(ov,moved(roundBox([-2.5,-9,-26],[2.5,9,26],2,1),move(...mir([cx-66,0,sh-38]))))
  }
 })
}
const frameZ=d=>{const z=norm(d),x=norm(cross(Math.abs(z[2])<.9?[0,0,1]:[1,0,0],z)),y=cross(z,x);return [...x,0,...y,0,...z,0,0,0,0,1]}
/** One shoe standing somewhere. kind, len, side (1 left, 0 right), color. tip/roll lay it down. */
const shoe=o=>{const {kind='trainer',len=kind==='child'?190:285,side=0,color='#33608a'}=o,l=shoeParts(last(kind,len,side),color,o.look||{});return piece(o,to=>into(to,l))}
/** A pair side by side, toes to -y at turn 0 (heels at +y). gap between the insides, mess: how untidy. */
const shoes=o=>{const {kind='trainer',color='#33608a',gap=8,mess=0}=o,L=o.len||(kind==='child'?190:285),W=(KIND[kind]||KIND.trainer).w*L,q=randoms(o.seed||3);return piece(o,to=>{for(const s of [0,1]){const e=s?1:-1,l=kind==='rubber'?rubberParts(L,s,color,o.look||{}):shoeParts(last(kind,L,s),color,o.look||{});into(to,l,mul(mul(move((q()-.5)*mess*60*0+(e)*(W/2+gap/2),(q()-.5)*mess*70,0),turnZ(-90+(q()-.5)*mess*40)),turnZ(0)))}})}
/** A rubber boot: one moulded piece with a ribbed sole, a line round the top and a loop. h: height */
function rubberParts(L=260,side=1,color='#e2b53c',o={}){
 const h=o.h||L*1.05,W=L*.36,m=side?1:-1,raw=curve(OUTLINE,3,true).map(p=>[p[0]*L,p[1]*W*m]),n=raw.length,ax=-.22*L,S=L*.075,r=o.calf||L*.185
 const prof=curve([[.5,S],[.495,S+.05*L],[.45,.175*L],[.36,.215*L],[.24,.245*L],[.12,.30*L],[.04,.37*L],[.0,.47*L],[-.012,.62*L],[-.005,h*.86],[0,h]].map(([x,z])=>[x*L,z]),4),ringAt=(xf,z)=>{const t=soft((z-S)/(L*.36)),R=lerp(.28*L,r,t),yk=lerp(1,1,t);return raw.map(([x,y])=>{const a=Math.atan2(y/(W*.5),(x-ax)/(x>ax?.72*L:.28*L)),fx=xf-ax,c=x>ax?ax+(x-ax)/(.72*L)*fx:ax+(x-ax)/(.28*L)*lerp(.28*L,r*1.04,t),cir=[ax+(x>ax?Math.min(fx,lerp(9e9,r*1.12,1)):r)*Math.cos(a),r*Math.sin(a)*.94],w=y*lerp(1,.86,soft((z-S)/(L*.2))),k=soft((z-.17*L)/(.34*L));return [lerp(c,cir[0],k),lerp(w*(x>ax?1-.25*soft((z-S)/(L*.18))*clamp((c-ax)/(L*.5),0,1):1),cir[1],k),z]})}
 const skin=(R)=>{const p=[],i=[];for(const q of R)for(const v of q)p.push(...v);for(let j=0;j<R.length-1;j++)for(let k=0;k<n;k++){const a=j*n+k,b=j*n+(k+1)%n;i.push(a,b,b+n,a,b+n,a+n)}if(side===0)for(let k=0;k<i.length;k+=3)[i[k+1],i[k+2]]=[i[k+2],i[k+1]];return {p,i,n:normals(p,i,true)}}
 const grow=(q,d,z)=>q.map(([x,y,v])=>{const l=Math.hypot(x-ax,y)||1;return [x+(x-ax)/l*d,y+y/l*d,z??v]})
 return parts(to=>{const c={color,mat:'gloss',rough:.3},R=prof.map(([x,z])=>ringAt(x,z)),top=R.at(-1);to(c,skin(R),skin([grow(top,0),grow(top,3.2,h-1),grow(top,3.2,h-16),grow(top,0,h-17)].reverse()))
  const so={color:o.sole||shade(color,-.45),mat:'rubber'},b=ringAt(.5*L,S);to(so,skin([grow(b,0,2),grow(b,3.5,3),grow(b,4,S*.55),grow(b,2.6,S*.6),grow(b,2.6,S*.72),grow(b,4,S*.78),grow(b,3.6,S+3),grow(b,0,S+4)]),skin([b.map(([x,y])=>[x*.02,y*.02,2.5]),grow(b,0,2)]));const lg=[];for(let x=-.42*L;x<.42*L;x+=L*.055)lg.push(box([x,-W*.36,0],[x+L*.03,W*.36,3]));to(so,lg)
  to({color:o.inside||'#d9cfbd',mat:'cloth'},skin([grow(top,-2.5,h),grow(top,-3,h-60),grow(top,-5,h*.45),top.map(([x,y])=>[ax,0,h*.42])]))
  to(so,...[-1,1].map(e=>tube(curve([[ax-10,e*(r*.94+1),h-20],[ax-9,e*(r*.94+4),h+12],[ax,e*(r*.94+4),h+20],[ax+9,e*(r*.94+4),h+12],[ax+10,e*(r*.94+1),h-20]],4),2.6,6)));to(so,skin([grow(ringAt(.0,h*.93),.4,h-26),grow(ringAt(.0,h*.93),1.2,h-24),grow(ringAt(.0,h*.93),1.2,h-20),grow(ringAt(0,h*.93),.4,h-18)]))})
}
const rubberBoot=o=>piece(o,to=>into(to,rubberParts(o.len||260,o.side??1,o.color||'#e2b53c',o.look||{})))

// ================================================================ things that hang in a hall
/** A garment on a hook: `at` is the hook on the wall, it hangs down in front of the wall (-y). style 'coat','puffer','rain','denim','cardigan'. len: length, k: size (1 grown-up). */
function coat(o){
 const {style='coat',color='#4e6472',k=1,seed=1}=o,len=o.len||{coat:980,puffer:680,rain:760,denim:620,cardigan:680}[style],q=randoms(seed*13+1),a0=q()*6,a1=q()*6,mat={coat:'cloth',puffer:'cotton',rain:'gloss',denim:'denim',cardigan:'knit'}[style]
 const body={color,mat,...(style==='rain'?{rough:.38}:style==='puffer'?{rough:.62}:{})},dark={...body,color:shade(color,-.22)},L=len/k
 // half width, depth to the front and to the back at t (0 collar .. 1 hem)
 const hw=t=>table([[0,42],[.035,58],[.085,112],[.16,142],[.30,150],[.6,160],[1,style==='coat'?186:165]],t),dp=t=>table([[0,34],[.06,48],[.16,62],[.5,66],[1,72]],t)
 const S=(t,a,g=0)=>{const w=hw(t),d=dp(t),fold=soft((t-.12)/.5)*(style==='puffer'?.25:1),pad=style==='puffer'?9*Math.pow(Math.abs(Math.sin(t*L/92*Math.PI)),.5):0,f=1+fold*(.055*Math.sin(a*5+a0+t*1.6)+.035*Math.sin(a*9+a1-t*2)),c=Math.cos(a),s=Math.sin(a)
  return [(w*f+pad*.6+g)*Math.sign(c)*Math.pow(Math.abs(c),.85),Math.min(-6,-d-8+(d*f+pad+g)*s*(s>0?.9:1)),-26-t*(L-26)+5*Math.sin(a*3+a0)*t]}
 return piece({cast:false,...o,scale:k},to=>{
  const seg=56;to(body,loftF(style==='puffer'?64:26,seg,(t,a)=>S(t,a)));to(dark,loftF(1,seg,(t,a)=>S(1-t*.02,a,-3-t*8)))
  const front=(t,x,g=2)=>{const w=hw(t),a=-Math.acos(clamp(x/w,-1,1));return S(t,a,g)}
  // the front edge with its buttons or zip
  const top_=style==='coat'?.265:.09,strip=(x0,x1,t0,t1,g=3,n=22)=>{const r=sheet(6,n,(u,v)=>{const e=u===0||u===1;return front(lerp(t0,t1,v),lerp(x0,x1,u),e?0:g)});return r}
  to(body,strip(-20,22,top_,.99,4));to(dark,strip(22,24.5,top_,.99,1.5))
  const btn=(t,x,r=9.5,c)=>{const p=front(t,x,5);to(c||(style==='denim'?M.brass:{color:shade(color,-.5),mat:'plastic'}),moved(lathe(0,0,[[0,0],[r,0],[r,2.5],[r-2,4],[r*.5,3],[0,3]],14),mul(move(...p),turnX(90))))}
  if(style==='puffer'){to({color:'#c9cdd0',mat:'steel'},tube([...Array(16)].map((_,j)=>front(lerp(.08,.98,j/15),2,6)),2.6,5));to(M.black,moved(roundBox([-4,-2,-26],[4,2,0],1.5,1),move(...front(.12,2,8))))}else for(let j=0;j<(style==='coat'?4:6);j++)btn(lerp(.24,style==='coat'?.68:.93,j/(style==='coat'?3:5)),0,style==='denim'?7:style==='rain'?7:10)
  // pockets
  for(const e of [-1,1]){const t=style==='denim'?.30:.60,h=style==='denim'?.16:.035,w=style==='denim'?42:46,x=e*(style==='denim'?74:92),r=sheet(8,5,(u,v)=>{const ed=u===0||u===1||v===0||v===1;return front(t+h*v+(style==='coat'?.012*(u-.5)*e:0),x+(u*2-1)*w,ed?0:4.5)});to(body,r);to(dark,tube([...Array(9)].map((_,j)=>front(t+h,x+(j/4-1)*w,1.5)),1.4,4));if(style==='denim'){to(body,sheet(8,3,(u,v)=>{const ed=u===0||u===1||v===1;return front(.285+.045*v+.012*(1-Math.abs(u*2-1))*v,x+(u*2-1)*(w+2),ed?0:6)}));btn(.325,x,5.5)}}
  // sleeves, hanging down by the sides
  for(const e of [-1,1]){const sl=style==='denim'||style==='puffer'?.80:.64,P=curve([[e*92,-50,-.085*L],[e*136,-58,-.13*L],[e*166,-66,-.26*L],[e*176,-72,-.45*L],[e*170,-84,-(sl+.02)*L]],7),n=P.length-1
   to(body,loftF(n*(style==='puffer'?2:1),20,(j,a)=>{const f=j*n,i=Math.min(n-1,Math.floor(f)),p=P[i].map((v,m)=>lerp(v,P[i+1][m],f-i)),pad=style==='puffer'?7*Math.pow(Math.abs(Math.sin(j*8*Math.PI)),.5):0,r=table([[0,48],[.2,52],[.6,45],[1,39]],j)+pad+2.5*Math.sin(a*3+j*14+e+a1)*soft(j*3)*(style==='puffer'?.3:1);return [p[0]+r*Math.cos(a),p[1]+r*.72*Math.sin(a),p[2]+r*.25*Math.cos(a)*-e]}))
   const c=P[n];to(dark,moved(lathe(0,0,[[0,8],[34,8],[37,2],[39,0],[41,1],[41,34],[39,36]],20),mul(move(...c),mul(turnY(0),[1,0,0,0,0,.72,0,0,0,0,1,0,0,0,0,1]))))}
  // collar or hood
  if(style==='rain'||style==='puffer')to(body,loftF(12,24,(j,a)=>{const b=j*Math.PI*1.0,R=74+14*Math.sin(b);return [R*Math.cos(a)*(.9+.1*Math.sin(b)),Math.min(-6,-52+(44+10*Math.sin(b))*Math.sin(a)),-34-78*(1-Math.sin(b*.5+.4))*(.7+.3*Math.sin(-a))-30*soft(j)*.4+(a>Math.PI?-22*Math.sin(a-Math.PI):0)]}))
  else{to(dark,loftF(8,28,(j,a)=>{const b=j*2*Math.PI;return [(56+9*Math.cos(b)+(Math.sin(b)<0?7:0))*Math.cos(a),Math.min(-5,-46+(42+8*Math.cos(b))*Math.sin(a)),-34+22*Math.sin(b)-(a>Math.PI?26*Math.sin(a-Math.PI):0)]}))
   if(style==='coat')for(const e of [-1,1])to({...body,color:shade(color,-.10)},sheet(6,14,(u,v)=>{const w=66*(v<.30?.55+.45*v/.30:v<.36?1-.18*(v-.30)/.06:.82*(1-(v-.36)/.64));return front(lerp(.070,.275,v),e*(1+u*w),u===1?3:9+2*Math.sin(u*3))}))}
  to(dark,tube([[-9,-30,-30],[-5,-16,-8],[0,-14,0],[5,-16,-8],[9,-30,-30]],2.2,5))
 })
}
/** A board with double hooks for the wall. at: middle of the board on the wall. hooks: positions along it; returned hook points (for coats): DECOR_HALL.hook(o,k). */
function coatRack(o){
 const {w=800,h=86,color='#a97b4f',hooks=[-.36,-.12,.12,.36],metal='iron'}=o,m=metal==='brass'?M.brass:M.iron
 return piece({cast:false,...o},to=>{to(wood(color,X),roundBox([-w/2,-20,-h/2],[w/2,0,h/2],6,2));for(const f of hooks){const x=f*w;to(m,moved(roundBox([-11,-6,-34],[11,0,34],5,2),move(x,-19,0)),tube(curve([[x,-24,6],[x,-48,2],[x,-66,16],[x,-70,40]],5),5,8),cushion([x,-70,44],[8,8,8],1,1,8),tube(curve([[x,-24,-14],[x,-38,-26],[x,-48,-20],[x,-50,-6]],5),4.4,8),cushion([x,-50,-4],[6.4,6.4,6.4],1,1,8));to(M.steel,...[-24,24].map(z=>cushion([x,-25,z],[4,1.6,4],1,1,6)))}})
}
/** Where a coat's loop hangs on hook k of a rack. */
const hook=(o,k)=>{const {w=800,hooks=[-.36,-.12,.12,.36],at:p,turn=0}=o,a=turn*D,x=hooks[k]*w;return [p[0]+Math.cos(a)*x+Math.sin(a)*14,p[1]+Math.sin(a)*x-Math.cos(a)*14,p[2]+8]}
/** A scarf over a hook, two ends down. */
const scarf=o=>piece({cast:false,...o},to=>{const {color='#b9553f',stripe='#e9dcc3',len=720,w=95}=o;for(const [e,l] of [[-1,len],[1,len*.86]]){const f=(u,v,g=0)=>[e*(16+22*soft(v*3))+(u-.5)*w*(.38+.62*soft(v*2.2)),-24-8*Math.sin(v*2.6)-g-7*Math.sin(u*9+v*4+e)*(1-.4*v),10*(1-v)-v*l];to({color,mat:'knit'},sheet(14,26,(u,v)=>f(u,v)));for(const v of [.78,.84,.90])to({color:stripe,mat:'knit'},sheet(14,2,(u,k)=>f(u,v+k*.024,1.4)));const F=[];for(let j=0;j<=14;j++){const p=f(j/14,1);F.push(tube([p,[p[0]+Math.sin(j*3)*4,p[1],p[2]-34]],2.2,4))}to({color:stripe,mat:'cotton'},F)}to({color,mat:'knit'},tube(curve([[-20,-26,4],[-8,-24,22],[8,-24,22],[20,-26,4]],4),17,8))})
/** A canvas bag on a hook. */
const tote=o=>piece({cast:false,...o},to=>{const {w=330,h=360,color='#e5d8bf',print='#5f7f78'}=o,z0=-250-h,G=(u,v,s)=>{const U=u*2-1;return [U*w/2*(1-.05*v),-32+s*(8+26*Math.sin(Math.min(1,v*1.2)*Math.PI*.55+.35)*(1-U**4))-3*Math.sin(u*8+v*3)*v,z0+h*(1-v)-9*(1-U*U)*(1-v)*.9]};to({color,mat:'linen'},sheet(18,18,(u,v)=>G(u,v,-1)),sheet(18,18,(u,v)=>G(1-u,v,1)));to({color:shade(color,-.1),mat:'linen'},sheet(18,2,(u,v)=>{const p=G(u,v*.07,-1);return [p[0],p[1]-1.4,p[2]]}),...[-1,1].map(s=>tube(curve([[-w*.24,-32+s*12,z0+h-26],[-w*.21,-26+s*6,z0+h+90],[0,-20,-2],[w*.21,-26+s*6,z0+h+90],[w*.24,-32+s*12,z0+h-26]],6),5,6)));to({color:print,mat:'print'},sheet(10,10,(u,v)=>{const a=u*2*Math.PI,r=v*w*.2,p=G(.5+Math.cos(a)*r/w,.55+Math.sin(a)*r/h,-1);return [p[0],p[1]-1.6,p[2]]}))})
/** A child's rucksack on a hook. */
const rucksack=o=>piece({cast:false,...o},to=>{const {color='#d8a13a',second='#46607a',w=250,h=320}=o,z=-70-h;to({color,mat:'cotton'},puff([-w/2,-130,z],[w/2,-14,z+h],58,10,3,2));to({color:second,mat:'cotton'},puff([-w/2+22,-168,z+14],[w/2-22,-104,z+h*.46],34,8,4,1.5));to(M.black,tube(curve([[-w/2+8,-86,z+h*.55],[-w/2+34,-104,z+h-34],[0,-108,z+h-8],[w/2-34,-104,z+h-34],[w/2-8,-86,z+h*.55]],6),2.4,5),tube([[-w/2+34,-166,z+h*.40],[w/2-34,-166,z+h*.40]],2,5));to({color:shade(second,-.2),mat:'cotton'},tube(curve([[-16,-40,z+h-6],[-12,-24,-14],[0,-20,0],[12,-24,-14],[16,-40,z+h-6]],5),4.5,6));to({color:'#e9e2d2',mat:'plastic'},moved(roundBox([-22,-2,-9],[22,2,9],2,1),move(0,-177,z+h*.24)))})
const beanie=o=>piece({cast:false,...o},to=>{const {color='#6d7f5a',bobble='#efe6d3'}=o;to({color,mat:'knit'},loftF(12,36,(j,a)=>{const r=table([[0,60],[.18,66],[.5,62],[.8,38],[1,10]],j)*(1+.02*Math.sin(a*18));return [r*Math.cos(a),-40+r*.55*Math.sin(a),-150+j*118]}));to({color:shade(color,.12),mat:'knit'},loftF(4,36,(j,a)=>{const r=68*(1+.025*Math.sin(a*18));return [r*Math.cos(a),-40+r*.56*Math.sin(a),-156+j*34]}));if(bobble)to({color:bobble,mat:'cotton'},cushion([0,-40,-22],[25,22,24],1,1,10))})
/** Closed umbrella standing with its point down (z=0), l long. */
const umbrellaParts=(to,T,l,color,grip='#7a4a2c')=>{const p=g=>moved(g,T);to({color,mat:'cotton',rough:.6},p(loftF(20,32,(j,a)=>{const r=table([[0,5],[.06,11],[.55,24],[.85,31],[1,24]],j)*(1+.22*Math.sin(a*8+j*4)*(.3+.7*j));return [r*Math.cos(a),r*Math.sin(a),l*(.05+.63*j)]})));to({color:shade(color,-.25),mat:'cotton'},p(ring([0,0,l*.46],25,3.2,[0,0,1],24)));to(M.steel,p(cylinder([0,0,0],[0,0,l*.08],3.4,8)),p(cylinder([0,0,l*.6],[0,0,l*.86],4.6,10)));to(wood(grip,Z,'walnut'),p(tube(curve([[0,0,l*.80],[0,0,l*.93],[6,0,l*.98],[30,0,l],[54,0,l*.98],[58,0,l*.93]],6),9.5,10)))}
/** Umbrella stand r wide, h high. */
const umbrellaStand=o=>piece(o,to=>{const {r=76,h=520,color='#59636a',mat='iron',umbrellas=['#8f3f35','#33485a']}=o;if(mat==='wicker'){for(let k=0;k<Math.round(h/13);k++)to({color:shade(color,k%2?-.08:.05),mat},ring([0,0,7+k*13],r-7,7.2,[0,0,1],32))}else to({color,mat},lathe(0,0,[[0,0],[r*.9,0],[r*.92,8],[r*.88,14],[r*.94,h-14],[r,h-10],[r,h],[r-6,h],[r-8,h-14],[r*.86,20],[0,18]],40));if(mat!=='wicker')to(M.brass,ring([0,0,h*.8],r*.935,2.6,[0,0,1],40),ring([0,0,h*.16],r*.9,2.6,[0,0,1],40));umbrellas.forEach((c,k)=>umbrellaParts(to,mul(mul(move((k?1:-1)*r*.3,(k?-1:1)*r*.2,20),turnZ(k*140+20)),turnY(k?-5:6)),h*1.55-k*40,c))})
/** A front door leaf: x -w/2..w/2, room face at y=0, thickness t to +y. top: 'panels','glazed','arch' (three small panes); slot: height of a letter slot or 0 (a gap 290 x 44 stays open there). hinge: side of the hinges (-1 or 1). */
function leafParts(to,o){
 const {w=840,h=2040,t=44,color='#3f5a47',top='arch',slot=0,hinge=-1,metal='brass',view='street',knob=false,kick=true}=o,m=metal==='brass'?M.brass:metal==='black'?M.iron:M.steel,c={color,mat:'gloss',rough:.38},d={color:shade(color,-.07),mat:'gloss',rough:.42},W=w/2,s=108
 const cell=[],pane=[];if(top==='panels')cell.push([1420,1900]);else pane.push(top==='glazed'?[1110,1900]:[1560,1900])
 const lowTop=top==='glazed'?960:1400,midA=slot?slot-95:top==='glazed'?800:820,midB=slot?slot+95:top==='glazed'?960:950;cell.push([210,midA]);if(lowTop-midB>220)cell.push([midB,lowTop])
 const rows=[...cell.map(r=>[...r,0]),...pane.map(r=>[...r,1])].sort((a,b)=>a[0]-b[0]);const cut=slot?[[-146,slot-22,146,slot+22]]:[]
 const slab=(x0,x1,z0,z1)=>{for(const [a,b,e,f] of cut)if(a<x1&&e>x0&&b<z1&&f>z0){const l=[];if(b>z0)l.push(box([x0,0,z0],[x1,t,b]));if(z1>f)l.push(box([x0,0,f],[x1,t,z1]));if(a>x0)l.push(box([x0,0,b],[a,t,f]));if(e<x1)l.push(box([e,0,b],[x1,t,f]));return l}return [box([x0,0,z0],[x1,t,z1])]}
 to(c,slab(-W,-W+s,4,h),slab(W-s,W,4,h));let z=4;for(const [a,b] of [...rows,[h,h]]){to(c,slab(-W+s,W-s,z,a));z=b}
 for(const [a,b,g] of rows){const cols=g&&top==='arch'?[[-W+s,-W+s+(w-2*s)/3],[-(w-2*s)/6,(w-2*s)/6],[W-s-(w-2*s)/3,W-s]]:g?[[-W+s,W-s]]:[[-W+s,-26],[26,W-s]];for(let k=0;k<cols.length-1;k++)to(c,box([cols[k][1],0,a],[cols[k+1][0],t,b]))
  for(const [x0,x1] of cols){if(g){const l=[];DECOR.outside((mm,...q)=>l.push([mm,q]),x1-x0,b-a,view,o.seed||4);for(const [mm,q] of l)to(mm,q.map(v=>moved(v,[1,0,0,0,0,.14,0,0,0,0,1,0,x0,8,a,1])));if(top==='glazed')to(c,box([-9,3,a],[9,26,b]),box([x0,3,(a+b)/2-9],[x1,26,(a+b)/2+9]))}
   else{to(d,box([x0,12,a],[x1,t-8,b]));to(c,roundBox([x0+36,4,a+36],[x1-36,t-4,b-36],7,1))}
   const f=11;to(d,box([x0,-3,a-f+f],[x1,12,a+f]),box([x0,-3,b-f],[x1,12,b]),box([x0,-3,a],[x0+f,12,b]),box([x1-f,-3,a],[x1,12,b]))}}
 const hx=-hinge*(W-56);if(kick)to(m,box([-W+30,-2.4,40],[W-30,0,160]),...[-W+42,W-42].flatMap(x=>[52,148].map(y=>cushion([x,-2.6,y],[4,1.4,4],1,1,6))))
 to(m,roundBox([hx-21,-7,930],[hx+21,0,1130],6,2));if(knob)to(m,moved(lathe(0,0,[[0,-2],[14,-2],[12,24],[30,40],[33,54],[26,66],[0,70]],24),mul(move(hx,0,1040),turnX(90))));else to(m,cylinder([hx,0,1040],[hx,-48,1040],9,14),tube([[hx,-46,1040],[hx+hinge*20,-54,1040],[hx+hinge*118,-54,1040]],9,10))
 to(m,moved(lathe(0,0,[[0,0],[13,0],[13,5],[0,6]],18),mul(move(hx,-6,965),turnX(90))));to(M.black,box([hx-1.6,-12.6,956],[hx+1.6,-12,974]))
 to(m,moved(lathe(0,0,[[0,0],[27,0],[27,8],[20,14],[0,14]],22),mul(move(hx,0,1240),turnX(90))),roundBox([hx-5,-30,1222],[hx+5,-12,1258],4,2))   // the upper lock with its turning knob
 if(top!=='glazed')to(m,moved(lathe(0,0,[[5,8],[5,0],[13,0],[13,4],[7,7]],16),mul(move(0,0,1500),turnX(90))))
 to(m,...[240,1020,1800].map(z=>cylinder([hinge*W,-6,z-50],[hinge*W,-6,z+50],8,10)))
 if(slot){const F=(x0,z0,x1,z1)=>roundBox([x0,-9,z0],[x1,0,z1],2.5,1);to(m,F(-166,slot+20,166,slot+42),F(-166,slot-42,166,slot-20),F(-166,slot-42,-145,slot+42),F(145,slot-42,166,slot+42),...[-156,156].map(x=>cushion([x,-10,slot],[4,2,4],1,1,6)))}
}
/** Casing and threshold of a front door in a wall (room side), for an opening w x h. */
const casing=(to,w,h,o={})=>{const W=w/2,c=o.color?{color:o.color,mat:'gloss',rough:.42}:M.trim;to(c,...[-1,1].flatMap(s=>{const a=s<0?-W-86:W,b=s<0?-W:W+86;return [roundBox([a,-16,0],[b,0,h],4,1),roundBox(s<0?[a,-26,0]:[b-18,-26,0],s<0?[a+18,0,h+68]:[b,0,h+68],4,1),roundBox(s<0?[b-14,-22,0]:[a,-22,0],s<0?[b,0,h]:[a+14,0,h],3,1),roundBox([a-6,-30,0],[b+6,0,150],4,1)]}),roundBox([-W-86,-16,h],[W+86,0,h+86],4,1),roundBox([-W-96,-44,h+86],[W+96,0,h+108],5,2),roundBox([-W-14,-22,h],[W+14,0,h+14],3,1),box([-W-2,0,0],[-W+16,(o.deep||60),h]),box([W-16,0,0],[W+2,(o.deep||60),h]),box([-W,0,h-16],[W,(o.deep||60),h]))
 if(o.sill!==false)to(wood('#8a6844',X),roundBox([-W+16,-14,0],[W-16,(o.deep||60),o.sill||6],3,1))}
/** A door mat of coir with a dark border, top at z=h. */
function doormat(o){
 const {x0,y0,x1,y1,h=8,color='#a07c4e',border='#4a3a2a',seed=4,n=5200}=o,q=randoms(seed),B=[[],[],[]],w=x1-x0,d=y1-y0,e=Math.min(w,d)*.085
 return piece({cast:false},to=>{to({color:'#2b2724',mat:'rubber'},roundBox([x0,y0,0],[x1,y1,h-2.5],3,2));to({color:shade(color,-.32),mat:'carpet'},box([x0+3,y0+3,h-3.4],[x1-3,y1-3,h-1.8]))
  const P=[[],[],[]];for(let k=0;k<n;k++){const x=x0+4+q()*(w-8),y=y0+4+q()*(d-8),i=Math.min(x-x0,x1-x,y-y0,y1-y),c=i<e||(i>e*1.5&&i<e*1.75)?2:q()<.5?0:1,a=q()*7,r=3.2+q()*2.2,l=(q()-.5)*7,g=P[c];g.push(x-r*Math.cos(a),y-r*Math.sin(a),h-4,x+r*Math.cos(a),y+r*Math.sin(a),h-4,x+l,y+(q()-.5)*7,h+q()*1.4)}
  P.forEach((p,c)=>to({color:[color,shade(color,.16),border][c],mat:'cotton',rough:1},{p,i:[...Array(p.length/3).keys()]}))})
}
// ---- small things of a hall
const keyShape=(to,T,c='#c9ab63')=>to(c==='steel'?M.steel:M.brass,moved(merge([ring([0,0,0],9,2.6,[0,0,1],16),roundBox([8,-2.6,-1.2],[44,2.6,1.2],1,1),box([30,2,-1],[34,8,1]),box([37,2,-1],[41,7,1])]),T))
const keyBowl=o=>piece(o,to=>{const {r=88,h=46,color='#7f9a92'}=o;to({color,mat:'ceramic'},lathe(0,0,[[0,0],[r*.45,0],[r*.48,5],[r*.8,h*.4],[r,h-2],[r-2,h],[r-5,h-2],[r*.72,h*.42],[0,10]],36));to(M.steel,ring([14,6,20],15,1.3,[.3,.2,1],20));keyShape(to,mul(mul(move(-6,-14,21),turnZ(200)),turnX(9)));keyShape(to,mul(mul(move(8,-20,24),turnZ(250)),turnX(-10)),'steel');to({color:'#c9553f',mat:'leather'},moved(roundBox([-10,-16,-2],[10,16,2],2,1),mul(move(40,24,30),turnY(-22))))})
/** Envelope lying flat, L x W, t thick, front up: stamp, postmark, grey address lines, window or not. */
const envelopeParts=(L,W,t,o={})=>parts(to=>{const {paper='#f4f1e8',stamp='#b8443a',window:win=false,seed=1}=o,A=L/2,B=W/2,q=randoms(seed),f=(x0,y0,x1,y1,h=.25)=>box([x0,y0,t-.1],[x1,y1,t+h]),ink={color:'#6a7078',mat:'print'}
 to({color:paper,mat:'paper'},roundBox([-A,-B,-t],[A,B,t],.6,1));const flap=(s,z)=>{const p=[-A+1.5,B-1,z,A-1.5,B-1,z,0,-B*.10,z],i=s>0?[0,2,1]:[0,1,2];return {p,i}};to({color:shade(paper,-.07),mat:'paper'},flap(-1,-t-.3),{p:[-A+1,-B+1,-t-.18,A-1,-B+1,-t-.18,0,B*.12,-t-.18],i:[0,1,2]})
 to({color:shade(paper,-.22),mat:'paper'},...[[[-A+2,B-2],[0,-B*.10]],[[A-2,B-2],[0,-B*.10]]].map(([a,b])=>tube([[...a,-t-.3],[...b,-t-.3]],.35,4)))
 if(win){to({color:'#dfe7ea',mat:'glass',rough:.2},f(-A+22,-B*.55,-A+22+L*.42,B*.05,.15));for(let k=0;k<4;k++)to(ink,f(-A+30,-B*.02-k*7-2,-A+30+L*(.22+.12*q()),-B*.02-k*7,.3))}else for(let k=0;k<4;k++)to(ink,f(A*.02,B*.02-k*8-2.2,A*.02+L*(.22+.14*q())*(k===3?.7:1),B*.02-k*8,.2))
 for(let k=0;k<2;k++)to({color:'#a2a7ab',mat:'print'},f(-A+9,B-13-k*6,-A+9+L*(.13+.05*k),B-11.4-k*6,.2))
 if(stamp){const x=A-31,y=B-33,p=[];for(let k=0;k<6;k++)p.push(cylinder([x+2+k*3.8,y,t],[x+2+k*3.8,y,t+.3],1.5,6),cylinder([x+2+k*3.8,y+25,t],[x+2+k*3.8,y+25,t+.3],1.5,6));to({color:'#fbf9f2',mat:'paper'},f(x,y,x+23,y+25,.3),p);to({color:stamp,mat:'print'},f(x+2.6,y+2.6,x+20.4,y+22.4,.45));to({color:blend(stamp,'#ffffff',.65),mat:'print'},moved(cylinder([0,0,0],[0,0,.6],5.5,14),move(x+11,y+14,t)),f(x+5,y+4.6,x+18,y+7,.6));const w=[];for(let k=0;k<4;k++)w.push(tube([...Array(9)].map((_,j)=>[x-26+j*4.4,y+5+k*4.4+1.3*Math.sin(j*1.5),t+.6]),.4,4));to({color:'#4d545c',mat:'print'},w,ring([x-30,y+13,t+.45],9,.45,[0,0,1],22),ring([x-30,y+13,t+.45],6.4,.35,[0,0,1],18))}})
/** A cardboard parcel w x d x h standing on the floor: tape, label with grey lines and bars, seams. */
const parcel=o=>piece(o,to=>{const {w=300,d=220,h=160,color='#c69c69',seed=1}=o,q=randoms(seed),W=w/2,E=d/2;to({color,mat:'paper'},roundBox([-W,-E,0],[W,E,h],3.5,2));to({color:shade(color,-.4),mat:'paper'},box([-W+2,-.6,h-.4],[W-2,.6,h+.25]),box([-W-.25,-.5,h-52],[-W+1,.5,h]),box([W-1,-.5,h-52],[W+.25,.5,h]));const tp={color:'#d9bd8c',mat:'gloss',rough:.22};to(tp,box([-W-.6,-24,h-1],[W+.6,24,h+.6]),box([-W-.7,-24,h-60],[-W,24,h]),box([W,-24,h-60],[W+.7,24,h]));const lx=-W+w*.1,ly=E*.18,lw=w*.42,ld=Math.min(E*.75,100);to({color:'#fbfaf6',mat:'print'},moved(box([0,0,0],[lw,ld,.9]),mul(move(lx,ly-E*.9+0,h),turnZ(3))));const L=[];for(let k=0;k<4;k++)L.push(box([8,ld-16-k*9,.8],[8+lw*(.35+.25*q()),ld-13-k*9,1.2]));to({color:'#5a6068',mat:'print'},...L.map(g=>moved(g,mul(move(lx,ly-E*.9,h),turnZ(3)))));const bars=[];let x=lw*.52;while(x<lw-8){const t=1+q()*2.6;bars.push(box([x,8,.8],[x+t,ld*.45,1.2]));x+=t+1.4+q()*2}to({color:'#23272b',mat:'print'},...bars.map(g=>moved(g,mul(move(lx,ly-E*.9,h),turnZ(3)))));to({color:'#7c5a34',mat:'print'},...[0,1].map(k=>moved(merge([box([-1.8,0,-14],[1.8,.6,12]),{p:[-9,.3,10,9,.3,10,0,.3,24],i:[0,1,2]}]),move(W*.55+k*26,-E-.5,h*.62))))})
/** A dog's lead with a leather loop on a hook. */
const lead=o=>piece({cast:false,...o},to=>{const {color='#b8503a',len=640}=o,P=[];for(let k=0;k<=30;k++){const u=k/30;P.push([Math.sin(u*Math.PI*2)*(26+22*u),-22-5*Math.sin(u*9),8-len*Math.sin(u*Math.PI)*(.96+.04*Math.sin(u*7))])}to({color,mat:'cotton'},tube(P,5.2,8));to({color:shade(color,-.4),mat:'leather'},tube([[-20,-24,-60],[-14,-23,-10],[0,-20,10],[14,-23,-10],[20,-24,-60]],6.4,8));to(M.brass,ring([0,-24,-len*.985],11,2.6,[0,1,0],16),tube([[0,-24,-len*.985-10],[0,-24,-len*.985-34],[9,-24,-len*.985-44],[12,-24,-len*.985-30],[3,-24,-len*.985-22]],3,7))})
const dogBowl=o=>piece(o,to=>{const {r=95,h=62,fill='#8a5a34',color='#c4684f'}=o,q=randoms(3);to({color,mat:'ceramic'},lathe(0,0,[[0,0],[r,0],[r+3,5],[r*.86,h-4],[r*.84,h],[r*.78,h],[r*.70,h*.34],[0,h*.3]],40));if(fill==='water')to({color:'#b9d3da',mat:'glass'},disc(0,0,h*.72,r*.76,36));else{const K=[];for(let k=0;k<70;k++){const a=k*2.4,s=Math.sqrt(k/70)*r*.68;K.push(moved(cushion([0,0,0],[8.5,8.5,5],.9,1,5),mul(mul(move(Math.cos(a)*s,Math.sin(a)*s,h*.62+q()*9-s*.08),turnX(q()*60-30)),turnY(q()*60-30))))}to({color:fill,mat:'soil',scale:.4},K)}})
/** A bench for shoes: seat board top at h, w x d. shelf: height of the slatted shelf's top or 0. cushion: colour or null. closed: a box with flap doors down to z0. */
function bench(o){
 const {w=900,d=320,h=440,color='#b98a5c',shelf=0,cushion:pad=null,closed=false,mat='oak',side=24,seat=30}=o
 return piece(o,to=>{to(wood(color,X,mat),roundBox([-w/2,-d/2,h-seat],[w/2,d/2,h],7,2))
  if(closed){const n=o.n||3,z0=o.z0||50,cw=(w-2*side)/n;to(wood(color,Z,mat),...[-1,1].map(s=>box([s<0?-w/2+4:w/2-4-side,-d/2+8,0],[s<0?-w/2+4+side:w/2-4,d/2,h-seat])));to(wood(shade(color,-.3),X,mat),box([-w/2+side,-d/2+22,z0-8],[w/2-side,d/2,h-seat]));to(M.black,box([-w/2+side,-d/2+46,0],[w/2-side,d/2,z0]));for(let k=0;k<n;k++){const a=-w/2+side+k*cw+4,b=a+cw-8,f=wood(shade(color,.07),X,mat);to(f,roundBox([a,-d/2+2,z0],[b,-d/2+20,h-seat-8],3,1));to(wood(shade(color,-.12),X,mat),...[...Array(7)].map((_,j)=>roundBox([a+34,-d/2-2,z0+44+j*(h-seat-z0-110)/6],[b-34,-d/2+4,z0+60+j*(h-seat-z0-110)/6],2,1)));to(M.iron,...[(a+b)/2].map(x=>tube([[x-40,-d/2+2,h-seat-32],[x-38,-d/2-18,h-seat-32],[x+38,-d/2-18,h-seat-32],[x+40,-d/2+2,h-seat-32]],4,8)))}}
  else{to(wood(shade(color,-.05),Z,mat),...[-1,1].map(s=>roundBox([s<0?-w/2+(o.inset||0):w/2-side-(o.inset||0),-d/2+4,0],[s<0?-w/2+side+(o.inset||0):w/2-(o.inset||0),d/2-4,h-seat],4,1)));to(wood(color,X,mat),box([-w/2+side,d/2-26,h-seat-70],[w/2-side,d/2-10,h-seat]));if(shelf){const n=5;for(let k=0;k<n;k++){const y=-d/2+14+(k+.5)*(d-28)/n;to(wood(shade(color,.04),X,mat),roundBox([-w/2+side,y-(d-28)/n/2+3,shelf-18],[w/2-side,y+(d-28)/n/2-3,shelf],3,1))}}}
  if(pad){const t=o.padT||46,n=o.pads||1,L=(w-24)/n;for(let k=0;k<n;k++){const a=-w/2+12+k*L+2,b=a+L-4;to({color:pad,mat:'linen'},puff([a,-d/2+8,h],[b,d/2-10,h+t],20,7,5+k,1.6));to({color:shade(pad,-.18),mat:'linen'},piping(a+3,-d/2+11,b-3,d/2-13,h+t-10,22,2.6),piping(a+3,-d/2+11,b-3,d/2-13,h+9,22,2.6));if(o.buttons!==false)for(let j=0;j<2;j++)to({color:shade(pad,-.25),mat:'linen'},cushion([a+L*(j?.70:.28),0,h+t+4],[9,9,3.5],1,1,8))}}
 })
}

// ================================================================ bath
/** Egg-shaped outline: a angle, w half width, f to the front (-y), b to the back. */
const egg=(a,w,f,b)=>{const c=Math.cos(a),s=Math.sin(a);return [w*Math.sign(c)*Math.pow(Math.abs(c),s>0?.8:.95),s<0?f*s:b*Math.pow(s,.75)]}
/** A toilet against the wall (y=0), facing -y. reach: front of the bowl from the wall, seat: top of the seat, cist: top of the cistern, lid 'down' or 'up'. */
function toilet(o){
 const {reach=568,seat=430,cist=786,w=182,cw=190,cd=182,lid='down',foot=108}=o,cy=-reach+w*1.32,F=reach+cy,P=M.porcelain
 return piece(o,to=>{
  const R=[[0,foot*.98,F*.60,-cy-40],[8,foot,F*.62,-cy-36],[60,foot*.95,F*.57,-cy-40],[seat*.36,foot*.94,F*.56,-cy-56],[seat*.66,w*.76,F*.77,-cy-94],[seat*.86,w*.965,F*.96,-cy-134],[seat-34,w*.99,F*.985,-cy-150]]
  const at_=(T,z)=>{let k=1;while(k<T.length-1&&T[k][0]<z)k++;const d=T[k][0]-T[k-1][0],t=clamp((z-T[k-1][0])/d,0,1),sl=(i,j)=>{if(i<1||i>T.length-2)return 0;const a=(T[i][j]-T[i-1][j])/(T[i][0]-T[i-1][0]),b=(T[i+1][j]-T[i][j])/(T[i+1][0]-T[i][0]);return a*b<=0?0:2*a*b/(a+b)};return T[k-1].map((v,j)=>j?(2*t*t*t-3*t*t+1)*v+(t*t*t-2*t*t+t)*d*sl(k-1,j)+(3*t*t-2*t*t*t)*T[k][j]+(t*t*t-t*t)*d*sl(k,j):lerp(v,T[k][j],t))}      // smooth, without overshooting
  to(P,loftF(36,48,(j,a)=>{const r=at_(R,j*(seat-34)),[x,y]=egg(a,r[1],r[2],r[3]);return [x,cy+y,r[0]]}))
  const B=[[1,1],[.99,1.02],[.80,.80],[.62,.60],[.42,.42],[.0,.0]],Bz=[seat-34,seat-31,seat-40,seat-120,seat-190,seat-215];to(P,loftF(5,48,(j,a)=>{const k=Math.round(j*5),[x,y]=egg(a,w*.985*B[k][0],F*.98*B[k][1],(-cy-150)*B[k][1]);return [x,cy+y,Bz[k]]}))
  to({color:'#c7dbe0',mat:'glass'},moved(lathe(0,0,[[w*.52,0],[0,0]],24),move(0,cy-10,seat-160)))
  // seat ring and lid
  const slab=(k0,z0,z1,inner,T)=>{const f=(k,z)=>a=>{const [x,y]=egg(a,w*1.02*k,F*1.01*k,(-cy-cd-34)*k);return [x,cy+y,z]},L=inner?[f(k0-.06,z0),f(k0,z0+4),f(k0,z1-6),f(k0-.03,z1-1),f(k0-.10,z1),f(inner+.06,z1-1),f(inner,z1-6),f(inner+.03,z0),f(k0-.06,z0)]:[f(.01,z0),f(k0-.05,z0),f(k0,z0+4),f(k0,z1-9),f(k0-.02,z1-4),f(k0-.07,z1-1),f(.5,z1+2),f(.01,z1+3)];let g=loftF(L.length-1,48,(j,a)=>L[Math.round(j*(L.length-1))](a));return T?moved(g,T):g}
  const S={color:'#fafaf6',mat:'plastic',rough:.2},hy=-cd-30;to(S,slab(1,seat-30,seat-12,.66));if(lid==='down')to(S,slab(1,seat-11,seat+4,0));else to(S,slab(1,seat-11,seat+4,0,mul(mul(move(0,hy,seat-6),turnX(-98)),move(0,-hy,-seat+6))))
  to(M.chrome,...[-1,1].flatMap(s=>[cylinder([s*78-16,hy+4,seat-8],[s*78+16,hy+4,seat-8],8,12),cylinder([s*78,hy+4,seat-34],[s*78,hy+4,seat-6],8,12)]))
  // cistern, lid, buttons, water pipe, caps on the screws
  const z0=seat-46;to(P,loftF(10,4*10,(j,a)=>{const t=j,h=lerp(z0,cist-34,t),k=.90+.10*Math.pow(t,.6),c=Math.cos(a),s=Math.sin(a),e=.16;return [cw*k*Math.sign(c)*Math.pow(Math.abs(c),e),-10-cd/2+(cd/2-6)*k*Math.sign(s)*Math.pow(Math.abs(s),e)*(s>0?1:1),h]}),roundBox([-cw*.86,-cd-4,seat-60],[cw*.86,-8,z0+30],26,4),roundBox([-cw-8,-cd-16,cist-36],[cw+8,-4,cist],14,4))
  to(M.chrome,moved(lathe(0,0,[[0,0],[27,0],[27,5],[24,7],[0,7]],28),move(0,-cd/2-8,cist)),tube([[-cw-2,-60,z0+60],[-cw-40,-60,z0+50],[-cw-46,-52,z0-130],[-cw-46,-4,z0-150]],6,9),moved(lathe(0,0,[[0,0],[22,0],[22,6],[8,10],[8,26],[0,26]],18),mul(move(-cw-46,0,z0-150),turnX(90))));to({color:'#9aa2a5',mat:'steel'},box([-1,-cd/2-34,cist+6.6],[1,-cd/2+18,cist+7.6]))
  to({color:'#e9eae6',mat:'plastic'},...[-1,1].map(s=>cushion([s*(foot+1),-reach*.44,30],[5,10,10],1,1,8)))
 })
}
/** A basin tap: at the foot of the tap, spout to -y. */
const tapParts=(to,T,k=1,m=M.chrome)=>{const p=g=>moved(g,T);to(m,p(lathe(0,0,[[0,0],[26*k,0],[26*k,5],[20*k,9],[17*k,20],[17*k,96*k],[14*k,104*k],[0,106*k]],24)),p(tube(curve([[0,-6,80*k],[0,-40*k,104*k],[0,-88*k,112*k],[0,-124*k,98*k],[0,-128*k,82*k]],5),10.5*k,12)),p(tube([[0,0,104*k],[0,4,122*k],[0,-54*k,146*k]],5.6*k,8)));to(M.black,p(cylinder([0,-128*k,80*k],[0,-128*k,82.4*k],7.5*k,12)))}
/** A washbasin moulded in one with its top, on a cabinet that hangs on the wall (y=0). w,d of the top; h its height, z0 the cabinet's lower edge. */
function vanity(o){
 const {w=620,d=430,h=830,z0=300,color='#a77f56',front=null,drawers=2,knob='steel',tap=true,mat='oak',side=16}=o,W=w/2,cy=-d*.53,rx=W*.72,ry=d*.335,F=front?{color:front,mat:'gloss',rough:.4}:wood(color,X,mat),V=front?F:wood(color,Z,mat)
 return piece(o,to=>{
  const dent=(x,y)=>{const r=Math.pow(Math.pow(Math.abs(x/rx),3)+Math.pow(Math.abs((y-cy)/ry),3),1/3);return r<1?-108*Math.pow(1-Math.pow(r,4),.8)-3:r<1.09?-3*soft((1.09-r)/.09):0},ax=(n,a,b)=>u=>lerp(a,b,u)
  to(M.porcelain,sheet(56,40,(u,v)=>{const x=lerp(-W+5,W-5,u),y=lerp(-d+5,0,v);return [x,y,h+dent(x,y)]}),(()=>{const r=[],L=[[-W,0],[-W,-d],[W,-d],[W,0]];const p=[],i=[];for(const [e,z] of [[5,h],[1.5,h-1.5],[0,h-5],[0,h-40],[6,h-42]])for(const [x,y] of L)p.push(x-Math.sign(x)*e,y<0?y+e:0,z);for(let j=0;j<4;j++)for(let k=0;k<3;k++){const a=j*4+k;i.push(a,a+4,a+5,a,a+5,a+1)}return {p,i}})())
  to(M.chrome,moved(lathe(0,0,[[24,0],[24,3],[17,3.5],[15,0],[0,-1]],24),move(0,cy,h-111)),moved(ring([0,0,0],10,2.4,[0,1,.4],16),move(0,cy+ry*.93,h-38)))
  if(tap)tapParts(to,move(0,-44,h),o.tapK||1)
  const cz=h-41,x0=-W+side,x1=W-side,y0=-d+18;to(V,box([x0,y0+6,z0],[x0+18,0,cz]),box([x1-18,y0+6,z0],[x1,0,cz]));to(F,box([x0,y0+6,z0],[x1,0,z0+18]));to(wood(shade(color,-.45),X,mat),box([x0+10,y0+18,z0+10],[x1-10,y0+22,cz]))
  for(let k=0;k<drawers;k++){const a=z0+k*(cz-z0)/drawers+2,b=z0+(k+1)*(cz-z0)/drawers-3;to(F,roundBox([x0,y0-12,a],[x1,y0+8,b],3,1));const m=knob==='brass'?M.brass:knob==='black'?M.iron:M.steel,z=b-40;to(m,tube([[-70,y0-12,z],[-70,y0-34,z],[70,y0-34,z],[70,y0-12,z]],4.6,8))}
  to(M.chrome,cylinder([0,cy,h-190],[0,cy,h-108],16,14))
 })
}
/** A towel over a bar: path over the top, front and back. to local: bar along x at the origin, front to -y. */
function towelOnBar(to,o={}){
 const {w=300,len=420,back=300,color='#c97f5d',band='#f0e6d4',r=12,x=0,seed=1}=o,L=len+back+r*3.1,G=(u,v,e=0)=>{const s=v*L,wob=(q)=>4.5*Math.sin(u*10+seed)*q+2.5*Math.sin(u*23+seed*2)*q;if(s<back)return [x+(u-.5)*w,r+3+e+wob((back-s)/back)*.5,-(back-s)];if(s>L-len){const q=(s-L+len)/len;return [x+(u-.5)*w*(1-.03*q),-r-3-e-wob(q)-6*q,-(s-L+len)]}const a=(s-back)/(L-len-back)*Math.PI;return [x+(u-.5)*w,Math.cos(a)*(r+3+e),Math.sin(a)*(r+3+e)]}
 const m={color,mat:'towel'};to(m,sheet(30,56,(u,v)=>G(u,v,4)),sheet(30,56,(u,v)=>G(1-u,v,-2)),sheet(30,1,(u,v)=>G(u,1,-2+6*v)),sheet(1,56,(u,v)=>G(0,v,-2+6*u)),sheet(1,56,(u,v)=>G(1,v,4-6*u)));const s0=1-46/L,b=(a,c)=>to({color:band,mat:'cotton'},sheet(30,2,(u,v)=>G(u,lerp(a,c,v),4.9)));if(band){b(s0-.040,s0-.026);b(s0-.019,s0-.013);b(s0-.006,s0+.008)}to({color:shade(color,-.12),mat:'cotton'},tube([...Array(16)].map((_,k)=>G(k/15,.9985,1)),4.2,6))
}
/** A bar with towels on the wall; at: the wall behind the middle of the bar. towels: [{x,w,len,color,band}] */
const towelRail=o=>piece({cast:false,...o},to=>{const {w=600,out=68,metal='chrome',towels=[]}=o,m=M[metal]||M.chrome;to(m,cylinder([-w/2,-out,0],[w/2,-out,0],8,14),...[-1,1].flatMap(s=>[cushion([s*w/2,-out,0],[11,11,11],1,1,10),cylinder([s*(w/2-14),0,0],[s*(w/2-14),-out,0],7,12),moved(lathe(0,0,[[0,0],[23,0],[23,5],[12,11],[0,11]],22),mul(move(s*(w/2-14),0,0),turnX(90)))]));for(const t of towels)towelOnBar((mm,...g)=>to(mm,g.flat(3).map(q=>moved(q,move(0,-out,0)))),t)})
/** Folded towels on a shelf: a pile w x d, front to -y, n pieces, with rounded folds at the front and woven borders. */
const towelStack=o=>piece(o,to=>{const {w=240,d=200,n=4,t=46,colors=['#7fa39a'],band=null,seed=1}=o,q=randoms(seed*31+7);for(let k=0;k<n;k++){const c=colors[k%colors.length],dx=(q()-.5)*7,a=(q()-.5)*2.4,W=w*(.97+.03*q())/2,z=k*t,T=mul(move(dx,(q()-.5)*6,z),turnZ(a)),S=(u,s,g=0)=>{const x=(u*2-1)*W,sag=2.2*Math.sin(u*7+k*2)+1.6*Math.sin(u*13+k);return [x,s[0],Math.max(.5,s[1]+(s[1]>t*.4?sag*(s[1]/t):0)+g)]}
   // cross-section: folded in three, the fold round at the front
   const prof=[];const lay=t/2-1.2;for(const [z0] of [[1],[1+lay+.8]]){for(let j=0;j<=10;j++){const an=(-90-j*18)*D;prof.push([-d/2+lay/2+Math.cos(an)*lay/2,z0+lay/2+Math.sin(an)*lay/2])}prof.push([-d/2+lay/2,z0+lay],[d/2-6,z0+lay+1])}
   const m={color:c,mat:'towel'};const rows=[[[d/2,1],...prof.slice(0,11),[d/2-2,1+lay]],[[d/2,1+lay+1],...prof.slice(13,24),[d/2-2,t-.4]]];for(const r of rows)to(m,moved(sheet(18,r.length-1,(u,v)=>S(u,r[Math.round(v*(r.length-1))])),T));for(const e of [0,1])to({color:shade(c,-.08),mat:'towel'},moved(merge(rows.map(r=>{const p=[],i=[];r.forEach(s=>p.push(...S(e,s)));for(let j=1;j<r.length-1;j++)i.push(0,j,j+1);return {p,i}})),T))
   if(band)to({color:band,mat:'cotton'},...[.30,.36].map(f=>moved(sheet(2,rows[1].length-1,(u,v)=>S(lerp(f,f+.03,u),rows[1][Math.round(v*(rows[1].length-1))].map((x,j)=>j?x+.9:x-1.0))),T)))}})
/** A bath mat with a deep pile, ribs and a flat border; top at z=h. */
const bathMat=o=>{const {x0,y0,x1,y1,h=12,color='#6f93a3',seed=5,rib=17}=o,q=randoms(seed);return piece({cast:false,...o,at:[0,0,0],turn:0},to=>{to({color:shade(color,-.12),mat:'towel'},roundBox([x0,y0,0],[x1,y1,h-3],5,3));const i=24,nx=Math.round((x1-x0-2*i)/6),ny=Math.round((y1-y0-2*i)/14),X0=x0+i,X1=x1-i,Y0=y0+i,Y1=y1-i;to({color,mat:'towel'},sheet(nx,ny,(u,v)=>{const x=lerp(X0,X1,u),y=lerp(Y0,Y1,v),e=Math.min(1,Math.min(u,1-u)*nx/2,Math.min(v,1-v)*ny/1.2);return [x,y,h-4.5+e*(1.6+2.6*Math.abs(Math.sin((x-X0)/rib*Math.PI)))+(e===1?q()*.7:0)]}));to({color:shade(color,.35),mat:'cotton'},...[[X0-9,Y0-9,X1+9,Y1+9]].flatMap(([a,b,c,d])=>[tube([[a,b,h-3.4],[c,b,h-3.4],[c,d,h-3.4],[a,d,h-3.4]],1.6,5,true)]))})}
/** A toilet roll about the x axis, middle at the origin, R radius, L length: layers of paper, core, the loose end. */
function rollParts(R=54,L=104,o={}){
 const H=L/2,h=o.hole||20,q=randoms(o.seed||2),turnedX=g=>moved(g,[0,0,-1,0,0,1,0,0,1,0,0,0,0,0,0,1]),paper={color:o.color||'#f8f6f0',mat:'towel',rough:1,scale:.7}
 return parts(to=>{const G=(r)=>loftF(1,56,()=>[0,0,0]);to({color:'#f8f6f0',mat:'cotton',scale:.8},turnedX(lathe(0,0,[[h+1,-H],[R-3,-H],[R-1,-H+1],[R,-H+3],[R,H-3],[R-1,H-1],[R-3,H],[h+1,H]],56)))
  const l=[];for(let r=h+4.5;r<R-2;r+=2.4)for(const s of [-1,1])l.push(turnedX(lathe(0,0,[[r-.35,s*(H+.25)],[r+.35+.3*q(),s*(H+.25)]],40)));to({color:'#dcd7cb',mat:'paper'},l)
  const d=[];for(const x of [-H*.33,H*.33])d.push(turnedX(lathe(0,0,[[R+.2,x-.5],[R+.2,x+.5]],48)));if(o.quilt!==false){const p=[],i=[];for(let a=0;a<26;a++)for(let k=-4;k<=4;k++){const an=(a+(k&1?.5:0))/26*2*Math.PI,x=k*L/10.4,s=2.0/R,o_=p.length/3;for(const [e,f] of [[-1.6,0],[0,-s],[1.6,0],[0,s]])p.push(x+e,Math.cos(an+f)*(R+.25),Math.sin(an+f)*(R+.25));i.push(o_,o_+1,o_+2,o_,o_+2,o_+3)}to({color:'#e2ddd1',mat:'cotton'},{p,i,n:normals(p,i)})}
  if(!o.flat){to({color:'#b08a5e',mat:'paper'},turnedX(lathe(0,0,[[h+2.2,-H-.35],[h-.1,-H-.35],[h-.1,H+.35],[h+2.2,H+.35],[h+2.2,-H-.35]],36)));to({color:'#8f6d47',mat:'paper'},tube([...Array(24)].map((_,k)=>{const a=k/23*2*Math.PI*1.4;return [-H+k/23*L,Math.cos(a)*(h-.4),Math.sin(a)*(h-.4)]}),.6,4))}
  if(o.tail!==false)to({color:'#fbfaf5',mat:'cotton',scale:.8},sheet(8,6,(u,v)=>{const a=(70+v*46)*D,r=R+.8+v*v*2.6;return [(u-.5)*L*.985,Math.cos(a)*r,Math.sin(a)*r]}))})
}
const roll=o=>{const l=rollParts(o.r||54,o.len||104,o);return piece(o,to=>into(to,l,o.up?mul(move(0,0,(o.len||104)/2),turnY(90)):move(0,0,o.r||54)))}
/** Bottles. kind 'pump','flat','round','spray','jug','tube'; h height, color, cap, label colour. Standing on z=0, label to -y. */
function bottle(o){
 const {kind='pump',h=180,r=h*.19,color='#e9e2d2',cap='#f4f2ec',label='#5f8f8a',mat='plastic'}=o,c={color,mat,rough:.3},k={color:cap,mat:'plastic',rough:.32},ex=kind==='flat'||kind==='jug'||kind==='tube'?.62:1,Z_=T=>loftF(T.length*4-4,28,(j,a)=>{const f=j*(T.length-1),i=Math.min(T.length-2,Math.floor(f)),t=f-i,A=T[Math.max(0,i-1)],B=T[i],C=T[i+1],E=T[Math.min(T.length-1,i+2)],cr=m=>.5*(2*B[m]+(C[m]-A[m])*t+(2*A[m]-5*B[m]+4*C[m]-E[m])*t*t+(3*B[m]-A[m]-3*C[m]+E[m])*t*t*t),q=Math.max(0,cr(0)),s=Math.sin(a),co=Math.cos(a),p=kind==='jug'?.6:.9;return [q*Math.sign(co)*Math.pow(Math.abs(co),p),q*ex*Math.sign(s)*Math.pow(Math.abs(s),p),cr(1)]})
 return piece(o,to=>{const b=kind==='spray'?.68:kind==='jug'?.80:.76,body=[[0,0],[r*.86,0],[r,h*.05],[r,h*.10],[r,h*(b-.20)],[r*.98,h*(b-.10)],[r*.66,h*(b-.02)],[r*.34,h*b],[r*.32,h*(b+.03)]];to(c,Z_(body),disc(0,0,h*(b+.03),r*.32,18))
  if(label){const L=(z0,z1,g,co,sp=1.05)=>to({color:co,mat:'print'},sheet(12,1,(u,v)=>{const a=(-90+(u-.5)*2*52*sp)*D,p=kind==='jug'?.6:.9,s=Math.sin(a),q=Math.cos(a);return [(r+g)*Math.sign(q)*Math.pow(Math.abs(q),p),(r*ex+g)*Math.sign(s)*Math.pow(Math.abs(s),p),h*lerp(z0,z1,v)]}));L(.14,b-.24,.5,label);L(.36,.43,.9,'#fbf9f2',.72);L(.27,.29,.9,blend(label,'#ffffff',.6),.5);L(.22,.24,.9,blend(label,'#ffffff',.6),.62)}
  const z=h*(b+.02);if(kind==='pump')to(k,lathe(0,0,[[0,z],[r*.42,z],[r*.42,z+h*.07],[r*.2,z+h*.085],[r*.12,z+h*.09],[r*.12,z+h*.17],[0,z+h*.17]],20),roundBox([-r*.22,-r*1.05,z+h*.16],[r*.22,r*.3,z+h*.205],r*.1,2),tube([[0,-r*.95,z+h*.18],[0,-r*1.08,z+h*.14]],r*.09,8))
  else if(kind==='spray')to(k,lathe(0,0,[[0,z],[r*.42,z],[r*.42,z+h*.08],[r*.3,z+h*.1],[0,z+h*.1]],18),roundBox([-r*.3,-r*1.0,z+h*.10],[r*.3,r*.75,z+h*.24],r*.2,3),roundBox([-r*.12,-r*.95,z-h*.02],[r*.12,-r*.70,z+h*.12],r*.1,2),cylinder([0,-r*1.0,z+h*.18],[0,-r*1.22,z+h*.18],r*.16,12))
  else if(kind==='jug')to(k,lathe(0,0,[[0,z],[r*.46,z],[r*.48,z+h*.02],[r*.44,z+h*.15],[0,z+h*.155]],24)),to(c,tube(curve([[r*.42,0,h*b],[r*1.0,0,h*(b+.06)],[r*1.22,0,h*(b-.12)],[r*1.0,0,h*(b-.34)]],6),r*.17,10));else to(k,lathe(0,0,[[0,z],[r*(kind==='round'?.42:.5),z],[r*(kind==='round'?.42:.5),z+h*.15],[r*.38,z+h*.165],[0,z+h*.165]],24))})
}
/** A pedal bin. */
const pedalBin=o=>piece(o,to=>{const {r=88,h=250,color='#c3c8ca',mat='steel'}=o;to({color,mat},lathe(0,0,[[0,14],[r-4,14],[r-1,18],[r-1,h*.78],[r-3,h*.79],[r-1,h*.80],[r,h*.84],[r*.97,h*.91],[r*.75,h*.975],[r*.4,h*.998],[0,h]],44));to(M.black,lathe(0,0,[[0,0],[r+2,0],[r+3,4],[r+3,12],[r-2,18],[0,18]],40),lathe(0,0,[[r+.6,h*.775],[r+.6,h*.80]],40),roundBox([-24,-r-26,3],[24,-r+6,12],4,2),roundBox([-20,r-8,h*.74],[20,r+7,h*.86],4,2))})
/** Bathroom scales, x0,y0..x1,y1 between z0 and h. */
const scales=o=>piece(o,to=>{const {w=290,d=290,h=42,color='#f2f3f1'}=o,W=w/2,E=d/2;to({color,mat:'gloss',rough:.16},roundBox([-W,-E,14],[W,E,h],11,3));to(M.steel,roundBox([-W+3,-E+3,10],[W-3,E-3,17],5,2));to(M.black,...[-1,1].flatMap(a=>[-1,1].map(b=>cylinder([a*(W-34),b*(E-34),0],[a*(W-34),b*(E-34),12],15,14))),roundBox([-48,E-76,h-3],[48,E-34,h+.8],3,2));const S=[],seg=(x,on)=>{const z=h+.9,y=E-68,p=[[2,0,12,2],[2,12,12,14],[2,24,12,26],[0,2,2,12],[12,2,14,12],[0,14,2,24],[12,14,14,24]];on.forEach(k=>{const [a,b,c,d_]=p[k];S.push(box([x+a,y+b,z-.4],[x+c,y+d_,z+.25]))})};seg(-34,[0,1,2,3,4,5,6]);seg(-14,[0,1,2,3,4,5,6]);seg(12,[0,2,3,4,5,6]);to({color:'#9fd8c8',mat:'flat',emit:.6},S,box([3,E-68,h+.5],[5.4,E-65.6,h+1.1]));const g=[];for(const s of [-1,1])for(let k=0;k<4;k++)g.push(roundBox([s*W*.52-26,-E+44+k*36,h-.6],[s*W*.52+26,-E+60+k*36,h+.7],1.5,1));to({color:'#d3d7d5',mat:'rubber'},g)})
/** Shower on the wall (y=0): mixer at height 0 of `at`, riser rail, hand shower with hose, big head on an arm at height up. */
const showerSet=o=>piece({cast:false,...o},to=>{const {up=900,arm=330,head=115}=o,C=M.chrome;to(C,roundBox([-130,-62,-24],[130,-22,24],20,4),...[-1,1].flatMap(s=>[cylinder([s*75,0,0],[s*75,-40,0],14,14),moved(lathe(0,0,[[0,0],[29,0],[29,6],[14,12],[0,12]],22),mul(move(s*75,0,0),turnX(90))),moved(lathe(0,0,[[0,0],[23,0],[25,6],[25,34],[21,42],[0,42]],10),mul(move(s*130,-42,0),turnY(s*90)))]),cylinder([0,-42,24],[0,-42,up-40],10,14),tube(curve([[0,-42,up-50],[0,-46,up-10],[0,-90,up],[0,-arm,up]],6),10,12),cylinder([0,-42,up*.52],[0,0,up*.52],7,10),cylinder([0,-arm,up-26],[0,-arm,up],13,14),moved(lathe(0,0,[[0,0],[head,0],[head+2,4],[head,12],[head*.3,18],[0,20]],44),move(0,-arm,up-44)));const h=[];for(let r=18;r<head-8;r+=17)for(let k=0;k<r/2.7;k++){const a=k/(r/2.7)*7;h.push(cylinder([r*Math.cos(a),-arm+r*Math.sin(a),up-46.5],[r*Math.cos(a),-arm+r*Math.sin(a),up-44],2.2,5))}to({color:'#5a6266',mat:'rubber'},h);const z=up*.38;to(C,roundBox([-16,-74,z-18],[16,-30,z+18],7,2),tube(curve([[0,-66,z-90],[0,-74,z],[0,-92,z+70],[0,-112,z+92]],5),11,10),moved(lathe(0,0,[[0,0],[44,0],[46,5],[40,14],[0,20]],28),mul(move(0,-116,z+98),turnX(48))));to({color:'#b5babd',mat:'steel'},tube(curve([[0,-66,z-88],[28,-70,z-190],[86,-70,-150],[40,-66,-230],[8,-56,-100],[0,-50,-22]],9),6.5,8))})
/** A shower curtain on a rail along +x from the origin (rail's height), gathered over `w`; folds n; hem at drop. */
const curtain=o=>piece(o,to=>{const {w=260,drop=1880,color='#8fb4bd',band=null,n=9,depth=30,rail=0}=o,F=(u,v)=>{const a=u*n*2*Math.PI,d=depth*(.55+.45*soft(v*5))*(1+.12*Math.sin(u*31));return [u*w+6*Math.sin(a*2+1)*v,d*Math.sin(a+.35*Math.sin(v*4))+6*Math.sin(v*3+u*5)*v,-34-v*(drop-34)]};to({color,mat:'linen'},sheet(n*12,18,F));if(band)for(const [a,b] of [[.80,.86],[.88,.90]])to({color:band,mat:'linen'},sheet(n*12,2,(u,v)=>{const p=F(u,lerp(a,b,v)),e=F(u+.002,lerp(a,b,v)),t=norm(sub(e,p));return [p[0]-t[1]*1.6,p[1]+t[0]*1.6,p[2]]}),sheet(n*12,2,(u,v)=>{const p=F(u,lerp(a,b,v)),e=F(u+.002,lerp(a,b,v)),t=norm(sub(e,p));return [p[0]+t[1]*1.6,p[1]-t[0]*1.6,p[2]]}));const R=[];for(let k=0;k<=n;k++)R.push(ring([clamp(k/n,.01,.99)*w,0,-6],19,2.2,[1,0,.2*Math.sin(k*3)],16));to(M.chrome,R)})
/** Wall tiles on a wall (its surface y=0, facing -y, x from 0 to w), rows from z0 to z1. pattern 'square','metro' (half offset),'stack'; b: second colour now and then; trim: colour of the top strip. holes: [x0,z0,x1,z1] left free. */
const wallTiles=o=>piece({cast:false,...o},to=>{const {w,z0=0,z1=1100,tw=150,th=o.tw||150,color='#eef3f1',b=null,share=.2,grout='#c9ccc8',pattern='square',trim=null,seed=3,gap=3,t=8,holes=[],vary=.03}=o,q=randoms(seed),T=[-1,0,1].map(k=>shade(color,k*vary)),A=[[],[],[]],B=[];to({color:grout,mat:'concrete'},box([0,-t+2.4,z0],[w,0,z1]));let j=0
 for(let z=z0;z<z1-6;z+=th,j++)for(let x=pattern==='metro'&&j%2?-tw/2:0;x<w-3;x+=tw){const x0=Math.max(0,x)+gap/2,x1=Math.min(w,x+tw)-gap/2,c=z+gap/2,d=Math.min(z1,z+th)-gap/2;if(x1-x0<5||holes.some(h=>x0<h[2]&&x1>h[0]&&c<h[3]&&d>h[1]))continue;const e=2.2,p=[];for(const [y,k] of [[-t+2.6,0],[-t,e]])for(const [a,f] of [[x0+k,c+k],[x1-k,c+k],[x1-k,d-k],[x0+k,d-k]])p.push(a,y,f);const g={p,i:[4,5,6,4,6,7,0,1,5,0,5,4,1,2,6,1,6,5,2,3,7,2,7,6,3,0,4,3,4,7]};(b&&q()<share?B:A[Math.floor(q()*3)]).push(g)}
 A.forEach((g,k)=>g.length&&to({color:T[k],mat:'tile',rough:.14},facet(merge(g))));if(B.length)to({color:b,mat:'tile',rough:.14},facet(merge(B)));if(trim)to({color:trim,mat:'ceramic'},roundBox([0,-t-7,z1],[w,0,z1+22],6,2))})
/** Toothbrushes in a cup. */
const brushCup=o=>piece(o,to=>{to({color:o.color||'#dfe5e2',mat:'ceramic'},lathe(0,0,[[0,0],[29,0],[32,5],[34,94],[31,94],[29,8],[0,8]],28));[['#d97a5a',10,20],['#4f8a90',-12,150]].forEach(([c,a,z],k)=>{const T=mul(mul(move(k*10-5,0,9),turnZ(z)),turnY(a));to({color:c,mat:'plastic'},moved(roundBox([-3.4,-2.6,0],[3.4,2.6,172],2.4,2),T));to({color:'#f7f7f2',mat:'cotton'},moved(roundBox([-4.4,2,140],[4.4,13,170],1.5,1),T))})})
const soapDish=o=>piece(o,to=>{to({color:o.dish||'#dfe5e2',mat:'ceramic'},lathe(0,0,[[0,0],[42,0],[56,10],[60,16],[56,17],[40,7],[0,6]],32));to({color:o.color||'#e7b98f',mat:'gloss',rough:.5},cushion([0,0,18],[37,25,12],.7,.8,14))})

// ================================================================ laundry
/** Crumpled cloth: a lump with folds, radii rx, ry, rz. */
const crumple=(c,r,seed=1,n=30)=>{const q=randoms(seed),A=[...Array(7)].map(()=>[q()*2-1,q()*2-1,q()*2-1,3+q()*5,q()*6]);const p=[],i=[];for(let a=0;a<=n;a++)for(let b=0;b<=2*n;b++){const t=a/n*Math.PI,f=b/n*Math.PI,x=Math.sin(t)*Math.cos(f),y=Math.sin(t)*Math.sin(f),z=Math.cos(t);let k=0;for(const [u,v,w,s,h] of A)k+=1-Math.pow(Math.abs(Math.sin((u*x+v*y+w*z)*s+h+.5*Math.sin(x*4+y*3+h))),.6);const m=.80+.075*k;p.push(c[0]+x*r[0]*m,c[1]+y*r[1]*m,c[2]+z*r[2]*m)}for(let a=0;a<n;a++)for(let b=0;b<2*n;b++){const j=a*(2*n+1)+b,k=j+2*n+1;i.push(j,k,j+1,j+1,k,k+1)}return {p,i,n:normals(p,i,true)}}
/** A front-loading washing machine: x -w/2..w/2, front at y=0, back at y=d. */
function washer(o){
 const {w=600,d=560,h=850,color='#f4f4f0',load=['#c97f5d','#e9e2d2','#5f7f98']}=o,W=w/2,cz=h*.46,R=w*.275
 return piece(o,to=>{const B={color,mat:'gloss',rough:.26},g={color:shade(color,-.07),mat:'gloss',rough:.3},pz=h-128
  to(B,box([-W+4,6,18],[-W+14,d,h-26]),box([W-14,6,18],[W-4,d,h-26]),box([-W+4,d-10,18],[W-4,d,h-26]),roundBox([-W,-4,h-30],[W,d,h],7,2))
  // the front with a round hole
  const hole=R+16,N=64,p=[],i=[];for(let k=0;k<=N;k++){const a=k/N*2*Math.PI,c=Math.cos(a),s=Math.sin(a),m=Math.min((W-4)/Math.max(1e-6,Math.abs(c)),(s>0?pz-4-cz:cz-92)/Math.max(1e-6,Math.abs(s)));p.push(hole*c,0,cz+hole*s,m*c,0,cz+m*s);if(k)i.push(2*k-2,2*k-1,2*k+1,2*k-2,2*k+1,2*k)}for(const [sx,sz] of [[-1,-1],[1,-1],[1,1],[-1,1]]){const o_=p.length/3,x=sx*(W-4),z=sz>0?pz-4:92;let b1=null;p.push(x,0,z);let best=[[9e9,0],[9e9,0]];for(let k=0;k<N;k++){const q=2*k+1,X_=p[3*q],Z__=p[3*q+2];const dd=Math.hypot(X_-x,Z__-z);if(Math.abs(X_-x)<.5&&dd<best[0][0])best[0]=[dd,q];if(Math.abs(Z__-z)<.5&&dd<best[1][0])best[1]=[dd,q]}i.push(o_,best[0][1],best[1][1])}
  to(B,facet({p,i}),box([-W+4,-.01,92],[-W+5,8,pz]),box([W-5,-.01,92],[W-4,8,pz]));to(g,roundBox([-W+4,-3,20],[W-4,8,88],4,1),roundBox([W-140,-6,32],[W-48,0,76],5,2));to(M.black,...[-1,1].map(s=>cylinder([s*(W-50),60,0],[s*(W-50),60,20],20,14)),box([-W+4,-.4,88.6],[W-4,1,91.6]),box([-W+4,-.4,pz-3.4],[W-4,1,pz-.6]))
  // the control strip
  to(B,roundBox([-W+4,-7,pz],[W-4,10,h-30],5,2));to(g,roundBox([-W+16,-12,pz+14],[-W+176,-4,h-44],5,2));to(M.black,roundBox([-W+80,-13.4,pz+22],[-W+164,-10,pz+30],2,1),box([40,-8.4,pz+22],[W-28,-6.4,h-52]))
  to(M.chrome,moved(lathe(0,0,[[0,0],[34,0],[34,4],[27,7],[26,24],[22,28],[0,28]],36),mul(move(-20,-7,(pz+h-30)/2),turnX(90))));to(M.black,box([-21.4,-36,(pz+h-30)/2+6],[-18.6,-34.4,(pz+h-30)/2+24]));const m=[];for(let k=0;k<12;k++){const a=k*30*D;m.push(moved(box([-1,-.4,40],[1,.6,45]),mul(move(-20,-7.4,(pz+h-30)/2),turnY(k*30))))}to({color:'#8b9296',mat:'plastic'},m)
  const dz=pz+36,S=[];[[0,6],[14,6],[36,6],[50,6]].forEach(([x])=>S.push(box([60+x,-9,dz],[70+x,-8.2,dz+2]),box([60+x,-9,dz+10],[70+x,-8.2,dz+12]),box([60+x,-9,dz+20],[70+x,-8.2,dz+22]),box([68+x,-9,dz],[70+x,-8.2,dz+22])));to({color:'#ff9a5a',mat:'flat',emit:.7},S,box([87,-9,dz+5],[89,-8.2,dz+7]),box([87,-9,dz+14],[89,-8.2,dz+16]));to(B,...[0,1,2].map(k=>roundBox([W-128+k*32,-12,dz-6],[W-106+k*32,-8,dz+8],3,1)))
  // drum, washing in it, seal, door ring
  const T=mul(move(0,0,cz),turnX(-90)),ro=(q,s=52)=>moved(lathe(0,0,q,s),T);to({color:'#9aa2a6',mat:'steel'},ro([[R-6,10],[R-4,60],[R+6,230],[0,232]]));const H=[];for(let k=0;k<20;k++)for(let j=0;j<5;j++){const a=(k+j%2*.5)/20*2*Math.PI;H.push(cylinder([Math.cos(a)*(R-5.5),70+j*34,cz+Math.sin(a)*(R-5.5)],[Math.cos(a)*(R-8),70+j*34,cz+Math.sin(a)*(R-8)],4.4,6))}to({color:'#3f474c',mat:'iron'},H)
  load.forEach((c,k)=>to({color:c,mat:k%2?'towel':'cloth'},crumple([[-R*.36,95,cz-R*.52],[R*.34,85,cz-R*.50],[0,110,cz-R*.24],[R*.1,70,cz-R*.62]][k%4],[R*.56,70,R*.40],k+3,20)))
  to({color:'#6d767b',mat:'rubber'},ro([[R+10,0],[R-2,6],[R-10,16],[R-6,30]]));to(B,ro([[R+34,-2],[R+34,-14],[R+28,-22],[R+16,-26],[R+4,-22],[R-2,-10],[R-2,0]]));to(M.chrome,ro([[R+17,-25.6],[R+13,-28],[R+5,-24.4],[R+4,-22]]))
  to({color:'#e4eef0',mat:'glass',emit:.12},...[[-.62,.42,.16],[-.40,.62,.05]].map(([a,b,t])=>{const P=[],I=[];for(let k=0;k<=14;k++){const an=(118+k*4.4)*D;for(const r of [R*.86,R*(.86-t)])P.push(Math.cos(an)*r,-13-(1-(r/R)**2)*18,cz+Math.sin(an)*r);if(k)I.push(2*k-2,2*k-1,2*k+1,2*k-2,2*k+1,2*k)}return a<-.5?{p:P,i:I}:null}))
  to(M.black,roundBox([R+8,-34,cz-34],[R+30,-22,cz+34],7,2),...[-1,1].map(s=>roundBox([-R-46,-12,cz+s*44-15],[-R-26,2,cz+s*44+15],4,1)))
 })
}
/** A wicker laundry basket with rounded corners, w x d x h, open, filled with washing if fill (list of colours). */
const hamper=o=>piece(o,to=>{const {w=420,d=300,h=330,color='#c39a63',fill=null,lining=null,flare=.93}=o,path=(z,e=0,n=11)=>{const k=lerp(flare,1,z/h),W=w/2*k+e,E=d/2*k+e,r=Math.min(W,E)*.42,P=[];for(const [cx,cy,s] of [[W-r,-E+r,-90],[W-r,E-r,0],[-W+r,E-r,90],[-W+r,-E+r,180]])for(let j=0;j<=5;j++){const a=(s+j*18)*D;P.push([cx+r*Math.cos(a),cy+r*Math.sin(a),z])}const Q=[];for(let k=0;k<P.length;k++){const a=P[k],b=P[(k+1)%P.length],l=len(sub(b,a)),m=Math.max(1,Math.round(l/26));for(let j=0;j<m;j++)Q.push(add(a,mulS(sub(b,a),j/m)))}return Q}
 const n=Math.round((h-20)/14);for(let k=0;k<n;k++){const z=12+k*14,P=path(z,-7),S=P.map((p,j)=>{const c=[p[0],p[1],0],o_=norm(c),s=((j+k)%2?1:-1)*3.2;return [p[0]+o_[0]*s,p[1]+o_[1]*s,z]});to({color:shade(color,k%3===1?-.10:k%3?.06:0),mat:'wicker'},tube(S,7.2,6,true))}
 const st=path(0,-7),tp=path(h-10,-7),V=[];for(let j=0;j<Math.min(st.length,tp.length);j+=2)V.push(tube([st[j],tp[j]],4.4,5));to({color:shade(color,-.2),mat:'wicker'},V);for(const e of [-3,4])to({color:shade(color,-.08),mat:'wicker'},tube(path(h-6+Math.abs(e)*.5,-7+e),7.4,7,true));to({color:shade(color,-.35),mat:'wicker'},plate(path(6,-12).map(p=>[p[0],p[1]]),4,8));if(o.handles!==false)to({color:shade(color,-.14),mat:'wicker'},...[1,-1].map(s=>tube(curve([[s*(w/2-8),-58,h-16],[s*(w/2+8),-46,h+34],[s*(w/2+8),46,h+34],[s*(w/2-8),58,h-16]],5),9,8)))
 if(lining)to({color:lining,mat:'linen'},(()=>{const a=path(h-4,-15),b=path(h+4,2),c=path(h-46,4),m=a.length,p=[],i=[];[a,b,c].forEach((l,k)=>l.slice(0,m).forEach((q,j)=>p.push(q[0],q[1],q[2]+(k===2?6*Math.sin(j*.8):0))));for(let k=0;k<2;k++)for(let j=0;j<m;j++){const u=k*m+j,v=k*m+(j+1)%m;i.push(u,v,v+m,u,v+m,u+m)}return {p,i,n:normals(p,i)}})())
 if(fill){to({color:shade(fill[0],-.3),mat:'cloth'},plate(path(h*.7,-12).map(p=>[p[0],p[1]]),h*.55,h*.7));fill.forEach((c,k)=>{const q=[[-.24,.06,.02],[.24,-.10,0],[.02,.16,.10],[-.06,-.20,.08],[.26,.2,.04]][k%5];to({color:c,mat:['towel','cloth','linen'][k%3]},crumple([q[0]*w,q[1]*d,h-18+q[2]*h],[w*.29,d*.33,h*.17],k+2,20))})}
})
/** An ironing board on crossed legs with an iron on it; h height. */
const ironingBoard=o=>piece(o,to=>{const {l=1150,w=330,h=860,color='#7f9a92',dots='#f2ead9'}=o,out=u=>w/2*Math.pow(Math.max(0,1-Math.pow(Math.max(0,(u-.52)/.48),2.6)),.6),pts=[];for(let k=0;k<=30;k++){const u=k/30;pts.push([-l/2+l*u,-out(u)])}for(let k=29;k>=0;k--){const u=k/30;pts.push([-l/2+l*u,out(u)])}to({color,mat:'cotton'},plate(pts,h-22,h-3),plate(pts.map(([x,y])=>[x*.99,y*.94]),h-4,h));const D_=[],q=randoms(4);for(let x=-l/2+40;x<l/2-60;x+=62)for(let y=-w/2+34,k=0;y<w/2-20;y+=52,k++){const X_=x+(k%2)*31;if(Math.abs(y)<out((X_+l/2)/l)*.88)D_.push(moved(disc(0,0,0,8,12),move(X_,y,h+.5)))}to({color:dots,mat:'cotton'},D_);to(M.steel,...[-1,1].flatMap(s=>[tube([[-l*.33,s*w*.36,8],[l*.20,s*w*.16,h-24]],9,10),tube([[l*.33,s*w*.36,8],[-l*.26,s*w*.16,h-24]],9,10)]),tube([[-l*.33,-w*.42,8],[-l*.33,w*.42,8]],10,10),tube([[l*.33,-w*.42,8],[l*.33,w*.42,8]],10,10));to(M.black,...[-1,1].flatMap(s=>[-1,1].map(e=>cylinder([e*l*.33,s*w*.42,8],[e*l*.33,s*(w*.42+16),8],12,12))));
 const I=mul(mul(move(-l*.33,0,h+2),turnZ(12)),turnY(0)),p=g=>moved(g,I),so=[];for(let k=0;k<=16;k++){const u=k/16;so.push([-90+210*u,-52*Math.pow(1-Math.pow(u,2.4),.6)])}for(let k=15;k>=0;k--){const u=k/16;so.push([-90+210*u,52*Math.pow(1-Math.pow(u,2.4),.6)])}to(M.steel,p(plate(so,0,9)));to({color:'#e9e4d8',mat:'gloss'},p(plate(so.map(([x,y])=>[x*.95-2,y*.92]),9,34)),p(cushion([-24,0,36],[74,36,36],.7,.8,14)));to({color:'#c4684f',mat:'plastic'},p(tube(curve([[-80,0,40],[-82,0,104],[-30,0,122],[36,0,112],[58,0,52]],6),13,10)))})

// ---- more for the rooms
/** A board on two brackets on the wall; `at` is the middle of its back edge at the height of its top. */
const shelf=o=>piece({cast:false,...o},to=>{const {w=800,d=170,color='#a97b4f',metal='brass',mat='oak'}=o;to(wood(color,X,mat),roundBox([-w/2,-d,-24],[w/2,0,0],6,2));to(M[metal],...[-w*.36,w*.36].flatMap(x=>[tube([[x,-6,-128],[x,-6,-29],[x,-d+26,-29]],5,8),tube([[x,-6,-118],[x,-d*.4,-88],[x,-d+30,-31]],4,8)]))})
/** A small lamp on the wall with a cloth shade (add the light: P3.scene.lamps.push). */
const sconce=o=>piece({cast:false,...o},to=>{const {on=true,metal='brass'}=o;to(M[metal],moved(lathe(0,0,[[0,0],[42,0],[42,6],[32,13],[0,13]],28),turnX(90)),tube([[0,-10,0],[0,-70,-14],[0,-104,4],[0,-104,44]],6,10),lathe(0,-104,[[0,34],[21,34],[21,40],[11,46],[11,66],[0,66]],20));{const [m,g]=Q.shadeOf(0,-104,58,196,84,52,on);to(m,g)}})
/** Walls round a room: corners in the order that keeps the room on the left; o.openings {side number: [...]} */
const walls=(P,o={})=>P.slice(0,-1).map((p,k)=>Q.wall({...o,...(o.each&&o.each[k]),from:p,to:P[k+1],openings:(o.openings&&o.openings[k])||[]}))
/** Pose of a person (play3d-figure.js) sitting on a seat: at [x,y] middle of the hips, seat height, turn 0 facing -y. hands: two points in the person's own frame. look: how far the head bends down, lean: how far the body comes forward */
function sitting(o){const {at:[x,y],turn=0,seat=450,lean=.05,look=.3,feet=[[105,-450],[-105,-430]],hands=[[150,-250,seat+130],[-150,-250,seat+130]],palm=[0,0,-1],dir=[0,-1,0],pole=[.7,.4,-1],ank=[61,61]}=o,a=mul(move(x,y,0),turnZ(turn)),p=v=>at(a,v),d=v=>norm([a[0]*v[0]+a[4]*v[1],a[1]*v[0]+a[5]*v[1],v[2]]),lat=d([1,0,0])
 return {floor:o.floor??0,at:p([0,0,seat+92]),up:d([0,.04,1]),lat,upC:d([0,-lean,1]),latC:lat,upH:d([0,-look,1]),latH:o.turnHead?d([Math.cos(o.turnHead*D),Math.sin(o.turnHead*D),0]):lat,hands:[1,-1].map((s,k)=>({to:p(hands[k]),pole:d([s*pole[0],pole[1],pole[2]]),dir:d([dir[0]*s,dir[1],dir[2]]),palm:d([palm[0]*s,palm[1],palm[2]])})),feet:[1,-1].map((s,k)=>({to:p([...feet[k],ank[k]]),pole:d([s*.1,-1,.5]),dir:d([s*.12,-1,-.25])}))}}
/** The robot's charging mat (300 x 300, 1.4 mm high) with its cable along the floor to the wall: cable [[x,y],...] from the mat's middle. */
const dock=o=>piece({cast:false,...o},to=>{const s=150,c=o.cable||[];to({color:'#3a4045',mat:'rubber'},roundBox([-s,-s,0],[s,s,1.2],.6,1));to({color:'#59636a',mat:'rubber'},tube([[-s+9,-s+9,1.1],[s-9,-s+9,1.1],[s-9,s-9,1.1],[-s+9,s-9,1.1]],.5,6,true));to(M.brass,...[-1,1].map(e=>roundBox([-46,e*34-12,.8],[46,e*34+12,1.4],.3,1)));to({color:'#7fd0a6',mat:'plastic',emit:.35},roundBox([-6,-s+18,1],[6,-s+22,1.4],.2,1));if(c.length)to({color:'#30353a',mat:'rubber'},tube(curve(c.map(p=>[...p,2]),6),1.9,6))})
/** Everything that build() puts into the scene and that never moves again becomes as few objects as possible: one for each material (and each hide function: use the same function for
 *  the things on one wall). What build() returns or keeps is not in the scene afterwards; so make things that move or change outside of it. The page then draws much faster. */
function batch(build,loose=1){                                 // loose: how unlike two colours of small things may be and still share one
 const S=P3.scene.objects,n0=S.length,data=new Map(),bound={},real=['bindBuffer','bufferData'];let done=false
 gl.bindBuffer=function(t,b){bound[t]=b;return WebGL2RenderingContext.prototype.bindBuffer.call(gl,t,b)};gl.bufferData=(t,d)=>{data.set(bound[t],d)}                    // keep the shapes here for the moment
 try{build();done=true}finally{for(const k of real)delete gl[k];if(!done)S.length=n0}
 const tones=new Map(),g0=o=>[o.mat,o.rough,o.scale,o.cast,o.emit,o.visible,o.hide&&id(o.hide)].join('|'),near=(o,g,n)=>{if(!tones.has(g))tones.set(g,[]);const T=tones.get(g),c=rgb(o.color),far=(n>3000?.03:n>500?.07:.14)*loose;let t=T.find(t=>t.name===o.color)||T.find(t=>t.c.every((v,k)=>Math.abs(v-c[k])<far));if(!t){t={c,name:o.color};T.push(t)}return t.name}      // small things of nearly the same colour share one
 const bins=new Map(),of=o=>({p:data.get(o.mesh.pb),n:o.mesh.nb&&data.get(o.mesh.nb),i:data.get(o.mesh.ib)}),ids=new Map(),id=f=>{if(!f)return 0;if(!ids.has(f))ids.set(f,ids.size+1);return ids.get(f)}
 for(const o of S.splice(n0)){const m=o.model,g=o.grain,ax=[0,1,2].map(k=>[0,1,2].findIndex(j=>Math.abs(m[4*k+j])>.93)),same=g[0]===g[1]&&g[1]===g[2],ok=same||ax.every(a=>a>=0)&&new Set(ax).size===3,h=[0,0,0];if(ok)same?h.splice(0,3,...g):ax.forEach((a,k)=>{h[a]=g[k]})
  const key=ok?[near(o,g0(o),data.get(o.mesh.pb).length/3),o.mat,o.rough,o.scale,h,o.cast,o.emit,o.quilt,o.shine,o.glow,o.tint,o.visible,!!o.mesh.nb,id(o.hide)].join('|'):Symbol();if(!bins.has(key))bins.set(key,{o,h:ok?h:g,l:[]});bins.get(key).l.push([of(o),m,ok])
  gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}
 for(const {o,h,l} of bins.values()){let nv=0,ni=0;for(const [g] of l){nv+=g.p.length;ni+=g.i.length}
  const p=new Float32Array(nv),n=l[0][0].n?new Float32Array(nv):null,i=new Uint32Array(ni),bake=l[0][2];let a=0,b=0
  for(const [g,m] of l){const base=a/3,P=g.p,N=g.n;if(!bake){p.set(P,a);if(n)n.set(N,a)}else for(let k=0;k<P.length;k+=3){const x=P[k],y=P[k+1],z=P[k+2];p[a+k]=m[0]*x+m[4]*y+m[8]*z+m[12];p[a+k+1]=m[1]*x+m[5]*y+m[9]*z+m[13];p[a+k+2]=m[2]*x+m[6]*y+m[10]*z+m[14];if(n){const u=N[k],v=N[k+1],w=N[k+2];n[a+k]=m[0]*u+m[4]*v+m[8]*w;n[a+k+1]=m[1]*u+m[5]*v+m[9]*w;n[a+k+2]=m[2]*u+m[6]*v+m[10]*w}}
   for(let k=0;k<g.i.length;k++)i[b+k]=g.i[k]+base;a+=P.length;b+=g.i.length}
  const {mesh,rgb,paint,surface,byuv,model,...rest}=o;put({p,n:n||undefined,i},{...rest,grain:h,...(bake?{}:{model})})}
}
/** Takes things out of the scene again and frees the graphics card. */
function drop(list){const S=P3.scene.objects;for(const o of list.splice(0)){const k=S.indexOf(o);if(k>=0)S.splice(k,1);gl.deleteVertexArray(o.mesh.vao);for(const b of ['pb','nb','ub','ib'])if(o.mesh[b])gl.deleteBuffer(o.mesh[b])}}
/** Upright boards with grooves on the lower part of a wall, with a skirting board and a rail; from x 0 to w, up to z1. holes: [x0,x1] left free. */
const boards=o=>piece({cast:false,...o},to=>{const {w,z1=1080,color='#8397a0',b=96,holes=[]}=o,c={color,mat:'paint'},L=[],n=Math.round(w/b),e=w/n;for(let k=0;k<n;k++){let x=k*e,y=x+e;for(const h of holes)if(y>h[0]&&x<h[1]){if(x>=h[0])x=Math.max(x,h[1]);else y=Math.min(y,h[0])}if(y-x>12)L.push(roundBox([x+1.2,-13,90],[y-1.2,0,z1-20],3.5,2))}to(c,L);const run=[];let x=0;for(const h of [...holes].sort((p,q)=>p[0]-q[0]).concat([[w,w]])){if(h[0]>x)run.push([x,h[0]]);x=h[1]}
 to({color:shade(color,-.45),mat:'flat'},...run.map(([p,q])=>box([p,-2,90],[q,-.5,z1-20])));to({color:shade(color,.08),mat:'gloss',rough:.45},...run.flatMap(([p,q])=>[roundBox([p,-20,0],[q,0,104],4,2),roundBox([p,-26,z1-22],[q,0,z1],5,2),roundBox([p,-17,z1-44],[q,0,z1-20],3,2)]))})
return {drop,boards,batch,dock,shelf,sconce,walls,sitting,parts,set,into,loftF,curve,table,lerp,soft,frameZ,KIND,last,shoeParts,shoe,shoes,rubberParts,rubberBoot,
 coat,coatRack,hook,scarf,tote,rucksack,beanie,umbrellaStand,umbrellaParts,leafParts,casing,doormat,keyShape,keyBowl,envelopeParts,parcel,lead,dogBowl,bench,
 egg,toilet,tapParts,vanity,towelOnBar,towelRail,towelStack,bathMat,rollParts,roll,bottle,pedalBin,scales,showerSet,curtain,wallTiles,brushCup,soapDish,crumple,washer,hamper,ironingBoard}
})()
