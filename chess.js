'use strict'
// Chess by proxy: a small robot on a table moves the pieces for a friend who is somewhere else. Loaded after rev-f-physics.js (only its
// quaternion helpers are used) and play3d.js. Table top z=0, board centre at the origin, the visitor sits at the south (-y), x east. mm, g, s.
// The rules, the opponent, the pieces' physics and the planner that decides where to stand are all in this file.
const CHESS=(()=>{
const {box,roundBox,tube,cylinder,cushion,moved,merge,view,scene,bot,app,TICK,wrap}=P3
const {turn:turnQ,unturn,qmul,unit}=physics
const live=!!gl
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,...o,paint(){}})
let seed=(Date.now()^Math.random()*1e9)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const between=(a,b)=>a+(b-a)*rnd(),gauss=s=>s*Math.sqrt(-2*Math.log(1-rnd()))*Math.cos(6.2832*rnd()),hyp=Math.hypot
// ---- the rules of chess. A board is 64 numbers, a1=0, h1=7, a8=56. White pieces are 1..6 (pawn, knight, bishop, rook, queen, king), black ones negative.
const RULES=(()=>{
const NJ=[[1,2],[2,1],[2,-1],[1,-2],[-1,-2],[-2,-1],[-2,1],[-1,2]],KJ=[[1,0],[1,1],[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1]],DI=[[1,1],[-1,1],[-1,-1],[1,-1]],OR=[[1,0],[0,1],[-1,0],[0,-1]]
const start=()=>{const b=new Int8Array(64);[4,2,3,5,6,3,2,4].forEach((p,f)=>{b[f]=p;b[8+f]=1;b[48+f]=-1;b[56+f]=-p});return {b,turn:1,castle:15,ep:-1,quiet:0,ply:0}}
const copy=s=>({...s,b:s.b.slice()})
const name=k=>'abcdefgh'[k&7]+(1+(k>>3))
/** Is square k attacked by the side `by`? */
function attacked(b,k,by){
 const f=k&7,r=k>>3,see=(x,y)=>x>=0&&y>=0&&x<8&&y<8?b[y*8+x]*by:0
 if(see(f-1,r-by)===1||see(f+1,r-by)===1)return true
 for(const [x,y] of NJ)if(see(f+x,r+y)===2)return true
 for(const [x,y] of KJ)if(see(f+x,r+y)===6)return true
 for(const [dirs,p] of [[DI,3],[OR,4]])for(const [x,y] of dirs)for(let n=1;n<8;n++){const X=f+x*n,Y=r+y*n;if(X<0||Y<0||X>7||Y>7)break;const v=b[Y*8+X]*by;if(v===p||v===5)return true;if(v)break}
 return false
}
const king=(b,side)=>b.indexOf(6*side)
const inCheck=(s,side=s.turn)=>attacked(s.b,king(s.b,side),-side)
/** Moves that follow how the pieces go, before asking whether the own king is left in check. */
function pseudo(s,takes){
 const {b,turn}=s,out=[],add=(a,z,o)=>out.push({a,z,p:b[a]*turn,x:b[z],...o})
 for(let k=0;k<64;k++){
  const p=b[k]*turn;if(p<=0)continue;const f=k&7,r=k>>3
  if(p===1){
   const go=(z,o)=>{(z>>3)===(turn>0?7:0)?add(k,z,{...o,up:5}):add(k,z,o)},n=k+8*turn
   if(!b[n]&&(!takes||(n>>3)===(turn>0?7:0))){go(n);if(!takes&&r===(turn>0?1:6)&&!b[n+8*turn])add(k,n+8*turn,{two:true})}
   for(const d of [-1,1])if(f+d>=0&&f+d<8){const z=n+d;if(b[z]*turn<0)go(z);else if(z===s.ep)add(k,z,{ep:z-8*turn,x:-turn})}
   continue
  }
  const slide=p>2&&p<6,dirs=p===2?NJ:p===3?DI:p===4?OR:KJ
  for(const [x,y] of dirs)for(let n=1;n<(slide?8:2);n++){const X=f+x*n,Y=r+y*n;if(X<0||Y<0||X>7||Y>7)break;const z=Y*8+X,v=b[z]*turn;if(v>0)break;if(v||!takes)add(k,z);if(v)break}
  if(p===6&&!takes){
   const m=turn>0?s.castle&3:s.castle>>2,o=turn>0?0:56
   if(m&&k===o+4&&!attacked(b,k,-turn)){
    if(m&1&&b[o+7]===4*turn&&!b[o+5]&&!b[o+6]&&!attacked(b,o+5,-turn))add(k,o+6,{rook:[o+7,o+5]})
    if(m&2&&b[o]===4*turn&&!b[o+1]&&!b[o+2]&&!b[o+3]&&!attacked(b,o+3,-turn))add(k,o+2,{rook:[o,o+3]})
   }
  }
 }
 return out
}
const LOSE=k=>k===4?3:k===7?1:k===0?2:k===60?12:k===63?4:k===56?8:0
function play(s,m){
 const t=copy(s),b=t.b;b[m.z]=m.up?m.up*s.turn:b[m.a];b[m.a]=0;if(m.ep!==undefined)b[m.ep]=0;if(m.rook){b[m.rook[1]]=b[m.rook[0]];b[m.rook[0]]=0}
 t.castle&=~(LOSE(m.a)|LOSE(m.z));t.ep=m.two?(m.a+m.z)/2:-1;t.quiet=m.p===1||m.x?0:s.quiet+1;t.turn=-s.turn;t.ply++;return t
}
const legal=(s,takes)=>pseudo(s,takes).filter(m=>!inCheck(play(s,m),s.turn))
// ---- a simple opponent: counts pieces and good squares, looks a few moves ahead and follows captures to their end
const WORTH=[0,100,310,325,500,920,0]
function value(b){
 let v=0,heavy=0;for(let k=0;k<64;k++){const p=b[k];if(p){const q=p<0?-p:p;if(q>1&&q<6)heavy+=WORTH[q]}}
 const late=heavy<2600
 for(let k=0;k<64;k++){
  const p=b[k];if(!p)continue;const q=p<0?-p:p,f=k&7,r=p>0?k>>3:7-(k>>3),mid=3.5-Math.max(Math.abs(f-3.5),Math.abs((k>>3)-3.5))
  let w=WORTH[q];if(q===1)w+=r*(late?12:4)+(f>2&&f<5?r*5:0);else if(q===2)w+=mid*14;else if(q===3)w+=mid*8+(r?6:0);else if(q===4)w+=r===6?20:f>2&&f<5?6:0;else if(q===5)w+=mid*3;else w+=late?mid*14:r?-28*r:f===6||f===2?32:0
  v+=p>0?w:-w
 }
 return v
}
const order=m=>(m.x?10*WORTH[Math.abs(m.x)]-WORTH[m.p]:0)+(m.up?900:0)
function calm(s,lo,hi,n){let v=value(s.b)*s.turn;if(v>=hi||n<=0)return v;if(v>lo)lo=v;for(const m of pseudo(s,true).sort((a,b)=>order(b)-order(a))){const t=play(s,m);if(inCheck(t,s.turn))continue;v=-calm(t,-hi,-lo,n-1);if(v>=hi)return v;if(v>lo)lo=v}return lo}
function search(s,n,lo,hi){
 if(!n)return calm(s,lo,hi,4);let any=false
 for(const m of pseudo(s).sort((a,b)=>order(b)-order(a))){const t=play(s,m);if(inCheck(t,s.turn))continue;any=true;const v=-search(t,n-1,-hi,-lo);if(v>=hi)return v;if(v>lo)lo=v}
 return any?lo:inCheck(s)?-90000-n:0
}
/** Chooses a move, one candidate per step, so that a page can spread the thinking over many frames. blur: how careless it is. */
function* think(s,depth,blur,rnd,seen){
 let best=null
 for(const m of legal(s).sort((a,b)=>order(b)-order(a))){const t=play(s,m);let v=-search(t,depth-1,-1e6,best?-(best.v-blur):1e6)+blur*rnd();if(seen&&seen[key(t)])v-=60;if(!best||v>best.v)best={m,v};yield}
 return best&&best.m
}
const key=s=>s.b.join('')+s.turn+s.castle+s.ep
/** How the game stands: null while it goes on. */
function over(s,seen){
 if(!legal(s).length)return inCheck(s)?'Checkmate':'Stalemate, a draw';if(s.quiet>=100)return 'Fifty moves without a capture, a draw';if(seen&&seen[key(s)]>2)return 'The same position three times, a draw'
 const m=[...s.b].filter(p=>p&&Math.abs(p)!==6);return !m.length||(m.length===1&&(Math.abs(m[0])===2||Math.abs(m[0])===3))?'Not enough pieces to win, a draw':null
}
const LETTER=' NBRQK'
function text(s,m){
 if(m.rook)return m.rook[0]%8?'O-O':'O-O-O'
 const l=m.p>1?LETTER[m.p-1]:'',same=m.p>1?legal(s).filter(o=>o.p===m.p&&o.z===m.z&&o.a!==m.a):[],who=!same.length?'':same.every(o=>(o.a&7)!==(m.a&7))?name(m.a)[0]:same.every(o=>(o.a>>3)!==(m.a>>3))?name(m.a)[1]:name(m.a)
 const t=play(s,m),c=inCheck(t);return l+(m.x&&m.p===1?name(m.a)[0]:who)+(m.x?'x':'')+name(m.z)+(m.up?'=Q':'')+(c?legal(t).length?'+':'#':'')
}
return {start,copy,name,attacked,inCheck,legal,play,think,over,key,text,value}
})()

// ---- the table: a wooden box board, two dishes for what is taken, and the pieces
const SQ=18,HB=20,HALF=4*SQ+5,TABLE={x:[-480,480],y:[-340,480]},DISH=[[-70,-96],[70,-96]],DR=17,DH=22,FLOOR=-740
// name, base radius, height, [height, radius] where the tongs take it, mass, outline as [height, radius] for telling what is in the way
const KIND=[null,
 {n:'pawn',rb:5.2,H:15.5,g:[11.8,3.2],m:3,env:[[0,5.2],[4,4],[8.6,2.3],[11.8,3.2],[15,1]]},
 {n:'knight',rb:5.6,H:19,g:[13,3],m:4.5,env:[[0,5.6],[4,4.4],[9,3.2],[14,4.5],[18,3]]},
 {n:'bishop',rb:5.6,H:21.5,g:[15.5,3.3],m:4.5,env:[[0,5.6],[4,4.2],[10,2.4],[15.5,3.3],[21,.8]]},
 {n:'rook',rb:5.8,H:17,g:[13,4.2],m:5.5,env:[[0,5.8],[4,4.8],[9,3.7],[13,4.2],[17,4.4]]},
 {n:'queen',rb:6,H:24.5,g:[18.5,3.7],m:7,env:[[0,6],[4,4.8],[12,2.7],[18.5,3.7],[21,4.3],[24.5,1.5]]},
 {n:'king',rb:6,H:27.5,g:[18.5,3.7],m:8,env:[[0,6],[4,4.9],[12,3],[18.5,3.7],[22,4],[27.5,2.4]]}]
const TALL=28
for(const k of KIND)if(k){
 k.c=k.H*.34                                               // weighted: the centre of mass sits low
 k.ring=Array.from({length:12},(_,j)=>[k.rb*Math.cos(j*Math.PI/6),k.rb*Math.sin(j*Math.PI/6),-k.c])
 k.balls=[[0,0,k.rb*.8-k.c,k.rb*.8],[0,0,k.H*.38-k.c,k.env[2][1]+.2],[0,0,k.g[0]-k.c,k.g[1]],[0,0,k.H-1.6-k.c,1.6]]
 const s=k.m*(k.rb*k.rb*.3),l=k.m*(k.rb*k.rb*.15+k.H*k.H*.07);k.ii=[1/l,1/l,1/s];k.reach=k.H*.75
}
const pieces=[]
const placeOf=k=>{const f=(k&7)-3.5,r=(k>>3)-3.5,s=game.white?1:-1;return [f*SQ*s,r*SQ*s]}            // the visitor's own side is always the near one
const squareAt=(x,y)=>{const s=game.white?1:-1,f=Math.round(x*s/SQ+3.5),r=Math.round(y*s/SQ+3.5);return f<0||r<0||f>7||r>7?-1:r*8+f}
const axis=p=>turnQ(p.q,[0,0,1]),spotOf=(p,z)=>{const a=axis(p);return [0,1,2].map(k=>p.x[k]+a[k]*(z-p.k.c))}   // the point of a piece z above the middle of its foot
const gripOf=p=>spotOf(p,p.k.g[0]),tilt=p=>Math.acos(clamp(axis(p)[2],-1,1))/D,upright=p=>tilt(p)<12
const label=p=>(p.side===game.friend?'your friend’s ':'your ')+p.k.n
function standAt(p,x,y,z,yaw){p.x=[x,y,z+p.k.c];p.q=[0,0,Math.sin(yaw*D/2),Math.cos(yaw*D/2)];p.v=[0,0,0];p.w=[0,0,0];p.awake=false;p.rest=0}
function addPiece(type,side,sq){const p={type,side,sq,k:KIND[type],x:[0,0,0],q:[0,0,0,1],v:[0,0,0],w:[0,0,0],awake:false,rest:0,held:null,slide:null,gone:null};pieces.push(p);return p}

// ---- physics of the pieces: rigid bodies on the board, the table, in the dishes, against each other and against the tongs
const G=9810,SUB=4
const inBoard=(x,y)=>Math.abs(x)<HALF&&Math.abs(y)<HALF
function under(x,y,z){                                      // what a point at x,y would come down on
 if(inBoard(x,y))return HB
 for(const d of DISH)if(hyp(x-d[0],y-d[1])<DR+1.5)return 2
 return x>TABLE.x[0]&&x<TABLE.x[1]&&y>TABLE.y[0]&&y<TABLE.y[1]&&z>-40?0:FLOOR
}
const world=(b,l)=>{const r=turnQ(b.q,l);return [r,[r[0]+b.x[0],r[1]+b.x[1],r[2]+b.x[2]]]}
const cr=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],dt3=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const spin=(b,v)=>{const l=unturn(b.q,v),i=b.k.ii;return turnQ(b.q,[l[0]*i[0],l[1]*i[1],l[2]*i[2]])}
const fixed=b=>!b||!!b.held||!!b.slide||!b.awake
const speed=(b,r)=>b?[b.v[0]+b.w[1]*r[2]-b.w[2]*r[1],b.v[1]+b.w[2]*r[0]-b.w[0]*r[2],b.v[2]+b.w[0]*r[1]-b.w[1]*r[0]]:[0,0,0]
function shove(b,r,j,s){if(fixed(b))return;const m=s/b.k.m;b.v[0]+=j[0]*m;b.v[1]+=j[1]*m;b.v[2]+=j[2]*m;const a=spin(b,cr(r,j));b.w[0]+=a[0]*s;b.w[1]+=a[1]*s;b.w[2]+=a[2]*s}
const ease1=(b,r,n)=>{if(fixed(b))return 0;const c=cr(r,n);return 1/b.k.m+dt3(c,spin(b,c))}
const toolBars=[]                                           // the two tongs as bars with round ends: {a,b,r, a0,b0 (one tick ago)}
const wake=b=>{if(!b.awake&&!b.held&&!b.slide&&!b.gone){b.awake=true;b.rest=0}}
function collect(h,f){
 const C=[],hit=(a,b,ra,rb,n,d,mu,vs)=>C.push({a,b,ra,rb,n,d,mu,vs,j:0,jt:[0,0]})
 for(const p of pieces){
  if(!p.awake)continue
  const K=p.k
  for(const l of K.ring){const [r,q]=world(p,l),g=under(q[0],q[1],q[2]),d=g-q[2];if(d<=0)continue
   if(g===HB&&d>7){sideways(p,r,q,0,hit);continue}
   hit(p,null,r,null,[0,0,1],d,.45)}
  for(const s of K.balls){
   const [r,q]=world(p,s),g=under(q[0],q[1],q[2]),d=g+s[3]-q[2]
   if(d>0){if(g===HB&&d>s[3]+6)sideways(p,r,q,s[3],hit);else hit(p,null,[r[0],r[1],r[2]-s[3]],null,[0,0,1],d,.45)}
   if(q[2]<DH+s[3])for(const c of DISH){const x=q[0]-c[0],y=q[1]-c[1],l=hyp(x,y)||1;if(l>DR+12)continue
    if(l<DR+1.5){const e=l+s[3]-DR;if(e>0&&q[2]<DH)hit(p,null,[r[0]+x/l*s[3],r[1]+y/l*s[3],r[2]],null,[-x/l,-y/l,0],e,.2)}
    else{const e=DR+3+s[3]-l;if(e>0&&q[2]<DH)hit(p,null,[r[0]-x/l*s[3],r[1]-y/l*s[3],r[2]],null,[x/l,y/l,0],e,.2)}}
  }
 }
 for(let i=0;i<pieces.length;i++)for(let j=i+1;j<pieces.length;j++){
  const a=pieces[i],b=pieces[j];if((fixed(a)&&fixed(b))||a.slide||b.slide||a.gone||b.gone)continue
  const R=a.k.reach+b.k.reach;if(Math.abs(a.x[0]-b.x[0])>R||Math.abs(a.x[1]-b.x[1])>R||Math.abs(a.x[2]-b.x[2])>R)continue
  for(const s of a.k.balls)for(const t of b.k.balls){
   const [r,p]=world(a,s),[u,q]=world(b,t),d=[p[0]-q[0],p[1]-q[1],p[2]-q[2]],l=hyp(...d),e=s[3]+t[3]-l;if(e<=0||l<1e-6)continue
   const n=[d[0]/l,d[1]/l,d[2]/l];if(e>.05){wake(a);wake(b)}
   hit(a,b,r.map((v,k)=>v-n[k]*s[3]),u.map((v,k)=>v+n[k]*t[3]),n,e,.3)
  }
 }
 for(const T of toolBars)for(const p of pieces){
  if(p.held||p.slide||p.gone||Math.abs(p.x[0]-T.b[0])>45||Math.abs(p.x[1]-T.b[1])>45||p.x[2]<-20)continue
  const A=T.a0.map((v,k)=>v+(T.a[k]-v)*f),B=T.b0.map((v,k)=>v+(T.b[k]-v)*f),e=[B[0]-A[0],B[1]-A[1],B[2]-A[2]],L=dt3(e,e)
  for(const s of p.k.balls){
   const [r,q]=world(p,s),u=clamp(((q[0]-A[0])*e[0]+(q[1]-A[1])*e[1]+(q[2]-A[2])*e[2])/L,0,1),d=[q[0]-A[0]-e[0]*u,q[1]-A[1]-e[1]*u,q[2]-A[2]-e[2]*u],l=hyp(...d),x=s[3]+T.r-l;if(x<=0||l<1e-6)continue
   wake(p);const n=[d[0]/l,d[1]/l,d[2]/l],vs=[0,1,2].map(k=>((T.a[k]-T.a0[k])*(1-u)+(T.b[k]-T.b0[k])*u)/TICK);hit(p,null,r.map((v,k)=>v-n[k]*s[3]),null,n,x,.35,vs)
  }
 }
 return C
}
function sideways(p,r,q,rad,hit){const gx=HALF-Math.abs(q[0]),gy=HALF-Math.abs(q[1]),n=gx<gy?[Math.sign(q[0]),0,0]:[0,Math.sign(q[1]),0];hit(p,null,r,null,n,Math.min(gx,gy)+rad*.5,.2)}
function substep(h,f){
 let any=false;for(const p of pieces)if(p.awake){p.v[2]-=G*h;any=true}
 if(!any&&!toolBars.length)return
 const C=collect(h,f);if(!any&&!C.length)return
 for(const c of C){const n=c.n,t=Math.abs(n[2])<.8?[-n[1],n[0],0]:[1,0,0],l=hyp(...cr(n,t)),u=cr(n,t).map(v=>v/l),w=cr(u,n);c.t=[u,w];c.m=1/((ease1(c.a,c.ra,n)+ease1(c.b,c.rb,n))||1e9);c.mt=c.t.map(t=>1/((ease1(c.a,c.ra,t)+ease1(c.b,c.rb,t))||1e9));c.push=Math.min(400,Math.max(0,c.d-.03)*.15/h)}
 for(let it=0;it<9;it++)for(const c of C){
  const va=speed(c.a,c.ra),vb=c.b?speed(c.b,c.rb):c.vs||[0,0,0],v=[va[0]-vb[0],va[1]-vb[1],va[2]-vb[2]],j0=c.j
  c.j=Math.max(0,j0+(c.push-dt3(v,c.n))*c.m);const dj=c.j-j0;if(dj){shove(c.a,c.ra,c.n,dj);if(c.b)shove(c.b,c.rb,c.n,-dj)}
  for(const k of [0,1]){const va=speed(c.a,c.ra),vb=c.b?speed(c.b,c.rb):c.vs||[0,0,0],t=c.t[k],s=(va[0]-vb[0])*t[0]+(va[1]-vb[1])*t[1]+(va[2]-vb[2])*t[2],o=c.jt[k];c.jt[k]=clamp(o-s*c.mt[k],-c.mu*c.j,c.mu*c.j);const d=c.jt[k]-o;if(d){shove(c.a,c.ra,t,d);if(c.b)shove(c.b,c.rb,t,-d)}}
 }
 for(const p of pieces){
  if(!p.awake)continue
  const lying=p.k.H>0&&axis(p)[2]<.8,k=lying?1-7*h:1-1.2*h;for(let j=0;j<3;j++){p.w[j]*=k;p.v[j]*=lying?1-1.5*h:1}
  for(let j=0;j<3;j++)p.x[j]+=p.v[j]*h
  const d=qmul([p.w[0],p.w[1],p.w[2],0],p.q);p.q=unit(p.q.map((v,j)=>v+d[j]*h/2))
  const slow=hyp(...p.v)<5&&hyp(...p.w)<.5;p.rest=slow?p.rest+h:0;if(p.rest>.18){p.awake=false;p.v=[0,0,0];p.w=[0,0,0]}
  if(p.x[2]<-60){p.gone='floor';p.awake=false}
 }
}
function stepPieces(dt){
 for(const p of pieces){
  if(p.slide){const s=p.slide;s.t+=dt;const u=clamp(s.t/s.T,0,1),e=u*u*(3-2*u);p.x=s.a.map((v,k)=>v+(s.b[k]-v)*e);p.x[2]+=Math.sin(Math.PI*u)*s.h;p.q=unit(s.qa.map((v,k)=>v+(s.qb[k]-v)*e));if(u>=1){p.slide=null;p.x=s.b.slice();p.q=s.qb.slice();p.v=[0,0,0];p.w=[0,0,0]}}
  else if(p.held)p.held(p,dt)
 }
 for(let s=1;s<=SUB;s++)substep(dt/SUB,s/SUB)
}
/** Somebody's hand carries a piece to a place on the board or the table. */
function handTo(p,x,y,z,T=.7){p.gone=null;p.awake=false;p.held=null;const q=[0,0,p.q[2],p.q[3]],n=hyp(q[2],q[3])||1;p.slide={a:p.x.slice(),b:[x,y,z+p.k.c],qa:p.q.slice(),qb:n>.05?[0,0,q[2]/n,q[3]/n]:[0,0,0,1],t:0,T,h:34}}

// ---- the tongs: two thin bars clipped to a front claw, bent at a right angle, so they fold in under the leg when the foot is on the table
const PC=[63.8,0,-59],PIV=[C.PIV[0],0,-C.PIV[1]],G0=24,ARM_R=hyp(PC[0]-PIV[0],PC[2]-PIV[2]),SHUT=[-(PC[2]-PIV[2])/ARM_R,0,(PC[0]-PIV[0])/ARM_R],BAR=1.25
const turned=(p,g)=>{const c=Math.cos((g-G0)*D),s=Math.sin((g-G0)*D),x=p[0]-PIV[0],z=p[2]-PIV[2];return [PIV[0]+x*c-z*s,p[1],PIV[2]+x*s+z*c]}       // a point of the moving bar in the shin's frame, claw at g
const clawFor=gap=>G0+2*Math.asin(gap/2/ARM_R)/D                   // claw angle at which the tips are `gap` apart
const tipAt=g=>{const o=turned(PC,g);return [(PC[0]+o[0])/2,0,(PC[2]+o[2])/2]}    // the point midway between the two tips
const down_=[-.035,0,-1]
const INNER=[[58,0,-9],[65.2,0,-15],[65,0,-38],[PC[0]-SHUT[0]*BAR+down_[0]*2.4,0,PC[2]-SHUT[2]*BAR-2.4]]
const outer=s=>[[47,s*14.8,22],[59,s*16,18],[64.5,s*15,-4],[66.5,s*7,-28],[PC[0]+SHUT[0]*BAR+down_[0]*2.4,0,PC[2]+SHUT[2]*BAR-2.4]]
const LOPEN=5.6,PRONG=2.2,PR=1,openFor=k=>clawFor(2*k.g[1]+LOPEN),holdFor=k=>clawFor(2*(Math.sqrt((k.g[1]+PR)**2-PRONG**2)-BAR)-.06)      // each tip ends in two short prongs, so that a round neck centres itself between four of them
const HIPS=[0,1].map(i=>[SX[i]*C.HX,SY[i]*C.HY]),HOMES=legs.map((_,i)=>home(i)),LEAN=[0,1].map(i=>P3.leanFor(i,HOMES)),STANDH=set.height,STQ=legs.map((_,i)=>place(i,[...HOMES[i],-STANDH]))
/** Joint angles that put the point between the tips at p (body frame) with the claw at g, or null. */
const tipIK=(i,p,g)=>P3.reach(i,p,tipAt(g),g,2,-38,42)
// How far out from the hip the tips get, for every height and direction: worked out once per leg, then looked up.
const polar=[new Map(),new Map()]
function canPolar(i,r,a,z){
 const R=Math.round(r/4),A=Math.round(a/6),Z=Math.round(z/6),k=(R*64+A+32)*64+Z,m=polar[i];if(R*4<56||R*4>148||Math.abs(a)>100)return false
 if(!m.has(k)){const q=tipIK(i,[HIPS[i][0]+R*4*Math.cos(A*6*D),HIPS[i][1]+SY[i]*R*4*Math.sin(A*6*D),Z*6-STANDH],G0+6);m.set(k,!!q&&allowed(i,[q[0],q[1],q[2],G0+3])&&!legHit(i,q))}
 return m.get(k)
}
const others=[0,1].map(i=>[2,3,1-i].flatMap(j=>boxes(j,STQ[j])))
const legHit=(i,q)=>boxes(i,q).some(u=>others[i].some(v=>boxHit(u,v)))
const baseAt=(pose,L)=>{const b=toWorld(pose,L);return mul(move(b[0],b[1],STANDH),turnZ(pose[2]))}
const hipPolar=(M,i,p)=>{const b=back(M,[p[0],p[1],0]),x=b[0]-HIPS[i][0],y=(b[1]-HIPS[i][1])*SY[i];return [hyp(x,y),Math.atan2(y,x)/D]}

// ---- where the robot can stand: every place round three sides of the board where no foot is on it, and the way to get there
const RING=186,CORNER=HALF+RING,SOUTH=-128
const footParts_=STQ.flatMap((q,i)=>boxes(i,q)),BODY={c:[-1,0,30],u:[[1,0,0],[0,1,0],[0,0,1]],e:[70.5,76.5,31]},low=[]
for(const b of footParts_)for(let k=0;k<27;k++){const p=b.c.map((v,j)=>v+((k%3)-1)*b.e[0]*b.u[0][j]+((k/3|0)%3-1)*b.e[1]*b.u[1][j]+((k/9|0)-1)*b.e[2]*b.u[2][j]);if(p[2]+STANDH<30)low.push([p[0],p[1]])}
/** Does the robot, standing at a pose, keep clear of the board by m and of the dishes? */
function clearAt(x,y,a,m=4){
 const c=Math.cos(a*D),s=Math.sin(a*D),e=HALF+m,b={c:[-c*x-s*y,s*x-c*y,24-STANDH],u:[[c,-s,0],[s,c,0],[0,0,1]],e:[e,e,24]}
 if(boxHit(BODY,b)||footParts_.some(f=>boxHit(f,b)))return false
 for(const d of DISH){const X=c*(d[0]-x)+s*(d[1]-y),Y=-s*(d[0]-x)+c*(d[1]-y);if(low.some(q=>hyp(q[0]-X,q[1]-Y)<DR+3+m+3))return false}
 return true
}
const outside=(x,y)=>hyp(Math.max(0,Math.abs(x)-HALF),Math.max(0,Math.abs(y)-HALF))
// the way round: along the east side, the north side and the west side, at a distance where it can turn freely
const track=[];for(let y=SOUTH;y<=HALF;y+=20)track.push([CORNER,y]);for(let a=10;a<90;a+=10)track.push([HALF+RING*Math.cos(a*D),HALF+RING*Math.sin(a*D)]);for(let x=HALF;x>=-HALF;x-=22)track.push([x,CORNER]);for(let a=100;a<180;a+=10)track.push([-HALF+RING*Math.cos(a*D),HALF+RING*Math.sin(a*D)]);for(let y=HALF;y>=SOUTH;y-=20)track.push([-CORNER,y])
const along_=[0];for(let k=1;k<track.length;k++)along_.push(along_[k-1]+hyp(track[k][0]-track[k-1][0],track[k][1]-track[k-1][1]))
function backOff(x,y,a){                                     // straight back until it can turn freely
 const c=Math.cos(a*D),s=Math.sin(a*D)
 for(let d=0;d<=200;d+=5){const X=x-c*d,Y=y-s*d;if(outside(X,Y)>=RING-3){let k=0,m=1e9;track.forEach((p,n)=>{const e=hyp(p[0]-X,p[1]-Y);if(e<m){m=e;k=n}});if(Math.abs(X)>CORNER+8||Y>CORNER+8||Y<SOUTH-8)return null;for(let u=5;u<d;u+=10)if(!clearAt(x-c*u,y-s*u,a,5+Math.min(13,u*.25)))return null;return {h:[X,Y],k,d:d+m}}}
 return null
}
const stands=[]
function* survey(){
 let n=0
 for(let a=0;a<360;a+=15)for(let x=-CORNER;x<=CORNER;x+=13)for(let y=SOUTH;y<=CORNER;y+=13){
  if(outside(x,y)<66||outside(x,y)>150||x*Math.cos(a*D)+y*Math.sin(a*D)>-70)continue
  if(++n%40===0)yield
  if(!clearAt(x,y,a,8))continue;const o=backOff(x,y,a);if(o)stands.push({x,y,a,off:o,M:LEAN.map(L=>baseAt([x,y,a],L))})
 }
}
const surveyor=survey();let surveyed=false
const surveyAll=()=>{while(!surveyed)surveyed=surveyor.next().done}
/** Way points from where the robot is to a standing place, and roughly how long that takes. */
function wayTo(s){
 const [x,y,a]=sim.pose,d=hyp(s.x-x,s.y-y),t=Math.abs(wrap(s.a-a))
 if(d<110&&t<50){let ok=true;const n=Math.ceil(d/10)+Math.ceil(t/8);for(let k=1;k<n&&ok;k++)ok=clearAt(x+(s.x-x)*k/n,y+(s.y-y)*k/n,a+wrap(s.a-a)*k/n,7+Math.min(17,Math.min(k,n-k)/n*(d+t*2)*.3));if(ok)return {pts:[],T:d/55+t/32}}
 const o=backOff(x,y,a);if(!o)return {pts:null,T:99}
 const i=o.k,j=s.off.k,pts=[],step=Math.sign(j-i),tot=Math.abs(along_[j]-along_[i])||1
 if(o.d>8)pts.push([...o.h,a])
 for(let k=i;step?k!==j+step:k===i;k+=step||1){const u=Math.abs(along_[k]-along_[i])/tot;pts.push([...track[k],a+wrap(s.a-a)*u])}
 pts.push([...s.off.h,s.a]);return {pts,T:(o.d+s.off.d+tot)/58+t/60+1}
}

// ---- planning one lift: where to stand, with which claw, and every pose of the arm on the way
const spots5=(i,q,g)=>{const f=frames(i,[q[0],q[1],q[2],g])[2],o=[];for(const t of [0,.3,.6,1]){for(const w of [INNER,outer(SY[i]).slice(1)]){const n=w.length-1,u=t*(n-1)+1,k=Math.min(n-1,Math.floor(u)),p=w[k].map((v,j)=>v+(w[k+1][j]-v)*(u-k));o.push(at(f,p))}}return o}
/** Would the tongs touch the robot's own body, the table, or anything standing on the board, in this pose? low: they may go down among the pieces. */
function tongsHit(M,i,q,low_){
 for(const p of spots5(i,q,G0+4)){
  if(Math.abs(p[0]+1)<70&&Math.abs(p[1])<78&&p[2]>-3&&p[2]<62)return true
  const w=at(M,p);if(w[2]<1.5)return true
  if(!low_&&w[2]<HB+TALL+2&&Math.abs(w[0])<HALF+4&&Math.abs(w[1])<HALF+4)return true
  if(!low_&&w[2]<DH+4)for(const d of DISH)if(hyp(w[0]-d[0],w[1]-d[1])<DR+6)return true
 }
 return false
}
/** Room between the tongs, held open at p, and the pieces standing round it. */
function crowd(M,i,q,skip){
 const f=mul(M,frames(i,q)[2]),g=q[3];let gap=9
 for(const [w,mv] of [[INNER,false],[outer(SY[i]).slice(2),true]])for(let k=0;k<w.length-1;k++)for(const t of [0,.25,.5,.75,1]){
  let l=w[k].map((v,j)=>v+(w[k+1][j]-v)*t);if(mv)l=turned(l,g);const p=at(f,l);if(p[2]>HB+TALL+3)continue
  for(const o of pieces){if(o===skip||o.held||o.gone||Math.abs(o.x[0]-p[0])>30||Math.abs(o.x[1]-p[1])>30)continue
   if(tilt(o)>30){for(const s of o.k.balls){const c=world(o,s)[1];gap=Math.min(gap,hyp(c[0]-p[0],c[1]-p[1],c[2]-p[2])-s[3]-BAR)}continue}
   const z=p[2]-(o.x[2]-o.k.c),e=o.k.env;if(z>o.k.H+1)continue;let r=e[0][1];for(let n=0;n<e.length-1;n++)if(z>=e[n][0])r=e[n][1]+(e[n+1][1]-e[n][1])*Math.min(1,(z-e[n][0])/(e[n+1][0]-e[n][0]))
   gap=Math.min(gap,hyp(o.x[0]-p[0],o.x[1]-p[1])-r-BAR)}
 }
 return gap
}
/** Arm poses that move the tips from a to b (room), along the line in distance, direction and height as seen from the hip. */
function sweep_(M,i,a,b,g0,g1,low_){
 const A=hipPolar(M,i,a),B=hipPolar(M,i,b),n=Math.max(1,Math.ceil(Math.max(Math.abs(A[0]-B[0]),Math.abs(A[1]-B[1])*1.6,Math.abs(a[2]-b[2]))/6)),out=[]
 for(let k=1;k<=n;k++){
  const u=k/n,r=A[0]+(B[0]-A[0])*u,t=A[1]+(B[1]-A[1])*u,z=a[2]+(b[2]-a[2])*u-M[14],g=g0+(g1-g0)*u,q=tipIK(i,[HIPS[i][0]+r*Math.cos(t*D),HIPS[i][1]+SY[i]*r*Math.sin(t*D),z],g)
  if(!q||legHit(i,q)||(!low_&&tongsHit(M,i,q)))return null;out.push(q)
 }
 return out
}
/** From the foot's place on the table to a pose over the board: the leg comes up first, then the tongs swing out and hang down. */
function unfold(M,i,from,q){
 const ok=(a,b)=>{const n=Math.ceil(Math.max(...a.map((v,k)=>Math.abs(b[k]-v)))/7)||1;for(let k=1;k<=n;k++){const v=mix(a,b,k/n);if(!allowed(i,v)||legHit(i,v)||tongsHit(M,i,v))return false}return true}
 for(const h of [from[0],q[0],60,80,20,0])for(const [k,e] of [[85,100],[100,96],[70,100],[110,80]]){
  const v=[h,k,e,G0+3],w=[q[0],k,e,G0+3],x=[q[0],Math.max(q[1],k-20),Math.max(q[2],20),G0+3]
  if(!ok(from,v))continue;if(ok(v,q))return [v,q];if(ok(v,w)){if(ok(w,q))return [v,w,q];if(ok(w,x)&&ok(x,q))return [v,w,x,q]}
 }
 return null
}
const mix=P3.mix
/** The whole of one lift from a standing place: up, over, down on it, up, across, down, up. Null if any pose on the way is out of reach or touches something. */
function chain(M,i,job,strict=true){
 const k=job.k,o=openFor(k),h=holdFor(k),up=HB+TALL+2+k.g[0],A=job.a,B=job.b,hiA=[A[0],A[1],Math.max(up,A[2]+20)],hiB=[B[0],B[1],up]
 const dA=sweep_(M,i,hiA,A,o,o,true);if(!dA)return null
 const first=tipIK(i,back(M,hiA),o);if(!first||legHit(i,first)||tongsHit(M,i,first))return null
 const last=dA[dA.length-1],gapA=crowd(M,i,last,job.p);if(strict&&gapA<.8)return null
 let over=null,dB=null,gapB=9,hi2=null
 if(B){over=sweep_(M,i,hiA,hiB,h,h);if(!over)return null;dB=sweep_(M,i,hiB,B,h,h,true);if(!dB)return null
  hi2=tipIK(i,back(M,hiB),o);const e=tipIK(i,back(M,B),o);if(!hi2||!e||tongsHit(M,i,hi2))return null;gapB=job.dish?9:crowd(M,i,e,job.p);if(strict&&gapB<.8)return null}
 const tiltA=Math.abs(P3.pitch(last)-2);return {i,first,hiA,hiB,o,h,gap:Math.min(gapA,gapB),tilt:tiltA}
}
/** Chooses where to stand for a job {p, k, a, b}. A generator: it gives the page time to draw while it looks. */
function* choose(job,ban){
 const list=[],zA=job.a[2],zUp=HB+TALL+2+job.k.g[0]
 for(const s of stands){
  if(ban&&ban.includes(s))continue
  for(const i of [0,1]){
   const M=s.M[i],A=hipPolar(M,i,job.a);if(A[0]>140||A[0]<60||!canPolar(i,...A,zA)||!canPolar(i,...A,zUp))continue
   if(job.across){const t=(s.a+SY[i]*A[1])-job.across,d=Math.abs(wrap(t));if(Math.abs(d-90)>40)continue}
   let c=Math.abs(A[0]-104)*.02;if(job.b){const B=hipPolar(M,i,job.b);if(B[0]>140||B[0]<60||!canPolar(i,...B,job.b[2])||!canPolar(i,...B,zUp))continue;c+=Math.abs(B[0]-104)*.02}
   if(!roomToStand(s))continue
   list.push({s,i,c:c+hyp(s.x-sim.pose[0],s.y-sim.pose[1])/60+Math.abs(wrap(s.a-sim.pose[2]))/40})
  }
 }
 yield;list.sort((a,b)=>a.c-b.c);let tried=0
 for(const strict of [true,false])for(const o of list){
  if(tried++>(strict?70:110))break;yield
  const M=o.s.M[o.i],c=chain(M,o.i,job,strict);if(!c||(!strict&&c.gap<-1.5))continue
  if(!unfold(M,o.i,STQ[o.i],c.first))continue
  const w=wayTo(o.s);if(!w.pts)continue;return {...o,...c,way:w}
 }
 return null
}
/** Nothing that fell onto the table is under a foot there. */
function roomToStand(s){for(const p of pieces){if(p.x[2]>HB||p.held||p.slide||p.gone||inDish(p))continue;const c=Math.cos(s.a*D),n=Math.sin(s.a*D),X=c*(p.x[0]-s.x)+n*(p.x[1]-s.y),Y=-n*(p.x[0]-s.x)+c*(p.x[1]-s.y);if(low.some(q=>hyp(q[0]-X,q[1]-Y)<16))return false}return true}
const inDish=p=>DISH.some(d=>hyp(p.x[0]-d[0],p.x[1]-d[1])<DR+2)

// ---- the state of the game and of the job
const game={white:true,friend:-1,s:RULES.start(),seen:{},moves:[],last:null,over:null,auto:false,said:''}
const st={busy:false,time:0,what:'Waiting',stage:-1,lifts:0,knocked:0,stood:0,missed:0,straight:0,dist:0,walks:0,help:null,arm:null,carry:null,log:[],aimAt:null,joints:0,noPlan:0,turnOf:'',bubble:null}
const say=t=>{if(game.said!==t){game.said=t;const e=$('#task');if(e)e.textContent=t}}
const phase=n=>{if(st.stage===n)return;st.stage=n;const l=document.querySelectorAll('#steps li');l.forEach((e,k)=>{e.className=k===n?'now':''})}
const ERR=.45,BADLOOK=.05                                    // how far off its idea of a piece's place is (mm), and how often a look is badly wrong. Assumptions.
const look=()=>rnd()<BADLOOK?[between(2.4,3.8)*(rnd()<.5?-1:1),between(1.5,3.5)*(rnd()<.5?-1:1)]:[gauss(ERR),gauss(ERR)]

// what the robot still has to put right: compared with the position both players agreed on
const off=p=>{const q=placeOf(p.sq);return hyp(p.x[0]-q[0],p.x[1]-q[1])}
const onBoard=p=>!p.gone&&inBoard(p.x[0],p.x[1])&&p.x[2]>HB-2
const settled=()=>pieces.every(p=>!p.awake&&!p.slide)
function wrongs(){
 const out=[]
 for(const p of pieces){
  if(p.held||p.slide)continue
  if(p.sq<0){if(p.side!==game.friend&&!inDish(p)&&p.away!=='row')out.push({p,why:'taken'});continue}
  if(!onBoard(p))out.push({p,why:'lost'});else if(!upright(p))out.push({p,why:'fallen'});else if(off(p)>SQ*.62)out.push({p,why:'move'});else if(off(p)>4.6)out.push({p,why:'askew'})
 }
 return out
}
/** Is a square free of everything but p? */
const free=(sq,p)=>{const q=placeOf(sq);return pieces.every(o=>o===p||o.gone||hyp(o.x[0]-q[0],o.x[1]-q[1])>(upright(o)?SQ*.7:SQ*.95))}
const restAt=(p,sq)=>{const q=placeOf(sq);return [q[0],q[1],HB+p.k.g[0]+.4]}

// ---- the robot's routines
const lens=()=>P3.robotBase()
function* go(plan_){
 const {pts}=plan_.way,s=plan_.s;st.walks++
 for(const p of pts){let n=0;while(!P3.drive(p,75,24,40)&&n++<240*15)yield}
 yield* P3.walk([s.x,s.y,s.a],55,2.2,1.2)
}
function* along(i,list,speed=90,ang=230){                     // through a list of arm poses, slowing down at both ends
 let n=0;for(const q of list){const a=sim.arm.q.slice(),e=Math.min(1,.35+Math.min(n,list.length-1-n)*.3),T=Math.max(6/speed/e,...a.map((v,k)=>Math.abs(q[k]-v)/ang));for(let t=0;t<T;t+=TICK){sim.arm={...sim.arm,q:mix(a,q,t/T)};yield}sim.arm={...sim.arm,q:q.slice()};n++}
}
const tipsNow=()=>{const i=sim.arm.leg,q=sim.arm.q,f=mul(P3.robotBase(),frames(i,q)[2]);return {f,p:at(f,tipAt(q[3])),i,g:q[3]}}
function* claw(g,rate=45){const a=sim.arm.q.slice(),i=sim.arm.leg,p=tipsNow().p,T=Math.abs(g-a[3])/rate;for(let t=0;t<T;t+=TICK){const v=a[3]+(g-a[3])*t/T,q=tipIK(i,back(P3.robotBase(),p),v)||[a[0],a[1],a[2],v];sim.arm={...sim.arm,q};yield}const q=tipIK(i,back(P3.robotBase(),p),g);if(q)sim.arm={...sim.arm,q}}
/** Has the claw got the piece? Its waist or head must be between the two tips. */
function caught(p){
 const t=tipsNow(),c=gripOf(p),l=back(t.f,c),m=tipAt(t.g),along1=(l[0]-m[0])*SHUT[0]+(l[2]-m[2])*SHUT[2];return Math.abs(l[1])<2.4&&Math.abs(along1)<1.6&&Math.abs(c[2]-t.p[2])<4.5
}
function hold(p,hang){
 const t=tipsNow(),i=t.i;p.awake=false;p.slide=null;st.carry=p
 if(!hang){
  const m=mul(undo(t.f),physics.toMatrix(p.x,p.q));p.held=q=>{if(!sim.arm)return;const f=mul(P3.robotBase(),frames(i,sim.arm.q)[2]),w=mul(f,m),a=q.x;q.x=[w[12],w[13],w[14]];q.q=physics.fromMatrix(w)};return
 }
 // held by the head, the heavy foot swings down under it like a pendulum and the piece stands itself up
 const a=axis(p);let lean_=Math.acos(clamp(a[2],-1,1)),v=0;const l=hyp(a[0],a[1])||1,u=[a[0]/l,a[1]/l],r=p.k.g[0]-p.k.c,k2=1/p.k.ii[0]/p.k.m
 p.held=(q,dt)=>{
  if(!sim.arm)return;const tip=tipsNow().p;v+=(-G*r/(r*r+k2)*Math.sin(lean_)-16*v)*dt;lean_=lean_+v*dt
  const g=under(tip[0],tip[1],tip[2]),lowest=x=>tip[2]-p.k.g[0]*Math.cos(x)-p.k.rb*Math.abs(Math.sin(x))
  let n=0;while(lowest(lean_)<g&&lean_<1.6&&n++<80){lean_+=.02;v=0}
  const A=[u[0]*Math.sin(lean_),u[1]*Math.sin(lean_),Math.cos(lean_)];q.x=tip.map((w,k)=>w-A[k]*r)
  q.q=unit([-A[1],A[0],0,1+A[2]]);q.leaning=Math.abs(lean_)
 }
}
const undo=m=>{const t=[m[12],m[13],m[14]],d=k=>-(m[k*4]*t[0]+m[k*4+1]*t[1]+m[k*4+2]*t[2]);return [m[0],m[4],m[8],0,m[1],m[5],m[9],0,m[2],m[6],m[10],0,d(0),d(1),d(2),1]}
function release(){const p=st.carry;if(!p)return;p.held=null;p.v=[0,0,0];p.w=[0,0,0];st.carry=null;wake(p)}
/** Leg back under the robot and onto the table, by a way the tongs have room for. */
function* foldBack(){
 if(!sim.arm)return
 const i=sim.arm.leg,M=P3.robotBase(),q=sim.arm.q,t=tipsNow().p,hi=[t[0],t[1],Math.max(t[2],HB+TALL+16)]
 let list=[];if(tongsHit(M,i,q)){list=sweep_(M,i,t,hi,q[3],q[3],true)||[];if(list.length)yield* along(i,list,110)}
 const from=sim.arm.from,w=unfold(M,i,from,sim.arm.q)
 if(w)yield* along(i,[...w.slice(0,-1).reverse(),from],400,190);else{st.log.push('fold '+sim.arm.q.map(Math.round));yield* P3.armVia([from[0],85,100,G0+3],190);yield* P3.arm(from,190)}
 sim.arm=null;yield* P3.lean(null)
}
/** One lift: job {p, k, a (where it is gripped), b (where that point goes), dish, across}. Returns what came of it. */
function* transfer(job){
 const ban=[];let plan_=null
 for(let n=0;n<4;n++){
  st.what='Working out where to stand';plan_=yield* choose(job,ban)
  if(!plan_){st.noPlan++;return 'no place'}
  st.aimAt={a:job.a,b:job.b};st.what='Walking';phase(1);yield* go(plan_)
  const i=plan_.i;st.what='Shifting onto three feet';yield* P3.freeLeg(i);yield* P3.wait(.12)
  const M=P3.robotBase(),c=chain(M,i,job,false),w=c&&unfold(M,i,sim.arm.q,c.first)
  if(!w){st.log.push('replan');ban.push(plan_.s);sim.arm=null;yield* P3.lean(null);continue}
  phase(job.across?4:job.dish?2:3)
  let r=yield* lift_(job,i,c,w)
  if(st.carry){const t=tipsNow().p,d=sweep_(P3.robotBase(),i,t,[t[0],t[1],under(...t)+job.k.g[0]+1],sim.arm.q[3],sim.arm.q[3],true);st.log.push('put back');if(d)yield* along(i,d,60);release();yield* claw(openFor(job.k),45)}
  yield* foldBack();return r
 }
 return 'no place'
}
function* lift_(job,i,c,w){
 const p=job.p,k_=p.k,M=P3.robotBase(),e=look(),a=[job.a[0]+e[0],job.a[1]+e[1],job.a[2]]
 st.what='Reaching over';yield* along(i,w,400,200)
 st.what=job.across?'Taking it by the head':'Taking the '+p.k.n
 const down=sweep_(M,i,c.hiA,a,c.o,c.o,true);if(!down)return 'reach'
 const was=wrongs().filter(o=>o.why==='fallen').length
 yield* along(i,down,70);yield* claw(c.h,40);yield* P3.wait(.06)
 if(!caught(p)){st.missed++;yield* claw(c.o,60);yield* along(i,sweep_(M,i,tipsNow().p,c.hiA,c.o,c.o,true)||[],90);st.knocked+=Math.max(0,wrongs().filter(o=>o.why==='fallen').length-was);return 'missed'}
 hold(p,!!job.across);st.lifts++
 yield* along(i,sweep_(M,i,tipsNow().p,c.hiA,c.h,c.h,true)||[],job.across?45:100)
 if(job.across){for(let n=0;n<700&&p.leaning>.02;n++)yield;if(p.leaning>.12){release();return 'dropped'}hold(p)}
 st.what=job.dish?'Taking it to the dish':'Carrying the '+p.k.n
 const over=sweep_(M,i,c.hiA,c.hiB,c.h,c.h);if(!over)return 'reach';yield* along(i,over,150)
 const f=job.dish?[gauss(3),gauss(3)]:[gauss(ERR),gauss(ERR)],b=[job.b[0]+f[0],job.b[1]+f[1],job.b[2]]
 {const t=tipsNow().p,s=spotOf(p,0),e=axis(p),lowest=s[2]-k_.rb*Math.sqrt(Math.max(0,1-e[2]*e[2]));if(!job.dish){b[0]+=t[0]-s[0];b[1]+=t[1]-s[1];b[2]=HB+.4+t[2]-lowest}}      // it aims with the foot of the piece, not with the tongs: a piece may hang a little crooked
 const dn=sweep_(M,i,c.hiB,b,c.h,c.h,true);if(!dn)return 'reach'
 st.what=job.dish?'Letting go over the dish':'Setting it down';yield* along(i,dn,60);yield* P3.wait(.08)
 release();yield* claw(c.o,45);yield* P3.wait(.05)
 yield* along(i,sweep_(M,i,tipsNow().p,c.hiB,c.o,c.o,true)||[],90);return 'done'
}
/** Puts one wrong thing right. Goes by way of an empty square when no single place reaches both ends. */
function* fix(o){
 const p=o.p,k=p.k
 if(o.why==='fallen'){
  const a=axis(p),dir=Math.atan2(a[1],a[0])/D,g=gripOf(p);say('The '+k.n+' has fallen over. It takes it by the head and lets the weight of the foot stand it up.')
  const to=p.sq>=0&&free(p.sq,p)?p.sq:nearestFree(p);phase(4);const r=yield* transfer({p,k,a:g,b:restAt(p,to),across:dir});if(r==='done')st.stood++;return r
 }
 const g=gripOf(p),dish=o.why==='taken',ends=dish?DISH.map(d=>[d[0],d[1],DH+k.g[0]+3]):[restAt(p,p.sq)]
 if(dish)say('First it takes '+label(p)+' off the board and puts it in a dish on your side.')
 for(const b of ends.sort((u,v)=>hyp(u[0]-g[0],u[1]-g[1])-hyp(v[0]-g[0],v[1]-g[1]))){
  const j={p,k,a:g,b,dish};st.what='Working out where to stand';const c=yield* choose(j);if(c)return yield* transfer(j)
 }
 // no single place: find an empty square on the way that has a place for each half
 const goal=ends[0],cand=[];for(let q=0;q<64;q++)if(free(q,p)){const m=placeOf(q);cand.push([q,hyp(m[0]-g[0],m[1]-g[1])+hyp(m[0]-goal[0],m[1]-goal[1])])}
 cand.sort((u,v)=>u[1]-v[1]);let n=0
 for(const [q] of cand){if(n++>14)break;const m=restAt(p,q),one={p,k,a:g,b:m};if(!(yield* choose(one)))continue
  let ok=false;for(const b of ends)if(yield* choose({p,k,a:m,b,dish})){ok=true;break}
  if(ok){say('No single place reaches both ends, so it sets the '+k.n+' down on '+RULES.name(q)+' for a moment and walks round.');return yield* transfer(one)}}
 return 'no place'
}
const nearestFree=p=>{let b=0,m=1e9;for(let q=0;q<64;q++)if(free(q,p)){const c=placeOf(q),d=hyp(c[0]-p.x[0],c[1]-p.x[1]);if(d<m){m=d;b=q}}return b}
/** Works through everything that is not where it should be. */
function* tidy(){
 const fails=new Map()
 for(let n=0;n<90;n++){
  let t=0;while(!settled()&&t++<240*6)yield
  const w=wrongs();if(!w.length)return true
  const lost=w.filter(o=>o.why==='lost'||(fails.get(o.p)||0)>=5);if(lost.length){yield* ask(lost[0].p);fails.delete(lost[0].p);continue}
  const rank={fallen:0,taken:1,move:2,askew:3},now=w.filter(o=>o.why==='taken'||o.why==='fallen'||free(o.p.sq,o.p)).sort((a,b)=>rank[a.why]-rank[b.why]||hyp(a.p.x[0]-sim.pose[0],a.p.x[1]-sim.pose[1])-hyp(b.p.x[0]-sim.pose[0],b.p.x[1]-sim.pose[1]))
  let o=now[0]
  if(!o){const p=w[0].p;o=null;const q=nearestFree(p);const r=yield* transfer({p,k:p.k,a:gripOf(p),b:restAt(p,q)});if(r!=='done')fails.set(p,(fails.get(p)||0)+1);continue}
  if(o.why==='askew'){st.straight++;say('Straightening '+label(o.p)+' on '+RULES.name(o.p.sq)+'.')}else if(o.why==='move')say(st.doing)
  const r=yield* fix(o);if(r!=='done'){fails.set(o.p,(fails.get(o.p)||0)+(r==='no place'?5:1));if(r==='missed')say('It missed. It looks again.')}
 }
 return false
}
/** A piece the tongs cannot get at: say so and wait for the visitor's hand. */
function* ask(p){
 st.help=p;phase(4);st.what='Asking for a hand';say((p.sq<0?'The taken ':'The ')+p.k.n+(p.gone?' has rolled off the table.':upright(p)?' stands where the tongs cannot get at it.':' has fallen where the tongs cannot get at it.')+' It asks you to put it in its place: click it, or press Give it a hand.')
 for(let t=0;t<(game.auto?4:1e9)&&st.help;t+=TICK)yield
 if(st.help)giveHand();while(!settled())yield
}
function giveHand(){const p=st.help;if(!p)return;st.help=null;if(p.sq<0){const d=DISH[0];handTo(p,d[0],d[1],DH+4);p.away='row'}else{const q=placeOf(free(p.sq,p)?p.sq:nearestFree(p));handTo(p,q[0],q[1],HB)}}

// ---- playing
const rowSpot=n=>[-84+(n%9)*21,-178-Math.floor(n/9)*24]
/** Makes a move on the scoresheet. The visitor's own moves are carried out by hand at once; the friend's are left for the robot. */
function record(m,hand){
 const s=game.s,mine=s.turn!==game.friend,find=q=>pieces.find(p=>p.sq===q),mover=find(m.a),gone=m.x?find(m.ep!==undefined?m.ep:m.z):null,words=RULES.text(s,m)
 if(gone){gone.sq=-1;if(mine){gone.away='row';const n=pieces.filter(p=>p!==gone&&p.away==='row').length,r=rowSpot(n);handTo(gone,r[0],r[1],0,.9)}}
 mover.sq=m.z;if(mine&&hand!==false){const q=placeOf(m.z);handTo(mover,q[0],q[1],HB,hand?.18:.9)}
 if(m.rook){const r=find(m.rook[0]);r.sq=m.rook[1];if(mine){const q=placeOf(r.sq);handTo(r,q[0],q[1],HB,1.1)}}
 if(m.up){st.queen=mover;if(mine)crown(mover)}
 game.s=RULES.play(s,m);const k=RULES.key(game.s);game.seen[k]=(game.seen[k]||0)+1;game.moves.push(words);game.last=[m.a,m.z];game.over=RULES.over(game.s,game.seen);score();return {words,mover,gone,m}
}
function crown(p){p.type=5;p.k=KIND[5];p.x[2]+=.1;dress(p);if(!p.slide){const q=p.x;standAt(p,q[0],q[1],HB,0)}else p.slide.b[2]=HB+p.k.c}
const friendTurn=()=>game.s.turn===game.friend
function* thinking(depth,blur){const it=RULES.think(game.s,depth,blur,rnd,game.seen);let r,n=0;do{r=it.next();yield}while(!r.done);return r.value}
function* playOn(){
 st.busy=true;while(!surveyed){surveyed=surveyor.next().done;yield}
 for(;;){
  const w=wrongs();if(w.length){if(!st.doing)say('First it puts the board in order.');phase(4)}
  if(!(yield* tidy())){say('It cannot get the board in order. Press Another board.');break}
  st.doing='';st.aimAt=null
  if(st.queen&&st.queen.type===1){say('Your friend’s pawn has reached the last row. The robot has no spare queen, so your hand swaps the piece.');yield* P3.wait(1);crown(st.queen)}st.queen=null
  if(game.over){phase(-1);st.what='Game over';say('Game over: '+game.over+(game.over==='Checkmate'?(friendTurn()?'. You win.':'. Your friend wins.'):'.'));break}
  if(friendTurn()){
   st.turnOf='Your friend';phase(0);st.what='Waiting for the friend';say('Your friend is thinking, far away.');const t0=st.time,m=yield* thinking(2,34);while(st.time-t0<1.6)yield
   const r=record(m);st.bubble={text:'Your friend: '+r.words,t:st.time};st.doing='Your friend plays '+r.words+'. The robot moves the '+r.mover.k.n+' from '+RULES.name(m.a)+' to '+RULES.name(m.z)+'.';say(st.doing);yield* P3.wait(.8)
  }else{
   st.turnOf='You';phase(5);st.what='All four feet down, waiting for you'
   if(game.auto){say('Your side is being played for you.');yield* P3.wait(1);const m=yield* thinking(2,60);const r=record(m);say('For you: '+r.words+'.')}
   else{say((RULES.inCheck(game.s)?'Check! ':'')+'Your move. Drag one of your pieces.');const n=game.moves.length;while(game.moves.length===n&&!game.auto&&!wrongs().length)yield}
   while(!settled())yield
  }
 }
 st.busy=false
}
/** Stop: whatever is in the tongs is set down first, then the leg goes back on the table. */
function* halt(){
 st.what='Stopping';sim.order=[0,0,0];st.help=null
 if(sim.arm){
  const p=st.carry,i=sim.arm.leg,M=P3.robotBase(),t=tipsNow().p
  if(p){
   const hang=p.leaning>.1&&p.held;let spots=[];for(let q=0;q<64;q++)if(free(q,p))spots.push([q,hyp(placeOf(q)[0]-t[0],placeOf(q)[1]-t[1])]);spots.sort((a,b)=>a[1]-b[1])
   const h=sim.arm.q[3],hi=[t[0],t[1],Math.max(t[2],HB+TALL+2+p.k.g[0])],up=sweep_(M,i,t,hi,h,h,true);if(up)yield* along(i,up,90);if(hang)yield* P3.wait(1)
   for(const [q] of spots.slice(0,20)){const b=restAt(p,q),top=[b[0],b[1],hi[2]],o=sweep_(M,i,up?hi:t,top,h,h),d=o&&sweep_(M,i,top,b,h,h,true);if(d){yield* along(i,[...o,...d],100);break}}
   release();p.leaning=0;yield* claw(openFor(p.k),50);yield* along(i,sweep_(M,i,tipsNow().p,[tipsNow().p[0],tipsNow().p[1],hi[2]],sim.arm.q[3],sim.arm.q[3],true)||[],90)
  }
  yield* foldBack()
 }else if(sim.leanAim)yield* P3.lean(null)
 while(!P3.still())yield
 st.busy=false;st.what='Stopped';st.aimAt=null;phase(-1);say('Stopped, on four feet. '+(wrongs().length?'The move is not finished: press Play to let it go on.':'Press Play to go on.'))
}

// ---- the room and the shapes
const WHITE='#eccf98',BLACK='#33271f'
/** A shape turned on a lathe. outline: [radius, height] from the foot up. */
function lathe(o,seg=22,z0=0){
 const P=[],N=[],I=[]
 for(let k=0;k<o.length-1;k++){
  const [r0,a]=o[k],[r1,b]=o[k+1],l=hyp(b-a,r1-r0)||1,nr=(b-a)/l,nz=-(r1-r0)/l,s=P.length/3
  for(let j=0;j<=seg;j++){const t=j/seg*2*Math.PI,c=Math.cos(t),n=Math.sin(t);P.push(r0*c,r0*n,a-z0,r1*c,r1*n,b-z0);N.push(nr*c,nr*n,nz,nr*c,nr*n,nz)}
  for(let j=0;j<seg;j++){const q=s+2*j;I.push(q,q+2,q+1,q+1,q+2,q+3)}
 }
 return {p:P,n:N,i:I}
}
const ballLine=(r,z,from=-1,to=1,n=7)=>Array.from({length:n+1},(_,k)=>{const t=(from+(to-from)*k/n)*Math.PI/2;return [Math.max(.01,r*Math.cos(t)),z+r*Math.sin(t)]})
/** A turned piece of the usual kind; its origin is its centre of mass. */
const pieceShape=type=>typeof DECOR_TABLE==='undefined'?{}:P3.moved(DECOR_TABLE.chessman(type,KIND[type].rb),move(0,0,-KIND[type].c))
const shapes=[null],feltAt={}
function dress(p){if(p.obj)p.obj.visible=false;p.obj=pool(p.type,p.side)}
const stock=[]
function pool(type,side){let s=stock.find(o=>o.type===type&&o.side===side&&!o.used);if(!s){s={type,side,obj:put(shapes[type]||(shapes[type]=pieceShape(type)),{color:side>0?WHITE:BLACK,mat:side>0?'oak':'walnut',rough:.26,scale:.16,grain:[.04,.04,.002]})};stock.push(s)}s.used=true;s.obj.visible=true;s.obj.free=()=>{s.used=false;s.obj.visible=false};return s.obj}
const parts={inner:[],outer:[]},marksOn=[]
const beam=(a,b,w,r=.5)=>{const d=P3.sub(b,a),l=hyp(...d),n=P3.norm(d),v=P3.norm(cr(n,[0,1,0])),u=cr(v,n);return P3.moved(roundBox([0,-w/2,-BAR],[l,w/2,BAR],r,2),[...n,0,...u,0,...v,0,...a,1])}
const fork=n=>[-1,1].map(y=>tube([[PRONGS[n][0][0],0,PRONGS[n][0][2]+3],[PRONGS[n][0][0],y*PRONG,PRONGS[n][0][2]-1],[PRONGS[n][1][0],y*PRONG,PRONGS[n][1][2]]],PR,7))
/** Green felt under every piece: seen when one lies on its side. One mesh for all of them. */
function felts(){
 if(!feltAt.o){const n=33,I=[];for(let k=0;k<n;k++)for(let j=0;j<12;j++)I.push(13*k,13*k+1+(j+1)%12,13*k+1+j);feltAt.p=new Float32Array(n*39);feltAt.n=new Float32Array(n*39);feltAt.o=put({p:feltAt.p,n:feltAt.n,i:I},{color:'#3f7a55',mat:'wool',cast:false,dynamic:true});feltAt.was=''}
 let key='';const l=pieces.filter(p=>!p.gone).slice(0,33);for(const p of l)key+=p.x[0].toFixed(2)+p.x[2].toFixed(2)+p.q[0].toFixed(3)+p.q[1].toFixed(3);if(key===feltAt.was)return;feltAt.was=key;feltAt.p.fill(0)
 l.forEach((p,k)=>{const m=physics.toMatrix(p.x,p.q),r=p.k.rb-.45;for(let j=-1;j<12;j++){const a=j*30*D,q=at(m,[j<0?0:r*Math.cos(a),j<0?0:r*Math.sin(a),-p.k.c-.12]),o=39*k+3*(j+1);for(let i=0;i<3;i++){feltAt.p[o+i]=q[i];feltAt.n[o+i]=-m[8+i]}}});P3.refresh(feltAt.o.mesh,{p:feltAt.p,n:feltAt.n})
}
function room(){
 if(typeof DECOR_TABLE==='undefined')return                    // without a screen: nothing to draw
 const T=DECOR_TABLE,K=DECOR,{X,Y,Z,wood,shade}=K,WALL='#648481',E=1900,N=1350,S_=-2000
 // an evening in the living room
 K.planks({x0:-E,x1:E,y0:S_,y1:N,z:FLOOR,color:'#8a6242',w:96,pattern:'herringbone',l:576,vary:.12});K.rug({x0:-1050,x1:1050,y0:-900,y1:1000,z:FLOOR,t:7,style:'border',c:['#c9b796','#a8553f','#38555a','#d9a94f']})
 const w=(from,to,o={})=>K.wall({from,to,z:FLOOR,h:2500,color:WALL,...o});w([E,N],[-E,N]);w([-E,N],[-E,S_]);w([-E,S_],[E,S_]);w([E,S_],[E,N])
 const north={hide:e=>e[1]>N-6},west={hide:e=>e[0]<-E+6},east={hide:e=>e[0]>E-6},south={hide:e=>e[1]<S_+6}
 K.window({at:[-330,N,FLOOR+520],w:1500,h:1450,bars:[3,2],view:'night',curtains:'#c98f4a',closed:.15,drop:-500,...north})
 K.bookshelf({at:[1130,N-160,FLOOR],w:900,h:1900,d:290,n:6,color:'#7a5236',mat:'walnut',seed:7,...north});T.armchair({at:[-1330,820,FLOOR],turn:-38,fabric:'#c08a4a',legs:'#3b281c',pillow:'#e6dcc4'});K.floorLamp({at:[-1560,300,FLOOR],on:true,h:1500})
 K.plant({at:[-1560,1080,FLOOR],kind:'fig',h:1500,r:150,color:'#c9b48e',hide:e=>e[0]<-900&&e[1]>300});K.picture({at:[-E,-250,FLOOR+1350],turn:90,w:620,h:460,art:'hills',frame:'#3b281c',...west});K.picture({at:[E,150,FLOOR+1400],turn:-90,w:460,h:600,art:'leaf',seed:3,...east});K.cabinet({at:[E-215,150,FLOOR],turn:-90,w:1200,h:760,d:400,color:'#8a5c3a',mat:'walnut',rows:[['c','c','c']],...east})
 K.tableLamp({at:[E-215,520,FLOOR+760],on:true,color:'#d9cfb8',...east});K.bookStack({at:[E-215,-120,FLOOR+760],turn:20,...east});K.door({at:[-900,S_,FLOOR],turn:180,color:'#e5dcc8',...south})
 K.chair({at:[0,850,FLOOR],turn:0,color:'#7a5236',pad:'#a8553f',mat:'walnut'});K.chair({at:[0,-790,FLOOR],turn:180,color:'#7a5236',pad:'#a8553f',mat:'walnut',hide:e=>e[1]<-150})
 K.cabinet({at:[-E+215,-560,FLOOR],turn:90,w:1300,h:640,d:380,color:'#8a5c3a',mat:'walnut',rows:[['o','o'],['c','c']],...west});K.tableLamp({at:[-E+215,-980,FLOOR+640],on:true,color:'#e6dcc4',...west});K.bookStack({at:[-E+215,-560,FLOOR+640],turn:80,...west});K.plant({at:[-E+215,-160,FLOOR+640],kind:'succulent',h:170,r:70,color:'#e0c48c',...west})
 // the table: a bevelled top on a frame with tapered legs
 T.together({},()=>{T.piece({},to=>{const [x0,x1]=TABLE.x,[y0,y1]=TABLE.y,c='#c4ad8b',cy=(y0+y1)/2,b=(y1-y0)/5;for(let k=0;k<5;k++)to(wood(shade(c,[.02,-.05,.05,-.02,.03][k]),X),box([x0+16,y0+16+k*(y1-y0-32)/5,-24],[x1-16,y0+16+(k+1)*(y1-y0-32)/5,0]))
  const l=s=>T.rrect(x1-x0-2*s,y1-y0-2*s,26-s*.6,6,0,cy);to(wood(shade(c,-.10),X),T.loops([[l(16),-28],[l(7),-28],[l(1.5),-20],[l(0),-9],[l(1.6),-2.4],[l(5),0],[l(16.4),0]]));to({color:'#6b4527',mat:'flat',cast:false},T.ribbon([[...l(16.6),l(16.6)[0]]],.7,.1),T.ribbon([1,2,3,4].map(k=>[[x0+17,y0+16+k*(y1-y0-32)/5],[x1-17,y0+16+k*(y1-y0-32)/5]]),.35,.08))
  to(wood(shade(c,-.16),X),roundBox([x0+80,y0+70,-104],[x1-80,y0+92,-26],3,1),roundBox([x0+80,y1-92,-104],[x1-80,y1-70,-26],3,1),roundBox([-60,y0+66,-92],[60,y0+72,-48],2,1));to(wood(shade(c,-.16),Y),roundBox([x0+70,y0+80,-104],[x0+92,y1-80,-26],3,1),roundBox([x1-92,y0+80,-104],[x1-70,y1-80,-26],3,1));for(const x of [x0+84,x1-84])for(const y of [y0+84,y1-84])to(wood(shade(c,-.2),Z),K.taper(x,y,FLOOR,-26,17,30));to(K.M.brass,cushion([0,y0+60,-70],[9,9,9],1,1,12))})
  // the board: a box with a moulded frame, the squares let into its top between two thin lines
  T.piece({},to=>{const h=HALF,fr=(c,d,g,s)=>to(wood(c,d,'walnut'),g);const l=s=>T.rrect(2*h-2*s,2*h-2*s,Math.max(.3,2.4-s),5);to(wood('#5a3823',X,'walnut'),T.loops([[l(.8),0],[l(0),.8],[l(0),HB/2-.35],[l(.45),HB/2-.1],[l(.45),HB/2+.1],[l(0),HB/2+.35],[l(0),HB-2.2],[l(.35),HB-1],[l(1.1),HB-.3],[l(1.9),HB-.12],[l(4.4),HB-.12]],{lo:true}));to({color:'#e2c88f',mat:'gloss',rough:.3,cast:false},T.ribbon([[[-72.7,-72.7],[72.7,-72.7],[72.7,72.7],[-72.7,72.7],[-72.7,-72.7]]],.8,HB-.02))
   to({color:'#3a2418',mat:'flat',cast:false},...[[1,1],[-1,1],[1,-1],[-1,-1]].map(([a,b])=>T.ribbon([[[a*73.2,b*73.2],[a*76.2,b*76.2]]],.16,HB-.08)),box([-72.2,-72.2,HB-1.2],[72.2,72.2,HB-.55]))
   const tone=[0,1,2,3].map(()=>[[],[]]),q=K.randoms(9);for(let k=0;k<64;k++){const f=k&7,r=k>>3,x=(f-4)*SQ,y=(r-4)*SQ,e=.09,s=.28,p=[];for(const [d,z] of [[e,HB-.6],[e,HB-.16],[s,HB]])p.push(x+d,y+d,z,x+SQ-d,y+d,z,x+SQ-d,y+SQ-d,z,x+d,y+SQ-d,z);const i=[8,9,10,8,10,11];for(const o of [0,4])for(let j=0;j<4;j++){const n=(j+1)%4;i.push(o+j,o+n,o+4+n,o+j,o+4+n,o+4+j)}tone[Math.floor(q()*4)][(f+r)&1].push(P3.facet({p,i}))}
   tone.forEach((t,k)=>t.forEach((g,d)=>g.length&&to({...wood(shade(d?'#e3c691':'#7d4c2c',(k-1.5)*.045),k%2?X:Y,d?'oak':'walnut'),rough:.26,scale:.3,cast:false},g)))
   to(K.M.brass,...[-1,1].flatMap(s=>[-46,46].map(x=>roundBox([x-6,s*h-(s>0?.2:.5),HB/2-3.4],[x+6,s*h+(s>0?.5:.2),HB/2+3.4],.2,1))),...[-1,1].map(s=>roundBox([s*h-(s>0?.2:.8),-3,HB/2-3.6],[s*h+(s>0?.8:.2),3,HB/2+3.6],.3,1)))})
  // a soft shade right where things touch the table
  for(const [r,c] of [[3.4,'#b39b77'],[1.7,'#977f5d']]){const g=[];for(const d of DISH)g.push(K.lathe(d[0],d[1],[[13+r,.05+.02*(4-r)],[0,.05+.02*(4-r)]],36));g.push(T.slab(2*HALF+2*r,2*HALF+2*r,1.5+r,0,.05+.02*(4-r),.01));T.piece({},to=>to({color:c,mat:'oak',cast:false},...g))}
  // the dishes for what is taken: glazed bowls with a felt in the bottom
  T.piece({},to=>{for(const d of DISH){to({color:'#4f7f93',mat:'ceramic'},K.lathe(d[0],d[1],[[0,1],[10,1],[10.6,0],[12.4,0],[13,1.6],[DR+.6,4.4],[DR+2.2,9],[DR+2.9,DH-3],[DR+3,DH-1.2],[DR+2.2,DH-.1],[DR+1.1,DH-.5],[DR+.3,DH-3],[DR,7],[14.5,3.4],[11,2],[0,2]],48));to({color:'#dcd3bd',mat:'gloss',cast:false},K.lathe(d[0],d[1],[[DR+3.02,DH-1.7],[DR+3.05,DH-1.1],[DR+2.2,DH],[DR+1.2,DH-.45]],48));to({color:'#8c3f35',mat:'wool',cast:false},K.lathe(d[0],d[1],[[11.4,2],[11.2,2.12],[0,2.12]],30))}})
  // the visitor's things, on the side of the table where the robot never walks
  T.piece({at:[-345,-262,0],turn:200},to=>T.teaCup(to));T.piece({at:[-196,-290,0],turn:9},to=>{to({color:'#2f4d5c',mat:'cloth'},T.slab(118,84,4,0,2.4,.6));for(const s of [-1,1])to({color:'#f3eee2',mat:'paper'},K.sheet(10,2,(u,v)=>{const x=u*56;return [s*x,(v-.5)*78*(s),2.4+5*Math.sin(Math.PI*Math.min(1,u*1.05+.08))*(1-u*.55)]}));to({color:'#7f8f96',mat:'flat',cast:false},T.ribbon(Array.from({length:8},(_,k)=>[[-46,28-k*8],[-12-(k*7)%13,28-k*8]]),.7,8.3),T.ribbon(Array.from({length:4},(_,k)=>[[12,28-k*8],[44-(k*5)%11,28-k*8]]),.7,8.3))
   const A=mul(mul(move(20,-18,10.5),turnZ(64)),turnX(-90));to({color:'#c98f3a',mat:'gloss'},moved(K.lathe(0,0,[[3.2,-46],[3.2,40]],6),A));to({color:'#e6cfa2',mat:'rawwood'},moved(K.lathe(0,0,[[3.2,40],[.9,51]],12),A));to({color:'#25282a',mat:'flat'},moved(K.lathe(0,0,[[.9,51],[0,54]],8),A));to(K.M.brass,moved(K.lathe(0,0,[[3.2,-52],[3.4,-51],[3.4,-46]],12),A));to({color:'#c4634f',mat:'rubber'},moved(K.lathe(0,0,[[0,-58],[2.6,-57],[3,-52]],12),A))})
  T.piece({at:[372,-285,0]},to=>{to({color:'#e9e4d6',mat:'porcelain'},K.lathe(0,0,[[0,1],[30,1],[31,0],[34,0],[36,3],[56,11],[58,13],[56.6,13.8],[36,6],[0,5]],48));for(const [x,y,a] of [[-14,8,0],[16,12,1],[2,-18,2]]){to({color:'#c98f4f',mat:'rawwood'},moved(K.lathe(0,0,[[0,0],[19,0],[21,2.4],[20,6],[14,8],[0,8.4]],24),mul(move(x,y,6+a*3),turnX(a*7-6))));to({color:'#5a3520',mat:'gloss',cast:false},...Array.from({length:7},(_,k)=>cushion([x+13*Math.cos(k*2.4+a)*Math.sqrt(k/7),y+13*Math.sin(k*2.4+a)*Math.sqrt(k/7),14.2+a*3],[2.2,2,1.4],1,1,6)))}})
  // the friend's tablet on a wooden stand: moves arrive here
  const m=mul(move(196,-300,11),turnZ(100)),t=mul(m,lift(68));T.piece({},to=>{to(wood('#6b4527',Y,'walnut'),moved(T.slab(92,92,9,-11,1,2),mul(m,move(12,0,0))),moved(roundBox([-12,-40,0],[-6,40,8],2,1),m));to(K.M.brass,moved(tube([[44,-22,1],[30,-22,62],[30,22,62],[44,22,1]],3.2,10),m))});T.tablet((a,...s)=>T.piece({},to=>to(a,...s)),t);parts.phone=at(t,[150,0,0])
 })
 for(let k=0;k<2;k++){const o=put(T.slab(SQ-.6,SQ-.6,1.2,HB,HB+.22,.05),{color:k?'#e2b13c':'#cfa95a',cast:false,shine:0,emit:.12});o.visible=false;marksOn.push(o)}
 // the tongs, one pair on each front claw
 for(const i of [0,1]){
  const s=SY[i],o=outer(s);parts.inner[i]=put(merge([roundBox([50,-10.5,-13],[64,10.5,-9.6],1.5,2),...INNER.slice(1).map((p,k)=>beam(INNER[k],p,k?3:8)),...fork(0)]),{color:'#aeb4b8',mat:'steel'})
  parts.outer[i]=put(merge([P3.moved(roundBox([44,s>0?-11:-16.8,11.5],[63,s>0?16.8:11,14.6],1.4,2),mul(mul(move(PIV[0],0,PIV[2]),lift(G0)),move(-PIV[0],0,-PIV[2]))),tube(o,1.35,8),...fork(1)]),{color:'#ff6a00',mat:'gloss',rough:.35})
 }
 scene.centre=[0,20,20];scene.radius=640;scene.sun=P3.norm([-.62,-.30,.92]);scene.sky='#8f9a98';scene.sunlight=[1.16,.95,.70];scene.skylight=[.36,.37,.40];scene.floorlight=[.27,.21,.16]
 scene.contact=34;scene.lamps=[{p:[-1560,300,FLOOR+1330],color:'#ffc27a',power:1.5,reach:2600},{p:[E-215,520,FLOOR+1080],color:'#ffc27a',power:1.1,reach:1700},{p:[-E+230,-980,FLOOR+960],color:'#ffc98c',power:.9,reach:1500}]
}
function showThings(){
 for(const p of pieces)if(p.obj){p.obj.visible=!p.gone;p.obj.model=physics.toMatrix(p.x,p.q)}
 const B=P3.robotBase();for(const i of [0,1]){const f=frames(i,sim.q[i]);parts.inner[i].model=mul(B,f[2]);parts.outer[i].model=mul(mul(B,f[2]),swing(sim.q[i][3]))}
 felts();marksOn.forEach((o,k)=>{o.visible=!!game.last;if(game.last){const q=placeOf(game.last[k]);o.model=move(q[0],q[1],0)}})
}
const swing=g=>mul(mul(move(PIV[0],0,PIV[2]),lift(g-G0)),move(-PIV[0],0,-PIV[2]))
const PRONGS=[-1,1].map(s=>{const e=[PC[0]+s*SHUT[0]*BAR+down_[0]*2.4,0,PC[2]+s*SHUT[2]*BAR-2.4];return [[e[0]+s*1.2,0,e[2]+11],e]})
function feelTools(){
 if(!sim.arm){toolBars.length=0;return}
 const i=sim.arm.leg,f=mul(P3.robotBase(),frames(i,sim.arm.q)[2]),g=sim.arm.q[3],now=[]
 for(const y of [-PRONG,PRONG]){now.push(PRONGS[0].map(p=>at(f,[p[0],y,p[2]])));now.push(PRONGS[1].map(p=>at(f,turned([p[0],y,p[2]],g))))}
 now.forEach(([a,b],k)=>{const t=toolBars[k];if(t){t.a0=t.a;t.b0=t.b;t.a=a;t.b=b}else toolBars[k]={a,b,a0:a,b0:b,r:PR}})
}

// ---- a new board: somewhere in the middle of a game, pieces a little off their squares, and sometimes one or two knocked over
function lay(){
 for(const s of stock){s.used=false;s.obj.visible=false}pieces.length=0
 for(let k=0;k<64;k++){const v=game.s.b[k];if(!v)continue;const p=addPiece(Math.abs(v),Math.sign(v),k),q=placeOf(k);standAt(p,q[0]+gauss(.9),q[1]+gauss(.9),HB,p.type===2?(p.side===game.friend?-90:90)+gauss(16):rnd()*360);dress(p)}
}
const ROOM=22                                              // mm that a fallen piece needs round it at the start
function deal(kind,seed_){
 if(seed_!==undefined)seed=seed_
 P3.run(null);sim.order=[0,0,0];Object.assign(st,{busy:false,time:0,what:'Waiting',lifts:0,knocked:0,stood:0,missed:0,straight:0,walks:0,help:null,carry:null,aimAt:null,doing:'',queen:null,bubble:null,joints:0,noPlan:0,log:[]})
 Object.assign(game,{white:kind==='start'?true:rnd()<.6,s:RULES.start(),seen:{},moves:[],last:null,over:null});game.friend=game.white?-1:1
 const taken=[]
 if(kind!=='start'){
  const n=10+Math.floor(rnd()*26)
  for(let k=0;k<n;k++){const it=RULES.think(game.s,1,130,rnd,game.seen);let r;do{r=it.next()}while(!r.done);const m=r.value,s=RULES.play(game.s,m);if(m.up||RULES.over(s))break;if(m.x)taken.push(m.x);game.moves.push(RULES.text(game.s,m));game.last=[m.a,m.z];game.s=s;const q=RULES.key(s);game.seen[q]=(game.seen[q]||0)+1}
 }
 lay();let row=0,dish=0
 for(const v of taken){const p=addPiece(Math.abs(v),Math.sign(v),-1);dress(p);if(p.side===game.friend){const r=rowSpot(row++);p.away='row';standAt(p,r[0]+gauss(1),r[1]+gauss(1),0,rnd()*360)}else{const d=DISH[dish%2];standAt(p,d[0]+gauss(4),d[1]+gauss(4),6+Math.floor(dish/2)*15,rnd()*360);const a=rnd()*6.28;p.q=unit([Math.cos(a)*.6,Math.sin(a)*.6,0,.7]);p.awake=true;dish++}}
 if(kind!=='start'&&rnd()<.8)for(let n=1+Math.floor(rnd()*2.6);n--;){const room=p=>pieces.filter(o=>o!==p&&o.sq>=0&&hyp(o.x[0]-p.x[0],o.x[1]-p.x[1])<40).length,p=pieces.filter(p=>p.sq>=0&&!p.awake).sort((u,v)=>room(u)-room(v))[Math.floor(rnd()*6)],a=rnd()*6.28;p.awake=true;const w=between(34,46);p.w=[Math.cos(a)*w,Math.sin(a)*w,0];p.v=[p.w[1]*p.k.c,-p.w[0]*p.k.c,0]}
 // let them come to rest first. At the start nobody should have to help: a piece that rolled off the board, or lies wedged between others where the tongs have no room, goes back on its square
 const calm=()=>{for(let t=0;t<240*4&&!settled();t++)stepPieces(TICK)}
 for(let n=0;n<4;n++){calm();const w=wrongs().filter(o=>o.p.sq>=0),near=p=>pieces.filter(o=>o!==p&&o.sq>=0&&hyp(o.x[0]-p.x[0],o.x[1]-p.x[1])<ROOM).length,bad=w.filter(o=>o.why!=='fallen'||near(o.p)>0);if(!bad.length)break
  for(const {p} of bad){p.gone=false;const q=placeOf(p.sq);standAt(p,q[0],q[1],HB,rnd()*360);p.v=[0,0,0];p.w=[0,0,0];p.awake=true}}
 const a=[90,90,40,140,0,180][Math.floor(rnd()*6)],k=track.reduce((b,p,n)=>Math.abs(Math.atan2(p[1],p[0])/D-a)<Math.abs(Math.atan2(track[b][1],track[b][0])/D-a)?n:b,0),t=track[k];P3.teleport(t[0],t[1],Math.atan2(-t[1],-t[0])/D+gauss(6))
 toolBars.length=0;score();phase(-1)
 say(kind==='start'?'A new game. Press Play, then make your first move by dragging a piece.':'A game is under way. You play the '+(game.white?'light':'dark')+' pieces, nearest to you, and your friend plays the others. Press Play.')
}
/** Somebody bumps the table: every piece gets a jolt, some fall. */
function bump(k=1){
 const a=rnd()*6.283,v=[Math.cos(a),Math.sin(a)]
 for(const p of pieces){if(p.held||p.slide||p.gone||p.sq<0||!onBoard(p))continue;const s=k*between(20,110)*(rnd()<.16?1.9:1);p.awake=true;p.rest=0;p.v=[v[0]*s+gauss(9),v[1]*s+gauss(9),0];const w=s*.055*between(.2,1.5);p.w=[-v[1]*w,v[0]*w,gauss(1)]}
}

// ---- the page
const VIEWS={'Your seat':{az:-98,el:36,dist:1000,at:[52,6,16]},'Over the board':{az:-90,el:76,dist:620,at:[0,0,20]},'Beside the robot':{az:62,el:24,dist:760,at:[0,40,30]},'Across the board':{az:-28,el:13,dist:560,at:[0,10,30]},Table:{az:-112,el:22,dist:2300,at:[-40,160,-120]}}
const eyes={follow:false,shown:0},drag_={p:null,to:[]}
const STEPS=['Your friend sends a move from far away','It works out where one claw reaches both squares, and walks there','A taken piece goes into a dish on your side first','Up, across above the other pieces, and down on the new square','Anything fallen or askew is stood up and put straight','All four feet down. Your move, by hand']
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')
function score(){const e=$('#moves');if(!e)return;const n=game.moves.length,o=[];for(let k=n%2?n-1:n-2;k>=0&&o.length<6;k-=2)o.push('<li>'+(k/2+1)+'. '+game.moves[k]+' &nbsp; '+(game.moves[k+1]||'')+'</li>');e.innerHTML=o.join('')||'<li>No moves yet</li>'}
function marks(){
 $('#pause').textContent=app.paused?'Resume':'Pause';$('#follow').setAttribute('aria-pressed',eyes.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels);$('#auto').setAttribute('aria-pressed',game.auto);$('#go').textContent=st.busy?'Playing':'Play'
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function begin(){if(st.busy)return;if(game.over&&!wrongs().length){say('This game is over. Press Another board or New game.');return}if(app.paused)app.paused=false;P3.run(playOn);st.busy=true;marks()}
const onTable=(r,z)=>{const t=(z-r.from[2])/r.dir[2];return t>0?[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t]:null}
function under_(r,test){let best=null,m=11;for(const p of pieces){if(p.gone||!test(p))continue;const c=spotOf(p,p.k.H*.5),q=onTable(r,c[2]);if(!q)continue;const d=hyp(q[0]-c[0],q[1]-c[1]);if(d<m){m=d;best=p}}return best}
const yourTurn=()=>st.busy&&!friendTurn()&&!game.over&&!game.auto&&!st.help&&st.stage===5&&settled()
function page(){
 P3.buttons('#views',Object.keys(VIEWS),n=>{Object.assign(view,VIEWS[n],{at:VIEWS[n].at.slice()});if(n==='Beside the robot'){view.az=sim.pose[2]+(sim.arm&&sim.arm.leg===0?-105:105);view.at=[sim.pose[0]*.45,sim.pose[1]*.45,30]}eyes.follow=false;marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()})
 P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#follow').onclick=()=>{eyes.follow=!eyes.follow;if(eyes.follow){view.dist=Math.min(view.dist,700)}marks()}
 $('#plus').onclick=()=>P3.zoom(1/1.2);$('#minus').onclick=()=>P3.zoom(1.2)
 $('#go').onclick=begin;$('#stop').onclick=()=>{if(!st.busy)return;P3.run(halt);marks()}
 $('#auto').onclick=()=>{game.auto=!game.auto;marks();if(game.auto&&!st.busy)begin()}
 $('#bump').onclick=()=>{bump(1.9);if(!st.busy)say('Somebody bumped the table. Press Play and the robot puts the pieces back.')}
 $('#hand').onclick=()=>{if(st.help)giveHand();else say('It does not need a hand right now.')}
 $('#new').onclick=()=>{deal('mid');marks()};$('#first').onclick=()=>{deal('start');marks()}
 app.onGrab=r=>{
  if(st.help){const p=under_(r,p=>p===st.help);if(p){giveHand();return true}}
  if(!yourTurn())return false;const p=under_(r,p=>p.side!==game.friend&&p.sq>=0);if(!p)return false
  drag_.p=p;drag_.to=RULES.legal(game.s).filter(m=>m.a===p.sq);drag_.from=p.x.slice();drag_.q=p.q.slice();p.held=()=>{};p.awake=false;return true
 }
 app.onDrag=r=>{const p=drag_.p,q=p&&onTable(r,HB+16);if(q){p.x=[clamp(q[0],-200,200),clamp(q[1],-240,200),HB+10+p.k.c];p.q=[0,0,0,1]}}
 app.onDrop=()=>{const p=drag_.p;if(!p)return;drag_.p=null;p.held=null;const m=drag_.to.find(m=>m.z===squareAt(p.x[0],p.x[1])&&inBoard(p.x[0],p.x[1]));if(m&&st.busy&&!game.over){record(m,true);say('You played '+game.moves[game.moves.length-1]+'.')}else{if(drag_.to.length===0)say(RULES.inCheck(game.s)?'You are in check, and that piece cannot help.':'That piece has no move.');const a=drag_.from;handTo(p,a[0],a[1],a[2]-p.k.c,.25);p.slide.qb=drag_.q}}
 app.onHover=r=>{stage.style.cursor=(st.help&&under_(r,p=>p===st.help))||(yourTurn()&&under_(r,p=>p.side!==game.friend&&p.sq>=0))?'pointer':''}
 scene.labels=[{text:'Travel board, 18 mm squares',p:[-HALF,-40,HB],dx:-190,dy:-10},{text:'Dish for taken pieces',p:[DISH[1][0],DISH[1][1],DH],dx:40,dy:70},{text:'Tongs, folded in to walk',p:()=>{const i=sim.arm?1-sim.arm.leg:0;return at(mul(P3.robotBase(),frames(i,sim.q[i])[2]),[66,0,-20])},dx:60,dy:70},{text:'Your friend’s moves arrive here',p:()=>parts.phone,dx:-60,dy:-40}]
}
app.tick=dt=>{
 if(st.busy)st.time+=dt;feelTools();stepPieces(dt)
 if(audit.on&&++audit.n%24===0)audit_()
}
app.frame=dt=>{
 showThings()
 if(eyes.follow){const e=1-Math.exp(-dt/.4),b=bodyPose(),to=[b[0]*.6,b[1]*.6,40];view.at=view.at.map((x,k)=>x+(to[k]-x)*e)}
 if(performance.now()-eyes.shown>150){eyes.shown=performance.now();const w=st.what
  P3.stats([['Turn',game.over?'Game over':friendTurn()?'Your friend':'You'],['Moves played',game.moves.length],['Pieces carried',st.lifts],['Stood up again',st.stood],['Missed grips',st.missed],['Time',clock(st.time)],['Now',w]])
  $('#hand').disabled=!st.help;if($('#go').textContent!==(st.busy?'Playing':'Play'))marks()}
}
app.overlay=fg=>{
 fg.font='600 13px system-ui';fg.textBaseline='middle'
 if(drag_.p)for(const m of drag_.to){const q=placeOf(m.z),s=P3.project([q[0],q[1],HB]);if(!s)continue;fg.fillStyle=m.x?'#d0501fcc':'#1f7a4fcc';fg.beginPath();fg.arc(s[0],s[1],m.x?8:6,0,7);fg.fill();fg.strokeStyle='#ffffffcc';fg.lineWidth=1.5;fg.stroke()}
 if(st.aimAt&&sim&&!drag_.p)for(const [q,c] of [[st.aimAt.a,'#1f7a4f'],[st.aimAt.b,'#b8860b']]){const s=q&&P3.project([q[0],q[1],HB]);if(!s)continue;fg.strokeStyle=c;fg.lineWidth=2.5;fg.beginPath();fg.arc(s[0],s[1],10,0,7);fg.stroke()}
 const b=st.bubble;if(b&&st.time-b.t<14){const s=P3.project(parts.phone);if(s){const w=fg.measureText(b.text).width+22,x=clamp(s[0]-w*.6,6,stage.clientWidth-w-6),y=clamp(s[1]-44,22,stage.clientHeight-30);fg.fillStyle='#ffffffee';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y-15,w,30,9);fg.fill();fg.stroke();fg.fillStyle='#10261c';fg.fillText(b.text,x+11,y+1)}}
 if(st.help&&!st.help.gone){const s=P3.project(st.help.x);if(s){fg.strokeStyle='#d0501f';fg.lineWidth=3;fg.beginPath();fg.arc(s[0],s[1],16+3*Math.sin(performance.now()/200),0,7);fg.stroke()}}
}
// ---- checks for the tests
const audit={on:false,n:0,joints:0,board:0,edge:1e9,at:''}
function audit_(){
 if(sim.q.some((q,i)=>!allowed(i,q))||sim.bad.some(b=>b))audit.joints++
 const M=P3.robotBase(),e=HALF-.5
 for(let i=0;i<4;i++){if(sim.arm&&sim.arm.leg===i)continue;for(const b of boxes(i,sim.q[i])){const w={c:at(M,b.c),u:b.u.map(u=>[0,1,2].map(r=>M[r]*u[0]+M[4+r]*u[1]+M[8+r]*u[2])),e:b.e};if(boxHit(w,{c:[0,0,10],u:[[1,0,0],[0,1,0],[0,0,1]],e:[e,e,9.5]})){audit.board++;audit.at=st.what+' '+sim.pose.map(Math.round);break}}}
 for(const f of sim.feet)audit.edge=Math.min(audit.edge,f[0]-TABLE.x[0],TABLE.x[1]-f[0],f[1]-TABLE.y[0],TABLE.y[1]-f[1])
}
const report=()=>({t:Math.round(st.time),moves:game.moves.length,over:game.over,lifts:st.lifts,missed:st.missed,knocked:st.knocked,stood:st.stood,straight:st.straight,noPlan:st.noPlan,wrong:wrongs().length,what:st.what,busy:st.busy,joints:audit.joints,board:audit.board,edge:Math.round(audit.edge),at:audit.at,log:st.log.slice(-4),said:game.said.slice(0,90)})
room();Object.assign(view,VIEWS['Your seat'],{at:VIEWS['Your seat'].at.slice(),min:220,max:4000})
deal('mid')
if(live){page();app.speed=1;marks();P3.start();const more=()=>{const t=performance.now();while(!surveyed&&performance.now()-t<8)surveyed=surveyor.next().done;if(!surveyed)setTimeout(more,20)};setTimeout(more,300)}
return {game,st,pieces,audit,report,deal,bump,begin,halt,wrongs,giveHand,record,RULES,VIEWS,
 _:{stands,surveyAll,choose,chain,unfold,tipIK,tipAt,placeOf,restAt,canPolar,baseAt,LEAN,substep,KIND,standAt,gripOf,axis,tilt,upright,free,fix,transfer}}
})()
