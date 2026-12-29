'use strict'
// Never leave without your keys: an evening in which three things were dropped anywhere, and the morning after. Loaded after play3d.js.
// x east (the front door is at x = 900), y north, z up. mm, seconds, kg. The things are balls kept at fixed distances: they fall, bounce, slide
// and hang from the claw. The robot walks with the same gait and arm solver as on the other pages. It is not told where the things are:
// it gets rough distances from their tags (listen), and what its camera can see (look).
const LEAVING=(()=>{
const AREA={x0:-3900,x1:900,y0:-900,y1:1900}
const {box,roundBox,tube,cylinder,ring,cushion,merge,moved,view,scene,bot,app,TICK,wrap,add,sub,cross,norm}=P3,scl=P3.mulS,dot3=P3.dot,long=P3.len
const live=!!gl,hyp=Math.hypot
const put=live?P3.put:(g,o={})=>({model:P3.ONE,visible:true,mesh:{},glow:0,...o,paint(){}})
let seed=(live?Math.floor(Math.random()*1e9):7)|0
const rnd=()=>{seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}
const ran=(a,b)=>a+(b-a)*rnd(),pickOf=a=>a[Math.floor(rnd()*a.length)],ways=a=>[Math.cos(a*D),Math.sin(a*D)],bearing=(a,b)=>Math.atan2(b[1]-a[1],b[0]-a[0])/D
const smooth=u=>{u=clamp(u,0,1);return u*u*(3-2*u)}
const clock=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')

// ---- where the robot can go. Things on the floor are rectangles [middle x, middle y, heading, half length, half width].
const BODY=[138,-142,122]                                   // how far the standing robot reaches forward, back and to each side
const away=(p,r)=>{const c=Math.cos(r[2]*D),s=Math.sin(r[2]*D),dx=p[0]-r[0],dy=p[1]-r[1],a=Math.abs(c*dx+s*dy)-r[3],b=Math.abs(-s*dx+c*dy)-r[4];return hyp(Math.max(a,0),Math.max(b,0))+Math.min(0,Math.max(a,b))}
const clearance=(p,T)=>{let d=1e9;for(const r of T)d=Math.min(d,away(p,r));return d}
/** Can the robot stand at a pose? margin: space kept round it. */
function fits(pose,T,margin=6){
 const X=[BODY[0]+margin,60,-60,BODY[1]-margin],Y=[BODY[2]+margin,40,-40,-BODY[2]-margin],pts=X.flatMap(x=>Y.map(y=>toWorld(pose,[x,y])))
 for(const r of T){
  if(hyp(r[0]-pose[0],r[1]-pose[1])>r[3]+r[4]+290)continue
  for(const p of pts)if(away(p,r)<0)return false
  for(const [x,y] of [[1,1],[1,-1],[-1,1],[-1,-1],[0,1],[0,-1],[1,0],[-1,0],[.5,1],[.5,-1],[-.5,1],[-.5,-1]]){const q=toBody(pose,toWorld([r[0],r[1],r[2]],[x*r[3],y*r[4]]));if(q[0]<BODY[0]+margin&&q[0]>BODY[1]-margin&&Math.abs(q[1])<BODY[2]+margin)return false}
 }
 return true
}
const CELL=50,GX=Math.ceil((AREA.x1-AREA.x0)/CELL),GY=Math.ceil((AREA.y1-AREA.y0)/CELL)
const cellAt=p=>[clamp(Math.floor((p[0]-AREA.x0)/CELL),0,GX-1),clamp(Math.floor((p[1]-AREA.y0)/CELL),0,GY-1)],midOf=(i,j)=>[AREA.x0+(i+.5)*CELL,AREA.y0+(j+.5)*CELL]
/** Shortest way across the floor from a to b keeping `rad` from everything (less close to both ends): a list of points, or null. Without b: the walking distance to every cell. */
function way(a,b,T,rad=typeof SLIM==='number'?SLIM:180){
 const all=!b;if(all)b=a
 const N=GX*GY,g=new Float32Array(N).fill(1e9),from=new Int32Array(N).fill(-1),done=new Uint8Array(N),open=[],[bi,bj]=cellAt(b),[ai,aj]=cellAt(a),room=new Float32Array(N).fill(-1e3)
 const ends=p=>Math.min(hyp(p[0]-a[0],p[1]-a[1]),hyp(p[0]-b[0],p[1]-b[1]))
 const cost=n=>{const p=midOf(n%GX,Math.floor(n/GX));if(room[n]===-1e3)room[n]=clearance(p,T);const c=room[n];if(c>=rad+60)return 1;if(c>=rad)return 1.4;const e=ends(p);return e<400&&c>126?5:e<130&&c>60?12:0}
 const push=(n,f)=>{open.push([f,n]);let k=open.length-1;while(k){const q=k-1>>1;if(open[q][0]<=open[k][0])break;[open[q],open[k]]=[open[k],open[q]];k=q}}
 const pop=()=>{const t=open[0],l=open.pop();if(open.length){open[0]=l;let k=0;for(;;){let c=2*k+1;if(c>=open.length)break;if(c+1<open.length&&open[c+1][0]<open[c][0])c++;if(open[k][0]<=open[c][0])break;[open[c],open[k]]=[open[k],open[c]];k=c}}return t}
 const s=aj*GX+ai,t=bj*GX+bi;g[s]=0;push(s,0)
 while(open.length){
  const [,n]=pop();if(done[n])continue;done[n]=1;if(n===t&&!all)break
  const i=n%GX,j=Math.floor(n/GX)
  for(const [di,dj,l] of [[1,0,1],[-1,0,1],[0,1,1],[0,-1,1],[1,1,1.414],[1,-1,1.414],[-1,1,1.414],[-1,-1,1.414]]){
   const x=i+di,y=j+dj;if(x<0||y<0||x>=GX||y>=GY)continue;const m=y*GX+x;if(done[m])continue;const c=m===t?1:cost(m);if(!c)continue
   const d=g[n]+l*c;if(d<g[m]){g[m]=d;from[m]=n;push(m,all?d:d+hyp(x-bi,y-bj))}
  }
 }
 if(all)return p=>{const [i,j]=cellAt(p);let d=1e9;for(let y=Math.max(0,j-1);y<=Math.min(GY-1,j+1);y++)for(let x=Math.max(0,i-1);x<=Math.min(GX-1,i+1);x++)d=Math.min(d,g[y*GX+x]);return d*CELL}
 if(!done[t])return null
 const pts=[];for(let n=t;n!==s&&n>=0;n=from[n])pts.push(midOf(n%GX,Math.floor(n/GX)));pts.reverse();if(pts.length)pts[pts.length-1]=b.slice(0,2);else pts.push(b.slice(0,2))
 const out=[];let p=a.slice(0,2),k=0                        // straighten: skip points while the straight line keeps clear
 const free=(u,v)=>{const l=hyp(v[0]-u[0],v[1]-u[1]),q=Math.ceil(l/40)||1;for(let e=0;e<=q;e++){const w=[u[0]+(v[0]-u[0])*e/q,u[1]+(v[1]-u[1])*e/q];if(clearance(w,T)<(ends(w)<200?Math.min(rad,Math.max(60,Math.min(clearance(u,T),clearance(v,T)))):rad))return false}return true}
 while(k<pts.length){let m=k;for(let q=Math.min(pts.length-1,k+60);q>k;q--)if(free(p,pts[q])){m=q;break}out.push(pts[m]);p=pts[m];k=m+1}
 return out
}
/** Walk to a pose, nose first, and plan again every second or so in case something was moved. T: a function giving what is in the way. */
function* go(to,T,top=100){
 for(let n=0;n<60;n++){
  if(state.freeze&&state.freeze()){sim.order=[0,0,0];while(!P3.still())yield;return false}
  const w=way(sim.pose,to,T());if(!w){sim.order=[0,0,0];return false}
  let t=0,k=0
  while(k<w.length&&t<1.5&&!(state.freeze&&state.freeze())){
   const last=k===w.length-1,p=w[k],d=hyp(p[0]-sim.pose[0],p[1]-sim.pose[1]);if(d<(last?9:36)){k++;continue}
   const a=bearing(sim.pose,p),far=d>170||!last,want=far?a:to[2],da=wrap(want-sim.pose[2]),v=Math.min(top,d*2.4+8)*(far?Math.max(0,Math.cos(clamp(da*1.3,-90,90)*D)):1),e=(a-sim.pose[2])*D
   sim.order=P3.rein([v*Math.cos(e),v*Math.sin(e),clamp(da*2.2,-55,55)]);t+=TICK;yield
  }
  if(k>=w.length){yield* P3.walk(to,60,4,2.5);return true}
 }
 return false
}
const backOff=function*(d,T){for(const k of [1,.6,.3]){const p=toWorld(sim.pose,[-d*k,0]);if(fits([p[0],p[1],sim.pose[2]],T,0)){yield* P3.walk([p[0],p[1],sim.pose[2]],70,6,4);return}}}

// ---- the front left leg as an arm
const LEAN=P3.leanFor(0,legs.map((_,i)=>home(i)))
/** The pose from which the claw is at p (room) when p has to be at b, seen from the middle of the standing robot, and the robot heads for a. */
const poseFor=(p,a,b)=>{const w=toWorld([0,0,a],b);return [p[0]-w[0],p[1]-w[1],a]}
/** Lift the front left foot to use it as an arm, with the body leaning to exactly where the plan put it. */
function* armUp(pose){yield* P3.freeLeg(0);yield* P3.lean(toBody(sim.pose,toWorld(pose,LEAN)));yield* P3.wait(.12)}
/** Arm in a straight line to a point of the room, the joints solved again at every step. ik(point, claw) -> joints or null. False where it cannot follow. */
function* handLine(from,p,claw,ik,speed=90){
 const L=long(sub(p,from)),T=Math.max(.1,L/speed),c0=sim.arm.q[3];let ok=true
 for(let t=0;t<T;t+=TICK){const u=Math.min(1,(t+TICK)/T),q=ik(add(from,scl(sub(p,from),u)),c0+(claw-c0)*u);if(q&&Math.max(...q.slice(0,3).map((v,k)=>Math.abs(v-sim.arm.q[k])))<9)sim.arm={...sim.arm,q};else ok=false;yield}
 return ok
}

// ---- things: balls that keep their distances, 480 times a second. A rigid thing also pulls its balls back into shape. mm, s, kg.
const SUBS=2,HS=TICK/SUBS,GR=9810,bodies=[]
/** parts: [x,y,z,radius] of each ball; rigid: indexes that form one stiff piece; links: [i,j,length]; mass in kg. */
function thing(o){
 const n=o.parts.length,b={n,mu:.4,rigid:[],links:[],mass:.05,...o,X:o.parts.map(p=>p.slice(0,3)),P:o.parts.map(p=>p.slice(0,3)),V:o.parts.map(()=>[0,0,0]),r:o.parts.map(p=>p[3]),pin:null,asleep:false,still:0,lock:null,Q:[0,0,0,1]}
 if(b.rigid.length){const c=mean3(b.rigid.map(i=>o.parts[i]));b.rest=b.rigid.map(i=>sub(o.parts[i].slice(0,3),c))}
 bodies.push(b);return b
}
const mean3=a=>{const s=[0,0,0];for(const p of a)for(let k=0;k<3;k++)s[k]+=p[k]/a.length;return s}
const qrot=(q,v)=>{const [x,y,z,w]=q,tx=2*(y*v[2]-z*v[1]),ty=2*(z*v[0]-x*v[2]),tz=2*(x*v[1]-y*v[0]);return [v[0]+w*tx+y*tz-z*ty,v[1]+w*ty+z*tx-x*tz,v[2]+w*tz+x*ty-y*tx]}
/** The turn that fits the rest shape best to where the balls are now, starting from the last one (a few steps are enough). */
function fitTurn(b,c){
 const A=[[0,0,0],[0,0,0],[0,0,0]];b.rigid.forEach((i,k)=>{const p=b.X[i],r=b.rest[k];for(let j=0;j<3;j++)for(let m=0;m<3;m++)A[j][m]+=r[j]*(p[m]-c[m])})
 for(let n=0;n<4;n++){
  const R=[qrot(b.Q,[1,0,0]),qrot(b.Q,[0,1,0]),qrot(b.Q,[0,0,1])];let w=[0,0,0],d=1e-6;for(let j=0;j<3;j++){w=add(w,cross(R[j],A[j]));d+=dot3(R[j],A[j])}
  w=scl(w,1/(Math.abs(d)+1e-6));const a=long(w);if(a<1e-7)break
  const s=Math.sin(a/2)/a,[x,y,z,u]=[w[0]*s,w[1]*s,w[2]*s,Math.cos(a/2)],[X,Y,Z,U]=b.Q,q=[u*X+x*U+y*Z-z*Y,u*Y-x*Z+y*U+z*X,u*Z+x*Y-y*X+z*U,u*U-x*X-y*Y-z*Z],l=hyp(...q);b.Q=q.map(v=>v/l)
 }
}
const wakeUp=b=>{b.asleep=false;b.still=0}
/** Put a thing down somewhere: middle c, turned by quaternion Q, moving at v and spinning at w. */
function placeThing(b,c,Q=[0,0,0,1],v=[0,0,0],w=[0,0,0]){const m=mean3(b.parts);b.parts.forEach((p,i)=>{const d=qrot(Q,sub(p.slice(0,3),m));b.X[i]=add(c,d);b.P[i]=b.X[i].slice();b.V[i]=add(v,cross(w,d))});b.Q=Q.slice();b.pin=null;b.lock=null;wakeUp(b)}
const quatOf=(axis,a)=>{const s=Math.sin(a*D/2),n=norm(axis);return [n[0]*s,n[1]*s,n[2]*s,Math.cos(a*D/2)]}
const middle=b=>mean3(b.X)
/** Rubbing: take back at most mu x (how far it was pushed out) of the sideways movement of ball i since the last step. */
function rub(b,i,n,depth,mu,vx=0,vy=0,vz=0){const X=b.X[i],P=b.P[i],d=[X[0]-P[0]-vx,X[1]-P[1]-vy,X[2]-P[2]-vz],a=dot3(d,n),t=[d[0]-n[0]*a,d[1]-n[1]*a,d[2]-n[2]*a],l=hyp(...t);if(l<1e-9)return;const k=Math.min(1,mu*depth/l);X[0]-=t[0]*k;X[1]-=t[1]*k;X[2]-=t[2]*k}
function stepThings(floorAt,solids,extra){
 for(let s=1;s<=SUBS;s++){
  for(const b of bodies){
   if(b.asleep||b.lock||b.gone)continue
   for(let i=0;i<b.n;i++){const X=b.X[i],V=b.V[i];b.P[i]=X.slice();V[2]-=GR*HS;X[0]+=V[0]*HS;X[1]+=V[1]*HS;X[2]+=V[2]*HS}
   for(let it=0;it<3;it++){
    if(b.pin)b.X[b.pin.i]=add(b.pin.from,scl(sub(b.pin.to,b.pin.from),s/SUBS))
    for(const [i,j,l,rope] of b.links){const A=b.X[i],B=b.X[j],d=sub(B,A),e=long(d)||1e-6;if(rope&&e<l)continue;const wa=b.pin&&b.pin.i===i?0:1,wb=b.pin&&b.pin.i===j?0:1,k=(e-l)/e/(wa+wb||1);for(let q=0;q<3;q++){A[q]+=d[q]*k*wa;B[q]-=d[q]*k*wb}}
    if(b.rest){const c=mean3(b.rigid.map(i=>b.X[i]));fitTurn(b,c);const f=b.stiff??1;b.rigid.forEach((i,k)=>{const g=add(c,qrot(b.Q,b.rest[k])),X=b.X[i];for(let q=0;q<3;q++)X[q]+=(g[q]-X[q])*f})}
   }
   for(let i=0;i<b.n;i++){
    const X=b.X[i],r=b.r[i],g=floorAt(X[0],X[1])
    if(X[2]<g+r){const d=g+r-X[2];X[2]=g+r;rub(b,i,[0,0,1],d,b.mu)}
    for(const q of solids){
     if(X[0]<q[0]-r||X[0]>q[2]+r||X[1]<q[1]-r||X[1]>q[3]+r||X[2]<q[4]-r||X[2]>q[5]+r)continue
     const d=[X[0]-q[0]+r,q[2]+r-X[0],X[1]-q[1]+r,q[3]+r-X[1],q[4]>5?X[2]-q[4]+r:1e9,q[5]+r-X[2]];let k=0;d.forEach((v,j)=>{if(v<d[k])k=j})
     const n=[[-1,0,0],[1,0,0],[0,-1,0],[0,1,0],[0,0,-1],[0,0,1]][k];for(let j=0;j<3;j++)X[j]+=n[j]*d[k];rub(b,i,n,d[k],b.mu)
    }
   }
   if(extra)extra(b,s)
   let fast=0;for(let i=0;i<b.n;i++){const X=b.X[i],P=b.P[i],V=b.V[i];for(let k=0;k<3;k++)V[k]=(X[k]-P[k])/HS*(1-(b.drag??.4)*HS);const v=hyp(...V),m=b.top||4000;if(v>m)for(let k=0;k<3;k++)V[k]*=m/v;if(v>fast)fast=v}
   if(fast<(b.calm||22)&&!b.pin){b.still+=HS;if(b.still>.35){b.asleep=true;for(const V of b.V)V[0]=V[1]=V[2]=0}}else b.still=0
  }
 }
}

// ---- drawing helpers
const facing3=(o,z,x)=>{const c=norm(z),a=norm(sub(x,scl(c,dot3(x,c)))),b=cross(c,a);return [...a,0,...b,0,...c,0,...o,1]}   // a frame at o with its z along z and its x as near x as it can
const lay=(b,off=[0,0,0])=>{const c=mean3(b.rigid.map(i=>b.X[i])),x=qrot(b.Q,[1,0,0]),y=qrot(b.Q,[0,1,0]),z=qrot(b.Q,[0,0,1]);return mul([...x,0,...y,0,...z,0,...c,1],move(...off))}
const stick=(o,a,b)=>{const d=sub(b,a),l=long(d)||1,m=facing3(a,d,Math.abs(d[2])>.9*l?[1,0,0]:[0,0,1]);for(let k=8;k<11;k++)m[k]*=l;o.model=m}      // o: a bar from z=0 to z=1
/** A smooth closed shape from rings [z, x radius, y radius, x middle, y middle]. */
function loft(R,seg=22){const p=[],i=[],w=seg+1;for(const [z,a,b,cx=0,cy=0] of R)for(let j=0;j<=seg;j++){const t=j/seg*2*Math.PI;p.push(cx+Math.cos(t)*a,cy+Math.sin(t)*b,z)}for(let k=0;k<R.length-1;k++)for(let j=0;j<seg;j++){const a=k*w+j;i.push(a,a+1,a+w,a+1,a+w+1,a+w)}const g={p,i};g.n=P3.normals(p,i,true);return g}
function crosses(a,b,q){let lo=0,hi=1;for(const k of [0,1]){const d=b[k]-a[k],m=q[k],M=q[k+2];if(Math.abs(d)<1e-6){if(a[k]<m||a[k]>M)return false;continue}const s=(m-a[k])/d,t=(M-a[k])/d;lo=Math.max(lo,Math.min(s,t));hi=Math.min(hi,Math.max(s,t))}return lo<hi}
/** A wall that is left out of the picture when it stands between the viewer and what is looked at. */
const wall=(x0,x1,y0,y1,color,z0=0,z1=2300)=>put(box([x0,y0,z0],[x1,y1,z1]),{color,cast:false,shine:0,hide:e=>crosses(e,view.at,[x0,y0,x1,y1])})
function planks(x0,x1,y0,y1,w=112){
 const tones=['#b98d5f','#b28456','#c29768','#ac7f52'],pl=tones.map(()=>[]);let s=5;const r=()=>{s=(s*16807)%2147483647;return s/2147483647}
 for(let y=y0;y<y1-1;y+=w){let x=x0-r()*800;while(x<x1){const l=600+r()*700,a=Math.max(x,x0),b=Math.min(x+l,x1);if(b>a+2)pl[Math.floor(r()*4)].push(box([a+.7,y+.6,-14],[b-.7,Math.min(y+w,y1)-.6,0]));x+=l}}
 put(box([x0,y0,-16],[x1,y1,-1]),{color:'#5b432b',cast:false});pl.forEach((g,k)=>g.length&&put(merge(g),{color:tones[k],grain:[.0018,.03,.5],cast:false,shine:.1}))
}
function bubble(fg,p,text){
 const s=P3.project(p);if(!s)return;const W=stage.clientWidth;fg.font='600 14px system-ui';const max=Math.min(240,W-40),lines=[];let l='';for(const w of text.split(' ')){if(fg.measureText(l+w).width>max){lines.push(l.trim());l=''}l+=w+' '}lines.push(l.trim())
 const w=Math.max(...lines.map(t=>fg.measureText(t).width))+22,h=lines.length*19+13,x=clamp(s[0]-w*.35,8,W-w-8),y=clamp(s[1]-h-30,8,stage.clientHeight-h-8)
 fg.fillStyle='#ffffff';fg.strokeStyle='#10261c';fg.lineWidth=1.5;fg.beginPath();fg.roundRect(x,y,w,h,10);fg.fill();fg.stroke();const tx=clamp(s[0],x+16,x+w-16),ty=Math.max(y+h+8,Math.min(s[1]-8,y+h+30));fg.beginPath();fg.moveTo(tx-8,y+h-1);fg.lineTo(tx,ty);fg.lineTo(tx+8,y+h-1);fg.fill();fg.beginPath();fg.moveTo(tx-8,y+h);fg.lineTo(tx,ty);fg.lineTo(tx+8,y+h);fg.stroke()
 fg.fillStyle='#10261c';fg.textBaseline='middle';lines.forEach((t,k)=>fg.fillText(t,x+11,y+17+k*19))
}

// ---- what the page shows
const state={busy:false,time:0,what:'Waiting',stage:-1,said:'',log:[],talk:[]}
const say=t=>{if(state.said===t)return;state.said=t;const e=$('#task');if(e)e.textContent=t}
const phase=n=>{state.stage=n;document.querySelectorAll('#steps li').forEach((li,k)=>{li.className=k<n?'done':k===n?'now':''})}
/** A speech bubble. p: a function giving the point it belongs to. */
const speak=(who,p,text,left=3.5)=>{state.talk=state.talk.filter(b=>b.who!==who);state.talk.push({who,p,text,left})}
const cam_={follow:false,shown:0,auto:false}
function marks(){
 $('#pause').textContent=app.paused?'Play':'Pause';$('#follow').setAttribute('aria-pressed',cam_.follow);$('#labels').setAttribute('aria-pressed',scene.showLabels)
 document.querySelectorAll('#speeds button').forEach(b=>b.setAttribute('aria-pressed',b.textContent==='×'+app.speed));document.querySelectorAll('#colors button').forEach((b,k)=>b.setAttribute('aria-pressed',k===P3.finish))
}
function page(VIEWS,STEPS){
 P3.buttons('#views',Object.keys(VIEWS),n=>{const v=VIEWS[n];cam_.follow=cam_.auto=false;Object.assign(view,{az:v.az,el:v.el,dist:v.dist*(stage.clientWidth<520?1.35:1),at:(typeof v.at==='function'?v.at():v.at).slice()});marks()})
 P3.buttons('#speeds',['×1','×2','×4'],n=>{app.speed=+n.slice(1);marks()});P3.buttons('#colors',['Clay','Sage','Graphite'],n=>{P3.finish=['Clay','Sage','Graphite'].indexOf(n);marks()})
 $('#steps').innerHTML=STEPS.map(s=>'<li>'+s+'</li>').join('')
 $('#pause').onclick=()=>{app.paused=!app.paused;marks()};$('#follow').onclick=()=>{cam_.follow=!cam_.follow;cam_.auto=cam_.follow;marks()};$('#labels').onclick=()=>{scene.showLabels=!scene.showLabels;marks()}
 $('#plus').onclick=()=>{cam_.auto=false;P3.zoom(1/1.2)};$('#minus').onclick=()=>{cam_.auto=false;P3.zoom(1.2)}
 stage.addEventListener('pointermove',e=>{if(e.buttons)cam_.auto=false});stage.addEventListener('wheel',()=>{cam_.auto=false})
}
// ---- the home: a hall with the front door in its east end, open to the living room in the west
const DOOR={x:900,y0:-420,y1:420,len:830,t:44},BED_DOOR={y0:-700,y1:-60}
const solids=[]                                            // [x0,y0,x1,y1,z0,z1]
const solid=(x0,y0,x1,y1,z0,z1)=>{const s=[x0,y0,x1,y1,z0,z1];solids.push(s);return s}
solid(900,-1000,1010,-420,0,2300);solid(900,420,1010,1900,0,2300);solid(-3900,-1010,900,-900,0,2300);solid(-1500,750,900,860,0,2300);solid(-1500,860,-1390,1900,0,2300)
solid(-4010,-900,-3900,-700,0,2300);solid(-4010,-60,-3900,1900,0,2300);solid(-3900,1900,-1500,2010,0,2300)
const COUCH=[-3450,1020,-1900,1860],TABLE=[-3100,280,-2250,680],BENCH=[-1180,420,-280,750],HALLT=[-1420,-900,-760,-620],SHELF_Z=70,TOP_Z=845,HOOK=[250,722,1330]
solid(COUCH[0],COUCH[1],COUCH[2],COUCH[3],120,430);solid(COUCH[0],1620,COUCH[2],COUCH[3],120,840)
for(const x of [COUCH[0]+20,COUCH[2]-70])for(const y of [COUCH[1]+25,COUCH[3]-70])solid(x,y,x+50,y+50,0,120)
solid(...TABLE,370,400);for(const x of [TABLE[0]+25,TABLE[2]-65])for(const y of [TABLE[1]+25,TABLE[3]-65])solid(x,y,x+40,y+40,0,370)
solid(BENCH[0],BENCH[1],BENCH[2],BENCH[3],410,440);solid(BENCH[0],BENCH[1],BENCH[0]+24,BENCH[3],0,410);solid(BENCH[2]-24,BENCH[1],BENCH[2],BENCH[3],0,410);solid(BENCH[0]+24,BENCH[1]+10,BENCH[2]-24,BENCH[3],52,SHELF_Z)
solid(...HALLT,TOP_Z-30,TOP_Z);for(const x of [HALLT[0]+15,HALLT[2]-55])for(const y of [HALLT[1]+15,HALLT[3]-55])solid(x,y,x+40,y+40,0,TOP_Z-30)
solid(-3860,1560,-3560,1860,0,330);solid(730,560,890,720,0,520);solid(-3850,60,-3640,270,0,24)      // plant, umbrella stand, foot of the floor lamp
const RUG=[-3300,120,-2050,960],MATT=[430,-330,860,330],inBox=(q,x,y)=>x>q[0]&&x<q[2]&&y>q[1]&&y<q[3]
const floorAt=(x,y)=>inBox(MATT,x,y)?7:inBox(RUG,x,y)?6:0
bot.ground=floorAt
const DOCK=[560,-655,90],shoes=[]
const FURNITURE=solids.filter(s=>s[4]<118&&s[5]>10).map(s=>[(s[0]+s[2])/2,(s[1]+s[3])/2,0,(s[2]-s[0])/2,(s[3]-s[1])/2])

// ---- the things: each hangs on a short cord from a wooden bead that the claw can take from any side
const BEAD=12,ITEMS=[]
{const key=[[0,0,12,BEAD],[27,0,6,5]];for(const a of [-32,2,34])key.push([27+13*Math.cos(a*D),13*Math.sin(a*D),4,4],[27+58*Math.cos(a*D),58*Math.sin(a*D),4,4])
 ITEMS.push(thing({name:'keys',is:'are',mass:.06,parts:key,links:[[0,1,27,1],[1,2,13],[2,3,45],[1,4,13],[4,5,45],[1,6,13],[6,7,45]],mu:.35,drag:1.5}))
 const plate=(L,W,r)=>{const a=[[0,0,12,BEAD]];for(let i=0;i<4;i++)for(let j=0;j<3;j++)a.push([30+r+i*(L-2*r)/3,(j-1)*(W/2-r),r,r]);return a},rig=[...Array(12).keys()].map(k=>k+1)
 ITEMS.push(thing({name:'wallet',is:'is',mass:.08,parts:plate(94,72,6),rigid:rig,links:[[0,2,30,1]],mu:.45,drag:.8}))
 ITEMS.push(thing({name:'transit card',is:'is',mass:.025,parts:plate(90,58,2.4),rigid:rig,links:[[0,2,28,1]],mu:.35,drag:.8}))}
for(const b of ITEMS)b.where='floor'
const bead=b=>b.X[0]
const NAMES=[[COUCH,'couch'],[TABLE,'coffee table'],[BENCH,'shoe bench'],[HALLT,'hall table'],[[-200,600,520,760],'coat hook'],[MATT,'door mat']]
/** What a person would call the place. */
function placeName(p){
 if(p[2]>300)return p[2]>1100?'on a coat hook':p[1]<-500?'on the hall table':p[1]>900?'on the couch':p[0]<-1500?'on the coffee table':'on the shoe bench'
 for(const [q,n] of NAMES){if(n==='coat hook')continue;const d=hyp(Math.max(q[0]-p[0],0,p[0]-q[2]),Math.max(q[1]-p[1],0,p[1]-q[3]));if(d<1)return n==='door mat'?'on the door mat':n==='shoe bench'&&p[2]>40?'on the low shelf of the shoe bench':'under the '+n;if(d<230)return 'by the '+n}
 return p[0]<-1500?'on the living room floor':'on the hall floor'
}
/** Where a thing may not be left at the start: against the door, inside something. */
const okSpot=b=>{const p=bead(b);return p[0]>-3750&&p[0]<330&&p[1]>-780&&p[1]<1500&&b.X.every(q=>q.every(Number.isFinite))}
const wild={high:false,gone:false,hurry:false}
function drop(b,how){
 const Q=quatOf([ran(-1,1),ran(-1,1),ran(-.3,1)],ran(0,360)),spin=[ran(-6,6),ran(-6,6),ran(-9,9)]
 b.gone=false
 if(how==='gone'){b.gone=true;b.where='gone';placeThing(b,[5000,0,0]);b.asleep=true;return}
 b.where='floor'
 if(how==='table')placeThing(b,[ran(HALLT[0]+110,HALLT[2]-110),ran(-820,-720),TOP_Z+45],Q)
 else if(how==='hook'){placeThing(b,[HOOK[0],HOOK[1]-26,HOOK[2]-60],quatOf([0,1,0],90));const w=HOOK.slice();w[1]-=14;b.X[0]=w;b.P[0]=w.slice();b.hang=w}
 else if(how==='shelf')placeThing(b,[ran(BENCH[0]+110,BENCH[2]-110),BENCH[1]+48,SHELF_Z+50],quatOf([0,0,1],ran(50,130)))
 else if(how==='couch')placeThing(b,[ran(COUCH[0]+150,COUCH[2]-150),COUCH[1]-ran(5,30),ran(420,470)],Q,[ran(-150,150),ran(-260,260),0],spin)
 else if(how==='pocket')placeThing(b,[ran(-1300,200),ran(-450,250),ran(500,900)],Q,[ran(-700,500),ran(-600,600),ran(-100,300)],spin)
 else placeThing(b,[ran(-3300,-1500),ran(-650,100),ran(400,800)],Q,[ran(-500,500),ran(-500,500),0],spin)
}
let door={a:0,to:0},night=1,nightTo=1
function newEvening(o={}){
 app.job=null;person.on=false;person.gen=null;state.busy=false;state.done=false;state.result='';state.cut=false;state.morning=false;state.talk=[];state.time=0;state.minutes=22*60+ran(5,55);door.a=door.to=0;nightTo=1;heard.length=0;state.waitMorning=0;state.tapped=0;state.taken=[]
 shoes.length=0;for(let k=0;k<2;k++){const a=ran(-180,180);let c;for(let t=0;t<60;t++){c=[ran(-250,250),ran(150,500)];if(shoes.every(s=>hyp(s[0]-c[0],s[1]-c[1])>170)&&clearance(c,FURNITURE)>150)break}shoes.push([...c,a,138,48])}
 const plan=ITEMS.map(()=>pickOf(['pocket','pocket','couch','couch','shelf','room'])),high=wild.high||rnd()<.3,gone=wild.gone||rnd()<.18,ord=[0,1,2].sort(()=>rnd()-.5)
 if(high)plan[ord[0]]=ord[0]===0&&rnd()<.6?'hook':'table'
 if(gone)plan[ord[1]]='gone'
 {let used=false;plan.forEach((p,k)=>{if(p==='shelf'){if(used)plan[k]='pocket';used=true}})}
 ITEMS.forEach((b,k)=>{b.known=null;b.status='';b.tries=0;b.hang=null;b.lock=null;b.pin=null;b.quit=0;b.hidden=b.carry=false;b.ears=[];b.looks=[];b.where='floor'
  for(let t=0;t<40;t++){drop(b,plan[k]);if(b.gone||b.hang)break;const rest=bodies.filter(o=>o!==b);for(const o of rest){o.keep=o.asleep;o.asleep=true}
   for(let s=0;s<240*5&&!b.asleep;s++)stepThings(floorAt,solids);for(const o of rest)o.asleep=o.keep
   if(okSpot(b)&&(plan[k]!=='table'||bead(b)[2]>800)&&(plan[k]!=='shelf'||bead(b)[2]>SHELF_Z)&&ITEMS.slice(0,k).every(o=>o.gone||hyp(bead(o)[0]-bead(b)[0],bead(o)[1]-bead(b)[1])>260)&&shoes.every(s=>b.X.every(q=>away(q,s)>12)))break}
 })
 state.mood=wild.hurry?'late':pickOf(['calm','calm','hurry','late']);P3.teleport(DOCK[0],DOCK[1],DOCK[2]);set.height=34
}
const things=(skip)=>{
 const T=[...FURNITURE,...shoes];for(const b of ITEMS)if(b!==skip&&!b.gone&&b.where==='floor'&&bead(b)[2]<115&&!b.lock){const c=middle(b),d=sub(c,bead(b));T.push([c[0],c[1],bearing([0,0],d),62,42])}
 if(person.on&&hyp(person.p[0]-sim.pose[0],person.p[1]-sim.pose[1])>260)T.push([person.p[0],person.p[1],0,120,120]);return T
}

// ---- hearing and seeing. A tag tells only how far it is, and not exactly; the camera sees what is in front of it and not hidden.
const heard=[],EYE=[71,0,48],FOV=33,SEE=1900
const eyeAt=()=>at(P3.robotBase(),EYE)
function listen(){
 const e=eyeAt();heard.push({p:e});state.ring=1
 ITEMS.forEach((b,k)=>{if(b.gone||b.where==='person')return;const d=long(sub(bead(b),e)),s=50+.07*d;b.ears=(b.ears||[]);b.ears.push({p:e,d:Math.max(30,d+s*(rnd()+rnd()+rnd()-1.5)*1.15),w:1/(s*s)})})
}
/** Where the distances heard so far agree best: the place, and how much better a high place explains them than a low one. */
function reckon(b){
 const best={}
 for(const z of [15,75,430,850,1300]){const hi=z>300;for(let x=AREA.x0+50;x<AREA.x1;x+=100)for(let y=AREA.y0+50;y<AREA.y1;y+=100){if(x>-1500&&y>750)continue;let c=0;for(const m of b.ears){const e=hyp(x-m.p[0],y-m.p[1],z-m.p[2])-m.d;c+=e*e*m.w}if(!best[hi]||c<best[hi].c)best[hi]={c,p:[x,y,z]}}}
 const h=best[true],l=best[false];return h.c<l.c?{p:h.p,high:l.c-h.c}:{p:l.p,high:l.c-h.c}
}
/** Is the straight line from a to b free of furniture? */
function clearLine(a,b){
 for(const s of solids){let lo=0,hi=.97;for(let k=0;k<3;k++){const d=b[k]-a[k],m=[s[0],s[1],s[4]][k]+3,M=[s[2],s[3],s[5]][k]-3;if(Math.abs(d)<1e-6){if(a[k]<m||a[k]>M){hi=-1;break}continue}const u=(m-a[k])/d,v=(M-a[k])/d;lo=Math.max(lo,Math.min(u,v));hi=Math.min(hi,Math.max(u,v))}if(lo<hi)return false}
 return true
}
function look(){
 const e=eyeAt(),h=bodyPose()[2];state.flash=1
 for(const b of ITEMS){if(b.gone||b.where!=='floor'||b.known)continue;const p=bead(b),d=hyp(p[0]-e[0],p[1]-e[1]);if(d>SEE||Math.abs(wrap(bearing(e,p)-h))>FOV||p[2]>e[2]+d*.45||!clearLine(e,[p[0],p[1],p[2]+4]))continue;b.known='seen'}
}
// ---- the claw
const GRIP=[58,0,14.5],OPENED=46,HELD=27
const spots_=[[120,60],[124,46],[124,34],[118,74],[112,90],[130,58],[130,40],[116,30],[100,105],[158,62],[158,45],[166,60],[166,42],[172,55],[160,84]]
const reachG=(p,claw)=>P3.reach(0,back(P3.robotBase(),p),GRIP,claw,-90,-150,-8)
const planG=(b,z,claw)=>P3.reach(0,[b[0]-LEAN[0],b[1]-LEAN[1],z-set.height],GRIP,claw,-90,-150,-8)
const UP=[[0,32],[8,30],[14,26],[0,22],[8,18]]
const FEET=legs.map((_,i)=>home(i))
function standFor(b,T){
 const p=bead(b);let best=null;const walk=way(sim.pose,null,T)
 for(let a=-180;a<180;a+=15)for(const s of spots_){
  const pose=poseFor(p,a,s),z=p[2]-floorAt(pose[0],pose[1]);if(!planG(s,z,OPENED)||!UP.some(u=>planG([s[0]+u[0],s[1]],z+u[1],OPENED))||!fits(pose,T,5))continue
  if(b.X.some((q,i)=>{if(!i)return false;const l=toBody(pose,q);return FEET.some(f=>hyp(l[0]-f[0],l[1]-f[1])<24)}))continue
  const pre=[-130,-60,0].map(x=>toWorld(pose,[x,0])).find(q=>fits([q[0],q[1],a],T,8));if(!pre)continue
  const l=walk(pre);if(l>1e8)continue;const c=l+spots_.indexOf(s)*20+Math.abs(wrap(a-sim.pose[2]));if(!best||c<best.c)best={pose,pre:[pre[0],pre[1],a],c}
 }
 return best
}
// over the tray: high first, so that what hangs from the bead comes over the rim, then low and further in
const HIGH=[32,111,3],INN=[[40,105,-48],[36,99,-51],[52,102,-54],[24,111,-36],[44,114,-6]]
function* fetchOne(b){
 for(let n=0;n<240*5&&b.where==='loose';n++)yield;if(b.where==='loose')b.where='floor'
 const T=things(b),st=standFor(b,T);if(!st)return 'noroom'
 state.what='Walking to the '+b.name;say('There '+(b.is==='are'?'are':'is')+' the '+b.name+', '+placeName(bead(b))+'. Walking round to where the claw can take the bead.')
 const was=bead(b).slice();if(!(yield* go(st.pre,()=>things(b))))return 'noroom'
 yield* P3.walk(st.pose,55,2.5,1.2);if(long(sub(bead(b),was))>25||b.where!=='floor')return 'moved'
 state.what='Picking up the '+b.name;say('Standing on three feet. The claw closes on the bead, and the '+b.name+' '+(b.is==='are'?'come':'comes')+' up with it: about '+Math.round(b.mass*1000)+' g.')
 yield* armUp(st.pose);const p=bead(b),M=P3.robotBase(),hov=UP.map(u=>add(p,[M[0]*u[0],M[1]*u[0],u[1]])).find(q=>reachG(q,OPENED))
 let got=false
 if(hov){
  yield* P3.armVia(reachG(hov,OPENED),200);yield* handLine(hov,p,OPENED,reachG,80);yield* P3.arm([...sim.arm.q.slice(0,3),HELD],160)
  const c=at(P3.legFrames()[0][2],GRIP);if(long(sub(c,bead(b)))<15){got=true;wakeUp(b);b.where='claw';b.pin={i:0,from:bead(b).slice(),to:c}}
 }
 if(!got){yield* P3.plantLeg();return 'missed'}
 const up=[70,50,30].map(z=>add(p,[M[0]*6,M[1]*6,z])).find(q=>reachG(q,HELD));if(up)yield* handLine(p,up,HELD,reachG,90)
 yield* P3.armVia([...HIGH,HELD],130);yield* P3.wait(.25);state.what='Into the tray';const inn=INN[ITEMS.filter(o=>o.where==='tray').length]||INN[0]
 yield* P3.arm([...inn,HELD],70);yield* P3.wait(.2);yield* P3.arm([...inn,OPENED],200);b.pin=null;b.where='loose';wakeUp(b)
 yield* P3.wait(.5);yield* P3.arm([...HIGH,OPENED],150);yield* P3.plantLeg();for(let n=0;n<240*2&&b.where==='loose';n++)yield
 return b.where==='tray'?'ok':'fell'
}
/** A place to stand from which it could see a spot, not looked from before. */
function vantage(p,b,T){
 let best=null;const walk=way(sim.pose,null,T)
 for(const r of [420,600,800,1050])for(let k=0;k<16;k++){
  const u=ways(k*22.5),q=[p[0]+u[0]*r,p[1]+u[1]*r];if(q[0]<AREA.x0+170||q[0]>AREA.x1-170||q[1]<AREA.y0+170||q[1]>AREA.y1-170||clearance(q,T)<185)continue
  const a=bearing(q,p),old=(b.looks||[]).filter(o=>hyp(o[0]-q[0],o[1]-q[1])<330).length;if(!clearLine([q[0],q[1],82],[p[0],p[1],20])&&old<9&&r>420)continue
  const l=walk(q);if(l>1e8)continue;const c=l+old*2500+Math.abs(r-600)*.3;if(!best||c<best.c)best={pose:[q[0],q[1],a],c}
 }
 return best&&best.pose
}
const open_=()=>ITEMS.filter(b=>!b.status&&b.where!=='tray')
function* find(b){
 for(let n=0;n<14;n++){
  if(b.known)return true
  const E=reckon(b);state.guess={p:E.p,b}
  if(b.ears.length>=5&&E.high>(n>8?1:4)){b.status='high';b.place=placeName(E.p);return false}
  const T=things(),v=vantage(E.p,b,T);if(!v)return false
  state.what='Following the '+b.name;say('The tag on the '+b.name+' sounds about '+(b.ears[b.ears.length-1].d/1000).toFixed(1)+' m away. Walking to where it could be, and looking.')
  if(!(yield* go(v,()=>things(),115)))return false
  yield* P3.wait(.35);(b.looks=b.looks||[]).push([sim.pose[0],sim.pose[1]]);listen();look();yield* P3.wait(.5)
 }
 return !!b.known
}
const STEPS=['Evening: listen for the tags, work out where each thing is','Go there and look','Take it by the bead, into the tray','Say what it cannot reach or cannot find','Wait by the front door, out of the way of the door','Morning: see what is taken, tap if something is left']
const inTray=()=>ITEMS.filter(b=>b.where==='tray'),mouth=()=>at(P3.robotBase(),[20,0,140])
const list=a=>a.length<2?a.join(''):a.slice(0,-1).join(', ')+' and '+a[a.length-1]
function* evening(){
 state.busy=true;state.done=false;for(const b of ITEMS){if(b.status!=='high')b.status=b.where==='tray'?'tray':'';b.ears=[];b.looks=[];b.quit=0;if(b.where==='floor')b.known=null}heard.length=0
 phase(0);state.what='Listening';say('Good night. Listening for the three tags: each one says how far away it is, give or take.');yield* P3.wait(.4);listen();look();yield* P3.wait(1)
 for(let turn=0;turn<40;turn++){
  const L=open_();if(!L.length||person.on)break
  const mute=L.filter(b=>!b.ears.length&&!b.known);if(mute.length&&heard.length>=3)for(const b of mute){b.status='gone';phase(3);say('It has listened in three places and never heard the '+b.name+'.');yield* P3.wait(.6)}
  const C=open_().filter(b=>b.ears.length||b.known);if(!C.length){if(!open_().length)break;const v=[-1300-rnd()*300,-300+rnd()*200,180];phase(0);say('No sound from the '+open_()[0].name+' here. Listening somewhere else.');yield* go(v,()=>things(),115);listen();look();yield* P3.wait(.5);continue}
  const far=b=>{const p=b.known?bead(b):reckon(b).p;return hyp(p[0]-sim.pose[0],p[1]-sim.pose[1])+(b.quit||0)*3000},b=C.sort((x,y)=>far(x)-far(y))[0]
  if(!b.known){phase(1);if(!(yield* find(b))&&!b.status){if((b.quit=(b.quit||0)+1)>2){b.status='lost';b.place=placeName(reckon(b).p)}continue}}
  if(b.known&&bead(b)[2]>130&&!b.status){b.status='high';b.place=placeName(bead(b));phase(3);say('There '+(b.is==='are'?'are':'is')+' the '+b.name+', '+b.place+', '+Math.round(bead(b)[2]/10)+' cm up. The claw gets to about 10 cm. Out of reach.');speak('robot',mouth,'I can see your '+b.name+' '+b.place+'. Too high for me.',4);yield* P3.wait(1.5);continue}
  if(b.status){phase(3);say('It has been all round, and the '+b.name+' never '+(b.is==='are'?'sound':'sounds')+' nearer than '+(Math.min(...b.ears.map(e=>e.d))/1000).toFixed(1)+' m. So '+(b.is==='are'?'they are':'it is')+' above it: '+b.place+'. Out of reach.');speak('robot',mouth,'The '+b.name+' '+b.is+' '+b.place+'. Too high for me.',4);yield* P3.wait(1.5);continue}
  phase(2);const r=yield* fetchOne(b);state.log.push(b.name+': '+r)
  if(r==='ok'){b.status='tray';say('The '+b.name+' '+b.is+' in the tray.')}else if(r==='noroom'){if((b.quit=(b.quit||0)+1)>1){b.status='stuck';b.place=placeName(bead(b));say('It can see the '+b.name+' '+b.place+', but there is no place to stand from which the claw gets there.');yield* P3.wait(1.2)}}
  else if((b.quit=(b.quit||0)+.4)>3){b.status='stuck';b.place=placeName(bead(b))}
  listen();look()
 }
 phase(4);state.what='Walking to the door';say('Off to the front door, to the side where the door does not swing.')
 if(!person.on||hyp(person.p[0]-sim.pose[0],person.p[1]-sim.pose[1])>1500)yield* go(DOCK,()=>things(),115)
 if(!person.on){state.what='Waiting for the morning';say('Waiting beside the door with '+(inTray().length?'the '+list(inTray().map(b=>b.name)):'an empty tray')+'.'+report());yield* P3.wait(2.5);nightTo=0;for(let t=0;t<2.6;t+=TICK){state.minutes=t<.1?state.minutes:7*60+10+t*10;yield}person.gen=leaves();person.on=true}
 yield* watch()
}
const report=()=>{const s=ITEMS.filter(b=>['high','stuck','lost','gone'].includes(b.status)).map(b=>b.status==='gone'?'It cannot hear the '+b.name+' anywhere in these rooms.':b.status==='lost'?'It could not find the '+b.name+', but '+(b.is==='are'?'they are':'it is')+' somewhere '+b.place+'.':'The '+b.name+' '+b.is+' '+b.place+', out of its reach.');return s.length?' '+s.join(' '):''}
/** Morning: the robot stands still and keeps count. */
function* watch(){
 phase(5);state.what='Counting';let greeted=false
 while(person.on){
  const d=hyp(person.p[0]-sim.pose[0],person.p[1]-sim.pose[1])
  if(!greeted&&d<2600){greeted=true;const n=inTray(),bad=ITEMS.filter(b=>b.where!=='tray'&&b.where!=='person');speak('robot',mouth,(n.length?'Your '+list(n.map(b=>b.name))+'.':'Good morning. The tray is empty.')+bad.map(b=>b.status==='gone'?' I cannot hear your '+b.name+' at home.':b.place?' Your '+b.name+' '+b.is+' '+b.place+'.':'').join(''),6);say('It says what it has, and what it does not have.')}
  const left=inTray()
  if(greeted&&person.leaving&&left.length&&state.tapped<2&&(state.tapped===0||door.a>25)){
   state.tapped++;state.what='Tapping';say('The '+list(left.map(b=>b.name))+' '+(left.length>1||left[0].is==='are'?'are':'is')+' still on the tray and the person is going. Tap, tap, tap.')
   speak('robot',mouth,'Wait! Your '+list(left.map(b=>b.name))+'!',3.5);yield* taps();state.what='Counting'
  }
  yield
 }
 const left=inTray();state.busy=false;state.done=true;phase(left.length?5:6);state.what='Done'
 const short=ITEMS.filter(b=>b.where!=='person');state.result=short.length?'without':'all'
 if(!short.length)say('Out of the door with keys, wallet and card. '+(state.tapped?'The tapping was needed today.':'No tapping needed today.'))
 else if(left.length){say('Gone, without the '+list(left.map(b=>b.name))+'. It does not run after anybody and it does not block the door. It sends one message instead.');speak('robot',mouth,'Message sent: your '+list(left.map(b=>b.name))+' '+(left.length>1||left[0].is==='are'?'are':'is')+' still here.',6)}
 else say('Gone, without the '+list(short.map(b=>b.name))+'. '+(state.cut?"It had no time to finish: ":"The robot had said so: ")+''+short.map(b=>b.status==='gone'?'it never heard the '+b.name+' at home':'the '+b.name+' '+b.is+' '+(b.place||'still lying somewhere')).join('; ')+'.')
}
function* taps(){
 yield* P3.freeLeg(1);const q=sim.arm.q.slice(),u=[q[0],q[1]+26,q[2]+8,q[3]]
 for(let k=0;k<3;k++){yield* P3.arm(u,420);yield* P3.arm(q,520);state.tap=1;yield* P3.wait(.1)}
 yield* P3.plantLeg()
}
function* halt(){
 state.what='Stopping';sim.order=[0,0,0]
 if(sim.arm){const b=ITEMS.find(o=>o.where==='claw');if(b){b.pin=null;b.where='loose';wakeUp(b);yield* P3.wait(.4)}yield* P3.plantLeg()}else if(sim.leanAim)yield* P3.lean(null)
 while(!P3.still())yield;for(const b of ITEMS)if(b.where==='loose')b.where='floor'
 state.busy=false;phase(-1);state.what='Stopped';if(person.on)state.morning=true;say('Stopped. '+(person.on?'The robot stands still, and the person carries on without it. ':'')+(inTray().length?'The '+list(inTray().map(b=>b.name))+' '+(inTray().length>1||inTray()[0].is==='are'?'are':'is')+' in the tray. ':'')+(person.on?'Press the button and it goes on keeping count.':'Press the button to go on from here.'))
}

// ---- the person: a jointed figure whose steps, bending and reaching are worked out from where the feet and the hand have to be
const person={on:false,p:[-3800,-380],a:0,v:0,ph:0,amp:0,c:0,h:0,hand:null,gen:null,leaving:false,J:null}
const THIGH=425,SHIN=415,ARM_=285,FORE=300
function mid2(a,b,l1,l2,pole){const d=sub(b,a),l=Math.min(long(d),l1+l2-1),n=norm(d),x=(l1*l1-l2*l2+l*l)/(2*l),h=Math.sqrt(Math.max(0,l1*l1-x*x)),p=norm(sub(pole,scl(n,dot3(pole,n))));return add(a,add(scl(n,x),scl(p,h)))}
/** Joints of the figure. c: how far it is crouched, 0 to 1. */
function pose3(w,c=w.c){
 const u=ways(w.a),L=[-u[1],u[0],0],F=[u[0],u[1],0],W=(f,l,z)=>[w.p[0]+u[0]*f-u[1]*l,w.p[1]+u[1]*f+u[0]*l,z],S=Math.min(330,120+w.v*.17)*w.amp
 const pz=903-14*w.amp*Math.abs(Math.sin(w.ph*Math.PI*2))-520*c,pel=W(-150*c,0,pz),lean=(4+3*w.amp+62*c)*D,upv=add(scl(F,Math.sin(lean)),[0,0,Math.cos(lean)])
 const J={pel,F,L,up:upv,neck:add(pel,scl(upv,500)),legs:[],arms:[]};J.head=add(J.neck,add(scl(norm(add(upv,[0,0,.8])),120),scl(F,18)))
 for(const s of [1,-1]){
  const t=(w.ph+(s>0?0:.5))%1,st=.6;let f,z=0,tilt=0;if(t<st)f=S*(1-2*t/st);else{const e=(t-st)/(1-st);f=S*(-1+2*smooth(e));z=95*w.amp*Math.sin(Math.PI*e);tilt=-28*w.amp*Math.sin(Math.PI*2*e)}
  const hip=add(pel,add(scl(L,88*s),[0,0,-20])),an=W(f-20+40*c*(s>0?1:-1),(95+30*c)*s,82+z+45*c*(s<0?1:0)),knee=mid2(hip,an,THIGH,SHIN,add(F,scl(L,.12*s)));J.legs.push({hip,knee,an,tilt:tilt-(s<0?28*c:0)})
  const sh=add(add(J.neck,scl(upv,-48)),scl(L,178*s)),sw=-Math.sin(w.ph*2*Math.PI+(s>0?0:Math.PI))*24*w.amp*D,free=add(sh,add(scl(F,Math.sin(sw+.1)*520+60*c),add(scl(L,38*s),[0,0,-Math.cos(sw)*535+90*c])))
  let hand=free;if(s===w.side&&w.hand)hand=add(free,scl(sub(w.hand,free),smooth(w.h)));{const d=sub(hand,sh),l=long(d);if(l>578)hand=add(sh,scl(d,578/l))}
  J.arms.push({sh,el:mid2(sh,hand,ARM_,FORE,add(scl(F,-1),[0,0,-.5])),hand,s})
 }
 return J
}
person.side=-1
function* stroll(to,v){
 const w=person,pts=way(w.p,to,things().filter(r=>r[3]!==62||r[4]!==42).filter(r=>r[2]!==0||r[3]!==120),230)||[to]
 for(const p of pts)while(hyp(p[0]-w.p[0],p[1]-w.p[1])>(p===pts[pts.length-1]?25:130)){const d=hyp(p[0]-w.p[0],p[1]-w.p[1]),e=wrap(bearing(w.p,p)-w.a);w.a+=clamp(e*6,-260,260)*TICK;const go_=Math.min(v,d*3+60)*(Math.abs(e)>60?.15:1);w.v+=clamp(go_-w.v,-3500*TICK,2600*TICK);const u=ways(w.a);w.p=[w.p[0]+u[0]*w.v*TICK,w.p[1]+u[1]*w.v*TICK];if(Math.abs(e)<50&&d<150){w.p=[w.p[0]+(p[0]-w.p[0])*.02,w.p[1]+(p[1]-w.p[1])*.02]}yield}
 w.v=0
}
function* face(p){for(let n=0;n<240*2;n++){const e=wrap(bearing(person.p,p)-person.a);if(Math.abs(e)<4)break;person.a+=clamp(e*6,-220,220)*TICK;yield}}
/** Reach a point with one hand, bending as far as that needs. */
function* reachFor(p,quick=1){
 const w=person,L=ways(w.a+90),s=(p[0]-w.p[0])*L[0]+(p[1]-w.p[1])*L[1];w.side=s>0?1:-1;w.hand=p.slice();let c=0;for(;c<1;c+=.03){w.h=1;const J=pose3(w,c),a=J.arms.find(q=>q.s===w.side);if(long(sub(a.hand,p))<12)break}w.h=w.h0||0
 c=Math.min(1,Math.max(c+.02,c));const c0=w.c,T=Math.max(.25,Math.abs(c-c0)*1.1)/quick;for(let t=0;t<T;t+=TICK){w.c=c0+(c-c0)*smooth(t/T);w.h=Math.max(w.h,smooth((t/T-.35)/.65));yield}w.c=c;w.h=w.h0=1
}
function* relax(up=true){const w=person,c0=w.c,T=up?.35+.6*c0:.3;for(let t=0;t<T;t+=TICK){w.h=1-smooth(t/T*1.6);if(up)w.c=c0*(1-smooth(t/T));yield}w.h=w.h0=0;w.hand=null;if(up)w.c=0}
function* pocket(b){const w=person;b.pin=null;b.lock=null;b.where='person';b.carry=true;wakeUp(b);const from=bead(b).slice(),J=pose3(w),hip=add(J.pel,add(scl(J.L,170*w.side),[0,0,-30]));for(let t=0;t<.4;t+=TICK){w.hand=add(from,scl(sub(hip,from),smooth(t/.4)));yield}b.carry=false;b.hidden=true;b.asleep=true;state.taken.push(b.name)}
const TAKES={calm:.97,hurry:.72,late:.6},HEARS={calm:.97,hurry:.85,late:.6}
function* leaves(){
 const w=person,m=state.mood,v={calm:950,hurry:1350,late:1500}[m];Object.assign(w,{p:[-3830,-380],a:0,v:0,c:0,h:0,h0:0,hand:null,leaving:false,first:true})
 const near_=()=>{const q=toWorld(sim.pose,[470,-60]);return [q[0],q[1]]},say_=(t,s)=>speak('person',()=>add(pose3(w).head,[0,0,140]),t,s)
 say_({calm:'Morning!',hurry:'I have to run.',late:'I am so late!'}[m],2.5)
 const skip=m==='late'&&rnd()<.45&&!hyp(sim.pose[0]-DOCK[0],sim.pose[1]-DOCK[1])<400
 if(!skip&&(inTray().length||m==='calm')){
  yield* stroll(near_(),v);yield* face(sim.pose);const n=inTray();if(m==='calm')yield* P3.wait(.6)
  for(const b of n)if(rnd()<TAKES[m]){yield* reachFor(bead(b),m==='calm'?1:1.6);yield* pocket(b)}
  yield* relax()
 }
 for(const b of ITEMS.filter(o=>o.status==='high'&&o.where==='floor'))if(rnd()<(m==='calm'?1:.6)&&!skip){
  const p=bead(b);say_('Ah, up there.',2);yield* stroll(p[2]>1100?[p[0],p[1]-420]:p[1]<-500?[p[0],-390]:p[1]>900?[p[0],COUCH[1]-260]:p[0]<-1500?[p[0],90]:[p[0],BENCH[1]-300],v);yield* face(p);yield* reachFor(p);b.hang=null;yield* pocket(b);yield* relax()}
 w.leaving=true
 for(let round=0;round<3;round++){
  const c=state.tapped;yield* stroll([420,-60],v);yield* face([900,-60]);door.to=84;for(let t=0;t<.9;t+=TICK){if(state.tapped>c&&t>.3)break;yield}
  const back_=inTray().length>0&&state.tapped>w.answered&&rnd()<HEARS[m];w.answered=state.tapped
  if(!back_){if(inTray().length&&state.tapped<2){for(let t=0;t<1.6&&state.tapped<2;t+=TICK)yield;yield* P3.wait(.7);w.answered=state.tapped;if(rnd()>=HEARS[m]*.8)break}else break}
  w.leaving=false;say_('Oh! Thank you.',2.5);if(hyp(sim.pose[0]-DOCK[0],sim.pose[1]-DOCK[1])<300)door.to=door.a>30?84:0
  yield* stroll(near_(),v);yield* face(sim.pose);for(const b of inTray()){yield* reachFor(bead(b),1.6);yield* pocket(b)}yield* relax();w.leaving=true
 }
 while(door.a<70)yield
 yield* stroll([1750,-40],v);door.to=0;while(door.a>2)yield;w.on=false
}
person.answered=0
state.freeze=()=>person.on&&hyp(person.p[0]-sim.pose[0],person.p[1]-sim.pose[1])<1500   // it stands still when somebody walks near it

// ---- every tick
let Mwas=null
/** The robot's back as a landscape in its own frame: tray floor, rim, the ledge round it, the camera's tower. */
const deck=(x,y)=>x>53&&x<72&&Math.abs(y)<14?66:Math.abs(x)<55&&Math.abs(y)<49?44:Math.abs(x)<63&&Math.abs(y)<57?59:Math.abs(x)<68&&Math.abs(y)<77?54:-1e3
function onRobot(b,s){
 if(b.where==='floor'&&!b.near)return
 const M=P3.robotBase(),O=Mwas||M
 for(let i=0;i<b.n;i++){
  const p=back(M,b.X[i]),r=b.r[i],h=deck(p[0],p[1]);if(h<0||p[2]>h+r||p[2]<4)continue
  let n=[0,0,1],d=h+r-p[2];if(h>50){for(const [k,l] of [[0,1],[0,-1],[1,1],[1,-1]]){let e=0;for(;e<40;e+=2){const q=p.slice();q[k]+=l*e;if(deck(q[0],q[1])<p[2]-r)break}if(e<d&&e<40){d=e;n=[0,0,0];n[k]=l}}}
  const w=[0,1,2].map(k=>M[k]*n[0]+M[4+k]*n[1]+M[8+k]*n[2]),o=at(M,back(O,b.P[i])),mv=sub(o,b.P[i]);for(let k=0;k<3;k++)b.X[i][k]+=w[k]*Math.min(d,6);rub(b,i,w,d,.35,mv[0]/SUBS,mv[1]/SUBS,mv[2]/SUBS)
 }
}
function tick(dt){
 if(state.busy){state.time+=dt;if(night>.5)state.minutes+=dt/60}
 const M=P3.robotBase(),c=sim.arm&&sim.arm.leg===0?at(P3.legFrames()[0][2],GRIP):null
 for(const b of ITEMS){
  if(b.hang){b.pin={i:0,from:b.hang,to:b.hang};b.still=0}
  if(b.where==='claw'&&c){b.pin={i:0,from:b.pin.to,to:c}}
  if(b.carry){const J=pose3(person),a=J.arms.find(q=>q.s===person.side);b.pin={i:0,from:b.pin?b.pin.to:bead(b).slice(),to:a.hand}}
  if(b.where==='user'&&state.drag)b.pin={i:0,from:b.pin?b.pin.to:bead(b).slice(),to:state.drag}
  if(b.lock){for(let i=0;i<b.n;i++){b.X[i]=at(M,b.lock[i]);b.P[i]=b.X[i].slice()}}
  b.near=b.where!=='floor'
 }
 stepThings(floorAt,solids,onRobot);Mwas=M
 for(const b of ITEMS)if(b.where==='loose'){const l=b.X.map(p=>back(M,p)),m=mean3(l),is=Math.abs(m[0])<60&&Math.abs(m[1])<56&&m[2]>38&&hyp(l[0][0],l[0][1])<110;if(is&&(b.asleep||b.slow>.5)&&!sim.moving){b.where='tray';b.lock=l;b.Ql=null}else{let f=0;for(const v of b.V)f=Math.max(f,hyp(...v));b.slow=f<60?(b.slow||0)+dt:0;if(m[2]+sim.h<30&&b.asleep){b.where='floor';b.known='seen'}else if((b.slack=(b.slack||0)+dt)>1.8){b.slack=0;if(is){b.where='tray';b.lock=l}else if(m[2]+sim.h<45){b.where='floor';b.known='seen'}}}}else b.slack=0
 if(person.on&&person.gen){person.ph=(person.ph+person.v*dt/(2*Math.min(330,120+person.v*.17)/.6||1))%1;person.amp+=clamp((person.v>40?1:0)-person.amp,-5*dt,5*dt);if(person.gen.next().done)person.gen=null}
 door.a+=clamp(door.to-door.a,-110*dt,120*dt);night+=clamp(nightTo-night,-.45*dt,.45*dt)
 for(const b of state.talk)b.left-=dt;state.talk=state.talk.filter(b=>b.left>0)
 state.ring=Math.max(0,(state.ring||0)-dt*.9);state.flash=Math.max(0,(state.flash||0)-dt*1.4);state.tap=Math.max(0,(state.tap||0)-dt*5)
}
app.tick=tick

// ---- what it looks like
const ob={},NIGHT='#141d33',dims=[]
const limb=(L,a,b,m=0,seg=18)=>{const R=[];for(let k=0;k<=4;k++){const t=k/4*Math.PI/2;R.push([a*Math.cos(t),Math.max(.5,a*Math.sin(t)),Math.max(.5,a*Math.sin(t))])}for(let k=1;k<8;k++){const t=k/8,r=a+(b-a)*t+m*Math.sin(Math.PI*Math.min(1,t*1.5));R.push([-L*t,r,r])}for(let k=0;k<=4;k++){const t=k/4*Math.PI/2;R.push([-L-b*Math.sin(t),Math.max(.5,b*Math.cos(t)),Math.max(.5,b*Math.cos(t))])}return loft(R,seg)}
function buildPerson(){
 const JK='#3f6a73',TR='#43495a',SK='#c98f6b',o=ob.man={}
 o.torso=put(loft([[-60,1,1],[-58,96,140],[-10,112,166],[90,106,158],[190,100,146],[310,112,168],[400,106,182],[455,88,168],[487,62,112],[506,52,60],[512,1,1]],28),{color:JK,shine:.03});o.hips=put(loft([[-130,1,1],[-126,60,90],[-95,104,150],[-40,116,170],[30,113,167],[44,100,150]],28),{color:TR,shine:.02})
 o.neck=put(cylinder([0,0,-30],[0,0,110],46,18),{color:SK,shine:.04});o.head=put(merge([cushion([6,0,0],[90,74,112],1,1,18),cushion([88,0,-14],[15,11,17],1,1,8),cushion([0,78,-8],[16,8,24],1,1,8),cushion([0,-78,-8],[16,8,24],1,1,8)]),{color:SK,shine:.04});o.hair=put(cushion([-20,0,24],[88,83,102],.95,.95,18),{color:'#3a2a22',shine:.1})
 o.collar=put(P3.ring([4,0,494],58,15),{color:'#c9a25a',shine:0});o.bag=put(merge([roundBox([-205,-120,120],[-104,120,440],34,4),roundBox([-226,-85,140],[-196,85,300],14,3)]),{color:'#a5533a',shine:.05})
 o.limbs=[0,1].map(()=>({thigh:put(limb(THIGH,88,62),{color:TR,shine:.02}),shin:put(limb(SHIN,62,46,6),{color:TR,shine:.02}),foot:[put(roundBox([-84,-44,-82],[186,44,-58],11,3),{color:'#efeade',shine:.05}),put(merge([cushion([68,0,-46],[112,41,32],.75,.9,14),cushion([-22,0,-24],[58,40,48],.8,.8,14)]),{color:'#5a4636',shine:.08})],up:put(limb(ARM_,58,45),{color:JK,shine:.03}),fore:put(limb(FORE-20,45,33),{color:JK,shine:.03}),hand:put(merge([cushion([0,0,-34],[15,34,44],.8,.9,12),cushion([4,0,-84],[13,31,26],.8,.9,10),tube([[4,24,-22],[12,42,-50],[14,42,-74]],10,8)]),{color:SK,shine:.04})}))
 o.all=[o.torso,o.hips,o.neck,o.head,o.hair,o.collar,o.bag,...o.limbs.flatMap(l=>[l.thigh,l.shin,...l.foot,l.up,l.fore,l.hand])]
}
function showPerson(){
 const o=ob.man,on=person.on;for(const q of o.all)q.visible=on;if(!on)return
 const J=pose3(person),F=J.F,bone=(q,a,b,x)=>{q.model=facing3(a,sub(a,b),x)},T=facing3(J.pel,J.up,F);o.torso.model=o.hips.model=o.collar.model=o.bag.model=T
 const hz=norm(add(J.up,[0,0,.9])),hd=facing3(add(J.head,scl(hz,58)),hz,F);o.neck.model=facing3(J.neck,sub(J.head,J.neck),F);o.head.model=o.hair.model=hd
 J.legs.forEach((g,k)=>{const l=o.limbs[k];bone(l.thigh,g.hip,g.knee,F);bone(l.shin,g.knee,g.an,F);const m=mul([...F,0,...J.L,0,0,0,1,0,...g.an,1],lift(g.tilt));for(const f of l.foot)f.model=m})
 J.arms.forEach((g,k)=>{const l=o.limbs[k];bone(l.up,g.sh,g.el,F);const w=add(g.el,scl(sub(g.hand,g.el),.78));bone(l.fore,g.el,w,F);l.hand.model=mul(facing3(w,sub(g.el,g.hand),F),turnZ(k?90:-90))})
}
function build(){
 const W='#e7dfd0',W2='#d8dccf',TRIM='#f7f4ec'
 planks(-3900,900,-900,750);planks(-3900,-1500,750,1900)
 wall(-3900,900,-1010,-900,W);wall(-1500,900,750,860,W);wall(-1500,-1390,860,1900,W);wall(-3900,-1500,1900,2010,W2);wall(-4010,-3900,-60,2010,W2);wall(-4010,-3900,-1010,-700,W2);wall(-4010,-3900,-700,-60,W2,2060)
 wall(900,1010,-1010,-420-0,W);wall(900,1010,420,860,W);wall(900,1010,-420,420,W,2060)
 for(const [a,b,c,d] of [[-1500,900,736,750],[-3900,-1500,1886,1900],[-3900,900,-900,-886]])put(box([a,c,0],[b,d,85]),{color:TRIM,cast:false,hide:e=>crosses(e,view.at,[a,c-60,b,d+60])})
 put(merge([box([884,-486,0],[1012,-420,2126]),box([884,420,0],[1012,486,2126]),box([884,-486,2060],[1012,486,2126])]),{color:TRIM,cast:false})
 // outside: a step, a path and the sky, seen when the door opens
 ob.out=[put(box([1010,-900,-60],[3200,900,-20]),{color:'#a9aca4',cast:false}),put(box([1010,-420,-30],[1300,420,-4]),{color:'#c6c1b4',cast:false}),put(box([2600,-2600,-60],[2620,2600,900]),{color:'#7f9a78',cast:false})]
 {const L=DOOR.len,m=[put(roundBox([-DOOR.t,-L,12],[0,0,2050],4,2),{color:'#2f5d62',shine:.18})],p=[];for(const [z0,z1] of [[150,900],[1060,1880]])for(const s of [-1,1])p.push(roundBox([s>0?-3:-DOOR.t-5,-L+110,z0],[s>0?5:-DOOR.t+3,-110,z1],6,2));m.push(put(merge(p),{color:'#386d73',shine:.18}),put(merge([tube([[-DOOR.t,-L+70,1000],[-DOOR.t-52,-L+70,1000],[-DOOR.t-52,-L+190,1000]],10,10),tube([[0,-L+70,1000],[52,-L+70,1000],[52,-L+190,1000]],10,10),box([-DOOR.t-2,-L+200,945],[2,-L+440,985])]),{color:'#c9b27a',shine:.6}));ob.door=m}
 put(roundBox([MATT[0],MATT[1],0],[MATT[2],MATT[3],7],3,2),{color:'#7b5a3c',grain:[.3,.3,.3],shine:0,cast:false});put(box([MATT[0]+40,MATT[1]+40,7],[MATT[2]-40,MATT[3]-40,7.6]),{color:'#8d6a49',grain:[.4,.4,.4],shine:0,cast:false})
 put(roundBox([RUG[0],RUG[1],0],[RUG[2],RUG[3],6],2,1),{color:'#b7603f',grain:[.2,.2,.2],shine:0,cast:false});put(box([RUG[0]+50,RUG[1]+50,6],[RUG[2]-50,RUG[3]-50,6.5]),{color:'#d9b48a',grain:[.25,.25,.25],shine:0,cast:false});put(box([RUG[0]+80,RUG[1]+80,6.5],[RUG[2]-80,RUG[3]-80,7]),{color:'#c0704b',grain:[.25,.25,.25],shine:0,cast:false})
 put(roundBox([DOCK[0]-150,DOCK[1]-150,0],[DOCK[0]+150,DOCK[1]+150,2.4],1,1),{color:'#3a4045',cast:false})
 // the couch
 const [x0,y0,x1,y1]=COUCH,cl='#7f8f86',n=2;put(merge([roundBox([x0,y0+30,120],[x1,y1,300],26,4),roundBox([x0,y1-210,120],[x1,y1,800],50,5),roundBox([x0,y0+10,120],[x0+150,y1,560],45,5),roundBox([x1-150,y0+10,120],[x1,y1,560],45,5)]),{color:cl,grain:[.12,.12,.12],shine:0})
 for(let k=0;k<n;k++){const a=x0+155+k*(x1-x0-310)/n,b=a+(x1-x0-310)/n-6;put(roundBox([a,y0,290],[b,y1-200,432],38,5),{color:'#8c9c92',grain:[.12,.12,.12],shine:0});put(roundBox([a+8,y1-330,430],[b-8,y1-170,790],60,5),{color:'#8c9c92',grain:[.12,.12,.12],shine:0})}
 put(moved(cushion([0,0,0],[190,70,190],.5,.7,16),mul(move(x0+300,y1-370,590),turnX(-18))),{color:'#d9a441',shine:0});put(merge(solids.filter(s=>s[4]===0&&s[5]===120).map(s=>roundBox([s[0],s[1],0],[s[2],s[3],124],5,2))),{color:'#6b4a2f'})
 put(merge([roundBox([TABLE[0],TABLE[1],370],[TABLE[2],TABLE[3],400],8,2),...solids.filter(s=>s[5]===370).map(s=>roundBox([s[0],s[1],0],[s[2],s[3],372],5,2))]),{color:'#a26f41',grain:[.002,.03,.3],shine:.12});put(merge([roundBox([-2880,400,400],[-2700,520,422],3,2)]),{color:'#c9785a'});put(roundBox([-2870,405,422],[-2710,515,438],3,2),{color:'#e8dfc9'});put(merge([cylinder([-2480,500,400],[-2480,500,490],38,20)]),{color:'#efe9dc',shine:.3})
 // the shoe bench, with shoes put away on it
 put(merge([roundBox([BENCH[0],BENCH[1],410],[BENCH[2],BENCH[3],440],6,2),box([BENCH[0],BENCH[1]+4,0],[BENCH[0]+24,BENCH[3],412]),box([BENCH[2]-24,BENCH[1]+4,0],[BENCH[2],BENCH[3],412]),box([BENCH[0]+24,BENCH[1]+10,52],[BENCH[2]-24,BENCH[3],SHELF_Z])]),{color:'#c08f5a',grain:[.002,.03,.3],shine:.1});put(roundBox([BENCH[0]+40,BENCH[1]+20,438],[BENCH[2]-40,BENCH[3]-20,482],20,3),{color:'#8c5f6e',grain:[.2,.2,.2],shine:0})
 const shoe=(x,y,z,a,c)=>{const m=mul(move(x,y,z),turnZ(a));put(cushion([0,0,14],[138,45,15],.75,.4,16),{color:'#efeade',shine:.05,model:m});put(merge([cushion([35,0,38],[98,40,33],.8,.9,14),cushion([-70,0,52],[58,37,42],.75,.7,14)]),{color:c,grain:[.2,.2,.2],shine:.05,model:m});put(cushion([-66,0,88],[43,24,8],.9,1,10),{color:'#2a2623',shine:0,cast:false,model:m})}
 for(const [k,c] of [[0,'#6b4a36'],[1,'#6b4a36'],[3,'#40566e'],[4,'#40566e'],[6,'#8f3f35'],[7,'#8f3f35']])shoe(BENCH[0]+95+k*100,610,SHELF_Z,-90,c)
 ob.shoes=[0,1].map(()=>{const n0=scene.objects.length;shoe(0,0,0,0,'#b98a3c');return scene.objects.slice(n0)})
 // the hall table, high; left out while it hides the robot, unless something lies on it
 const tableAway=e=>cam_.follow&&crosses(e,bodyPose(),HALLT)&&!ITEMS.some(b=>!b.gone&&!b.hidden&&bead(b)[2]>800&&bead(b)[1]<-600)
 put(merge([roundBox([HALLT[0],HALLT[1],TOP_Z-30],[HALLT[2],HALLT[3],TOP_Z],6,2),box([HALLT[0]+20,HALLT[1]+10,TOP_Z-110],[HALLT[2]-20,HALLT[3]-20,TOP_Z-28]),...solids.filter(s=>s[5]===TOP_Z-30).map(s=>roundBox([s[0],s[1],0],[s[2],s[3],TOP_Z-28],5,2))]),{color:'#8a5a38',grain:[.002,.03,.3],shine:.12,hide:tableAway});put(loft([[TOP_Z,1,1],[TOP_Z,60,60],[TOP_Z+30,90,90],[TOP_Z+34,86,86],[TOP_Z+8,54,54],[TOP_Z+7,1,1]].map(q=>[q[0],q[1],q[2],-880,-780])),{color:'#5f8f9b',shine:.35,hide:tableAway})
 put(roundBox([-1290,-898,1150],[-890,-880,1750],6,2),{color:'#4a3a2b',cast:false,hide:e=>e[1]<-880});put(box([-1275,-880,1165],[-905,-877,1735]),{color:'#cfe0e4',cast:false,shine:.5,hide:e=>e[1]<-880})
 // coats on hooks, the umbrella stand, the plant, the lamp, the window
 put(roundBox([-130,734,1310],[470,750,1390],5,2),{color:'#8a5a38',cast:false});for(const x of [-60,90,250,400])put(tube([[x,736,1350],[x,712,1345],[x,704,1330],[x,712,1322]],6,8),{color:'#c9b27a',shine:.5,cast:false})
 for(const [x,c,l] of [[-60,'#6d3f4b',860],[90,'#4c5f77',760]])put(loft([[1340,20,12],[1300,95,40],[1250,150,52],[1100,160,60],[900,165,64],[1340-l,180,70],[1336-l,1,1]].map(q=>[q[0],q[1],q[2],x,682])),{color:c,grain:[.12,.12,.12],shine:0})
 put(loft([[0,1,1],[0,70,70],[500,82,82],[500,74,74],[60,64,64],[60,1,1]].map(q=>[q[0],q[1],q[2],810,640])),{color:'#59636a',shine:.25});put(merge([tube([[800,650,80],[790,620,620],[790,600,700],[780,570,700]],9,8)]),{color:'#a5533a',shine:.1});put(tube([[825,640,80],[835,660,640],[835,690,700],[820,715,690]],9,8),{color:'#2f3b4a',shine:.1})
 put(loft([[0,1,1],[0,110,110],[330,150,150],[330,136,136],[290,132,132],[290,1,1]].map(q=>[q[0],q[1],q[2],-3710,1710])),{color:'#d8d2c4',shine:.15});{const lf=[];for(let k=0;k<13;k++){const a=k*137.5,t=22+k%5*13;lf.push(moved(cushion([0,0,300],[52,7,300],1,1,10),mul(move(-3710,1710,280),mul(turnZ(a),lift(-t*.8)))))}put(merge(lf),{color:'#4f7d56',shine:.15})}
 put(merge([cylinder([-3745,165,0],[-3745,165,22],105,28),cylinder([-3745,165,20],[-3745,165,1420],9,12)]),{color:'#3a3d40',shine:.4});ob.lamp=put(loft([[1380,150,150],[1640,105,105]].map(q=>[q[0],q[1],q[2],-3745,165])),{color:'#ffd9a0',shine:0,cast:false})
 put(roundBox([-3150,1880,950],[-2150,1902,1900],5,2),{color:TRIM,cast:false});ob.window=put(merge([box([-3110,1874,990],[-2665,1880,1860]),box([-2635,1874,990],[-2190,1880,1860])]),{color:'#1a2440',cast:false,shine:.1})
 dims.push(...scene.objects)
 // the three things
 const BD='#e07b39',bead_=()=>put(merge([cushion([0,0,0],[BEAD,BEAD,BEAD],1,1,14),cylinder([0,0,-BEAD-.6],[0,0,BEAD+.6],3.4,10)]),{color:BD,shine:.3}),cord=()=>put(cylinder([0,0,0],[0,0,1],1.5,8),{color:'#4a3527',shine:.05})
 ob.keys={bead:bead_(),cord:cord(),ring:put(P3.ring([0,0,0],14,1.7,[0,0,1],24),{color:'#c8ccd0',shine:.7}),blade:['#c9a94e','#b9bfc4','#8f979d'].map(c=>put(merge([cylinder([0,0,-1.4],[0,0,1.4],12,20),box([8,-3.6,-1.2],[52,3.6,1.2]),...[22,30,38,46].map((x,k)=>box([x,3,-1.2],[x+4,5+k%2*2,1.2]))]),{color:c,shine:.7}))}
 const rec=(L,W_,r,c)=>roundBox([-L/2,-W_/2,-r],[L/2,W_/2,r],Math.min(r,3),2)
 ob.wallet={bead:bead_(),cord:cord(),parts:[put(merge([roundBox([-47,-36,-6],[47,36,-.8],2.4,2),roundBox([-47,-36,.8],[47,36,6],2.4,2),roundBox([-46,30,-5],[46,36,5],3,2)]),{color:'#5b3423',grain:[.2,.2,.2],shine:.1}),put(roundBox([-40,-37.5,-1.2],[40,20,1.2],.8,1),{color:'#e8d9a8',shine:0})]}
 ob.card={bead:bead_(),cord:cord(),parts:[put(roundBox([-45,-29,-2.4],[45,29,2.4],2,2),{color:'#2b6cb0',shine:.35}),put(merge([box([-38,-22,-2.7],[38,-12,2.7]),box([-38,4,-2.7],[-14,20,2.7])]),{color:'#f2ead2',shine:.2}),put(box([10,2,-2.7],[36,20,2.7]),{color:'#e8b63a',shine:.2})]}
 buildPerson()
 scene.centre=[-1450,300,200];scene.radius=2700;scene.sun=norm([-.34,-.6,1])
 scene.labels=[...ITEMS.map(b=>({text:'The '+b.name,p:()=>b.gone||b.hidden?null:bead(b),dx:30,dy:-60})),{text:'Camera and ears',p:()=>at(P3.robotBase(),[66,0,60]),dx:60,dy:-90},{text:'Low shelf, 7 cm',p:[-700,430,70],dx:-60,dy:90},{text:'Hall table, 85 cm: too high',p:[-1090,-620,845],dx:-60,dy:-60},{text:'The door swings this way',p:[480,200,8],dx:40,dy:70}]
}
const hex=(a,b,t)=>'#'+[1,3,5].map(k=>Math.round(parseInt(a.slice(k,k+2),16)*(1-t)+parseInt(b.slice(k,k+2),16)*t).toString(16).padStart(2,'0')).join('')
let shownNight=-1
function show(){
 if(Math.abs(shownNight-night)>.004){shownNight=night;for(const o of dims){o.glow=.5*night;o.tint=NIGHT}scene.sky=hex('#e7dfd0','#1d2436',night);ob.window.paint(hex('#dfeaf0','#141c36',night));ob.window.glow=0;ob.lamp.glow=0;ob.lamp.emit=.1+night*.9;for(const o of ob.out)o.glow=0}
 for(const o of ob.door)o.model=mul(move(900,420,0),turnZ(-door.a))
 ob.shoes.forEach((g,k)=>{const s=shoes[k];for(const o of g){o.visible=!!s;if(s)o.model=mul(move(s[0],s[1],0),turnZ(s[2]))}})
 const vis=(o,on)=>{o.visible=on},K=ITEMS[0],k=ob.keys,on=b=>!b.gone&&!b.hidden
 const beadM=(b,o)=>{vis(o,on(b));o.model=facing3(bead(b),sub(bead(b),b.n===8?b.X[1]:b.X[2]),[0,.3,1])}
 beadM(K,k.bead);vis(k.cord,on(K));vis(k.ring,on(K));stick(k.cord,bead(K),K.X[1]);k.ring.model=facing3(K.X[1],Math.abs(sub(bead(K),K.X[1])[2])>18?[0,1,.1]:[0,0,1],sub(bead(K),K.X[1]));k.blade.forEach((o,j)=>{vis(o,on(K));const a=K.X[2+2*j],b=K.X[3+2*j],d=norm(sub(b,a)),m=facing3(a,Math.abs(d[2])>.7?cross(d,[0,1,.2]):[0,0,1],d);o.model=m})
 for(const [b,o] of [[ITEMS[1],ob.wallet],[ITEMS[2],ob.card]]){beadM(b,o.bead);vis(o.cord,on(b));stick(o.cord,bead(b),scl(add(b.X[2],lay(b).slice(12,15)),.5).map((v,q)=>b.X[2][q]*.97+lay(b)[12+q]*.03));const m=lay(b);for(const q of o.parts){vis(q,on(b));q.model=m}}
 showPerson()
}
const VIEWS={'The whole home':{az:-104,el:40,dist:7000,at:[-1500,250,100]},'By the door':{az:-126,el:19,dist:3500,at:[420,-260,480]},'The robot':{az:-125,el:20,dist:1250,at:()=>{const b=bodyPose();return [b[0],b[1],70]}},'In the tray':{az:-70,el:52,dist:560,at:()=>{const b=bodyPose();return [b[0],b[1],110]}},'From above':{az:-90,el:86,dist:7600,at:[-1500,450,0]}}
const time_=()=>{const m=Math.floor(state.minutes);return String(Math.floor(m/60)).padStart(2,'0')+':'+String(m%60).padStart(2,'0')}
app.frame=dt=>{
 show()
 if(cam_.follow){
  const b=bodyPose(),man=person.on||nightTo<1,t=man?[420,-260,480]:[b[0],b[1],90],k=1-Math.exp(-dt/.5);view.at=view.at.map((v,j)=>v+(t[j]-v)*k)
  if(cam_.auto){const g=man?[-126,19,3500]:[b[0]<-1500?-100:-112,27,2100],e=1-Math.exp(-dt/1.1);view.az+=wrap(g[0]-view.az)*e;view.el+=(g[1]-view.el)*e;view.dist+=(g[2]*(stage.clientWidth<520?1.3:1)-view.dist)*e}
 }
 if(performance.now()-cam_.shown>150){cam_.shown=performance.now();P3.stats([['Clock',time_()],['On the tray',inTray().length+' of 3'],['Taken',ITEMS.filter(b=>b.where==='person').length+' of 3'],['Robot at work',clock(state.time)],['Now',state.what]])}
}
const loop_=(fg,c,r,w,col,dash=[])=>{fg.beginPath();let pen=false;for(let k=0;k<=60;k++){const a=k/60*2*Math.PI,s=P3.project([c[0]+r*Math.cos(a),c[1]+r*Math.sin(a),4]);if(!s){pen=false;continue}pen?fg.lineTo(s[0],s[1]):fg.moveTo(s[0],s[1]);pen=true}fg.setLineDash(dash);fg.strokeStyle=col;fg.lineWidth=w;fg.stroke();fg.setLineDash([])}
app.overlay=fg=>{
 const b=state.guess&&state.guess.b;if(state.ring>0&&state.stage<2)loop_(fg,eyeAt(),(1-state.ring)*2600,2.5,'rgba(148,237,189,'+state.ring+')')
 if(b&&state.busy&&state.stage===1&&!b.known&&!b.status){for(const m of b.ears.slice(-4))loop_(fg,m.p,m.d,1.6,'rgba(255,214,120,.75)',[7,6]);const s=P3.project([state.guess.p[0],state.guess.p[1],10]);if(s){fg.fillStyle='#ffd678';fg.font='700 20px system-ui';fg.textBaseline='middle';fg.fillText('?',s[0]-5,s[1])}}
 if(state.tap>0){const f=sim.feet[1],s=P3.project([f[0],f[1],10]);if(s){fg.strokeStyle='#ff6a00';fg.lineWidth=3;for(const q of [-1,-.35,.35,1]){fg.beginPath();fg.moveTo(s[0]+Math.sin(q)*14,s[1]-Math.cos(q)*14);fg.lineTo(s[0]+Math.sin(q)*28,s[1]-Math.cos(q)*28);fg.stroke()}}}
 for(const t of state.talk)bubble(fg,t.p(),t.text)
}
function fresh(){newEvening();phase(-1);state.what='Waiting';Mwas=null;say('It is '+time_()+'. '+'Somewhere in these rooms: keys, a wallet and a transit card. Or not. Press the button, or drag them somewhere else first.')}
function start_(){
 if(app.paused)app.paused=false;const on=person.on&&!state.busy&&!state.done;if(!on&&(state.done||person.on||state.morning))fresh();cam_.follow=cam_.auto=true;marks();P3.run(on?function*(){state.busy=true;yield* watch()}:evening)
}
/** The person appears now, whatever the robot is doing. */
function early(){
 if(person.on)return;if(state.done||state.morning)fresh();if(app.paused)app.paused=false;nightTo=0;state.cut=!state.busy||ITEMS.some(b=>b.where!=='tray'&&!b.status);state.minutes=7*60+ran(20,50);person.gen=leaves();person.on=true;cam_.follow=cam_.auto=true;marks()
 if(!state.busy)P3.run(function*(){state.busy=true;yield* watch()})
}
function toggles(){for(const [id,k] of [['#high','high'],['#gone','gone'],['#late','hurry']]){const b=$(id);b.setAttribute('aria-pressed',wild[k]);b.onclick=()=>{wild[k]=!wild[k];b.setAttribute('aria-pressed',wild[k]);if(k==='hurry'&&!person.on)state.mood=wild.hurry?'late':'calm';else if(!state.busy)fresh()}}}
function wire(){
 page(VIEWS,STEPS);toggles();$('#go').onclick=start_;$('#stop').onclick=()=>P3.run(halt);$('#new').onclick=fresh;$('#now').onclick=early
 app.onGrab=r=>{
  if(person.on)return false;let best=null;for(const b of ITEMS){if(b.gone||b.hidden||b.where!=='floor')continue;for(const p of b.X){const t=dot3(sub(p,r.from),r.dir),d=long(sub(add(r.from,scl(r.dir,t)),p));if(d<26+t*.006&&(!best||d<best.d))best={b,d}}}
  if(!best)return false;const b=best.b;b.where='user';b.hang=null;b.known=null;b.status='';b.pin=null;state.drag=add(bead(b),[0,0,60]);state.drop=b;wakeUp(b);return true
 }
 app.onDrag=r=>{if(!state.drop||r.dir[2]>-.02)return;const t=(110-r.from[2])/r.dir[2],p=[r.from[0]+r.dir[0]*t,r.from[1]+r.dir[1]*t];if(!inBox([-3800,-800,800,1800],...p)||p[0]>-1600&&p[1]>650)return;state.drag=[p[0],p[1],130]}
 app.onDrop=()=>{const b=state.drop;if(!b)return;b.pin=null;b.where='floor';b.ears=[];state.drop=null;wakeUp(b)}
}
newEvening()
if(live){build();wire();Object.assign(view,VIEWS['The whole home'],{at:VIEWS['The whole home'].at.slice(),min:300,max:11000,fov:30});if(stage.clientWidth<520)view.dist*=1.5;fresh();marks();P3.start()}
return {state,ITEMS,person,newEvening,evening,leaves,door,wild,halt,fits,standFor,bead,placeName,things,start:start_,early,fresh,cam:cam_,views:VIEWS,get night(){return night},set seed(v){seed=v}}
})()
if(typeof module!=='undefined'&&module)module.exports=LEAVING
