'use strict'
// The big moments of the front page (and the moving pictures of simulations.html): Nanobot pushes the dot of its name into place, the gallery pictures move,
// the 6th generation comes apart in its second picture, and the waves above the footer fall into step. Loaded after pages.js and alive.js. Each part stands alone:
// without this file, without its pictures, or with "reduce motion" set, the page is complete and still.
;(()=>{
const calm=matchMedia('(prefers-reduced-motion: reduce)').matches,all=(s,r=document)=>[...r.querySelectorAll(s)],clamp=(v,a,b)=>Math.min(b,Math.max(a,v))
const smooth=(a,b,v)=>{const u=clamp((v-a)/(b-a),0,1);return u*u*(3-2*u)}
const thrifty=!!(navigator.connection&&navigator.connection.saveData)
const make=(tag,cls,text)=>{const e=document.createElement(tag);if(cls)e.className=cls;if(text)e.textContent=text;return e}
const part=(name,f)=>{try{f()}catch(e){console.warn(name,e)}}                       // one part failing must not stop the others
/** Calls draw(seconds since the last picture) while the element can be seen, until draw returns false; wake() starts it again. */
function loop(el,draw,margin='80px'){
 let seen=false,on=false,then=0
 const tick=now=>{if(!seen||!on){on=false;return}const dt=Math.max(0,Math.min(.05,(now-then)/1000));then=now;let more;try{more=draw(dt)}catch(e){on=false;throw e}if(more===false)on=false;else requestAnimationFrame(tick)}   // (the clock of the pictures can run a little behind the one read in wake)
 const wake=()=>{if(seen&&!on){on=true;then=performance.now();requestAnimationFrame(tick)}}
 new IntersectionObserver(es=>{seen=es[es.length-1].isIntersecting;wake()},{rootMargin:margin+' 0px'}).observe(el);return wake
}
/** A canvas as sharp as the screen (at most 2 points per pixel). Returns its size in page pixels. */
function fit(cv,ctx){const w=cv.clientWidth,h=cv.clientHeight,d=Math.min(devicePixelRatio||1,2);if(cv.width!==Math.round(w*d)||cv.height!==Math.round(h*d)){cv.width=Math.round(w*d);cv.height=Math.round(h*d)}ctx.setTransform(d,0,0,d,0,0);return [w,h]}

// ---- "Nanobot." : the robot pushes the dot to the end of its name, and the dot lights up
part('dot',()=>{
 const dot=document.querySelector('h1 .dot'),screen=document.querySelector('.hero-img');if(!dot||calm||scrollY>300)return
 const N=24,STRIDE=.24,REACH=[248,247,245,243,242,240,238,236,232,228,224,221,218,217,221,221,236,244,255,255,254,253,251,250]   // how far forward the walking pictures reach near the floor, of 256
 const bot=make('i','pusher');bot.setAttribute('aria-hidden','true')
 const room=()=>{const d=dot.getBoundingClientRect(),v=screen.getBoundingClientRect();return (v.top<d.bottom&&v.left>d.right?v.left:document.documentElement.clientWidth)-d.right}
 const show=(x,f)=>{bot.style.transform=`translateX(${x.toFixed(1)}px) scaleX(-1)`;bot.style.backgroundPosition=`${f%6*20}% ${Math.floor(f/6)*100/3}%`}
 const far=room()+30;dot.style.transform=`translateX(${far}px)`;dot.style.visibility='hidden'
 const settle=()=>{dot.style.transform='';dot.style.visibility=''}
 const strip=new Image();strip.src='img/nanobot-walk-strip.webp'
 const late=new Promise((_,no)=>setTimeout(no,6000))
 Promise.race([strip.decode(),late]).then(()=>new Promise(r=>setTimeout(r,850))).then(()=>{
  const bulb=make('b','bulb');dot.append(bulb,bot);const size=bot.offsetWidth,cycle=size*STRIDE,gap=f=>(256-REACH[f])/256*size,end=-gap(18)-1     // it stops in the picture that reaches farthest, with all four feet down
  let x=Math.ceil((far+size*.2)/cycle)*cycle+end,b=far,then=performance.now(),state='push',t=0,home=end
  const frame=v=>Math.floor((((end-v)/cycle+.76)%1+1)%1*N)%N
  dot.style.visibility=''
  const step=now=>{
   const dt=Math.max(0,Math.min(.05,(now-then)/1000));then=now;t+=dt
   if(state==='push'){
    x=Math.max(end,x-size*.95*dt);const goal=Math.max(0,Math.min(b,x+gap(frame(x))));b+=(goal-b)*Math.min(1,dt*26);if(x===end&&b<.4)b=0
    dot.style.transform=b?`translateX(${b.toFixed(1)}px)`:'';show(x-b,frame(x))
    if(x===end&&!b){state='wait';t=0
     bulb.animate([{transform:'scale(1)',boxShadow:'0 0 0 0 rgba(61,220,132,.9)'},{transform:'scale(1.55)',boxShadow:'0 0 26px 9px rgba(61,220,132,.55)',offset:.3},{transform:'scale(1)',boxShadow:'0 0 0 34px rgba(61,220,132,0)'}],{duration:1100,easing:'ease-out'})}
   }else if(state==='wait'){if(t>.9){state='back';const free=room();home=free>size*1.62?end+Math.round(size*.5/cycle)*cycle:Math.ceil((free+size*.3)/cycle)*cycle+end}}
   else if(state==='back'){x=Math.min(home,x+size*.6*dt);show(x,frame(x));if(x===home){if(room()<size+x)bot.remove();return}}
   requestAnimationFrame(step)
  }
  requestAnimationFrame(step)
  addEventListener('resize',()=>{if(bot.isConnected&&state==='back'&&room()<size+x)bot.remove()})
 }).catch(settle)
})

// ---- the gallery: the pictures come alive one after the other while they are on the screen, and the one under the pointer at once
part('gallery',()=>{
 const cards=all('.sims a').map(a=>({a,shot:a.querySelector('.shot'),name:a.getAttribute('href').replace(/\.html.*$/,'').split('/').pop(),seen:false,v:null,bad:false})).filter(c=>c.shot);if(!cards.length||calm)return
 const play=(c,turns)=>{                                   // turns: how often it runs before it goes back to the still picture (0: until told)
  if(c.bad)return
  if(!c.v){const v=c.v=make('video');v.muted=true;v.playsInline=true;v.setAttribute('playsinline','');v.setAttribute('aria-hidden','true');v.tabIndex=-1;v.disablePictureInPicture=true;v.preload='auto'
   v.onerror=()=>{c.bad=true;stop(c)};v.onplaying=()=>{if(c.on)c.shot.classList.add('live')}
   v.onended=()=>{if(c.on&&(!c.turns||--c.turns>0))v.play().catch(()=>{});else stop(c)}
   v.src=`img/sims/clips/${c.name}.mp4`;c.shot.append(v)}
  c.on=true;c.turns=turns;try{c.v.currentTime=0}catch(e){}c.v.play().catch(()=>stop(c))
 }
 const stop=c=>{if(!c.on)return;c.on=false;c.shot.classList.remove('live');setTimeout(()=>{if(!c.on&&c.v){c.v.pause();if(!c.a.matches(':hover'))drop(c)}},450)}
 const drop=c=>{const v=c.v;c.v=null;v.onerror=v.onended=v.onplaying=null;v.removeAttribute('src');v.load();v.remove()}     // phones allow only a few players at a time; the file stays in the browser's store
 const eye=new IntersectionObserver(es=>{for(const e of es){const c=cards.find(c=>c.a===e.target);c.seen=e.isIntersecting;if(!c.seen)stop(c)}},{threshold:.7})
 for(const c of cards){eye.observe(c.a)
  let wait=0;const go=()=>{clearTimeout(wait);wait=setTimeout(()=>play(c,0),90)},no=()=>{clearTimeout(wait);if(c.on)stop(c)}
  if(matchMedia('(hover: hover)').matches){c.a.addEventListener('pointerenter',go);c.a.addEventListener('pointerleave',no)}
  c.a.addEventListener('focus',()=>{if(c.a.matches(':focus-visible'))go()});c.a.addEventListener('blur',no)}
 if(thrifty)return
 let line=[];const small=!!document.querySelector('.sims.small'),most=innerWidth<700?2:small?4:2
 setInterval(()=>{if(document.hidden||cards.filter(c=>c.on).length>=most)return
  if(!line.some(c=>c.seen))line=cards.slice().sort(()=>Math.random()-.5)
  const k=line.findIndex(c=>c.seen&&!c.on&&!c.bad);if(k>=0)play(line.splice(k,1)[0],1)},650)
})

// ---- the 6th generation comes apart in its second picture as it reaches the middle of the screen, and goes back together: rendered pictures.
// A click opens or closes it by hand. While it is open its parts are named one after the other (or the one under the pointer).
part('apart',()=>{
 const box=document.querySelector('a.apart'),list=document.querySelector('.inside');if(!box||!list)return
 const still=box.querySelector('img'),tags=all('li',list),N=+box.dataset.frames,views=[],cv=make('canvas'),ctx=cv.getContext('2d');cv.setAttribute('aria-hidden','true')
 let marks=null,at=0,goal=0,hand=null,from=0,shown='',n=-1,since=0,lit=0,held=-1,loaded=0,lost=0,next=0,live=false
 const ink=getComputedStyle(box).getPropertyValue('--text').trim()||'#24170f'
 const near=k=>{for(let d=0;d<N;d++){if(views[k-d]&&views[k-d].ok)return k-d;if(views[k+d]&&views[k+d].ok)return k+d}return -1}
 const pick=k=>{if(k===n)return;n=k;since=lit=0;tags.forEach((t,i)=>t.classList.toggle('on',i===k))}
 const size=()=>1+.17*smooth(0,1,at),zoom=([x,y])=>{const s=smooth(0,1,at),z=size();return [.5+(x-.5-.006*s)*z,.5+(y-.5-.065*s)*z]}        // the open robot fills the picture
 const spot=t=>{const f=at*(N-1),a=marks[Math.floor(f)][t.dataset.part],b=marks[Math.ceil(f)][t.dataset.part],u=f%1;return zoom([a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u])}
 function draw(){
  const [w,h]=fit(cv,ctx),k=near(Math.round(at*(N-1))),key=[w,h,k,n,at.toFixed(3),lit.toFixed(2),!!marks].join();if(k<0||key===shown)return;shown=key
  ctx.clearRect(0,0,w,h);const [ox,oy]=zoom([0,0]),z=size();ctx.drawImage(views[k],ox*w,oy*h,w*z,h*z);if(!cv.parentNode){box.append(cv);still.style.opacity=0}
  if(!marks||n<0)return
  const [x,y]=spot(tags[n]),r=Math.max(8,w*.034),grow=1+(1-smooth(0,1,lit))*.7
  for(const [c,l] of [['rgba(255,246,236,.95)',4.5],[ink,2]]){ctx.globalAlpha=lit;ctx.strokeStyle=c;ctx.lineWidth=l;ctx.beginPath();ctx.arc(x*w,y*h,r*grow,0,7);ctx.stroke()}
  ctx.globalAlpha=1
 }
 function aim(){
  const r=box.getBoundingClientRect(),p=(r.top+r.height/2)/innerHeight
  if(hand!==null&&Math.abs(scrollY-from)>innerHeight*.45)hand=null
  goal=hand!==null?hand:calm?0:smooth(.8,.54,p)*smooth(.07,.25,p)
 }
 const wake=loop(box,dt=>{
  aim();if(!live)goal=0;at=calm?goal:clamp(at+clamp((goal-at)*Math.min(1,dt*6),-dt*.75,dt*.75),0,1);if(Math.abs(goal-at)<.002)at=goal
  const open=at>.8;box.classList.toggle('open',at>.12);box.setAttribute('aria-expanded',open)
  if(!open||calm)pick(-1);else{since+=dt;if(held>=0)pick(held);else if(n<0||since>2.6)pick((n+1)%tags.length)}
  lit=Math.min(1,lit+dt*4);draw();return at!==goal||open
 },'60px')
 const order=[],need=calm?2:8;for(const s of calm?[N-1]:[N-1,20,10,5,2,1])if(s>1||!thrifty)for(let k=0;k<N;k+=s)if(!order.includes(k))order.push(k)          // coarse steps first, so that it works early
 const one=()=>{if(next>=order.length)return;const k=order[next++],v=new Image;v.onload=()=>{(v.decode?v.decode():Promise.resolve()).catch(()=>{}).then(()=>{v.ok=true;loaded++;if(loaded===need){live=true;box.setAttribute('role','button')}shown='';wake();one()})};v.onerror=()=>{if(++lost>5&&!live)list.classList.remove('moving');else one()};views[k]=v;v.src=`img/revf/apart/${String(k).padStart(2,'0')}.webp`}
 const begin=()=>{fetch('img/revf/apart/labels.json').then(r=>r.json()).then(j=>{marks=j;shown='';wake()}).catch(()=>{});for(let k=0;k<6;k++)one()}
 if(!calm)list.classList.add('moving')
 const toggle=()=>{hand=goal>.5?0:1;from=scrollY;wake()}
 box.addEventListener('click',e=>{if(!live||e.ctrlKey||e.metaKey||e.shiftKey)return;e.preventDefault();toggle()})                 // before that, or with a key held, the big picture opens
 box.addEventListener('keydown',e=>{if(live&&e.key===' '){e.preventDefault();toggle()}})
 box.addEventListener('pointermove',e=>{if(e.pointerType!=='mouse'||!marks||at<.8)return;const r=box.getBoundingClientRect(),x=(e.clientX-r.left)/r.width,y=(e.clientY-r.top)/r.height;let best=.11;held=-1;tags.forEach((t,i)=>{const m=spot(t),d=Math.hypot(m[0]-x,(m[1]-y)*.75);if(d<best){best=d;held=i}});wake()})
 box.addEventListener('pointerleave',()=>{held=-1})
 new IntersectionObserver((es,o)=>{if(es.some(e=>e.isIntersecting)){o.disconnect();begin()}},{rootMargin:'900px 0px'}).observe(box)
 addEventListener('scroll',wake,{passive:true});addEventListener('resize',()=>{shown='';wake()})
})

// ---- Tools: the two drawings come alive. On the body: it walks and changes its tool. On a leg: the leg fetches bricks, then works with a brush and a light. Click for the next tool
part('tools',()=>{
 const heads=all('#tools .toolhead');if(calm||heads.length<2||!CanvasRenderingContext2D.prototype.roundRect)return
 const GREY='#93a39d',BODY='#24302c',GREEN='#3ddc84',W=160,H=120
 /** A canvas in the place of the drawing. The drawing stays for browsers without scripts and for those who asked for less movement. */
 const scene=(head,draw,next)=>{
  const cv=make('canvas','toolscene'),ctx=cv.getContext('2d');cv.setAttribute('aria-hidden','true');head.querySelector('svg').replaceWith(cv);head.classList.add('alive')
  loop(cv,dt=>{const [w]=fit(cv,ctx),k=w/W;ctx.clearRect(0,0,w,w);ctx.scale(k,k);ctx.lineCap=ctx.lineJoin='round';draw(ctx,dt);ctx.globalAlpha=1})
  cv.addEventListener('click',next)
 }
 const path=(c,p,col,w)=>{c.beginPath();p.forEach((q,i)=>i?c.lineTo(q[0],q[1]):c.moveTo(q[0],q[1]));c.strokeStyle=col;c.lineWidth=w;c.stroke()}
 const plate=(c,x,y,w,h,r,fill,line,lw=2)=>{c.beginPath();c.roundRect(x,y,w,h,r);if(fill){c.fillStyle=fill;c.fill()}if(line){c.strokeStyle=line;c.lineWidth=lw;c.stroke()}}
 const dot=(c,x,y,r,col)=>{c.beginPath();c.arc(x,y,r,0,7);c.fillStyle=col;c.fill()}
 /** The knee between a hip and a foot, bent to the side given by way (1 or -1). */
 const knee=(a,b,l,way)=>{const dx=b[0]-a[0],dy=b[1]-a[1],d=Math.max(1,Math.hypot(dx,dy)),h=Math.sqrt(Math.max(0,l*l-d*d/4));return [(a[0]+b[0])/2-dy/d*h*way,(a[1]+b[1])/2+dx/d*h*way]}
 const word=(c,t,a)=>{c.globalAlpha=a;c.fillStyle=GREEN;c.font='8px ui-monospace,Menlo,Consolas,monospace';c.textAlign='center';c.fillText(t,W/2,H-4);c.globalAlpha=1}
 const ring=(c,x,y,u)=>{if(u<=0||u>=1)return;c.globalAlpha=1-u;c.beginPath();c.arc(x,y,4+u*16,0,7);c.strokeStyle=GREEN;c.lineWidth=2;c.stroke();c.globalAlpha=1}

 { // on the body
  const X=62,Y=54,SPEED=31,NAMES=['SCOOP','DUSTER','MOP'];let tool=0,t=0,gait=0,floor=0,flash=1,load=[],trail=0,asked=false
  const crumb=x=>({x,y:14+Math.random()*80,r:1.1+Math.random()*1.3,vy:0,life:1})
  const crumbs=Array.from({length:20},(_,i)=>crumb(i*9.5))
  const nose=(c,k,wag)=>{                                  // the tools, drawn from the coupling at 0,0 to the front
   if(k===0){c.beginPath();c.moveTo(0,-13);c.lineTo(15,-17);c.lineTo(21,-15);c.lineTo(21,15);c.lineTo(15,17);c.lineTo(0,13);c.closePath();c.fillStyle='rgba(61,220,132,.25)';c.fill();c.strokeStyle=GREEN;c.lineWidth=2;c.stroke()}
   else if(k===1){path(c,[[0,0],[8,0]],GREEN,3);c.save();c.translate(8,0);c.rotate(wag);for(let i=-4;i<=4;i++)path(c,[[2,i*3.6],[11,i*4.4]],GREEN,1.6);path(c,[[1,-16],[1,16]],GREEN,3.4);c.restore()}
   else{path(c,[[0,0],[9,0]],GREEN,3);plate(c,9,-17,10,34,4,'rgba(61,220,132,.3)',GREEN);for(let i=-3;i<=3;i++)path(c,[[14,i*4.4-1.4],[14,i*4.4+1.4]],GREEN,1.4)}
  }
  scene(heads[0],(c,dt)=>{
   t+=dt;const LONG=4.6,SWAP=.9;if(asked&&t<LONG){t=LONG;asked=false}
   const out=smooth(LONG,LONG+SWAP/2,t);if(t>LONG+SWAP/2&&flash>=1&&out>=1){tool=(tool+1)%3;t=-SWAP/2;flash=0;asked=false;load.length=0}
   const back=t<0?1-smooth(-SWAP/2,0,t):0,off=t<0?back:out,go=1-smooth(0,.35,off),v=SPEED*go
   if(t>=0&&flash<1)flash=Math.min(1,flash+dt*2.2)
   gait+=dt*go/.9;floor=(floor+v*dt)%32;trail=tool===2&&off<.05?Math.min(1,trail+dt*.8):Math.max(0,trail-dt*1.2)
   c.save();c.beginPath();c.roundRect(0,2,W,102,10);c.clip();c.fillStyle='rgba(255,255,255,.035)';c.fillRect(0,0,W,H)
   c.strokeStyle='rgba(147,163,157,.16)';c.lineWidth=1;c.beginPath();for(let x=-floor;x<W+32;x+=32){c.moveTo(x,0);c.lineTo(x,H)}for(let y=22;y<H;y+=32){c.moveTo(0,y);c.lineTo(W,y)}c.stroke()
   if(trail>0){const g=c.createLinearGradient(X-62,0,X+44,0);g.addColorStop(0,'rgba(140,230,220,0)');g.addColorStop(1,`rgba(140,230,220,${.3*trail})`);c.fillStyle=g;c.fillRect(0,Y-17,X+44,34)}
   const front=X+29+[21,19,19][tool],wag=Math.sin(gait*9)*.32*go
   for(const q of crumbs){
    q.x-=v*dt;q.y+=q.vy*dt;q.vy*=1-Math.min(1,dt*3)
    if(off<.3&&q.life===1&&!q.vy&&q.x<front&&q.x>X+20&&Math.abs(q.y-Y)<17){if(tool===1)q.vy=(q.y<Y?-1:1)*(70+Math.random()*30);else q.life=.99}
    if(q.life<1){q.life-=dt*3.4;q.x+=v*dt*.8;if(q.life<=0){if(tool===0&&load.length<14)load.push([(Math.random()-.5)*22,(Math.random()-.5)*15,q.r]);Object.assign(q,crumb(W+6+Math.random()*20))}}
    if(q.x<-5)Object.assign(q,crumb(W+5+Math.random()*14))
    c.globalAlpha=Math.max(0,q.life);dot(c,q.x,q.y,q.r,'#d9c39a');c.globalAlpha=1
   }
   for(const [sx,sy,ph] of [[1,-1,0],[1,1,.5],[-1,-1,.5],[-1,1,0]]){
    const u=(gait+ph)%1,st=u<.5?7-28*u:-7+28*smooth(.5,1,u),lift=u<.5?0:Math.sin((u-.5)*2*Math.PI),hip=[X+sx*21,Y+sy*15],foot=[X+sx*36+st,Y+sy*(36+lift*2)],way=sx*sy
    path(c,[hip,knee(hip,foot,17.5,-way),foot],GREY,5);dot(c,foot[0],foot[1],2.2+lift*.9,'#c9d4cf')
   }
   c.save();c.translate(X+27+off*34,Y+off*10*(t<0?-1:1));c.rotate(off*.5*(t<0?-1:1));c.globalAlpha=1-off;nose(c,tool,wag);c.restore();c.globalAlpha=1
   plate(c,X-27,Y-20,54,40,9,BODY,GREY);plate(c,X-18,Y-12,36,24,4,'rgba(61,220,132,.14)','rgba(61,220,132,.55)',1.2);for(const [a,b,r] of load)dot(c,X+a*.68,Y+b*.6,r,'#d9c39a')
   ring(c,X+28,Y,flash);c.restore();word(c,NAMES[tool],1-off)
  },()=>{asked=true})
 }

 { // on a leg
  const X=48,Y=60,HIP=[X+21,Y-14],L=24,COL=['#3f86d6','#e8b52c','#e0573b'],SPOT=[[104,34],[109,56],[107,74]],BRUSH=[89,87],LIGHT=[74,17],REST=[88,40]
  let hand=REST.slice(),from=REST.slice(),n=0,u=0,open=1,held=null,name='CLAW',seen=1,dirt=1,beam=0,dir=0,skip=false
  const bricks=COL.map((col,i)=>({col,at:SPOT[i].slice(),on:'floor',fade:1})),kept={brush:BRUSH.slice(),light:LIGHT.slice()}
  const plan=[];const add=(to,d,o={})=>plan.push({to,d,...o})
  SPOT.forEach((p,i)=>{add(p,.75,{name:'CLAW'});add(p,.22,{shut:1,take:bricks[i]});add([X-7+i*7,Y],.8);add([X-7+i*7,Y],.2,{shut:0,drop:'tray'})})
  add(BRUSH,.8,{name:'BRUSH'});add(BRUSH,.22,{shut:1,take:'brush'});add([98,48],.6);for(let k=0;k<4;k++){add([106,k%2?42:62],.42,{wipe:1})}add(BRUSH,.8);add(BRUSH,.2,{shut:0,drop:'back'})
  add(LIGHT,.8,{name:'LIGHT'});add(LIGHT,.22,{shut:1,take:'light'});add([92,34],.6,{shine:1});add([96,50],1.1,{shine:1});add([92,38],1.1,{shine:1});add(LIGHT,.7);add(LIGHT,.2,{shut:0,drop:'back'});add(REST,.6,{again:1})
  const brick=(c,x,y,a,col)=>{c.save();c.translate(x,y);c.rotate(a);plate(c,-5,-3.6,10,7.2,1.4,col);dot(c,-2.2,0,1.3,'rgba(255,255,255,.35)');dot(c,2.2,0,1.3,'rgba(255,255,255,.35)');c.restore()}
  const thing=(c,k,x,y,a)=>{c.save();c.translate(x,y);c.rotate(a)
   if(k==='brush'){path(c,[[-6,0],[10,0]],'#d9a066',3);for(let i=-2;i<=2;i++)path(c,[[12,i*2.6],[17,i*3]],GREEN,1.5);path(c,[[11.5,-6],[11.5,6]],GREEN,2.6)}
   else{path(c,[[-5,0],[6,0]],'#cfd8d4',4.4);plate(c,6,-4,5,8,1.5,GREEN)}
   c.restore()}
  scene(heads[1],(c,dt)=>{
   const s=plan[n];u+=dt/s.d;if(s.name&&s.name!==name){seen-=dt*5;if(seen<=0)name=s.name}else seen=Math.min(1,seen+dt*4)
   const e=smooth(0,1,Math.min(1,u));hand=[0,1].map(i=>from[i]+(s.to[i]-from[i])*e);if(s.shut!==undefined)open+=((s.shut?0:1)-open)*Math.min(1,dt*16)
   if(s.wipe)dirt=Math.max(0,dirt-dt*.75);beam+=((s.shine?1:0)-beam)*Math.min(1,dt*7)
   if(u>=1){
    if(s.take)held=s.take;if(s.drop){if(held&&held.col){held.at=[hand[0],hand[1]];held.on='tray'}held=null}
    if(s.again){for(let i=0;i<3;i++){bricks[i].at=SPOT[i].slice();bricks[i].on='floor';bricks[i].fade=0}dirt=1}
    from=hand.slice();n=(n+1)%plan.length;u=0
    if(skip&&!held){skip=false;const k=plan.findIndex((p,i)=>i>n&&p.name&&p.name!==name);n=k<0?plan.length-1:k}
   }
   const k=knee(HIP,hand,L,-1),want=Math.atan2(hand[1]-k[1],hand[0]-k[0]);dir+=Math.atan2(Math.sin(want-dir),Math.cos(want-dir))*Math.min(1,dt*14)
   const grip=[hand[0]-Math.cos(dir)*4,hand[1]-Math.sin(dir)*4]
   c.save();c.beginPath();c.roundRect(0,2,W,102,10);c.clip();c.fillStyle='rgba(255,255,255,.035)';c.fillRect(0,0,W,H);c.strokeStyle='rgba(147,163,157,.16)';c.lineWidth=1;c.beginPath();for(let x=20;x<W;x+=32){c.moveTo(x,0);c.lineTo(x,H)}for(let y=22;y<H;y+=32){c.moveTo(0,y);c.lineTo(W,y)}c.stroke()
   if(dirt>0){c.globalAlpha=dirt*.55;for(const [a,b,r] of [[126,44,5],[131,52,6.5],[125,60,4.5],[134,60,3]])dot(c,a,b,r,'#8a7453');c.globalAlpha=1}
   if(beam>.02){const p=[hand[0]+Math.cos(dir)*11,hand[1]+Math.sin(dir)*11],g=c.createRadialGradient(p[0],p[1],2,p[0],p[1],62);g.addColorStop(0,`rgba(255,240,180,${.75*beam})`);g.addColorStop(1,'rgba(255,240,180,0)');c.fillStyle=g;c.beginPath();c.moveTo(p[0],p[1]);c.arc(p[0],p[1],62,dir-.42,dir+.42);c.fill()}
   for(const [sx,sy] of [[1,1],[-1,-1],[-1,1]]){const hip=[X+sx*21,Y+sy*15],foot=[X+sx*36,Y+sy*36];path(c,[hip,knee(hip,foot,17.5,-sx*sy),foot],GREY,5);dot(c,foot[0],foot[1],2.2,'#c9d4cf')}
   for(const b of bricks){b.fade=Math.min(1,b.fade+dt*2);if(b.on==='floor'&&held!==b){c.globalAlpha=b.fade;brick(c,b.at[0],b.at[1],.3+b.at[1]*.02,b.col);c.globalAlpha=1}}
   for(const q of ['brush','light'])if(held!==q)thing(c,q,kept[q][0],kept[q][1],q==='brush'?.35:-.35)
   plate(c,X-27,Y-20,54,40,9,BODY,GREY);plate(c,X-18,Y-12,36,24,4,'rgba(61,220,132,.14)','rgba(61,220,132,.55)',1.2)
   for(const b of bricks)if(b.on==='tray')brick(c,b.at[0],b.at[1],1.57,b.col)
   if(held)held.col?brick(c,hand[0],hand[1],dir,held.col):thing(c,held,hand[0],hand[1],dir)
   path(c,[HIP,k,grip],GREEN,5);dot(c,k[0],k[1],2.6,'#d6f7e5')
   for(const w of [-1,1]){const a=dir+w*(.35+open*.55),b=dir+w*(-.1+open*.25),p=[grip[0]+Math.cos(a)*5,grip[1]+Math.sin(a)*5];path(c,[grip,p,[p[0]+Math.cos(b)*5,p[1]+Math.sin(b)*5]],GREEN,2.6)}
   c.restore();word(c,name,Math.max(0,seen))
  },()=>{skip=true})
 }
})

// ---- numbers in the tables count up when they come into view
part('numbers',()=>{
 if(calm)return
 const seen=new IntersectionObserver(es=>{for(const e of es){if(!e.isIntersecting)continue;seen.unobserve(e.target)
  for(const dd of all('dd',e.target)){const text=dd.textContent;if(dd.children.length||!/^\d/.test(text))continue
   dd.style.fontVariantNumeric='tabular-nums';const t0=performance.now(),tick=now=>{const u=clamp((now-t0)/900,0,1),k=1-(1-u)**3;dd.textContent=u<1?text.replace(/\d+/g,n=>n.length>1?String(Math.round(n*k)):n):text;if(u<1)requestAnimationFrame(tick)};requestAnimationFrame(tick)}
 }},{threshold:.35});all('.specs').forEach(s=>seen.observe(s))
})

// ---- phase align: a bundle of waves, out of step at first, that falls into one line as the page comes to its end. A finger or pointer stirs them again.
part('waves',()=>{
 const cv=document.querySelector('canvas.waves');if(!cv)return
 const ctx=cv.getContext('2d'),M=9;let t=0,apart=1,stir=0,was=false,px=.5
 const spread=Array.from({length:M},(_,n)=>({ph:(n-(M-1)/2)*.62+Math.sin(n*2.4)*.5,k:1+Math.sin(n*1.7)*.16,a:.62+.38*Math.cos(n*1.1)}))
 const draw=()=>{
  const [w,h]=fit(cv,ctx);ctx.clearRect(0,0,w,h);const mid=h*.52,waves=w<700?2.1:3.6
  ctx.globalCompositeOperation='lighter'
  for(let n=0;n<M;n++){const s=spread[n],lead=n===(M-1)/2,ph=s.ph*apart*2.4,k=1+(s.k-1)*apart,amp=h*.3*(1+(s.a-1)*apart)
   ctx.beginPath();for(let x=-6;x<=w+6;x+=6){const u=x/w,near=Math.exp(-(((u-px)/.16)**2))*stir,y=mid+Math.sin(u*Math.PI*2*waves*k+t*1.1+ph+near*(n-(M-1)/2)*.5)*amp*(.55+.45*Math.sin(Math.PI*clamp(u,0,1)));x<0?ctx.moveTo(x,y):ctx.lineTo(x,y)}
   const one=1-apart;ctx.strokeStyle=`hsla(${148+(n-(M-1)/2)*7*apart},${62+one*8}%,${52+one*6}%,${lead?.6+.3*one:.42-.26*one})`;ctx.lineWidth=lead?1.6+one*.9:1.2;ctx.stroke()}
  ctx.globalCompositeOperation='source-over'
 }
 if(calm){apart=0;draw();addEventListener('resize',draw);return}
 loop(cv,dt=>{
  const end=document.documentElement.scrollHeight-innerHeight,g=smooth(.04,1.05,(end-scrollY)/(cv.offsetHeight*1.15))
  apart+=(g-apart)*Math.min(1,dt*3.2);if(apart<.004)apart=0;stir=Math.max(0,stir-dt*.9);t+=dt
  if(apart===0&&!was){was=true;cv.animate([{filter:'brightness(1) drop-shadow(0 0 0 rgba(61,220,132,0))'},{filter:'brightness(1.9) drop-shadow(0 0 16px rgba(61,220,132,.9))',offset:.25},{filter:'brightness(1) drop-shadow(0 0 0 rgba(61,220,132,0))'}],{duration:1300,easing:'ease-out'})}
  if(apart>.2)was=false
  draw()},'0px')
 cv.addEventListener('pointermove',e=>{const r=cv.getBoundingClientRect();px=(e.clientX-r.left)/r.width;stir=Math.min(2.6,stir+.22)},{passive:true})
})

// ---- the two waves of the logo do the same: they meet at the end of the page
part('logo',()=>{
 const wave=document.querySelector('.brand svg path:nth-child(2)');if(!wave||calm)return
 let due=false;const set=()=>{due=false;const end=document.documentElement.scrollHeight-innerHeight;wave.style.transform=`translateX(${(-4*clamp(end>50?scrollY/end:0,0,1)).toFixed(2)}px)`}
 addEventListener('scroll',()=>{if(!due){due=true;requestAnimationFrame(set)}},{passive:true});set()
})
})()
