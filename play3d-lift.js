'use strict'
// The charging station that is also a lift: a small cabinet whose floor plate rides up its back rails to the height of a
// couch seat or a mattress. Used by lift.html, and made to drop into other scenes (the bed).
// Loaded after play3d.js. Lengths in mm.
/**
 * o: at [x, y] (middle of the platform on the floor), turn (degrees about z; the open front faces the cabinet's own -y),
 *    top (height of the upper level), exit (-1: the robot leaves at the top towards the cabinet's -x, +1: towards +x), wood, pale.
 * In the cabinet's own frame the robot walks in heading +y.
 */
function makeLift(o){
 const {put,box,roundBox,merge}=P3
 const top=o.top,ex=o.exit??-1,turn=o.turn||0,T=mul(move(o.at[0],o.at[1],0),turnZ(turn))
 const HALF=168,IN=176,WALL=18,SLAB=10,H=top+270,VMAX=45,ACC=90          // platform half size, bay half size, panel thickness, platform thickness, cabinet height, mm/s, mm/s2
 const c=Math.cos(turn*D),s=Math.sin(turn*D)
 const L={z:SLAB,target:SLAB,v:0,top,low:SLAB,charging:false,checks:[],HALF,IN,WALL,H,ex}
 L.toLocal=(x,y)=>{const dx=x-o.at[0],dy=y-o.at[1];return [c*dx+s*dy,-s*dx+c*dy]}
 L.toWorld=(x,y)=>[o.at[0]+c*x-s*y,o.at[1]+s*x+c*y]
 const pose=(x,y,a)=>[...L.toWorld(x,y),a+turn]
 // where the robot stands: in front on the floor, on the platform (its feet centred), and just off the lift at the top
 L.pose={front:pose(0,-IN-330,90),on:pose(0,-5,90),out:pose(ex*(IN+WALL+150),-5,90)}
 L.onPlatform=(x,y,m=0)=>{const [lx,ly]=L.toLocal(x,y);return Math.abs(lx)<HALF-m&&Math.abs(ly)<HALF-m}
 L.onSill=(x,y)=>{const [lx,ly]=L.toLocal(x,y);return lx*ex>=HALF-1&&lx*ex<IN+WALL+12&&Math.abs(ly)<IN}
 L.inCabinet=(x,y,m=0)=>{const [lx,ly]=L.toLocal(x,y);return Math.abs(lx)<IN+WALL+m&&ly>-IN-m&&ly<IN+WALL+m}
 /** Height of the lift's floor under a point, or null where the point is not on the lift. */
 L.ground=(x,y)=>L.onPlatform(x,y,-6)?L.z:L.onSill(x,y)?top:null
 L.atTop=()=>Math.abs(L.z-top)<.05;L.atBottom=()=>Math.abs(L.z-SLAB)<.05
 L.send=where=>{L.target=where==='up'?top:SLAB}
 /** One step. feet: where the robot's feet are, [[x, y], ...]; still: it is not moving. The platform only moves when nothing is half on it and its rider is still. */
 L.step=(dt,feet,still)=>{
  const on=feet.filter(f=>L.onPlatform(f[0],f[1],5)).length,near=feet.filter(f=>L.onPlatform(f[0],f[1],-22)||L.onSill(f[0],f[1])).length
  L.riding=on===feet.length&&feet.length>0
  L.checks=[['Nothing half on the platform',near===0||L.riding],['Rider standing still',!L.riding||still]]
  const go=L.checks.every(k=>k[1]),d=L.target-L.z,want=go?Math.sign(d)*Math.min(VMAX,Math.sqrt(2*ACC*Math.abs(d))):0
  L.v+=clamp(want-L.v,-ACC*dt*(go?1:3),ACC*dt);L.z+=L.v*dt
  if(go&&Math.abs(d)<.3&&Math.abs(L.v)<6){L.z=L.target;L.v=0}
  L.moving=Math.abs(L.v)>.5;L.blocked=!go&&Math.abs(d)>.3
  if(L.charging&&!(L.riding&&L.sitting()))L.charging=false
 }
 // ---- what a rider does, as routines for P3.run
 L.sitting=()=>set.height<5
 L.sit=function*(){set.height=.3;set.stance=20;sim.order=[0,0,0];while(Math.abs(sim.h-.3)>.05||!P3.still())yield;yield* P3.wait(.2)}
 L.stand=function*(){L.charging=false;set.height=34;set.stance=0;while(Math.abs(sim.h-34)>.05)yield;yield* P3.wait(.2)}
 /** Sit down on the contacts and ride to 'up' or 'down'. The rider must already be standing or sitting on the platform. */
 L.ride=function*(where,say=()=>{}){
  const there=()=>where==='up'?L.atTop():L.atBottom()
  if(!L.sitting()){say('Sitting down on the charging contacts');yield* L.sit()}
  L.charging=true;yield* P3.wait(.7)
  if(!there()){say(where==='up'?'Going up':'Going down');L.send(where);while(!there())yield;yield* P3.wait(.3)}
 }
 /** Put the rider on the platform at the bottom, sitting on the contacts, with no animation. */
 L.seat=()=>{L.z=L.target=SLAB;L.v=0;set.height=.3;set.stance=20;P3.teleport(...L.pose.on);L.charging=true}
 const parts=[]
 // ---- how it looks: a small piece of oak furniture. Everything stays inside the size above; only the platform and its carriage move.
 L.build=()=>{
  const {cylinder,ring,tube}=P3,wood=o.wood||'#b9773f',pale=o.pale||'#c98c52',mat=o.mat||'oak',far=-ex,X=[.002,.04,.04],Y=[.04,.002,.04],Z=[.04,.04,.002],OUT=IN+WALL,B=IN+WALL,F=-IN
  const mixed=(a,b,t)=>{const p=rgb(a),q=rgb(b);return '#'+p.map((v,k)=>Math.round(clamp(v+(q[k]-v)*t,0,1)*255).toString(16).padStart(2,'0')).join('')}
  const band=mixed(wood,'#ffffff',.22),dark=mixed(wood,'#000000',.34),edge=mixed(wood,'#000000',.55)
  const on=(list,m)=>put(merge(list),{model:T,...m}),x0=s=>Math.min(s*IN,s*OUT),x1=s=>Math.max(s*IN,s*OUT)
  // panels: sides and back with standing grain, a lid on top with a shadow gap under it
  const side=(sg,z1)=>roundBox([x0(sg),F+1.5,8],[x1(sg),B,z1],1.6,1)
  on([side(far,H-WALL-3),side(ex,top-1.5),roundBox([-OUT,IN,8],[OUT,B,H-WALL-3],1.6,1)],{color:wood,mat,grain:Z})
  on([roundBox([-OUT,F,H-WALL],[OUT,B,H],2.6,2)],{color:wood,mat,grain:X})
  on([box([-OUT+5,F+7,H-WALL-4],[OUT-5,B-5,H-WALL+1])],{color:edge,mat:'rawwood',cast:false})
  // edge banding on every cut edge that shows, and a rounded lip on the low side, where the robot walks out
  on([roundBox([x0(far),F,8],[x1(far),F+2.4,H-WALL-3],1,1),roundBox([x0(ex),F,8],[x1(ex),F+2.4,top-1.5],1,1),box([-OUT+2.5,F-.3,H-WALL+3],[OUT-2.5,F+.6,H-3])],{color:band,mat,grain:[.004,.08,.08],cast:false})
  on([roundBox([x0(ex),F,top-3],[x1(ex),IN,top],1.4,1)],{color:band,mat,grain:Y})
  // plinth and levelling feet
  on([box([-OUT+7,F+12,0],[-IN+1,B-6,9]),box([IN-1,F+12,0],[OUT-7,B-6,9]),box([-IN,IN+2,0],[IN,B-6,9])],{color:'#26221f',mat:'plastic'})
  on([box([-IN,-IN,0],[IN,IN,1.6])],{color:'#2d2825',mat:'rubber',cast:false})
  // two hinges and a finger notch: the lid opens for the motor
  on([-110,110].flatMap(x=>[cylinder([x-19,B-1.6,H-1.2],[x+19,B-1.6,H-1.2],3.1,10),roundBox([x-19,B-19,H-.6],[x+19,B-2,H+.7],.6,1)]),{color:'#c9a259',mat:'brass'})
  on([-110,110].flatMap(x=>[-12,0,12].map(e=>cylinder([x+e,B-11,H+.5],[x+e,B-11,H+1.1],2.1,8))),{color:'#8f713a',mat:'brass',cast:false})
  // back of the bay: two steel guide rails with their screws, a toothed belt between them round two wheels, the motor under the lid
  const RT=top+78,rail=x=>[roundBox([x-10,IN-5,6],[x+10,IN,RT],1.2,1),roundBox([x-6,IN-13,6],[x+6,IN-4,RT],2,1)]
  on([...rail(-118),...rail(118)],{color:'#b4babd',mat:'steel'})
  {const g=[];for(const x of [-118,118])for(let z=40;z<RT-14;z+=70)g.push(cylinder([x,IN-14,z],[x,IN-12.8,z],3.1,9));on(g,{color:'#3b4043',mat:'metal',cast:false})}
  {const g=[box([-13,IN-9,34],[-5,IN-7,RT-10]),box([5,IN-9,34],[13,IN-7,RT-10])];for(let z=38;z<RT-14;z+=8)g.push(box([-13,IN-7.2,z],[-5,IN-5.6,z+4]),box([5,IN-7.2,z],[13,IN-5.6,z+4]));on(g,{color:'#25282a',mat:'rubber',cast:false})}
  on([RT-8,34].flatMap(z=>[cylinder([0,IN-16,z],[0,IN-2,z],13,18),ring([0,IN-16,z],13,1.4,[0,1,0],18)]),{color:'#8d9497',mat:'metal'})
  on([roundBox([-52,IN-44,RT+14],[52,IN,H-WALL-6],6,2),roundBox([-134,IN-13,RT+2],[134,IN,RT+13],2,1)],{color:'#33383b',mat:'plastic'})
  on([-30,-18,-6,6,18,30].map(x=>roundBox([x-2,IN-45,RT+30],[x+2,IN-43,H-WALL-24],1,1)),{color:'#17191a',mat:'plastic',cast:false})
  // light strips in their channels, and the signal lamp in the front edge of the lid
  on([box([-IN+12,F+3,H-WALL-7],[IN-12,F+18,H-WALL-3.5]),box([Math.min(far*(IN-6),far*IN),F+8,28],[Math.max(far*(IN-6),far*IN),F+20,top-28])],{color:'#c3c8ca',mat:'metal',cast:false})
  L.lamp=on([box([-IN+15,F+5,H-WALL-8],[IN-15,F+16,H-WALL-6.5]),box([Math.min(far*(IN-7.4),far*(IN-5.5)),F+10,31],[Math.max(far*(IN-7.4),far*(IN-5.5)),F+18,top-31])],{color:'#ffb45e',mat:'flat',cast:false,emit:.4})
  on([ring([far*(IN-26),F-.4,H-WALL/2],4.4,1,[0,1,0],20)],{color:'#c3c8ca',mat:'chrome',cast:false})
  L.signal=on([cylinder([far*(IN-26),F-1.1,H-WALL/2],[far*(IN-26),F+1,H-WALL/2],3.6,18)],{color:'#dfe7e2',mat:'flat',cast:false,emit:.5})
  // the platform: board, banding, a ribbed mat let into it (its top is the height the robot stands on), three sprung contacts in a dark plate
  const lay=(list,m)=>{const p=put(merge(list),m);parts.push(p);return p},M=150
  lay([roundBox([-HALF,-HALF,0],[HALF,HALF,SLAB-.8],1.6,1),roundBox([-HALF,-HALF,1],[HALF,-M,SLAB],1,1),roundBox([-HALF,M,1],[HALF,HALF,SLAB],1,1),roundBox([-HALF,-M,1],[-M,M,SLAB],1,1),roundBox([M,-M,1],[HALF,M,SLAB],1,1)],{color:pale,mat,grain:X})
  lay([roundBox([-HALF,-HALF-.4,.8],[HALF,-HALF+1.4,SLAB-.4],.8,1)],{color:mixed(pale,'#ffffff',.25),mat,grain:X,cast:false})
  {const g=[];for(let y=-M+4;y<M-4;y+=9)g.push(box([-M+2,y,SLAB-1.4],[M-2,y+5.4,SLAB]));lay(g,{color:'#4a4f4d',mat:'rubber',cast:false})}
  lay([roundBox([-38,24,SLAB-1],[38,48,SLAB+.5],.7,1)],{color:'#1f2224',mat:'plastic',cast:false})
  L.pads=lay([-20,0,20].map(x=>cylinder([x,36,SLAB],[x,36,SLAB+1.6],6,20)),{color:'#e0a93b',mat:'brass'})
  // the carriage: a steel angle under the board, two runners on the rails, a clamp on the belt
  lay([roundBox([-134,HALF-7,-5],[134,IN-15,58],2,1),...[-118,118].map(x=>roundBox([x-17,IN-21,-4],[x+17,IN-5,56],3,2)),roundBox([-18,IN-18,8],[18,IN-5,46],2,1)],{color:'#3a3f42',mat:'metal'})
  lay([-118,118].flatMap(x=>[8,44].flatMap(z=>[-9,9].map(e=>cylinder([x+e,IN-22,z],[x+e,IN-20.6,z],2.6,8)))),{color:'#c6cbcd',mat:'steel',cast:false})
 }
 L.frame=()=>{
  const m=mul(T,move(0,0,L.z-SLAB));for(const p of parts)p.model=m
  L.lamp.emit=L.charging?1.5:L.moving?.9:.35;L.pads.emit=L.charging?.8:0
  const c=L.blocked?'#ff7a45':L.moving?'#ffb347':L.charging?'#4fd68a':'#dfe7e2';if(L.signal.color!==c)L.signal.paint(c);L.signal.emit=c==='#dfe7e2'?.5:1.3
 }
 return L
}
