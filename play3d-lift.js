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
 L.build=()=>{
  const wood=o.wood||'#b9773f',pale=o.pale||'#c98c52',grain=[.045,.045,.0028],far=-ex
  const side=(sg,z1)=>roundBox([Math.min(sg*IN,sg*(IN+WALL)),-IN,0],[Math.max(sg*IN,sg*(IN+WALL)),IN+WALL,z1],3,2)
  put(merge([roundBox([-IN-WALL,IN,0],[IN+WALL,IN+WALL,H],3,2),side(far,H),side(ex,top),roundBox([-IN-WALL,-IN,H-WALL],[IN+WALL,IN+WALL,H],4,2)]),{color:wood,grain,model:T,shine:.1})
  put(box([-IN,-IN,0],[IN,IN,2]),{color:'#3a2c22',model:T,cast:false})
  put(merge([-118,0,118].map(x=>box([x-8,IN-12,2],[x+8,IN,top+70]))),{color:'#26211d',model:T,shine:.25})          // the rails the platform climbs
  L.lamp=put(merge([box([-IN+14,-IN+4,H-WALL-5],[IN-14,-IN+16,H-WALL]),box([far*(IN-5),-IN+10,30],[far*(IN-1),-IN+18,top-30])]),{color:'#ffb45e',model:T,cast:false,emit:.4})
  parts.push(put(roundBox([-HALF,-HALF,0],[HALF,HALF,SLAB],3,2),{color:pale,grain:[.0028,.045,.045],shine:.12}))
  parts.push(put(merge([box([-70,HALF-6,-6],[70,IN-13,60]),...[-118,0,118].map(x=>box([x-14,IN-22,0],[x+14,IN-12,46]))]),{color:'#2f2925'}))
  parts.push(L.pads=put(merge([-20,0,20].map(x=>P3.cylinder([x,36,SLAB],[x,36,SLAB+1.6],6,14))),{color:'#e0a93b',shine:.6}))
 }
 L.frame=()=>{
  const m=mul(T,move(0,0,L.z-SLAB));for(const p of parts)p.model=m
  L.lamp.emit=L.charging?1.5:L.moving?.9:.35;L.pads.emit=L.charging?.8:0
 }
 return L
}
