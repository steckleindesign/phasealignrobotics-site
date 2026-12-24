'use strict'
const $=s=>document.querySelector(s),stage=$('#stage'),canvas=$('#robot'),gl=canvas.getContext('webgl2',{antialias:true,alpha:true,preserveDrawingBuffer:true})
const D=Math.PI/180,views={Angle:[-29,30],Front:[0,0],Side:[-90,0],Rear:[180,0],Top:[-90,90],Underside:[-90,-90]}
const legs=['Front L','Front R','Rear L','Rear R'],hues=['#aa3b12','#066288','#844899','#246545']
let pose=0,finish=0,az=-29,el=30,zoom=1,centers=false,hidden=false,grid=true,W,H,scale,right,up,eye,program,assets
const buttons=(id,names,click)=>names.forEach((name,i)=>{let b=document.createElement('button');b.textContent=name;b.onclick=()=>click(i,name);$(id).append(b)})
const pressed=(id,on)=>$(id).setAttribute('aria-pressed',on)
function init(){
 program=gl.createProgram()
 function shader(type,src){
  const s=gl.createShader(type);gl.shaderSource(s,'#version 300 es\n'+src);gl.compileShader(s)
  if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));gl.attachShader(program,s)
 }
 shader(gl.VERTEX_SHADER,`layout(location=0) in vec3 vertex;
 uniform mat4 model; uniform vec3 right,up,eye; uniform vec2 scale;
 out vec3 p;
 void main(){p=(model*vec4(vertex*.01,1.)).xyz;vec3 q=p-vec3(0.,0.,51.);
 gl_Position=vec4(vec2(dot(q,right),dot(q,up))*scale,-dot(q,eye)/600.,1.);}`)
 shader(gl.FRAGMENT_SHADER,`precision highp float; in vec3 p; uniform vec3 color,eye;out vec4 pixel;
 void main(){
 vec3 n=normalize(cross(dFdx(p),dFdy(p)));
 vec3 l=normalize(vec3(.45,-.55,1.));
 float key=max(dot(n,l),0.);
 float highlight=pow(max(dot(n,normalize(l+eye)),0.),30.);
 float k=.60+.35*key+.13*n.z+.16*max(dot(n,eye),0.)+.12*max(dot(n,vec3(-.5,.7,.5)),0.);
 pixel=vec4(color*k+.18*highlight+.025*pow(1.-abs(dot(n,eye)),2.),1.);}`)
 gl.linkProgram(program);if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(program))
 gl.useProgram(program);gl.enable(gl.DEPTH_TEST)
 assets=robot.meshes.map(([name,c,s,v,f])=>{
  const vao=gl.createVertexArray();gl.bindVertexArray(vao)
  function buf(type,data){const a=Uint8Array.from(atob(data),ch=>ch.charCodeAt(0));gl.bindBuffer(type,gl.createBuffer());gl.bufferData(type,a,gl.STATIC_DRAW);return a.length}
  buf(gl.ARRAY_BUFFER,v);gl.enableVertexAttribArray(0);gl.vertexAttribPointer(0,3,gl.SHORT,false,0,0)
  const count=buf(gl.ELEMENT_ARRAY_BUFFER,f)/2
  return {name,vao,count,colors:[c,s].map(str=>str.slice(1).match(/../g).map(n=>parseInt(n,16)/255))}
 })
}
const dot=(p,v)=>p[0]*v[0]+p[1]*v[1]+(p[2]-51)*v[2]
const project=p=>[W/2+dot(p,right)*scale,H/2-dot(p,up)*scale]
function line(ctx,a,b){ctx.beginPath();ctx.moveTo(...project(a));ctx.lineTo(...project(b));ctx.stroke()}
function draw(){
 if(!gl)return
 W=stage.clientWidth;H=stage.clientHeight
 const d=Math.min(devicePixelRatio||1,2)
 for(let c of stage.querySelectorAll('canvas'))if(c.width!==Math.round(W*d)||c.height!==Math.round(H*d)){c.width=Math.round(W*d);c.height=Math.round(H*d)}
 const a=az*D,e=el*D,p=robot.poses[pose]
 right=[-Math.sin(a),Math.cos(a),0];up=[-Math.sin(e)*Math.cos(a),-Math.sin(e)*Math.sin(a),Math.cos(e)];eye=[Math.cos(e)*Math.cos(a),Math.cos(e)*Math.sin(a),Math.sin(e)]
 scale=Math.min(W/460,H/(174+300*Math.abs(Math.sin(e))))*zoom
 const bg=$('#ground').getContext('2d'),fg=$('#overlay').getContext('2d')
 for(const ctx of [bg,fg]){ctx.setTransform(d,0,0,d,0,0);ctx.clearRect(0,0,W,H)}
 if(grid&&el>=0){
 bg.strokeStyle='#475c4c22';bg.lineWidth=1
 if(el>3)for(let i=-650;i<=650;i+=25){line(bg,[i,-650,0],[i,650,0]);line(bg,[-650,i,0],[650,i,0])}
 else{bg.fillStyle='#435148';bg.fillRect(0,project([0,0,0])[1],W,1)}
 }
 if(el>0){
 bg.save();bg.translate(...project([0,0,0]));bg.scale(scale,scale*Math.sin(e));let g=bg.createRadialGradient(0,0,8,0,0,165);g.addColorStop(0,'#18291f40');g.addColorStop(1,'#18291f00');bg.fillStyle=g;bg.fillRect(-165,-165,330,330);bg.restore()
 }
 gl.viewport(0,0,canvas.width,canvas.height);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
 const loc=n=>gl.getUniformLocation(program,n)
 for(const [key,val] of Object.entries({right,up,eye}))gl.uniform3fv(loc(key),val)
 gl.uniform2f(loc('scale'),2*scale/W,2*scale/H)
 for(const [id,m] of p.parts){
 const part=assets[id];if(hidden&&/^(tray|seat|liner)/.test(part.name))continue
 gl.uniformMatrix4fv(loc('model'),false,m);gl.uniform3fv(loc('color'),part.colors[finish]);gl.bindVertexArray(part.vao);gl.drawElements(gl.TRIANGLES,part.count,gl.UNSIGNED_SHORT,0)
 }
 if(centers)p.marks.forEach((chain,i)=>{
 fg.strokeStyle=hues[i];fg.lineWidth=3;line(fg,chain[0],chain[1]);line(fg,chain[1],chain[2])
 chain.forEach((point,j)=>{const [x,y]=project(point);fg.beginPath();fg.arc(x,y,9,0,7);fg.fillStyle=hues[i];fg.fill();fg.strokeStyle='white';fg.lineWidth=1;fg.stroke();fg.fillStyle='white';fg.textAlign='center';fg.font='bold 11px system-ui';fg.fillText('HKA'[j],x,y+4)})
 })
 document.querySelectorAll('#views button').forEach((b,i)=>b.setAttribute('aria-pressed',az===Object.values(views)[i][0]&&el===Object.values(views)[i][1]))
}
const angles=['Angle','Side','Angle','Side','Side','Front','Front','Top','Top','Front','Top','Angle']
function view(name){[az,el]=views[name];zoom=1;draw()}
function show(i){
 pose=i;const p=robot.poses[i]
 $('#label').textContent=p.label;$('#desc').textContent=p.desc
 $('.stamp').textContent=String(i+1).padStart(2,'0')+' / '+p.label
 $('tbody').innerHTML=p.angles.map((r,j)=>'<tr><td style="border-left:4px solid '+hues[j]+';padding-left:4px">'+legs[j]+'</td>'+r.map((n,k)=>'<td>'+n+(k<3?'°':'')+'</td>').join('')+'</tr>').join('')
 $('.stats').innerHTML=[['L × W × H (mm)',p.dims.join(' × ')],['Belly center',p.h+' mm'],['Pitch',p.pitch+'°'],['Roll',p.roll+'°'],['Feet down',p.angles.filter(r=>!r[3]).length+' / 4']].map(([label,n])=>'<div><small>'+label+'</small><b>'+n+'</b></div>').join('')
 document.querySelectorAll('#buttons button').forEach((b,j)=>b.setAttribute('aria-pressed',i===j))
 if(!gl)stage.style.background='center/contain no-repeat #e8eae5 url(img/revf/poses/'+i+'.webp)'
 draw()
}
function paint(i){finish=i;document.querySelectorAll('#colors button').forEach((b,j)=>b.setAttribute('aria-pressed',i===j));draw()}
buttons('#buttons',robot.poses.map(p=>p.label),show)
buttons('#views',Object.keys(views),(i,n)=>view(n))
buttons('#colors',['Clay','Pale Sage'],paint)
$('#grid').onclick=()=>{pressed('#grid',grid=!grid);draw()}
$('#axes').onclick=()=>{pressed('#axes',centers=!centers);draw()}
$('#tray').onclick=()=>{pressed('#tray',hidden=!hidden);$('#tray').textContent=hidden?'Show tray':'Hide tray';draw()}
$('#reset').onclick=()=>view('Angle')
function magnify(k){zoom=Math.max(.58,Math.min(3.2,zoom*k));draw()}
$('#plus').onclick=()=>magnify(1.17);$('#minus').onclick=()=>magnify(1/1.17)
let pointers=new Map()
const span=()=>{let [a,b]=pointers.values();return Math.hypot(a.x-b.x,a.y-b.y)}
stage.onpointerdown=e=>{stage.setPointerCapture(e.pointerId);pointers.set(e.pointerId,e)}
stage.onpointerup=stage.onpointercancel=stage.onlostpointercapture=e=>pointers.delete(e.pointerId)
stage.onpointermove=e=>{
 const last=pointers.get(e.pointerId);if(!last)return
 const before=pointers.size===2?span():0;pointers.set(e.pointerId,e)
 if(before){magnify(span()/before);return}
 az-=(e.x-last.x)*.45;el=Math.min(90,Math.max(-90,el+(e.y-last.y)*.45));draw()
}
stage.addEventListener('wheel',e=>{e.preventDefault();magnify(Math.exp(-.001*e.deltaY))},{passive:false})
robot.poses.forEach((p,i)=>{
 const b=document.createElement('button')
 b.innerHTML='<img loading="lazy" alt="" src="img/revf/poses/'+i+'.webp"><span>'+p.label+' · '+angles[i]+'</span>'
 b.onclick=()=>{show(i);view(angles[i]);$('#views').scrollIntoView()}
 $('#gridpics').append(b)
})
if(gl)init()
else{
 $('#views').style.display=$('#colors').style.display=$('#tools').style.display='none'
 stage.nextElementSibling.nextElementSibling.textContent='Static Clay views. Enable WebGL 2 for rotation and joint overlays.'
 stage.style.touchAction='auto'
}
pressed('#grid',true);paint(0);show(0)
new ResizeObserver(draw).observe(stage)
