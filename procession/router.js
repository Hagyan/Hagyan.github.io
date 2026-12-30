(function(root,factory){if(typeof module==='object')module.exports=factory();else root.Router=factory()})(this,function(){
'use strict';
const R=3958.76,rad=x=>x*Math.PI/180;
function miles(a,b){let d=rad(b.lat-a.lat),e=rad(b.lon-a.lon),v=Math.sin(d/2)**2+Math.cos(rad(a.lat))*Math.cos(rad(b.lat))*Math.sin(e/2)**2;return 2*R*Math.asin(Math.min(1,Math.sqrt(v)))}
function bearing(a,b){let p=rad(a.lat),q=rad(b.lat),d=rad(b.lon-a.lon);return Math.atan2(Math.sin(d)*Math.cos(q),Math.cos(p)*Math.sin(q)-Math.sin(p)*Math.cos(q)*Math.cos(d))*180/Math.PI}
const classSpeed={motorway:55,motorway_link:30,trunk:45,trunk_link:25,primary:35,primary_link:25,secondary:30,secondary_link:20,tertiary:25,tertiary_link:20,unclassified:25,residential:25,living_street:10,service:10,road:20};
function speed(t){let v=t.maxspeed||'',match=v.match(/^\s*(\d+(?:\.\d+)?)\s*(mph|km\/h|kph)?\s*$/i);return match?(+match[1])*(match[2]?.toLowerCase()==='mph'?1:0.621371):classSpeed[t.highway]||20}
function access(t){return !['no','private','customers','delivery','destination','permit','agricultural','forestry','emergency'].includes((t.motorcar||t.motor_vehicle||t.vehicle||t.access||'yes').toLowerCase())}
function normalized(s){return String(s||'').toLowerCase().replace(/\bdr\.?\b/g,'drive').replace(/\bave\.?\b/g,'avenue').replace(/[^a-z0-9]/g,'')}
function build(osm){
 if(!Array.isArray(osm.elements))throw Error('Expected Overpass JSON with elements.');
 let nodes=new Map, ways=new Map, out=new Map, edges=[], rules=new Map, unsupportedWays=new Set, issues={unsupportedRelations:0,conditionalWays:0,missingNodes:0,conditionalNodes:0};
 for(let x of osm.elements){if(x.type==='node')nodes.set(x.id,x);if(x.type==='way')ways.set(x.id,x)}
 for(let r of osm.elements){if(r.type!=='relation'||r.tags?.type!=='restriction')continue;
  let t=r.tags, restriction=t['restriction:motorcar']||t['restriction:motor_vehicle']||t.restriction||'';
  if((t.except||'').split(';').some(s=>['motorcar','motor_vehicle','vehicle'].includes(s.trim())))continue;
  let fr=r.members.filter(m=>m.role==='from'&&m.type==='way'),to=r.members.filter(m=>m.role==='to'&&m.type==='way'),via=r.members.filter(m=>m.role==='via');
  if(via.length!==1||via[0].type!=='node'||!fr.length||!to.length||!(/^(no_|only_)/.test(restriction))||Object.keys(t).some(k=>k.includes(':conditional'))){
    issues.unsupportedRelations++;for(let m of via)if(m.type==='way')unsupportedWays.add(m.ref);if(via.some(m=>m.type==='node')||!via.length)for(let m of fr)unsupportedWays.add(m.ref);continue}
  for(let f of fr){let key=via[0].ref+'|'+f.ref;if(!rules.has(key))rules.set(key,{no:new Set,only:new Set,uturn:false});let rule=rules.get(key);for(let z of to){if(restriction==='no_u_turn'&&f.ref===z.ref)rule.uturn=true;else rule[restriction.startsWith('only_')?'only':'no'].add(z.ref)}}
 }
 const nodeAllowed=n=>access(n.tags||{})&&!Object.keys(n.tags||{}).some(k=>/^(access|motor_vehicle|motorcar|vehicle):conditional$/.test(k))&&!['bollard','block','bus_trap','cycle_barrier','jersey_barrier','stile','turnstile','gate','lift_gate','swing_gate','chain'].includes(n.tags?.barrier);
 for(let w of ways.values()){
  let t=w.tags||{},h=t.highway;if(!(h in classSpeed)||!access(t)||unsupportedWays.has(w.id)||t.area==='yes'||t.construction||t.proposed)continue;
  if(Object.keys(t).some(k=>/^(access|motor_vehicle|motorcar|vehicle|oneway|highway):conditional$/.test(k))){issues.conditionalWays++;continue}
  let one=t['oneway:motorcar']||t['oneway:motor_vehicle']||t.oneway||((h==='motorway'||t.junction==='roundabout')?'yes':'no');
  if(!['yes','1','true','no','0','false','-1','reverse'].includes(one)){issues.conditionalWays++;continue}
  let forward=!['-1','reverse'].includes(one),backward=['-1','reverse','no','0','false'].includes(one);
  if(['-1','reverse'].includes(one))forward=false;
  function edge(a,b){let A=nodes.get(a),B=nodes.get(b);if(!A||!B){issues.missingNodes++;return}if(!nodeAllowed(A)||!nodeAllowed(B))return;let d=miles(A,B);if(d<1e-8)return;let e={id:edges.length,a,b,way:w.id,t,d,heading:bearing(A,B),speed:speed(t)};if(!Number.isFinite(e.speed)||e.speed<=0)return;edges.push(e);if(!out.has(a))out.set(a,[]);out.get(a).push(e)}
  for(let j=1;j<w.nodes.length;j++){let a=w.nodes[j-1],b=w.nodes[j];if(forward)edge(a,b);if(backward)edge(b,a)}
 }
 return {nodes,ways,edges,out,rules,issues};
}
function allowed(e,p){let t=e.t,h=t.highway;if(h==='service'&&!p.service)return false;if(!p.procession)return true;
 if(h.startsWith('motorway')||t.motorroad==='yes'||t.expressway==='yes')return false;
 if(p.trunk&&h.startsWith('trunk'))return false;if(p.primary&&h.startsWith('primary'))return false;
 let banned=(p.avoid||[]).map(normalized).filter(Boolean), labels=[t.name,t.ref,t.alt_name,t.official_name,t.old_name].flatMap(x=>String(x||'').split(';')).map(normalized);
 return !banned.some(x=>labels.includes(x)||((x==='pa309'||x==='i76'||x==='us1')&&labels.some(y=>y.includes(x))))}
function snap(g,coord,p,max=0.20){let best=null,bd=Infinity;for(let [id,es] of g.out){if(!es.some(e=>allowed(e,p)))continue;let d=miles(coord,g.nodes.get(id));if(d<bd){best=id;bd=d}}if(best===null||bd>max)throw Error('No eligible road node within '+Math.round(max*5280)+' feet of a point. Pick a road centerline within the extract.');return {id:best,d:bd}}
class Heap{constructor(){this.a=[]}push(x){let a=this.a,i=a.length;a.push(x);while(i){let p=(i-1)>>1;if(a[p][0]<=x[0])break;a[i]=a[p];i=p}a[i]=x}pop(){let a=this.a,top=a[0],x=a.pop();if(a.length){let i=0;while(2*i+1<a.length){let j=2*i+1;if(j+1<a.length&&a[j+1][0]<a[j][0])j++;if(a[j][0]>=x[0])break;a[i]=a[j];i=j}a[i]=x}return top}get size(){return this.a.length}}
function turnAngle(prev,e){return prev?((e.heading-prev.heading+540)%360)-180:0}
function turnRule(g,prev,e,p,start,end){if(!prev||!p.procession||p.hearse===false)return {penalty:0,angle:Math.abs(turnAngle(prev,e)),relaxed:false};let angle=Math.abs(turnAngle(prev,e)),limit=p.sharpLimit||110,approach=false,circle=prev.t.junction==='roundabout'||e.t.junction==='roundabout';
 if(angle>=limit&&!circle){let rad=p.approachRadius??.075;if(rad>0){let n=g.nodes.get(e.a),a=g.nodes.get(start),b=g.nodes.get(end),next=g.nodes.get(e.b);approach=(miles(n,a)<=rad&&miles(next,a)<=rad*1.2)||(miles(n,b)<=rad&&miles(next,b)<miles(n,b))}if(!approach)return {blocked:true,penalty:0,angle,relaxed:false}}
 let penalty=angle>=limit?120:angle>=90?60:angle>=70?18:angle>=50?5:0;return {penalty,angle,relaxed:angle>=limit&&!circle&&approach}}
function quietPenalty(g,e,p,start,end){if(!p.procession||p.quiet===false)return 0;
 let h=e.t.highway.replace(/_link$/,''),rate=({motorway:220,trunk:200,primary:120,secondary:75,tertiary:35,unclassified:8,residential:0,living_street:8,service:45,road:30})[h]||0;
 if(e.t.highway.endsWith('_link'))rate+=30;
 let names=(p.quietNames||['Germantown Avenue']).map(normalized).filter(Boolean),labels=[e.t.name,e.t.ref,e.t.alt_name,e.t.official_name].flatMap(x=>String(x||'').split(';')).map(normalized);
 let avoided=names.some(x=>labels.includes(x));if(avoided){let a=g.nodes.get(e.a),b=g.nodes.get(e.b),s=g.nodes.get(start),d=g.nodes.get(end),near=(miles(a,s)<=.12&&miles(b,s)<=.12)||(miles(a,d)<=.12&&miles(b,d)<=.12);if(!near)rate+=250;}return e.d*rate}
function maneuver(prev,e){if(!prev)return null;let angle=turnAngle(prev,e);if(prev.t.junction!=='roundabout'&&e.t.junction==='roundabout')return 'Roundabout';
 if(e.t.junction==='roundabout'||prev.t.junction==='roundabout')return null;
 if(Math.abs(angle)>=150)return 'U-turn';
 let same=prev.way===e.way||((prev.t.name||prev.t.ref)&&(prev.t.name||prev.t.ref)===(e.t.name||e.t.ref));
 if(!same&&Math.abs(angle)>=30)return angle<0?'Left':'Right';
 if(!same&&e.t.highway.endsWith('_link'))return 'Ramp/exit';return null}
function route(g,ids,p){
 if(ids.length<2)throw Error('Need origin and destination');let start=ids[0],end=ids.at(-1),targets=ids.slice(1),q=new Heap,dist=new Map,rec=new Map,quietCache=new Map;const qcost=e=>{let v=quietCache.get(e.id);if(v===undefined){v=quietPenalty(g,e,p,start,end);quietCache.set(e.id,v)}return v};
 let advance=(n,i)=>{while(i<targets.length&&n===targets[i])i++;return i};
 let si=advance(start,0),sk=start+'|-1|'+si;dist.set(sk,0);q.push([0,start,-1,si,sk]);let final=null,steps=0;
 while(q.size){let [cost,n,last,k,key]=q.pop();if(cost!==dist.get(key))continue;if(k===targets.length){final=key;break}if(++steps>1500000)throw Error('Search limit; use a smaller extract or fewer checkpoints.');
  let prev=last<0?null:g.edges[last],rule=prev&&g.rules.get(n+'|'+prev.way);
  for(let e of g.out.get(n)||[]){if(!allowed(e,p))continue;if(prev&&e.b===prev.a)continue;
   if(rule&&(rule.no.has(e.way)||(rule.only.size&&!rule.only.has(e.way))||(rule.uturn&&e.b===prev.a)))continue;
   let tr=turnRule(g,prev,e,p,start,end);if(tr.blocked)continue;let m=maneuver(prev,e),secs=e.d/Math.min(p.cap||100,e.speed)*3600,signal=g.nodes.get(e.b)?.tags?.highway==='traffic_signals';
   let nc=cost+secs+tr.penalty+qcost(e)+(m?(p.turnDelay||0):0)+(signal?(p.signalDelay||0):0),nk=advance(e.b,k),newKey=e.b+'|'+e.id+'|'+nk;
   if(nc<(dist.get(newKey)??Infinity)){dist.set(newKey,nc);rec.set(newKey,{key,edge:e.id});q.push([nc,e.b,e.id,nk,newKey])}}
 }
 if(!final)throw Error('No route satisfies these restrictions and ordered checkpoints. Do not silently relax the exclusions.');
 let path=[];for(let key=final;key!==sk;){let r=rec.get(key);path.push(g.edges[r.edge]);key=r.key}path.reverse();
 let distance=0,moving=0,turns=[],signals=0,geometryPenalty=0,localPenalty=0,sharpTurns=[],maxAngle=0,majorDistance=0,namedDistance=0,localDistance=0;
 for(let i=0;i<path.length;i++){let e=path[i],m=maneuver(path[i-1],e),tr=turnRule(g,path[i-1],e,p,start,end);geometryPenalty+=tr.penalty;localPenalty+=qcost(e);let h=e.t.highway.replace(/_link$/,'');if(['motorway','trunk','primary','secondary'].includes(h))majorDistance+=e.d;if(['residential','unclassified','living_street','service'].includes(h))localDistance+=e.d;if((p.quietNames||['Germantown Avenue']).map(normalized).some(x=>[e.t.name,e.t.ref,e.t.alt_name].map(normalized).includes(x)))namedDistance+=e.d;maxAngle=Math.max(maxAngle,tr.angle);if(tr.angle>=90)sharpTurns.push({angle:Math.round(tr.angle),node:e.a,road:e.t.name||e.t.ref||e.t.highway,relaxed:tr.relaxed,roundabout:e.t.junction==='roundabout'||path[i-1]?.t.junction==='roundabout'});distance+=e.d;moving+=e.d/Math.min(p.cap||100,e.speed)*3600;if(g.nodes.get(e.b)?.tags?.highway==='traffic_signals')signals++;if(m)turns.push({type:m,road:e.t.name||e.t.ref||e.t.highway,node:e.a})}
 return {path,distance,moving,turns,signals,seconds:dist.get(final)-geometryPenalty-localPenalty,objectiveSeconds:dist.get(final),geometryPenalty,localPenalty,majorDistance,namedDistance,localDistance,sharpTurns,maxAngle,visited:steps};
}
return {build,allowed,snap,route,miles,maneuver,turnAngle,turnRule,quietPenalty};
});
