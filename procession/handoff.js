(function(root,factory){if(typeof module==='object')module.exports=factory();else root.Handoff=factory()})(this,function(){
'use strict';
function coord(n){return Number(n.lat).toFixed(6)+','+Number(n.lon).toFixed(6)}
// Anchor on the interior of uninterrupted mapped street runs, never at a junction.
const CLEAR=.025, END=.14, SEPARATE=.14;
const road=e=>e.t.name||e.t.ref||e.t.highway;
const bridge=e=>e.t.bridge&&e.t.bridge!=='no';
const round=e=>e.t.junction==='roundabout';
const angle=(a,b)=>Math.abs(((b.heading-a.heading+540)%360)-180);
function geometry(g,route){
 let q=route.path||[],total=route.distance||0,s=0,edges=[],boundaries=[0],runs=[],bridges=[],start=0,runRoad=null,bridgeStart=null;
 // Incoming-only branches are important too; out-degree alone misses one-way junctions.
 let neighbors=new Map;for(let e of g.edges){for(let [a,b] of [[e.a,e.b],[e.b,e.a]]){if(!neighbors.has(a))neighbors.set(a,new Set);neighbors.get(a).add(b)}}
 for(let i=0;i<q.length;i++){let e=q[i],z=q[i+1],from=s;s+=e.d;edges.push({e,from,to:s});let n=g.nodes.get(e.b);
  if(bridge(e)&&bridgeStart===null)bridgeStart=from;
  if(bridgeStart!==null&&(!z||!bridge(z))){bridges.push({start:bridgeStart,end:s});bridgeStart=null}
  if(runRoad===null)runRoad=road(e);
  if(!z||neighbors.get(e.b)?.size!==2||n?.tags?.highway==='traffic_signals'||n?.tags?.highway==='stop'||road(e)!==road(z)||angle(e,z)>25||!!bridge(e)!==!!bridge(z)||!!round(e)!==!!round(z)){
    runs.push({start,end:s,road:runRoad});boundaries.push(s);start=s;runRoad=null
  }
 }
 let candidates=[],cursor=0;
 for(let run of runs){
  let lo=Math.max(run.start+CLEAR,END),hi=Math.min(run.end-CLEAR,total-END);if(hi<lo)continue;
  // Midway through a sufficiently long clean street run; interpolate the actual directed edge.
  let at=(lo+hi)/2;while(cursor+1<edges.length&&edges[cursor].to<at)cursor++;let x=edges[cursor],e=x.e;
  if(!e||bridge(e)||round(e)||!e.d||at<x.from||at>x.to)continue;
  let a=g.nodes.get(e.a),b=g.nodes.get(e.b),t=(at-x.from)/e.d;
  candidates.push({lat:a.lat+t*(b.lat-a.lat),lon:a.lon+t*(b.lon-a.lon),road:run.road,s:at,edge:e.id,from:e.a,to:e.b,heading:e.heading,clearance:Math.min(at-run.start,run.end-at)});
 }
 return {candidates,bridges,boundaries,edges}
}
function shape(g,route,max=3,isBlocked=()=>false,isNamed=()=>false){
 let q=route.path||[],total=route.distance||0;if(total<.55||!q.length)return {points:[],crossings:0,paired:0,bridges:0,bridgePaired:0};
 let {candidates,bridges}=geometry(g,route),bannedNodes=new Set,namedNodes=new Set;
 for(let e of g.edges){if(isBlocked(e)){bannedNodes.add(e.a);bannedNodes.add(e.b)}if(isNamed(e)){namedNodes.add(e.a);namedNodes.add(e.b)}}
 let named=[...namedNodes].map(id=>g.nodes.get(id)).filter(Boolean),s=0,crossings=[],namedCrossings=[],nearRun=null;
 for(let e of q){s+=e.d;if(bannedNodes.has(e.b)&&(!crossings.length||s-crossings.at(-1)>.10))crossings.push(s);
 let n=g.nodes.get(e.b),near=named.some(m=>Math.abs(m.lat-n.lat)<.0011&&Math.abs(m.lon-n.lon)<.0015&&Math.hypot((m.lat-n.lat)*69,(m.lon-n.lon)*53)<.065);
 if(near){if(nearRun===null)nearRun={start:s,end:s};else nearRun.end=s}else if(nearRun!==null){namedCrossings.push((nearRun.start+nearRun.end)/2);nearRun=null}}
 if(nearRun!==null)namedCrossings.push((nearRun.start+nearRun.end)/2);
 let k=Math.min(max,Math.max(1,Math.floor(total/.85))),chosen=[],paired=0,bridgePaired=0;
 const far=c=>chosen.every(x=>Math.abs(c.s-x.s)>=SEPARATE);
 // Reserve two directional ON-ROUTE street anchors across meaningful bridge runs.
 // Do not aim at the bridge or its short, intersection-heavy approaches.
 for(let b of bridges.filter(b=>b.end-b.start>.05)){
  if(chosen.length+2>k)break;
  let before=candidates.filter(c=>c.s<b.start-.045&&b.start-c.s<.45&&far(c)).sort((a,b)=>b.s-a.s)[0],
      after=candidates.filter(c=>c.s>b.end+.045&&c.s-b.end<.45&&far(c)).sort((a,b)=>a.s-b.s)[0];
  if(before&&after&&after.s-before.s>=SEPARATE){chosen.push(before,after);bridgePaired++}
 }
 // Retain full corridor coverage. Add only clear interior candidates.
 for(let i=0;i<k&&chosen.length<k;i++){let low=total*i/k,high=total*(i+1)/k,mid=(low+high)/2;
  if(chosen.some(c=>c.s>=low&&c.s<high))continue;
  let eligible=candidates.filter(c=>c.s>=low&&c.s<high&&far(c));if(!eligible.length)continue;
  let score=c=>Math.abs(c.s-mid)-(namedCrossings.some(x=>Math.abs(c.s-x)<.18)?.18:0);
  eligible.sort((a,b)=>score(a)-score(b));chosen.push(eligible[0])
 }
 for(let at of [...namedCrossings,...crossings]){
  let hasBefore=chosen.some(c=>c.s<at-.025&&at-c.s<.25),hasAfter=chosen.some(c=>c.s>at+.025&&c.s-at<.25);if(hasBefore&&hasAfter){paired++;continue}if(chosen.length>=k)continue;
  let before=candidates.filter(c=>c.s<at-.025&&at-c.s<.25&&far(c)).sort((a,b)=>b.s-a.s)[0],after=candidates.filter(c=>c.s>at+.025&&c.s-at<.25&&far(c)).sort((a,b)=>a.s-b.s)[0];
  let pair=[hasBefore?null:before,hasAfter?null:after].filter(Boolean);
  if((hasBefore||before)&&(hasAfter||after)&&pair.length+chosen.length<=k&&pair.every((c,i)=>!i||c.s-pair[i-1].s>=SEPARATE)){chosen.push(...pair);paired++}
 }
 return {points:chosen.sort((a,b)=>a.s-b.s),crossings:crossings.length+namedCrossings.length,named:namedCrossings.length,paired,bridges:bridges.filter(b=>b.end-b.start>.05).length,bridgePaired}
}
function select(g,route,max=3,isBlocked){return shape(g,route,max,isBlocked).points}
function links(origin,dest,via=[]){let o=coord(origin),d=coord(dest),v=via.slice(0,3).map(coord),appleV=via.slice(0,10).map(coord),enc=encodeURIComponent;
 return {apple:'https://maps.apple.com/directions?source='+enc(o)+'&destination='+enc(d)+'&mode=driving&avoid=highways'+appleV.map(x=>'&waypoint='+enc(x)).join(''),google:'https://www.google.com/maps/dir/?api=1&origin='+enc(o)+'&destination='+enc(d)+'&travelmode=driving&avoid=highways'+(v.length?'&waypoints='+enc(v.join('|')):''),waze:'https://waze.com/ul?ll='+enc(d)+'&navigate=yes'}}
function namedBlocked(e,avoid){let norm=x=>String(x||'').toLowerCase().replace(/\bdr\b/g,'drive').replace(/\bave\b/g,'avenue').replace(/[^a-z0-9]/g,'');let labels=[e.t.name,e.t.ref,e.t.alt_name,e.t.official_name].flatMap(x=>String(x||'').split(';')).map(norm);return (avoid||[]).map(norm).filter(Boolean).some(x=>labels.includes(x))}
return {shape,geometry,select,links,coord,namedBlocked};
});
