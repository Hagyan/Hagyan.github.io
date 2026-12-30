(function(root,factory){if(typeof module==='object')module.exports=factory();else root.Handoff=factory()})(this,function(){
'use strict';
function coord(n){return Number(n.lat).toFixed(6)+','+Number(n.lon).toFixed(6)}
function shape(g,route,max=3,isBlocked=()=>false,isNamed=()=>false){let q=route.path||[],total=route.distance||0;if(total<.55||!q.length)return {points:[],crossings:0,paired:0};
 let bannedNodes=new Set,namedNodes=new Set;for(let e of g.edges){if(isBlocked(e)){bannedNodes.add(e.a);bannedNodes.add(e.b)}if(isNamed(e)){namedNodes.add(e.a);namedNodes.add(e.b)}}
 let named=[...namedNodes].map(id=>g.nodes.get(id)).filter(Boolean);
 let s=0,candidates=[],bridges=[],crossings=[],namedCrossings=[],nearRun=null;
 for(let i=0;i<q.length;i++){let e=q[i];s+=e.d;if(bannedNodes.has(e.b)&&(!crossings.length||s-crossings.at(-1)>.10))crossings.push(s);
 let rn=g.nodes.get(e.b),near=named.some(n=>Math.abs(n.lat-rn.lat)<.0011&&Math.abs(n.lon-rn.lon)<.0015&&Math.hypot((n.lat-rn.lat)*69,(n.lon-rn.lon)*53)<.065);
 if(near){if(nearRun===null)nearRun={start:s,end:s};else nearRun.end=s}else if(nearRun!==null){namedCrossings.push((nearRun.start+nearRun.end)/2);nearRun=null}
 if(e.t.bridge&&e.t.bridge!=='no')bridges.push(s);let z=q[i+1],n=g.nodes.get(e.b);if(!z||!n||s<.14||total-s<.14||e.t.bridge&&e.t.bridge!=='no'||z.t.bridge&&z.t.bridge!=='no'||e.t.junction==='roundabout'||z.t.junction==='roundabout'||n.tags?.highway==='traffic_signals'||(g.out.get(e.b)||[]).length>2)continue;
 let road=e.t.name||e.t.ref||e.t.highway,next=z.t.name||z.t.ref||z.t.highway;let angle=Math.abs(((z.heading-e.heading+540)%360)-180);if(road!==next||angle>25)continue;candidates.push({lat:n.lat,lon:n.lon,road,s,node:e.b})}
 if(nearRun!==null)namedCrossings.push((nearRun.start+nearRun.end)/2);let k=Math.min(max,Math.max(1,Math.floor(total/.85))),chosen=[],paired=0;
 // Cover the full corridor, not just the earliest obstructed junctions.
 // Each equally spaced route bin receives at most one anchor. Near named
 // exclusions and bridge approaches preferentially shape that bin.
 for(let i=0;i<k;i++){let low=total*i/k,high=total*(i+1)/k,mid=(low+high)/2,eligible=candidates.filter(c=>c.s>=low&&c.s<high&&chosen.every(x=>Math.abs(c.s-x.s)>.14));if(!eligible.length)continue;
  function score(c){let namedBonus=namedCrossings.some(x=>Math.abs(c.s-x)<.18)?.28:0;let bridgeBonus=bridges.some(x=>Math.abs(c.s-x)<.15)?.2:0;return Math.abs(c.s-mid)-namedBonus-bridgeBonus}
  eligible.sort((a,b)=>score(a)-score(b));chosen.push(eligible[0])
 }
 // An actual before/after pair is preferable to a point on the intersection.
 // If there are room and unused slots, add both; otherwise keep coverage.
 for(let at of [...namedCrossings,...crossings]){let hasBefore=chosen.some(c=>c.s<at-.025&&at-c.s<.25),hasAfter=chosen.some(c=>c.s>at+.025&&c.s-at<.25);if(hasBefore&&hasAfter){paired++;continue}
  if(chosen.length>=k)continue;
  let before=candidates.filter(c=>c.s<at-.025&&at-c.s<.25).sort((a,b)=>b.s-a.s)[0],after=candidates.filter(c=>c.s>at+.025&&c.s-at<.25).sort((a,b)=>a.s-b.s)[0];
  if(before&&after){let pair=[hasBefore?null:before,hasAfter?null:after].filter(Boolean);if(chosen.length+pair.length<=k){chosen.push(...pair);paired++}}
 }
 return {points:chosen.sort((a,b)=>a.s-b.s),crossings:crossings.length+namedCrossings.length,named: namedCrossings.length,paired}}
function select(g,route,max=3,isBlocked){return shape(g,route,max,isBlocked).points}
function links(origin,dest,via=[]){let o=coord(origin),d=coord(dest),v=via.slice(0,3).map(coord),appleV=via.slice(0,10).map(coord),enc=encodeURIComponent;
 return {apple:'https://maps.apple.com/directions?source='+enc(o)+'&destination='+enc(d)+'&mode=driving&avoid=highways'+appleV.map(x=>'&waypoint='+enc(x)).join(''),google:'https://www.google.com/maps/dir/?api=1&origin='+enc(o)+'&destination='+enc(d)+'&travelmode=driving&avoid=highways'+(v.length?'&waypoints='+enc(v.join('|')):''),waze:'https://waze.com/ul?ll='+enc(d)+'&navigate=yes'}}
function namedBlocked(e,avoid){let norm=x=>String(x||'').toLowerCase().replace(/\bdr\b/g,'drive').replace(/\bave\b/g,'avenue').replace(/[^a-z0-9]/g,'');let labels=[e.t.name,e.t.ref,e.t.alt_name,e.t.official_name].flatMap(x=>String(x||'').split(';')).map(norm);return (avoid||[]).map(norm).filter(Boolean).some(x=>labels.includes(x))}
return {shape,select,links,coord,namedBlocked};
});
