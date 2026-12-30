'use strict';
const CACHE='procession-atlas-v05-public';
const ASSETS=['./index.html','./router.js','./address.js','./handoff.js','./atlas-chunks.json','./nw-philly.osm.json.gz.000.bin','./nw-philly.osm.json.gz.001.bin','./nw-philly.osm.json.gz.002.bin','./nw-philly.osm.json.gz.003.bin','./nw-philly.osm.json.gz.004.bin','./nw-philly.osm.json.gz.005.bin','./nw-philly.osm.json.gz.006.bin','./nw-philly.osm.json.gz.007.bin','./nw-philly.osm.json.gz.008.bin','./nw-philly.osm.json.gz.009.bin','./nw-philly.osm.json.gz.010.bin','./nw-philly.osm.json.gz.011.bin','./nw-philly.osm.json.gz.012.bin','./nw-philly.osm.json.gz.013.bin','./nw-philly.osm.json.gz.014.bin','./nw-philly.osm.json.gz.015.bin','./nw-philly.osm.json.gz.016.bin','./nw-philly.osm.json.gz.017.bin','./nw-philly.osm.json.gz.018.bin','./addresses.json.gz.000.bin','./addresses.json.gz.001.bin','./addresses.json.gz.002.bin','./addresses.json.gz.003.bin','./addresses.json.gz.004.bin','./addresses.json.gz.005.bin','./addresses.json.gz.006.bin','./addresses.json.gz.007.bin','./addresses.json.gz.008.bin','./manifest.webmanifest','./icon.svg'];
// Cache only this same-origin static bundle. No GPS, user routes, query strings, or external requests.
const base=new URL('./',self.location.href),urls=new Map(ASSETS.map(a=>[new URL(a,base).href,a]));
self.addEventListener('install',ev=>ev.waitUntil(caches.open(CACHE).then(c=>c.addAll(ASSETS)).then(()=>self.skipWaiting())));
self.addEventListener('activate',ev=>ev.waitUntil(caches.keys().then(keys=>Promise.all(keys.filter(k=>k.startsWith('procession-atlas-')&&k!==CACHE).map(k=>caches.delete(k)))).then(()=>self.clients.claim())));
self.addEventListener('fetch',ev=>{
 const u=new URL(ev.request.url);if(ev.request.method!=='GET'||u.origin!==base.origin||u.search||!urls.has(u.href)&&u.href!==base.href)return;
 const key=u.href===base.href?'./index.html':urls.get(u.href);
 ev.respondWith(caches.open(CACHE).then(async c=>{let hit=await c.match(key);if(hit)return hit;let res=await fetch(ev.request);if(res.ok)await c.put(key,res.clone());return res}));
});
