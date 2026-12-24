'use strict';
const byId=id=>document.getElementById(id), el=(tag,text,cls)=>{const n=document.createElement(tag);if(text!==undefined)n.textContent=text;if(cls)n.className=cls;return n;};
let items=[],book='both',index=-1,filtered=[];
const filters=['query','category','service','prep'],titles={food:'Voglio mangiare!',bar:'Voglio bere!',both:'Trattoria & Bacaro'};
function options(){for(const field of ['category','service','prep']){const select=byId(field),value=select.value;select.replaceChildren(new Option('All',''));[...new Set(items.filter(i=>book==='both'||i.book===book).map(i=>i[field]).filter(Boolean))].sort().forEach(v=>select.add(new Option(v,v)));select.value=[...select.options].some(o=>o.value===value)?value:'';}}
function choose(){const q=byId('query').value.toLowerCase().trim();return items.filter(i=>(book==='both'||i.book===book)&&(!q||Object.values(i).join(' ').toLowerCase().includes(q))&&['category','service','prep'].every(f=>!byId(f).value||i[f]===byId(f).value));}
function folio(page,n){page.append(el('p',n,'folio'));}
function linkEntry(item){const b=el('button',item.title+' — '+item.category,'contents-row');b.onclick=()=>{index=filtered.findIndex(i=>i.id===item.id);render();};return b;}
function openBook(which,animate){book=which;index=-1;filters.forEach(f=>byId(f).value='');options();byId('library').hidden=true;byId('reader').hidden=false;render();if(animate){const box=byId('spread');box.classList.remove('book-open');void box.offsetWidth;box.classList.add('book-open');}}
function detail(page,label,value){page.append(el('h3',label),el('p',value||'To be recorded'));}
function render(){filtered=choose();const left=byId('left'),right=byId('right');left.replaceChildren();right.replaceChildren();const rail=byId('thumbs');rail.replaceChildren();for(const [label,n] of [['Front matter',-2],['Contents',-1],...filtered.map((x,i)=>[x.title,i]),['Back matter',filtered.length]]){const b=el('button',label);b.onclick=()=>{index=n;render();};rail.append(b);}
if(index===-2){left.append(el('h2',titles[book]),el('p','Dedication — forthcoming'),el('p','Epigraph — forthcoming'));right.append(el('h2','A note on recipes'),el('p','Original preparations unless otherwise indicated. Publication and reuse terms forthcoming.'));folio(left,'∅');folio(right,'i');}
else if(index===-1){left.append(el('h2',titles[book]),el('p','Browse, search, or filter recipes across both books.'));right.append(el('h2','Table of contents'));if(!filtered.length)right.append(el('p','No matching entries.'));for(const item of filtered){right.append(linkEntry(item));}folio(left,'ii');folio(right,'iii');}
else if(index>=filtered.length){left.append(el('h2','Back matter'),el('p','Kitchen equipment — forthcoming'),el('p','Bar preparation philosophy — forthcoming'));right.append(el('h2','Bibliography'),el('p','References and acknowledgements — forthcoming'));}
else {const item=filtered[index];const number=items.filter(i=>i.book===item.book).findIndex(x=>x.id===item.id)*2;for(const p of [left,right]){const h=el('button',item.category+' | '+(item.subcategory||''),'category');h.onclick=()=>{index=-1;render();};p.append(h);}left.append(el('h2',item.title));if(item.image){const photo=el('img');photo.src=item.image;photo.alt=item.english;left.append(photo);}left.append(el('p',item.description));right.append(el('h2',item.english),el('p',item.occasion||'Date and occasion to be recorded'));const columns=el('div',undefined,'detail-cols'),one=el('div'),two=el('div');detail(one,'Serving',item.serving);detail(one,'Nutrition',item.nutrition);if(item.prep)detail(one,'Preparation code',item.prep);detail(two,'Ingredients',item.ingredients);detail(two,'Preparation',item.instructions);columns.append(one,two);right.append(columns);folio(left,number);folio(right,number+1);}
byId('prev').disabled=index<=-2;byId('next').disabled=index>=filtered.length;byId('page-status').textContent=index<0?(index===-2?'Front matter':'Contents'):index>=filtered.length?'Back matter':(index+1)+' of '+filtered.length+' matches';
}
for(const button of document.querySelectorAll('[data-book]'))button.onclick=()=>openBook(button.dataset.book,true);
byId('shelf').onclick=()=>{byId('reader').hidden=true;byId('library').hidden=false;};
byId('both').onclick=byId('shelf-browse').onclick=()=>openBook('both',false);
for(const f of filters)byId(f).addEventListener(f==='query'?'input':'change',()=>{index=-1;render();});
byId('contents').onclick=()=>{index=-1;render();};byId('front').onclick=()=>{index=-2;render();};byId('back').onclick=()=>{index=filtered.length;render();};
function turn(d){index+=d;render();const s=byId('spread');s.classList.remove('turning');void s.offsetWidth;s.classList.add('turning');}
byId('prev').onclick=()=>turn(-1);byId('next').onclick=()=>turn(1);
fetch('catalog.json').then(r=>{if(!r.ok)throw Error('Could not load catalogue');return r.json()}).then(data=>{items=data;options();render();}).catch(e=>{byId('reader').hidden=false;byId('left').textContent=e.message;});
