// Lower bounds when the two largest evacuation disks stay on distinct targets.
"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const crypto = require("node:crypto");

const five = [0,1,3,5,7,11,15,19,23,27,31,39,47,55,63,71,79,87,95,103,111,127,143,159,175,191,207];
const evac = n => (five[n+1]-1)/2;

// A=0, D=1, X=2, P=3. In the five-peg projection E=4 is also available.
// Once the second largest disk leaves A, the remaining small disks must
// clear A,D and later A,X. A unit edge represents the intervening large move.
function distances(pegs,n,withPrefix) {
  const size=pegs**n, powers=Array.from({length:n},(_,j)=>pegs**j);
  const top=new Uint8Array(pegs), occupied=new Uint8Array(size);
  const stepMask=new Uint32Array(size);
  const shifts=[];
  for (let from=0;from<pegs;from++) for (let to=0;to<pegs;to++) {
    if (from!==to) shifts.push([from,to]);
  }
  for (let s=0;s<size;s++) {
    top.fill(n);
    let v=s;
    for (let j=0;j<n;j++) {
      const p=v%pegs;
      if (top[p]===n) top[p]=j;
      occupied[s]|=1<<p;
      v=Math.floor(v/pegs);
    }
    for(let i=0;i<shifts.length;i++) {
      const [from,to]=shifts[i];
      if(top[from]<top[to]) stepMask[s]|=1<<i;
    }
  }
  const topPowers = Array.from({length:pegs},()=>new Uint32Array(size));
  for(let s=0;s<size;s++) {
    let v=s;
    for(let j=0;j<n;j++) {
      const p=v%pegs;
      if (!topPowers[p][s]) topPowers[p][s]=powers[j];
      v=Math.floor(v/pegs);
    }
  }
  function run(suffix) {
    const count=suffix?2*size:size, dist=new Int16Array(count).fill(-1), queue=new Int32Array(count);
    let head=0,tail=0;
    function add(v,d) {
      if (dist[v]<0) {dist[v]=d;queue[tail++]=v;}
    }
    if(suffix) {
      for (let s=0;s<size;s++) if (!(occupied[s]&5)) add(size+s,0);
    } else add(0,0);
    while(head<tail) {
      const v=queue[head++], late=v>=size, s=late?v-size:v;
      const d=dist[v]+1;
      if (late && !(occupied[s]&3)) add(s,d);
      let mask=stepMask[s];
      while(mask) {
        const bit=mask&-mask, [from,to]=shifts[31-Math.clz32(bit)];
        add(v+(to-from)*topPowers[from][s],d);
        mask^=bit;
      }
    }
    assert.equal(tail,count);
    return dist;
  }
  const prefix=withPrefix?run(false):null, suffix=run(true);
  const entries=[];
  for(let mask=0;mask<2**n;mask++) {
    let state=0;
    for(let j=0;j<n;j++) state+=(mask&(1<<j)?1:2)*powers[j];
    entries.push({prefix:prefix?prefix[state]:0,suffix:suffix[state]-1});
  }
  return entries;
}

function check(m,budget) {
  const small=m-2, prefixes=new Map(), outsiders=new Map(), missing=[];
  let layouts=0, tested=0;
  for(let d=0;d<=small;d++) for(let x=0;x<=small-d;x++) {
    const z=small-d-x;
    const pref=Math.max(evac(small),five[z]+five[d]+five[x]);
    const post=evac(d)+evac(x);
    if(pref+2+post>budget) continue;
    // E cannot be emptied during the suffix, even after discarding all other
    // disks. In particular its final bottom has already landed there.
    assert.ok(evac(z)>budget-pref-2);
    if(!outsiders.has(d+x)) outsiders.set(d+x,distances(5,d+x,false));
    const all=outsiders.get(d+x);
    for(let mask=0;mask<all.length;mask++) {
      let count=0;
      for (let v=mask;v;v&=v-1) count++;
      if(count!==d) continue;
      layouts++;
      if(pref+2+all[mask].suffix>budget) continue;
      for(let h=0;h<=d+x;h++) {
        const r=small-h, low=d+x-h, hiMask=mask>>>low;
        let inD=0;
        for(let v=hiMask;v;v&=v-1) inD++;
        const dl=d-inD,xl=low-dl;
        if(!prefixes.has(h)) prefixes.set(h,distances(4,h,true));
        const high=prefixes.get(h)[hiMask];
        const lowPrefix=Math.max(five[z]+five[dl]+five[xl],evac(r-1)+1+evac(z-1));
        const pre=Math.max(pref,lowPrefix+high.prefix);
        const after=Math.max(post,all[mask].suffix,evac(dl)+evac(xl)+high.suffix);
        tested++;
        if(pre+2+after<=budget) missing.push({d,x,z,mask,h,prefixCap:budget-2-after});
      }
    }
  }
  console.log({m,budget,layouts,tested,remaining:missing.length});
  return missing;
}

function matchGates(cases,filename) {
  const bytes=zlib.gunzipSync(fs.readFileSync(filename));
  assert.equal(crypto.createHash("sha256").update(bytes).digest("hex"),
    "84af18da7deef761a7a293ec5a1898c871dca6360bdb4a04290a4785c75959c8");
  assert.equal(bytes.readUInt32LE(4),23);
  assert.equal(bytes.readUInt32LE(8),88);
  const key=entry=>[entry.d,entry.x,entry.z,entry.mask,entry.h].join(",");
  const remaining=new Set(cases.map(key));
  assert.ok(cases.every(entry=>entry.prefixCap<=88));
  let goals=0, matched=0;
  for(let pos=16;pos<bytes.length;pos+=8) {
    const raw=bytes.readBigUInt64LE(pos);
    assert.ok(raw<=BigInt(Number.MAX_SAFE_INTEGER));
    let state=Number(raw);
    const piles=[[],[],[],[],[]];
    for(let disk=0;disk<23;disk++) {
      piles[state%5].push(disk);
      state=Math.floor(state/5);
    }
    if(piles[0].length || piles[4].length) continue;
    goals++;
    for(const E of [1,2,3]) for(const D of [1,2,3]) {
      if(E===D || !piles[E].length) continue;
      const X=6-E-D, other=piles[D].concat(piles[X]).sort((a,b)=>a-b);
      const mask=other.reduce((w,d,i)=>w+(piles[D].includes(d)?2**i:0),0);
      const entry={d:piles[D].length,x:piles[X].length,z:piles[E].length,
        mask,h:22-piles[E].at(-1)};
      if(remaining.has(key(entry))) matched++;
    }
  }
  console.log({goals,matched});
  assert.equal(matched,0);
}
if(require.main===module) {
  if(process.argv[2]==="--27") {
    assert.equal(check(26,109).length,0);
    const cases=check(26,110);
    assert.equal(cases.length,65);
    assert.ok(cases.every(c=>c.prefixCap===95 && c.z===15 && c.h>=5 && c.h<=7));
  } else matchGates(check(25,102),process.argv[2]??path.join(__dirname,"../data/verify25-parent.bin.gz"));
}
