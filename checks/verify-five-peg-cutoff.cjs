// Integer bounds for possible levels of a first five-peg counterexample.
"use strict";
const assert = require("node:assert/strict");

const tetra = i => i * (i + 1) * (i + 2) / 6;
const tri = i => i * (i + 1) / 2;
const pow = i => 1n << BigInt(i);
const max = (a, b) => a > b ? a : b;
const min = (a, b) => a < b ? a : b;
const ceil = (a, b) => (a + b - 1n) / b;
function last(lo, hi, accepts) {
  while (lo < hi) {
    const mid = Math.ceil((lo + hi) / 2);
    if (accepts(mid)) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}
function level(n) {
  let i = Math.max(0, Math.floor(Math.cbrt(6*n))-1);
  while (tetra(i+1) <= n) i++;
  while (tetra(i) > n) i--;
  return i;
}
function triLevel(n) {
  let i = Math.floor((Math.sqrt(8*n+1)-1)/2);
  while (tri(i+1) <= n) i++;
  while (tri(i) > n) i--;
  return i;
}
const fiveAt = i => BigInt(1 + i*(i-1)/2) * pow(i) - 1n;
function five(n) {
  const i = level(n);
  return fiveAt(i) + BigInt(n-tetra(i)) * pow(i);
}
function four(n) {
  const i = triLevel(n);
  return 1n + BigInt(i-1+n-tri(i))*pow(i);
}
const evac4 = n => (four(n+1)-1n)/2n;
const evac5 = n => (five(n+1)-1n)/2n; // Only for smaller ordinary towers.
const essential4 = n => n < 3 ? BigInt(n) : (four(n)+7n)/4n;
// At the first large move two rods are clear. A later large move touches a
// third rod occupied initially. Insert one new large disk move at each gate.
const clearing4 = n => n===0?0n:essential4(n+2)-2n;
function firstAbove(value, fn) {
  let hi = 1;
  while (fn(hi) <= value) hi *= 2;
  return last(0, hi, n => fn(n) <= value) + 1;
}
function inverseFive(value,levelLimit) {
  const j=last(0,levelLimit,h=>fiveAt(h)<=value);
  return tetra(j)+Number((value-fiveAt(j))/pow(j));
}

// Excess over F(q) in the gathering construction on at most three occupied
// rods. Fill the lower-level blocks first, keeping each recursive call at
// a strictly lower level. This expression
// is nondecreasing across a tetrahedral boundary as well as inside it.
function excess(q) {
  const w = level(q), u = q - tetra(w);
  const slots = i => tri(i)+i;
  const j = last(0, w, i => slots(i) <= u);
  const base = BigInt(w-2)*pow(w+2) + BigInt(2*w+8);
  return base/2n + BigInt(u-tri(j))*pow(j+1);
}
const gather=require("./hanoi-gather-costs.cjs").gatheringCosts(four,five);
// Check the marginal algorithm against independent minimization over all
// splits, including unrestricted empty small and large groups.
function checkGatheringSplits(through) {
  const rows=Array.from({length:4},()=>[0n]);
  const names=["genericFour","nearFour","genericFive","nearFive"];
  for(let n=1;n<=through;n++) {
    for(let mode=0;mode<4;mode++) {
      let best=null;
      for(let v=0;v<=n;v++) {
        const s=n-v;
        if(s===0 && (mode===0 || mode===2)) continue;
        const three=pow(s)-1n;
        const value=[
          ()=>rows[0][v]+2n*four(v)+three+pow(s-1)-1n,
          ()=>rows[0][v]+four(v)+three,
          ()=>rows[2][v]+five(v)+rows[0][s],
          ()=>rows[2][v]+five(v)+rows[1][s]
        ][mode]();
        best=best===null?value:min(best,value);
      }
      rows[mode].push(best);
      assert.equal(gather[names[mode]](n),best);
    }
  }
}
const prep = n => n<=tetra(81)?min(five(n)+excess(n),gather.nearFive(n)):five(n)+excess(n);
const essential = [0n];
const essentialSamples=[[]];

// Compare the closed form with the full gathering recursion, including transitions
// at every tetrahedral boundary in the range of the certificate.
function checkGathering(q) {
  if (q === 0) return assert.equal(excess(0), 0n);
  const w = level(q), u = q-tetra(w);
  const s = tri(w)+Math.max(0,u-tri(w)+1), v = q-s;
  assert.ok(v >= 0 && v < tetra(w));
  assert.equal(five(q), 2n*five(v)+four(s));
  assert.equal(excess(q), excess(v)+four(s));
  assert.ok(excess(q) >= excess(q-1));
}

// Small-disk moves in completed intervals and three-peg moves of large
// disks are disjoint. Charge a cost g to every interval, including the last
// one, and allow one extra g in the numerator for that last interval.
const rateCache=new Map();
function threePegRate(g) {
  if(rateCache.has(g)) return rateCache.get(g);
  const essential3=h=>h<2?BigInt(h):1n+pow(h-2);
  const h=last(1,g.toString(2).length+3,q=>
    BigInt(q-1)*(essential3(q)-essential3(q-1))<=g+essential3(q-1));
  const answer={height:BigInt(h),cost:g+essential3(h)};
  rateCache.set(g,answer);
  return answer;
}
function essentialContradiction(L, D, m=tetra(L)) {
  const maxPerInterval = D.toString(2).length + 1;
  const outside = firstAbove(D, clearing4);
  function excludes(t,g,B) {
    const intervals = D / g + 1n;
    const {height,cost}=threePegRate(g);
    const capacity=(D+g)*height/cost;
    const large = min(intervals*BigInt(maxPerInterval),capacity)+1n;
    if (large >= BigInt(m)) return false;
    const kept = m - Number(large) - outside + 1;
    return kept > t && (five(kept)+1n)/2n > D+B;
  }
  for (let i = L; i >= Math.max(1,L-32); i--) {
    if(i<L && excludes(tetra(i),essential[i],prep(tetra(i)))) return true;
    if(L<=81 && i>=L-16 && essentialSamples[i]) {
      for(const {t,g,B} of essentialSamples[i]) if(t<m && excludes(t,g,B)) return true;
    }
  }
  return false;
}
function extendEssential(L, extraLowerBound = () => 0n) {
  const a = pow(L);
  const grosu = L >= 6 ? BigInt(L-1)*pow(L-6) : 0n;
  const initial = max(max(BigInt(tetra(L)),grosu),extraLowerBound(tetra(L)));
  const unit = max(1n,BigInt(L)*a/(L<=81?1024n:64n));
  const top = Number(fiveAt(L)/unit)+1;
  const certified = last(0,top,q => {
    const D = BigInt(q)*unit;
    return D < initial || essentialContradiction(L,D);
  });
  essential.push(max(initial,BigInt(certified)*unit+1n));
  if(L<=81) {
    const samples=[{t:tetra(L),g:essential[L],B:prep(tetra(L))}];
    essentialSamples[L]=samples;
    for(let part=1;part<8;part++) {
      const t=tetra(L)+Math.floor(part*tri(L+1)/8);
      if(t<=samples.at(-1).t) continue;
      const lower=max(samples.at(-1).g,extraLowerBound(t));
      const q=last(0,Number(five(t)/unit),v=>{
        const D=BigInt(v)*unit;
        return D<lower || essentialContradiction(L,D,t);
      });
      samples.push({t,g:max(lower,BigInt(q)*unit+1n),B:prep(t)});
    }
  }
}

const scale = pow(128), tailStart = tri(170), tails = [];
tails[tailStart] = ceil(8n*171n*scale,169n*pow(170));
for (let y = tailStart-1; y >= 1; y--) {
  tails[y] = tails[y+1] + ceil(scale,clearing4(y));
}
const finiteJ = [];
for (let z=41; z<400; z++) {
  let best = -scale, witness = z;
  for (let j=z+1; j<=2*z; j++) {
    const slack = BigInt(j-z)*scale - four(j)*tails[2*z-3];
    if (slack>best) { best=slack; witness=j; }
  }
  assert.ok(4n*best>scale);
  finiteJ[z]=witness;
}

function essentialAtSize(size,unit) {
  const L=level(size);
  const mult=last(0,Number(five(size)/unit),q=>{
    const D=BigInt(q)*unit;
    return D<essential[L] || essentialContradiction(L,D,size);
  });
  return max(essential[L],BigInt(mult)*unit+1n);
}

// In the capped case a virtual stack of j0 disks has already been carried
// at cost at most cost0. Split only ranges that the coarser bounds leave open.
function checkCapCells(L,maxK,j0,cost0,capZ,coveredThrough,endBound) {
  const a=pow(L), r0=tetra(L)+1, r1=tetra(L+1);
  const cutoffs=[];
  for(let i=L-1;i>=Math.max(1,L-32);i--) {
    cutoffs.push({t:tetra(i),B:prep(tetra(i)),essential:essential[i]});
    if(L<=81 && i>=L-16) for(const {t,B,g} of essentialSamples[i].slice(1))
      cutoffs.push({t,B,essential:g});
  }
  cutoffs.sort((a,b)=>a.t-b.t);
  const essentialByBand=new Map();
  function essentialAt(r) {
    if (L>=81) return essential[L];
    const width=r1-r0+1, band=Math.floor(32*(r-r0)/width);
    if (!essentialByBand.has(band)) {
      const m=tetra(L)+Math.ceil(band*width/32);
      essentialByBand.set(band,essentialAtSize(m,a/16n));
    }
    return essentialByBand.get(band);
  }
  let cells=0;
  function check(rl,rh,kl,kh) {
    // A cell below the requested disk cutoff needs no exclusion.
    if(rh+kh+1<=coveredThrough) return true;
    if(++cells>100000) {
      if(start===end) console.log({L,cellLimit:cells});
      return false;
    }
    // For n=r+k+1 the marginal evacuation cost is 2^(level(r+k)-1).
    // Deleting one of the h outer disks in the repeated-clearing bound
    // rules out h above that exponent for a first failure.
    const maxHigher=level(rh+kh)-1;
    function projectedCost(disks) {
      const before=evac4(Math.max(0,disks-maxHigher-1));
      // All projected disks move from the second bottom's first departure
      // onward. Append a largest disk move between the final empty pegs.
      const after=essential4(disks+1)-1n;
      return max(evac4(disks),before+after);
    }
    const Nlo=max(projectedCost(kl),projectedCost(kl+j0)-cost0);
    const inc=(five(rh+kh+1)-five(rh))/2n;
    let gamma=essentialAt(rl);
    if(endBound) gamma=max(gamma,endBound(rl,kl));
    const Nhi=inc-gamma;
    if(Nlo>Nhi) return true;
    const low=max(0n,min(five(rh-capZ+1)-1n,(five(rh+kh+1)-1n)/2n-Nlo));
    const rem=min(inc-Nlo,low-(five(rl)-1n)/2n);
    if(rem<gamma) return true;
    let count=rem+1n;
    const afterFirst=rem-a/2n;
    if(afterFirst<0n) return true;
    function intervalLength(upperFor) {
      let individual=1n,priorGamma=0n,combined=null;
      for(const {B,essential:g} of cutoffs) {
        const y=Math.max(0,rl-inverseFive(upperFor(B),L+3));
        const exterior=clearing4(y);
        individual=max(individual,min(g,exterior));
        const cost=priorGamma+exterior;
        combined=combined===null?cost:min(combined,cost);
        priorGamma=max(priorGamma,g);
      }
      return max(individual,min(combined,priorGamma));
    }
    const length=intervalLength(B=>{
      const after=2n*low-five(rl)+2n*B;
      const before=min((2n*low+4n*B+1n)/3n,2n*(low-evac5(rl)+B)+1n);
      return max(after,before);
    });
    count=min(count,1n+afterFirst/length);
    function stack(h) {
      return projectedCost(kl+tri(h))-count*four(tri(h))>Nhi;
    }
    if(stack(L)) return true;
    for(let h=L<=81?1:Math.max(1,L-12);h<=L+12;h++) if(stack(h)) return true;
    if(L<=81 && (rh-rl<50 && kh-kl<50)) {
      for(const pieces of [4,16]) {
        let bounded=BigInt(pieces);
        for(let part=0;part<pieces;part++) {
          const left=a/2n+afterFirst*BigInt(part)/BigInt(pieces);
          const right=a/2n+afterFirst*BigInt(part+1)/BigInt(pieces);
          const length=intervalLength(B=>{
            const before=min((2n*low+4n*B+1n)/3n,2n*(rem-left+B)+1n);
            return max(before,2n*(right+B)-1n);
          });
          bounded+=(right-left)/length;
        }
        count=min(count,bounded);
        for(let h=1;h<=L+12;h++) if(stack(h)) return true;
      }
      // The parking schedule is independent of the virtual tower height.
      // Optimize the prefix and suffix separately for each possible number
      // of placements before the first departure of the second bottom disk.
      if(count<=16n) {
        const costs=[];
        for(let v=0;v<=L+12;v++) {
          const j=tri(v);
          costs.push({tower:four(j),prefix:evac4(Math.max(0,kl+j-maxHigher-1)),
            suffix:essential4(kl+j+1)-1n});
        }
        let excluded=true;
        for(let used=1n;used<=count;used++) {
          let prefix=0n,suffix=0n;
          for(const cost of costs) {
            prefix=max(prefix,cost.prefix-used*cost.tower);
            suffix=max(suffix,cost.suffix-(count-used)*cost.tower);
          }
          if(prefix+suffix<=Nhi) { excluded=false; break; }
        }
        if(excluded) return true;
      }
    }
    if(rl===rh && kl===kh) {
      if(start===end) console.log({L,r:rl,k:kl,markers:String(count),remaining:String(rem),Nhi:String(Nhi)});
      return false;
    }
    if(kl<kh && (rl===rh || (kh-kl)*tri(L+1)>=(rh-rl)*(maxK+1))) {
      const mid=Math.floor((kl+kh)/2);
      return check(rl,rh,kl,mid) && check(rl,rh,mid+1,kh);
    }
    const mid=Math.floor((rl+rh)/2);
    return check(rl,mid,kl,kh) && check(mid+1,rh,kl,kh);
  }
  return check(r0,r1,0,maxK);
}

function largeDeficit(L,coveredThrough=0,endBound) {
  const a=pow(L), r0=tetra(L)+1, r1=tetra(L+1), W=five(r1);
  function miss(reason,data={}) {
    if(start===end) console.log({L,reason,...data});
    return null;
  }
  const i=last(0,L-1,j=>8n*prep(tetra(j))<=a);
  const B=prep(tetra(i));
  const rare=W/essential[i]+3n;
  const b=last(0,L-1,j=>32n*rare*four(tri(j))<=a);
  const J=tri(b), Z=Math.floor(49*J/50);
  if (Z<41) return miss("cap below 41",{Z});
  const gap=Number((five(r0-Z+1)-4n*B-1n)/(3n*a))-1;
  if (gap<=0) return miss("pre-landing gap",{Z});
  // For the selected z, every ordinary pre-landing interval starts with
  // at least z+gap large-index outside disks. Bound all possible z in bands.
  const band=Math.max(1,Math.floor(gap/16));
  for (let lo=41; lo<Z;) {
    if (L<81 && lo<400) {
      const localGap=Number((five(r0-lo+1)-4n*B-1n)/(3n*a))-1;
      let covered=false;
      for(let j=lo+1;j<=Math.min(2*lo,tri(L));j++) {
        const stack=four(j);
        const before=rare*stack+W*stack/clearing4(lo+localGap);
        const post=ceil((a/2n+1n)*stack*tails[2*lo-3],scale);
        if(before+post<=BigInt(j-lo)*a/2n) {covered=true;break;}
      }
      if(!covered) return miss("marker cost",{z:lo});
      lo++;
      continue;
    }
    const hi=Math.min(lo<400?399:Z-1,Z-1,lo+band-1);
    const j=lo<400?Math.max(...finiteJ.slice(lo,hi+1)):Math.floor(50*hi/49);
    if(j>tri(L)) return miss("virtual stack height",{z:lo,j});
    const before=rare*four(j)+W*four(j)/clearing4(lo+gap);
    let room=BigInt(Math.floor(lo/49))*a/2n-ceil(4n*a,5n);
    if(lo<400) {
      room=null;
      for(let z=lo;z<=hi;z++) {
        const height=finiteJ[z];
        const post=ceil((a/2n+1n)*four(height)*tails[2*z-3],scale);
        const slack=BigInt(height-z)*a/2n-post;
        room=room===null?slack:min(room,slack);
      }
    }
    if(before>room) return miss("marker cost",{lo,hi,Z});
    lo=hi+1;
  }
  const j0=Z<400?finiteJ[Z]:Math.floor(50*Z/49);
  const capPost=Z<400?ceil((a/2n+1n)*four(j0)*tails[2*Z-3],scale):ceil(4n*a,5n);
  const capCost=rare*four(j0)+W*four(j0)/clearing4(Z+gap)+capPost;
  let maxK=firstAbove(8n*a*BigInt(L*L)+capCost,evac4)-1-j0;
  while(maxK>=0 && evac4(maxK+j0)>(five(r1+maxK+1)-five(r1))/2n-essential[L]+capCost) maxK--;
  if(maxK<0 || r1+maxK+1<=coveredThrough) return {i,B};
  if(maxK+1>=tri(L+2)) return checkCapCells(L,maxK,j0,capCost,Z,coveredThrough,endBound)?{i,B}:miss("large group size",{maxK});
  if (essential[L]>a*BigInt(maxK+1)) return {i,B};
  const y=firstAbove(a*BigInt(maxK+1),clearing4)-1;
  const points=new Set([r0,r1]);
  for (const offset of [-y,0,maxK+1]) {
    for(let h=level(Math.max(0,r0+offset));tetra(h)<=r1+offset;h++) {
      const r=tetra(h)-offset;
      if(r>=r0 && r<=r1) points.add(r);
    }
  }
  let twicePrep=null;
  for(const r of points) {
    if(r<=y) return miss("parking height",{y});
    // Before landing: 3F(r-y)>F(r+k+1)+4B.
    // After landing: F(r-y)>F(r+k+1)-F(r)+2B.
    const room=min((3n*five(r-y)-five(r+maxK+1))/2n,
      five(r-y)-five(r+maxK+1)+five(r));
    twicePrep=twicePrep===null?room:min(twicePrep,room);
  }
  const fallback=()=>checkCapCells(L,maxK,j0,capCost,Z,coveredThrough,endBound)?{i,B}:miss("capped case",{maxK,Z});
  if(twicePrep<=0n) return fallback();
  const t=last(0,L-1,h=>2n*prep(tetra(h))<twicePrep);
  if(!t) return fallback();
  const lowK=Math.max(0,Number(essential[L]/a)-1);
  const fk=four(tri(L)), g=essential[t];
  const e=evac4(lowK+tri(L));
  const slope=evac4(lowK+tri(L)+1)-e;
  if(g*slope < a*(g+fk)) return fallback();
  if(g*e <= a*BigInt(lowK+1)*(g+fk)+g*fk) return fallback();
  return {i,B};
}

const endpoints=[0,1,2,3,4,6,8,10,12,16,20,24,32,40,48,64,80,96,112,128,
  160,192,224,256,288,320];
const intervals=endpoints.slice(1).map((end,i)=>[endpoints[i],end]);
// Each endpoint uses units a/8. A witness consists of C, K and J.
const Cs=[4,5,6,8,10,12,14,16,20,24,28,32,36,40,48,56,64,72,81,96,112,128,144,160,192,224,256];
const Ks=[16,24,32,48,64,96,128,192,256,384,512,768,1024,1536,2048,3072,4096,6144,8192,12288,15000];
const extraCs=Array.from({length:95},(_,i)=>i+2);
const extraKs=[];
for(let k=10;k<=15000;k+=Math.max(2,2*Math.floor(k/18))) extraKs.push(k);
const previous=new Map();
function terminal(L, initial) {
  const a=pow(L), r0=tetra(L)+1, W=five(tetra(L+1));
  const {i,B}=initial;
  const preY=Number((five(r0)-4n*B-1n)/(3n*a));
  if(preY<1) return false;
  const common = 18n + W/essential[i] + W/clearing4(preY);
  const budgets=new Map();
  const farByOffset=new Map();
  const errorAtBreak=new Map();
  function optimizedError(q,K) {
    const stop=q-K;
    const direct=gather.nearFive(q)-five(Math.max(0,stop))+1n;
    if(stop<0) return direct;
    if(!errorAtBreak.has(K)) errorAtBreak.set(K,[]);
    const list=errorAtBreak.get(K), last=level(stop);
    while(list.length<=last) {
      const h=list.length;
      const here=gather.nearFive(K+tetra(h))-fiveAt(h)+1n;
      list.push(h===0?here:max(list[h-1],here));
    }
    return max(direct,list[last]);
  }
  function limits(C,K,upperOffset,lo) {
    const farKey=C+"/"+upperOffset;
    let far=farByOffset.get(farKey);
    if(far===undefined) {
      const split=Number(ceil(4n*(BigInt(C)*a-B),a))-upperOffset;
      const first=Number(ceil(2n*(BigInt(C)*a-B),a));
      far=ceil((a/2n+1n)*tails[first],scale);
      if(split>=1) far=min(far,ceil((a/4n+1n)*tails[split],scale));
      farByOffset.set(farKey,far);
    }
    const remaining=max(0n,BigInt(C)*a-lo);
    const key=Number(remaining/(a/8n))*16384+K;
    const saved=budgets.get(key);
    if(saved) return {count:saved.count+far,E:saved.E};
    const twoPiles=evac5(Math.floor((K+1)/2))+evac5(Math.ceil((K+1)/2));
    const count=common+remaining/twoPiles;
    const threshold=remaining+1n;
    const b=last(0,L+4,h=>fiveAt(h)<=threshold);
    const q=tetra(b)+Number((threshold-fiveAt(b))/pow(b))+K;
    const w=level(q);
    const raw=n=>five(n)-five(Math.max(0,n-K))+excess(n)+1n;
    let E=raw(Math.max(0,tetra(Math.max(0,w-1))-1));
    for(let levelIndex=Math.max(1,w-1);levelIndex<=w;levelIndex++){
      const hi=Math.min(q,tetra(levelIndex+1)-1);
      E=max(E,raw(hi)-BigInt(levelIndex)*pow(levelIndex-1));
    }
    if(L<81) E=min(E,optimizedError(q,K));
    const pair={count,E};
    budgets.set(key,pair);
    return {count:count+far,E};
  }
  function choose(C,K,lo,hi,lowerOffset,upperOffset) {
    const {count,E}=limits(C,K,upperOffset,lo);
    // Outside the single gap for the largest reused disk, all remaining
    // small moves cost at most A(y)/2 - d + E. Each completed marker
    // interval uses at least three, by the ordered-parking lemma.
    function useAllMarkers(y) {
      const allowance=BigInt(y+Math.min(y,upperOffset))*a/4n+E;
      if(lo>allowance) return true;
      for(let t=1;t<=8;t++) {
        const stack=four(t),worst=stack<=3n?min(hi,allowance):lo;
        const gain=BigInt(t+Math.min(t,lowerOffset))*a/2n;
        if(3n*gain >= 3n*count*stack + stack*allowance + (3n-stack)*worst) return true;
      }
      return false;
    }
    if(lo<=E && count+E>a && !useAllMarkers(0)) return 0;
    for(let j=1;j<=Math.min(240,tri(L));j++) {
      const half=BigInt(j+Math.min(j,lowerOffset))*a/4n, cost=count*four(j);
      if(max(half,lo-E)<E+cost && !useAllMarkers(j)) return 0;
      if(half>=max(hi,E)+cost) return j;
    }
    return 0;
  }
  function band(lowOffset,highOffset,l,h) {
      const lo=BigInt(l)*a/8n;
      const maxDeficit=BigInt(40+Math.min(40,highOffset))*a/2n;
      if(lo>=maxDeficit) return true;
      const hi=min(maxDeficit,BigInt(h)*a/8n);
      // The same post-landing tail estimate may count every marker directly.
      // Here both the cost and the gain use the actual offset band.
      if(L<=81 && lo>B) {
        const first=Number(ceil(2n*(lo-B),a));
        const split=Number(ceil(4n*(lo-B),a))-highOffset;
        let post=ceil((a/2n+1n)*tails[first],scale);
        if(split>=1) post=min(post,ceil((a/4n+1n)*tails[split],scale));
        const count=common+post;
        const enough=j=>BigInt(j+Math.min(j,lowOffset))*a/2n>=hi+count*four(j);
        if(enough(Math.min(lowOffset,tri(L)))) return true;
        for(let b=1;b<=L;b++) if(enough(tri(b))) return true;
      }
      const key=[lowOffset,highOffset,l,h].join("/"),old=previous.get(key);
      if(old && choose(old.C,old.K,lo,hi,lowOffset,highOffset)) return true;
      function findWitness(choicesC,choicesK) {
        for(const C of choicesC) for(const K of choicesK) {
          const J=choose(C,K,lo,hi,lowOffset,highOffset);
          if(J){previous.set(key,{C,K,J});return true;}
        }
        return false;
      }
      if(findWitness(Cs,Ks)) return true;
      if(h-l>1) {
        const mid=Math.floor((l+h)/2);
        return band(lowOffset,highOffset,l,mid) && band(lowOffset,highOffset,mid,h);
      }
      if(highOffset<240 && highOffset>lowOffset) {
        const mid=Math.floor((lowOffset+highOffset)/2);
        return band(lowOffset,mid,l,h) && band(mid+1,highOffset,l,h);
      }
      if(findWitness(extraCs,extraKs)) return true;
      if(start===end) console.log({L,lowOffset,highOffset,uncoveredDeficitEighths:[l,h]});
      return false;
  }
  const bounds=[1,3,7,15,31,63,127,239,1000000000];
  for(let g=0;g<bounds.length;g++){
    const lowOffset=g===0?1:bounds[g-1]+1;
    for(const [l,h] of intervals) if(!band(lowOffset,bounds[g],l,h)) return false;
  }
  return true;
}

const start=Number(process.argv[2]??52), end=Number(process.argv[3]??4095);
assert(Number.isInteger(start)&&start>=40&&Number.isInteger(end)&&end>=start&&end<=4095);
checkGatheringSplits(140);
for (let q=0;q<=20000;q++) checkGathering(q);
for (let w=1;w<=end;w++) {
  for (const offset of [0,1,tri(w)-1,tri(w),tri(w+1)-1]) checkGathering(tetra(w)+offset);
}
let lastMiss=start-1, misses={large:0,terminal:0};
for(let L=1;L<=end;L++){
  extendEssential(L);
  if(L<start) continue;
  const cert=largeDeficit(L);
  const status=!cert?"large":terminal(L,cert)?null:"terminal";
  if(status){misses[status]++;lastMiss=L;}
}
console.log({start,end,misses,certifiedFrom:lastMiss+1});
function sampledEssential(size,L) {
  let lower=essential[L];
  for(const sample of essentialSamples[L]) {
    if(sample.t<=size) lower=max(lower,sample.g);
  }
  return lower;
}
// For v >= 12 a putative first counterexample satisfies v-2 <= L <= v.
// At smaller v the search bound below already includes all n.
function upperSize(c) {
  for(let v=12;v<75;v++) assert.ok(evac4(v*v-1)>fiveAt(v+1));
  const floor=tetra(Math.max(c,12)),upper=tetra(Math.max(c+2,12));
  // After the bottom disk's departure all r-1 smaller disks move. A
  // certified essential bound at t therefore applies from r=t+1 onwards.
  const bands=[];
  for(let i=0;i<c;i++) {
    const samples=i===0?[{t:0,g:0n}]:essentialSamples[i];
    for(let b=0;b<samples.length;b++) {
      const {t,g}=samples[b];
      const high=b+1<samples.length?samples[b+1].t:tetra(i+1);
      bands.push({i,low:t+1,high,g});
    }
  }
  for(let n=upper;n>floor;n--) {
    for(const {i,low,high,g} of bands) {
      // On the band F(r) has slope 2^i. Before clamping, n-U_i is
      // a minimizer of F(r)+F4(n-r) for its linear extension.
      const r=Math.min(high,Math.max(low,n-tri(i)));
      if(five(r)+four(n-r)+2n*g+1n<five(n)) {
        if(n<upper) {
          // Independently check every r at the first excluded size. When
          // the following slope test holds this also checks the whole tail.
          const next=n+1;
          for(let size=1;size<=tetra(c);size++) {
            const levelIndex=level(size-1);
            const lower=sampledEssential(size-1,levelIndex);
            const bound=five(size)+four(next-size)+2n*lower+1n;
            assert.ok(bound>=five(next));
          }
          if(c>=50 && c<=52) assert.ok(four(next+1-tetra(c))-four(next-tetra(c))>=five(upper)-five(upper-1));
        }
        return n;
      }
    }
  }
  return floor;
}
// With levels 52 and above excluded, check the portions of levels 50 and
// 51 above the proposed cutoff. The sampled bounds suffice below level 50.
function cutoffBelowLevel52() {
  const cutoff=23652;
  for(const [L,limit] of [[50,cutoff],[51,23658]]) {
    const large=largeDeficit(L,limit);
    assert.ok(large && terminal(L,large), `uncovered level-${L} path above cutoff`);
  }
  assert.ok(upperSize(50)<=cutoff, "uncovered size below level 50");

  // Keep the higher levels and the terminal check independent of the
  // four-peg certificate. Rebuild only the table for the level-51 endpoint.
  // See fs-through-35/continue_sat_cap3_verified.md for the ten-disk cap.
  function certifiedLowerBound(size) {
    const disks = BigInt(size);
    return max(disks, max(2n * disks - 10n, 4n * disks - 50n));
  }
  essential.length=1;
  essentialSamples.length=1;
  for(let L=1;L<=51;L++) extendEssential(L,certifiedLowerBound);
  assert.equal(essential[51],197496477604380673n);

  // From the first move of the smallest bottom onward all r small disks
  // move. Delete 20, including every small disk on one final peg. This
  // leaves three pegs free for a final transfer of t new largest disks.
  const removed=20,cache=new Map();
  function essentialAtEndpointSize(size) {
    if(!cache.has(size)) cache.set(size,essentialAtSize(size,pow(level(size))/1024n));
    return cache.get(size);
  }
  function sparseEndBound(r,k) {
    assert.ok(r>=removed);
    const t=Math.min(46,k), size=r-removed+t;
    // The deleted disks supply 20 moves. Subtract the appended 2^t-1
    // and the first bottom move, which the main inequality counts separately.
    return essentialAtEndpointSize(size)+BigInt(removed)-pow(t);
  }
  assert.ok(largeDeficit(51,cutoff,sparseEndBound), "uncovered sparse ending at level 51");

  // At the cut all k larger disks are still on the source. Keep t of them.
  // Erase loops in their four-peg projection, retaining the original move
  // times. The small disks can replay every move above the stationary disks.
  // The t disks end off the source, so all moved in at most 4^t - 1 steps.
  // Append one largest disk move between the final empty pegs. Subtract
  // the bottom's first move as well, since checkCapCells counts it separately.
  function loopErasedEndBound(r,k) {
    if(k===0) return 0n;
    const t=Math.min(23,k-1); // r+t+1 <= r+k, strictly below the first failure
    return essentialAtEndpointSize(r+t+1)-pow(2*t)-1n;
  }
  assert.ok(largeDeficit(51,cutoff,loopErasedEndBound), "uncovered ending at level 51");
  return {cutoff,sparseCutoff:cutoff};
}
if(lastMiss<end && lastMiss+1<=81){
  const {cutoff,sparseCutoff}=lastMiss+1===52?cutoffBelowLevel52():{cutoff:upperSize(lastMiss+1)};
  const bounds=end===4095?{largestPossibleFirstSize:cutoff}:{sizeBoundIfAllHigherLevelsExcluded:cutoff};
  if(sparseCutoff!==undefined) bounds.atMost20SmallDisksOnOneDestination=sparseCutoff;
  console.log(bounds);
}
if (lastMiss>=start) process.exitCode=1;
