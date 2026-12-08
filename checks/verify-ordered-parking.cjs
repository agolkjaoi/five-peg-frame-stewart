"use strict";
const assert=require("node:assert/strict");

// Independent small graphs for the conditional bound. A=0 is the source,
// P=1 the terminal with the smallest bottom, X=4 the other empty rod.
const five=[0,1,3,5,7,11,15,19,23];
const four=[0,1,3,5,9,13,17,25,33,41];
function check(r,k) {
  const n=r+k, powers=Array.from({length:n},(_,i)=>5**i), size=5**n;
  const goals=[],outside=new Uint8Array(size),allowed=new Uint8Array(size);
  const top=new Uint8Array(5),board=new Uint8Array(n);
  function decode(state) {
    top.fill(n);
    for(let d=0;d<n;d++,state=Math.floor(state/5)) {
      const p=state%5;
      board[d]=p;
      if(top[p]===n) top[p]=d;
    }
  }
  for(let state=0;state<size;state++) {
    decode(state);
    let high=0;
    for(let d=r;d<n;d++) high|=1<<board[d];
    if(high&2) continue;
    allowed[state]=1;
    for(let d=0;d<r;d++) outside[state]+=Number(board[d]!==1);
    if(board[r-1]===1 && high===12 && top[0]===n && top[4]===n) goals.push(state);
  }
  function bfs(seeds,backwards) {
    const distance=new Int16Array(size).fill(-1), queue=new Int32Array(size);
    let used=0;
    for(const state of seeds) {distance[state]=0;queue[used++]=state;}
    for(let i=0;i<used;i++) {
      const state=queue[i];
      decode(state);
      for(let a=0;a<5;a++) for(let b=0;b<5;b++) {
        const d=top[a];
        if(d>=top[b] || (d===r-1 && (backwards?b:a)===1)) continue;
        const dest=state+(b-a)*powers[d];
        if(allowed[dest] && distance[dest]===-1) {
          distance[dest]=distance[state]+1;
          queue[used++]=dest;
        }
      }
    }
    return distance;
  }
  const forward=bfs([0],false),back=bfs(goals,true);
  let distance=Infinity,positions=0,allPositions=0;
  const e=q=>(five[q+1]-1)/2;
  const ordinary=five[r]+(four[k+1]-1)/2,extra=(four[k+2]-1)/2;
  for(let s=0;s<size;s++) if(forward[s]>=0 && back[s]>=0) {
    const p=outside[s],moves=forward[s]+back[s];
    const landed=Math.floor(s/powers[r-1])%5===1;
    const cut=!landed ? five[r-p]+e(r-p)+extra
      : p ? e(r-1)+e(r-1-p)+p-1+extra : ordinary;
    assert.ok(moves>=Math.min(ordinary,cut));
    allPositions++;
    if(p<=2) {distance=Math.min(distance,moves);positions++;}
  }
  const bound=Math.min(five[r]+(four[k+1]-1)/2,five[r-1]+(four[k+2]-1)/2);
  assert.ok(Number.isFinite(distance) && distance>=bound);
  return {positions,allPositions,tight:distance===bound};
}
let cases=0,tight=0,positions=0,allPositions=0;
for(let r=1;r<=6;r++) for(let k=2;r+k<=8;k++) {
  const data=check(r,k);
  cases++;tight+=Number(data.tight);positions+=data.positions;allPositions+=data.allPositions;
}
console.log({cases,positions,tight,allPositions});
