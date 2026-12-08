// Replay the 103-move evacuation and check its 10..24 disk projections.
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");

function witness() {
  const costs=[[],[],[],[0],[0],[0]];
  for (let n=1;n<=25;n++) {
    costs[3][n]=2**n-1;
    for(let p=4;p<=5;p++)
      costs[p][n]=Math.min(...costs[p].slice(0,n).map((v,k)=>2*v+costs[p-1][n-k]));
  }
  const board=new Uint8Array(25), moves=[];
  function transfer(n,a,b,spares) {
    if(!n) return;
    if(n===1) {
      const d=board.indexOf(a), top=board.indexOf(b);
      assert.ok(d>=0 && (top<0 || d<top));
      board[d]=b;
      moves.push([d,a,b]);
      return;
    }
    const [park,...others]=spares,p=spares.length+2;
    const k=p===3?n-1:costs[p].findIndex((v,k)=>k<n && 2*v+costs[p-1][n-k]===costs[p][n]);
    transfer(k,a,park,[b,...others]);
    transfer(n-k,a,b,others);
    transfer(k,park,b,[a,...others]);
  }
  transfer(16,0,2,[4,3,1]);
  transfer(6,0,3,[4,1]);
  transfer(3,0,1,[4]);
  assert.equal(moves.length,103);
  assert.ok(board.every((p,d)=>p===(d<16?2:d<22?3:1)));
  return moves;
}

function projection(moves,kept) {
  const board=new Uint8Array(kept.length), states=new Set([0n]);
  for(const [disk,from,to] of moves) {
    const j=kept.indexOf(disk);
    if(j<0) continue;
    assert.equal(board[j],from);
    board[j]=to;
    let code=0n, next=1;
    const names=[0,-1,-1,-1,-1];
    for(let i=kept.length-1;i>=0;i--) {
      if(names[board[i]]<0) names[board[i]]=next++;
      code=5n*code+BigInt(names[board[i]]);
    }
    states.add(code);
  }
  return states;
}
function checkCheckpoint(file,states,n,budget) {
  const bytes=fs.readFileSync(file);
  assert.equal(bytes.readUInt32LE(0),0x31473548);
  assert.equal(bytes.readUInt32LE(4),n);
  assert.equal(bytes.readUInt32LE(8),budget);
  assert.equal(bytes.length,16+8*bytes.readUInt32LE(12));
  for(let off=16;off<bytes.length && states.size;off+=8) states.delete(bytes.readBigUInt64LE(off));
  assert.equal(states.size,0,'missing projected witness in '+file);
}
const moves=witness(), freq=Array(25).fill(0);
for(const [disk] of moves) freq[disk]++;
let kept=Array.from({length:25},(_,i)=>i), budget=102, length=moves.length;
const order=kept.slice(0,-3).sort((a,b)=>freq[b]-freq[a] || a-b);
const stages=[];
for(const disk of order) {
  const m=kept.length;
  budget-=m>=23?6:m>=20?5:4;
  kept=kept.filter(i=>i!==disk);
  length-=freq[disk];
  const n=kept.length;
  assert.ok(length<=budget);
  const states=projection(moves,kept);
  stages.push({n,length,budget});
  if(n===24 && process.argv[2]==="--control") {
    const header=Buffer.alloc(16), body=Buffer.alloc(states.size*8);
    [0x31473548,24,97,states.size].forEach((v,i)=>header.writeUInt32LE(v,i*4));
    let i=0;
    for(const code of states) body.writeBigUInt64LE(code,8*i++);
    fs.writeFileSync(process.argv[3],Buffer.concat([header,body]),{flag:"wx"});
  } else if(process.argv[2]==="--check" && n>=Number(process.argv[4]??11) && n<=Number(process.argv[5]??24)) {
    checkCheckpoint(path.join(process.argv[3],"corridor-"+n+"-"+budget+".bin"),states,n,budget);
  }
  if(n===10) break;
}
console.log("103 legal moves; reduced lengths on 24..10 disks:",stages.map(s=>s.length).join(", "));
