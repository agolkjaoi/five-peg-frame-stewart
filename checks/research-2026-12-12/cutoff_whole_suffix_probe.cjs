const fs = require('node:fs');
const { createRequire } = require('node:module');
const path = require('node:path');
const sourcePath=path.resolve(process.argv[2] || 'five-peg-frame-stewart/checks/verify-five-peg-cutoff.cjs');
const source=fs.readFileSync(sourcePath,'utf8').split('const start=Number(process.argv[2]??52)')[0];
const get=new Function('require',source+'\nfor(let L=1;L<=52;L++) extendEssential(L); return {essentialAtSize,essentialContradiction,five,evac4,evac5,pow,level,essential};');
const f=get(createRequire(sourcePath));
for(const [r,k] of [[23450,207],[23446,206]]) {
 const n=r+k+1,unit=f.pow(f.level(n))/1024n;
 const g=f.essentialAtSize(n,unit);
 const gammaSmall=f.essentialAtSize(r-1,unit);
 const budget=f.evac5(n-1),prefix=f.evac5(r-1);
 for(const h of [49,50]) {
  const suffix=g+f.pow(h-1)-2n;
  console.log({r,k,n,h,gammaWhole:String(g),gammaSmall:String(gammaSmall),prefix:String(prefix),budget:String(budget),bound:String(prefix+suffix),surplus:String(prefix+suffix-budget)});
 }
}
