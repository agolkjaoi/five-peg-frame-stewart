"use strict";

// Infimal convolution of discrete convex costs: merge their marginal costs.
// For a recursive left cost, null means that its next marginal involves the
// current answer plus a positive increment and cannot be the next choice.
function mergeMarginals(left,right) {
  const costs=[0n];
  let small=0, large=0;
  return n=>{
    while(costs.length<=n) {
      const high=right(large+1), low=left(small+1,costs);
      if(low!==null && low<=high) {costs.push(costs.at(-1)+low);small++;}
      else {costs.push(costs.at(-1)+high);large++;}
    }
    return costs[n];
  };
}

// Gather a layout on at most three rods. The "near" version assumes at most
// two occupied rods other than the target, as happens at a large-disk move.
function gatheringCosts(four,five) {
  const step=(f,n)=>f(n)-f(n-1);
  const pow=i=>1n<<BigInt(i);
  const genericFour=mergeMarginals(
    (i,row)=>i<row.length?row[i]-row[i-1]+2n*step(four,i):null,
    i=>i===1?1n:3n*pow(i-2)
  );
  const nearFour=mergeMarginals(i=>step(genericFour,i)+step(four,i),i=>pow(i-1));
  const genericFive=mergeMarginals(
    (i,row)=>i<row.length?row[i]-row[i-1]+step(five,i):null,
    i=>step(genericFour,i)
  );
  const nearFive=mergeMarginals(i=>step(genericFive,i)+step(five,i),i=>step(nearFour,i));
  return {genericFour,nearFour,genericFive,nearFive};
}
module.exports={gatheringCosts};
