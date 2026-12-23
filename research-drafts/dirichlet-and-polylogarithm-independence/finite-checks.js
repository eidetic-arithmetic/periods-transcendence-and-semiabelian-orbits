// Finite algebraic examples only; no transcendence, motivic comparison, or infinite family is tested.
function finiteChecks() {
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const rank=a=>{
    a=a.map(row=>row.map(BigInt));let r=0;
    if(!a.length)return 0;
    for(let c=0;c<a[0].length&&r<a.length;c++){
      let i=r;while(i<a.length&&!a[i][c])i++;
      if(i===a.length)continue;
      [a[r],a[i]]=[a[i],a[r]];
      for(let j=r+1;j<a.length;j++)if(a[j][c]){
        let q=a[j][c],p=a[r][c];
        for(let k=c;k<a[j].length;k++)a[j][k]=p*a[j][k]-q*a[r][k];
      }
      r++;
    }return r;
  };
  const duplicate=Array.from({length:2},(_,i)=>{let k=i+1;return [1,(-1)**k,k%2===0?2:0]});
  assert(duplicate.every(row=>row[0]+row[1]===row[2]),"duplication");
  assert(rank(duplicate)===2,"duplication rank");
  const ms=[1,2,4,5,7],tri=ms.map(k=>ms.map(m=>k%m===0?m:0));
  assert(rank(tri)===ms.length,"positive-power rank");
  const primes=[2,3,5,7,11,13,17,19,23,29,31];
  const odd=primes.slice(1);
  const ord=(n,p)=>{let v=0;while(n%p===0){v++;n/=p}return v};
  const wedge=p=>{
    const x=primes.map(q=>Number(q===p)*(-1));
    const y=primes.map(q=>ord(p-1,q)-Number(q===p));
    const w=[];for(let i=0;i<x.length;i++)for(let j=i+1;j<x.length;j++)w.push(x[i]*y[j]-x[j]*y[i]);return w;
  };
  const wedges=odd.map(wedge);
  assert(rank(wedges)===odd.length,"odd reciprocals wedge rank");
  const halfWedge=wedge(2);assert(halfWedge.every(x=>x===0),"half wedge");
  const p31=primes.filter(q=>q===31||ord(30,q)>0);
  assert(p31.join(",")==="2,3,5,31","p=31 ramification");
  assert(p31.reduce((a,b)=>a*b,1)===930,"p=31 product");
  const vp=primes.map(q=>[q,-Number(q===31),ord(30,q)-Number(q===31)]);
  assert(vp.find(x=>x[0]===31).join(",")==="31,-1,-1","p=31 valuation");
  for(const q of [2,3,5])assert(vp.find(x=>x[0]===q).join(",")===`${q},0,1`,"divisor valuation");
  return [
    "duplication matrix rank = 2; columns 1 + 2 = 3",
    "positive-power matrix rank = 5 for exponents 1,2,4,5,7",
    "reciprocal-prime wedge rank = 10/10 through 31",
    "half wedge = 0",
    "p=31 ramification support = 2,3,5,31; product = 930"
  ];
}
console.log(finiteChecks().join("\n"));
