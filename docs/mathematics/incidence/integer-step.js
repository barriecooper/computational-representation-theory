// node integer-step.js [n uNumerator uDenominator stride]
// Units T=r=1. A is inferred from u. Stride 2 restricts the comparison
// to paired lists. Stride 1 tests a lower bound for every signed list.
'use strict';
const {check,Q,add,mul,div,sub,abs,sq,eq,le,gates} = require('./bounded-step');
const lt = (x,y) => !le(y,x);
const show = x => Q(x).join('/');
const intercept = u => sub(div(mul(2,sq(u)),sq(sub(2,u))),1);

function stationary(n,k,A,bits) {
  const m = n-k;
  function test(v) {
    const q = div(mul(v,m),mul(2,k));
    const d = sub(add(mul(q,sq(v)),mul(4,v)),4);
    if (le(d,0)) return {sign:1};
    const s = div(mul(A,add(1,q)),d);
    const z = div(mul(A,sq(sub(2,v))),d);
    const energy = mul(add(mul(k,sq(q)),m),sq(z));
    return {v,s,z,q,sign:eq(energy,n) ? 0 : lt(n,energy) ? 1 : -1};
  }
  let lo = test(0), hi = test(2), left = Q(0);
  for (let i=0; i<bits; ++i) {
    const mid = test(div(add(left,hi.v),2));
    if (!mid.sign) return [mid,mid];
    if (mid.sign > 0) {
      left = div(add(left,hi.v),2);
      lo = mid;
    } else hi = mid;
  }
  check(lo.s && lt(hi.v,2),'increase bits to isolate root');
  return [lo,hi]; // v and q increase, s and z decrease
}

function design(n,u,stride=1,L=4,S=2,bits=48,tau=div(17,10)) {
  const A = intercept(u);
  check(Number.isSafeInteger(n) && n>0 && n%2===0 && [1,2].includes(stride)
    && lt(0,A) && lt(0,u) && lt(u,1) && le(0,S) && le(0,L),'outside family');
  const target = div(mul(n,u),add(2,u));
  const k = Number(target[0]/(target[1]*BigInt(stride)))*stride;
  const frac = div(add(A,1),sq(u));
  check(le(mul(2,frac,u),L),'fractional linear cap');
  if (le(S,frac)) return {scope:'all',rule:'zero',risk:[S,S]};
  if (eq(k,target) && k%2===0)
    return {scope:'all',k,v:[u,u],risk:[frac,frac],rule:'contrast'};
  check(k>0 && k+stride<n && !eq(k,target),'no adjacent interior split');
  function branch(j,lowerCount) {
    const [a,b] = stationary(n,j,A,bits);
    // Bound P(tau) = s(tau-v)^2-z and X = q z from below or above.
    const xMin = mul(a.q,b.z);
    check(le(b.v,tau) && le(tau,2) && le(A,b.z) &&
      le(mul(2,a.s,b.v),L) && (lowerCount ? le(1,a.q) : le(b.q,1)) &&
      le(mul(a.s,sq(sub(tau,a.v))),mul(2,b.z)) &&
      le(a.z,add(xMin,mul(b.s,sq(sub(tau,b.v))))),'envelope or cap unresolved');
    return {k:j,v:[a.v,b.v],risk:[b.s,a.s]};
  }
  const x = branch(k,true), y = branch(k+stride,false);
  const best = le(x.risk[1],y.risk[0]) ? x : le(y.risk[1],x.risk[0]) ? y : null;
  const scope = stride===1 ? 'all' : 'paired';
  if (le(S,x.risk[0]) && le(S,y.risk[0])) return {scope,rule:'zero',risk:[S,S]};
  check(best && le(best.risk[1],S),'tie or clipping unresolved');
  const result = {...best,scope,rule:'contrast',branches:[x,y]};
  if (best.k%2) return {...result,scope:'relaxation only (b fixed at zero)'};
  return result;
}

function report(d) {
  console.log(d.scope,d.rule,'risk',d.risk.map(show));
  for (const x of d.branches || (d.v ? [d] : []))
    console.log(x.k===d.k?'buy':'compare','k',x.k,'v',x.v.map(show),'risk',x.risk.map(show));
}
function controls() {
  const u = div(9,10), A = intercept(u), c = div(3309,2000);
  for (let k=0;k<=6;k++) {
    const m = 6-k;
    const P = y => add(A,mul(c,sq(y)));
    const l = div(add(mul(-2,k,P(2)),mul(-1,m,u,P(u))),add(4*k,mul(m,sq(u))));
    const raw = Array.from({length:6},(_,i) => gates(3,i<k?2:u,1,[A,l,c,0]));
    const E = add(...raw.map(x => sq(sub(x,9))));
    check(le(abs(l),4) && le(E,6),'old collision');
    console.log('old',k,show(l),show(E));
  }
  const v = div(91,100), D = mul(2,v,sub(2,v));
  const gap = sub(mul(c,D),mul(A,sub(2,v)));
  check(lt(0,gap) && lt(mul(6,add(div(sq(v),2),1)),sq(gap)),'strict gain');
  const six = design(6,u);
  check(six.k===2 && lt(div(16544613,10000000),six.risk[0]) &&
    lt(six.risk[1],div(16544614,10000000)),'global six');
  report(six);
  const exact = design(58,u);
  check(exact.k===18 && eq(exact.risk[1],div(200,121)),'divisible');
  report(exact);
  const far = design(10,div(83,100),2);
  check(far.k===4 && lt(div(830,283),3),'nearest even fails');
  report(far);
  const odd = design(8,div(897,1000));
  check(odd.k===3 && lt(div(8*897,2897),div(5,2)) &&
    odd.scope.startsWith('relaxation'),'nearest integer fails with B=0');
  report(odd);
  report(design(6,u,1,4,div(1654,1000)));
  // L=0 excludes both stationary adversaries. With A=0 as well,
  // all six endpoint readings yield 1/4, hidden by c=1/4.
  let refused = false;
  try { design(6,u,1,0); } catch (e) { refused = e.message==='fractional linear cap'; }
  check(refused && eq(mul(6,sq(gates(0,2,1,[0,0,div(1,4),0]))),6),'cap switch');
  // Zero noise with free affine slots: three pairs give second difference.
  for (const i of [0,1,2,3]) {
    const path = [0,1,2,3].map(j => Number(i===j));
    const avg = y => div(sub(gates(0,y,1,path),gates(0,y,-1,path)),2);
    check(eq(div(add(avg(0),mul(-2,avg(1)),avg(2)),2),Number(i===2)),'noiseless');
  }
  console.log('cap switch and noiseless checks passed');
}
if (require.main===module) {
  const [n,a,b,stride] = process.argv.slice(2);
  if (n) report(design(Number(n),Q(a,BigInt(b)),Number(stride || 1)));
  else controls();
}
module.exports = {design};
