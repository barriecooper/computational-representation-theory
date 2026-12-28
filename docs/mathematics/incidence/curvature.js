// node curvature.js [cap in trillionths]. All decisions use exact fractions.
'use strict';
const {check,add,mul,div,sub,abs,sq,eq,le,gates} = require('./bounded-step');
const {design} = require('./integer-step');
const u = div(897,1000), A = sub(mul(2,sq(div(897,1103))),1);
const lt = (a,b) => !le(b,a);
const micro = x => div(x,1000000);
const cap = x => div(x,10**12);
const tau = div(17,10);
const lo = micro(-3058000), hi = micro(-3053000);
const odd = design(8,u,1,4,2,70);
const pair = design(8,u,2,4,2,70);
function site(l,t) {
  const v = div(l,mul(-2,t));
  const P = y => add(A,mul(l,y),mul(t,sq(y)));
  return {v,X:P(2),Z:mul(-1,P(v)),T:P(tau)};
}
// Monotone endpoints in l and effective quadratic coefficient t.
function box() {
  const a = site(lo,micro(1655250)), b = site(hi,micro(1656812));
  check(le(micro(827000),a.X) && le(b.X,micro(844000)) &&
    le(micro(1083000),b.Z) && le(a.Z,micro(1091000)) &&
    le(micro(921000),b.v) && le(a.v,micro(924000)) &&
    le(micro(-93000),a.T) && le(b.T,0),'envelope box');
  check(lt(mul(5,a.Z,sq(a.v)),mul(12,a.X)) && lt(mul(3,b.X),mul(5,b.Z)) &&
    lt(mul(4,a.Z,sq(a.v)),add(mul(4,sub(mul(2,a.X),b.X)),mul(b.Z,sq(b.v)))),
    'target, intercept and curvature gains');
  const slope = ({X,Z,v}) => sub(mul(12,X),mul(10,Z,v));
  check(lt(slope(site(lo,micro(1656812))),0) &&
    lt(0,slope(site(hi,micro(1655250)))),'interior minimum');
  const r = s => div(mul(4,s.X),mul(s.Z,sq(s.v)));
  check(lt(3,r(a)) && lt(r(b),4),'pattern comparison');
  check(lt(mul(4,add(sq(b.X),sq(a.Z))),8),'four high');
}
// Raw marked readings and displacements, including the compensator.
function raw(y,t,[a,l,c,b]) {
  const pulse = mul(t,add(c,mul(t,b)));
  for (const d of [mul(t,a),mul(t,l),pulse,mul(-1,pulse)])
    check(le(abs(d),4),'displacement');
  return sub(gates(3,y,t,[a,l,c,b]),9);
}
function replay(d,signs) {
  const {k,risk} = d, v = d.v[0], m = 8-k;
  const q = div(mul(m,v),2*k), D = mul(m,v,sub(2,v));
  const w = signs.map((t,i) => div(mul(t,i<k?q:-1),D));
  const response = path => add(...w.map((x,i) =>
    mul(x,raw(i<k?2:v,signs[i],path))));
  const [a,l,c,b] = [0,1,2,3].map(j => response([0,1,2,3].map(i => Number(i===j))));
  check(eq(a,div(-1,mul(2,v))) && eq(l,0) && eq(c,1),'raw gains');
  const noise = mul(8,add(...w.map(sq)));
  const margin = sub(add(risk[1],cap(1)),mul(A,abs(a)));
  check(lt(0,margin) && le(noise,sq(margin)),'row price');
  const path = [A,mul(-2,risk[0],v),risk[0],0];
  const energy = add(...signs.map((t,i) => sq(raw(i<k?2:v,t,path))));
  check(lt(abs(sub(energy,8)),cap(1)),'saturation');
  console.log('high',k,'signs',signs.join(','),'risk x 10^12 floor',
    risk.map(([n,d]) => String(n*10n**12n/d)));
  return abs(b);
}
function energy(l,c,B,p=2,w=4) {
  const a = site(l,sub(c,B)), b = site(l,add(c,B));
  const E = add(mul(p,sq(a.X)),mul(3-p,sq(b.X)),mul(w,sq(a.Z)),mul(5-w,sq(b.Z)));
  const derivative = sub(mul(4,add(mul(p,a.X),mul(3-p,b.X))),
    mul(2,add(mul(w,a.Z,a.v),mul(5-w,b.Z,b.v))));
  return {E,derivative};
}
// Convexity bounds the minimum below by the tangent on the last bracket.
function test(B) {
  check(le(0,B) && le(B,1),'cap range');
  if (le(micro(742),B)) return 'paired optimal';
  let a = lo, b = hi;
  for (let i=0;i<42;i++) {
    const x = div(add(a,b),2);
    if (lt(energy(x,pair.risk[0],B).derivative,0)) a=x;
    else b=x;
  }
  const {E,derivative} = energy(a,pair.risk[0],B);
  if (lt(8,add(E,mul(derivative,sub(b,a))))) return 'strictly cheaper than pairs';
  if (le(energy(a,pair.risk[1],B).E,8)) return 'paired optimal';
  return 'inconclusive';
}
function controls() {
  box();
  check(pair.k===2 && odd.k===3,'counts');
  check(eq(replay(pair,[1,-1,1,-1,1,-1,1,-1]),0),'balance');
  check(lt(energy(div(-3055193654,1e9),div(1656068431,1e9),micro(742)).E,8),
    "retuned strict slack");
  const leak = replay(odd,[1,-1,1,1,-1,1,1,1]);
  check(lt(add(odd.risk[1],cap(1),mul(leak,micro(718))),pair.risk[0]),'small cap');
  check(design(6,div(9,10)).k===2,'free pairing');
  const l = micro(-3055600), c = micro(1656069);
  check(lt(8,energy(l,c,0).E),'zero perturbation must fail');
  let worst = 0;
  for (const p of [2,3]) for (let w=0;w<=5;w++) {
    const B = div(p===2 && w===5 ? -1 : 1,500);
    const {E} = energy(l,c,B,p,w);
    const rows = Array.from({length:8},(_,i) => {
      const t = (i<3 ? i<p : i-3<w) ? 1 : -1;
      const y = i<3 ? 2 : site(l,sub(c,mul(t,B))).v;
      const path = [A,l,c,mul(-1,B)];
      const x = raw(y,t,path);
      check(eq(add(x,raw(y,t,path.map(d => mul(-1,d)))),0),'opposite paths');
      return sq(x);
    });
    check(eq(E,add(...rows)),'joint raw energy');
    if (lt(worst,E)) worst=E;
  }
  const {X,Z} = site(l,c), four = mul(4,add(sq(X),sq(Z)));
  for (const [x,n] of [[worst,7998776413],[four,7518311562]])
    check(le(div(n,1e9),x) && lt(x,div(n+1,1e9)),'reviewer bounds');
  for (const n of [741905046,741905047]) {
    const result = test(cap(n));
    console.log(n,result);
    check(result===(n===741905046?'strictly cheaper than pairs':'paired optimal'),'transition');
  }
}
controls();
if (process.argv[2]) console.log(test(cap(BigInt(process.argv[2]))));
