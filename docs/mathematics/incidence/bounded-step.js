// Run with node bounded-step.js. Units are r = delta / sqrt(n), T = 1.
// Raw joint noise squared in these units is n. All operations are rational.
'use strict';
function check(ok, msg) {
  if (!ok) throw new Error(msg);
}
function gcd(a, b) {
  return b === 0n ? (a < 0n ? -a : a) : gcd(b, a % b);
}
function Q(x, d = 1n) {
  if (Array.isArray(x)) return x;
  let n = BigInt(x);
  check(d !== 0n, 'zero divisor');
  const g = gcd(n, d) * (d < 0n ? -1n : 1n);
  return [n / g, d / g];
}
function add(...xs) {
  return xs.map(x => Q(x)).reduce(([a,b], [c,d]) => Q(a*d+b*c,b*d));
}
function mul(...xs) {
  return xs.map(x => Q(x)).reduce(([a,b], [c,d]) => Q(a*c,b*d));
}
function div(x, y) {
  const [n,d] = Q(y);
  return mul(x,Q(d,n));
}
const sub = (x,y) => add(x,mul(-1,y));
const abs = x => Q(x)[0] < 0n ? mul(-1,x) : Q(x);
const sq = x => mul(x,x);
const eq = (x,y) => sub(x,y)[0] === 0n;
const le = (x,y) => sub(x,y)[0] <= 0n;
function gates(x,y,t,[a,l,c,b]) {
  const q = mul(t,add(c,mul(t,b)));
  const first = mul(add(x,mul(q,y)),add(x,y));
  const second = mul(x,y);
  return add(first,mul(sub(-1,q),second),mul(t,add(a,mul(l,y))));
}
function trial(name, sites, caps, path, signed = true) {
  // Each site gives location, total multiplicity and weight on the
  // sign-corrected site average. Caps are A,L,S,B,M in units of r.
  const rows = [];
  for (const [y,m,w] of sites) {
    check(!signed || m % 2 === 0, 'sign imbalance');
    for (let i=0; i<m; ++i) {
      const t = signed && i%2 ? -1 : 1;
      rows.push([y,t,div(w,m*t)]);
    }
  }
  const n = rows.length;
  const dot = f => add(...rows.map(([y,t,w]) => mul(w,f(y,t))));
  const c = path[2];
  for (const sign of [1,-1]) {
    const v = path.map(x => mul(sign,x));
    v.forEach((x,i) => check(le(abs(x),caps[i]), 'coefficient cap'));
    // For real quadratic data the maximum of |q| on [-1,1] is |c|+|b|.
    for (const x of [v[0],v[1],add(abs(v[2]),abs(v[3]))])
      check(le(abs(x),caps[4]), 'physical cap');
    const noise = rows.map(([y,t]) => {
      const raw = gates(0,y,t,v);
      check(eq(gates(3,y,t,v),add(9,raw)), 'compensator');
      check(eq(gates(3,y,0,v),9), 'baseline');
      return mul(-1,raw);
    });
    check(eq(add(...noise.map(sq)),n), 'joint noise');
    const answer = add(...rows.map(([y,t,w],i) =>
      mul(w,add(gates(0,y,t,v),noise[i]))));
    check(eq(abs(sub(answer,v[2])),c), 'opposite collision');
  }
  // Compute the actual decoder response to each gate coefficient.
  const gains = [0,1,2,3].map(k => dot((y,t) =>
    gates(0,y,t,[0,1,2,3].map(j => Number(j===k)))));
  let bias = add(...gains.map((g,k) => mul(caps[k],abs(sub(g,Number(k===2))))));
  if (!signed) {
    // The half-weight forward row leaves half of c-b. Bound by M/2.
    check(eq(gains[2],div(1,2)) && eq(gains[3],div(1,2)), 'joint row');
    check(eq(caps[0],0) && eq(caps[1],0), 'drift');
    bias = div(caps[4],2);
  }
  const variance = mul(n,add(...rows.map(row => sq(row[2]))));
  check(le(bias,c) && eq(sq(sub(c,bias)),variance), 'decoder support');
  console.log(name, n, Q(c).join('/') + ' r');
}
module.exports = {check,Q,add,mul,div,sub,abs,sq,eq,le,gates};

if (require.main === module) {
  const old = [[0,2,div(1,2)],[1,4,-1],[2,2,div(1,2)]];
  const endpoint = [[2,8,div(1,4)]];
  // 28 r < 1 for delta=1/10. The unused slope and curvature bounds
  // may be enlarged to one since the corresponding residual gains vanish.
  trial('former',old,[28,28,28,28,28],[1,-4,2,0]);
  trial('fixed',endpoint,[0,0,28,28,28],[0,0,div(1,4),0]);
  trial('transition',old,[1,4,28,28,28],[1,-4,2,0]);
  trial('linear',[[div(1,2),4,div(-4,15)],[2,4,div(4,15)]],
    [1,div(8,9),28,28,28],[div(-7,9),div(-8,9),div(8,9),0]);
  trial('intercept',[[div(9,10),40,div(-100,99)],[2,18,div(5,11)]],
    [div(41,121),4,28,28,28],[div(41,121),div(-360,121),div(200,121),0]);
  trial('signed ceiling',endpoint,[0,0,1,1,div(1,2)],[0,0,div(1,4),0]);
  trial('forward ceiling',[[2,8,div(1,8)]],[0,0,1,1,div(1,2)],
    [0,0,div(3,8),div(-1,8)],false);
  // A larger slope than the two-site optimum still hides on the old design.
  const bad = [div(-7,9),div(-8,9),div(9,10),0];
  check(le(add(...old.map(([y,m]) => mul(m,sq(gates(0,y,1,bad))))),8),'old slack');
  check(!le(abs(-4),div(8,9)), 'former slope drift excluded');
}
