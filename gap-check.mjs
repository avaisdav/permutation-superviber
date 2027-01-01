// Run with node gap-check.mjs. No packages, files or network required.
// Longest paths and multiplicities on the automaton for literal factors.
function solve(m, d, limit, band = 0, p = null) {
  const E = r => 'E'.repeat(r)
  const bans = p !== null ? [E(d+1), 'EA'+E(d)+'A', ('A'+E(d-1)).repeat(m)+'A',
    E(p)+'B'+E(p+1)] : [E(d+1), E(d)+'BE', 'EA'+E(d)+'A', 'B'+E(d)+'A',
    'A'+E(d-1)+'BE', ('A'+E(d-1)).repeat(m)+'A', ('B'+E(d-1)).repeat(3)+'BE']
  const alphabet = 'EABC' // C is a heavy gap of weight two
  const trie = [{}], fail = [0], banned = new Set()
  for (const pat of bans) {
    let v = 0
    for (const c of pat) {
      if (trie[v][c] === undefined) {
        trie[v][c] = trie.length
        trie.push({})
      }
      v = trie[v][c]
    }
    banned.add(v)
  }
  const bfs = [0]
  for (const v of bfs) {
    if (banned.has(fail[v])) banned.add(v)
    for (const c of alphabet) {
      const u = trie[v][c]
      const f = v === 0 ? 0 : trie[fail[v]][c]
      if (u === undefined) trie[v][c] = f
      else { fail[u] = f; bfs.push(u) }
    }
  }
  // The zero-cost graph is acyclic because E^(d+1) is forbidden.
  const indeg = trie.map(() => 0)
  for (const v of bfs) if (!banned.has(v)) indeg[trie[v].E]++
  const topo = bfs.filter(v => !banned.has(v) && !indeg[v])
  for (const v of topo) {
    const u = trie[v].E
    if (!banned.has(u) && --indeg[u] === 0) topo.push(u)
  }
  if (topo.length + banned.size !== trie.length) throw Error('cycle')
  // A prefix more than band behind another at the same cost and
  // automaton state can never finish within band of the optimum.
  function add(row,n,k) {
    if (n > row.best) {
      row.count = Array.from({length:band+1},(_,i) => row.count[i-n+row.best] ?? 0n)
      row.best = n
    }
    if (n >= row.best-band) row.count[row.best-n] += k
  }
  const empty = () => ({best:-1,count:Array(band+1).fill(0n)})
  const fresh = () => trie.map(empty)
  const rows = [fresh(),fresh(),fresh()]
  add(rows[0][0],0,1n)
  const ans = []
  for (let L = 0; L <= limit; ++L) {
    const total = empty()
    for (const v of topo) {
      const src = rows[0][v]
      if (src.best < 0) continue
      src.count.forEach((k,h) => {
        if (!k) return
        const n = src.best-h
        add(total,n,k)
        for (const c of alphabet) {
          const u = trie[v][c]
          if (!banned.has(u)) add(rows[c === 'E' ? 0 : c === 'C' ? 2 : 1][u],n+1,k)
        }
      })
    }
    ans.push([total.best+1,...total.count])
    rows.shift()
    rows.push(fresh())
  }
  return ans
}

function expected(m, d, L) {
  if (!L) return [d+1,1n]
  const q = Math.floor((L+2)/(m+3))
  let p = Array.from({length: L+1}, (_,i) => i <= m ? 1n : 0n)
  for (let k = 0; k < q; ++k) {
    const next = p.map(() => 0n)
    for (let i = 0; i <= 3; ++i) for (let j = 0; j <= m; ++j) {
      if (i+j) for (let t = i+j; t <= L; ++t) next[t] += p[t-i-j]
    }
    p = next
  }
  return [d*(L+1)+2-q,p[L]]
}

const pairs = [[5,29],[6,18],[9,186]]
for (let m = 5; m <= 12; ++m) for (let d = 6; d <= 12; ++d) pairs.push([m,d])
let cases = 0
for (const [m,d] of pairs) {
  const answers = solve(m,d,5*(m+3))
  answers.forEach(([ell,count],L) => {
    const [target,ways] = expected(m,d,L)
    if (ell !== target || ways !== count)
      throw Error(`m=${m} d=${d} L=${L} got ${ell}/${count}, expected ${target}/${ways}`)
    ++cases
  })
}
console.log(`Passed ${cases} length and multiplicity checks across ${pairs.length} parameter pairs`)

// Exact evaluation of the proposed price formula.
function gcd(x,y){return y?gcd(y,x%y):x}
function frac(m0,R0){
const m=BigInt(m0),R=BigInt(R0),n=3n*m+2n,s=n-1n
let f=1n;for(let k=2n;k<=s;k++)f*=k
const M=m+3n, X=M*(R-1n)-1n
// X*t and 2*X*p are integral.
const T=2n*(m*m+m-1n)*X-M,P=2n*m*(2n*m+1n)*X+5n*M-4n
let a=T*((s-2n)*f-2n*(s-1n))-2n*X*f-2n*P,b=(s*s-2n*s-2n)*T-2n*s*X
const g=gcd(a,b),c=(a+b-1n)/b,ans=n+(n+1n)*f-3n+c
return [a/g,b/g,c,ans].map(String)
}
for (const [m,R,target] of [[5,30,'377929702570987'],[6,19,'2560989430180535813'],
  [9,187,'9157569217692330040707275487611']]) {
  const [a,b,c,bound] = frac(m,R)
  if (target !== bound) throw Error('bound mismatch')
  console.log(`n=${3*m+2}  fraction=${a}/${b}  ceiling=${c}  bound=${bound}`)
}

// Expand the series by its denominator recurrence, independent of the trie.
function near(m,d,N) {
  const Y = Math.floor((N+2)/(m+3))+d-4
  const grid = () => Array.from({length:N+1},()=>Array(Y+1).fill(0n))
  const a = grid(), result = grid()
  for (let n = 1; n <= N; ++n) {
    if (n <= m) a[n][0]++
    for (let i = 0; i <= 3; ++i) for (let j = 0; j <= m; ++j) {
      const k = i+j
      if (k === 0 || k > n) continue
      if (k === n) for (let y = 1; y <= d-1; ++y) a[n][y]++
      for (let y = 1; y <= Y; ++y)
        for (let r = 1; r <= Math.min(d-2,y); ++r) a[n][y] += a[n-k][y-r]
    }
    for (let y = 0; y <= Y; ++y)
      for (let r = 0; r <= Math.min(d-1,y); ++r) result[n][y] += a[n][y-r]
  }
  return result
}
let nearCases = 0
for (let m=5; m<=9; ++m) for (let d=6; d<=12; ++d) {
  const N = 3*(m+3), actual = solve(m,d,N,d-4), series = near(m,d,N)
  for (let L=1; L<=N; ++L) {
    const q = Math.floor((L+2)/(m+3))
    for (let h=1; h<=d-5+Number(L%(m+3)===m); ++h) {
      if (actual[L][h+1] !== series[L][q+h]) throw Error(`near mismatch ${m} ${d} ${L} ${h}`)
      ++nearCases
    }
  }
}
console.log(`Passed ${nearCases} positive-deficit multiplicity checks`)

// Note VIII. Test only its four assumptions, independently of the other bans.
function binomial(n,k) {
  let v=1n
  for(let j=1;j<=k;++j) v=v*BigInt(n-j+1)/BigInt(j)
  return v
}
let soloChecks=0
const singleB=[[9,186,61],[11,272,70]]
for(let m=5; m<=11; ++m) for(let d=7; d<=13; ++d)
  for(let p=1; p<=d-6; ++p) singleB.push([m,d,p])
for (const [m,d,p] of singleB) {
  solve(m,d,4*m,0,p).forEach(([length,ways],L)=>{
    const k=Math.ceil(L/m)
    const predicted=L ? d*(L+1)+3-k : d+1
    const count=L ? binomial(k*m-L+k-1,k-1) : 1n
    if(length!==predicted || count!==ways) throw Error(`single B mismatch ${m} ${d} ${p} ${L}`)
    ++soloChecks
  })
}
console.log(`Passed ${soloChecks} single-B length and multiplicity checks`)
