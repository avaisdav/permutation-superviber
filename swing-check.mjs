// Run with node swing-check.mjs. No packages, files or network required.
// Longest paths and multiplicities on the automaton for literal factors.
function solve(k,d,limit,cut=false,band=0) {
  const E = r => 'E'.repeat(r)
  const bans = [E(d+1),E(d)+'BE','EA'+E(d)+'A','B'+E(d)+'A']
  for (const x of 'AB') {
    bans.push(E(k+3)+x+E(k+4))
    for(const y of 'AB') for(const t of [k+1,k+2]) bans.push('E'+x+E(t)+y+E(k+4))
  }
  if(cut)bans.push('A'+E(d-1)+'BE')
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


// Inverse chronological maps and a direct check on the original cell slots.
// Note VIII. Run with node band-check.mjs. Standard JavaScript only.
// The slot calculation uses the inverse convention of verify.py.
// Chronological products act on the left, with the rightmost map applied first.
function gc(a,b){return b?gc(b,a%b):a}
function lc(a,b){return a/gc(a,b)*b}
function ret(m) {
 switch(m%6){case 0:case 2:return 3*m+1;case 1:return lc((2*m+1)/3,(7*m+2)/3);case 3:return lc((7*m+3)/6,(11*m+3)/6);case 4:return lc((2*m+1)/3,(7*m+2)/6);default:return lc((7*m+1)/6,(11*m+5)/6)}
}
function permutations(m) {
 const s=3*m+1, b=m*(2*m+1)-1, c=m-1, R=ret(m),N=R-2
 const id=Array.from({length:s+1},(_,i)=>i)
 const g=[0,s,s-2,s-1,2,1,...id.slice(3,s-2)],h=[0,1,s,...id.slice(2,s)]
 const comp=(x,y)=>y.map(i=>x[i]),prod=(...xs)=>xs.reduce(comp)
 function pow(a,k){let y=id;while(k>0){if(k%2)y=comp(y,a);k=Math.floor(k/2);a=comp(a,a)}return y}
 const pair=(x,y)=>prod(pow(g,x),h,pow(g,y),h)
 const E=pair(b,c),A=pair(b-1,c),B=pair(b,c-1)
 const p={A,B,E},sizes={A:[b-1,c],B:[b,c-1],E:[b,c]}
 const v=[1,...id.slice(3,s),2]
 const slot=(u,r,j=0)=>{let a=v.slice(r-1).concat(v.slice(0,r-1),[s]).map(i=>u[i]);return a.slice(j).concat(a.slice(0,j))}
 return {s,b,c,R,N,id,g,h,comp,prod,pow,p,E,A,B,v,slot}
}

function inv(a){let x=[];a.forEach((v,i)=>x[v]=i);return x}
function check(cond,why){if(!cond)throw Error(why)}
function same(a,b){return a.length===b.length && a.every((x,i)=>x===b[i])}

function detector(h){
 const m=6*h+1,{s,b,c,R,N,id,g,h:H,comp,prod,pow,p,E,A,B,slot}=permutations(m)
 const e=(R-1)/2+14*h+3,a=e-1
 const port=(u,r,j=0)=>r?slot(u,r,j):id.slice(3).concat(2,1).map(i=>u[i]).slice(j).concat(id.slice(3).concat(2,1).map(i=>u[i]).slice(0,j))
 const chain=(x,y,k,i,j)=>prod(pow(E,i),p[x],pow(E,k),p[y],pow(E,j-1))
 const cell=(x,d='E')=>{let len=b-(d==='A');return x<len?pow(g,x):prod(pow(g,len),H,pow(g,x-len))}
 function test(x,y,k,i,j,a,r,t,d,q,o){
 let M=chain(x,y,k,i,j)
 return same(port(cell(a,i?'E':x),r,t),port(comp(M,cell(d)),q,o))
 }
 return {test,port,chain,cell,m,s,b,c,R,N,id,g,H,comp,prod,pow,p,E,A,B,slot,e,a}
}
function checkWitnesses(t) {
 const {test,port,cell,m,s,b,c,R,id,g,H,comp,prod,pow,E,A,B,e,a}=detector(t)
 const F=inv(E),P=pow(F,e),G=inv(g),rho=inv(H),swap=id.slice()
 swap[5]=6;swap[6]=5;swap[7]=8;swap[8]=7
 const expected=id.map(i=>i<=5?[0,6,1,5,8,7][i]:i+2>=s?i+4-s:i+[3,1,3,3,4,2,3,3,5][i%9])
 check(R===(4*t+1)*(14*t+3)&&same(P,expected)&&same(pow(E,R),id),'power')
 check(same(pow(g,b+1),id)&&same(A,comp(G,E))&&same(B,prod(swap,G,E)),'letters')
 for(const L of [G,comp(swap,G)])check(same(prod(P,inv(L),P),L),'shortening')
 const W=(x,r,j,y,q,l,U)=>same(port(cell(x),r,j),port(comp(U,cell(y)),q,l))
 check(W(1,1,0,0,1,0,prod(pow(E,e),A,pow(E,a))),'one A')
 check(W(m-2,s-3,0,2*m,3,s-2,prod(pow(E,e),B,pow(E,e))),'one B')
 for(const x of 'AB')for(const y of 'AB'){
   const X=x==='A'?A:B, Y=y==='A'?A:B
   for(let k of [0,1]){
     const direct=prod(X,pow(E,a-k),Y,pow(E,a+k))
     const simplified=prod(X,F,pow(F,k),inv(comp(Y,F)),pow(E,k))
     check(same(direct,simplified),'two-gap identity')
   }
   check(x===y?test(x,y,a,0,e,0,1,0,0,1,0):
     test(x,y,a,0,e+1,m-3,s-3,0,2*m,3,s-2),'middle e-1')
 }
 check(test('A','A',a-1,1,e,b-m-3,2,0,b+c-2,1,0),'AA')
 check(test('A','B',a-1,1,e+1,b+c-1,0,2,b-1,0,0),'AB')
 check(test('B','A',a-1,1,e,b-m-4,s-3,0,b+c-2,s-3,2),'BA')
 check(test('B','B',a-1,0,e,b-2,s-3,0,b+c-2,s-3,2),'BB')
}

function fact(s){let f=1n;for(let i=2n;i<=s;++i)f*=i;return f}
function sizes(h){
 const u=BigInt(h),m=6n*u+1n,s=3n*m+1n,n=s+1n,f=fact(s-1n),T=2n*(m*m+m-1n),R=(4n*u+1n)*(14n*u+3n),e=(R-1n)/2n+14n*u+3n
 const c=2n*m*(8n*u+3n)+1n,Q=R+e-1n,b=c*Q-1n,W=Q-2n
 function calc(den,t,p2){
   const top=2n*t*(f-s+1n)-2n*p2,bot=(s*s-2n*s-2n)*t-2n*s*den
   if(bot<=0n||top<=0n)throw Error("range")
   return n*n*f+n-3n+(top+bot-1n)/bot
 }
 const old=calc(b,b*T-2n*c,(b*T-2n*c)+2n*m*m*b+2n*(2n*R+8n)*c)
 const now=calc(W,T*W-2n,T*W-2n+2n*m*m*W+2n*(2n*R+2n))
 const generic=(u===1n?[5n]:[2n*m+1n, m*(2n*m+1n)+3n*m+1n,2n*m]).map(a=>{const l=a*(R-1n)-1n,t=T*l-a;return calc(l,t,(4n*n-7n)*t)})
 const a=m+6n,l=a*(R-1n)-1n,vi=calc(l,T*l-a,2n*(2n*m*m+m)*l+9n*a)
 const gain=now-old
 return {n,s,R,e,c,W,T,f,old,now,generic,vi,gain,coeff: Number(gain*s**11n*10000000n/f)/1e7}
}
function add(...lists){let p=[];for(let l of lists)for(let i=0;i<l.length;i++)p[i]=(p[i]??0n)+BigInt(l[i]);return p}
function mul(...lists){return lists.reduce((a,b)=>{let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=BigInt(x)*BigInt(y)));return c},[1n])}
function pow(p,k){return mul(...Array(k).fill(p))}

function margin(B=2,C=4400) {
 let h=[B,1],s=add(mul([18],h),[4]),m=add(mul([6],h),[1]),
 R=mul(add(mul([4],h),[1]),add(mul([14],h),[3])),
 e=add(mul([28],pow(h,2)),mul([27],h),[4]),
 c=add(mul([2],m,add(mul([8],h),[3])),[1]),
 W=add(R,e,[-3]),b=add(mul(c,add(W,[2])),[-1]),
 J=add(mul(add(pow(s,2),mul([-2],s),[-2]),add(mul([2],pow(m,2)),mul([2],m),[-2])),mul([-2],s))
 return add(mul([8],add(mul([2],c),[-1]),pow(s,12)),mul([-C],W,b,pow(J,2)))
}
function expected(k,d,L,cut) {
 const r=Math.floor(L/2), w=d+k+1
 if(L===0)return [d+1,1n]
 if(L===1)return [d+k+5,1n]
 const p=(cut?3n:4n)**BigInt(r-1)
 return L%2?[r*w+d+k+6,4n*BigInt(r)*p]:[r*w+d+2,2n*p]
}
let count=0
const pairs=[[56,84],[167,278]]
for(let k=12;k<=29;k++)for(let d=k+9;d<=2*k;d++)pairs.push([k,d])
for(const [k,d] of pairs)for(const cut of [false,true]){
  const rows=solve(k,d,30,cut)
  rows.forEach(([n,c],L)=>{
    const [u,v]=expected(k,d,L,cut)
    check(n===u&&c===v,'max and count '+[k,d,L,cut,n,c,u,v].join(' '))
    ++count
  })
}
console.log('Checked maximum length and multiplicity in', count, 'cases')
check(margin(2,4445).every(x=>x>0n),'translated polynomial')
check(40n**12n<fact(40n)&&11n**12n<4n*10n**12n,'growth')
for(let t=1;t<=100;++t){
  checkWitnesses(t)
  const {n,s,old,now,generic,vi,gain,f}=sizes(t)
  check(generic.every(x=>x<=old)&&vi<=old,'benchmark')
  check(gain*s**11n>=4389n*f,'universal coefficient')
  if(t===1)check(gain===383812521n&&gain*s**11n<4390n*f,'sharpness')
  if(t>1)check(gain*s**11n>4444n*f,'tail')
  if(t<=3)console.log('n, 80, IX, gain:',...[n,old,now,gain].map(String))
}
console.log('Checked 1,000 slot pairs and 100 exact bound comparisons')
