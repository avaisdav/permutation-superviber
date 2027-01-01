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
function pos(m){
  const t=Math.floor(m/12)
  if(m%12===9) return 154*t*t+199*t+61
  if(m%12===11) return ((t%2?3:1)*ret(m)+10*t+7)/4
  throw Error('invalid class')
}
function coordinateMaps(s,nine) {
  const tab=(start,steps)=>Array.from({length:s+1},(_,i)=>
    i<start.length ? start[i] : i-steps[i%3])
  return [
    tab([0,s-2,s-3,s-4,s,s-1,2,3,4,1],[6,5,4]),
    tab([0,s-5,s-6,s-7,s-3,s-4,s-2,s-1,s,2,3,4,1],[9,8,7]),
    tab(nine?[0,2,s,s-1,3,1,4]:[0,2,s,s-1,1,4,3],[3,2,1])
  ]
}
function witness(m) {
  const {s,b,c,R,id,g,comp,prod,pow,E,B,v,slot}=permutations(m)
  const nine=m%12===9, p=pos(m),t=Math.floor(m/12)
  const a=14*t+(nine?11:13),z=s-a
  check(a*z===R && gc(a,z)===1 && p>=1 && p+7<=R && Number.isInteger(p),'range')
  check(p%a===(nine?8*t+6:6*t+5) && p%z===(nine?14*t+10:8*t+7),'residues')
  check(same(pow(E,R),id) && same(pow(g,b+1),id),'return')
  const [x,r,j,y,q,l]=nine?[m-1,3,0,2*m-1,s-3,2]:[2*m*m-1,1,0,0,1,0]
  check(x+2<=b && y+2<=b && r>=1 && q<=s-3 && l<s,'slot range')
  const left=slot(pow(g,x),r,j), mid=prod(pow(E,p),B,pow(E,p))
  check(same(left,slot(comp(mid,pow(g,y)),q,l)),'slot '+m)
  const F=inv(E),C=inv(B),D=inv(mid),S=pow(F,p),G=inv(g)
  const [f,cmap,dmap]=coordinateMaps(s,nine)
  check(same(f,F) && same(cmap,C) && same(dmap,D),'hand coordinate table')
  const bad=P=>id.filter(i=>F[P[i]]!==P[F[i]])
  const exc=nine?[4,5,10,12]:[5,6,8,12]
  check(same(bad(C),[8,9,11,13]) && same(bad(D),exc),'exception sets')
  check(same(exc.map(i=>S[i]),nine?[9,8,13,11]:[9,8,11,13]),'transport')
  const U=id.slice()
  if(nine){ U[4]=6; U[6]=5; U[5]=4 }
  check(same(D,comp(pow(g,m+1),U)),'closed map')
  const h0=2*t+1
  const walks=nine?[[1,4,4*h0+2],[4,5,4*h0+2],[5,1,3*h0+2],[2,3,4*h0+2],[3,2,3*h0+2]]:
    [[1,5,4*h0+3],[5,1,3*h0+3],[2,4,4*h0+3],[4,3,4*h0+4],[3,2,3*h0+3]]
  for (const [from,to,steps] of walks) check(pow(F,steps)[from]===to,'anchor walk')
  const r0=Math.floor(t/2)
  const polyP=nine ? 154*t*t+199*t+61 : t%2 ? 924*r0*r0+1799*r0+875 : 308*r0*r0+295*r0+70
  check(p===polyP,'Lean exponent specialization')
  check(same(prod(S,C,S),D),'forward map')
  return [m,R,p,x,r,j,y,q,l]
}

function add(...lists){let p=[];for(let l of lists)for(let i=0;i<l.length;i++)p[i]=(p[i]??0n)+BigInt(l[i]);return p}
function mul(...lists){return lists.reduce((a,b)=>{let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=BigInt(x)*BigInt(y)));return c},[1n])}
function pow(p,k){return mul(...Array(k).fill(p))}
function radpoly(b,coef=7515,q=3){let m=[b,1],s=[3*b+1,3],D=add(mul([7*b+3,7],[11*b+3,11]),[-36]),z=add(mul(add(pow(s,2),mul([-2],s),[-2]),add(mul([2],pow(m,2)),mul([2],m),[-2])),mul([-2],s));return add(mul([8*36**2],pow(s,13)),mul([-coef],[b+q,1],pow(D,2),pow(z,2)))}function second(b,isHot){
let m=[b,1],s=[3*b+1,3],w=isHot?m:[b+3,1],d=isHot?add(mul([7*b+3,7],[11*b+3,11]),[-36]):add(mul([2*b+1,2],[7*b+2,7]),[-9]),z=add(mul(add(pow(s,2),mul([-2],s),[-2]),add(mul([2],pow(m,2)),mul([2],m),[-2])),mul([-2],s));return add(mul([4*5929*77*(isHot?36:9)**2],pow(s,15)),mul([-1],add(mul([25509168],add(mul([77],s),[215]),s),[5929*77]),w,pow(d,2),pow(z,2)))
}
function fact(s){let f=1n;for(let i=2n;i<=s;++i)f*=i;return f}
function value(m,kind){
  const s=BigInt(3*m+1), f=fact(s), u=BigInt(m)
  const w=kind===8?u:kind===7?u+3n:u+6n
  const D=w*(BigInt(ret(m))-1n)-(kind===65?0n:1n)
  // T = D times slope and P = 2D times price
  const T=(2n*u*u+2n*u-2n)*D-w
  const P=2n*(2n*u*u+u)*D+(kind===8?5n*w+2n:kind===7?5n*w-4n:kind===65?3n*w:9n*w)
  const a=T*((s-2n)*f-2n*(s-1n))-2n*D*f-2n*P,b=(s*s-2n*s-2n)*T-2n*s*D
  return (a+b-1n)/b+s-2n+(s+2n)*f
}

function peakOrder(m) {
  const s=3*m+2,id=Array.from({length:s+1},(_,i)=>i)
  const g=[0,s,s-2,s-1,2,1,...id.slice(3,s-2)],h=[0,1,s,...id.slice(2,s)]
  const comp=(x,y)=>y.map(i=>x[i])
  let p=id
  for(const n of [2*m*m+3*m-1,2*m*(m+1)-2]){
    for(let i=0;i<n;++i)p=comp(p,g)
    p=comp(p,h)
  }
  const seen=new Set()
  let order=1
  for(const start of id){
    if(seen.has(start))continue
    let x=start,len=0
    while(!seen.has(x)){seen.add(x);++len;x=p[x]}
    check(x===start,'permutation')
    order=lc(order,len)
  }
  return order
}
for(let m=4;m<=9;m++)check(5161*peakOrder(m)<=6*(3*m+2)**5,'small peak case')
check(148n*15n**13n>5161n*fact(15n),'n=16')
check(5161n*5929n*77n*14n>25509168n*(77n*14n+215n),'uniform peak margin')
check(fact(22n)>=4n*22n**15n && 11n**15n<=5n*10n**15n,'factorial growth')
const through=502
for (const hot of [false,true]) {
  const p=second(7,hot)
  check(p.every(x=>x>=0n) && p[0]>0n && (!hot||p[14]===0n),'envelope')
}
check(radpoly(10).every(x=>x>0n),'note VII')
check(add(mul([6],pow([95,84],5)),mul([-5161],[8,7],[9,8],[17,15],[26,23])).every(x=>x>0n),'peak')
let tested=0
for(let m=5;m<=through;++m){
  const hot=m%12===9 || m%12===11
  if(hot){
    const line=witness(m)
    ++tested
    if(m<12) console.log('m,R,p,x,r,j,y,q,l',line.join(','))
  } else if(m>=7)check(9*ret(m)<=(2*m+1)*(7*m+2),'cold')
  const base=value(m,65),v6=value(m,6),v7=value(m,7),v8=hot?value(m,8):v7
  const s=BigInt(3*m+1),f=fact(s)
  check(v8>=v7 && v7>=v6,'comparison')
  check(m===9?(v7-base===176148027358612n):(v7-base)*s**13n>=3757n*f,'note VII floor')
  check((v8-base)*s**14n*5929n*77n>25509168n*(77n*s+215n)*f,'note VIII floor')
  if(hot && m<12)console.log('n, B65, VII, VIII, gain over VII',String(s+1n),String(base),String(v7),String(v8),String(v8-v7))
}
console.log('Checked',tested,'slot witnesses and',through-4,'strip sizes')
