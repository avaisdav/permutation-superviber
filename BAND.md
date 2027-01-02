# A collision across one shortened pair

Research draft VIII · 1 January 2027 · Ava Davis (@avaisdav)

This research draft is separate from Almanac submission L-0073. It builds on Bucciotti's formalization and [Note VI](CROSS.md) and [Note VII](GAP.md). The argument below is on paper. It has not been checked by the Lean kernel or independently refereed. OpenAI ChatGPT developed the arguments, code and text at Ava's direction. Priority remains unverified.

## Result

Write $s=n-1$, $\sigma(s)=s!/s^{13}$, and $B_{65}$ for [Bucciotti's three-branch bound](https://superpermutations.com/b/65). For ordinary superpermutations the proposed bound, for every $n\ge15$, is

$$
\boxed{S(n)\ \ge\ B_{65}(n)+\left\lceil
\frac{25509168}{5929}\left(1+\frac{215}{77s}\right)\sigma(s)\right\rceil.}
$$

The coefficient is $4302.44020914\ldots+12013.30707747\ldots/s$. The improved branch applies at $n\equiv29,35\pmod{36}$, starting at 29 and 35. At these sizes the argument excludes an entire family of factors with **only one** shortened second chain. Note VII needed four such gaps close together. The constant term is the infimum for the explicit comparison below and is never attained. With this constant fixed, the coefficient of $1/s$ is also optimal for that comparison. This sharpness assertion concerns the formula, with no claim about the optimal length of an actual word.

| $n$ | Note VII | Proposed branch | Additional gain |
|---:|---:|---:|---:|
| 29 | 9157569217692330040707275487611 | 9157569217692330099458381908087 | 58751106420476 |
| 35 | 10637080078244120564717251294057577198691 | 10637080078244120568562320226198483608568 | 3845068932140906409877 |

## Single-gap exclusion

Use Note VII's interior greedy chunks for $n=3m+2$. Let $s=3m+1$, $b=m(2m+1)-1$, $c=m-1$, $E=(b,c)$, $A=(b-1,c)$ and $B=(b,c-1)$. For $t\ge0$, choose the following parameters. The columns $a,z$ are return times and $R=az$.

| $m$ | $a$ | $z$ | $p$ |
|---|---|---|---|
| $12t+9$ | $14t+11$ | $22t+17$ | $154t^2+199t+61$ |
| $12t+11$ | $14t+13$ | $22t+21$ | $((1+2(t\bmod 2))R+10t+7)/4$ |

The claim is that

$$
\boxed{E^p B E^{p+1}\quad\text{is forbidden}.}
$$

In both rows $11a-7z$ equals $2$ or $-4$ respectively, and $a,z$ are odd. Thus $\gcd(a,z)=1$ and the stated $R$ is the existing return parameter. In the second row $R\equiv1\bmod4$ so $p$ is integral. Both rows satisfy $1\le p\le R-7$. With $h=2t+1$, the residues used below are

| $m$ | $p\bmod a$ | $p\bmod z$ |
|---|---:|---:|
| $6h+3$ | $4h+2$ | $7h+3$ |
| $6h+5$ | $3h+2$ | $4h+3$ |

For the first row subtract $a(11t+5)$ and $z(7t+3)$ from $p$. In the second, writing $\lambda=1+2(t\bmod2)$, subtract $a(\lambda z-1)/4$ and $z(\lambda a-1)/4$ respectively.

### Why four exceptional inputs suffice

Use the **forward** permutations in the Lean convention. $G$ denotes cellG and $H$ denotes cellRho. Let $F$ and $C$ be the normalizations of $E$ and $B$, so $F=HG^{m-1}HG^{-1}$ and $C=HG^{m-2}HG^{-1}$. The middle factor $E^pBE^p$ has normalization $X=PCP$ with $P=F^p$. We will show that

$$
X=D=G^{-(m+1)}T,\qquad
T=\begin{cases}(4\ 6\ 5)&m=12t+9,\\1&m=12t+11.\end{cases}
$$

The cycle in the first row sends 4 to 6. This is a local correction to a power of the cell permutation. Here is a direct coordinate proof requiring no construction of the path.

All maps fix 0. The following lists give consecutive values starting at input 1. In the tail column subtract the indicated entry from the input according to its residue $0,1,2$ modulo 3.

| Map | Initial values | Subtractions on remaining inputs |
|---|---|---|
| $F$ | $s-2,s-3,s-4,s,s-1,2,3,4,1$ | $6,5,4$ |
| $C$ | $s-5,s-6,s-7,s-3,s-4,s-2,s-1,s,2,3,4,1$ | $9,8,7$ |
| $D$ first row | $2,s,s-1,3,1,4$ | $3,2,1$ |
| $D$ second row | $2,s,s-1,1,4,3$ | $3,2,1$ |

For reproduction, $G^{-1}$ on inputs 1 through $s$ is $(s,s-2,s-1,2,1,3,4,\ldots,s-3)$ in one-line notation. $H^{-1}$ is $(1,s,2,3,\ldots,s-1)$. For $G^m$ use [cellHalfOneValue](source/SuperpermutationLowerBound/Refinement/ReturnResidueOne.lean). Equivalently $C=HG^{-1}H^{-1}F$. For the last two rows one can check $G^mGD=T$ directly.

Write $\mathcal E(Y)=\{i:F(Y(i))\ne Y(F(i))\}$. Substitution gives $\mathcal E(C)=\{8,9,11,13\}$ and the sets $J=\mathcal E(D)$ below. To check these sets it suffices to substitute $1,\ldots,18$ then handle the three residues above 18 using the tail columns. The remaining entries in the table will be justified next.

| Row | $J$ in order | $P(J)$ | $C(P(J))$ | $P(C(P(J)))=D(J)$ |
|---|---|---|---|---|
| First | $4,5,10,12$ | $9,8,13,11$ | $2,s,5,4$ | $3,1,8,9$ |
| Second | $5,6,8,12$ | $9,8,11,13$ | $2,s,4,5$ | $4,3,7,9$ |

Use the [anchor identities](source/ReturnOneAnchors.lean), in which an arrow carries the number of applications of $F$.

* In the first row set $u=4h+2,\ v=3h+2$. The walks are $1\xrightarrow{u}4\xrightarrow{u}5\xrightarrow{v}1$ and $2\xrightarrow{u}3\xrightarrow{v}2$. Hence $P(2)=3$, $F(P(4))=1$ and $F(P(5))=4$. By injectivity $P(4)=9$ and $P(5)=8$. Commuting $P$ past $F$ gives $P(s)=1$ from $F(4)=s$, $P(10)=13$ from $F(10)=5$, and $P(12)=11$ from $F^2(12)=2$.
* In the second row set $u=4h+3,\ v=3h+3$. The walks are $1\xrightarrow{u}5\xrightarrow{v}1$ and $2\xrightarrow{u}4\xrightarrow{u+1}3\xrightarrow{v}2$. Hence $P(2)=4$, $F(P(5))=1$ and $F(P(4))=3$. Thus $P(5)=9$ and $P(4)=7$. Commuting with $F$ gives $P(s)=3$, $P(6)=8$, $P(8)=11$ and $P(12)=13$.

Since $P$ commutes with $F$, $\mathcal E(X)=P^{-1}\mathcal E(C)=J$. At $i\notin J$, equality $X(F(i))=D(F(i))$ implies $X(i)=D(i)$ by injectivity of $F$. Every positive coordinate reaches $J$. Indeed $F(i)<i$ above 5, and the two anchor walks each meet $J$ or include a point reached from $J$. In a permutation every point is on a cycle, so the latter condition also suffices. This proves $X=D$ on every coordinate.

### Turning the map into a collision

Use the positive rows of [verify.py](verify.py). A triple $(x,r,j)$ means cell offset $x$, one-based row $r$, and within-row offset $j$. Let $U_{r,j}$ denote its slot vector before applying the cell power. The two cells lie in the first E and the final E of the forbidden factor. Their equality in [Cross.collision](CrossHit.lean) is

$$G^x D^{-1} G^{-y}U_{q,l}=U_{r,j}.$$

| Row | First triple $(x,r,j)$ | Final triple $(y,q,l)$ |
|---|---|---|
| First | $(m-1,3,0)$ | $(2m-1,s-3,2)$ |
| Second | $(2m^2-1,1,0)$ | $(0,1,0)$ |

For the first row the conjugate $G^{m-1}T^{-1}G^{-(m-1)}$ is $(s\ 2\ 3)$, since $G^{m-1}$ takes $4,5,6$ to $s,2,3$. The operator in the equality is therefore $(s\ 2\ 3)G$. In one-line notation $G U_{s-3,2}$ is $(4,5,\ldots,s-1,s,1,2,3,0)$. Applying the cycle gives $(4,5,\ldots,s-1,2,1,3,s,0)=U_{3,0}$. In the second row the total exponent is $2m^2+m$, a return of $G$. Both triples satisfy $x+2,y+2\le b$ and the row and slot ranges. The occurrences are distinct, so the collision theorem excludes the stated factor.

## The new counting bound

Let $X$ be an interior chunk string of cost $L$, $\ell=|X|+1$ and $d=R-1$. Costs and the letters A, B, E are as in Note VII. We need only four forbidden factors:

$$
E^{d+1},\qquad EAE^dA,\qquad (AE^{d-1})^mA,\qquad E^pBE^{p+1}.
$$

For $L>0$ the exact relaxation maximum is

$$
\ell_{\max}=d(L+1)+2-\lfloor(L-1)/m\rfloor.
$$

For $L=0$ it is $d+1$. The affine estimate for all costs is $m\ell+L\le m(d(L+1)+3)$.

**Proof.** Set $\Phi(X)=m|X|-(md-1)L$ and $K=md+2m$. Prove $\Phi\le K$ by strong induction on length. Substrings inherit the bans.

* Removing a gap of weight at least two leaves two shorter strings and forces slack $K-\Phi\ge(d-3)m-2$.
* If two adjacent gaps in the gap sequence enclose $r\le p$ copies of E, remove them and those E's. The slack is at least $(d-4-r)m-2$.
* If an endpoint run has $r\le p$ copies, remove that run and its neighboring gap. The slack is at least $(d-1-r)m-1$.

In each case add the scores of the remaining parts and use the induction bound on them. Each slack is at least $m$ since $p\le d-6$ and $m\ge9$. The case of no gap follows from the first ban. Otherwise the only remaining case has unit gaps and every run contains at least $p+1$ copies of E. The new ban leaves only A gaps. An internal run of $d$ is excluded by $EAE^dA$. Split between successive A gaps whenever the intervening run is shorter than $d-1$. Each group has at most $m$ gaps. There are at least $\lfloor(L-1)/m\rfloor$ splits and each costs at least one cell. This gives the displayed bound, whose slack lies between 0 and $m-1$. It also shows that the preceding three cases are strictly suboptimal.

Equality requires both endpoint runs to be full and every split to use exactly $d-2$ copies of E. Any ordered composition of $L$ into $k=\lceil L/m\rceil$ positive parts, each at most $m$, gives one such maximizer. Consequently the number of maximizers for $L>0$ is exactly

$$
\binom{km-L+k-1}{k-1},
$$

by distributing $km-L<m$ missing places among $k$ groups. These maximizers also satisfy the other exclusions from Note VII, since no B occurs. The affine estimate is attained at every positive multiple of $m$. These statements concern the relaxation, with no assertion that a maximizing chunk string occurs in a superpermutation.

## Transfer and uniform comparison

For the two classes above, set $\mu=m^2+m-1$, $D=d-1/m$ and

$$
P=m(2m+1)+\frac{5+2/m}{2D},\qquad T=2\mu-1/D.
$$

The affine estimate rewrites as $\ell\le D(L+1)+3+1/m$. With chain count $q\le2\ell$ and chain sum $z'\le\mu q-L+m^2$, elimination gives $2z'\le2P+T(q-1)$. For one chain use $P\ge m(2m+1)$. Admissibility follows from the same bounds as [CrossPrice](CrossPrice.lean), using $D\ge7$, $0\le P-m(2m+1)\le9/14$, $1/D\le1/7$. Use the transfer in [CrossBound](CrossBound.lean). Define $C_8(n)$ as the maximum of Note VII's bound and, on the two classes only,

$$
n+(n+1)s!-3+\left\lceil
\frac{T((s-2)s!-2(s-1))-2s!-4P}{(s^2-2s-2)T-2s}
\right\rceil.
$$

Write $K_*=16\cdot3^{13}/77^2$ and $H_*=215K_*/77$. Here is a certificate for the comparison with bound 65.

For $m\ge7$, put $v=2\mu$, $J(s,v)=(s^2-2s-2)v-2s$. Use width $w=m$ in the two new classes and $w=m+3$ elsewhere. Put $U=w(R-1)^2J(s,v)^2$. The old slope is $t_0=v-1/d$ and the new one $t_1=v-1/(d-1/w)$. Their difference is $1/(wd(d-1/w))$. The [exact rounding lemma](LiftCompare.lean) bounds the new gain below by $4s!/U-2$. It suffices to show $4s^{13}/U\ge K_*+H_*/s+1/s^2$ since $s!\ge4s^{15}$ for $s\ge22$. The factorial estimate holds at 22 and follows by induction since $(1+1/s)^{15}\le(11/10)^{15}<5$.

Use $R\le A/B$ from the following table.

| Case | $w$ | $A$ | $B$ |
|---|---:|---|---:|
| $m\equiv9,11\bmod12$ | $m$ | $(7m+3)(11m+3)$ | 36 |
| All other $m\ge7$ | $m+3$ | $(2m+1)(7m+2)$ | 9 |

The first row is [Lift.radius_envelope](LiftEnvelope.lean). In the second row, for $m\equiv3,5\bmod12$ the two lcm arguments in the return formula are both even, hence the lcm is at most half their product. In the other cases substitute the linear return or use the product directly. In either row all coefficients after substituting $m=x+7$ in

$$
4\cdot5929\cdot77\, B^2s^{15}-(25509168(77s+215)s+5929\cdot77)w(A-B)^2J(s,v)^2
$$

are nonnegative and the constant coefficient is positive. The function second in [band-check.mjs](band-check.mjs) expands both polynomials by integer convolution. This proves the required inequality with room for rounding. The two small strip cases are covered by the exact values at 17 and 20.

For $n=3m+3$, use $K_*+H_*/s<5161$ for $s\ge14$. The peak calculation of [GapPeak](GapPeak.lean) works with 5161 after extending the finite check through $m=9$. The orders for $m=4,\ldots,9$ are $20,24,18,68,35,104$. On the exceptional progression $m=31+28t$, expand $6(95+84t)^5-5161(8+7t)(9+8t)(17+15t)(26+23t)$, which has only positive coefficients. Elsewhere use $5161\le6s^2$ for $m\ge10$. In the remaining residue class the normalized gain for $s\ge18$ is at least $s^3$, and $n=16$ is covered by its direct improvement of 148.

**Sharpness of the comparison.** Along $m=12t+9$ the return is exactly $(7m+3)(11m+3)/36$. Apply the other half of the rounding lemma with $U$ replaced by $w(R-2)^2J(s,v-1)^2$ and $+2$ in place of $-2$. Both normalized endpoints tend to $K_*$ since $w/m\to1$, $R/m^2\to77/36$, $J/m^4\to18$ and $s/m\to3$. More precisely, for $w=m+j$ with $j$ fixed, we have on this progression

$$
R=(77m^2+54m+9)/36,\qquad J(s,v)=18m^4+18m^3+O(m^2).
$$

Replacing $R-1$ by $R-2$ and $v$ by $v-1$ affects the relative expansion only at order $m^{-2}$. The additive rounding error divided by $\sigma(s)$ is $o(s^{-2})$. The two normalized endpoints therefore have the common expansion

$$
K_*\left(1+\frac{13/3-108/77-2-j}{m}+O(m^{-2})\right)
=K_*+\frac{H_*-3jK_*}{s}+O(s^{-2}).
$$

The new branch has $j=0$. The retained formulas have $j=3,6$ or an earlier quadratic width giving normalized gain tending to zero. The baseline is itself retained. Taking the maximum preserves the expansion for $j=0$. Thus the normalized gain of $C_8$ has infimum $K_*$ with no finite minimizer. With $K_*$ fixed, multiplying the excess by $s$ gives infimum $H_*$ by the same argument. A fixed positive coefficient with exponent 12 is impossible for this explicit comparison, since dividing by another factor of $s$ sends the normalized gain on this progression to zero.

## Reproduction

Run `node band-check.mjs` with no dependencies. The check independently constructs the two slot vectors, checks the forward map and its exceptional set, and compares rounded prices using exact integers. The run on this branch matched all 83 applicable witnesses and all 498 strip comparisons for $5\le m\le502$. The program checks the polynomials exactly. Finite slot checks alone do not establish the infinite statement.

The second check, `node gap-check.mjs`, counts literal strings at fixed cost with a prefix automaton. Its Note VIII section uses only the four bans and a weight-two gap, comparing lengths and counts for 6,550 cases. These include the actual parameter triples for 29 and 35. All agreed with the composition formula.

### Formalization status

The optional command `lake build BandFamily` targets the Lean draft using the repository's pinned dependencies. The [initial build](https://github.com/avaisdav/permutation-superviber/actions/runs/53227771660) checked the peak comparison and stopped at an earlier dependency in Note VII. The following modules are provided for review.

- [BandTransport](BandTransport.lean) and [BandSeeds](BandSeeds.lean) reduce the permutation identity to four coordinates and the earlier anchor walks.
- [BandCollision](BandCollision.lean) transports those identities to the slots.
- [BandLedger](BandLedger.lean) derives the length inequality via an induction on suffixes. [BandBound](BandBound.lean) applies the result to words.
- [BandCompare](BandCompare.lean), [BandPeak](BandPeak.lean) and [BandGeneral](BandGeneral.lean) give the two-term comparison. The intended final declarations are `Cross.Band.word` and `Cross.Band.rounded`.

The explicit count of maximizers and the asymptotic sharpness argument are paper results only. The previous submission and the default Lake targets are unchanged.
