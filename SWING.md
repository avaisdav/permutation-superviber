# Two consecutive forbidden run lengths in ordinary superpermutations

Research draft IX · 1 January 2027 · Ava Davis (@avaisdav)

**Status.** This is a mathematical argument with partial formal verification. It extends work by Bruno Bucciotti and the sequence of notes culminating in [Almanac 82](https://superpermutations.com/b/82). The statement below is separate from that checked entry. The status of each verification step is recorded at the end. OpenAI ChatGPT developed this argument and wrote the code and text at Ava's direction. Independent review and priority checks remain open.

## Claim

Let $S(n)$ be the shortest length of a word containing every permutation of $n$ distinct letters as a contiguous substring. For $h\ge1$, put

$$
m=6h+1,\qquad n=3m+2=18h+5,\qquad s=n-1.
$$

For the **entire** [transition-cost bound 80](https://superpermutations.com/b/80), denoted by $B_{80}$, the proposed result is

$$
\boxed{S(n)\ \ge\ B_{80}(n)+\left\lceil4389\,\frac{s!}{s^{12}}\right\rceil.}
$$

In fact put $T=2(m^2+m-1)$ and define

$$
\begin{aligned}
R&=(4h+1)(14h+3), & e&=28h^2+27h+4,\\
W&=R+e-3, & t&=T-2/W,\\
p&=t/2+m^2+(2R+2)/W, & J(u)&=(s^2-2s-2)u-2s.
\end{aligned}
$$

Use the same rational expression as the Almanac,

$$
F_n(p,t)=n^2(n-2)!+n-3+
\left\lceil\frac{2t((n-2)!-n+2)-4p}{J(t)}\right\rceil.
$$

The stronger claim is $S(n)\ge F_n(p,t)$. At $n=23$, the old value is $27{,}027{,}341{,}914{,}081{,}599{,}813{,}846$ and the proposed value is $27{,}027{,}341{,}914{,}081{,}983{,}626{,}367$, an increase of **383,812,521** letters. At $n=41$ the increase is $216{,}217{,}950{,}975{,}225{,}497{,}370{,}517{,}875{,}145{,}926$.

The key change is local. Bucciotti uses the half power at exponent $e$ to restrict one shortened pair between long runs. Applying the same identity **twice** makes the permutation between two shortened pairs simple enough to test individual slots. This removes two consecutive lengths of the middle run, for every choice of the two shortenings.

## 1. The factors

Use the interior of the greedy chunk sequence from [Note VI](CROSS.md), dropping the final chunk. Write $b=m(2m+1)-1$ and $c=m-1$. A pair $(i,j)$ consists of $i-1$ full cells and one short cell, followed by $j-1$ full cells and one short cell. Write $E=(b,c)$, $A=(b-1,c)$ and $B=(b,c-1)$. Their costs are $0,1,1$. Every other chunk has integer cost at least two. In this section, the same letter also denotes its permutation.

Set $d=R-1$, $k=e-3$. For $x,y\in\{A,B\}$ the exclusions used here are

$$
E^{d+1},\quad E^d B E,\quad E A E^d A,\quad B E^d A, \tag{1}
$$

$$
E^{e}x E^{e+1},\qquad
\boxed{E x E^u y E^{e+1}\quad (u=e-1,\ e-2)}. \tag{2}
$$

The first four follow from the periodic-pair, mixed and two-sided exclusions as in [GapBound](GapBound.lean). The single-gap exclusions in (2) are weakened forms of Bucciotti's two cuts in [Cuts562](https://github.com/Whov/Haruhi_problem/blob/d26fda835b95e890da4094d3aceb95e65479cb42/Cuts562.lean). We give slot witnesses for all of (2) below. All factors in (2) have a deliberately uniform amount of padding. Some witnesses use less.

## 2. Eliminating the long powers

Use inverse maps in chronological products, applying the rightmost function first. Work on $0,\ldots,s$, fixing 0. In one-line notation on the positive coordinates let

$$
G=[5,4,6,7,\ldots,s,2,3,1],\quad \rho=[1,3,4,\ldots,s,2],
\quad g=G^{-1},\quad H=\rho^{-1}.
$$

A full cell contributes $g$ and a short cell $gH$. Thus $E=g^b H g^c H$. Let $F=E^{-1}$ and $\sigma=(5\ 6)(7\ 8)$. We have

$$
A=L_A E,\quad B=L_B E,\quad L_A=G,\quad L_B=\sigma G.
$$

For $B$, shortening the second chain gives $B=E\rho G H$. The equality follows from $F\sigma G=\rho G H F$ by substitution. The two cycles of $G$ have lengths $m,2m+1$, so $g^{b+1}=1$.

Let $P=F^e$. The half-power identities, in the present coordinates, are

$$
P L_x^{-1}P=L_x \qquad (x=A,B). \tag{3}
$$

Here is one way to check them. The first nine values of $F$ on positive inputs are $s-2,s-3,s-4,s,s-1,2,3,4,1$. At larger inputs subtract $6,5,4$ for residues $0,1,2$ modulo 3. The table for $P$ is

* $P(0),\ldots,P(5)=0,6,1,5,8,7$.
* At $6\le i\le s-3$, add $3,1,3,3,4,2,3,3,5$ for residues $0,\ldots,8$ modulo 9.
* $P(s-2),P(s-1),P(s)=2,3,4$.

For the six seeds use the [anchor walks](source/ReturnOneAnchors.lean). Arrows carry iteration counts.

$$
1\xrightarrow{4h+1}3\xrightarrow{3h+1}2
\xrightarrow{4h}5\xrightarrow{3h+1}1,\qquad 4\xrightarrow{4h+1}4.
$$

The long walk has length $14h+3$. Modulo that length $e$ is $7h+1$. Thus $P(2)=1,P(3)=5$. One further step from $P(1),P(5)$ gives $2,3$, with preimages $6,7$. Modulo $4h+1$, $e$ is $-1$, giving $P(4)=8$. The table commutes with $F$, checked by substitution on the ends and the nine interior residue classes. For $i>5$ use $F(i)<i$ and injectivity to propagate from the smaller input $F(i)$. This establishes the table everywhere. Substitution now gives (3). See [SwingIdentity](SwingIdentity.lean) for the coordinate computations.

Put $a=e-1$. Inverting (3) gives $E^e L_x E^e=L_x^{-1}$. Therefore

$$
E^e x E^a=L_x^{-1},\qquad
\boxed{x E^{a-j} y E^{a+j}=L_x F^j L_y^{-1} E^j}
\quad(0\le j\le a). \tag{4}
$$

Indeed the left side of the second equality expands to $L_x E^{-j}(E^e L_y E^e) E^j$. At $j=0$ this is the identity for equal letters and $\sigma$ otherwise. At $j=1$ it is a small permutation. With products read right to left, the four values $M_{xy}$ are

$$
M_{AA}=(1\ 4\ 3)(2\ s-1)(5\ 6),\quad
M_{AB}=(1\ 4)(5\ 6),\quad
M_{BA}=\sigma M_{AA},\quad M_{BB}=\sigma M_{AB}.
$$


## 3. Ten explicit pairs of equal slots

Number the cells in a chunk from zero. A triple $(i,r,j)$ denotes cell $i$, row $r$, offset $j$. Before the cell permutation prefix is applied, the slot vector $V(r,j)$ is given as follows, with a fixed final 0 understood.

* At row 0 rotate $(3,4,\ldots,s,2,1)$ left by $j$, where $0\le j<s-2$.
* At a positive row rotate $(1,3,4,\ldots,s-1,2)$ left by $r-1$, append $s$, then rotate left by $j$, where $0\le j<s$.

Rows up to $s-3$ are valid for full cells. Only rows 0 and 1 are needed in short cells. See [SlotDetector.exclusion](source/SlotGeometry.lean). In every line below the left triple is in the **first** chunk of the displayed subfactor and the right triple is in the **last** chunk. In the two-gap cases trim a leading or trailing $E$ from (2) where indicated by the subfactor.

| Subfactor | Left | Right |
|---|---|---|
| $E^e A E^e$ | $(1,1,0)$ | $(0,1,0)$ |
| $E^e B E^{e+1}$ | $(m-2,s-3,0)$ | $(2m,3,s-2)$ |
| $x E^a x E^e$ (two cases) | $(0,1,0)$ | $(0,1,0)$ |
| $x E^a y E^{e+1}$, $x\ne y$ (two cases) | $(m-3,s-3,0)$ | $(2m,3,s-2)$ |
| $E A E^{a-1} A E^e$ | $(b-m-3,2,0)$ | $(b+c-2,1,0)$ |
| $E A E^{a-1} B E^{e+1}$ | $(b+c-1,0,2)$ | $(b-1,0,0)$ |
| $E B E^{a-1} A E^e$ | $(b-m-4,s-3,0)$ | $(b+c-2,s-3,2)$ |
| $B E^{a-1} B E^e$ | $(b-2,s-3,0)$ | $(b+c-2,s-3,2)$ |

Here are details for verifying the table without expanding a long word. A cell in the first chain at index $i$ has prefix $g^i$. In an $E$ chunk, the prefixes at $b+c-1$ and $b+c-2$ are $E\rho G$ and $E\rho G^2$. Multiply the prefix of the right slot by the inverse of the left prefix on the left. The resulting map $D$ must send the right slot vector to the left one. Substituting (4) gives the identity in the first and third lines. The second and fourth have the same map $G^{m-3}\sigma E g^{2m}$. For the remaining four lines the maps in order are

$$
\begin{aligned}
D_{AA}&=g^{m+4} E M_{AA}\rho G^2, &
D_{AB}&=gH M_{AB} G^2,\\
D_{BA}&=g^{m+5} E M_{BA}\rho G^2, &
D_{BB}&=g^3 M_{BB}\rho G^2.
\end{aligned}
$$

For example in the AA line the right prefix is $E M_{AA} F\cdot E\rho G^2$ because the witness uses the last of the $e$ copies. The inverse of the left prefix is $g^{m+4}$. The AB line uses the extra trailing copy and two short cells, both in row zero.

For a short coordinate check use $g^m(i)=i+(i\bmod3)$ except $1,2,s$ map to $4,1,2$. This is the inverse of [cellHalfOneValue](source/SuperpermutationLowerBound/Refinement/ReturnResidueOne.lean). Each map below has the displayed consecutive values from input 1, the stated translation up to the exceptional end, then the displayed final values.

| Map | Initial values | Translation | Final values |
|---|---|---|---|
| Mixed, lines 2 and 4 | $s,s-3,s-2,2,1$ | $i-3$ | $s-1$ |
| $D_{AA}$ | $3,1$ | $i+1$ | $2,s$ |
| $D_{AB}$ | $4,3$ | $i+2$ | $2,1 |
| $D_{BA}=D_{BB}$ | $s-1,s-2,2,1$ | $i-2$ | $s-3,s,s-4$ |

Applying the rows of this last table to $V(3,s-2),V(1,0),V(0,0),V(s-3,2)$ gives respectively $V(s-3,0),V(2,0),V(0,2),V(s-3,0)$. The prefixes are at distinct cells, so the two slots cannot occur in a path of distinct permutations. This proves (2).


## 4. Exact counting with two missing lengths

This section needs only (1) and (2). It does not assume a word obeying the local rules is realizable by a path. Write $X$ for the string of interior chunks, $L$ for its cost and $\ell=|X|+1$. Then

$$
\boxed{2\ell\le W L+2d+4,\qquad W=d+k+1.} \tag{5}
$$

The following proof works whenever $k+9\le d$ and $d+12\le3k$. Both follow at once from $d=56h^2+26h+2$ and $k=28h^2+27h+1$ for $h\ge1$.

Write $X=E^{r_0}x_1E^{r_1}\cdots x_q E^{r_q}$ where $x_i\ne E$. Each $r_i\le d$. A state after a run supplies a nonnegative allowance $P$ for the remaining score $2\,\text{length}-W\,\text{cost}$. The four states are as follows.

| State | Information on the suffix | $P$ |
|---|---|---:|
| Start | No condition | $d-k+3$ |
| Cold | The last run is positive | $d-k+1$ |
| Warm | The last run is positive and any following unit gap has next run at most $k+3$ | $2$ |
| Full | No A can follow, and no B followed by E | $0$ |

Start in Warm if $r_0\ge k+3$, otherwise Start. This gives $2r_0+P\le2d+2$. From any state a gap of cost $w$ followed by $E^r$ is charged by

$$
2(r+1)+P_{\rm new}\le W w+P_{\rm old}. \tag{6}
$$

* If $r=0$ or $w\ge2$, use Start. For the latter use $2(d+1)+d-k+3\le2W$.
* For a unit gap with $r>0$ from Start, use Warm when $r\ge k+3$ and Cold otherwise. The single-gap condition proves the Warm assertion.
* For a unit gap with $r>0$ from Cold or Warm, use Cold when $r\le k$, Warm when $k<r<d$, and Full when $r=d$. For $r=k+1,k+2$ the preceding run was positive, so the two-gap condition proves the Warm assertion. At $r=d$ the last three exclusions in (1) give Full. A unit gap followed by a positive run cannot leave Full.

For the third bullet the three upper bounds for the left side of (6) are $2(k+1)+d-k+1$, $2d+2$, $2d+2$. The first equals $W+2$. When starting from Warm the second is at most $2(k+4)+2\le W+2$ and the third cannot occur. This proves (6). Summing gives (5). [SwingLedger.lean](SwingLedger.lean) formalizes the argument for arbitrary alphabets and costs.

### Exact extremizers in the relaxation

For $k+9\le d\le 2k$, which includes every size here, both the maximum $\ell$ and the number of strings attaining it are explicit. Assume one letter of each unit type. The result is independent of how many heavier letters are available.

| Cost | Maximum $\ell$ | Count |
|---|---:|---:|
| $0$ | $d+1$ | $1$ |
| $1$ | $d+k+5$ | $1$ |
| $2r,\ r\ge1$ | $rW+d+2$ | $2\cdot4^{r-1}$ |
| $2r+1,\ r\ge1$ | $rW+d+k+6$ | $4r\cdot4^{r-1}$ |

If the [earlier cut](StripCollision.lean) $A E^{d-1} B E$ is added, replace $4^{r-1}$ by $3^{r-1}$ in both counts. The maxima are unchanged.

**Proof of optimality and completeness.** Define slack as $WL+2d+4-2\ell$. By the proof it is the sum of the initial deficit $2d+2-2r_0-P$, the slacks in (6), and the final allowance. Put $\delta=d-k-7\ge2$. An initial Start costs at least $\delta+2$. A zero run, a heavy gap or a Cold-to-Cold transition costs at least $2k-4$, $3k-d-3$ or $d-k-1$, respectively, all strictly above $\delta$. Ending in Cold costs $d-k+1>\delta$.

At zero slack begin with $d$ in Warm, end in Full, and alternate Warm-to-Cold with Cold-to-Warm until the final Cold-to-Full. Equality forces runs $k$ on the downward steps, $d-1$ on upward steps and $d$ at the very end. These are exactly the even maximizers. At odd cost at least three, slack at most $\delta$ requires a Warm-to-Warm step by parity. It costs at least $\delta$, with equality only for a run of $k+3$. Thus insert that one run after one of the $r$ nonfinal high runs of the even pattern. The cost-one case is a direct maximization of the two run lengths using (1) and (2), giving $d,k+3$ in that order.

Conversely these runs work. The first gap must be A by (1). Every other gap may be chosen freely. Each inserted $k+3$ is followed by $k$ and every $d-1$ by $k$ or $k+3$. This proves the counts. Under the extra cut only the AB choice across each of the $r-1$ internal $d-1$ runs is lost, and these pairs of choices are disjoint. In particular even lengths attain (5) for arbitrarily large cost. The affine coefficient and its intercept at that coefficient are sharp for the stated relaxation.


## 5. From chunks to an arbitrary word

Use the greedy chain decomposition and the same light-segment reduction as [CrossBound](CrossBound.lean). For clarity, a segment with $q$ chains and sum of chain lengths $z$ has

$$
q\le2\ell,\qquad z\le (m^2+m-1)q - L+m^2.
$$

For at least two chains, the first inequality counts at most two chains per tile including the final one. For the second, every interior chunk pays its charge against the mean $m^2+m-1$ and the last tile gets allowance $m^2$. An interior factor expands into a cell factor, so (1) and (2) apply directly to this string. Combining with (5) gives

$$
2z\le Tq-2\frac{q-(2R+2)}{W}+2m^2
=2p+t(q-1).
$$

A single chain has length at most $m(2m+1)$. The same estimate holds because $p=m(2m+1)+(R-e+4)/W$. For $h\ge1$ this correction lies in $(0,1)$, $t>T-1$, $0<p<t$, $s\ge22$ and $4p+6\le(s-4)t$. Thus the parameters are admissible and the existing packing-to-word theorem gives $S(n)\ge F_n(p,t)$.

## 6. Comparison with all of bound 80

For $h\ge1$ the two periods in the Almanac table are coprime since $7(4h+1)-2(14h+3)=1$. The special pair of bound 80 has

$$
C=2m(8h+3)+1,\quad Q=R+e-1=W+2,\quad D=CQ-1,
\quad t_* = T-2C/D,\quad p_* = t_*/2+m^2+(2R+8)C/D.
$$

There is no isolated special value on this progression. Each other applicable slope is $T-1/(R-1-1/u)$ with $u\ge5$. It is larger than $t_*$ since $2(R-1-1/u)>Q$. All the prices, including $p_*$, are positive. Thus for every applicable pair $(p',t')$,

$$
t'-t\ge\Delta=t_*-t=\frac{2(2C-1)}{W D}>0.
$$

Let $f=(s-1)!$. Subtract the two unrounded fractions. The part proportional to $f-s+1$ is exactly $4s(f-s+1)(t'-t)/(J(t)J(t'))$. The price contribution is greater than $-4t/J(t)>-1$. Replacing $t'-t$ by $\Delta$ and the denominator by $J(T)^2$ gives a lower estimate. Replacing $s(f-s+1)$ by $s!$ there costs less than one since $\Delta<1$ and $J(T)>2s$. Rounding costs less than one more. Consequently

$$
F_n(p,t)-B_{80}(n)>\frac{4s!\Delta}{J(T)^2}-3.
$$

For $h\ge2$, the polynomial

$$
8(2C-1)s^{12}-4445\,W D J(T)^2
$$

has strictly positive coefficients after $h=2+z$. This is a finite certificate. The function `margin(2,4445)` in [swing-check.mjs](swing-check.mjs) expands it with integer arithmetic by convolution. Also $s!>3s^{12}$ from $s=40$ onward by direct evaluation and induction. Thus the gain exceeds $4444s!/s^{12}$ throughout this tail. At $h=1$ direct substitution in both applicable old pairs gives the difference at 23 stated above. Therefore the **sharp real constant** for these two explicit formulas is

$$
383812521\frac{22^{12}}{22!}=4389.5976624\ldots
$$

and the largest integer coefficient is 4389. This comparison does not address the gap between either formula and the true minimum.

## Reproduction and scope

Run `node swing-check.mjs` with no external packages. The program compares slot vectors directly from the original chains. It also builds a finite automaton for the literal forbidden factors and performs longest-path counting at fixed cost. The two checks are independent of the coordinate reductions and the extremizer argument, respectively. A heavy letter of cost two suffices for the finite test. The proof covers all higher costs.

The January 1 run used the same JavaScript in a V8 environment. It checked 1,000 slot pairs and 100 comparisons against every applicable branch of bound 80, for $1\le h\le100$. It also checked 14,074 maximum-length and multiplicity pairs across the two versions of the relaxation. The first two actual parameter pairs were included in the latter tests.


### Lean verification at the draft checkpoint

Two public runs of Lean 4.35.0 checked the components below. The [slot run](https://github.com/avaisdav/permutation-superviber/actions/runs/53229676884) used commit [3bc77e7](https://github.com/avaisdav/permutation-superviber/tree/3bc77e7c0af06061ba9682ee913cd4eafe9a2f42). The [power, transfer and margin run](https://github.com/avaisdav/permutation-superviber/actions/runs/53230433419) used [b6b883d](https://github.com/avaisdav/permutation-superviber/tree/b6b883d9807c2a32853779dedadacdd8a7685584). The latter contains the unchanged slot file. These are standalone Std modules. No Mathlib cache is needed for them.

| Component | Checked statement |
|---|---|
| [SwingIdentity](SwingIdentity.lean) and [SwingPower](SwingPower.lean) | The coordinate table, the five walks, and the identity $F^e=P$ for every positive $h$ |
| [SwingPairs](SwingPairs.lean) | The single-gap map, the two-gap normalization at **every** displacement $0\le j<e$, and its two specializations |
| [SwingSlots](SwingSlots.lean) | All five relative maps, the four corresponding slot-vector equalities, and the short-letter coordinate identities |
| [SwingLedger](SwingLedger.lean) and [SwingArithmetic](SwingArithmetic.lean) | Equation (5) under the literal factor hypotheses, its specialization, and the exact formula evaluations at 23 and 41 |
| [SwingTransfer](SwingTransfer.lean) | The price and slope inequality after clearing denominators, assuming the greedy counts, losses and exclusions |
| [SwingMargin](SwingMargin.lean) | Positivity of the degree-14 polynomial for every integer $h\ge2$ |

The reported dependencies of the general theorems are `propext`, `Classical.choice` and `Quot.sound`. The three numeral checks `at23`, `sharp23` and `at41` report no axioms. The numeral checks evaluate the formulas only.

**What remains to formalize.** The standalone maps must be connected to the actual cell normalization and slot index of the imported path development. The table in Section 3 must be used to derive the literal exclusions for every interior path, and the resulting price must be passed to the existing word theorem. The final comparison of rounded fractions and the equality classification in Section 4 are paper arguments. There is no end-to-end Lean theorem for Note IX yet. A formula check at 23 cannot certify a lower bound on words by itself.

For a precise link between conventions, `Chart.twoGaps` is the forward version of (4). It proves that the word sends $L_x F^j i$ to $F^j L_y i$ for every coordinate $i$. Inverting this equality gives the boxed inverse map. The letter flags `false` and `true` mean $A$ and $B$, respectively. They are separate from full and short cell flags.

To reproduce the standalone checks, run the following from the repository root with the pinned Lean version. This keeps generated object files outside the checkout.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out"
for name in SwingLedger SwingArithmetic SwingTransfer SwingMargin SwingIdentity SwingPower SwingPairs SwingSlots; do
  lean -o "$out/$name.olean" "$name.lean" || exit 1
done
```

### Sources

- Bruno Bucciotti, [transition costs, bound 80](https://superpermutations.com/b/80) and [the checked source](https://github.com/Whov/Haruhi_problem/tree/d26fda835b95e890da4094d3aceb95e65479cb42). The special exponent, the single-shortening mechanism, the chain infrastructure and the comparison baseline come from this work and its predecessors.
- Ava Davis, [earlier collisions, bound 82](https://superpermutations.com/b/82), [Note VI](CROSS.md), and the [draft on gaps](GAP.md). See the credits in those notes for earlier contributions including Jung, Pantone and Halfar.
