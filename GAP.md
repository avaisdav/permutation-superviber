# Counting the gaps between collisions

Research draft VII · 1 January 2027 · Ava Davis (@avaisdav)

This is a proposed improvement to [Note VI](CROSS.md). It is outside submission L-0073. Lean 4.35.0 checked the word theorem and the sharp constant for the explicit comparison. See the [build and axiom excerpts](verification/gap-swing-lean.log). The exact enumeration and stability claims have paper proofs and independent finite checks. OpenAI ChatGPT developed the argument and drafted this text and code at Ava's direction. No independent review or priority claim is implied.

## Result and scope

Write $s=n-1$ and let $B_{65}$ be [Bruno Bucciotti's three-branch bound](https://superpermutations.com/b/65). The checked consequence for every $n\ge15$ is

$$
S(n)\ge B_{65}(n)+\left\lceil 3756\,s!/s^{13}\right\rceil.
$$

The largest integer coefficient in the comparison of these two explicit formulas is 3756, up from 3004 in Note VI. The stronger formula below applies on $n=3m+2$ for $m\ge5$. The main combinatorial result is an exact finite optimum for a relaxation of the constraints on this branch. Attainment in the relaxation does not give a superpermutation.

## Two shorter exclusions

Use the interior chunk string $X$ in [Cross.chain_sum](CrossBound.lean), omitting the last greedy chunk. Put $d=R-1$ where $R$ is the return order of the efficient chunk $E$, and $N=E^{d-1}$. The cost of $E$ is zero. Cost-one gaps are $A$ and $B$ (called $B'$ in Note VI). Other gaps have integer cost at least two. The following seven factors are excluded.

$$
E^{d+1},\quad E^d B E,\quad E A E^d A,\quad B E^d A,\quad A N B E,
$$
$$
(AN)^m A,\qquad (BN)^3 B E.
$$

There are five inherited exclusions and two trimmed exclusions. For the latter use [Cross.collision](CrossHit.lean) with empty prefix. In the A case the two slots lie in the first and last A, so the initial band plays no role. In the B case the second slot is at offset zero of the next full cell. One initial false cell of the following E suffices. See [CrossA](CrossA.lean) and [CrossB](CrossB.lean). In each case a factor of interior chunks produces a cell factor by the same interior_factor lemma as in Note VI. The proof uses no assumption that an arbitrary string of chunks is realizable.

## Exact weighted extremum

Assume just these seven exclusions, $d\ge6$, $m\ge5$ and the costs above. Let $L$ be total cost, $M=m+3$ and $\ell=|X|+1$. For $L\ge1$,

$$
\boxed{\max \ell=d(L+1)+2-\left\lfloor\frac{L+2}{M}\right\rfloor.}
$$

At $L=0$ the exact maximum is $d+1$. Here the maximum ranges over strings obeying the stated seven constraints alone, with both unit letters available.

**Proof.** Write $X=E^{r_0}x_1 E^{r_1}\cdots x_t E^{r_t}$ with each $x_i$ a gap. Let $H=L-t$, so at most $H$ gaps are heavy. Count the empty runs by $Z$, the runs of length $d$ by $F$, and let $I$ be 1 if $r_0=d$ and 0 otherwise. Define $S$ as the sum of $d-1-r_i$ over $0<r_i<d-1$. Direct counting gives

$$
\ell=d(L-H+1)+F-S-(d-1)Z. \tag{1}
$$

An internal full run between two unit gaps with both neighboring runs positive is impossible. A right B violates $E^dBE$. A right A violates either $BE^dA$ or $EAE^dA$. Each empty run and each heavy gap can account for at most two neighboring exceptions. Hence

$$
F\le I+1+2Z+2H. \tag{2}
$$

Call gap $x_i$ good if it is a unit and $r_i>0$. There are at most $H+Z$ other gaps. Start a fresh interval after each such other gap, allowing empty intervals. Inside an interval split between successive good gaps whenever the intervening run differs from $d-1$. A positive short run costs at least one unit of $S$. A full run between good gaps requires the run immediately before the left gap to be empty, by the preceding argument, so at most $Z$ such splits occur. The number of pieces is at most $1+H+2Z+S$.

Each piece has type $B^i A^j$ in gap letters because $ANBE$ is forbidden. The trimmed collisions give $i\le3$ and $j\le m$. If $I=1$, the very first piece has length at most $m$, even if it is empty, because its first good gap at position 1 could not be B. The empty initial piece is retained when the first gap is bad. Therefore

$$
L+3I\le M(1+H+2Z+S)+2H+Z. \tag{3}
$$

Combining (1)–(3) gives $M\ell+L+3\le M(d(L+1)+3)$. Indeed the slack after substitution is at least

$$
(1-I)(M-3)+H((d-3)M-2)+Z((d-5)M-1)\ge0.
$$

Integer rounding gives the displayed maximum as an upper bound.

**Equality construction.** For $L>0$, use $\min(m,L)$ initial A gaps. Partition the remainder into groups of size $M$, with a final nonempty shorter group if needed. A group of size $k$ uses $\min(3,k)$ B gaps followed by A gaps. The initial and final E runs have size $d$, internal runs within a group have size $d-1$, and runs between groups have size $d-2$. All five elementary exclusions hold, and neither trimmed collision can cross a group boundary. There are exactly $\lfloor(L+2)/M\rfloor$ boundaries, giving equality.

In particular, among affine bounds $\ell\le a(L+1)+b$ valid for the relaxation, the least slope is $d-1/M$ and the least intercept at this slope is $3-2/M$. Equality holds whenever $L=m+kM$ with $k\ge0$. This identifies the limitation of these seven constraints for the affine counting step.

## All extremizers and a stability interval

The following result concerns literal strings over the abstract alphabet. Take $A,B$ distinct and of cost one. Write $q=\lfloor(L+2)/M\rfloor$ for $L>0$ and define

$$
F(x)=\sum_{j=1}^m x^j,\qquad
G(x)=(1+x+x^2+x^3)(1+F(x))-1 .
$$

**Counting theorem.** The number of distinct longest strings of cost $L$ obeying the seven exclusions is exactly

$$
\boxed{[x^L]\,(1+F(x))G(x)^q.}
$$

Thus at $L=m+kM$ the maximizer is unique. At $L=m+kM-1$ there are $1+2k$ maximizers. These follow from the leading and next coefficients of the two factors. In particular, for $m=5,d=29$ the counts for $L=5,6,\ldots,13$ are $1,20,20,18,14,10,6,3,1$.

More generally, let $U(y)=y+\cdots+y^{d-1}$ and $V(y)=y+\cdots+y^{d-2}$. For every $0\le h\le d-5$ the number of strings exactly $h$ below the optimum in length is

$$
\boxed{[x^L y^{q+h}]\;
\frac{(F(x)+U(y)G(x))(1+U(y))}{1-V(y)G(x)}.}
$$

**Proof of stability.** Put $\Phi(X)=M|X|-(Md-1)L$ and $K=Md+2M-3$. The affine inequality proved above says $\Phi(X)\le K$. At distance $h$ below the optimum the slack is

$$
K-\Phi(X)=M(q+1)-L-3+Mh\le M-1+Mh.
$$

The score is additive under concatenation and any substring still satisfies all seven exclusions. A heavy gap splits the word into two substrings and contributes at most $M-2(Md-1)$. The slack is then at least $(d-3)M+1$. Two adjacent gaps similarly force slack at least $(d-4)M+1$, by deleting both at once and bounding the two remaining parts by $K$ each. A gap at either endpoint forces slack at least $(d-1)M-1$ by deleting that gap. All three exceed the allowed slack for $h\le d-5$. Therefore every gap has cost one, and all $L+1$ runs of E have positive length. The same proof works at $h=d-4$ when $L=m+kM$.

**Unique decomposition.** An internal run cannot have length $d$. The next gap would be B, forbidden by $E^dBE$, or A, forbidden by $BE^dA$ or $EAE^dA$. Split the gap sequence at each run shorter than $d-1$. Each nonempty group consists of $i$ B gaps followed by $j$ A gaps, with $0\le i\le3$ and $0\le j\le m$. Exactly these choices are counted by $G$. A first run of length $d$ forces the first group to consist solely of A gaps, counted by $F$. Conversely the specified choices satisfy every ban, since the long repeated patterns cannot cross a split.

Mark losses from the reference value $d(L+1)+2$ by $y$. The first run and first group contribute $F+UG$. Each further group and its preceding split contribute $VG$, because a separating run of length $r$ costs $d-1-r$ in length. The terminal run contributes $1+U$. Multiplication gives the stated rational series. The argument proves both directions and each string is counted once.

**At the maximum.** With a full initial run and $t$ splits, capacity is $m+tM$, so $t\ge q$. Consequently $t=q$, every split costs one, and the terminal run is full. The count is $[x^L]FG^q$. With a shorter initial run, capacity is $(t+1)M$ and the initial loss is at least one. Since $L>(q-1)M$, we need $t\ge q-1$. Equality in the length forces exactly $q$ groups, an initial run of length $d-1$, all split costs one and a full terminal run. This contributes $[x^L]G^q$, zero when $q=0$ and $L>0$. Summing proves the counting theorem.

## A suffix proof of the affine inequality

[GapLedger.lean](GapLedger.lean) uses a second proof of the upper bound, without estimating the number of exceptional groups. After the initial E run, read one gap and its following run of $r$ copies of E at a time. For a unit gap this adds $1+M(r+1-d)$ to the score. The potential is an upper bound on the remaining score.

| State | Potential | Meaning |
|---|---:|---|
| Unrestricted | $4M$ | No extra restrictions on the next gap |
| Blocked | $0$ | Neither A nor B can be followed by E at this position |
| Active $(u,v)$ | $M+u+v$ | Remaining capacities for A and B in the current group |

A positive preceding run activates the $EAE^dA$ rule. An ordinary fresh group has $(u,v)=(m,3)$. A full initial run instead starts at $(m,0)$. A regular B step spends one B place, while an A step spends one A place and sets the B capacity to zero. A shorter positive run resets both capacities. A full run following a unit gap from an active state blocks the next positive unit step. An empty run or a heavy gap costs at least $4M$ in score and permits a restart. These inequalities also cover the unrestricted state and the empty suffix. The initial run and its remaining potential sum to at most $K$.

## Transfer to the word problem

Take $R=\mathrm{returnOne}(m)\ge9$, $D=d-1/M$, $p_0=m(2m+1)$ and $\mu=m^2+m-1$. In place of the prices in [CrossPrice](CrossPrice.lean) take

$$
p=p_0+\frac{5-4/M}{2D},\qquad t_0=2\mu-1/D.
$$

For chain count $q$ and sum of chain lengths $z$, the unchanged tile and loss inequalities from [CrossBound](CrossBound.lean) are $q\le2\ell$ and $z\le\mu q-L+m^2$. Substitute the affine bound above and eliminate $L$ to obtain $2z\le2p+t_0(q-1)$. A single chain is covered by $p\ge p_0$. The new $p$ is smaller and $t_0$ larger than in Note VI, with $p$ positive. Thus the admissibility inequalities of Cross.admissible persist. Applying the same packing-to-word theorem as Cross.word_lower gives the candidate

$$
n+(n+1)s!-3+
\left\lceil\frac{t_0((s-2)s!-2(s-1))-2s!-4p}
{(s^2-2s-2)t_0-2s}\right\rceil.
$$

| n | R | Note VI | Proposed bound | Gain |
|---:|---:|---:|---:|---:|
| 17 | 30 | 377929702570966 | 377929702570987 | 21 |
| 20 | 19 | 2560989430180474688 | 2560989430180535813 | 61125 |
| 29 | 187 | 9157569217692330005465038007846 | 9157569217692330040707275487611 | 35242237479765 |

At 29 the fraction before the ceiling is exactly $157326867678310144212525436107651508/14408701$. The gain over $B_{65}$ is 176148027358612.

## Sharp comparison for this formula

Let $C_7(n)$ be the maximum of Note VI and the new branch where defined. Put $\sigma(s)=s!/s^{13}$. The candidate sharp coefficient for $C_7$ is

$$
\kappa_7=176148027358612\cdot28^{13}/28!=3756.568989862\ldots.
$$

At 29, evaluation gives equality. At every other size the normalized difference is at least 3757, as follows.

For $m\ge7$, use the rounding comparison [Lift.exact_gain](LiftCompare.lean) as in Note VI. With $s=3m+1$, $v=2\mu$, $J(s,v)=(s^2-2s-2)v-2s$ and $U=(m+3)(R-1)^2 J(s,v)^2$, the gain is at least $4s!/U-2$. For $m\ne9$ we have $7515U\le8s^{13}$. Check 7 and 8 directly. For $m\ge10$, substitute $36R\le(7m+3)(11m+3)$ and $m=10+x$. Every coefficient of the cleared difference is positive. As $\sigma(s)\ge4$, this leaves at least $3757\sigma(s)$ after rounding. Sizes 17 and 20 follow from the table.

In the peak branch the existing estimate $6s!/(r s^8)$ suffices. For $m=4,\ldots,7$ check $3757r\le6s^5$ directly. For $m\ge8$ use $r\le s^3$ and $3757\le6s^2$ except for $m=31+28t$, where substituting the product of the four affine factors gives a polynomial with positive coefficients. The flank branch has normalized gain at least $s^3$ for $s\ge18$, and size 16 gains 148. This proves the minimum is attained only at 29. It does not give an upper bound on the true minimum word length.

## Reproduction and status

Run `node gap-check.mjs` with a modern Node installation. [The standalone check](gap-check.mjs) builds a prefix automaton directly from the seven literal bans. It propagates lengths and multiplicities at fixed cost with a weight-two letter C available. Every transition spelling E has zero cost and the E transitions form an acyclic graph. Retaining the longest prefixes at each cost and state is sufficient because all continuations from that state are identical. For the stability check the program keeps the required additional lengths.

In the JavaScript run, the automaton and the coefficient formulas agreed on 3,424 maximum lengths and multiplicities across 59 parameter pairs, then on 4,305 additional multiplicities below the maximum. The maximum tests include the parameters for 17, 20 and 29. The additional tests use $5\le m\le9$, $6\le d\le12$ and costs through $3(m+3)$. Exact integer arithmetic also reproduced the three proposed word bounds. These checks concern the stated formulas, without enumerating actual superpermutations.

All seven Gap modules built at [86157a7](https://github.com/avaisdav/permutation-superviber/tree/86157a7f99a6055a8a34191f093e1dbcc2e08f25). The [combined run](https://github.com/avaisdav/permutation-superviber/actions/runs/53229423098) failed in Note VIII. The separate Lake results for Note VII include `Cross.Gap.integer_word3756`, `Cross.Gap.word`, `Cross.Gap.best` and `Cross.Gap.equality_iff`, each depending only on `propext`, `Classical.choice` and `Quot.sound`. To verify just Note VII, check out that revision and run `lake exe cache get` followed by `lake build GapFamily`. The following modules make up the proof.

- [GapDraft.lean](GapDraft.lean) gives the two collision exclusions, price algebra, evaluation at 29 and reduction to that case.
- [GapLedger.lean](GapLedger.lean) gives a suffix induction directly from the seven factor exclusions.
- [GapBound.lean](GapBound.lean) connects interior chunks to the induction, adapts the price and packing arguments in Note VI and supplies the case at 29 in `Cross.Gap.integer_word`.
- [GapEnvelope.lean](GapEnvelope.lean), [GapCompare.lean](GapCompare.lean) and [GapPeak.lean](GapPeak.lean) give the comparison estimates.
- [GapGeneral.lean](GapGeneral.lean) assembles the exact coefficient and the integer theorem `Cross.Gap.integer_word3756`.

The equality construction, enumeration and stability results are on paper only. The family does not change the default build or the submitted Note VI.
