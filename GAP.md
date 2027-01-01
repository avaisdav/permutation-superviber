# Counting the gaps between collisions

Research draft VII · 1 January 2027 · Ava Davis (@avaisdav)

This is a proposed improvement to [Note VI](CROSS.md). It is outside submission L-0073. The proof below is a mathematical argument. [GapDraft.lean](GapDraft.lean) is a partial, uncompiled formalization. In particular the final Lean theorem has an explicit hypothesis for 29. OpenAI ChatGPT developed the argument and drafted this text and code at Ava's direction. No independent review or priority claim is implied.

## Result and scope

Write $s=n-1$ and let $B_{65}$ be [Bruno Bucciotti's three-branch bound](https://superpermutations.com/b/65). The proposed consequence for every $n\ge15$ is

$$
S(n)\ge B_{65}(n)+\left\lceil 3005\,s!/s^{13}\right\rceil.
$$

Only the case $n=29$ is needed to raise the integer coefficient from 3004 to 3005. The stronger formula below applies on $n=3m+2$ for $m\ge5$. The main combinatorial result is an exact finite optimum for a relaxation of the constraints on this branch. Attainment in the relaxation does not give a superpermutation.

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

At 29 the fraction before the ceiling is exactly $157326867678310144212525436107651508/14408701$. The gain over $B_{65}$ is 176148027358612, exceeding $3005\cdot28!/28^{13}$. For all other $n\ge15$, use [Cross.away](CrossGeneral.lean). This proves the proposed coefficient on paper subject to the inherited transfer. No optimality is asserted for 3005.

## Formalization status

The draft separates the two slot lemmas, the algebra of (1)–(3), the transfer algebra, the numerical evaluation and the reduction to 29. The missing Lean steps are the list decomposition proving (1)–(3) from the seven exclusions, its connection to greedyChunks, admissibility and the final actual-packing instantiation. The equality construction is also a paper proof. No computer-checked claim is made for this branch. In a checkout with the pinned environment, build CrossGeneral and then run Lake's Lean on GapDraft.lean.
