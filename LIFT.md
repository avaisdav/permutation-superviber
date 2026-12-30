# Exact tail minima for a superpermutation lower bound

Research note V · 29 December 2026

## The result

A superpermutation on $n$ letters contains every permutation as a contiguous word. Let $L(n)$ be its minimum possible length. Put $s=n-1$, let $B(n)$ be [Bucciotti’s three-branch bound](https://superpermutations.com/b/65), and let $A(n)$ be the [bound from Note IV](GENERAL.md). We use the exact integer functions [`GeneralThree.secondBound`](source/TwoSidedEntry.lean) and [`Superviber.lower`](GeneralBound.lean) throughout. Define

$$
g(n) = \frac{s^{14}}{s!}\big(A(n)-B(n)\big),\qquad
p(N) = 65+36\max\left(0,\left\lceil\frac{N-65}{36}\right\rceil\right).
$$

**Theorem 1.** For every integer $N\ge15$, the function $g$ has a unique minimum on $\{N,N+1,\ldots\}$ at $p(N)$. Consequently for every $n\ge N$,

$$
L(n)\ \ge\ A(n)\ \ge\ B(n)+
\left\lceil g(p(N))\frac{(n-1)!}{(n-1)^{14}}\right\rceil.
$$

The coefficient is optimal for this comparison because the two rightmost terms agree at $n=p(N)$. The proof leaves the values of $A$ unchanged. It gives a stronger uniform guarantee on their difference from $B$. The optimum for $L$ itself could be larger.

[Lean proof](LiftMin.lean) · [Calculator](lift.py) · [Exact return table](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/lift-lines.csv)

| Starting size $N$ | Unique minimizer | Best coefficient, approximate | Largest integer coefficient |
|---:|---:|---:|---:|
| 15–65 | 65 | 6314.648184 | 6314 |
| 66–101 | 101 | 6345.799910 | 6345 |
| 102–137 | 137 | 6367.721169 | 6367 |
| 138–173 | 173 | 6382.634693 | 6382 |
| 174–209 | 209 | 6393.256413 | 6393 |
| 1000 | 1001 | 6439.765750 | 6439 |

Use the exact coefficient or its floor in inequalities. A displayed decimal can round upward. Computing $g(p(N))$ needs two rounded fractions at a single size. The formula for $p(N)$ requires no search.

**Theorem 2.** Put $C=8\cdot3^{14}/77^2$ and $H=170C/77$. For $n\ge68$,

$$
g(n)\ \ge\ C-\frac Hs+\frac{290000}{s^2}.
$$

At every $n\equiv29\pmod{36}$ in this range,

$$
g(n)\ \le\ C-\frac Hs+\frac{500000}{s^2}.
$$

Thus the limit inferior of $g$ is $C\approx6453.660314$. In particular, 6453 is the largest eventual integer coefficient. For a rational $c$, the condition $g(n)\ge c$ for all sufficiently large $n$ is equivalent to $c<C$. For rational $h$, the eventual inequality $g(n)\ge C-h/s$ is equivalent to $h\ge H$. A positive multiple of $s!/s^{13}$ cannot be a lower bound for $A(n)-B(n)$ on any infinite tail. These conclusions concern the scale of the improvement between the two formulas. They do not resolve minimal superpermutation lengths at small sizes.

The quantitative statements are [Lift.estimate](LiftTail.lean), [Lift.threshold, Lift.second_threshold and Lift.exponent](LiftLimit.lean). The real limit inferior follows directly by squeezing on the displayed progression. The Lean statements use rational inequalities.

**Exact cutoff.** The coefficient 6453 works for every $n\ge N$ in the comparison of Theorem 1 if and only if $N\ge21522$. The [Lean proof](LiftCutoff.lean) shows $g(21521)<6453$ from the upper estimate and $g(21557)\ge6453$ from the unexpanded denominator in Section 2. Theorem 1 then covers every size from 21522 onward, including the 35 sizes before 21557.

The [integer cutoff table](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/lift-cutoffs.csv) gives the first valid starting size for each of the 140 targets from 6314 to 6453. Its intermediate entries are separate rational calculations in Python. On the minimizing progression, the principal term in Section 2 gives $g(n)$ within $2s^{14}/s!\le1/s^2$. For each of the 598 progression points from 65 through 21557 the two endpoints have the same floor. The script checks this before recording the first crossing of each integer. A second check clears the price denominators and computes both ceilings directly with integer division at every one of the 598 points, including the factorial at 21556. It compares the exact gain to both ends of the enclosure and reconstructs every crossing. No floating-point comparison is used.

## 1. A finite procedure for an unbounded permutation order

We first handle $n=3m+3$. In the notation of Note IV, put $b=2m(m+1)+m$, $c=2m(m+1)-2$. Write $r(m)$ for the order of the [exceptional pair](PeakReturn.lean) $HG^cHG^{b-1}$. Here $H$ denotes the cell permutation of Note IV only in this section.

**Theorem 3.** We have $r(4)=20$. For $m\ge5$ write $m=a+28t$ uniquely with $5\le a\le32$. Then

$$
r(m)=\operatorname{lcm}_{(u,v)\in E_a}(u+vt),\qquad |E_a|\le4.
$$

The [table](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/lift-lines.csv) gives the pairs. For every $m\ge4$, $r(m)\le(3m+2)^4$. This degree is attained on an infinite progression. Precisely,

$$
r(59+56k)=(15+14k)(17+16k)(32+30k)(49+46k),\qquad k\ge0.
$$

**Proof.** The [action on labels](LiftDef.lean) fixes 0. Every label above 12 maps to a smaller one. Hence the positive cycles meet the twelve labels $1,\ldots,12$. For each of these labels except 10, replacing $a$ by $a+28t$ raises its image by $84t$. The displaced points return to the original image in $7t$ steps of size 12 when the image is 2 modulo 3. The other images take $4t$ pairs of steps, each pair descending by 21. The [descent proof](LiftStride.lean) checks that every inserted point stays above 12. This exclusion matters because an early return would give an incorrect order.

Trace each small label to its first return at size $a$. Count the steps to get $u$, and add the extra rates 7, 8 or 0 to get $v$. After lifting we obtain the first return time $u+vt$. Duplicate pairs may be removed. The kernel checks the [28 finite cases](LiftTable.lean), including success of each trace within 100 steps, $u\le3a+2$ and $v\le84$. Hence each evaluated line is at most $3m+2$. Taking the least common multiple gives the [exact order and quartic estimate](LiftOrder.lean). For $a=31$ and $t=2k+1$ the four entries are pairwise coprime by the [Bézout identities](LiftPeak.lean). This proves the product formula.

## 2. Keeping the denominator in the comparison

In the branch $n=3m+2$, use the [return parameter](source/FrozenStatement.lean) $R$ and put

$$
Q=2m^2+4m,\quad d=R-1,\quad e=d-1/Q,\quad v=2m^2+2m-2,\quad
D(z)=(s^2-2s-2)z-2s .
$$

The old and new transfer slopes are $t=v-1/d$ and $u=v-1/e$. The coefficients multiplying $s!$ in the unrounded transfer differ by exactly

$$
\frac{(s-2)u-2}{D(u)}-\frac{(s-2)t-2}{D(t)}
=\frac{4(t-u)}{D(u)D(t)}
=\frac{4}{QdeD(u)D(t)}.
$$

Each endpoint penalty lies between zero and one. Rounding each expression up contributes less than one more unit. Thus the discrepancy between the principal difference and the difference of the rounded values is at most two. Since $R-2\le e\le d$, $v-1\le u\le t\le v$, and the denominators are positive, for $m\ge7$ the [two-sided comparison](LiftCompare.lean) gives

$$
\frac{4s!}{Q(R-1)^2D(v)^2}-2
\ \le\ A(n)-B(n)\ \le\
\frac{4s!}{Q(R-2)^2D(v-1)^2}+2.
$$

This preserves the dependence on $R$. From its six defining cases,

$$
36R\le (7m+3)(11m+3).
$$

For $m=12k+9$ the two factors in the least common multiple are $14k+11$ and $22k+17$. They are coprime because $(49k+35)(22k+17)-(77k+54)(14k+11)=1$. Thus equality holds, giving precisely $n=36k+29$. For $m\ge22$ outside this class the [improved estimate](LiftAway.lean) is $36R\le(7m+1)(11m+5)$. In the residue $m\equiv3\bmod12$ both least-common-multiple factors are even, which supplies the missing factor of two.

## 3. Polynomial estimates and the minimum

Let $P_j(x)=Cx^2-Hx+j$, $U(x)=P_{500000}(x)/x^2$ and $V(x)=P_{290000}(x)/x^2$. The constants come from matching the two highest powers after clearing the denominators in Section 2. The error bounds use exact arithmetic.

Write $W_+=Q(R-1)^2D(v)^2$ and $W_-=Q(R-2)^2D(v-1)^2$. For $m\ge22$ the [polynomial certificates](LiftSeries.lean) give $P_{290001}(s)W_+\le4s^{16}$ everywhere in this branch, and $4s^{16}\le P_{499999}(s)W_-$ when the large radius is attained. After substitution of the radius estimate and $m=x+22$, the differences have nonnegative coefficients in $x$. The inequality $2s^{16}\le s!$ for $s\ge30$ absorbs the two rounding units. This proves the claimed estimates for the strip branch.

In the other two branches the earlier gains are at least $6s!/(r(m)s^8)$ and $s!/(R_0^2s^6)$, respectively, with $4R_0\le s^2$. The quartic order estimate and the latter quadratic estimate each give $g(n)\ge6454$ for their applicable sizes $n\ge66$.

To identify the global minimum, [the finite and polynomial estimates](LiftEnvelope.lean) give $12633W_+\le8s^{14}$ for $m\ge6$, $m\ne21$. For $s\ge22$, $4s^{14}\le s!$, so this implies $g(n)\ge6316$ in the strip branch for $m\ge7$, $m\ne21$. Exact small cases and the other branches complete [the same inequality for all $n\ge15$ except 65](LiftGeneral.lean). At 65 the [two exact ceiling evaluations](LiftSharp.lean) give $6314<g(65)<6315$.

For the remaining tails, three strict comparisons suffice.

1. For $n\ge66$ off the progression, $g(n)>U(s+36)$. In the strip case the smaller radius gives $(s^2U(s+36)+2)W_+\le4s^{16}$ by [another polynomial check](LiftAway.lean). The spare unit after rounding gives strictness. In the other cases use $6454>C>U(s+36)$.
2. The function $U$ is nondecreasing on $[100,\infty)$, and $U(x)<V(y)$ whenever $x\ge100$ and $y\ge x+36$. These [two comparisons](LiftMin.lean) follow by clearing positive denominators and writing $x=100+a$, $y=x+36+b$ for the strict inequality, with $a,b\ge0$.
3. If $N>65$, then $p=p(N)\ge101$ and $N\le p\le N+35$. Any later member $n$ of the progression has $n\ge p+36$, so $g(p)\le U(p-1)<V(n-1)\le g(n)$. For any other $n\ge N$ we have $p-1\le n-1+36$, hence $g(p)\le U(p-1)\le U(n-1+36)<g(n)$.

Together with the unique minimum at 65 this proves Theorem 1.

## Reproduction


From the repository root, with [the pinned toolchain and replay utilities](README.md), run

```sh
lake build LiftCutoff
bash check-lift.sh
python3 -B lift.py --tail 66
python3 -B lift.py --order 59
python3 -B lift.py --table
python3 -B lift.py --cutoffs
python3 -B lift.py --check 1000
```

The tail example returns 101 and a coefficient of about 6345.799910. The order example returns 399840. The [Python check](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/lift-check.log) inverts explicit permutations and constructs the affine rows from first returns at quotient 0 and 1, separately from Lean’s trace calculation. It compares the evaluated orders with complete cycle decompositions and checks the tail formula by scanning the exact rational gains backwards. The infinite claims follow from the Lean development.

The build includes the cutoff corollaries. The additional export script targets the main theorems through `LiftMin`. The [fresh Lean kernel replay](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/lift-kernel.log) accepted that export. [NanoDa](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/lift-nanoda.log) independently checked all 28,549 declarations with zero errors. The [build and axiom report](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/lift-build.log) lists the principal statements. The proof uses the pinned upstream dependencies and the attribution in [NOTICE](NOTICE). The general comparison refers specifically to [Almanac entry 65](https://superpermutations.com/b/65). Nothing here establishes a priority claim over unpublished work or a globally shortest word.
