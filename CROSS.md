# Earlier collisions in superpermutation paths

Research note VI · 30 December 2026

## Result

Let $L(n)$ be the minimum length of a word containing each permutation of $n$ letters as a contiguous substring. Write $s=n-1$, let $B(n)$ be [Bucciotti’s Almanac bound 65](https://superpermutations.com/b/65) and let $A(n)$ be [Note IV’s bound](GENERAL.md). The exact reference functions are `GeneralThree.secondBound` and `Superviber.lower`.

For every $n\ge15$,

$$
L(n)\ge C(n)\ge B(n)+\left\lceil\kappa\frac{s!}{s^{13}}\right\rceil,\qquad
\kappa=\frac{11372113737591138902258}{3784415134680984375}=3004.98579909357\ldots
$$

Here $C$ is [Cross.lowerAll](CrossGeneral.lean). The normalized difference $(C(n)-B(n))s^{13}/s!$ has a **unique minimum at 29**. At every other size in this range it is at least 3005. Thus 3004 is the largest integer coefficient for this comparison. Optimality of the actual word length remains open wherever it was open before. The simpler coefficient 3004 improves the unrounded bonus of Note V by the factor $3004s/6314$.

| Letters | Bound $C$ | Gain over Note IV | Gain over bound 65 |
|---:|---:|---:|---:|
| 17 | 377929702570966 | 46 | 55 |
| 20 | 2560989430180474688 | 159556 | 182244 |
| 23 | 27027341914077580397115 | 18994402 | 21177597 |
| 29 | 9157569217692330005465038007846 | 130234645228546 | 140905789878847 |

## Strict improvement on an entire residue class

For every $m\ge5$ and $n=3m+2$, the gain over bound 65 **more than doubles** relative to Note IV.

$$
C(n)-B(n)>2(A(n)-B(n)).
$$

[CrossDouble](CrossDouble.lean) proves this for the two strip formulas. The previous strip equals $A(n)$ here by the maximum in Note IV and its comparison with the baseline. For $m\ge7$, substituting $m=7+x$ and $R=9+y$ gives a polynomial with nonnegative coefficients showing that the old lower denominator estimate is at least four times the new upper estimate. The rounding bounds below then give the claim, with 5, 6 and 9 evaluated directly.

## The two witnesses

Use the block-aligned light segments and chain decomposition in [Note IV](GENERAL.md). Fix $n=3m+2$, $m\ge5$, and put $b=m(2m+1)-1$, $c=m-1$. Denote the two-chain blocks $(b,c),(b-1,c),(b,c-1)$ by $E,A,B'$ respectively. Let $R$ be the existing return parameter `returnOne m` for $E$ and $N=E^{R-2}$. A full return of a block permutation suffices to exclude a run. We can stop earlier when two slots inside different blocks represent the same permutation. In particular, both

$$
(NA)^{m+1}\qquad\text{and}\qquad(NB')^5
$$

are forbidden factors. The slots are internal to the permutation path. These exclusions concern its encoded deficit string. They impose no blanket ban on repeated substrings in the input word.

The following coordinates use the inverse maps in [cross.py](cross.py) and the slot convention of [verify.py](verify.py). A triple $(x,r,j)$ denotes the cell offset in the first chain, row, and within-row offset. Lean uses $r-1$ for its positive-row parameter.

* **First collision.** Take $k=\lfloor(m-1)/2\rfloor$, $x=k-1$ and $y=x+m(m+(m\bmod 2))$. Compare $(x,3k+3,0)$ with $(y,3k+1,2)$ in the first and last $A$. For odd $m$, exchange the triples. The intervening map from the start of the first $A$ to the start of the last is represented by $(AN)^m$. With Lean’s left action, $G$ denotes the cell step, $H$ the separator, $F$ the efficient pair permutation, and $J=(1\ 3)$. [CrossPower](CrossPower.lean) proves $(FG)^m=JG^{m^2}J$. [CrossFrame](CrossFrame.lean) converts the inverse normalization to $GJG^{m^2}JG^{-1}$ and uses the slot identities of [CrossSlots](CrossSlots.lean).
* **Second collision.** In the first $B'$ take $(2m-2,3m-5,0)$. In the first $E$ of the fifth $N$ take $(0,1,0)$. The intervening block map is $(B'N)^3B'$. Its inverse normalization is $F^{-2}(FK)^4$, where $K=HGH^{-1}$. [CrossCoord](CrossCoord.lean) checks equality coordinate by coordinate. At $m=5$ there are 17 positions. For larger $m$ there are 14 initial positions, five final positions and three residue cases for the middle.

[CrossHit](CrossHit.lean) applies the existing slot detector to the distinct occurrences. [CrossA](CrossA.lean) and [CrossB](CrossB.lean) implement the exclusions. The second uses the coordinate equality explicitly in [CrossBound](CrossBound.lean).

## From excluded runs to lengths

The counting lemma `Strip.ledger` charges defects in the greedy decomposition. It takes the **sum** of the two forbidden run lengths. Note IV used $2m^2+4m$. The witnesses give $Q=m+6$. Set

$$
D=R-1-1/Q,\quad p=b+1+9/(2D),\quad t=b+c-1/D.
$$

For $n=3m+2$ with $m\ge5$, take $C(n)$ to be the maximum of $A(n)$ and

$$
n+(n+1)s!-3+
\left\lceil\frac{t((s-2)s!-2(s-1))-2s!-4p}{(s^2-2s-2)t-2s}\right\rceil.
$$

Elsewhere $C=A$. [CrossBound](CrossBound.lean) proves the transfer all the way to arbitrary words. The maximum retains the old estimate automatically.

To compare the ceilings, put $d(s,u)=(s^2-2s-2)u-2s$ and $U=Q(R-1)^2d(s,b+c)^2$. For $m\ge7$, [CrossCompare](CrossCompare.lean) bounds the new branch minus $B(n)$ below by $4s!/U-2$. The linear $Q$ saves one power of $s$. [CrossEnvelope](CrossEnvelope.lean) proves $6011U\le8s^{13}$ for $m\ne9$ in this range by the old return estimate, a polynomial inequality at $m\ge10$, and direct checks for 7 and 8. Since $s!/s^{13}\ge4$ here, the rounding allowance costs at most half a unit of the normalized coefficient. [CrossExamples](CrossExamples.lean) handles 5, 6 and 9 with exact ceilings.

For the $3m+3$ branch, [CrossPeak](CrossPeak.lean) bounds the return order by $6s^5/3005$ using at most three affine factors except on one progression, where it bounds the product of all four directly. For $3m+1$ the quadratic return estimate of the earlier argument suffices, with 16 evaluated separately. [CrossGeneral](CrossGeneral.lean) assembles these cases and proves the sharp comparison and the integer word bound.

## Reproduction

Run the following from the repository root with the pinned Lean toolchain and dependencies.

```sh
lake build CrossDouble
bash check-cross.sh
python3 -B cross.py 29
python3 -B cross.py --check 1000
```

The script exports the listed declarations for Lean's checker and Nanoda. The Python calculation uses exact fractions and checks both slot identities without constructing the full word. The finite calculation serves as a cross-check. The universal claims rest on the Lean proof. This note makes no priority claim against unpublished or independently developed results.
