# A uniform improvement to the lower bound for superpermutations

Research note IV · 29 December 2026

## Result

Let $L(n)$ be the minimum length of a word containing every permutation of $n$ letters as a contiguous substring. Write $B_{65}(n)$ for the integer function `GeneralThree.secondBound` in the [bundled formalization](source/TwoSidedEntry.lean) of [Bucciotti’s bound 65](https://superpermutations.com/b/65). Put $s=n-1$. For every $n\ge 15$,

$$
L(n)\ \ge\ B_{65}(n)+\left\lceil\frac{s!}{2^{s+1}s^8}\right\rceil .
$$

The [Lean theorem](GeneralBound.lean) `Superviber.word_improvement` gives the rational inequality for each word. Both word length and the reference bound are integers, which gives the ceiling above. The theorem `Superviber.strict` checks strict improvement directly. The underlying function `Superviber.lower` gives stronger values than this simple corollary. The comparison is with a fixed published formula. Individual finite bounds may be stronger. No claim of global optimality or priority is made.

| n | Reference | Lower bound | Increase |
|---:|---:|---:|---:|
| 15 | 1,401,154,860,916 | 1,401,154,860,965 | 49 |
| 16 | 22,318,554,324,833 | 22,318,554,324,981 | 148 |
| 17 | 377,929,702,570,911 | 377,929,702,570,920 | 9 |
| 18 | 6,779,149,503,652,748 | 6,779,149,503,715,131 | 62,383 |
| 19 | 128,405,663,871,886,476 | 128,405,663,872,118,245 | 231,769 |
| 20 | 2,560,989,430,180,292,444 | 2,560,989,430,180,315,132 | 22,688 |

## How to compute the bound

The inherited transfer converts a chain inequality $2\sum x_i\le 2p+t(q-1)$ for $q$ chains into the integer bound

$$
s-2+(s+2)s!+
\left\lceil\frac{((s-2)t-2)s!-2t(s-1)-4p}{(s^2-2s-2)t-2s}\right\rceil .
$$

The proof uses the actual light segments of the overlap-path reduction. Each completed chain of length $x$ has normalization $HG^x$, with $G$ and $H$ defined in [ReturnMaps](source/SuperpermutationLowerBound/Refinement/ReturnMaps.lean). Products act right to left. An identity return inside a segment repeats a rotation class. We keep a final chunk outside the interior counts so the return has its required outgoing boundary.

### Multiples of three

Write $n=3m+3$, $m\ge4$, $T=2m(m+1)$, $b=T+m$, $c=T-2$. Put $r=\operatorname{ord}(HG^cHG^{b-1})$ and take

$$
p=b+3,\qquad t=b+c-1-\frac{f}{2r},
\qquad f=\begin{cases}1&m=4,\\2&m\ge5.\end{cases}
$$

For a chunk with $j$ chains of total length $x$, use score $(b+c-1)j-2x$. The previous directed collision excludes a maximal chain flanked on both sides by chains of length at least $m+2$. Reserve four units at a chunk ending with a chain of length at most $m+1$. The local inequalities in [Peak](Peak.lean) then give a payment of $f$ per interior chunk other than $A=(b-1,c)$, with an initial allowance of four. In particular, the only possible long unpaid stretch is a run of this single pair.

A run of $r$ copies of $A$ returns to the identity. If there are $k$ interior chunks and $j$ marked chunks, then $k+1\le r(j+1)$. There are at most $2(k+1)$ chains including the final chunk. Its score is at least $-m-3$. Combining the inequalities gives the prices above. [PeakCompare](PeakCompare.lean) proves an integer gain of at least $6s!/(rs^8)$. The cycle lengths give $r\le2^{s+1}$, and the first two orders are 20 and 24.

### Two modulo three

Write $n=3m+2$, $m\ge5$. Set $b=m(2m+1)-1$, $c=m-1$, and let $R$ be [returnOne](source/FrozenStatement.lean). Put $Q=m(2m+1)+3m$ and $D=R-1-1/Q$. Use

$$
p=b+1+\frac{9}{2D},\qquad t=b+c-\frac1D.
$$

The efficient pair is $E=(b,c)$. Unit losses have type $A=(b-1,c)$ or $B=(b,c-1)$. The [shortened collision](StripCollision.lean) rules out $AE^{R-2}BE$. Removing the leading cell from an earlier exclusion preserves the two conflicting slots. The [cycle certificates](StripCycles.lean) give return exponents $m(2m+1)$ and $3m$ for the blocks $E^{R-2}A$ and $E^{R-2}B$, respectively.

Group consecutive efficient pairs with their following gap. Call a block regular if it has exactly $R-2$ efficient pairs and a unit gap. In a consecutive string of regular blocks, discard the last one so a successor is available. The shortened collision forces every remaining B-type block before every remaining A-type block. The return exponents now force fewer than $Q$ regular blocks even with the discarded block restored.

The [stability estimate](StripCount.lean) bounds the number of efficient pairs plus the number of irregular blocks by $(R-2)(L+1)+4$, where $L$ is total interior loss. This pays for the irregular blocks that must interrupt long regular intervals. The [count](StripLedger.lean) yields at most $D(L+1)+5$ chunks including the endpoint. [StripCompare](StripCompare.lean) proves a gain of at least $240s!/s^{14}$ for $m\ge6$. At $m=5$, direct Lean arithmetic gives nine.

### One modulo three

For $n\ge19$ keep the maximum of the bounds from notes I and II wherever both apply. Note I already gives a gain of at least $s!/(R^2s^6)$ with $4R\le s^2$.

At $n=16$, let $P=(8,9)^6(8)$ as a sequence of chain lengths. The [certificate](Sixteen.lean) excludes six copies followed by $(8,9,8)$. The colliding slots are $(0,1,1)$ and $(677,0,0)$ in zero-based cell, row and offset coordinates. This uses 685 completed cells. Within a joined group, six full pieces of length 13 force the next piece to have length at most two. Interior nonfull pieces have length at most 11. Thus six pieces cost at most 76 in total length, or the seventh is short enough to pay for the excess. Including both ends gives $6\sum \ell_i\le76k+16$ for $k$ pieces. The corresponding prices are $809/76$ and $643/38$. [SixteenBound](SixteenBound.lean) checks the improvement of 148.

## Reproduction

From the repository root, with the pinned Lean and mathlib versions, run

```sh
lake exe cache get
lake build GeneralBound
bash check-general.sh
python3 -B general.py --n 16
python3 -B general.py --through 500 --quiet
sha256sum -c --quiet SHA256SUMS
```

The replay script expects the export and checker executables described in the [repository instructions](README.md). The local build used the pinned dependency archives and a warm mathlib cache. The recorded source-kind warning comes from the local archive paths. The [Python check](general.py) computes exact rational prices, checks the slot witnesses and return permutations, and compares the rounded bounds. It uses the inverse-coordinate convention in verify.py. See the [sample data](https://github.com/avaisdav/permutation-superviber/blob/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5/verification/general.csv). The finite check and the proof for arbitrary sizes serve different purposes.

The graph reduction, chain encoding, transfer and prior exclusions come from the work credited in [NOTICE](NOTICE). The new parts are the single unpaid pair argument, the near-full strip calculation, the shortened 16-letter certificate, and their quantitative combination. The proof uses only the standard Lean axioms listed in nanoda.json.
