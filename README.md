# Earlier collisions in superpermutation paths

[Research note VI](CROSS.md) · [Submission theorem](AlmanacSolution.lean) · [Proof and comparison](CrossGeneral.lean) · [All six notes](https://github.com/avaisdav/permutation-superviber/tree/83dcd52d460e8c367811c0d89f2adeca0ba0dfc5)

This branch presents one custom lower bound for review. Every word containing all permutations of $n$ symbols as consecutive substrings has length at least $C(n)$, defined by `Cross.lowerAll`. With $s=n-1$ and $B_{65}$ denoting [Bruno Bucciotti's three-branch bound](https://superpermutations.com/b/65), for every $n\ge15$ we obtain

$$
C(n)\ge B_{65}(n)+\left\lceil 3004\,s!/s^{13}\right\rceil.
$$

The improvement concerns the remainder beyond the same leading factorial terms. For example, at 17 symbols, the bound rises from 377,929,702,570,911 to 377,929,702,570,966. The proof identifies two positions that would repeat a permutation before a full block returns. It uses these earlier collisions to limit runs in the path. This comparison does not determine the exact minimum.

## Reviewing the proof

The entry theorem imports `Cross.all_words`. The comparison with `GeneralThree.secondBound` is in `Cross.sharp` and the rounded inequality for words is `Cross.integer_word`. The examples concern the full bound $C$, which can exceed the simpler displayed guarantee.

```sh
lake build AlmanacSolution
printf 'import AlmanacSolution\n#print axioms AlmanacSubmission.earlier_collisions\n' > AuditEntry.lean
lake env lean AuditEntry.lean
python3 -B cross.py 17
python3 -B cross.py --check 1000
```

The Python checks cover finite instances. The universal result rests on the Lean development. This branch packages the proof for review and does not imply acceptance by the Almanac.

## Credit

Project by [@avaisdav](https://github.com/avaisdav). The arguments, Lean code and write-up were developed with OpenAI ChatGPT. The proof builds on Bruno Bucciotti's [Haruhi_problem](https://github.com/Whov/Haruhi_problem/tree/d02b43bac4d60f4e546e176a00d728bef137ea7a) and prior work by Jaehun Jung, Jay Pantone, Jakub Halfar and others. See [NOTICE](NOTICE), [licenses](licenses/) and the [source inventory](verification/source-provenance.tsv). The Almanac entry files use Jay Pantone's [batch scaffold, version 5](https://superpermutations.com/lean/batch-scaffold.zip).
