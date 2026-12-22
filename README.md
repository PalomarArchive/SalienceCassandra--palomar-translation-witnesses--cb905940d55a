# Sharp binary witnesses for translates of subgroup unions

**When can negative answers reduce the number of probes needed to recognize a periodic pattern?**

For two incomparable subgroups H and K of an abelian group, we classify the minimum number of binary membership tests that certify a translate of their union. The minimum is one, two or three according to the two indices over the intersection and whether H+K fills the ambient group. A second criterion for subsets with local translation symmetries yields an exact three-test result for the union of the multiples of 20, 24, 36 and 45 in the integers.

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Formal statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

## Why this question matters

Witness sets describe which coordinates identify one reference among all translates. A full three-by-three grid and the same axes embedded in a larger ambient group have different minimum witness sizes. A proof that uses only positive tests would miss this change. The classification covers infinite groups as well as finite ones.

Write P for H intersect K, a and b for the numbers of P-cosets in H and K. Three hits at zero and one point exclusive to each subgroup suffice. In the quotient, the union is the pair of axes inside the grid (H+K)/P. A hit and a miss can pin down a side of size two. On a full three-by-three grid two misses exclude every nonzero displacement. In all larger cases with both sides of size at least three a matching nonperiod displacement survives each pair.

For a pattern containing additional families, Theorems 4 and 5 use subgroup containment to force a period and translation-invariant subsets to preserve a mixed pair of answers. The arithmetic example starts with forty possible hits in a period cell. Testing 45 leaves eight, and testing 24 leaves one. The proof works without a table of all pairs.

## Claims compared

**Theorem 1** · [`TwoSubgroup.three_tests`](Solution.lean)

For x in H outside K and y in K outside H, three hits at 0, x and y characterize the shifts in P, which are precisely all periods.

**Theorem 2** · [`TwoSubgroup.sharp_three`](Solution.lean)

Every pair admits a nonperiod match exactly when both quotient sides have at least three elements and either one has at least four or the subgroup sum is proper. The predicates three and four give explicit distinct representatives, including zero.

**Theorem 3** · [`TwoSubgroup.one_test`](Solution.lean)

A single test works exactly for the full two-by-two grid. Together with the preceding two equivalences, the remaining cases have minimum two.

**Theorem 4** · [`GuardedPattern.alignment`](Solution.lean)

Assume H and K lie inside S, every element of their intersection P is a period, x lies in H and y in K. A subgroup contains S outside H but excludes x. For each z in S outside K a subgroup contains H and z but excludes y. The hits at 0, x, y then characterize P and so do all-position agreements.

**Theorem 5** · [`GuardedPattern.minimal`](Solution.lean)

In addition, require closure under negation and doubling, a symmetric pair of misses around each miss at a displacement outside P, and a local condition at each hit. The hit must lie in a subset T of S invariant under a step a with a and twice a outside P. All hits outside T must lie in a subgroup excluding a. Under these assumptions every two tests admit a nonperiod match.

**Theorem 6** · [`GuardedPattern.crossing_model`](Solution.lean)

For the four families of multiples, the period subgroup consists of multiples of 360, the probes 0, 45, 24 suffice, and every pair of integer probes permits a false match.

## Scope

The first three statements assume H and K each have an element outside the other. For the next two theorems the set S is an arbitrary subset of an abelian group satisfying the exact algebraic hypotheses below. The reference answers are known, and the observer tests a common translation. All pairs of locations include repeated probes.

The last statement concerns all integer shifts and integer locations for a periodic index pattern. It does not reprove the geometric reduction for real positions, the real-valued score or the entire earlier result. The general criterion is sufficient, whereas the classification is exact for two incomparable subgroups. No minimum for simultaneous identification of every translate by one fixed code is asserted.

## Sources and production

- Three binary observations certify four-arm spiral alignment (README crossing indices and Solution.lean, valid, sieve and two_bits_fail). The motivating arithmetic pattern and reference probes come from this earlier geometric work. The present paper develops a group classification, a separate general criterion and an integer proof using both hits and misses.

- Witness sets for families of binary vectors (Journal of Combinatorial Theory A 73 (1996), 376–380). Source for the witness-set question for finite binary families.

Cassandra Gustafson directed this research through natural language. OpenAI models generated the mathematical arguments, examples, Lean statements and proofs, and manuscript text. Earlier conversations used ChatGPT, with exact model versions not fully recorded. No independent human peer review or claim of historical priority.

## Checking this project

The repository root is the Lean project. With the pinned Lean 4.37.1 toolchain and Mathlib v4.37.1, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

Fetching the cache is optional. Use a supported Linux environment with bubblewrap for the sandboxed comparison. [Comparator](comparator.json) names the specific results. Only the statement file uses deliberate proof placeholders. The solution is independent of that file and has no proof holes. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The comparison covers the declarations selected above. It does not certify the prose, prior experiments or priority.

The source manuscript is self-contained. Run `pdflatex paper.tex` twice to regenerate it. [Apache License 2.0](LICENSE).
