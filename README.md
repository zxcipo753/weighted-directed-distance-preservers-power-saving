# A Power Saving for Exact Distance Preservers in Weighted Directed Graphs

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

First released December 28, 2026 · Expanded December 31, 2026

[Manuscript source](main.tex) · [Verification program](verify.py) · [Citation](CITATION.cff) · [Zenodo record for all versions](https://doi.org/10.5281/zenodo.25700455)

## Bounds

Let $p$ distinct ordered pairs be specified in an $n$-vertex digraph with nonnegative real arc lengths. Every inclusion-minimal spanning subgraph preserving their distances exactly satisfies both applicable bounds below. Unreachable pairs, zero lengths, loops and parallel arcs are allowed.

| Number of pairs | Upper bound on arcs | Example |
| --- | --- | --- |
| $1\le p\le n$ | $O(n+(np)^{3/4})$ | $O(n^{9/8})$ at $p=\lfloor\sqrt n\rfloor$ |
| $\sqrt n\le p\le n^2$ | $O(n\sqrt p / D^{2\gamma})$ | $O(n^{3/2-\gamma})$ at $p=n$ |

Here $D=n/\sqrt p$ and $\gamma=2^{-65536}$. The exponent on $D$ is $2\gamma=2^{-65535}$. Since $D\ge1$, this also gives $O(n^{1-\gamma}p^{(1+\gamma)/2})$. The gain at linear demand is asymptotic. The optimal exponent there remains open.

The first proof gives the finite bound $64\max\{n,(np)^{3/4},p\sqrt n\}$ for every pair count. For $p\le n$ its last term is at most $(np)^{3/4}$. For $p=\Theta(n^a)$ with $1/3<a<1$, the gain in the exponent over Bodwin's weighted directed bound is $(3a-1)/12$. In unit-length digraphs the gain over the Hoppenworth–Xu–Xu bound is $(1-a)/12$ before logarithmic factors.

## Reading the proofs

- Sections 2 and 3 assign each arc to its earliest selected path. Two paths see their shared records in opposite orders. Comparing the two routes from nearby anchors bounds the roundtrip diameter of subsequent meetings. A shorter interval of meetings then contradicts the choice of anchors.
- Sections 4–7 select a path distribution by truncated relative entropy. Two contacts limit the concentration from a single starting path. A cyclic coupling across three windows restores each demand and every aggregate arc load. All switches remain in the walks, including those discarded when estimating concentration.
- Sections 8 and 9 treat arbitrary real lengths with extended walk distances, undirected graphs, roundtrips, the lower-bound gap, and applications to single failures and weighted matroid intersection.

The [first release](https://doi.org/10.5281/zenodo.25700456) and the [preceding deposit](https://doi.org/10.5281/zenodo.25704866) give a fixed power saving in the middle range. At $p=n$ the earlier explicit saving on the exponent of $n$ was $2^{-7200(2^{1142}+1)}/24$. The expansion gives the sparse bound and replaces that saving by $2^{-65536}$. The manuscript contains the proofs in full.

## Reproducing the finite checks

From this directory, run the following command with Python 3.9 or later.

~~~sh
python3 -I -B -W error verify.py
~~~

The program uses only the Python standard library, with assertions enabled. It needs no data files, network access or build step. All numerical comparisons use integers or rational numbers. A successful run ends with **PASS (finite checks only)**.

| Check | Scope |
| --- | --- |
| Constants | Exponent identities, rational enclosures for the logarithms, the first 1,100 scales, and the affine inequality for every larger scale |
| Ownership and diameter | All 4,096 loopless labeled unit digraphs on four vertices and all 4,096 loopless three-vertex graphs with each arc absent or of length 0, 1 or 2, using specified demand orders. A bidirected spine brings the total to 1,207 same-side anchor tests. |
| Ties and roundtrips | 160 seeded multigraphs and one example with tied parallel arcs, a loop and an unreachable vertex |
| Selection and switches | Rescaled restriction examples, 16 clipped entropy comparisons, completion under a density cap, cascading deletions across two intervals, two ordered contacts in both directions and 69 one-step filtering tests |
| Cyclic coupling | A 16-label layered example with tied routes. All 4,096 triples, three pair marginals and 400 directed arc loads are checked, including the unchanged gap. |
| Signed distances | All 4,096 loopless three-vertex graphs with arcs absent or of length −1, 0 or 1, plus a multigraph with two negative-cycle components |
| Single failures | 30,780 distance comparisons and exhaustive deletion and cost tests on four selected pairs of binary matroids |

The general diameter argument, entropy selection, distribution bounds and rerouting contradiction are proved in the manuscript and formalized in the accompanying Lean 4 archive. The finite tests do not exhaust demand families or prove the asymptotic results.

## Lean 4 formalization

The accompanying release archive `weighted-directed-distance-preservers-power-saving-lean4-v111.tar.gz` formalizes the numbered theorem, eight lemmas, and four corollaries of the manuscript (Theorem 1, Lemmas 2–9, and Corollaries 10–13) under the namespace `Preservers`, using Lean 4.35.0 and Mathlib. Its `SCOPE.md` maps each numbered result to its Lean declarations and records the verification boundary: Corollary 13 is proved in Lean by a direct exchange argument in place of the manuscript's polyhedral decomposition, and the unnumbered literature discussion, the separate undirected remark, the finite Python checks in `verify.py`, and the polyhedral proof variant lie outside the formalized scope.

Because the archive unpacks directly into the current directory, extract it into a fresh subdirectory before checking its checksums and stored audit:

~~~sh
mkdir -p lean4 && tar -xzf weighted-directed-distance-preservers-power-saving-lean4-v111.tar.gz -C lean4 && (cd lean4 && shasum -a 256 -c SHA256SUMS && python3 -W error -IB audit.py && python3 -W error -IBO audit.py)
~~~

Running `bash replay.sh` inside a working copy reproduces a full Lean 4.35.0 kernel and Nanoda check from source.

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
