# A Power Saving for Exact Distance Preservers in Weighted Directed Graphs

Qian Peng and Peiwei Wu  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25700455)

[First released December 28, 2026](https://doi.org/10.5281/zenodo.25700456). The [December 31 expansion](https://doi.org/10.5281/zenodo.25855520) gives the diameter and entropy bounds. The [January 1, 2027 expansion](https://doi.org/10.5281/zenodo.25858808) (v1.2.0) adds Theorem A and Lemma A.1; v1.2.1 replaces the earlier v1.1.1 Lean archive with the full 15-statement Lean 4 formalization archive covering Theorem A, Lemma A.1, and statements 1–13.

## Bounds

Let $G$ be a directed multigraph on $n\ge 1$ vertices with nonnegative real arc lengths. Specify $p$ distinct ordered pairs. A preserver is a spanning subgraph with the same shortest-walk distances on those pairs, including $+\infty$ when a target is unreachable. Each bound below holds for the number $m$ of arcs in **every inclusion-minimal exact preserver**. Loops, parallel arcs, zero lengths and diagonal pairs are allowed. For $p=0$ we have $m=0$.

| Demand range | Bound on the number of arcs | Result |
| --- | --- | --- |
| $p\le K\sqrt n$, real $K\ge1$ | $m\le 2^{130}K n^{75/68}$ | Theorem A (1) |
| $1\le p\le n^2$ | $m\le 2^{130}nD$ | Theorem A (2) |
| $p\le n$ | $O(n+n^{2/3}p^{5/6}+n^{7/9}p^{2/3})$ | Theorem A (3) |
| $1\le p\le n^2$ | $m\le64\max\{n,(np)^{3/4},p\sqrt n\}$ | Theorem 1 (4) |
| $\sqrt n\le p\le n^2$ | $m\le8n\sqrt p\,\Delta^{-2\gamma}$ | Theorem 1 (5) |

For Theorem A, set $A_j=3-2^{1-j}$ and $B_j=5-(j+2)2^{1-j}$ for each positive integer $j$. Then

$$
D=\max\left\{1,\sup_{j\ge1}\left(\frac{p^{A_j}}{n}\right)^{1/B_j}\right\}.
$$

At $p=\sqrt n$ the fourth term attains the supremum and $D=n^{7/68}$. This gives the exponent $75/68$, saving $13/204$ over [Bodwin's weighted directed bound](https://doi.org/10.1137/19M123662X) at this demand size and $3/136$ over the $9/8$ exponent in (4). For $p=\Theta(n^a)$ with fixed $1/3<a<1$, even (3) saves a power over $(np)^{3/4}$.

Theorem 1 uses $\Delta=n/\sqrt p$ and $\gamma=2^{-65536}$. In particular, (5) gives $8n^{3/2-\gamma}$ at $p=n$. The saving at linear demand is asymptotic. The optimal exponent remains open.

## Reading the proof

- **Sections 2–3.** Assign each arc to the earliest chosen shortest path that uses it. Two paths read their common records in opposite orders. Measuring the roundtrip distance between their anchors bounds the span of later meetings and gives (4).
- **Section 4.** Group the paths in order of increasing anchor diameter. A cut leaves many labels on both sides at the same vertices. The earlier labels form disjoint triples. Holding one label fixed through two changes of partners gives many distinct vertices with that label. The later labels bound the total number of vertices in the same balls. Summing the multiplicity bound proves (1)–(3).
- **Sections 5–8.** Truncated relative entropy selects a distribution on paths. A cyclic coupling of three windows of switches restores the endpoints and preserves every aggregate arc load, contradicting uniqueness if (5) fails.
- **Sections 9–10.** The paper treats signed lengths, undirected edges, roundtrips, lower bounds, single failures and weighted matroid intersection.

## What is verified

The accompanying Zenodo and GitHub Release Lean 4 archive `weighted-directed-distance-preservers-75-68-lean4.tar.gz` covers the fifteen numbered results of the manuscript: **Theorem A** (`Preservers.multiscale`, including the $O(n^{75/68})$ bound and the general-demand bound $2^{130}nD$), **Lemma A.1** (`Preservers.multiplicity`), **Theorem 1** (`Preservers.full_pairs`, both the $O(n+(np)^{3/4})$ bound for $p\le n$ and the entropy bound), **Lemmas 2–9**, and **Corollaries 10–13**. The bounds in Theorems A and 1 hold simultaneously for every inclusion-minimal exact distance preserver in their common range. Its scope guide maps every statement to its Lean declaration and notes structural differences from the prose proof (such as ordered partner choices and finite comparison scales in the multiscale argument).

Because the archive uses a flat top-level directory layout, extract and verify it inside a dedicated subdirectory so it does not overwrite top-level repository files:

~~~sh
mkdir -p lean4 && tar -xzf weighted-directed-distance-preservers-75-68-lean4.tar.gz -C lean4 && (cd lean4 && shasum -a 256 -c SHA256SUMS && python3 -W error -IB audit.py && python3 -W error -IBO audit.py)
~~~

The companion script [verify.py](verify.py) is independent of Lean and tests finite models of the multiscale moves, nested-ball inequalities, ownership/anchor bounds, entropy constants, cyclic couplings, signed lengths, single failures, and matroid exchange cycles.

## Reproducing the finite checks

Run the following command with Python 3.8 or later. The program uses only the standard library and generates all inputs locally.

~~~sh
python3 -I -B -W error verify.py
~~~

The last line of a successful run is **PASS (finite checks only)**.

| Test | Coverage |
| --- | --- |
| Product and scale bounds | Partial sums through index 200, 2,628 parameter pairs in logarithmic coordinates, 30 rounding cases, 13,548 batch patterns and 697 scale profiles |
| Disjoint triples | 3,072 restrictions and bin schedules on five labels, complete triple systems, cascading deletions and six directed cube models. The two-move tests check 221,008 oriented keys in total, counting each choice of a fixed label within a key. |
| Nested balls | 90 transitions in cube products, with finite and infinite diameter thresholds. The examples use local thresholds and the elementary cubic bound from triple uniqueness. |
| Ownership and anchors | All 4,096 loopless unit digraphs on four labeled vertices and all 4,096 three-vertex digraphs with each nonloop arc absent or of length 0, 1 or 2. The two sets of checks use specified demand orders. Other inputs test ties, loops, parallel arcs, disconnected components and a bidirected path. |
| Minimality | All 4,096 combinations of a three-vertex loopless unit digraph and a subset of its six non-diagonal demands |
| Entropy and switches | Rational logarithm enclosures, the first 1,100 scales and the affine estimate for the tail, 16 clipping comparisons, two ordered contacts in both directions and 69 filtering tests |
| Cyclic coupling | All 4,096 triples in a 16-label example, the three pair marginals and 400 directed arc loads, including the unchanged gap |
| Signed lengths and failures | All 4,096 loopless three-vertex graphs with arcs absent or of length −1, 0 or 1, a multigraph with two negative-cycle components, 30,780 comparisons under a single failure and deletion tests on four pairs of binary matroids |

To compile the paper, run the following command in the same directory.

~~~sh
tectonic main.tex
~~~

The [checksums](SHA256SUMS.txt) cover the six non-dot release files (`CITATION.cff`, `LICENSE`, `README.md`, `main.pdf`, `main.tex`, `verify.py`); `.zenodo.json` and the companion release archive `weighted-directed-distance-preservers-75-68-lean4.tar.gz` are verified separately.

## AI Disclosure

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

## License

The preprint is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software carries the [MIT license](LICENSE).
