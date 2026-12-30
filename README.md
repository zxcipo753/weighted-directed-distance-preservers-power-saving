# A Power Saving for Exact Distance Preservers in Weighted Directed Graphs

Qian Peng and Peiwei Wu · First released December 28, 2026

Corresponding author — Qian Peng (qianpeng@student.unimelb.edu.au)

**Read `main.tex` for the current manuscript.** The file `published.pdf` is
the unchanged [published PDF](https://doi.org/10.5281/zenodo.25704866).
It covers the middle range. The expanded source has no corresponding PDF
in this directory.

## Result

Let a directed graph on $n$ vertices have nonnegative real arc lengths
and let $p$ be the number of specified ordered pairs. Every
inclusion-minimal spanning subgraph preserving their distances exactly
has, for an absolute $\gamma>0$,

$$
O\!\left(n+\min\{n^{2/3}p,\ n^{1-\gamma}p^{(1+\gamma)/2}\}\right)
$$

arcs. The bound includes parallel arcs, zero lengths, loops and
unreachable pairs. For $p>0$ the second term saves a factor
$(n/\sqrt p)^\gamma$ over $n\sqrt p$. For $p=n$ the upper bound is
$O(n^{3/2-\gamma/2})$ and the known lower bound is $\Omega(n^{4/3})$.
The exponent saving is extremely small.

Two vertices at which walks switch between paths, in a fixed order,
determine at most one intermediate list of newly acquired arcs.
This limits the concentration of the distribution after two switches.
The remaining switches can then be scheduled using only $n/\sqrt p$.

## Scope of the editions

The [first release](https://doi.org/10.5281/zenodo.25700456) established
Theorem 1 for $n^{1/2}\le p\le n^{3/2}$. Its bound is
$3n^{1-\epsilon}\sqrt p$ for sufficiently large $n$ and
$O(n^{1-\epsilon}\sqrt p)$ at all orders, with
$\epsilon=2^{-7200(2^{1142}+1)}/24$. Two applications give the
roundtrip bound with coefficient 6 for the specified unordered pairs.
The [second deposit](https://doi.org/10.5281/zenodo.25704866) added
the formal companion.

The expanded source retains results 1–9 and adds Theorem A for all
demand counts. A tangent estimate strengthens the middle-range bound,
and a single maximization selects paths for all four windows.
Corollary 10 handles one ordered pair after any one arc or nonterminal
vertex failure in the same subgraph. Corollary 11 treats weighted
matroid intersection and rooted spanning arborescences after one
deletion, using [Liu's exchange graph](https://hexagonmath.org/2611.00665v1).
All these bounds concern size. No time or oracle guarantee is claimed.

## Formal companion

The archive `weighted-directed-preservers-lean4.tar` contains the Lean 4
proofs of Theorem 1, Corollary 2, Proposition 3 and Lemmas 4–9.
Theorem A, the stronger tangent estimate and Corollaries 10–11 have
analytic proofs only. The formal proof of the rerouting contradiction
uses vertex potentials. The main declarations are `DP.main`,
`DP.corollary_two` and `DP.proposition_three`.

Check the outer manifest with `shasum -a 256 -c SHA256SUMS.txt`.
Extract the archive into an empty directory, check
`shasum -a 256 -c SHA256SUMS` there and see its `SCOPE.md` and `README.md`.
Its `manuscript.sha256` identifies the accompanying source. The proof
inputs, export and recorded runs are unchanged from the second deposit.
Their original manuscript reference is retained in `verification.json`.

## Reproduction

The bibliography and figure are part of `main.tex`. The finite checks
use Python 3.9 or later, the standard library and enabled assertions.
Run from this directory.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

The script checks tie breaking, ownership and distances on small
directed graphs. It compares restriction inequalities with directed
dyadic bounds and resolves overlaps by exact radical cancellation
or increased precision. It also tests selection, pruning, ordered
contacts, reversed products and arc loads on abstract walks. Separate
checks compare a single subgraph with the original graph under each
failure and enumerate common bases of small binary matroids against
exchange cycles. Some tests use rescaled parameters. The general
bounds follow from the proofs in the manuscript.

## Citation and license

`CITATION.cff` describes the verification software and `.zenodo.json`
describes the preprint. The license is
[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
