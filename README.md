# A Power Saving for Exact Distance Preservers in Weighted Directed Graphs

Qian Peng and Peiwei Wu · Version 1.0.1 · December 28, 2026

## Result and scope

For an $n$-vertex directed graph with nonnegative real arc lengths and
$n^{1/2}\le p\le n^{3/2}$ specified ordered vertex pairs, the paper proves
an exact preserver bound of

$$
3n^{1-\epsilon}\sqrt p,\qquad
\epsilon=\frac{2^{-7200(2^{1142}+1)}}{24}.
$$

The coefficient 3 holds for all sufficiently large $n$, uniformly in $p$.
The bound for all orders in this range is $O(n^{1-\epsilon}\sqrt p)$.
The preserver is a spanning subgraph with unchanged arc lengths. It preserves
unreachable pairs at infinite distance. Parallel arcs and zero lengths are
allowed.

The exponent improves on the Coppersmith–Elkin $O(n\sqrt p)$ bound
throughout this range. At $p=n$ the bound is $O(n^{3/2-\epsilon})$.
The saving is asymptotic and the explicit exponent is very small. The
paper makes no claim of optimality or of a running time bound. The
[Green-Maimon and Parter preprint](https://arxiv.org/abs/2612.23379)
concerns unweighted undirected graphs.

For $p$ specified unordered pairs in the same range, applying the result in
both directions gives exact roundtrip distances with at most
$6n^{1-\epsilon}\sqrt p$ arcs for sufficiently large $n$. This corollary
covers only the specified pairs. It gives no all-pairs roundtrip guarantee.

## Lean 4 formalization

The attached `weighted-directed-preservers-lean4.tar` contains proofs of
all nine numbered results. Check `sha256sum -c SHA256SUMS.txt` with all
release files present. Extract the archive into an empty directory, run
`sha256sum -c SHA256SUMS` there, then read `README.md` and `SCOPE.md`.
The main declarations are `DP.main`, `DP.corollary_two` and
`DP.proposition_three`. The last proof uses vertex potentials in place of
conditional walk sampling. The Python checks below are separate.

The source hash in `verification.json` refers to the original manuscript
[version 1.0.0](https://doi.org/10.5281/zenodo.25700456). This release
adds the formalization note and updates the disclosure. The numbered
statements are unchanged.

## Reproduction

Run the commands below from the directory containing `main.tex` and
`verify.py`. The script uses Python 3.9 or later and the standard library.
Assertions must be enabled. It reads no input files and writes only to
standard output on success.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

A successful run ends with `All finite checks passed.` followed by a
pointer to the proof. From the parent directory the equivalent command is
`OMP_NUM_THREADS=1 python3 -IB -W error deliverable/verify.py`.

To compile the self-contained manuscript with Tectonic, use a temporary
directory. Tectonic needs its standard TeX bundle, which can be cached
in advance for offline builds. The bibliography is part of `main.tex`.

```sh
build_dir=$(mktemp -d)
cp main.tex "$build_dir/main.tex"
cmp main.tex "$build_dir/main.tex" &&
  (cd "$build_dir" && tectonic --keep-logs --keep-intermediates main.tex)
printf 'Build directory %s\n' "$build_dir"
```

The PDF, log and intermediate files stay in the temporary directory.

## What the checks establish

- The graph tests cover all 4,096 loopless three-vertex digraphs with each
  arc absent or of weight 0, 1 or 2, all 4,096 loopless four-vertex
  supports with one weighting per support, and 160 sampled multigraphs.
  They check tie breaking, subpath consistency, ownership and distances.
- With the finite test value $\delta=1/32$, the script checks 19,380
  restriction inequalities and 40 fixed incidence families on six vertices.
  For each family it certifies a maximizer among all 63 nonempty vertex
  subsets. There are 2,480 competing subsets in total, including 20 exact
  ties, and 232 subsequent restriction comparisons, including 80 equalities.
- A lower estimate only nominates a candidate. To certify an inequality,
  the script compares an upper bound on the left with a lower bound on
  the right. Integer square roots provide dyadic bounds for 32nd roots.
  Overlap triggers exact cancellation of rational multiples of common
  radicals or increased precision. An unresolved comparison stops the run.
- Further tests cover interval counts, selection, deletion, small sets,
  contraction under the escape hypothesis, time reversal and coupling.
  An abstract incidence example restores 490 arc loads over 117,649 walks.
  It tests the routing identities without assuming shortest-path realizability.

The finite checks use some rescaled parameters. They neither instantiate
the asymptotic size threshold nor prove the general theorem. The complete
argument is in `main.tex`.

## Citation and license

`CITATION.cff` describes the verification software. `.zenodo.json`
describes the preprint. This release is licensed under
[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
