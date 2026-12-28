# A Power Saving for Exact Distance Preservers in Weighted Directed Graphs

**Qian Peng and Peiwei Wu**

Qian Peng (<qianpeng@student.unimelb.edu.au>) is the sole corresponding author and responsible maintainer.

[Zenodo v1.0.1](https://doi.org/10.5281/zenodo.25704866) · [All versions](https://doi.org/10.5281/zenodo.25700455) · [Challenge](PreserverChallenge.lean) · [Solution](PreserverSolution.lean)

How few arcs suffice to preserve the distances of $p$ specified ordered
pairs? Consider a finite directed graph with $n\ge 1$ vertices and nonnegative
real arc lengths. For $\sqrt n\le p\le n^{3/2}$ and $n\ge n_0$, a spanning
subgraph with at most $3n^{1-\epsilon}\sqrt p$ arcs preserves every requested
distance exactly, including infinity. At **$p=n$** this lowers the classical
upper exponent from $3/2$ to $3/2-\epsilon$.

An extremal inequality for the heads of arcs assigned to shortest paths
gives this bound. The same
exponent and cutoff also give a bound of $6n^{1-\epsilon}\sqrt p$ arcs for
roundtrip sums on $p$ specified unordered pairs in the same range.

## The exponent and the cutoff

The proof chooses $M=2^{1142}$, $s=2^{-300(M+1)}$, $\delta=s^{24}$ and

$$
\epsilon=\frac{\delta}{24}=\frac{2^{-7200(2^{1142}+1)}}{24}>0.
$$

The large-order predicate [`DP.threshold`](Preserver/Reduction.lean#L13) requires both inequalities below.

$$
n\ge 2^{2048}\qquad\text{and}\qquad n^{-\delta/16}\le\delta/16.
$$

[`DP.eventual_threshold`](Preserver/Reduction.lean#L20) takes
$n_0=\max(2^{2048},N)$ for an integer $N>(16/\delta)^{16/\delta}$.
Thus $n_0\ge 2^{2048}$ and every $n\ge n_0$ satisfies both tests.
The first test alone is insufficient. The saving is asymptotic and extremely
small. The proof does not optimize the constants or bound construction time.
The preprint's finite Python checks run separately. The four formal claims
include no lower bound and no general all-pairs roundtrip guarantee.

## What the four statements say

[Comparator](comparator.json) selects the following declarations in order.
Write $B_\epsilon(n,p)=n^{1-\epsilon}\sqrt p$. The range endpoints are inclusive.

1. [`DP.main`](Preserver/Main.lean#L89) proves Theorem 1. A single positive
   exponent, a natural cutoff and a positive real constant $C$ work uniformly
   over all finite vertex and arc types, graphs and ordered demand sets.
   The bound is $3B_\epsilon$ from the cutoff onward and $CB_\epsilon$ at every
   positive order in range. The two existence clauses allow different arc sets.
2. [`DP.corollary_two`](Preserver/Main.lean#L97) proves Corollary 2. For $p$
   specified **unordered** pairs in the same range and at or above a uniform cutoff,
   at most $6B_\epsilon$ arcs preserve the sum $d(x,y)+d(y,x)$ on each pair.
   The proof takes the union of two preservers, one for each orientation.
   Each application uses exactly $p$ demands, even at the upper endpoint.
   The statement asks only for equality of the sums, including infinite sums.
3. [`DP.proposition_three`](Preserver/Main.lean#L75) proves Proposition 3.
   Under the two size tests and the demand range, the weighted count below is
   strictly less than its target on every nonempty vertex subset for every
   family chosen by the tie rule below. The map `d : Fin D.card → V × V`
   may repeat pairs, omit members of `D` or take values outside `D`.
   Only its domain size is fixed. [`DP.extremal_owned`](Preserver/Main.lean#L84)
   specializes the result to an enumeration of the actual demands.
4. [`DP.explicit_bounds`](PreserverSolution.lean#L18) combines the witnesses
   behind Theorem 1 and Corollary 2 in a new corollary for this repository.
   The first two statements quantify their constants separately.
   This corollary fixes `DP.epsilon`, gives one $n_0$ for both, and
   supplies $C=3+n_0^2$ for ordered demands at every positive order in
   range. The coefficients 3 and 6 apply in range whenever
   `DP.threshold` holds. No extremal or mixing hypothesis remains.

### Distances and the extremal count

The [graph model](Preserver/Graph.lean#L10) keeps vertices and arc identities
separate, so it allows loops, parallel arcs, zero lengths and disconnected
graphs. A subgraph retains a finite set of the same arcs with unchanged
lengths and all vertices. Distance is the infimum in `ENNReal` of the lengths
of incident directed arc lists. An unreachable pair has distance infinity.
The empty walk gives zero on the diagonal. For reachable pairs,
[`DP.choose_path`](Preserver/Paths.lean#L172) supplies a minimizing walk.
Demands form a set, with ordered pairs in `V × V` or unordered pairs in
`Sym2 V`, which also admits a diagonal. Empty demand sets fall below the
range for positive $n$. At $n=1$ the ordered all-orders bound covers $p=1$.

For each reachable demand, minimize the lexicographic triple of original
length, arc count and the sum of $2^e$ over arc occurrences, using the
fixed numbering from `Fintype.equivFin`. The theorem takes no extra
numbering parameter. Deleting a zero-length cycle
improves the second coordinate. The third separates arc sets of simple
paths. The first path using an arc owns it. Let $L_i$ consist of the heads
of arcs owned by path $i$. Trivial and unreachable demands have empty lists
and still count toward $p$. For a nonempty $U$, write $u=|U|$ and
$r_i=|L_i\cap U|$.
Proposition 3 says

$$
F(U)=\sum_{i:\,r_i\ge 2}
\min\left\{\frac{r_i^{2+\delta}}{u^2},
            \frac{r_i^{2-\delta}}{p^\delta u^{2-2\delta}}\right\}
<\left(\frac n{\sqrt p}\right)^\delta n^{-\delta/8}.
$$

Pointwise strict inequality is equivalent here to the strict maximum bound
because there are finitely many eligible subsets and at least one exists.
The proof counts by sets of heads because chosen paths are simple. It
recovers the traversal order in [`DP.record_system`](Preserver/Records.lean#L75).

## How the proof uses four windows

A failure of the strict bound would give a maximizing set and a distribution
on paths with many records in that set. Four intervals of local record time
start at $0,1/8,3/4,7/8$. In each interval paths can switch at shared
vertices. The following six lemmas are internal results of the library.
Their hypotheses are supplied in the proof of Proposition 3.

| Paper | Lean proof | Role |
|---|---|---|
| Lemma 4 | [`retained_restriction`](Preserver/Maximizer.lean#L126) | Bounds a restricted moment and the mean absolute deviation for every subset of the maximizing set. |
| Lemma 5 | [`selection`](Preserver/Selection.lean#L302) | Selects one group of mass at least $2s$ for all four central laws. |
| Lemma 6 | [`escape`](Preserver/Escape.lean#L125) | At each side scale, a small set sends at least an eighth of its mass outside. |
| Lemma 7 | [`side_from_point`](Preserver/Side.lean#L200) | Starting from one label, 512 switches per scale give a squared density norm at most $2^{258}$. |
| Lemma 8 | [`window_product`](Preserver/Products.lean#L82) | A window ends at each label with probability at least three quarters of its stationary mass. |
| Lemma 9 | [`coupling`](Preserver/Core.lean#L42) | Couples consecutive windows with independent outer labels and both prescribed adjacent marginals. |

The formalization uses a **potential-function proof** in place of the paper's
conditional random-walk sampling. [`DP.price_potentials`](Preserver/Prices.lean#L118)
gives common positive auxiliary arc prices and a potential per demand. For
each demand the potential increase is bounded by the price, with equality
exactly on its chosen arcs. Original lengths still define all distances.

The contact marginals control the expected potential increase through a
[switch](Preserver/Exchange.lean#L86). The bounds compose in chronological
order. [Two couplings](Preserver/Exchange.lean#L39) then force every label's
potential to increase as much across the middle gap as the gap path's own
potential. A later owner's entering arc cannot occur on an earlier path,
giving [strict inequality](Preserver/Reroute.lean#L79)
for one pair. This contradiction proves the extremal estimate.

Several intermediate arguments differ from the manuscript. Selection uses
the convex energy $2gx-g^2$ with $g=\min(x,64)$. Pruning maximizes surviving
mass minus twice the capped load. For a set of mass $a$ and interval width
$b$, [`small_mean`](Preserver/Escape.lean#L66) bounds the weighted sum over
that set by $ab/8$ in the escape argument. A finite level-set induction
gives the sweep inequality.

Contact intervals stay half-open. For potential comparisons,
[`mark`](Preserver/Intervals.lean#L13) takes the first record at or after a
boundary, capped at the last one. The manuscript cuts walks after the last
earlier record. The formal proof needs the marks to bracket contacts and
separate the gap. Finally the [count](Preserver/Budget.lean#L47) splits at
$(n/\sqrt p)/n^\epsilon$, where the paper uses power means and a split at
$n/\sqrt p$. For smaller orders the proof keeps one cheapest arc per
realized ordered endpoint pair, giving at most $n^2$ arcs. The paper uses
the bound $p(n-1)$ on the union of the chosen paths.

## Comparison with prior bounds

For researchers in extremal graph theory and shortest-path sparsification,
the case $p=n$ asks how many arcs the worst weighted digraph can force us
to keep for just $n$ specified distances. [Bodwin, Grandoni, Parter and
Vassilevska Williams](https://arxiv.org/pdf/1703.10293#page=2) identify
the gap between $\Omega(n^{4/3})$ and $O(n^{3/2})$ and relate it to
fault-tolerant preservers. Here the upper exponent falls strictly below
$3/2$. The gap to $4/3$ remains. No fault-tolerance theorem is selected.

[Coppersmith and Elkin (SODA 2005)](https://research.ibm.com/publications/sparse-source-wise-and-pair-wise-distance-preservers)
introduced the pairwise problem for undirected graphs. Their
[journal paper](https://doi.org/10.1137/050630696) treats the weighted
undirected case, where $O(n+\sqrt n\,p)$ gives linear size for
$p=O(\sqrt n)$. [Bodwin, Table 1](https://arxiv.org/pdf/1605.01106#page=3)
also attributes the $O(n\sqrt p)$ bound for **weighted directed** graphs
to Coppersmith and Elkin. Relative to that scale the saving here is
$n^\epsilon$ across the stated range. Section 1.1 of the preprint explains
the lower-bound comparison at $p=n$. Replace each undirected edge by two
opposite arcs of equal length and orient each demand once. Forgetting
directions in a preserver recovers an undirected preserver with at most as
many edges. Thus the weighted undirected lower bound transfers to digraphs.

[Bodwin (SODA 2017)](https://doi.org/10.1137/1.9781611974782.39) gives
linear size for $p=O(n^{1/3})$ even with weights and direction. Grouping
demands in batches of this size gives the $O(n+n^{2/3}p)$ bound stated in
[Bodwin (2021)](https://doi.org/10.1137/19M123662X). At $p=n$ this estimate
is $O(n^{5/3})$. At $p=\sqrt n$ it gives $O(n^{7/6})$, **smaller** than
the present $O(n^{5/4-\epsilon})$. The threshold for linear size in
directed graphs is a separate question.

[Hoppenworth, Xu and Xu](https://doi.org/10.1137/1.9781611978322.150)
give $\widetilde O(n+n^{5/6}p^{2/3})$ for unweighted digraphs.
[Green-Maimon and Parter, Theorem 1.2](https://arxiv.org/abs/2612.23379)
bound every inclusion-minimal preserver in unweighted undirected graphs.
Section 1.3 of the preprint relates the proof to
[Bodwin's flow characterization](https://arxiv.org/pdf/1804.09745#page=17).
The library derives the needed rigidity directly from the chosen paths.
[Source notes](formalization.yaml) distinguish these roles. Novelty and
priority are unknown.

## Source, checks and credit

The [v1.0.1 companion](https://zenodo.org/records/25704866/files/weighted-directed-preservers-lean4.tar)
records the [v1.0.0 manuscript](https://doi.org/10.5281/zenodo.25700456).
Version 1.0.1 adds a formalization note and expands the AI disclosure.
The numbered results are unchanged. The companion's receipts cover its
189 named theorems.

The repository builds on 31 companion modules, counting `Preserver.lean`
and 30 files in `Preserver/`. **20 match byte for byte.** The other 11
have changes to import placement, public sections, natural-number casts
into the reals or the corresponding proof steps. The mathematical bounds
are unchanged. This repository adds the Challenge and a Solution that
imports the original three results and proves the joint corollary.
The toolchain and manifest match the companion.

The pinned environment is Lean `v4.35.0` with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The default targets are
`Preserver` and `PreserverSolution`. The separate `PreserverChallenge` target
imports only Mathlib and has four intentional theorem placeholders.
All its definitions are concrete. The only permitted axioms are `propext`,
`Quot.sound` and `Classical.choice`.

The supplied Colab run of `lake comparator --paranoid` is attributed to
commit `5b3bc8362f71e51f20a995484aaa3ae289f03ef0`. Both builds and the
comparison exited with code 0. All six kernels accepted the solution for
the four selected theorems. Lean paranoid, NanoDa and Lean default reported
acceptance. The lean4lean checker counted 18,987 declarations. Both
con-leche and con-ron reported 18,990 declarations (`--verified`).
**The sandbox was disabled.** The log warns that the run is untrusted
and does not print the commit hash. This is preliminary evidence only.
No Palomar verification, registration or independent peer review is claimed.

Qian Peng and Peiwei Wu developed the research program, framework and proof
strategy and reviewed and revised the manuscript. They credit Antigravity
and Codex with proof exploration, Lean formalization, verification scripting
and drafting. Codex prepared the registry interface, joint corollary,
documentation and static editorial audit.

## License

The [MIT license](LICENSE) declares the terms for this repository snapshot.
Qian Peng and Peiwei Wu's [Zenodo v1.0.1 release](https://doi.org/10.5281/zenodo.25704866)
lists [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Its Lean
companion contains no separate MIT notice. The snapshot declaration leaves
the release and dependency licenses unchanged.
