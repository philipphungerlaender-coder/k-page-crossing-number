# The k-page crossing number of the complete graph

[![Lean proofs](https://github.com/philipphungerlaender-coder/k-page-crossing-number/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/k-page-crossing-number/actions/workflows/verify.yml) [![arXiv](https://img.shields.io/badge/arXiv-2612.44632-b31b1b.svg)](https://arxiv.org/abs/2612.44632) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25621739.svg)](https://doi.org/10.5281/zenodo.25621739)

**Status: proved.** All theorems below have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and `lake comparator` confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean). The remarks, the consequences that are mentioned between the theorems of the paper, the numbers from computer searches and the comparisons with earlier work are not part of the formal proof. Section 8 of the paper contains the complete list.

In a k-page drawing of a graph, all vertices lie on a line and every edge lies in one of k half-planes bounded by this line. The k-page crossing number ν_k(G), also called book crossing number, is the least number of crossings in such a drawing.

## Results

**Theorem 1.** For all positive integers k and n,

> ν_k(K_n) = Z_k(n) = (n mod k) · F(⌊n/k⌋ + 1, n) + (k − n mod k) · F(⌊n/k⌋, n), where F(r, n) = r(r − 1)(r − 2)(2n − 3 − r)/24.

As a sum, the formula is shorter:

> ν_k(K_n) = ½ · Σ (j − 1)(n − 1 − j)(n − kj), where j runs from 1 to ⌊n/k⌋.

This was conjectured by de Klerk, Pasechnik and Salazar ([arXiv:1207.5701](https://arxiv.org/abs/1207.5701), Conjecture 7), and implicitly already by Blažek and Koman in 1964. Before, the value was known for k = 1 and k = 2, for n ≤ 3k, and for some small n by computation.

| n | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| ν₂(K_n) | 9 | 18 | 36 | 60 | 100 | 150 | 225 | 315 | 441 | 588 | 784 | 1008 |
| ν₃(K_n) | 2 | 5 | 9 | 20 | 34 | 51 | 83 | 121 | 165 | 235 | 315 | 405 |
| ν₄(K_n) | 0 | 0 | 3 | 7 | 12 | 18 | 34 | 53 | 75 | 100 | 146 | 198 |

**Optimal drawings (Theorem 16).** Let n > 2k and k ≥ 2. If k divides n, then a drawing has Z_k(n) crossings if and only if every page consists of n/k consecutive classes of parallel edges (with the vertices on a circle, and up to the pages of the n sides of the polygon, which do not cross any other edge). So the optimal drawing is essentially unique. If k does not divide n, then there is an optimal drawing in which the edges of one class of parallel edges can be divided arbitrarily between two pages. So for n ≥ 7 there are several essentially different optimal drawings. For k = 2 both statements were known.

**Two pages (Theorem 20).** For k = 2 and odd n = 2m + 1 ≥ 7 we describe all optimal drawings. For fixed vertices there are n(3m − 4)2^(m − 3) of them (not counting the order of the pages and the pages of the sides). Up to symmetry there are (3m − 4)2^(m − 4) + 2^((m − 4)/2) if m is even, and (3m − 4)2^(m − 4) + 3 · 2^((m − 5)/2) if m is odd. Before, these numbers were known for n ≤ 37 by computation (Ábrego, Aichholzer, Fernández-Merchant, Ramos and Salazar, [arXiv:1206.5669](https://arxiv.org/abs/1206.5669)). Together with the case n = 5, the formula also proves a recurrence that was conjectured for them in the On-Line Encyclopedia of Integer Sequences ([A226917](https://oeis.org/A226917)).

**All optimal drawings for n ≥ 3k (Theorem 22).** After moving some edges between vertices at distance two, the pages follow each other in the same cyclic order at all vertices, and a simple condition says how wide the pages are. For k = 3 this means: there are three classes of parallel edges with m − 1 or m classes between any two of them, where m = ⌊(n − 1)/3⌋. The classes in between lie on three pages, and the edges of the three chosen classes are divided between the two neighbouring pages, such that a condition for crossing edges holds.

**The case n ≤ 3k (Proposition 23).** For 2k < n ≤ 3k a drawing is optimal if and only if every page contains a triangulation of the polygon and every other diagonal on this page crosses exactly one diagonal on this page. For n ≤ 2k there are drawings without crossings.

**The number of drawings on three pages (Theorem 24).** If n ≥ 7 is not divisible by 3 and m = ⌊(n − 1)/3⌋, then for fixed vertices there are exactly n · (a − (2m + 13) · 2^(m − 2)) optimal drawings if n = 3m + 1, and n · (a − (5m + 17) · 2^(m − 2)) if n = 3m + 2, where a = 3 · 2^((n − 1)/2) for odd n and a = 17 · 2^((n − 6)/2) for even n. If n ≥ 9 is divisible by 3, there are n/3 of them.

Up to rotations, reflections and permutations of the pages there are exactly (N + N′)/2 drawings, where n · N is the number above, N′ = 2^⌊(m − 1)/2⌋ if n is odd, and N′ = (3 · 2^⌊n/4⌋ + 4 · 2^⌊(n − 2)/4⌋ − c · 2^⌊m/2⌋)/2 if n is even, with c = 8 for n = 3m + 1 and c = 7 for n = 3m + 2.

**The number of drawings on k pages (Theorem 25).** For every fixed k ≥ 3 there are numbers c, C > 0 such that for all n > 2k the number N of optimal drawings for fixed vertices satisfies

> c · n · 2^(rn/2) ≤ N ≤ C · n · 2^(rn/2),

where r is the distance from n to the nearest multiple of k.

**Graphs with few missing edges (Proposition 21).** Let k ≥ 2, n > k and m = ⌊(n − 1)/k⌋. If a graph with n vertices has all but t of the possible edges, then its k-page crossing number is at least Z_k(n) − t · m(m − 1)/2. This is sharp for t ≤ (n − km)(n − 2m + 1)/2.

**Few crossings on every edge (Theorem 26).** How many pages are necessary for K_n if every edge may be crossed at most q times? Aichholzer et al. ([SoCG 2022](https://doi.org/10.4230/LIPIcs.SoCG.2022.6)) studied this question for q ≥ 1, in the language of geometric graphs. For q = ℓ(ℓ + 1)/2 they showed that ⌈n/(ℓ + 2)⌉ pages are enough, and they asked whether this is best possible up to lower-order terms. Bekos et al. ([arXiv:2607.19968](https://arxiv.org/abs/2607.19968)) call the number the q-defective stack number of K_n. They also define a q-defective queue number, with nested edges instead of crossing edges: the vertices lie on a line, the edges are divided into k sets, and every edge may be nested with at most q edges of its own set. Here ⌈(n − 1)/(ℓ + 2)⌉ sets are enough. The theorem shows that both upper bounds are asymptotically best possible: for every fixed ℓ ≥ 0, the smallest possible k is

> (1/(ℓ + 2) + o(1)) · n for q = ℓ(ℓ + 1)/2, that is, for q = 0, 1, 3, 6, 10, …

For ℓ ≤ 1 this was known. More generally, if one of the two conditions holds for k pages or sets and an arbitrary q, then

> (s² + (s − 1)²)L² ≤ k(c(L + 1) + 2q) with c = (t + 3)/2 + q/t, for all positive integers s, t and L with 2s²L ≤ n.

With suitable s and L, this gives k ≥ (1 − o(1)) · n/c if n → ∞ and q/n² → 0, and for a suitable t we have √(2q) < c ≤ √(2q) + 2. So if q is large, but small compared with n², then the smallest possible k is about n/√(2q). Before, a theorem of Pfister ([arXiv:2505.24490](https://arxiv.org/abs/2505.24490), Theorem 10) gave about half of this number for pages, and for nested edges the lower bound was (n − 1)/(q + 2). For pages and n ≥ 3 we also have 4 · Z_k(n) ≤ q · n(n − 3), which is useful for small n.

**Other graphs (Proposition 27).** The same method works for the complete bipartite graph K_{m,m} if the vertices of one class come first on the line, followed by those of the other class. For q = ℓ(ℓ + 1)/2 with a fixed ℓ, at least (2/(ℓ + 2) − o(1)) · m pages or sets are necessary, and by the drawings of Bekos et al. this is asymptotically best possible. For some other q there are better drawings: for q = ℓ(ℓ + 3)/2 with ℓ ≥ 1, that is, for q = 2, 5, 9, 14, …, the edges can be divided into ⌊(2ℓ + 1)(m − 1)/(2q + 1)⌋ + 1 pages or sets. For q = 2 this is about 3m/5 instead of 2m/3, and with a bound of Angelini, Da Lozzo, Förster and Schneck it follows that this is asymptotically best possible. For nested edges there is a bound for all graphs: if the vertices of a graph with n ≥ 2 vertices lie on a line, and its edges are divided into k sets such that every edge is nested with at most q edges of its own set, then the graph has at most

> k(c(n − 2) + 1) edges with c = (t + 3)/2 + q/t, for every integer t ≥ 1.

For q = ℓ(ℓ + 1)/2 and t = ℓ + 1 this is k((ℓ + 2)(n − 2) + 1), which is best possible up to a number that depends only on k and ℓ.

**Theorem 3(a) (crossing lemma for books).** A graph with n vertices and e ≥ (k + 1)n edges satisfies

> ν_k(G) ≥ e (e − (k + 1)n)(2e − (k + 1)n) / (3(k + 1)²n²).

For many edges this is about 2/(3(k + 1)²) · e³/n². Before, the constant 1/(6k²) followed from a bound of Pfister for one page ([arXiv:2505.24490](https://arxiv.org/abs/2505.24490)), so the new constant is larger by the factor 4k²/(k + 1)². The new constant is best possible up to a factor of at most 1 + 1/(2k): there are drawings on k pages with at most

> (2k + 1)/(3k(k + 1)²) · e³/n²

crossings, where e/n and n²/e are arbitrarily large (Proposition 4).

**Two pages.** For k = 2 the best constant lies between 0.08 and 5/54 ≈ 0.0926. Theorem 3(a) only gives 2/27 ≈ 0.0741. The upper bound is Proposition 4, and the lower bound is Theorem 3(b):

> ν₂(G) ≥ 0.08 · e³/n² − ½ · e²/n for every graph G with n vertices and e edges.

**One page.** For k = 1 the best constant lies between 0.24 and 0.25, below the conjectured value 1/3. The upper bound is Proposition 4, and the lower bound is (Theorem 5)

> ν₁(G) ≥ 0.24 · e³/n² − 2e²/n for every graph G with n vertices and e edges.

For graphs whose maximum degree is close to the average degree 2e/n, the best constant is 1/4. More precisely, for graphs with maximum degree at most 4w + 1 and n ≥ w vertices (Theorem 6(a)),

> ν₁(G) ≥ 4w²e − w(12w² + 6w + 1)n/2 + w(w + 1)(2w + 1)²/4,

and this bound is sharp up to a number that depends only on w. For interval graphs the best constant is 1/4, too, and here the degrees can be very different (Theorem 6(b)):

> ν₁(G) ≥ e³/(4n²) − 3e²/n for every interval graph G with n vertices and e edges.

A graph is chordal if every cycle with at least four vertices has a chord, and it is d-connected if it has more than d vertices and stays connected whenever we delete fewer than d of them. Among all d-connected chordal graphs with n vertices, the d-th power P of a path has the smallest one-page crossing number (Theorem 6(c)): for γ = ⌈d(d − 2)(2d − 1)/8⌉,

> ν₁(G) ≥ ν₁(P) for every d-connected chordal graph G with n vertices, and γ(n − 2d) ≤ ν₁(P) ≤ γn.

In P, the vertices are 1, …, n, and two vertices are adjacent if and only if they differ by at most d. The d-trees (usually called k-trees) with n > d vertices are examples of d-connected chordal graphs. They have fewer than dn edges, and so for large d and n/d this is again the constant 1/4.

For arbitrary graphs we do not know whether 1/4 is the best constant. But if we also count the nested pairs of edges, that is, the pairs in which both ends of one edge lie between the ends of the other, then every drawing on one page of a graph with n vertices and e edges has at least (Theorem 6(d))

> e³/(2n²) − 6e²/n

crossings and nested pairs together. The constant 1/2 is best possible.

**Outer q-planar graphs.** A graph is outer q-planar if it has a drawing on one page in which every edge is crossed at most q times. (In the literature the letter k is used instead of q.) For every w ≥ 1 there are outer w(3w − 2)-planar graphs with

> (4w + 1)n/2 − 2w(w + 1)

edges (Proposition 7(a)). For large q this is about 1.155 · √q · n, before it was √q · n. In the other direction, for every s ≥ 1 and q ≤ (20s)² an outer q-planar graph has at most (28s + 3)n edges (Proposition 7(b)). For large q this is about 1.4 · √q · n, before it was 1.414 · √q · n (Pfister, [arXiv:2505.24490](https://arxiv.org/abs/2505.24490)). But the additive term in his bound is smaller, so the new bound is better for all q ≥ 4 · 10⁶, and for smaller q only in some intervals that end at numbers of the form (20s)². For q = 8 the graphs in (a) have 9n/2 − 12 edges, more than the maximum of 13n/3 + O(1) conjectured by Ábrego et al. in version 2 of their paper on arXiv ([arXiv:1607.00131v2](https://arxiv.org/abs/1607.00131v2), Conjecture 14; version 3 does not contain this conjecture). For q = 5, Büngener, Franz, Kaufmann and Pfister had already found graphs with more edges than conjectured ([arXiv:2505.24364](https://arxiv.org/abs/2505.24364), Theorem 2).

**Two layers.** For two-layer drawings of bipartite graphs the best constant is 2/3. This was proved by Lepsveridze and Solé-Pi ([arXiv:2605.16700](https://arxiv.org/abs/2605.16700)). Their proof gives a bound that depends on the sizes of the two classes and on the degrees. In terms of n and e alone, Proposition 8(a) gives a short proof with a smaller error term: for every integer d ≥ 0 there are at least

> d²e/2 − d(d + 1)(2d + 1)n/12

crossings. If every edge is crossed at most q times and the two classes have a and b vertices, then there are at most

> a + (a − 1)q/t + (b − 1)(t + 1)/2

edges, for every integer t ≥ 1, and the same holds with a and b exchanged (Proposition 8(b)). For q = ℓ(ℓ + 1)/2 and n = a + b, this gives at most (ℓ + 2)n/2 − ℓ − 1 edges, which is best possible up to a number that depends only on ℓ. For arbitrary q there are at most (√(q/2) + 1)n edges. The constant √(1/2) ≈ 0.707 is best possible, also by drawings of Angelini, Da Lozzo, Förster and Schneck ([arXiv:2008.09329](https://arxiv.org/abs/2008.09329), Theorem 12). For 2 ≤ q ≤ 5 they proved bounds that are attained for infinitely many n. For q > 5 their upper bound has the constant 1.302, and from the crossing lemma of Lepsveridze and Solé-Pi ([arXiv:2605.16700](https://arxiv.org/abs/2605.16700)) one gets about 0.87.

**Complete bipartite graphs.** For all k ≥ 2 and all a, b ≥ 1 (Theorem 15),

> ν_k(K_{a,b}) ≥ (4k − 1)/(24k³) · a²b² − ab(a + b − 1)/4.

De Klerk, Pasechnik and Salazar ([arXiv:1210.2918](https://arxiv.org/abs/1210.2918)) found drawings with at most a(a − 1)b(b − 1)/(4k²) crossings. So for a, b → ∞ these drawings are optimal up to a factor of at most 6k/(4k − 1) + o(1), where 6k/(4k − 1) is at most 8/5 for k ≥ 4 and tends to 3/2 for large k. The best factor for large k that follows from earlier work of other authors is about 4. One gets it from bounds for drawings in several planes: a bound of Büngener and Pfister ([doi:10.4230/LIPIcs.GD.2024.28](https://doi.org/10.4230/LIPIcs.GD.2024.28)) gives about 4.1, and with the constant for bipartite graphs in a recent preprint of Uyar ([doi:10.5281/zenodo.24852165](https://doi.org/10.5281/zenodo.24852165)) the same method gives about 3.9. (With the constant 4/27 for bipartite graphs in the first related work below one gets 27/16 in the same way, which is still larger than 3/2.) (For k = 2 the drawings are optimal by the recent proof of the Zarankiewicz conjecture. For k = 3 they are asymptotically optimal by the second related work below, which also contains better lower bounds for all k ≥ 4.) The bound follows from an inequality for all triangle-free graphs (Theorem 14), which also improves the constant in the crossing lemma for such graphs to 2/(3(k + 1/2)²).

The paper is in [`paper/`](paper/k-page-crossing-number.pdf) and on [arXiv:2612.44632](https://arxiv.org/abs/2612.44632).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed, run in this folder:

```
lake comparator
```

`lake comparator` needs Linux and `bubblewrap`. It builds the library, compares the theorems with `Challenge.lean`, checks the axioms and runs the Lean kernel. `lake build` alone works on every system. Each of them takes a few minutes. The library does not depend on Mathlib. `lake comparator --paranoid` also runs the five other proof checkers that come with Lean (leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron). It takes about half an hour, and on GitHub it runs in the workflow [All checkers](https://github.com/philipphungerlaender-coder/k-page-crossing-number/actions/workflows/checkers.yml).

To trust the results, it is enough to read `Challenge.lean`: the definitions and forty-three statements.

| Theorem in Lean | Statement |
|---|---|
| `crossing_number`, `exists_crossing_number` | Theorem 1 |
| `crossing_number_two` | the special case k = 2, where the formula is the number of the Harary–Hill conjecture |
| `crossing_number_sum` | the formula of Theorem 1 as a sum |
| `optimal_drawings` | Theorem 16(a): all optimal drawings if k divides n |
| `optimal_drawings_split` | Theorem 16(b): several optimal drawings if k does not divide n |
| `parallel_edges_iff` | for n > 2k, except n = 5 and k = 2: k divides n if and only if in every optimal drawing parallel edges lie on the same page |
| `optimal_drawings_two_pages` | Theorem 20(a): all optimal drawings on two pages for odd n ≥ 7 |
| `optimal_drawings_two_pages_count` | Theorem 20(b): their number for fixed vertices |
| `optimal_drawings_two_pages_count_symmetry` | Theorem 20(b): their number up to symmetry |
| `dense_graphs`, `dense_graphs_sharp` | Proposition 21: graphs with few missing edges, and graphs with equality |
| `sorted_drawings` | Theorem 22(a): which sorted drawings are optimal |
| `optimal_drawings_moves` | Theorem 22(b): the other optimal drawings |
| `sorted_drawings_three` | Theorem 22(c): three pages |
| `optimal_drawings_triangulations` | Proposition 23: all optimal drawings for 2k < n ≤ 3k |
| `optimal_drawings_three_pages_count` | Theorem 24(a): the number of optimal drawings on three pages for fixed vertices |
| `optimal_drawings_three_pages_count_symmetry` | Theorem 24(b): their number up to symmetry |
| `optimal_drawings_growth` | Theorem 25: the order of magnitude of the number of optimal drawings for fixed k |
| `one_page_weights`, `one_page_weights_sharp` | Theorem 2: the inequality for one page, and drawings with equality |
| `crossing_lemma` | Theorem 3(a) |
| `two_page_midrange` | Theorem 3(b): the constant for two pages is at least 0.08 |
| `book_constant` | Proposition 4: the constant for k pages is at most (2k + 1)/(3k(k + 1)²) |
| `one_page_midrange` | Theorem 5: the constant for one page is at least 0.24 |
| `one_page_degree` | Theorem 6(a) |
| `one_page_degree_sharp` | Theorem 6(a) is sharp up to a number that depends only on w |
| `one_page_interval` | Theorem 6(b): interval graphs |
| `one_page_chordal` | Theorem 6(c): d-connected chordal graphs |
| `one_page_nestings` | Theorem 6(d): crossings and nested pairs of edges |
| `outer_planar_density` | Proposition 7(a) |
| `outer_planar_edges` | Proposition 7(b): an upper bound for the number of edges |
| `two_layer` | Proposition 8(a) |
| `two_layer_edges` | Proposition 8(b) |
| `triangle_free` | Theorem 14 |
| `complete_bipartite` | Theorem 15 |
| `complete_few_crossings_total`, `complete_few_crossings` | Theorem 26(a) and (b): drawings of K_n in which every edge is crossed at most q times |
| `complete_few_nestings` | Theorem 26(c): the same for nested edges |
| `complete_triangular` | Theorem 26(d): the lower bound n/(ℓ + 2) for q = ℓ(ℓ + 1)/2, with N/(N + 1) instead of 1 − ε |
| `bipartite_triangular` | Proposition 27(a): the same for K_{m,m} |
| `few_nestings_edges` | Proposition 27(b): the number of edges of a graph with few nested edges |
| `bipartite_strips` | Proposition 27(c): the drawing of K_{m,m} for q = ℓ(ℓ + 3)/2 |

`checks/check.py` tests all steps of the proof a second time without Lean: `python3 checks/check.py` (less than half a minute, Python standard library only). `checks/check_optimal.py` does the same for Section 7 (about half a minute): for small n and k it lists all optimal drawings and counts them up to symmetry, it compares them with Theorems 20, 22, 24 and 25 and with Proposition 23, and it checks the steps of the proofs. `checks/check_four_pages.py` counts the optimal drawings on four pages for n = 13, 14 and 15 (about a quarter of a minute). `checks/check_outer.py` checks the steps of the proof of Proposition 7(b) (one second). `checks/check_few_crossings.py` checks Theorems 6(d) and 26(a) to (c), Proposition 27(b) and the main steps of their proofs on small and random examples, and the drawings in Proposition 27(c) and in the rest of Section 7.9 for small parameters (a few seconds). `checks/staircases.py` computes the five sets and the numbers in Table 4, which are used in the proof of Theorem 5 (one second). `checks/outer_search.cpp` and `checks/short_edges.cpp` belong to two remarks in the last section of the paper: a heuristic search for outer q-planar graphs, and drawings on two pages with slightly fewer crossings.

## How the proof works

1. Every page is considered separately. The edges of the page are drawn above the line, all other edges of K_n below. For every edge we count the vertices on its left side.
2. The number of crossings on the page is a sum over all edges that involves the product of the numbers of vertices on the left and on the right side (Lemma 9, `Identity.lean`).
3. The product is split into levels. For every level there are two inequalities, which follow from two simple rearrangements (Lemma 10, `Levels.lean`).
4. The result is a sharp lower bound for the crossings on one page, in which the weight of an edge depends only on the number of vertices between its ends (Theorem 2, `OnePage.lean` and `Weights.lean`). So the sum over the pages does not depend on the drawing.
5. The matching drawings are those of Damiani, D'Antona and Salemi. The average over all rotations of such a drawing has Z_k(n) crossings (`Upper.lean`).
6. For triangle-free graphs, Mantel's theorem limits the number of short edges, and so the edges have larger weights (`Triangle.lean`). For K_{a,b}, every vertex is replaced by several copies such that the two classes have the same size (`Bipartite.lean`).
7. If k divides n, then a drawing with Z_k(n) crossings has equality in all inequalities on every page, for two consecutive values of the parameter in Theorem 2 (for k = 2, on both pages). This gives two local conditions for the neighbours of any two vertices, and they force every page to consist of consecutive classes (`Equality.lean` to `Optimal.lean`).
8. For two pages and odd n, equality on both pages gives one local condition for any two vertices. It determines the pages of almost all edges that cross one of two axes, which are almost orthogonal. The other edges are treated by counting crossings (`Arms.lean` to `TwoPages.lean`). Then the drawings are counted (`Level.lean` to `Orbits.lean`).
9. For n ≥ 3k, the same local conditions show that every long diagonal lies on the page of one of the two next longer diagonals. So the diagonals can be numbered by counting how often the page changes, and every page gets the numbers of one residue class modulo k (`Exact.lean` to `Three.lean`). In the paper, Theorems 16(a) and 20(a) are derived from this, and the formal proofs in 7 and 8 are independent of it.
10. For 2k < n ≤ 3k, every page has at least as many crossings as it has diagonals outside a largest set of diagonals that do not cross each other, and this gives the optimal drawings (`Triangulations.lean`).
11. For three pages, a sorted optimal drawing is given by three sets of diagonals, one from each of three classes of parallel edges, and these triples can be counted. In every other optimal drawing exactly one edge between two vertices at distance two has been moved to another page (`Sublists.lean` to `ThreeCount.lean`). For the number up to symmetry, Burnside's lemma is used (`Burnside.lean`, `Turn.lean` to `ThreeOrbits.lean`). This is the proof for n ≥ 10. For n = 7 and n = 8 the kernel of Lean lists all optimal drawings (`ThreeSmall.lean`).
12. The vertices of an interval graph are ordered by the left ends of their intervals. The numbers of earlier neighbours give a lower bound for the crossings that does not depend on the drawing, and a sum of squares shows that this bound is smallest if these numbers are almost equal (`Periodic.lean`, `Correlation.lean`, `Sequence.lean`, `SequenceBound.lean`, `Interval.lean`, `IntervalGraph.lean`). The paper uses integrals and Fourier series instead of the sum of squares. By a theorem of Dirac, the vertices of a chordal graph can be ordered such that the earlier neighbours of every vertex are pairwise adjacent. If the graph is d-connected, then every vertex except the first d ones has at least d earlier neighbours (`Chordal.lean`), and there are at least as many crossings as at the corresponding vertex of the d-th power of a path (`Trees.lean`).
13. For fixed k, the boundaries between consecutive pages in a sorted optimal drawing pass through 2k classes of parallel edges in one turn. Two neighbouring ones of these classes together have only about as many possibilities as one class alone, and this gives the upper bound. For the lower bound, r classes are divided independently of each other (`Digits.lean` to `GrowUpper.lean` for the upper bound, `SplitMany.lean` for the lower bound, `Growth.lean`).
14. For the upper bound for outer q-planar graphs we take a smallest counterexample. Then every set of vertices touches many edges. In a shortest interval of a certain length that is left by at most q edges, only few pairs of vertices can be non-adjacent, but the choice of the interval and the vertices in its middle give more such pairs (`OuterDelete.lean` to `OuterEdges.lean`).
15. For the crossing lemma for two pages, every pair of vertices gets a cost from each of its two vertices. The sum of the costs from one vertex does not depend on the positions of its neighbours. For every pair, the two costs together with the number of crossings that belong to this pair are not too small. This gives another inequality for one page, in which the weight of an edge depends only on the distance of its ends (`Steep.lean`).
16. For crossings and nested pairs together, the vertices are numbered in the order on the line. The numbers of earlier neighbours give a lower bound, and exchanging the numbers of two consecutive vertices shows that this bound is smallest if every number is at most one larger than the one before. Then the inequality for interval graphs from 12 can be used (`Nestings.lean`).
17. For two-layer drawings in which every edge is crossed at most q times, we look at the edge from every vertex of the first class to its leftmost neighbour. If two other edges meet at a vertex of the second class, then one of them crosses the leftmost edge that belongs to the other. So only few edges can meet at the vertices of the second class (`TwoLayer.lean`).
18. If every edge of K_n is crossed at most q times, we take two classes of consecutive vertices, one after the other, divide them into blocks, and count only the edges between blocks with almost the same position in the two classes. On every page, almost all of these edges join a block of the second class and an interval of the first class, and these intervals have few vertices together. So the bound from 17 limits the number of edges on every page. If the order of the second class is reversed, crossing edges become nested edges. For nested edges in arbitrary graphs, every edge is drawn from its left end on one line to its right end on a second line, and then nested edges cross (`Defective.lean`). For the drawing of K_{m,m} in Proposition 27(c), the edge between the x-th vertex of the first class and the y-th vertex of the second class gets the number ℓx + (ℓ + 1)y, and 2q + 1 consecutive numbers form a page (`Strips.lean`).

## Related work

*A crossing lemma with constant 2/27*: [arXiv:2612.44886](https://arxiv.org/abs/2612.44886), [10.5281/zenodo.25688183](https://doi.org/10.5281/zenodo.25688183), [github.com/philipphungerlaender-coder/crossing-lemma](https://github.com/philipphungerlaender-coder/crossing-lemma)

*Book crossing numbers of complete bipartite graphs*: [10.5281/zenodo.25609297](https://doi.org/10.5281/zenodo.25609297), [github.com/philipphungerlaender-coder/three-page-crossing-numbers](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers)

## Use of AI

The author initiated and directed this work and is responsible for all content. The large language model Claude Opus 5.6 (Anthropic) developed most of the mathematical arguments, wrote the programs and the Lean proof, searched the literature and drafted the text. Claude Fable 5.2 (Anthropic), GPT-6.3 Astra (OpenAI) and Gemini 4 Neon (Google) checked earlier versions and drafts in separate sessions. The bound (ℓ + 2)n/2 − ℓ − 1 for two-layer drawings, on which Theorem 26(d) and Proposition 27 are based, was first found by GPT-6.3 Astra in one of these checks. See the section "Tool and computational resource disclosure" of the paper.

## License

Lean files and programs: Apache License 2.0. Paper: CC BY 4.0.
