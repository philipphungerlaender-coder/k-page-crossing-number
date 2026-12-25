# The k-page crossing number of the complete graph

[![Lean proofs](https://github.com/philipphungerlaender-coder/k-page-crossing-number/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/k-page-crossing-number/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25621739.svg)](https://doi.org/10.5281/zenodo.25621739)

**Status: proved.** All theorems below have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and `lake comparator` confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

In a k-page drawing of a graph, all vertices lie on a line and every edge lies in one of k half-planes bounded by this line. The k-page crossing number ν_k(G), also called book crossing number, is the least number of crossings in such a drawing.

## Results

**Theorem 1.** For all positive integers k and n,

> ν_k(K_n) = Z_k(n) = (n mod k) · F(⌊n/k⌋ + 1, n) + (k − n mod k) · F(⌊n/k⌋, n), where F(r, n) = r(r − 1)(r − 2)(2n − 3 − r)/24.

This was conjectured by de Klerk, Pasechnik and Salazar ([arXiv:1207.5701](https://arxiv.org/abs/1207.5701), Conjecture 7). It answers a question of Blažek and Koman from 1964. Before, the value was known for k = 1 and k = 2, for n ≤ 3k, and for some small n by computation.

| n | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| ν₂(K_n) | 9 | 18 | 36 | 60 | 100 | 150 | 225 | 315 | 441 | 588 | 784 | 1008 |
| ν₃(K_n) | 2 | 5 | 9 | 20 | 34 | 51 | 83 | 121 | 165 | 235 | 315 | 405 |
| ν₄(K_n) | 0 | 0 | 3 | 7 | 12 | 18 | 34 | 53 | 75 | 100 | 146 | 198 |

**Theorem 3 (crossing lemma for books).** A graph with n vertices and e ≥ (k + 1)n edges satisfies

> ν_k(G) ≥ e (e − (k + 1)n)(2e − (k + 1)n) / (3(k + 1)²n²).

For many edges this is about 2/(3(k + 1)²) · e³/n². The previous constant was 1/(37k²). The new constant is best possible up to a factor of at most 1 + 1/(2k): there are drawings on k pages with at most

> (2k + 1)/(3k(k + 1)²) · e³/n²

crossings, where e/n and n²/e are arbitrarily large (Proposition 4).

**One page.** For k = 1 the best constant lies between 0.23 and 0.25. This disproves the conjecture that it is 1/3. The upper bound is Proposition 4, and the lower bound is (Theorem 5)

> ν₁(G) ≥ 0.23 · e³/n² − 12288e for every graph G.

For graphs whose maximum degree is close to the average degree 2e/n, the best constant is 1/4. More precisely, for graphs with maximum degree at most 4w + 1 and n ≥ w vertices (Theorem 6),

> ν₁(G) ≥ 4w²e − w(12w² + 6w + 1)n/2 + w(w + 1)(2w + 1)²/4,

and this bound is sharp up to a number that depends only on w.

**Outer k-planar graphs.** A graph is outer k-planar if it has a drawing on one page in which every edge is crossed at most k times. For every w ≥ 1 there are outer w(3w − 2)-planar graphs with

> (4w + 1)n/2 − 2w(w + 1)

edges (Proposition 7). For large k this is about 1.155 · √k · n, before it was √k · n. For k = 8 these are 9n/2 − 12 edges. This disproves a conjecture of Ábrego et al. ([arXiv:1607.00131](https://arxiv.org/abs/1607.00131), Conjecture 14), by which the maximum would be 13n/3 + O(1).

**Two layers.** For two-layer drawings of bipartite graphs the best constant is 2/3. This was proved by Lepsveridze and Solé-Pi ([arXiv:2605.16700](https://arxiv.org/abs/2605.16700)). Proposition 8 gives a short proof with an explicit bound: for every integer d ≥ 0 there are at least

> d²e/2 − d(d + 1)(2d + 1)n/12

crossings.

The paper is in [`paper/`](paper/k-page-crossing-number.pdf).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed, run in this folder:

```
lake comparator
```

`lake comparator` needs Linux and `bubblewrap`. It builds the library, compares the theorems with `Challenge.lean`, checks the axioms and runs the Lean kernel. `lake build` alone works on every system. Both take about one minute. The library does not depend on Mathlib.

To trust the results, it is enough to read `Challenge.lean`: the definitions and ten statements.

| Theorem in Lean | Statement |
|---|---|
| `crossing_number`, `exists_crossing_number` | Theorem 1 |
| `crossing_number_two` | the special case k = 2, where the formula is the number of the Harary–Hill conjecture |
| `crossing_lemma` | Theorem 3 |
| `book_constant` | Proposition 4: the constant for k pages is at most (2k + 1)/(3k(k + 1)²) |
| `one_page_midrange` | Theorem 5: the constant for one page is at least 0.23 |
| `one_page_degree` | Theorem 6 |
| `one_page_degree_sharp` | Theorem 6 is sharp up to a number that depends only on w |
| `outer_planar_density` | Proposition 7 |
| `two_layer` | Proposition 8 |

`checks/check.py` tests all steps of the proof a second time without Lean: `python3 checks/check.py` (a few seconds, Python standard library only). `checks/one_page_table.py` computes the table of numbers for Theorem 5 with a linear program (NumPy and SciPy, about one minute). `checks/outer_search.cpp` and `checks/short_edges.cpp` belong to two remarks in the last section of the paper: a heuristic search for outer k-planar graphs, and drawings on two pages with slightly fewer crossings.

## How the proof works

1. Every page is considered separately. The edges of the page are drawn above the line, all other edges of K_n below. For every edge we count the vertices on its left side.
2. The number of crossings on the page is a sum over all edges that involves the product of the numbers of vertices on the left and on the right side (Lemma 9, `Identity.lean`).
3. The product is split into levels. For every level there are two inequalities, which follow from two simple rearrangements (Lemma 10, `Levels.lean`).
4. The result is a sharp lower bound for the crossings on one page, in which the weight of an edge depends only on its length (Theorem 2, `OnePage.lean`). So the sum over the pages does not depend on the drawing.
5. The matching drawings are those of Damiani, D'Antona and Salemi. The average over all rotations of such a drawing has Z_k(n) crossings (`Upper.lean`).

## Related work

*Three-page crossing numbers of complete bipartite graphs*: [10.5281/zenodo.25609297](https://doi.org/10.5281/zenodo.25609297), [github.com/philipphungerlaender-coder/three-page-crossing-numbers](https://github.com/philipphungerlaender-coder/three-page-crossing-numbers)

## Use of AI

This work is the result of a cooperation between the author and a large language model, Claude (Anthropic), with Claude Opus 5.6 at the effort level Max as the main model. The author chose the research direction and decided on the steps of the work. The model was used substantially in all parts, that is, for the mathematical arguments, the programs, the formal proofs, the literature search and the text. See the section "Tool and computational resource disclosure" of the paper.

## License

Lean files and programs: Apache License 2.0. Paper: CC BY 4.0.
