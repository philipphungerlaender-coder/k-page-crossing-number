/-!
# The k-page crossing number of the complete graph: the statements

This file contains only the definitions and the statements, without proofs. The proofs are in the library `KPageCrossing`.
`lake comparator` checks that the library proves exactly these statements and uses only the three standard axioms of Lean
(configuration in `comparator.json`).

A `k`-page book drawing of a graph places all vertices on a line (the spine) and draws every edge in one of `k` half-planes (the pages) bounded by the spine.

* `crossing_number`: for the complete graph `K_n`, the least possible number of crossings is the number `Z_k(n)` that de Klerk, Pasechnik and Salazar
  conjectured in 2012 (arXiv:1207.5701, Conjecture 7).
* `crossing_lemma`: a lower bound for the number of crossings in a `k`-page drawing of any graph.
* `book_constant`: the constant in such a bound cannot be larger than `(2 k + 1) / (3 k (k + 1)²)`, that is, `1 + 1 / (2 k)` times the constant in `crossing_lemma`. For one page this number is `1 / 4`.
* `one_page_midrange`: for one page, the constant is at least `0.23`. So the best constant for one page lies between `0.23` and `0.25`.
* `one_page_degree`, `one_page_degree_sharp`: for one page and graphs with maximum degree at most `4 w + 1`, a lower bound that is sharp up to a number
  that depends only on `w`. For graphs that are almost regular it gives the constant `1 / 4`.
-/
namespace KPageCrossing

/-! ## Definitions -/

/-- A book drawing of `K_n` with `k` pages: pairwise different positions for the vertices on the spine and a page for every edge. -/
structure BookDrawing (n k : Nat) where
  /-- positions of the vertices -/
  pos : Fin n → Nat
  pos_inj : ∀ i j, pos i = pos j → i = j
  /-- the page of the edge between `i` and `j` -/
  page : Fin n → Fin n → Fin k
  page_symm : ∀ i j, page i j = page j i

/-- `∑ i : Fin n, F i` -/
def sumFin (n : Nat) (F : Fin n → Nat) : Nat := ((List.finRange n).map F).sum

/-- Number of crossings: quadruples of vertices `a, b, c, d` in this order on the spine such that the edges `a c` and `b d` lie on the same page. -/
def crossings {n k : Nat} (D : BookDrawing n k) : Nat :=
  sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
    if (D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d) ∧ D.page a c = D.page b d then 1 else 0

/-- `c` is the `k`-page crossing number of `K_n`: some drawing has `c` crossings and no drawing has fewer. -/
def IsCrossingNumber (n k c : Nat) : Prop :=
  (∃ D : BookDrawing n k, crossings D = c) ∧ ∀ D : BookDrawing n k, c ≤ crossings D

/-- the function `F (r, n)` of de Klerk, Pasechnik and Salazar -/
def F (r n : Rat) : Rat := r * (r * r - 3 * r + 2) * (2 * n - 3 - r) / 24

/-- The number `Z_k(n) = (n mod k) F (⌊n / k⌋ + 1, n) + (k - n mod k) F (⌊n / k⌋, n)` of de Klerk, Pasechnik and Salazar.
In Lean, `n / k` is the integer part of the quotient and `n % k` is the remainder. -/
def Z (k n : Nat) : Rat :=
  ((n % k : Nat) : Rat) * F (((n / k : Nat) : Rat) + 1) n + ((k : Rat) - ((n % k : Nat) : Rat)) * F ((n / k : Nat) : Rat) n

/-- A book drawing with `k` pages of any graph with `n` vertices: pairwise different positions for the vertices on the spine and a page for every edge. -/
structure GraphDrawing (n k : Nat) where
  /-- positions of the vertices -/
  pos : Fin n → Nat
  pos_inj : ∀ i j, pos i = pos j → i = j
  /-- the page of the edge between `i` and `j`, or `none` if there is no such edge -/
  page : Fin n → Fin n → Option (Fin k)
  page_symm : ∀ i j, page i j = page j i

/-- number of edges -/
def GraphDrawing.edges {n k : Nat} (D : GraphDrawing n k) : Nat :=
  sumFin n fun a => sumFin n fun b => if D.pos a < D.pos b ∧ D.page a b ≠ none then 1 else 0

/-- number of neighbours of the vertex `v` -/
def GraphDrawing.degree {n k : Nat} (D : GraphDrawing n k) (v : Fin n) : Nat :=
  sumFin n fun u => if u ≠ v ∧ D.page v u ≠ none then 1 else 0

/-- number of crossings -/
def GraphDrawing.crossings {n k : Nat} (D : GraphDrawing n k) : Nat :=
  sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
    if (D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d) ∧ D.page a c ≠ none ∧ D.page a c = D.page b d then 1 else 0

/-- number of edges that cross the edge between `u` and `v`, for `u` before `v` on the spine -/
def GraphDrawing.edgeCrossings {n k : Nat} (D : GraphDrawing n k) (u v : Fin n) : Nat :=
  sumFin n fun a => sumFin n fun b =>
    if (D.pos u < D.pos a ∧ D.pos a < D.pos v) ∧ (D.pos b < D.pos u ∨ D.pos v < D.pos b) ∧ D.page u v ≠ none ∧ D.page a b = D.page u v then 1 else 0

/-! ## Statements -/

/-- The `k`-page crossing number of the complete graph `K_n` is `Z_k(n)`, for all `k ≥ 1` and all `n`. -/
theorem crossing_number (n k c : Nat) (hk : 1 ≤ k) : IsCrossingNumber n k c ↔ (c : Rat) = Z k n := sorry

/-- The crossing number exists. -/
theorem exists_crossing_number (n k : Nat) (hk : 1 ≤ k) : ∃ c, IsCrossingNumber n k c := sorry

/-- For two pages the formula is the number `Z(n)` of the Harary–Hill conjecture. This case was proved by Ábrego, Aichholzer, Fernández-Merchant, Ramos and Salazar. -/
theorem crossing_number_two (n c : Nat) : IsCrossingNumber n 2 c ↔ 4 * c = n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) := sorry

/-- A crossing lemma for `k` pages: a drawing with `n` vertices and `e ≥ (k + 1) n` edges has at least `e (e - (k + 1) n) (2 e - (k + 1) n) / (3 (k + 1)² n²)` crossings. -/
theorem crossing_lemma {n k : Nat} (hk : 1 ≤ k) (D : GraphDrawing n k) (h : (k + 1) * n ≤ D.edges) :
    D.edges * (D.edges - (k + 1) * n) * (2 * D.edges - (k + 1) * n) ≤ 3 * (((k + 1) * n) * ((k + 1) * n)) * D.crossings := sorry

/-- The constant in the crossing lemma for `k` pages is at most `(2 k + 1) / (3 k (k + 1)²)`: there are drawings on `k` pages with `n` vertices, `e` edges and at most
`(2 k + 1) e³ / (3 k (k + 1)² n²)` crossings, where `e / n` and `n² / e` are arbitrarily large. The constant in `crossing_lemma` is `2 / (3 (k + 1)²)`. For one page the two numbers are `1 / 4` and `1 / 6`, see also `one_page_midrange`. -/
theorem book_constant (k B : Nat) (hk : 1 ≤ k) : ∃ (n : Nat) (D : GraphDrawing n k), 0 < n ∧ B * n ≤ D.edges ∧ B * D.edges ≤ n * n ∧
    3 * k * ((k + 1) * (k + 1)) * (n * n) * D.crossings ≤ (2 * k + 1) * (D.edges * D.edges * D.edges) := sorry

/-- Every drawing on one page of a graph with `n` vertices and `e` edges has at least `0.23 e³ / n² - 12288 e` crossings. -/
theorem one_page_midrange {n : Nat} (D : GraphDrawing n 1) : 23 * (D.edges * D.edges * D.edges) ≤ 100 * (n * n) * (D.crossings + 12288 * D.edges) := sorry

/-- Every drawing on one page of a graph with `n ≥ w` vertices, `e` edges and maximum degree at most `4 w + 1` has at least
`4 w² e - w (12 w² + 6 w + 1) n / 2 + w (w + 1) (2 w + 1)² / 4` crossings. -/
theorem one_page_degree {n : Nat} (w : Nat) (hw : w ≤ n) (D : GraphDrawing n 1) (h : ∀ v, D.degree v ≤ 4 * w + 1) :
    16 * (w * w) * D.edges + w * (w + 1) * ((2 * w + 1) * (2 * w + 1)) ≤ 4 * D.crossings + 2 * w * (12 * (w * w) + 6 * w + 1) * n := sorry

/-- The ladders show that the bound of `one_page_degree` is sharp up to a number that depends only on `w`. -/
theorem one_page_degree_sharp (w M : Nat) : ∃ D : GraphDrawing (2 * M) 1, (∀ v, D.degree v ≤ 4 * w + 1) ∧ M * (4 * w + 1) ≤ D.edges + 2 * (w * (w + 1)) ∧
    4 * D.crossings + 2 * w * (12 * (w * w) + 6 * w + 1) * (2 * M) ≤ 16 * (w * w) * D.edges + 32 * (w * w * w) * (w + 1) := sorry

/-- There are drawings on one page with `2 M` vertices and at least `M (4 w + 1) - 2 w (w + 1)` edges in which every edge is crossed at most `w (3 w - 2)` times. -/
theorem outer_planar_density (w M : Nat) : ∃ D : GraphDrawing (2 * M) 1, M * (4 * w + 1) ≤ D.edges + 2 * (w * (w + 1)) ∧
    ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ w * (3 * w - 2) := sorry

/-- If no vertex has neighbours on both sides, then a drawing on one page with `n` vertices and `e` edges has at least
`d² e / 2 - d (d + 1) (2 d + 1) n / 12` crossings, for every `d`. This covers two-layer drawings of bipartite graphs. -/
theorem two_layer {n : Nat} (d : Nat) (D : GraphDrawing n 1) (h : ∀ a b c, D.pos a < D.pos b → D.pos b < D.pos c → D.page a b = none ∨ D.page b c = none) :
    6 * (d * d) * D.edges ≤ 12 * D.crossings + d * (d + 1) * (2 * d + 1) * n := sorry

end KPageCrossing
