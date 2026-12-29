/-!
# The k-page crossing number of the complete graph: the statements

This file contains only the definitions and the statements, without proofs. The proofs are in the library `KPageCrossing`.
`lake comparator` checks that the library proves exactly these statements and uses only the three standard axioms of Lean
(configuration in `comparator.json`).

A `k`-page book drawing of a graph places all vertices on a line (the spine) and draws every edge in one of `k` half-planes (the pages) bounded by the spine.

* `crossing_number`: for the complete graph `K_n`, the least possible number of crossings is the number `Z_k(n)` that de Klerk, Pasechnik and Salazar
  conjectured in 2012 (arXiv:1207.5701, Conjecture 7).
* `crossing_number_sum`: the same number as a sum.
* `optimal_drawings`, `optimal_drawings_split`, `parallel_edges_iff`: which drawings of `K_n` have the least possible number of crossings. If `k` divides `n`, the optimal drawing is unique up to symmetry,
  otherwise the edges of one class of parallel edges can be divided arbitrarily between two pages.
* `optimal_drawings_two_pages`: all drawings of `K_n` on two pages with the least possible number of crossings, for odd `n ≥ 7`. `optimal_drawings_two_pages_count`, `optimal_drawings_two_pages_count_symmetry`:
  the number of these drawings, for fixed vertices and up to symmetry.
* `sorted_drawings`, `optimal_drawings_moves`: all drawings of `K_n` on `k ≥ 2` pages with the least possible number of crossings, for `n ≥ 3 k`. `sorted_drawings_three`: a more explicit description for three pages.
* `optimal_drawings_triangulations`: all drawings of `K_n` on `k ≥ 2` pages with the least possible number of crossings, for `2 k < n ≤ 3 k`.
* `optimal_drawings_three_pages_count`: the number of drawings of `K_n` on three pages with the least possible number of crossings, for fixed vertices and `n ≥ 7`, if `3` does not divide `n`. `optimal_drawings_three_pages_count_symmetry`: the number of these drawings up to symmetry.
* `optimal_drawings_growth`: for fixed `k ≥ 3`, the number of these drawings is `n * 2 ^ (r n / 2)` up to a factor that is bounded in terms of `k`, where `r` is the distance from `n` to the nearest multiple of `k`.
* `dense_graphs`, `dense_graphs_sharp`: a lower bound for graphs with few missing edges, and graphs with equality.
* `one_page_weights`: the inequality for a single page on which the proofs are based. `one_page_weights_sharp`: drawings with equality.
* `crossing_lemma`: a lower bound for the number of crossings in a `k`-page drawing of any graph.
* `book_constant`: the constant in such a bound cannot be larger than `(2 k + 1) / (3 k (k + 1)²)`, that is, `1 + 1 / (2 k)` times the constant in `crossing_lemma`. For one page this number is `1 / 4`.
* `two_page_midrange`: for two pages, the constant is at least `0.08`. So the best constant for two pages lies between `0.08` and `5 / 54`, which is less than `0.093`.
* `one_page_midrange`: for one page, the constant is at least `0.24`. So the best constant for one page lies between `0.24` and `0.25`.
* `one_page_degree`, `one_page_degree_sharp`: for one page and graphs with maximum degree at most `4 w + 1`, a lower bound that is sharp up to a number
  that depends only on `w`. For graphs that are almost regular it gives the constant `1 / 4`.
* `one_page_interval`: for one page and interval graphs, a lower bound with the constant `1 / 4`.
* `one_page_chordal`: among all `d`-connected chordal graphs with `n` vertices, the `d`-th power of a path has the least number of crossings on one page. It has about `d n` edges and `d³ n / 4` crossings, so the constant is `1 / 4` again.
* `one_page_nestings`: for one page and any graph, a lower bound for the number of crossings and nestings together, with the constant `1 / 2`.
* `outer_planar_density`: drawings on one page with many edges in which every edge is crossed only a few times. `outer_planar_edges`: an upper bound for the number of edges in such a drawing.
* `two_layer`: a lower bound for the number of crossings in two-layer drawings. `two_layer_edges`: an upper bound for the number of edges in a two-layer drawing in which every edge is crossed only a few times.
* `triangle_free`: a better lower bound for `k`-page drawings of graphs without triangles.
* `complete_bipartite`: a lower bound for the `k`-page crossing number of the complete bipartite graph `K_{a,b}`. For large `a` and `b` it is `(4 k - 1) / (6 k)` times the
  number of crossings in the drawings of de Klerk, Pasechnik and Salazar (arXiv:1210.2918).
* `complete_few_crossings_total`, `complete_few_crossings`: lower bounds for the number of pages if `K_n` is drawn such that every edge is crossed at most `q` times. For large `q` and `n / √q` the least number of pages is about `n / √(2 q)`.
* `complete_few_nestings`: the same lower bound if the edges of `K_n` are divided into `k` sets such that every edge is nested with at most `q` edges of its own set.
* `complete_triangular`: for `q = l (l + 1) / 2` and large `n`, at least about `n / (l + 2)` pages or sets are necessary. By drawings from the literature, which are described in the paper, this is best possible. `bipartite_triangular`: the same for `K_{m,m}` with separated classes, with `2 m / (l + 2)`.
* `bipartite_strips`: for `K_{m,m}` with separated classes and `q = l (l + 3) / 2`, a drawing with fewer than `2 m / (l + 2)` pages for large `m`.
* `few_nestings_edges`: an upper bound for the number of edges of any graph if its edges are divided into `k` sets such that every edge is nested with at most `q` edges of its own set.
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

/-- number of nestings: pairs of edges on the same page, one of them between the ends of the other one -/
def GraphDrawing.nestings {n k : Nat} (D : GraphDrawing n k) : Nat :=
  sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
    if (D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d) ∧ D.page a d ≠ none ∧ D.page a d = D.page b c then 1 else 0

/-- number of edges on the same page that are nested with the edge between `u` and `v`, for `u` before `v` on the spine: one of the two edges lies between the ends of the other one -/
def GraphDrawing.edgeNestings {n k : Nat} (D : GraphDrawing n k) (u v : Fin n) : Nat :=
  sumFin n fun a => sumFin n fun b =>
    if ((D.pos u < D.pos a ∧ D.pos a < D.pos b ∧ D.pos b < D.pos v) ∨ (D.pos a < D.pos u ∧ D.pos v < D.pos b)) ∧ D.page u v ≠ none ∧ D.page a b = D.page u v then 1 else 0

/-- number of vertices between `u` and `v` on the spine, for `u` before `v` -/
def GraphDrawing.between {n k : Nat} (D : GraphDrawing n k) (u v : Fin n) : Nat :=
  sumFin n fun a => if D.pos u < D.pos a ∧ D.pos a < D.pos v then 1 else 0

/-- The sum of the weights `w_m(f)` of all edges `f`. An edge with `l` vertices between its ends and `o = n - 2 - l` vertices outside has the weight `∑ i < m, min (min l o) i`. -/
def GraphDrawing.weight {n k : Nat} (D : GraphDrawing n k) (m : Nat) : Nat :=
  sumFin n fun u => sumFin n fun v =>
    if D.pos u < D.pos v ∧ D.page u v ≠ none then sumFin m fun i => min (min (D.between u v) (n - 2 - D.between u v)) i.val else 0

/-- A graph is chordal if every cycle with at least four vertices has a chord. Here `c 0, …, c (l - 1)` are the vertices of the cycle, and a chord is an edge between two vertices `c i` and `c j` that do not follow each other on the cycle. -/
def GraphDrawing.Chordal {n k : Nat} (D : GraphDrawing n k) : Prop :=
  ∀ (l : Nat) (c : Nat → Fin n), 4 ≤ l → (∀ i j, i < j → j < l → c i ≠ c j) → (∀ i, i + 1 < l → D.page (c i) (c (i + 1)) ≠ none) → D.page (c (l - 1)) (c 0) ≠ none →
    ∃ i j, i + 2 ≤ j ∧ j < l ∧ ¬ (i = 0 ∧ j = l - 1) ∧ D.page (c i) (c j) ≠ none

/-- A graph is `d`-connected if it has more than `d` vertices and one has to delete at least `d` of them to disconnect it. Here `f` divides the vertices into three classes `0`, `1` and `2`: if the classes `0` and `2` are not empty and no edge joins them,
then the class `1` contains at least `d` vertices. In a complete graph there is no such `f`, and so it is `d`-connected for all `d < n`. -/
def GraphDrawing.Connected {n k : Nat} (D : GraphDrawing n k) (d : Nat) : Prop :=
  d < n ∧ ∀ f : Fin n → Fin 3, (∃ u, f u = 0) → (∃ v, f v = 2) → (∀ u v, f u = 0 → f v = 2 → D.page u v = none) → d ≤ sumFin n fun v => if f v = 1 then 1 else 0

/-! ## Statements -/

/-- The `k`-page crossing number of the complete graph `K_n` is `Z_k(n)`, for all `k ≥ 1` and all `n`. -/
theorem crossing_number (n k c : Nat) (hk : 1 ≤ k) : IsCrossingNumber n k c ↔ (c : Rat) = Z k n := sorry

/-- The crossing number exists. -/
theorem exists_crossing_number (n k : Nat) (hk : 1 ≤ k) : ∃ c, IsCrossingNumber n k c := sorry

/-- For two pages the formula is the number `Z(n)` of the Harary–Hill conjecture. This case was proved by Ábrego, Aichholzer, Fernández-Merchant, Ramos and Salazar. -/
theorem crossing_number_two (n c : Nat) : IsCrossingNumber n 2 c ↔ 4 * c = n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) := sorry

/-- The same number as a sum: `2 c = ∑ (j - 1) (n - 1 - j) (n - k j)`, where `j` runs from `1` to `⌊n / k⌋`. In the summand below, `j = i + 1`. -/
theorem crossing_number_sum (n k c : Nat) (hk : 1 ≤ k) :
    IsCrossingNumber n k c ↔ 2 * c = sumFin (n / k) fun i => i.val * (n - 2 - i.val) * (n - k * (i.val + 1)) := sorry

/-- Optimal drawings, `k` divides `n`: let `k ≥ 2` be a divisor of `n` with `n ≥ 3 k`, and let `r i` be the number of vertices before the vertex `i` on the spine. A drawing of `K_n` on `k` pages has the least possible number of crossings
if and only if, up to edges between consecutive vertices on the circle, every page consists of `n / k` consecutive classes of parallel edges: there are a rotation `t` and a permutation `π` of the pages
such that the edge between `i` and `j` lies on the page `π p`, where `p` is the integer part of `((r i + r j + t) mod n) / (n / k)`. -/
theorem optimal_drawings {n k : Nat} (hk : 2 ≤ k) (hd : k ∣ n) (hn : 3 * k ≤ n) (D : BookDrawing n k) (r : Fin n → Fin n) (hr : ∀ i j, D.pos i < D.pos j ↔ r i < r j) :
    IsCrossingNumber n k (crossings D) ↔ ∃ (t : Nat) (π : Fin k → Fin k), (∀ p q, π p = π q → p = q) ∧
      ∀ i j p, (r i).val + 2 ≤ (r j).val → (r j).val + 2 ≤ (r i).val + n → ((r i).val + (r j).val + t) % n / (n / k) = p.val → D.page i j = π p := sorry

/-- Optimal drawings, `k` does not divide `n`: then the edges of one class of parallel edges can be divided arbitrarily between two pages: every edge outside the class `c` lies on the page `π` of its class,
every edge of the class `c` lies on one of the pages `p` and `q`, and all these drawings of `K_n` have the least possible number of crossings. -/
theorem optimal_drawings_split {n k : Nat} (hk : 1 ≤ k) (hn : k < n) (hd : ¬ k ∣ n) :
    ∃ (c : Nat) (p q : Fin k) (π : Nat → Fin k), c < n ∧ p ≠ q ∧ ∀ D : BookDrawing n k, (∀ i, D.pos i = i.val) →
      (∀ i j, i ≠ j → (i.val + j.val) % n ≠ c → D.page i j = π ((i.val + j.val) % n)) → (∀ i j, i ≠ j → (i.val + j.val) % n = c → D.page i j = p ∨ D.page i j = q) →
      IsCrossingNumber n k (crossings D) := sorry

/-- For `n > 2 k`, except for `n = 5` and `k = 2`: `k` divides `n` if and only if in every drawing of `K_n` on `k` pages with the least possible number of crossings, parallel edges lie on the same page.
Edges between consecutive vertices on the circle are not considered. -/
theorem parallel_edges_iff {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k < n) (h5 : ¬ (n = 5 ∧ k = 2)) :
    k ∣ n ↔ ∀ D : BookDrawing n k, (∀ i, D.pos i = i.val) → IsCrossingNumber n k (crossings D) →
      ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n → (i.val + j.val) % n = (i'.val + j'.val) % n → D.page i j = D.page i' j' := sorry

/-- Two pages and an odd number `n = 2 m + 1 ≥ 7` of vertices. A drawing of `K_n` has the least possible number of crossings if and only if it has the following shape for one of the two pages `p` and a rotation `t`,
where `(i + j + t) mod n` is the number of the class of parallel edges that contains the edge between `i` and `j`, and edges between consecutive vertices on the circle are not considered.
* The classes `m + 2, …, 2 m` lie on the other page.
* The classes `1, …, m` lie on `p`, with one possible exception: an edge that cuts off only one vertex `v` can lie on the other page if the edges from `v` in the classes `0` and `m + 1` lie on `p`.
  This is only possible for the classes `2, …, m - 1`.
* An edge of the class `0` and an edge of the class `m + 1` that cross do not both lie on `p`. -/
theorem optimal_drawings_two_pages {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1) (D : BookDrawing n 2) (hpos : ∀ i, D.pos i = i.val) :
    IsCrossingNumber n 2 (crossings D) ↔ ∃ (t : Nat) (p : Fin 2),
      (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → m + 2 ≤ (i.val + j.val + t) % n → D.page i j ≠ p) ∧
      (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → 1 ≤ (i.val + j.val + t) % n → (i.val + j.val + t) % n ≤ m → D.page i j = p ∨
        (2 ≤ (i.val + j.val + t) % n ∧ (i.val + j.val + t) % n + 1 ≤ m ∧ ∃ v u w : Fin n,
          (((i.val + 1) % n = v.val ∧ (v.val + 1) % n = j.val) ∨ ((j.val + 1) % n = v.val ∧ (v.val + 1) % n = i.val)) ∧
          (v.val + u.val + t) % n = 0 ∧ (v.val + w.val + t) % n = m + 1 ∧ D.page v u = p ∧ D.page v w = p)) ∧
      (∀ i i' j j', i < i' → i' < j → j < j' →
        (((i.val + j.val + t) % n = 0 ∧ (i'.val + j'.val + t) % n = m + 1) ∨ ((i.val + j.val + t) % n = m + 1 ∧ (i'.val + j'.val + t) % n = 0)) → D.page i j ≠ p ∨ D.page i' j' ≠ p) := sorry

/-- Two pages and an odd number `n = 2 m + 1` of vertices, `m ≥ 3`: there are exactly `n (3 m - 4) 2 ^ (m - 3)` drawings of `K_n` with the vertices `0, …, n - 1` in this order and with the least possible number of crossings.
Here two drawings count as the same if they agree on all edges between vertices that are not neighbors on the circle, possibly after an exchange of the two pages. -/
theorem optimal_drawings_two_pages_count {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1) :
    ∃ f : Fin (n * ((3 * m - 4) * 2 ^ (m - 3))) → BookDrawing n 2,
      (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 2 (crossings (f a))) ∧
      (∀ a b, ((∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (f a).page i j = (f b).page i j) ∨
        (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (f a).page i j ≠ (f b).page i j)) → a = b) ∧
      ∀ D : BookDrawing n 2, (∀ i, D.pos i = i.val) → IsCrossingNumber n 2 (crossings D) →
        ∃ a, (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D.page i j = (f a).page i j) ∨
          (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D.page i j ≠ (f a).page i j) := sorry

/-- Two pages and an odd number `n = 2 m + 1` of vertices, `m ≥ 3`: the number `N` of drawings of `K_n` with the least possible number of crossings, up to symmetry. The vertices `0, …, n - 1` lie on the circle in this order.
`S D D'` means that some rotation or reflection `σ` of the circle, together with a permutation `π` of the pages, maps `D` to `D'`, up to edges between consecutive vertices. -/
theorem optimal_drawings_two_pages_count_symmetry {n m N : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
    (hN : 2 * N = (3 * m - 4) * 2 ^ (m - 3) + if m % 2 = 0 then 2 ^ ((m - 2) / 2) else 3 * 2 ^ ((m - 3) / 2)) (S : BookDrawing n 2 → BookDrawing n 2 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 2 → Fin 2), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin N → BookDrawing n 2, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 2 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 2, (∀ i, D.pos i = i.val) → IsCrossingNumber n 2 (crossings D) → ∃ a, S (f a) D := sorry

/-- Let `m` be the integer part of `(n - 1) / k`, and let `c` be the `k`-page crossing number of `K_n`. A drawing on `k` pages of a graph with `n` vertices in which only `t` edges are missing
has at least `c - t m (m - 1) / 2` crossings. -/
theorem dense_graphs {n k c t m : Nat} (hk : 2 ≤ k) (hc : IsCrossingNumber n k c) (hm : m = (n - 1) / k) (D : GraphDrawing n k) (ht : 2 * (D.edges + t) = n * (n - 1)) :
    2 * c ≤ 2 * D.crossings + t * (m * (m - 1)) := sorry

/-- The bound of `dense_graphs` is sharp for `t ≤ (n - k m) (n - 2 m + 1) / 2`, and for even `n` and odd `m` also for `t ≤ (n - k m) (n - 2 m + 2) / 2`. -/
theorem dense_graphs_sharp {n k c t m : Nat} (hk : 2 ≤ k) (hn : k < n) (hc : IsCrossingNumber n k c) (hm : m = (n - 1) / k)
    (ht : 2 * t ≤ (n - k * m) * (n - 2 * m + 1) ∨ (n % 2 = 0 ∧ m % 2 = 1 ∧ 2 * t ≤ (n - k * m) * (n - 2 * m + 2))) :
    ∃ D : GraphDrawing n k, 2 * (D.edges + t) = n * (n - 1) ∧ 2 * c = 2 * D.crossings + t * (m * (m - 1)) := sorry

/-- One page: for `1 ≤ m ≤ (n - 1) / 2` a drawing on one page has at least `∑ w_m(f) - n (m + 1) m (m - 1) / 6 + (m + 2) (m + 1) m (m - 1) / 8` crossings,
where the sum is over all edges `f`. The weight `w_m(f)` depends only on the number of vertices between the ends of `f`. -/
theorem one_page_weights {n m : Nat} (D : GraphDrawing n 1) (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) :
    24 * D.weight m + 3 * ((m + 2) * (m + 1) * m * (m - 1)) ≤ 24 * D.crossings + 4 * n * ((m + 1) * m * (m - 1)) := sorry

/-- The bound in `one_page_weights` is sharp: there is equality if the graph consists of `m` or `m + 1` consecutive classes of parallel edges. -/
theorem one_page_weights_sharp {n m r t : Nat} (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) (hr : r = m ∨ r = m + 1) (D : GraphDrawing n 1) (hpos : ∀ i, D.pos i = i.val)
    (h : ∀ i j, i ≠ j → (D.page i j ≠ none ↔ (i.val + j.val + t) % n < r)) :
    24 * D.weight m + 3 * ((m + 2) * (m + 1) * m * (m - 1)) = 24 * D.crossings + 4 * n * ((m + 1) * m * (m - 1)) := sorry

/-- A crossing lemma for `k` pages: a drawing with `n` vertices and `e ≥ (k + 1) n` edges has at least `e (e - (k + 1) n) (2 e - (k + 1) n) / (3 (k + 1)² n²)` crossings. -/
theorem crossing_lemma {n k : Nat} (hk : 1 ≤ k) (D : GraphDrawing n k) (h : (k + 1) * n ≤ D.edges) :
    D.edges * (D.edges - (k + 1) * n) * (2 * D.edges - (k + 1) * n) ≤ 3 * (((k + 1) * n) * ((k + 1) * n)) * D.crossings := sorry

/-- Every drawing on two pages of a graph with `n` vertices and `e` edges has at least `0.08 e³ / n² - 0.5 e² / n` crossings. -/
theorem two_page_midrange {n : Nat} (D : GraphDrawing n 2) : 8 * (D.edges * D.edges * D.edges) ≤ 100 * (n * n) * D.crossings + 50 * n * (D.edges * D.edges) := sorry

/-- The constant in the crossing lemma for `k` pages is at most `(2 k + 1) / (3 k (k + 1)²)`: there are drawings on `k` pages with `n` vertices, `e` edges and at most
`(2 k + 1) e³ / (3 k (k + 1)² n²)` crossings, where `e / n` and `n² / e` are arbitrarily large. The constant in `crossing_lemma` is `2 / (3 (k + 1)²)`. For one page the two numbers are `1 / 4` and `1 / 6`, see also `one_page_midrange`. -/
theorem book_constant (k B : Nat) (hk : 1 ≤ k) : ∃ (n : Nat) (D : GraphDrawing n k), 0 < n ∧ B * n ≤ D.edges ∧ B * D.edges ≤ n * n ∧
    3 * k * ((k + 1) * (k + 1)) * (n * n) * D.crossings ≤ (2 * k + 1) * (D.edges * D.edges * D.edges) := sorry

/-- Every drawing on one page of a graph with `n` vertices and `e` edges has at least `0.24 e³ / n² - 2 e² / n` crossings. -/
theorem one_page_midrange {n : Nat} (D : GraphDrawing n 1) : 24 * (D.edges * D.edges * D.edges) ≤ 100 * (n * n) * D.crossings + 200 * n * (D.edges * D.edges) := sorry

/-- Every drawing on one page of a graph with `n ≥ w` vertices, `e` edges and maximum degree at most `4 w + 1` has at least
`4 w² e - w (12 w² + 6 w + 1) n / 2 + w (w + 1) (2 w + 1)² / 4` crossings. -/
theorem one_page_degree {n : Nat} (w : Nat) (hw : w ≤ n) (D : GraphDrawing n 1) (h : ∀ v, D.degree v ≤ 4 * w + 1) :
    16 * (w * w) * D.edges + w * (w + 1) * ((2 * w + 1) * (2 * w + 1)) ≤ 4 * D.crossings + 2 * w * (12 * (w * w) + 6 * w + 1) * n := sorry

/-- The ladders show that the bound of `one_page_degree` is sharp up to a number that depends only on `w`. -/
theorem one_page_degree_sharp (w M : Nat) : ∃ D : GraphDrawing (2 * M) 1, (∀ v, D.degree v ≤ 4 * w + 1) ∧ M * (4 * w + 1) ≤ D.edges + 2 * (w * (w + 1)) ∧
    4 * D.crossings + 2 * w * (12 * (w * w) + 6 * w + 1) * (2 * M) ≤ 16 * (w * w) * D.edges + 32 * (w * w * w) * (w + 1) := sorry

/-- Interval graphs: let two different vertices `u` and `v` be adjacent if and only if the intervals from `l u` to `r u` and from `l v` to `r v` have a common point. Then every drawing on one page has at least
`e³ / (4 n²) - 3 e² / n` crossings. The ladders are interval graphs, so the constant `1 / 4` is best possible. -/
theorem one_page_interval {n : Nat} (D : GraphDrawing n 1) (l r : Fin n → Nat) (hlr : ∀ v, l v ≤ r v) (h : ∀ u v, u ≠ v → (D.page u v ≠ none ↔ l u ≤ r v ∧ l v ≤ r u)) :
    D.edges * D.edges * D.edges ≤ 4 * (n * n) * D.crossings + 12 * n * (D.edges * D.edges) := sorry

/-- Among all `d`-connected chordal graphs with `n` vertices, the `d`-th power of a path has the least number of crossings on one page. In this graph, two vertices are adjacent if and only if they differ by at most `d`. It is itself chordal and `d`-connected.
It has a drawing `P` such that every drawing `D` of a `d`-connected chordal graph with `n` vertices has at least as many crossings. For `c = ⌈d (d - 2) (2 d - 1) / 8⌉`, the number of crossings of `P` lies between `c (n - 2 d)` and `c n`.
In Lean, `(a + 7) / 8` is the number `a / 8`, rounded up, and `a - b` is `0` for `a < b`. -/
theorem one_page_chordal {n d : Nat} (h : d < n) : ∃ P : GraphDrawing n 1, (∀ u v : Fin n, P.page u v ≠ none ↔ u ≠ v ∧ u.val ≤ v.val + d ∧ v.val ≤ u.val + d) ∧ P.Chordal ∧ P.Connected d ∧
    (∀ D : GraphDrawing n 1, D.Chordal → D.Connected d → P.crossings ≤ D.crossings) ∧
    (d * (d - 2) * (2 * d - 1) + 7) / 8 * (n - 2 * d) ≤ P.crossings ∧ P.crossings ≤ (d * (d - 2) * (2 * d - 1) + 7) / 8 * n := sorry

/-- Every drawing on one page of a graph with `n` vertices and `e` edges has together at least `e³ / (2 n²) - 6 e² / n` crossings and nestings. -/
theorem one_page_nestings {n : Nat} (D : GraphDrawing n 1) :
    D.edges * D.edges * D.edges ≤ 2 * (n * n) * (D.crossings + D.nestings) + 12 * n * (D.edges * D.edges) := sorry

/-- There are drawings on one page with `2 M` vertices and at least `M (4 w + 1) - 2 w (w + 1)` edges in which every edge is crossed at most `w (3 w - 2)` times. -/
theorem outer_planar_density (w M : Nat) : ∃ D : GraphDrawing (2 * M) 1, M * (4 * w + 1) ≤ D.edges + 2 * (w * (w + 1)) ∧
    ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ w * (3 * w - 2) := sorry

/-- An upper bound for the number of edges of outer `q`-planar graphs: if every edge is crossed at most `q` times and
`q ≤ (20 s)²`, then there are at most `(28 s + 3) n` edges. For large `q` this is about `(7 / 5) √q n`. -/
theorem outer_planar_edges {n q s : Nat} (hs : 1 ≤ s) (hq : q ≤ (20 * s) * (20 * s)) (D : GraphDrawing n 1)
    (h : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ q) : D.edges ≤ (28 * s + 3) * n := sorry

/-- If no vertex has neighbours on both sides, then a drawing on one page with `n` vertices and `e` edges has at least
`d² e / 2 - d (d + 1) (2 d + 1) n / 12` crossings, for every `d`. This covers two-layer drawings of bipartite graphs. -/
theorem two_layer {n : Nat} (d : Nat) (D : GraphDrawing n 1) (h : ∀ a b c, D.pos a < D.pos b → D.pos b < D.pos c → D.page a b = none ∨ D.page b c = none) :
    6 * (d * d) * D.edges ≤ 12 * D.crossings + d * (d + 1) * (2 * d + 1) * n := sorry

/-- Two-layer drawings with few crossings on every edge. The first `a` vertices and the last `b` vertices are the two classes, and on the spine the first class comes before the second one.
If every edge is crossed at most `q` times, then there are at most `a + (a - 1) q / t + (b - 1) (t + 1) / 2` edges for every `t ≥ 1`, and also with `a` and `b` exchanged.
For `q = l (l + 1) / 2` and `t = l + 1` this is `(l + 2) (a + b) / 2 - (l + 1)` if `a, b ≥ 1`. -/
theorem two_layer_edges {a b q : Nat} (t : Nat) (D : GraphDrawing (a + b) 1) (h1 : ∀ u v, u.val < a → a ≤ v.val → D.pos u < D.pos v)
    (h2 : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → u.val < a ∧ a ≤ v.val) (h3 : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ q) :
    2 * t * D.edges ≤ 2 * t * a + 2 * q * (a - 1) + t * (t + 1) * (b - 1) ∧ 2 * t * D.edges ≤ 2 * t * b + 2 * q * (b - 1) + t * (t + 1) * (a - 1) := sorry

/-- A drawing on `k` pages of a graph without triangles with `n` vertices and `e` edges has at least
`m (m - 1) e / 2 - m (m + 1) (2 m + 1) n / 24 - k n (m + 1) m (m - 1) / 6 + k (m + 2) (m + 1) m (m - 1) / 8` crossings, for every `m` with `1 ≤ m ≤ (n - 1) / 2`. -/
theorem triangle_free {n k m : Nat} (D : GraphDrawing n k) (h : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → D.page u v = none ∨ D.page v w = none ∨ D.page u w = none)
    (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) : 12 * (m * (m - 1)) * D.edges + 3 * k * ((m + 2) * (m + 1) * m * (m - 1)) ≤
      24 * D.crossings + n * (m * (m + 1) * (2 * m + 1)) + 4 * k * n * ((m + 1) * m * (m - 1)) := sorry

/-- A drawing on `k ≥ 2` pages of the complete bipartite graph `K_{a,b}` has at least `(4 k - 1) a² b² / (24 k³) - a b (a + b - 1) / 4` crossings.
The hypothesis says that two vertices are adjacent if and only if exactly one of them is among the first `a` vertices (these are the classes, not the positions on the spine). -/
theorem complete_bipartite {a b k : Nat} (hk : 2 ≤ k) (D : GraphDrawing (a + b) k) (h : ∀ i j, D.page i j ≠ none ↔ ¬ (i.val < a ↔ j.val < a)) :
    (4 * k - 1) * (a * b * (a * b)) ≤ 6 * (k * k * k) * (4 * D.crossings + a * b * (a + b - 1)) := sorry

/-- Sorted drawings. We write the diagonals of the circle with the vertices `0, …, n - 1` as pairs of numbers `a, b` with `a + 2 ≤ b` and `b + 2 ≤ a + n`, where `a` and `a + n` are the same vertex, so that `b, a + n` is the same diagonal as `a, b`.
Let `P` be a numbering of the diagonals (`h1`, `h2`): `P b (a + n) = P a b + k`, and `P a b` does not decrease if `a` or `b` increases. Let two diagonals lie on the same page if and only if their numbers are congruent modulo `k` (`h3`).
For `n > 2 k` this drawing of `K_n` has the least possible number of crossings if and only if the following holds with `m = ⌊(n - 1) / k⌋` for any two diagonals `a, b` and `a', b'` that cross, where `a < a' < b < b' < a + n`.
If the classes `a + b` and `a' + b'` differ by at most `m`, then `P a' b' ≤ P a b + 1`, and if they differ by more than `m`, then `P a' b' ≥ P a b + 1`. -/
theorem sorted_drawings {n k : Nat} (hk : 2 ≤ k) (hn : 2 * k < n) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val) (P : Nat → Nat → Nat)
    (h1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + k)
    (h2 : ∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → b ≤ b' → P a b ≤ P a' b')
    (h3 : ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
      (D.page i j = D.page i' j' ↔ P i.val j.val % k = P i'.val j'.val % k)) :
    IsCrossingNumber n k (crossings D) ↔ ∀ a a' b b', a < a' → a' < b → b < b' → b' < a + n →
      (a' - a + (b' - b) ≤ (n - 1) / k → P a' b' ≤ P a b + 1) ∧ ((n - 1) / k < a' - a + (b' - b) → P a b + 1 ≤ P a' b') := sorry

/-- The other optimal drawings. A move (`M D D'`) takes three consecutive vertices `u`, `v`, `w` on the circle, where `v` has the same number of diagonals on two pages, and moves the diagonal between `u` and `w` from one of these pages to the other.
Here `deg D v p` is the number of diagonals at the vertex `v` on the page `p`, and edges between consecutive vertices on the circle are not considered.
* For `n > 2 k`, a move leads from a drawing of `K_n` with the least possible number of crossings to another one.
* For `n ≥ 3 k`, at most `n` moves lead from every drawing with the least possible number of crossings to a sorted drawing. The numbering `P` of the sorted drawing is as in `sorted_drawings`. -/
theorem optimal_drawings_moves {n k : Nat} (hk : 2 ≤ k) (hn : 2 * k < n)
    (deg : BookDrawing n k → Fin n → Fin k → Nat)
    (hdeg : ∀ D v p, deg D v p = sumFin n fun x => if x ≠ v ∧ (v.val + 1) % n ≠ x.val ∧ (x.val + 1) % n ≠ v.val ∧ D.page v x = p then 1 else 0)
    (M : BookDrawing n k → BookDrawing n k → Prop)
    (hM : ∀ D D', M D D' ↔ ∃ u v w : Fin n, (u.val + 1) % n = v.val ∧ (v.val + 1) % n = w.val ∧ D'.page u w ≠ D.page u w ∧ deg D v (D.page u w) = deg D v (D'.page u w) ∧
      ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ¬ (i = u ∧ j = w) → ¬ (i = w ∧ j = u) → D'.page i j = D.page i j) :
    (∀ D D', (∀ i, D.pos i = i.val) → (∀ i, D'.pos i = i.val) → M D D' → IsCrossingNumber n k (crossings D) → IsCrossingNumber n k (crossings D')) ∧
    (3 * k ≤ n → ∀ D, (∀ i, D.pos i = i.val) → IsCrossingNumber n k (crossings D) → ∃ (N : Nat) (E : Nat → BookDrawing n k) (P : Nat → Nat → Nat),
      N ≤ n ∧ E 0 = D ∧ (∀ t i, (E t).pos i = i.val) ∧ (∀ t, t < N → M (E t) (E (t + 1))) ∧
      (∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + k) ∧
      (∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → b ≤ b' → P a b ≤ P a' b') ∧
      ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
        ((E N).page i j = (E N).page i' j' ↔ P i.val j.val % k = P i'.val j'.val % k)) := sorry

/-- Three pages: the sorted drawings of `K_n` with the least possible number of crossings, for `n > 6`. Let `m = ⌊(n - 1) / 3⌋`, and let the numbering `P` of a sorted drawing be as in `sorted_drawings`.
A drawing is sorted and has the least possible number of crossings if and only if it has the following shape for some rotation `t`, where `(i + j + t) mod n` is the number of the class of parallel edges that contains the diagonal between `i` and `j`.
There are three classes with the numbers `0 = c 0 < c 1 < c 2 < n = c 3` such that each of the three intervals between them consists of `m - 1` or `m` classes, and there are three different pages `p 0`, `p 1`, `p 2`, where `p (l + 2)` is the page before `p l`.
* The classes between `c l` and `c (l + 1)` lie on the page `p l`.
* Every diagonal of the class `c l` lies on one of the two pages `p l` and `p (l + 2)`.
* If there are `m` classes between `c l` and `c (l + 1)`, then of two crossing diagonals of the classes `c l` and `c (l + 1)` at most one lies on `p l`. If there are `m - 1` classes, then at least one of them lies on `p l`. Here the class `c 3 = n` is the class `0`. -/
theorem sorted_drawings_three {n m : Nat} (hn : 6 < n) (hm : m = (n - 1) / 3) (D : BookDrawing n 3) (hpos : ∀ i, D.pos i = i.val) :
    (IsCrossingNumber n 3 (crossings D) ∧ ∃ P : Nat → Nat → Nat,
      (∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + 3) ∧
      (∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → b ≤ b' → P a b ≤ P a' b') ∧
      ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
        (D.page i j = D.page i' j' ↔ P i.val j.val % 3 = P i'.val j'.val % 3)) ↔
    ∃ (t : Nat) (c : Nat → Nat) (p : Fin 3 → Fin 3), c 0 = 0 ∧ c 3 = n ∧ (∀ l, l < 3 → c l + m ≤ c (l + 1) ∧ c (l + 1) ≤ c l + m + 1) ∧ (∀ l l', p l = p l' → l = l') ∧
      (∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → c l.val < (i.val + j.val + t) % n → (i.val + j.val + t) % n < c (l.val + 1) → D.page i j = p l) ∧
      (∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (i.val + j.val + t) % n = c l.val → D.page i j = p l ∨ D.page i j = p (l + 2)) ∧
      ∀ (l : Fin 3) (i i' j j' : Fin n), i < i' → i' < j → j < j' →
        (((i.val + j.val + t) % n = c l.val ∧ (i'.val + j'.val + t) % n = c (l.val + 1) % n) ∨ ((i.val + j.val + t) % n = c (l.val + 1) % n ∧ (i'.val + j'.val + t) % n = c l.val)) →
        (c (l.val + 1) = c l.val + m + 1 → D.page i j ≠ p l ∨ D.page i' j' ≠ p l) ∧ (c (l.val + 1) = c l.val + m → D.page i j = p l ∨ D.page i' j' = p l) := sorry

/-- The optimal drawings for `2 k < n ≤ 3 k`. A drawing of `K_n` on `k ≥ 2` pages with the vertices `0, …, n - 1` in this order has the least possible number of crossings if and only if every page `p` satisfies the following.
There is a set `T` of `n - 3` diagonals on the page `p` that do not cross each other, and every other diagonal on this page crosses exactly one diagonal on this page.
Here a diagonal is an edge between two vertices that are not consecutive on the circle, and `C i j x y` means that the diagonals `i, j` and `x, y` cross. -/
theorem optimal_drawings_triangulations {n k : Nat} (hk : 2 ≤ k) (h1 : 2 * k < n) (h2 : n ≤ 3 * k) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val)
    (C : Fin n → Fin n → Fin n → Fin n → Prop) (hC : ∀ i j x y, C i j x y ↔ (i < x ∧ x < j ∧ j < y) ∨ (x < i ∧ i < y ∧ y < j)) :
    IsCrossingNumber n k (crossings D) ↔ ∀ p : Fin k, ∃ T : Fin n → Fin n → Bool,
      (∀ i j, T i j = true → i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n ∧ D.page i j = p) ∧
      (sumFin n fun i => sumFin n fun j => if T i j = true then 1 else 0) = n - 3 ∧
      (∀ i j x y, T i j = true → T x y = true → ¬ C i j x y) ∧
      ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D.page i j = p → T i j = false →
        ∃ x y, C i j x y ∧ D.page x y = p ∧ ∀ x' y', C i j x' y' → D.page x' y' = p → x' = x ∧ y' = y := sorry

/-- Three pages and `n ≥ 7` vertices, where `3` does not divide `n`. With `m = ⌊(n - 1) / 3⌋` and `a = 3 * 2 ^ ((n - 1) / 2)` for odd `n` and `a = 17 * 2 ^ ((n - 6) / 2)` for even `n`, let `N = a - (2 m + 13) 2 ^ (m - 2)` if `n = 3 m + 1` and `N = a - (5 m + 17) 2 ^ (m - 2)` if `n = 3 m + 2`.
Then there are exactly `n N` drawings of `K_n` with the vertices `0, …, n - 1` in this order and with the least possible number of crossings.
Here `S D D'` means that `D` and `D'` are the same drawing up to a permutation of the pages, if edges between consecutive vertices on the circle are not considered. -/
theorem optimal_drawings_three_pages_count {n m N : Nat} (hn : 7 ≤ n) (hd : ¬ 3 ∣ n) (hm : m = (n - 1) / 3)
    (hN : N + (if n % 3 = 1 then 2 * m + 13 else 5 * m + 17) * 2 ^ (m - 2) = if n % 2 = 1 then 3 * 2 ^ ((n - 1) / 2) else 17 * 2 ^ ((n - 6) / 2))
    (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j)) :
    ∃ f : Fin (n * N) → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := sorry

/-- The same as `optimal_drawings_three_pages_count`, but now the drawings are also counted only once if they differ by a rotation or a reflection of the circle: Here `S D D'` means that a rotation or a reflection of the vertices `0, …, n - 1` and a permutation of the pages map `D` to `D'`, if edges between consecutive vertices on the circle are not considered.
The number of the drawings is `(N + N') / 2`, where `N` is the number in `optimal_drawings_three_pages_count`. If `n` is odd, then `N' = 2 ^ ⌊(m - 1) / 2⌋`. If `n` is even, then `N' = (3 * 2 ^ ⌊n / 4⌋ + 4 * 2 ^ ⌊(n - 2) / 4⌋ - c * 2 ^ ⌊m / 2⌋) / 2`, where `c = 8` if `n = 3 m + 1` and `c = 7` if `n = 3 m + 2`. -/
theorem optimal_drawings_three_pages_count_symmetry {n m N N' M : Nat} (hn : 7 ≤ n) (hd : ¬ 3 ∣ n) (hm : m = (n - 1) / 3)
    (hN : N + (if n % 3 = 1 then 2 * m + 13 else 5 * m + 17) * 2 ^ (m - 2) = if n % 2 = 1 then 3 * 2 ^ ((n - 1) / 2) else 17 * 2 ^ ((n - 6) / 2))
    (hN' : if n % 2 = 1 then N' = 2 ^ ((m - 1) / 2) else 2 * N' + (if n % 3 = 1 then 8 else 7) * 2 ^ (m / 2) = 3 * 2 ^ (n / 4) + 4 * 2 ^ ((n - 2) / 4))
    (hM : 2 * M = N + N') (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 3 → Fin 3), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin M → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := sorry

/-- For every `k ≥ 3` there is a number `C` such that the following holds for all `n > 2 k`. Let `r` be the distance from `n` to the nearest multiple of `k`, and let `N` be the number of drawings of `K_n` on `k` pages with the vertices `0, …, n - 1` in this order and with the least possible number of crossings.
Then `n ^ 2 * 2 ^ (r n) ≤ C * N ^ 2` and `N ^ 2 ≤ C * (n ^ 2 * 2 ^ (r n))`. So `N` is `n * 2 ^ (r n / 2)` up to a factor that is bounded in terms of `k`.
Here `S D D'` means that `D` and `D'` are the same drawing up to a permutation of the pages, if edges between consecutive vertices on the circle are not considered, and such drawings are counted only once. -/
theorem optimal_drawings_growth {k : Nat} (hk : 3 ≤ k) : ∃ C : Nat, ∀ n r : Nat, 2 * k < n → r = min (n % k) (k - n % k) →
    ∀ S : BookDrawing n k → BookDrawing n k → Prop, (∀ D D', S D D' ↔ ∃ π : Fin k → Fin k, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j)) →
    ∃ (N : Nat) (f : Fin N → BookDrawing n k), (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n k (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      (∀ D : BookDrawing n k, (∀ i, D.pos i = i.val) → IsCrossingNumber n k (crossings D) → ∃ a, S (f a) D) ∧ n ^ 2 * 2 ^ (r * n) ≤ C * N ^ 2 ∧ N ^ 2 ≤ C * (n ^ 2 * 2 ^ (r * n)) := sorry

/-- Drawings of the complete graph `K_n` on `k` pages in which every edge is crossed at most `q` times: if `c` is the `k`-page crossing number of `K_n`, then `4 c ≤ q n (n - 3)`. -/
theorem complete_few_crossings_total {n k q c : Nat} (hk : 1 ≤ k) (hc : IsCrossingNumber n k c) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeCrossings u v ≤ q) : 4 * c ≤ q * (n * (n - 3)) := sorry

/-- Drawings of the complete graph `K_n` on `k` pages in which every edge is crossed at most `q` times. For all numbers `s, t ≥ 1` and `L` with `2 s² L ≤ n` we have
`(s² + (s - 1)²) L² ≤ k (c (L + 1) + 2 q)` with `c = (t + 3) / 2 + q / t`. If `n` is large compared with `√q`, we can choose `s` and `L` such that this gives `k ≥ (1 - o(1)) n / c`.
For `q = l (l + 1) / 2` and `t = l + 1` we have `c = l + 2`. -/
theorem complete_few_crossings {n k q s L : Nat} (t : Nat) (hs : 1 ≤ s) (hn : 2 * (s * s * L) ≤ n) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeCrossings u v ≤ q) : 2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := sorry

/-- The same bound for nested edges: the vertices of the complete graph `K_n` lie on a line, its edges are divided into `k` sets, and every edge is nested with at most `q` edges of its own set. -/
theorem complete_few_nestings {n k q s L : Nat} (t : Nat) (hs : 1 ≤ s) (hn : 2 * (s * s * L) ≤ n) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeNestings u v ≤ q) : 2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := sorry

/-- If `q` is one of the numbers `0, 1, 3, 6, 10, …`, that is, `2 q = l (l + 1)`, then at least `(1 - o(1)) n / (l + 2)` pages are necessary for a drawing of `K_n` in which every edge is crossed at most `q` times,
and at least `(1 - o(1)) n / (l + 2)` sets are necessary if every edge is nested with at most `q` edges of its own set: for every `N` and all large `n` we have `k ≥ (1 - 1 / (N + 1)) n / (l + 2)`. -/
theorem complete_triangular (l N : Nat) : ∃ m, ∀ (n k : Nat) (D : GraphDrawing n k), m ≤ n → (∀ u v, u ≠ v → D.page u v ≠ none) →
    ((∀ u v, D.pos u < D.pos v → 2 * D.edgeCrossings u v ≤ l * (l + 1)) ∨ (∀ u v, D.pos u < D.pos v → 2 * D.edgeNestings u v ≤ l * (l + 1))) →
    N * n ≤ (N + 1) * ((l + 2) * k) := sorry

/-- The same for `K_{m,m}` if the vertices of one class lie before those of the other class: for every `N` and all large `m` we have `k ≥ (1 - 1 / (N + 1)) 2 m / (l + 2)`. -/
theorem bipartite_triangular (l N : Nat) : ∃ m₀, ∀ (m k : Nat) (D : GraphDrawing (m + m) k), m₀ ≤ m → (∀ u v, u.val < m → m ≤ v.val → D.pos u < D.pos v ∧ D.page u v ≠ none) →
    ((∀ u v, D.pos u < D.pos v → 2 * D.edgeCrossings u v ≤ l * (l + 1)) ∨ (∀ u v, D.pos u < D.pos v → 2 * D.edgeNestings u v ≤ l * (l + 1))) →
    N * (2 * m) ≤ (N + 1) * ((l + 2) * k) := sorry

/-- `K_{m,m}` if the vertices of one class lie before those of the other class: for `q = l (l + 3) / 2` with `l ≥ 1`, that is, `q = 2, 5, 9, 14, …`, there is a drawing on `k` pages
in which every edge is crossed at most `q` times if `(2 q + 1) k > (2 l + 1) (m - 1)`. So about `(2 l + 1) m / (2 q + 1)` pages are enough, and this is less than `2 m / (l + 2)`. -/
theorem bipartite_strips {l m k : Nat} (hl : 1 ≤ l) (hk : (2 * l + 1) * (m - 1) < (l * (l + 3) + 1) * k) :
    ∃ D : GraphDrawing (m + m) k, (∀ u v, u.val < m → m ≤ v.val → D.pos u < D.pos v ∧ D.page u v ≠ none) ∧ ∀ u v, D.pos u < D.pos v → 2 * D.edgeCrossings u v ≤ l * (l + 3) := sorry

/-- Any graph with `n ≥ 2` vertices: if the vertices lie on a line and the edges are divided into `k` sets such that every edge is nested with at most `q` edges of its own set,
then there are at most `k (c (n - 2) + 1)` edges with `c = (t + 3) / 2 + q / t`, for every `t ≥ 1`. For `q = l (l + 1) / 2` and `t = l + 1` we have `c = l + 2`. -/
theorem few_nestings_edges {n k q : Nat} (t : Nat) (D : GraphDrawing n k) (hq : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeNestings u v ≤ q) :
    2 * t * D.edges ≤ k * ((t * t + 3 * t + 2 * q) * (n - 2) + 2 * t) := sorry
end KPageCrossing
