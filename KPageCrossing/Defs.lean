/-!
# Book drawings of complete graphs: definitions

A `k`-page book drawing of `K_n` places all vertices on a line (the spine) and draws every edge in one of `k` half-planes (the pages) bounded by the spine.
-/
namespace KPageCrossing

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

/-- number of vertices between `u` and `v` on the spine, for `u` before `v` -/
def GraphDrawing.between {n k : Nat} (D : GraphDrawing n k) (u v : Fin n) : Nat :=
  sumFin n fun a => if D.pos u < D.pos a ∧ D.pos a < D.pos v then 1 else 0

/-- The sum of the weights `w_m(f)` of all edges `f`. An edge with `l` vertices between its ends and `o = n - 2 - l` vertices outside has the weight `∑ i < m, min (min l o) i`. -/
def GraphDrawing.weight {n k : Nat} (D : GraphDrawing n k) (m : Nat) : Nat :=
  sumFin n fun u => sumFin n fun v =>
    if D.pos u < D.pos v ∧ D.page u v ≠ none then sumFin m fun i => min (min (D.between u v) (n - 2 - D.between u v)) i.val else 0
end KPageCrossing
