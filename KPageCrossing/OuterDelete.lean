import KPageCrossing.Graphs
/-! Numbers of edges between intervals of vertices, and the graph without an interval of vertices. -/
namespace KPageCrossing.OuterPlanar

/-! ## Edges between intervals -/
/-- `g i j` for `i < j`, and `0` otherwise -/
def above (g : Nat → Nat → Nat) (i j : Nat) : Nat := if i < j then g i j else 0
/-- number of edges `i < j` with `i < a` and `j < c` -/
def initial (g : Nat → Nat → Nat) (a c : Nat) : Nat := sumN a fun i => sumN c fun j => above g i j
/-- number of edges `i < j` with `a ≤ i < b` and `c ≤ j < d` -/
def box (g : Nat → Nat → Nat) (a b c d : Nat) : Nat := sumN (b - a) fun i => sumN (d - c) fun j => above g (a + i) (c + j)

section
variable (g : Nat → Nat → Nat)
/-- inclusion and exclusion -/
theorem box_eq {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : initial g b d + initial g a c = initial g a d + initial g b c + box g a b c d := by
  have key : ∀ (k : Nat) (F : Nat → Nat → Nat), sumN k (fun i => sumN d (F i)) = sumN k (fun i => sumN c (F i)) + sumN k fun i => sumN (d - c) fun j => F i (c + j) := by
    intro k F
    rw [← sumN_add]
    refine sumN_congr fun i _ => ?_
    have := sumN_split (F i) c (d - c)
    rw [show c + (d - c) = d by omega] at this
    exact this
  have e1 := sumN_split (fun i => sumN d fun j => above g i j) a (b - a)
  have e2 := sumN_split (fun i => sumN c fun j => above g i j) a (b - a)
  rw [show a + (b - a) = b by omega] at e1 e2
  have e3 := key (b - a) fun i j => above g (a + i) j
  unfold initial box
  omega
/-- an edge ends after it begins -/
theorem initial_low {a c : Nat} (h : c ≤ a) : initial g a c = initial g c c := by
  have e1 := sumN_split (fun i => sumN c fun j => above g i j) c (a - c)
  rw [show c + (a - c) = a by omega] at e1
  have e2 : (sumN (a - c) fun i => sumN c fun j => above g (c + i) j) = 0 := by
    rw [← sumN_zero (a - c)]
    refine sumN_congr fun i _ => ?_
    rw [← sumN_zero c]
    exact sumN_congr fun j hj => ite_eq_right (by omega)
  unfold initial
  omega
theorem initial_edges (n : Nat) : initial g n n = t2 n g := full2 n g
theorem initial_zero (c : Nat) : initial g 0 c = 0 := rfl

theorem above_le (hg : ∀ i j, g i j ≤ 1) (i j : Nat) : above g i j ≤ 1 := by
  unfold above
  split
  · exact hg i j
  · omega
theorem box_le (hg : ∀ i j, g i j ≤ 1) (a b c d : Nat) : box g a b c d ≤ (b - a) * (d - c) := by
  rw [← sumN_const]
  refine sumN_le fun i _ => ?_
  have := sumN_le (n := d - c) fun j _ => above_le g hg (a + i) (c + j)
  rw [sumN_const, Nat.mul_one] at this
  exact this
/-- pairs of vertices inside an interval -/
theorem inside_le (hg : ∀ i j, g i j ≤ 1) (a b : Nat) : 2 * box g a b a b ≤ (b - a) * (b - a - 1) := by
  have h1 : box g a b a b = t2 (b - a) fun i j => g (a + i) (a + j) := by
    rw [← full2]
    exact sumN_congr fun i _ => sumN_congr fun j _ => by
      unfold above
      by_cases h : i < j
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  have h2 : t2 (b - a) (fun i j => g (a + i) (a + j)) ≤ t2 (b - a) fun _ _ => 1 := t2_le fun i j _ _ => hg _ _
  have h3 := edge_count 1 (b - a)
  omega
/-- no edges -/
theorem box_zero {a b c d : Nat} (h : ∀ i j, a ≤ i → i < b → c ≤ j → j < d → i < j → g i j = 0) : box g a b c d = 0 := by
  unfold box
  rw [← sumN_zero (b - a)]
  refine sumN_congr fun i hi => ?_
  rw [← sumN_zero (d - c)]
  refine sumN_congr fun j hj => ?_
  unfold above
  split
  · next h1 => exact h _ _ (by omega) (by omega) (by omega) (by omega) h1
  · rfl
end

/-! ## The number of edges and of non-edges -/
section
variable (g : Nat → Nat → Nat)
/-- the graph with the absent edges -/
def absent (i j : Nat) : Nat := 1 - g i j
theorem absent_le (i j : Nat) : absent g i j ≤ 1 := by unfold absent; omega
variable (hg : ∀ i j, g i j ≤ 1)
include hg
theorem box_absent {a b c d : Nat} (h : b ≤ c) : box g a b c d + box (absent g) a b c d = (b - a) * (d - c) := by
  unfold box
  rw [← sumN_add, ← sumN_const]
  refine sumN_congr fun i hi => ?_
  rw [← sumN_add]
  have h2 := sumN_const (d - c) 1
  rw [Nat.mul_one] at h2
  refine Eq.trans (sumN_congr fun j hj => ?_) h2
  unfold above absent
  have := hg (a + i) (c + j)
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  omega
theorem inside_absent (a b : Nat) : 2 * (box g a b a b + box (absent g) a b a b) = (b - a) * (b - a - 1) := by
  have h1 : ∀ f : Nat → Nat → Nat, box f a b a b = t2 (b - a) fun i j => f (a + i) (a + j) := by
    intro f
    rw [← full2]
    exact sumN_congr fun i _ => sumN_congr fun j _ => by
      unfold above
      by_cases h : i < j
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [h1, h1, ← t2_add]
  have h2 := edge_count 1 (b - a)
  have h3 : (t2 (b - a) fun i j => g (a + i) (a + j) + absent g (a + i) (a + j)) = t2 (b - a) fun _ _ => 1 := t2_congr fun i j _ _ => by
    have := hg (a + i) (a + j)
    unfold absent
    omega
  omega
end

/-! ## The graph without the vertices `a, …, a + l - 1` -/
/-- the vertices that remain -/
def skip (a l i : Nat) : Nat := if i < a then i else i + l
/-- the graph without the vertices `a, …, a + l - 1` -/
def drop (g : Nat → Nat → Nat) (a l i j : Nat) : Nat := g (skip a l i) (skip a l j)

theorem skip_low {a l i : Nat} (h : i < a) : skip a l i = i := ite_eq_left h
theorem skip_high {a l i : Nat} (h : a ≤ i) : skip a l i = i + l := ite_eq_right (by omega)
theorem sumN_skip_low (F : Nat → Nat) {a l y : Nat} (h : y ≤ a) : sumN y (fun j => F (skip a l j)) = sumN y F :=
  sumN_congr fun j hj => by rw [skip_low (by omega)]
theorem sumN_skip (F : Nat → Nat) {a l y : Nat} (h : a ≤ y) : sumN y (fun j => F (skip a l j)) + sumN (a + l) F = sumN (y + l) F + sumN a F := by
  have e1 := sumN_split (fun j => F (skip a l j)) a (y - a)
  have e2 := sumN_split F (a + l) (y - a)
  rw [show a + (y - a) = y by omega, sumN_skip_low F (Nat.le_refl a)] at e1
  rw [show a + l + (y - a) = y + l by omega] at e2
  have e3 : (sumN (y - a) fun i => F (skip a l (a + i))) = sumN (y - a) fun i => F (a + l + i) :=
    sumN_congr fun i _ => by rw [skip_high (by omega)]; congr 1; omega
  omega

section
variable (g : Nat → Nat → Nat) {a l : Nat}
theorem above_drop (i j : Nat) : above (drop g a l) i j = above g (skip a l i) (skip a l j) := by
  unfold above drop
  have h : i < j ↔ skip a l i < skip a l j := by unfold skip; split <;> split <;> omega
  by_cases h1 : i < j
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h.2 h2)]
theorem initial_drop_low {x y : Nat} (hx : x ≤ a) (hy : y ≤ a) : initial (drop g a l) x y = initial g x y := by
  unfold initial
  simp only [above_drop]
  rw [← sumN_skip_low (fun i => sumN y fun j => above g i j) hx]
  exact sumN_congr fun i _ => sumN_skip_low (fun j => above g (skip a l i) j) hy
theorem initial_drop_across {x y : Nat} (hx : x ≤ a) (hy : a ≤ y) : initial (drop g a l) x y + initial g x (a + l) = initial g x (y + l) + initial g x a := by
  unfold initial
  simp only [above_drop]
  rw [← sumN_add, ← sumN_add]
  refine sumN_congr fun i hi => ?_
  rw [skip_low (by omega)]
  exact sumN_skip (fun j => above g i j) hy
theorem initial_drop_high {x y : Nat} (hx : a ≤ x) (hy : a ≤ y) :
    initial (drop g a l) x y + (initial g (x + l) (a + l) + initial g (a + l) (y + l) + initial g (a + l) a + initial g a (a + l)) =
      initial g (x + l) (y + l) + initial g (x + l) a + initial g (a + l) (a + l) + initial g a (y + l) + initial g a a := by
  have key : ∀ k, (sumN k fun i => sumN y fun j => above g i (skip a l j)) + initial g k (a + l) = initial g k (y + l) + initial g k a := by
    intro k
    unfold initial
    rw [← sumN_add, ← sumN_add]
    exact sumN_congr fun i _ => sumN_skip (fun j => above g i j) hy
  have h1 : initial (drop g a l) x y = sumN x fun i => sumN y fun j => above g (skip a l i) (skip a l j) := by
    unfold initial
    simp only [above_drop]
  have h2 := sumN_skip (fun i => sumN y fun j => above g i (skip a l j)) hx (l := l)
  have k1 := key (a + l)
  have k2 := key (x + l)
  have k3 := key a
  rw [h1]
  omega
end

/-! ## Crossings of an edge -/
/-- number of edges that cross the edge between `x` and `y` -/
def crossed (g : Nat → Nat → Nat) (n x y : Nat) : Nat := box g 0 x (x + 1) y + box g (x + 1) y (y + 1) n
/-- number of edges with an end in the interval from `a` to `b - 1` -/
def touch (g : Nat → Nat → Nat) (n a b : Nat) : Nat := box g a b a b + box g 0 a a b + box g a b b n

section
variable (g : Nat → Nat → Nat) {a l n : Nat} (hal : a + l ≤ n)
include hal
theorem edges_drop : initial (drop g a l) (n - l) (n - l) + touch g n a (a + l) = initial g n n := by
  have h1 := initial_drop_high g (a := a) (l := l) (x := n - l) (y := n - l) (by omega) (by omega)
  rw [show n - l + l = n by omega] at h1
  have b1 := box_eq g (a := a) (b := a + l) (c := a) (d := a + l) (by omega) (by omega)
  have b2 := box_eq g (a := 0) (b := a) (c := a) (d := a + l) (by omega) (by omega)
  have b3 := box_eq g (a := a) (b := a + l) (c := a + l) (d := n) (by omega) (by omega)
  have c1 := initial_low g (a := n) (c := a + l) (by omega)
  have c2 := initial_low g (a := n) (c := a) (by omega)
  have c3 := initial_zero g (a + l)
  have c4 := initial_zero g a
  have c5 := initial_low g (a := a + l) (c := a) (by omega)
  unfold touch
  omega
theorem crossed_drop {x y : Nat} (hxy : x < y) (hy : y < n - l) : crossed (drop g a l) (n - l) x y ≤ crossed g n (skip a l x) (skip a l y) := by
  have p1 := box_eq (drop g a l) (a := 0) (b := x) (c := x + 1) (d := y) (by omega) (by omega)
  have p2 := box_eq (drop g a l) (a := x + 1) (b := y) (c := y + 1) (d := n - l) (by omega) (by omega)
  have z1 := initial_zero (drop g a l) y
  have z2 := initial_zero (drop g a l) (x + 1)
  have z3 := initial_zero g
  have ll := fun (u v : Nat) (h1 : u ≤ a) (h2 : v ≤ a) => initial_drop_low g (l := l) h1 h2
  have lr := fun (u v : Nat) (h1 : u ≤ a) (h2 : a ≤ v) => initial_drop_across g (l := l) h1 h2
  have rr := fun (u v : Nat) (h1 : a ≤ u) (h2 : a ≤ v) => initial_drop_high g (l := l) h1 h2
  have en : n - l + l = n := by omega
  unfold crossed
  by_cases h1 : y < a
  · rw [skip_low (a := a) (l := l) (i := x) (by omega), skip_low (a := a) (l := l) (i := y) h1]
    have q1 := box_eq g (a := 0) (b := x) (c := x + 1) (d := y) (by omega) (by omega)
    have q2 := box_eq g (a := x + 1) (b := y) (c := y + 1) (d := n) (by omega) (by omega)
    have q3 := box_eq g (a := x + 1) (b := y) (c := a) (d := a + l) (by omega) (by omega)
    have c1 := ll x y (by omega) (by omega)
    have c2 := ll x (x + 1) (by omega) (by omega)
    have c3 := lr y (n - l) (by omega) (by omega)
    have c4 := lr (x + 1) (n - l) (by omega) (by omega)
    have c5 := ll y (y + 1) (by omega) (by omega)
    have c6 := ll (x + 1) (y + 1) (by omega) (by omega)
    have d1 := z3 y
    have d2 := z3 (x + 1)
    rw [en] at c3 c4
    omega
  · by_cases h2 : x < a
    · rw [skip_low (a := a) (l := l) (i := x) h2, skip_high (a := a) (l := l) (i := y) (by omega)]
      have q1 := box_eq g (a := 0) (b := x) (c := x + 1) (d := y + l) (by omega) (by omega)
      have q2 := box_eq g (a := x + 1) (b := y + l) (c := y + l + 1) (d := n) (by omega) (by omega)
      have q3 := box_eq g (a := 0) (b := x) (c := a) (d := a + l) (by omega) (by omega)
      have q4 := box_eq g (a := a) (b := a + l) (c := y + l + 1) (d := n) (by omega) (by omega)
      have c1 := lr x y (by omega) (by omega)
      have c2 := ll x (x + 1) (by omega) (by omega)
      have c3 := rr y (n - l) (by omega) (by omega)
      have c4 := lr (x + 1) (n - l) (by omega) (by omega)
      have c5 := rr y (y + 1) (by omega) (by omega)
      have c6 := lr (x + 1) (y + 1) (by omega) (by omega)
      have d1 := z3 (y + l)
      have d2 := z3 (x + 1)
      have d3 := z3 a
      have d4 := z3 (a + l)
      rw [en] at c3 c4
      rw [show y + 1 + l = y + l + 1 by omega] at c5 c6
      omega
    · rw [skip_high (a := a) (l := l) (i := x) (by omega), skip_high (a := a) (l := l) (i := y) (by omega)]
      have q1 := box_eq g (a := 0) (b := x + l) (c := x + l + 1) (d := y + l) (by omega) (by omega)
      have q2 := box_eq g (a := x + l + 1) (b := y + l) (c := y + l + 1) (d := n) (by omega) (by omega)
      have q3 := box_eq g (a := a) (b := a + l) (c := x + l + 1) (d := y + l) (by omega) (by omega)
      have c1 := rr x y (by omega) (by omega)
      have c2 := rr x (x + 1) (by omega) (by omega)
      have c3 := rr y (n - l) (by omega) (by omega)
      have c4 := rr (x + 1) (n - l) (by omega) (by omega)
      have c5 := rr y (y + 1) (by omega) (by omega)
      have c6 := rr (x + 1) (y + 1) (by omega) (by omega)
      have d1 := z3 (y + l)
      have d2 := z3 (x + l + 1)
      rw [en] at c3 c4
      rw [show y + 1 + l = y + l + 1 by omega] at c5 c6
      rw [show x + 1 + l = x + l + 1 by omega] at c2 c4 c6
      omega
end
end KPageCrossing.OuterPlanar
