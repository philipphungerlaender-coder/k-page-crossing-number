import KPageCrossing.TwoLayer
import KPageCrossing.Hyperbola
import KPageCrossing.OuterEdges
import KPageCrossing.Graphs
/-! Drawings of the complete graph in which every edge is crossed only a few times, or is nested with only a few other edges. -/
namespace KPageCrossing.Defect
open KPageCrossing.OuterPlanar

/-! ## Counting an initial segment -/
/-- number of `x < L` with `f x ≤ q` -/
def low (f : Nat → Nat) (q L : Nat) : Nat := sumN L fun x => if f x ≤ q then 1 else 0
theorem low_le (f : Nat → Nat) (q L : Nat) : low f q L ≤ L := by
  have := sumN_le (n := L) (F := fun x => if f x ≤ q then 1 else 0) (G := fun _ => 1) fun x _ => by split <;> omega
  rw [sumN_const, Nat.mul_one] at this; exact this
theorem low_full {f : Nat → Nat} {q : Nat} : ∀ L, (∀ x, x < L → f x ≤ q) → low f q L = L := fun L h => by
  have := sumN_congr (n := L) (F := fun x => if f x ≤ q then 1 else 0) (G := fun _ => 1) fun x hx => ite_eq_left (h x hx)
  rw [sumN_const, Nat.mul_one] at this; exact this
theorem lt_low {f : Nat → Nat} (hf : ∀ x y, x ≤ y → f x ≤ f y) (q : Nat) : ∀ L x, x < L → (x < low f q L ↔ f x ≤ q)
  | 0, x, hx => absurd hx (by omega)
  | L + 1, x, hx => by
    have e : low f q (L + 1) = low f q L + if f L ≤ q then 1 else 0 := rfl
    by_cases h1 : f L ≤ q
    · rw [e, ite_eq_left h1, low_full L fun y hy => Nat.le_trans (hf y L (by omega)) h1]
      exact ⟨fun _ => Nat.le_trans (hf x L (by omega)) h1, fun _ => hx⟩
    · rw [e, ite_eq_right h1, Nat.add_zero]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h2 | h2
      · exact lt_low hf q L x h2
      · subst h2
        have := low_le f q x
        exact ⟨fun h3 => absurd h3 (by omega), fun h3 => absurd h3 h1⟩
theorem low_anti {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) (q L : Nat) : low g q L ≤ low f q L :=
  sumN_le fun x _ => by
    have := h x
    by_cases h1 : g x ≤ q
    · rw [ite_eq_left h1, ite_eq_left (Nat.le_trans this h1)]; exact Nat.le_refl _
    · rw [ite_eq_right h1]; exact Nat.zero_le _

/-! ## Two classes -/
section
variable {h : Nat → Nat → Nat} {P Q : Nat → Nat} {a b : Nat}
theorem layerCross_swap (i j : Nat) : layerCross (fun y x => h x y) Q P b a j i = layerCross h P Q a b i j := by
  unfold layerCross
  rw [sumN_comm]
  refine sumN_congr fun x _ => sumN_congr fun y _ => ?_
  by_cases c : (P i < P x ∧ Q j < Q y) ∨ (P x < P i ∧ Q y < Q j)
  · rw [ite_eq_left c, ite_eq_left (c.imp And.symm And.symm)]
  · rw [ite_eq_right c, ite_eq_right fun c' => c (c'.imp And.symm And.symm)]
theorem half_root {q R d r : Nat} (hR : 2 * q * (d * d) ≤ R * R) (h : r * r ≤ 2 * q * (a * b)) : 2 * (d * r) ≤ R * (a + b) := by
  refine Nat.mul_self_le_mul_self_iff.1 ?_
  have h1 := Nat.mul_le_mul_right (a * b) hR
  have h0 := Nat.mul_le_mul_left (d * d) h
  have h2 : 4 * (a * b) ≤ (a + b) * (a + b) := by
    rcases Nat.le_total a b with c | c <;> obtain ⟨t, rfl⟩ := Nat.le.dest c <;> grind
  have h3 := Nat.mul_le_mul_left (R * R) h2
  have e1 : 2 * (d * r) * (2 * (d * r)) = 4 * (d * d * (r * r)) := by grind
  have e4 : d * d * (2 * q * (a * b)) = 2 * q * (d * d) * (a * b) := by grind
  have e2 : R * (a + b) * (R * (a + b)) = R * R * ((a + b) * (a + b)) := by grind
  have e3 : R * R * (4 * (a * b)) = 4 * (R * R * (a * b)) := by grind
  omega
/-- Two layers with `a` and `b` vertices: if every edge is crossed at most `q` times and `R / d ≥ √(2 q)`, then there are at most `(R / d + 3) (a + b) / 2` edges. -/
theorem layer_linear {q R d : Nat} (hR : 2 * q * (d * d) ≤ R * R) (hh : ∀ i j, h i j ≤ 1) (hP : ∀ i j, i < a → j < a → P i = P j → i = j) (hQ : ∀ i j, i < b → j < b → Q i = Q j → i = j)
    (hq : ∀ i j, i < a → j < b → h i j ≠ 0 → layerCross h P Q a b i j ≤ q) : 2 * (d * sumN a fun i => sumN b fun j => h i j) ≤ (R + 3 * d) * (a + b) := by
  let e := sumN a fun i => sumN b fun j => h i j
  have h1 : 2 * (d * (e - (2 * a + b))) ≤ R * (a + b) := by
    rcases Nat.le_total e (2 * a + b) with c | c
    · rw [Nat.sub_eq_zero_of_le c, Nat.mul_zero]; exact Nat.zero_le _
    · exact half_root hR (layer_edges hh hP hQ hq (r := e - (2 * a + b)) (by show e = _; omega))
  have h2 : 2 * (d * (e - (2 * b + a))) ≤ R * (a + b) := by
    rcases Nat.le_total e (2 * b + a) with c | c
    · rw [Nat.sub_eq_zero_of_le c, Nat.mul_zero]; exact Nat.zero_le _
    · rw [Nat.add_comm a b]
      refine half_root hR (layer_edges (h := fun y x => h x y) (P := Q) (Q := P) (a := b) (b := a) (fun i j => hh j i) hQ hP (fun j i hj hi h3 => ?_) (r := e - (2 * b + a)) ?_)
      · rw [layerCross_swap]; exact hq i j hi hj h3
      · rw [sumN_comm]; show e = _; omega
  have h3 : 2 * e ≤ (e - (2 * a + b)) + (e - (2 * b + a)) + 3 * (a + b) := by omega
  have h4 := Nat.mul_le_mul_left d h3
  have e1 : d * ((e - (2 * a + b)) + (e - (2 * b + a)) + 3 * (a + b)) = d * (e - (2 * a + b)) + d * (e - (2 * b + a)) + 3 * d * (a + b) := by
    rw [Nat.mul_add, Nat.mul_add]; congr 1; grind
  have e2 : (R + 3 * d) * (a + b) = R * (a + b) + 3 * d * (a + b) := Nat.add_mul _ _ _
  have e3 : d * (2 * e) = 2 * (d * e) := by grind
  show 2 * (d * e) ≤ _
  omega
end
theorem layerCross_parts (g : Nat → Nat → Nat) {a b x y : Nat} (hx : x < a) (hy : y < b) : layerCross g (fun i => i) (fun j => j) a b x y =
    (sumN x fun x' => sumN y fun y' => g x' y') + sumN (a - x - 1) fun u => sumN (b - y - 1) fun w => g (x + 1 + u) (y + 1 + w) := by
  unfold layerCross
  have e1 := sumN_split (fun x' => sumN b fun y' => if (x < x' ∧ y < y') ∨ (x' < x ∧ y' < y) then g x' y' else 0) x (1 + (a - x - 1))
  rw [show x + (1 + (a - x - 1)) = a by omega, sumN_split _ 1 (a - x - 1)] at e1
  have e2 : (sumN 1 fun i => sumN b fun y' => if (x < x + i ∧ y < y') ∨ (x + i < x ∧ y' < y) then g (x + i) y' else 0) = 0 := by
    show 0 + (sumN b fun y' => if (x < x + 0 ∧ y < y') ∨ (x + 0 < x ∧ y' < y) then g (x + 0) y' else 0) = 0
    rw [sumN_congr (G := fun _ => 0) fun y' _ => ite_eq_right (by omega), sumN_zero]
  rw [e1, e2, Nat.zero_add]
  congr 1
  · refine sumN_congr fun x' hx' => ?_
    rw [← sumN_lt (fun y' => g x' y') y b (by omega)]
    refine sumN_congr fun y' _ => ?_
    by_cases c : y' < y
    · rw [ite_eq_left c, ite_eq_left (Or.inr ⟨hx', c⟩)]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  · refine sumN_congr fun u _ => ?_
    have e3 := sumN_split (fun y' => if (x < x + (1 + u) ∧ y < y') ∨ (x + (1 + u) < x ∧ y' < y) then g (x + (1 + u)) y' else 0) (y + 1) (b - y - 1)
    rw [show y + 1 + (b - y - 1) = b by omega] at e3
    rw [e3, sumN_congr (n := y + 1) (G := fun _ => 0) fun y' _ => ite_eq_right (by omega), sumN_zero, Nat.zero_add]
    refine sumN_congr fun w _ => ?_
    rw [ite_eq_left (Or.inl ⟨by omega, by omega⟩), ← Nat.add_assoc]

/-! ## Edges between two classes, one class after the other -/
/-- One page between two classes with `M` vertices each: `g x y = 1` if there is an edge between the vertex `x` of the first class and the vertex `y` of the second class.
Two edges cross if both ends of one of them come first in their classes. Every edge is crossed at most `q` times. -/
structure Thin (g : Nat → Nat → Nat) (M q : Nat) : Prop where
  le : ∀ x y, g x y ≤ 1
  few : ∀ x y, x < M → y < M → g x y ≠ 0 → (sumN x fun x' => sumN y fun y' => g x' y') + (sumN (M - x - 1) fun u => sumN (M - y - 1) fun w => g (x + 1 + u) (y + 1 + w)) ≤ q

section
variable (g : Nat → Nat → Nat) (q L M : Nat)
/-- number of edges between the first `p` vertices of the first class and the first `j` blocks of the second class. Every block consists of `L` vertices. -/
def early (j p : Nat) : Nat := sumN (j * L) fun y => sumN p fun x => g x y
/-- the first vertices of the first class, as long as there are at most `q` edges between them and the first `j` blocks -/
def bar (j : Nat) : Nat := low (early g L j) q M
/-- number of edges between the vertex `x` and the block `j` -/
def row (j x : Nat) : Nat := sumN L fun y => g x (j * L + y)
theorem early_mono (j : Nat) : ∀ x y, x ≤ y → early g L j x ≤ early g L j y := fun _ _ hxy => sumN_le fun _ _ => sumN_mono _ hxy
theorem early_step (j p : Nat) : early g L (j + 1) p = early g L j p + sumN p (row g L j) := by
  unfold early row
  rw [Nat.succ_mul j L, sumN_split, sumN_comm p L]
theorem early_all (p : Nat) : ∀ J, (sumN J fun j => sumN p (row g L j)) = early g L J p
  | 0 => by unfold early; rw [Nat.zero_mul]; rfl
  | J + 1 => by rw [early_step, ← early_all p J]; rfl
theorem bar_anti (j : Nat) : bar g q L M (j + 1) ≤ bar g q L M j := low_anti (fun x => by rw [early_step]; exact Nat.le_add_right _ _) q M
theorem bar_le (j : Nat) : bar g q L M j ≤ M := low_le _ _ _
theorem early_bar (j : Nat) : early g L j (bar g q L M j - 1) ≤ q := by
  rcases Nat.eq_zero_or_pos (bar g q L M j) with h0 | h0
  · rw [h0]
    show (sumN (j * L) fun _ => 0) ≤ q
    rw [sumN_zero]; exact Nat.zero_le _
  · have h1 := bar_le g q L M j
    exact (lt_low (early_mono g L j) q M (bar g q L M j - 1) (by omega)).1 (show bar g q L M j - 1 < bar g q L M j by omega)
theorem few_left (j : Nat) : sumN (bar g q L M (j + 1) - 1) (row g L j) ≤ q := by
  have h1 := early_bar g q L M (j + 1)
  rw [early_step] at h1
  omega

variable {g q L M} (H : Thin g M q)
include H
/-- all edges at the block `j` start before `bar j` -/
theorem row_zero {j x : Nat} (hj : (j + 1) * L ≤ M) (hx : x < M) (h : bar g q L M j ≤ x) : row g L j x = 0 := by
  unfold row
  refine (sumN_congr fun y hy => ?_).trans (sumN_zero L)
  refine Classical.byContradiction fun h1 => ?_
  have h2 := H.few x (j * L + y) hx (by rw [Nat.succ_mul] at hj; omega) h1
  have h3 : early g L j x ≤ q := by
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_right _ _) h2)
    unfold early
    rw [sumN_comm]
    exact sumN_le fun x' _ => sumN_mono _ (by omega)
  have h4 := (lt_low (early_mono g L j) q M x hx).2 h3
  unfold bar at h
  omega
/-- the edges between the block `j` and an interval of the first class -/
theorem piece {R d a w j : Nat} (hR : 2 * q * (d * d) ≤ R * R) (hj : (j + 1) * L ≤ M) (ha : a + w ≤ M) :
    2 * (d * sumN w fun x => row g L j (a + x)) ≤ (R + 3 * d) * (w + L) := by
  rw [Nat.succ_mul] at hj
  refine layer_linear (h := fun x y => g (a + x) (j * L + y)) (P := fun x => x) (Q := fun y => y) hR (fun _ _ => H.le _ _) (fun _ _ _ _ h1 => h1) (fun _ _ _ _ h1 => h1) fun x y hx hy h1 => ?_
  have h2 := H.few (a + x) (j * L + y) (by omega) (by omega) h1
  rw [layerCross_parts _ hx hy]
  refine Nat.le_trans (Nat.add_le_add ?_ ?_) h2
  · refine Nat.le_trans (sumN_le fun x' _ => ?_) (sumN_part (fun x' => sumN (j * L + y) fun y' => g x' y') (a := a) (k := x) (by omega))
    exact sumN_part (fun y' => g (a + x') y') (a := j * L) (k := y) (by omega)
  · refine Nat.le_trans (sumN_le fun u _ => ?_) (sumN_mono _ (show w - x - 1 ≤ _ by omega))
    refine Nat.le_trans (sumN_le fun v _ => ?_) (sumN_mono _ (show L - y - 1 ≤ _ by omega))
    show g (a + (x + 1 + u)) (j * L + (y + 1 + v)) ≤ _
    rw [show a + (x + 1 + u) = a + x + 1 + u by omega, show j * L + (y + 1 + v) = j * L + y + 1 + v by omega]
    exact Nat.le_refl _

/-! ## The strip -/
variable (g L) (s N : Nat)
/-- The vertices of the first class that are used for the block `j`: the blocks `i` with `|i - j| < s`. This is the first one. -/
def lo (j : Nat) : Nat := (j + 1) * L - s * L
/-- the end of this interval -/
def up (j : Nat) : Nat := min (j * L + s * L) (N * L)
/-- number of edges between the block `j` and these vertices -/
def win (j : Nat) : Nat := sumN (up L s N j - lo L s j) fun t => row g L j (lo L s j + t)
end
section
variable {g : Nat → Nat → Nat} {q L s N : Nat}
/-- all blocks up to `J` together -/
theorem win_early (J : Nat) : (sumN (J + 1) fun j => win g L s N j) ≤ early g L (J + 1) (up L s N J) := by
  rw [← early_all]
  refine sumN_le fun j hj => ?_
  have h1 : j * L ≤ J * L := Nat.mul_le_mul_right L (by omega)
  have h2 : up L s N j ≤ up L s N J := by unfold up; omega
  unfold win
  rcases Nat.le_total (up L s N j) (lo L s j) with c | c
  · rw [Nat.sub_eq_zero_of_le c]; exact Nat.zero_le _
  · exact sumN_part (row g L j) (a := lo L s j) (k := up L s N j - lo L s j) (by omega)
/-- The number of edges in the strip, for one page: every edge joins a block `j` of the second class and a block `i` of the first class with `|i - j| < s`. -/
theorem strip (H : Thin g (N * L) q) (hs : 1 ≤ s) (hL : 1 ≤ L) {R d : Nat} (hR : 2 * q * (d * d) ≤ R * R) : ∀ J, J ≤ N → ∃ c S,
    S + (min (up L s N J) (bar g q L (N * L) J) + s * L - J * L) ≤ 2 * (s * L) + c ∧ c * L + (min (up L s N J) (bar g q L (N * L) J) + s * L - J * L) ≤ 2 * (s * L) ∧ c + 1 ≤ 2 * s ∧
    2 * (d * sumN J fun j => win g L s N j) ≤ 2 * (d * q) * (1 + c) + (R + 3 * d) * S
  | 0, _ => ⟨0, 0, by unfold up; omega, by unfold up; omega, by omega, by simp [sumN]⟩
  | J + 1, hJ => by
    obtain ⟨c, S, h1, h2, h3, h4⟩ := strip H hs hL hR J (by omega)
    let B := bar g q L (N * L) J
    let B' := bar g q L (N * L) (J + 1)
    have b1 : B' ≤ B := bar_anti g q L (N * L) J
    have b2 : (J + 1) * L ≤ N * L := Nat.mul_le_mul_right L hJ
    have b3 : (J + 1) * L = J * L + L := Nat.succ_mul _ _
    have b4 : s * L ≥ L := by have := Nat.mul_le_mul_right L hs; omega
    have b5 : B ≤ N * L := bar_le g q L (N * L) J
    have e1 : lo L s J = J * L + L - s * L := by unfold lo; rw [b3]
    have e2 : up L s N J = min (J * L + s * L) (N * L) := rfl
    have e3 : up L s N (J + 1) = min (J * L + L + s * L) (N * L) := by unfold up; rw [b3]
    have e4 : (sumN (J + 1) fun j => win g L s N j) = (sumN J fun j => win g L s N j) + win g L s N J := rfl
    change S + (min (up L s N J) B + s * L - J * L) ≤ _ at h1
    change c * L + (min (up L s N J) B + s * L - J * L) ≤ _ at h2
    show ∃ c S, S + (min (up L s N (J + 1)) B' + s * L - (J + 1) * L) ≤ _ ∧ c * L + (min (up L s N (J + 1)) B' + s * L - (J + 1) * L) ≤ _ ∧ _ ∧ _
    rw [b3]
    rcases Nat.lt_or_ge (lo L s J) B with c1 | c1
    · rcases Nat.lt_or_ge (B' - 1) (up L s N J) with c2 | c2
      · -- the page has edges in this part of the strip
        let a := max (lo L s J) (B' - 1)
        let b := min (up L s N J) B
        have k0 : lo L s J < up L s N J := by omega
        have k1 : a < b := by omega
        have k2 : win g L s N J ≤ q + sumN (b - a) fun t => row g L J (a + t) := by
          have f1 := sumN_split (fun t => row g L J (lo L s J + t)) (a - lo L s J) (up L s N J - a)
          have f2 := sumN_split (fun t => row g L J (lo L s J + (a - lo L s J + t))) (b - a) (up L s N J - b)
          rw [show b - a + (up L s N J - b) = up L s N J - a by omega] at f2
          rw [show a - lo L s J + (up L s N J - a) = up L s N J - lo L s J by omega, f2] at f1
          have f3 : (sumN (up L s N J - b) fun i => row g L J (lo L s J + (a - lo L s J + (b - a + i)))) = 0 := by
            refine (sumN_congr fun i hi => ?_).trans (sumN_zero _)
            exact row_zero H (by omega) (by omega) (show B ≤ _ by omega)
          have f4 : (sumN (a - lo L s J) fun t => row g L J (lo L s J + t)) ≤ q := by
            rcases Nat.le_total (B' - 1) (lo L s J) with c3 | c3
            · rw [show a - lo L s J = 0 by omega]; exact Nat.zero_le _
            · refine Nat.le_trans (sumN_part (row g L J) (a := lo L s J) (k := a - lo L s J) (n := B' - 1) (by omega)) (few_left g q L (N * L) J)
          have f5 : (sumN (b - a) fun i => row g L J (lo L s J + (a - lo L s J + i))) = sumN (b - a) fun t => row g L J (a + t) :=
            sumN_congr fun i _ => by rw [show lo L s J + (a - lo L s J + i) = a + i by omega]
          unfold win
          omega
        have k3 := piece H (a := a) (w := b - a) (j := J) hR (by omega) (by omega)
        refine ⟨c + 1, S + (b - a + L), by omega, ?_, ?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · have k4 : (c + 1) * L < 2 * s * L := by rw [Nat.succ_mul, Nat.mul_assoc]; omega
          have := Nat.lt_of_mul_lt_mul_right k4
          omega
        · rw [e4]
          have k5 := Nat.mul_le_mul_left d k2
          rw [Nat.mul_add] at k5
          have k6 : 2 * (d * ((sumN J fun j => win g L s N j) + win g L s N J)) = 2 * (d * sumN J fun j => win g L s N j) + 2 * (d * win g L s N J) := by rw [Nat.mul_add, Nat.mul_add]
          have k7 : 2 * (d * q) * (1 + (c + 1)) + (R + 3 * d) * (S + (b - a + L)) = 2 * (d * q) * (1 + c) + 2 * (d * q) + ((R + 3 * d) * S + (R + 3 * d) * (b - a + L)) := by
            rw [Nat.mul_add (R + 3 * d), ← Nat.add_assoc 1 c 1, Nat.mul_succ]
          rw [k6, k7]
          omega
      · -- the page has not reached the strip
        refine ⟨c, S, by omega, by omega, h3, ?_⟩
        have k1 : (sumN (J + 1) fun j => win g L s N j) ≤ q := by
          refine Nat.le_trans (win_early J) (Nat.le_trans (early_mono g L (J + 1) _ _ ?_) (early_bar g q L (N * L) (J + 1)))
          exact c2
        have k2 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d k1)
        rw [← Nat.mul_assoc 2 d q] at k2
        have k3 : 2 * (d * q) * 1 ≤ 2 * (d * q) * (1 + c) := Nat.mul_le_mul_left _ (by omega)
        have k4 : 2 * d * q = 2 * (d * q) := Nat.mul_assoc _ _ _
        omega
    · -- the page has left the strip
      refine ⟨c, S, by omega, by omega, h3, ?_⟩
      have k1 : win g L s N J = 0 := by
        unfold win
        refine (sumN_congr fun t ht => ?_).trans (sumN_zero _)
        exact row_zero H (by omega) (by omega) (show B ≤ _ by omega)
      rw [e4, k1, Nat.add_zero]
      exact h4
end
/-- One page has at most `s ((R / d + 3) (L + 1) + 2 q)` edges in the strip. -/
theorem page_strip {g : Nat → Nat → Nat} {q L s N R d : Nat} (H : Thin g (N * L) q) (hs : 1 ≤ s) (hL : 1 ≤ L) (hR : 2 * q * (d * d) ≤ R * R) :
    d * (sumN N fun j => win g L s N j) ≤ s * ((R + 3 * d) * (L + 1) + 2 * (d * q)) := by
  obtain ⟨c, S, h1, _, h3, h4⟩ := strip H hs hL hR N (Nat.le_refl N)
  have h5 : (R + 3 * d) * S ≤ (R + 3 * d) * (2 * (s * L) + 2 * s) := Nat.mul_le_mul_left _ (by omega)
  have h6 : 2 * (d * q) * (1 + c) ≤ 2 * (d * q) * (2 * s) := Nat.mul_le_mul_left _ (by omega)
  have e1 : 2 * (s * ((R + 3 * d) * (L + 1) + 2 * (d * q))) = (R + 3 * d) * (2 * (s * L) + 2 * s) + 2 * (d * q) * (2 * s) := by grind
  omega
/-- the sum of the first ends of the intervals -/
theorem lo_sum (L s : Nat) : ∀ e, 2 * sumN (s + e) (lo L s) = e * (e + 1) * L
  | 0 => by
    rw [Nat.add_zero, sumN_congr (G := fun _ => 0) fun j hj => ?_, sumN_zero]
    · simp
    · unfold lo
      have : (j + 1) * L ≤ s * L := Nat.mul_le_mul_right L hj
      omega
  | e + 1 => by
    have ih := lo_sum L s e
    show 2 * (sumN (s + e) (lo L s) + lo L s (s + e)) = _
    have e1 : lo L s (s + e) = (e + 1) * L := by unfold lo; rw [← Nat.sub_mul]; congr 1; omega
    rw [Nat.mul_add, ih, e1]; grind
/-- the number of vertices of the first class that are used for all blocks together -/
theorem strip_size {L s : Nat} (hs : 1 ≤ s) : (sumN (s * s) fun j => up L s (s * s) j - lo L s j) = s * ((s * s + (s - 1) * (s - 1)) * L) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  let N := (t + 1) * (t + 1)
  have hN : N = (t + 1) + (t + 1) * t := by show (t + 1) * (t + 1) = _; grind
  have h1 : (sumN N fun j => up L (t + 1) N j) = sumN N fun j => N * L - lo L (t + 1) j := by
    rw [← sumN_rev]
    refine sumN_congr fun j hj => ?_
    have a1 : (N - 1 - j) * L + (j + 1) * L = N * L := by rw [← Nat.add_mul]; congr 1; omega
    unfold up lo
    omega
  have h2 : ∀ j, j < N → lo L (t + 1) j ≤ up L (t + 1) N j ∧ lo L (t + 1) j ≤ N * L := fun j hj => by
    have a1 : (j + 1) * L ≤ N * L := Nat.mul_le_mul_right L hj
    have a2 : (j + 1) * L = j * L + L := Nat.succ_mul _ _
    have a3 : (t + 1) * L = t * L + L := Nat.succ_mul _ _
    unfold up lo
    omega
  have h3 : (sumN N fun j => up L (t + 1) N j - lo L (t + 1) j) + sumN N (lo L (t + 1)) = sumN N fun j => up L (t + 1) N j := by
    rw [← sumN_add]; exact sumN_congr fun j hj => by have := h2 j hj; omega
  have h4 : (sumN N fun j => N * L - lo L (t + 1) j) + sumN N (lo L (t + 1)) = N * (N * L) := by
    rw [← sumN_add]
    refine Eq.trans (sumN_congr fun j hj => ?_) (sumN_const N (N * L))
    have := h2 j hj; omega
  have h5 := lo_sum L (t + 1) ((t + 1) * t)
  rw [← hN] at h5
  have h6 : N * (N * L) = (t + 1) * t * ((t + 1) * t + 1) * L + (t + 1) * (((t + 1) * (t + 1) + t * t) * L) := by
    show (t + 1) * (t + 1) * ((t + 1) * (t + 1) * L) = _
    grind
  show (sumN N fun j => up L (t + 1) N j - lo L (t + 1) j) = (t + 1) * (((t + 1) * (t + 1) + t * t) * L)
  omega
/-- every edge lies on one page -/
theorem page_once (k c : Nat) (hc : c < k) : (sumN k fun p => if c = p then 1 else 0) = 1 := by
  obtain ⟨t, rfl⟩ := Nat.le.dest (show c + 1 ≤ k by omega)
  rw [sumN_split, show (sumN (c + 1) fun p => if c = p then 1 else 0) = (sumN c fun p => if c = p then 1 else 0) + if c = c then 1 else 0 from rfl, ite_eq_left rfl,
    sumN_congr (n := c) (G := fun _ => 0) fun p hp => ite_eq_right (by omega), sumN_zero, sumN_congr (n := t) (G := fun _ => 0) fun p _ => ite_eq_right (by omega), sumN_zero]
/-- All pages together: `c x y` is the page of the edge between the vertex `x` of the first class and the vertex `y` of the second class. -/
theorem strip_pages {k q r d s L : Nat} {c : Nat → Nat → Nat} (hs : 1 ≤ s) (hr : 2 * q * (d * d) ≤ r * r) (hc : ∀ x y, x < s * s * L → y < s * s * L → c x y < k)
    (H : ∀ p, p < k → Thin (fun x y => if c x y = p then 1 else 0) (s * s * L) q) :
    d * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((r + 3 * d) * (L + 1) + 2 * (d * q)) := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; simp
  have h1 := sumN_le (n := k) fun p hp => page_strip (H p hp) hs h0 hr
  rw [sumN_const, sumN_mul] at h1
  have h2 : (sumN k fun p => sumN (s * s) fun j => win (fun x y => if c x y = p then 1 else 0) L s (s * s) j) = s * ((s * s + (s - 1) * (s - 1)) * L) * L := by
    rw [sumN_comm, ← strip_size hs, ← sumN_mul_right]
    refine sumN_congr fun j hj => ?_
    unfold win row
    rw [sumN_comm]
    refine Eq.trans (sumN_congr fun t ht => ?_) (sumN_const (up L s (s * s) j - lo L s j) L)
    rw [sumN_comm]
    refine Eq.trans ?_ ((sumN_const L 1).trans (Nat.mul_one L))
    refine sumN_congr fun y hy => ?_
    have a1 : (j + 1) * L ≤ s * s * L := Nat.mul_le_mul_right L hj
    rw [Nat.succ_mul] at a1
    exact page_once k _ (hc _ _ (by unfold up at ht; omega) (by omega))
  rw [h2] at h1
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < s from hs)
  have e1 : s * (d * ((s * s + (s - 1) * (s - 1)) * (L * L))) = d * (s * ((s * s + (s - 1) * (s - 1)) * L) * L) := by grind
  have e2 : s * (k * ((r + 3 * d) * (L + 1) + 2 * (d * q))) = k * (s * ((r + 3 * d) * (L + 1) + 2 * (d * q))) := by grind
  rw [e1, e2]
  exact h1

/-! ## Boxes -/
theorem sumN_back (F : Nat → Nat) {y T : Nat} (h : y ≤ T + 1) : sumN y (fun i => F (T - i)) = sumN y fun i => F (T + 1 - y + i) := by
  rw [← sumN_rev (fun i => F (T + 1 - y + i))]
  exact sumN_congr fun i hi => by rw [show T + 1 - y + (y - 1 - i) = T - i by omega]
theorem sum_boxes (F : Nat → Nat → Nat) {n x a k y b l b' : Nat} (hx : x ≤ a) (h1 : a + k ≤ n) (h2 : b + l ≤ n) (h3 : b' + y ≤ n) :
    (sumN x fun i => sumN y fun j => F i (b' + j)) + (sumN k fun i => sumN l fun j => F (a + i) (b + j)) ≤ sumN n fun i => sumN n fun j => F i j :=
  Nat.le_trans (Nat.add_le_add (sumN_le fun i _ => sumN_part (F i) h3) (sumN_le fun i _ => sumN_part (F (a + i)) h2)) (sumN_parts (fun i => sumN n fun j => F i j) hx h1)
end KPageCrossing.Defect

namespace KPageCrossing
open Defect OuterPlanar

/-- number of edges on the same page that are nested with the edge between `u` and `v`, for `u` before `v` on the spine: one of the two edges lies between the ends of the other one -/
def GraphDrawing.edgeNestings {n k : Nat} (D : GraphDrawing n k) (u v : Fin n) : Nat :=
  sumFin n fun a => sumFin n fun b =>
    if ((D.pos u < D.pos a ∧ D.pos a < D.pos b ∧ D.pos b < D.pos v) ∨ (D.pos a < D.pos u ∧ D.pos v < D.pos b)) ∧ D.page u v ≠ none ∧ D.page a b = D.page u v then 1 else 0

/-- Drawings of the complete graph `K_n` on `k` pages in which every edge is crossed at most `q` times. For all numbers `s ≥ 1` and `L` with `2 s² L ≤ n` and every fraction `r / d ≥ √(2 q)` we have
`(s² + (s - 1)²) L² ≤ k ((r / d + 3) (L + 1) + 2 q)`. If `n` is large compared with `√q`, we can choose `s` and `L` such that this gives `k ≥ (1 - o(1)) n / (√(2 q) + 3)`. -/
theorem complete_few_crossings {n k q r d s L : Nat} (hs : 1 ≤ s) (hr : 2 * q * (d * d) ≤ r * r) (hn : 2 * (s * s * L) ≤ n) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeCrossings u v ≤ q) : d * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((r + 3 * d) * (L + 1) + 2 * (d * q)) := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; simp
  have hM : 0 < s * s * L := Nat.mul_pos (Nat.mul_pos hs hs) h0
  obtain ⟨v, h1, h2⟩ := sorted (show 0 < n by omega) D.pos D.pos_inj
  let M := s * s * L
  have hne : ∀ a b, a < b → b < n → D.page (v a) (v b) ≠ none := fun a b hab hb => hf _ _ fun h3 => by
    have := (h2 a b (by omega) hb).2 hab; rw [h3] at this; omega
  refine strip_pages (c := fun x y => code (D.page (v x) (v (M + y)))) hs hr (fun x y hx hy => (code_lt _).2 (hne _ _ (show x < M + y by omega) (by show M + y < n; omega))) fun p _ => ⟨fun x y => by split <;> omega, fun x y hx hy h3 => ?_⟩
  change x < M at hx
  change y < M at hy
  have h4 : code (D.page (v x) (v (M + y))) = p := Classical.byContradiction fun h => h3 (ite_eq_right h)
  refine Nat.le_trans ?_ (hq (v x) (v (M + y)) ((h2 x (M + y) (by omega) (by omega)).2 (by omega)))
  let F : Nat → Nat → Nat := fun a b => if (D.pos (v x) < D.pos (v a) ∧ D.pos (v a) < D.pos (v (M + y))) ∧ (D.pos (v b) < D.pos (v x) ∨ D.pos (v (M + y)) < D.pos (v b)) ∧
    D.page (v x) (v (M + y)) ≠ none ∧ D.page (v a) (v b) = D.page (v x) (v (M + y)) then 1 else 0
  have h5 : D.edgeCrossings (v x) (v (M + y)) = sumN n fun a => sumN n fun b => F a b := by
    unfold GraphDrawing.edgeCrossings
    rw [h1]
    exact sumN_congr fun a _ => h1 _
  have h6 : ∀ a b, x < a → a < M + y → b < n → (b < x ∨ M + y < b) → (if code (D.page (v a) (v b)) = p then 1 else 0) ≤ F a b := fun a b k1 k2 k3 k4 => by
    by_cases k5 : code (D.page (v a) (v b)) = p
    · have : F a b = 1 := ite_eq_left ⟨⟨(h2 x a (by omega) (by omega)).2 k1, (h2 a (M + y) (by omega) (by omega)).2 k2⟩,
        k4.imp (fun k => (h2 b x (by omega) (by omega)).2 k) (fun k => (h2 (M + y) b (by omega) (by omega)).2 k), hne _ _ (by omega) (by omega), code_inj (k5.trans h4.symm)⟩
      rw [this]; split <;> omega
    · rw [ite_eq_right k5]; exact Nat.zero_le _
  rw [h5]
  -- the crossing edges start between `x` and `M`, or they end between `M` and `M + y`
  have h7 := sumN_split (fun i => sumN n fun b => F (x + 1 + i) b) (M - x - 1) y
  have h8 := sumN_part (fun a => sumN n fun b => F a b) (a := x + 1) (k := M - x - 1 + y) (n := n) (by omega)
  refine Nat.le_trans (Nat.add_le_add ?_ ?_) (Nat.le_trans (Nat.le_of_eq ((Nat.add_comm _ _).trans h7.symm)) h8)
  · rw [sumN_comm]
    refine sumN_le fun y' hy' => ?_
    refine Nat.le_trans (sumN_le fun x' hx' => ?_) (sumN_mono _ (show x ≤ n by omega))
    rw [show x + 1 + (M - x - 1 + y') = M + y' by omega, D.page_symm]
    exact h6 (M + y') x' (by omega) (by omega) (by omega) (Or.inl hx')
  · refine sumN_le fun u hu => ?_
    refine Nat.le_trans (sumN_le fun w hw => ?_) (sumN_part (F (x + 1 + u)) (a := M + (y + 1)) (k := M - y - 1) (by omega))
    show (if code (D.page (v (x + 1 + u)) (v (M + (y + 1 + w)))) = p then 1 else 0) ≤ _
    rw [show M + (y + 1 + w) = M + (y + 1) + w by omega]
    exact h6 _ _ (by omega) (by omega) (by omega) (Or.inr (by omega))

/-- The same bound for nested edges: the vertices of the complete graph `K_n` lie on a line, its edges are divided into `k` sets, and every edge is nested with at most `q` edges of its own set. -/
theorem complete_few_nestings {n k q r d s L : Nat} (hs : 1 ≤ s) (hr : 2 * q * (d * d) ≤ r * r) (hn : 2 * (s * s * L) ≤ n) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeNestings u v ≤ q) : d * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((r + 3 * d) * (L + 1) + 2 * (d * q)) := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; simp
  have hM : 0 < s * s * L := Nat.mul_pos (Nat.mul_pos hs hs) h0
  obtain ⟨v, h1, h2⟩ := sorted (show 0 < n by omega) D.pos D.pos_inj
  let M := s * s * L
  let T := 2 * M - 1
  have hne : ∀ a b, a < b → b < n → D.page (v a) (v b) ≠ none := fun a b hab hb => hf _ _ fun h3 => by
    have := (h2 a b (by omega) hb).2 hab; rw [h3] at this; omega
  refine strip_pages (c := fun x y => code (D.page (v x) (v (T - y)))) hs hr (fun x y hx hy => (code_lt _).2 (hne _ _ (show x < T - y by omega) (by show T - y < n; omega))) fun p _ => ⟨fun x y => by split <;> omega, fun x y hx hy h3 => ?_⟩
  change x < M at hx
  change y < M at hy
  have h4 : code (D.page (v x) (v (T - y))) = p := Classical.byContradiction fun h => h3 (ite_eq_right h)
  refine Nat.le_trans ?_ (hq (v x) (v (T - y)) ((h2 x (T - y) (by omega) (by omega)).2 (by omega)))
  let F : Nat → Nat → Nat := fun a b => if ((D.pos (v x) < D.pos (v a) ∧ D.pos (v a) < D.pos (v b) ∧ D.pos (v b) < D.pos (v (T - y))) ∨ (D.pos (v a) < D.pos (v x) ∧ D.pos (v (T - y)) < D.pos (v b))) ∧
    D.page (v x) (v (T - y)) ≠ none ∧ D.page (v a) (v b) = D.page (v x) (v (T - y)) then 1 else 0
  have h5 : D.edgeNestings (v x) (v (T - y)) = sumN n fun a => sumN n fun b => F a b := by
    unfold GraphDrawing.edgeNestings
    rw [h1]
    exact sumN_congr fun a _ => h1 _
  have h6 : ∀ a b, b < n → ((x < a ∧ a < b ∧ b < T - y) ∨ (a < x ∧ T - y < b)) → (if code (D.page (v a) (v b)) = p then 1 else 0) ≤ F a b := fun a b k3 k4 => by
    by_cases k5 : code (D.page (v a) (v b)) = p
    · have : F a b = 1 := ite_eq_left ⟨k4.imp (fun k => ⟨(h2 x a (by omega) (by omega)).2 k.1, (h2 a b (by omega) (by omega)).2 k.2.1, (h2 b (T - y) (by omega) (by omega)).2 k.2.2⟩)
        (fun k => ⟨(h2 a x (by omega) (by omega)).2 k.1, (h2 (T - y) b (by omega) (by omega)).2 k.2⟩), hne _ _ (by omega) (by omega), code_inj (k5.trans h4.symm)⟩
      rw [this]; split <;> omega
    · rw [ite_eq_right k5]; exact Nat.zero_le _
  rw [h5]
  refine Nat.le_trans (Nat.add_le_add ?_ ?_) (sum_boxes F (n := n) (x := x) (a := x + 1) (k := M - x - 1) (y := y) (b := M) (l := M - y - 1) (b' := T + 1 - y) (by omega) (by omega) (by omega) (by omega))
  · refine sumN_le fun x' hx' => ?_
    refine Nat.le_trans (Nat.le_of_eq (sumN_back (fun b => if code (D.page (v x') (v b)) = p then 1 else 0) (by omega))) ?_
    exact sumN_le fun j hj => h6 _ _ (by omega) (Or.inr ⟨hx', by omega⟩)
  · refine sumN_le fun u hu => ?_
    have h7 := sumN_back (fun b => if code (D.page (v (x + 1 + u)) (v b)) = p then 1 else 0) (y := M - y - 1) (T := T - (y + 1)) (by omega)
    have h8 : (sumN (M - y - 1) fun w => if code (D.page (v (x + 1 + u)) (v (T - (y + 1 + w)))) = p then 1 else 0) = sumN (M - y - 1) fun w => if code (D.page (v (x + 1 + u)) (v (T - (y + 1) - w))) = p then 1 else 0 :=
      sumN_congr fun w _ => by rw [show T - (y + 1 + w) = T - (y + 1) - w by omega]
    refine Nat.le_trans (Nat.le_of_eq (h8.trans h7)) ?_
    refine sumN_le fun j hj => ?_
    rw [show T - (y + 1) + 1 - (M - y - 1) + j = M + j by omega]
    exact h6 _ _ (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)

/-! ## All numbers of vertices -/
theorem sumN_null {n : Nat} {F : Nat → Nat} (h : ∀ i, i < n → F i = 0) : sumN n F = 0 := (sumN_congr h).trans (sumN_zero n)
/-- Every crossing is counted at two edges. -/
theorem crossings_twice {n k : Nat} (h0 : 0 < n) (D : GraphDrawing n k) : (sumFin n fun u => sumFin n fun v => if D.pos u < D.pos v then D.edgeCrossings u v else 0) = 2 * D.crossings := by
  obtain ⟨s, h1, _⟩ := sorted h0 D.pos D.pos_inj
  let A : Nat → Nat → Nat → Nat → Nat := fun a b c d => if (D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)) ∧
    D.page (s a) (s c) ≠ none ∧ D.page (s a) (s c) = D.page (s b) (s d) then 1 else 0
  have e0 : D.crossings = sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => A a b c d := by
    unfold GraphDrawing.crossings; simp only [h1]; rfl
  have e1 : (sumFin n fun u => sumFin n fun v => if D.pos u < D.pos v then D.edgeCrossings u v else 0) = sumN n fun u => sumN n fun v => sumN n fun a => sumN n fun b => A u a v b + A b u a v := by
    rw [h1]
    refine sumN_congr fun u _ => ?_
    rw [h1]
    refine sumN_congr fun v _ => ?_
    by_cases c : D.pos (s u) < D.pos (s v)
    · rw [ite_eq_left c]
      unfold GraphDrawing.edgeCrossings
      rw [h1]
      refine sumN_congr fun a _ => ?_
      rw [h1]
      refine sumN_congr fun b _ => ?_
      show _ = (if (D.pos (s u) < D.pos (s a) ∧ D.pos (s a) < D.pos (s v) ∧ D.pos (s v) < D.pos (s b)) ∧ D.page (s u) (s v) ≠ none ∧ D.page (s u) (s v) = D.page (s a) (s b) then 1 else 0) +
        if (D.pos (s b) < D.pos (s u) ∧ D.pos (s u) < D.pos (s a) ∧ D.pos (s a) < D.pos (s v)) ∧ D.page (s b) (s a) ≠ none ∧ D.page (s b) (s a) = D.page (s u) (s v) then 1 else 0
      by_cases c1 : (D.pos (s u) < D.pos (s a) ∧ D.pos (s a) < D.pos (s v)) ∧ (D.pos (s b) < D.pos (s u) ∨ D.pos (s v) < D.pos (s b)) ∧ D.page (s u) (s v) ≠ none ∧ D.page (s a) (s b) = D.page (s u) (s v)
      · rw [ite_eq_left c1]
        obtain ⟨c2, c3, c4, c5⟩ := c1
        rcases c3 with c3 | c3
        · rw [ite_eq_right fun h => by omega, ite_eq_left ⟨⟨c3, c2⟩, by rw [D.page_symm, c5]; exact c4, by rw [D.page_symm]; exact c5⟩]
        · rw [ite_eq_left ⟨⟨c2.1, c2.2, c3⟩, c4, c5.symm⟩, ite_eq_right fun h => by omega]
      · rw [ite_eq_right c1, ite_eq_right fun h => c1 ⟨⟨h.1.1, h.1.2.1⟩, Or.inr h.1.2.2, h.2.1, h.2.2.symm⟩,
          ite_eq_right fun h => c1 ⟨h.1.2, Or.inl h.1.1, by rw [← h.2.2]; exact h.2.1, by rw [D.page_symm]; exact h.2.2⟩]
    · rw [ite_eq_right c]
      refine Eq.symm (Eq.trans (sumN_congr fun a _ => Eq.trans (sumN_congr fun b _ => ?_) (sumN_zero n)) (sumN_zero n))
      show (if _ then 1 else 0) + (if _ then 1 else 0) = 0
      rw [ite_eq_right fun h => by omega, ite_eq_right fun h => by omega]
  have e4 : (sumN n fun u => sumN n fun v => sumN n fun a => sumN n fun b => A u a v b + A b u a v) =
      (sumN n fun u => sumN n fun v => sumN n fun a => sumN n fun b => A u a v b) + sumN n fun u => sumN n fun v => sumN n fun a => sumN n fun b => A b u a v := by
    rw [← sumN_add]
    refine sumN_congr fun u _ => ?_
    rw [← sumN_add]
    refine sumN_congr fun v _ => ?_
    rw [← sumN_add]
    exact sumN_congr fun a _ => sumN_add _ _ _
  rw [e1, e0, e4]
  have e2 : (sumN n fun u => sumN n fun v => sumN n fun a => sumN n fun b => A u a v b) = sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => A a b c d :=
    sumN_congr fun u _ => sumN_comm _ _ _
  have e3 : (sumN n fun u => sumN n fun v => sumN n fun a => sumN n fun b => A b u a v) = sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => A a b c d := by
    have k1 : ∀ u, (sumN n fun v => sumN n fun a => sumN n fun b => A b u a v) = sumN n fun b => sumN n fun a => sumN n fun v => A b u a v := fun u => by
      rw [sumN_congr (n := n) (F := fun v => sumN n fun a => sumN n fun b => A b u a v) (G := fun v => sumN n fun b => sumN n fun a => A b u a v) fun v _ => sumN_comm _ _ _, sumN_comm]
      exact sumN_congr fun b _ => sumN_comm _ _ _
    rw [sumN_congr fun u _ => k1 u, sumN_comm]
  omega
theorem sum_pred : ∀ m, 2 * sumN m (fun v => v - 1) = (m - 1) * (m - 2)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    show 2 * (sumN (m + 1) (fun v => v - 1) + (m + 1 - 1)) = _
    rw [Nat.mul_add, sum_pred (m + 1)]
    cases m with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel, show m + 1 + 1 - 2 = m by omega, show m + 1 + 2 - 1 = m + 2 by omega, show m + 1 + 2 - 2 = m + 1 by omega]; grind
/-- Drawings of the complete graph `K_n` on `k` pages in which every edge is crossed at most `q` times: if `c` is the `k`-page crossing number of `K_n`, then `4 c ≤ q n (n - 3)`. -/
theorem complete_few_crossings_total {n k q c : Nat} (hk : 1 ≤ k) (hc : IsCrossingNumber n k c) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeCrossings u v ≤ q) : 4 * c ≤ q * (n * (n - 3)) := by
  -- the drawing as a drawing of the complete graph
  let B : BookDrawing n k := ⟨D.pos, D.pos_inj, fun i j => (D.page i j).getD ⟨0, hk⟩, fun i j => by rw [D.page_symm]⟩
  have h1 : c ≤ D.crossings := by
    refine Nat.le_trans (hc.2 B) (Nat.le_of_eq ?_)
    unfold crossings GraphDrawing.crossings sumFin
    have ne : ∀ a b, D.pos a < D.pos b → D.page a b ≠ none := fun a b h => hf a b fun h' => by rw [h'] at h; omega
    have key : ∀ a b c d, (if (B.pos a < B.pos b ∧ B.pos b < B.pos c ∧ B.pos c < B.pos d) ∧ B.page a c = B.page b d then 1 else 0) =
        if (D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d) ∧ D.page a c ≠ none ∧ D.page a c = D.page b d then 1 else 0 := by
      intro a b c d
      show (if (D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d) ∧ (D.page a c).getD ⟨0, hk⟩ = (D.page b d).getD ⟨0, hk⟩ then 1 else 0) = _
      by_cases c1 : D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d
      · have h2 := ne a c (by omega)
        have h3 := ne b d (by omega)
        generalize D.page a c = o at *
        generalize D.page b d = o' at *
        cases o with
        | none => exact absurd rfl h2
        | some x =>
          cases o' with
          | none => exact absurd rfl h3
          | some y => simp [c1]
      · rw [ite_eq_right fun h => c1 h.1, ite_eq_right fun h => c1 h.1]
    simp only [key]
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · -- no crossings
    have : D.crossings = 0 ∨ 3 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; exact Or.inl rfl
      · obtain ⟨s, k1, k2⟩ := sorted h0 D.pos D.pos_inj
        refine Or.inl ?_
        unfold GraphDrawing.crossings
        simp only [k1]
        refine sumN_null fun a ha => sumN_null fun b hb => sumN_null fun c hc => sumN_null fun d hd => ite_eq_right fun h => ?_
        have a1 := (k2 a b ha hb).1 h.1.1
        have a2 := (k2 b c hb hc).1 h.1.2.1
        omega
    omega
  · obtain ⟨s, k1, k2⟩ := sorted (show 0 < n by omega) D.pos D.pos_inj
    have h4 := crossings_twice (show 0 < n by omega) D
    let G : Nat → Nat → Nat := fun u v => D.edgeCrossings (s u) (s v)
    have h5 : (sumFin n fun u => sumFin n fun v => if D.pos u < D.pos v then D.edgeCrossings u v else 0) = t2 n G := by
      rw [k1, ← full2]
      refine sumN_congr fun u hu => ?_
      rw [k1]
      refine sumN_congr fun v hv => ?_
      by_cases c1 : u < v
      · rw [ite_eq_left c1, ite_eq_left ((k2 u v hu hv).2 c1)]
      · rw [ite_eq_right c1, ite_eq_right fun h => c1 ((k2 u v hu hv).1 h)]
    have h6 : ∀ u v, u < v → v < n → G u v ≤ q := fun u v huv hv => hq _ _ ((k2 u v (by omega) hv).2 huv)
    -- edges between consecutive vertices of the circle are not crossed
    have h7 : ∀ u v, u < v → v < n → (v = u + 1 ∨ (u = 0 ∧ v = n - 1)) → G u v = 0 := by
      intro u v huv hv h8
      show D.edgeCrossings (s u) (s v) = 0
      unfold GraphDrawing.edgeCrossings
      simp only [k1]
      refine sumN_null fun a ha => sumN_null fun b hb => ite_eq_right fun h => ?_
      have a1 := (k2 u a (by omega) ha).1 h.1.1
      have a2 := (k2 a v ha hv).1 h.1.2
      rcases h8 with h8 | h8
      · omega
      · rcases h.2.1 with h9 | h9
        · have := (k2 b u hb (by omega)).1 h9; omega
        · have := (k2 v b hv hb).1 h9; omega
    have h8 : ∀ v, v < n → (sumN v fun u => G u v) ≤ (v - 1) * q := by
      intro v hv
      cases v with
      | zero => exact Nat.zero_le _
      | succ v =>
        show (sumN v fun u => G u (v + 1)) + G v (v + 1) ≤ _
        rw [h7 v (v + 1) (by omega) hv (Or.inl rfl), Nat.add_zero, Nat.add_sub_cancel, ← sumN_const]
        exact sumN_le fun u hu => h6 u (v + 1) (by omega) hv
    obtain ⟨m, rfl⟩ := Nat.le.dest h3
    have h9 : (sumN (m + 2) fun u => G u (m + 2)) ≤ m * q := by
      have e : (sumN (m + 2) fun u => G u (m + 2)) = (sumN (m + 1) fun u => G u (m + 2)) + G (m + 1) (m + 2) := rfl
      rw [e, h7 (m + 1) (m + 2) (by omega) (by omega) (Or.inl rfl), Nat.add_zero, sumN_first, h7 0 (m + 2) (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩), Nat.zero_add, ← sumN_const]
      exact sumN_le fun u hu => h6 (u + 1) (m + 2) (by omega) (by omega)
    have h10 : t2 (3 + m) G ≤ (sumN (m + 2) fun v => (v - 1) * q) + m * q := by
      rw [show 3 + m = m + 2 + 1 by omega]
      exact Nat.add_le_add (sumN_le fun v hv => h8 v (by omega)) h9
    rw [sumN_mul_right] at h10
    have h11 := sum_pred (m + 2)
    rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel] at h11
    rw [show 3 + m - 3 = m by omega]
    have e1 : 2 * (sumN (m + 2) (fun v => v - 1) * q + m * q) = q * ((3 + m) * m) := by
      have : 2 * (sumN (m + 2) (fun v => v - 1) * q + m * q) = (2 * sumN (m + 2) (fun v => v - 1)) * q + 2 * (m * q) := by grind
      rw [this, h11]; grind
    rw [h5] at h4
    omega
end KPageCrossing
