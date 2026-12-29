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
/-- Two layers with `a` and `b` vertices: if every edge is crossed at most `q` times, then there are at most `c (a + b) / 2` edges with `c = (t + 3) / 2 + q / t`, for every `t ≥ 1`. -/
theorem layer_linear {q : Nat} (t : Nat) (hh : ∀ i j, h i j ≤ 1) (hP : ∀ i j, i < a → j < a → P i = P j → i = j) (hQ : ∀ i j, i < b → j < b → Q i = Q j → i = j)
    (hq : ∀ i j, i < a → j < b → h i j ≠ 0 → layerCross h P Q a b i j ≤ q) : 2 * (2 * t * sumN a fun i => sumN b fun j => h i j) ≤ (t * t + 3 * t + 2 * q) * (a + b) := by
  have h1 := layer_edges hh hP hQ t hq
  have h2 := layer_edges (h := fun y x => h x y) (P := Q) (Q := P) (a := b) (b := a) (fun i j => hh j i) hQ hP t (fun j i hj hi h3 => by rw [layerCross_swap]; exact hq i j hi hj h3)
  rw [sumN_comm] at h2
  have m1 : 2 * q * (a - 1) ≤ 2 * q * a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have m2 : t * (t + 1) * (b - 1) ≤ t * (t + 1) * b := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have m3 : 2 * q * (b - 1) ≤ 2 * q * b := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have m4 : t * (t + 1) * (a - 1) ≤ t * (t + 1) * a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have e1 : (t * t + 3 * t + 2 * q) * (a + b) = (2 * t * a + 2 * q * a + t * (t + 1) * b) + (2 * t * b + 2 * q * b + t * (t + 1) * a) := by grind
  omega
end
/-- The numbers `C` and `d` are `t² + 3 t + 2 q` and `2 t` for some `t`, so that `C / d` is the number `c` in `layer_linear`. -/
def Slope (q C d : Nat) : Prop := ∃ t, d = 2 * t ∧ C = t * t + 3 * t + 2 * q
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
theorem piece {C d a w j : Nat} (hC : Slope q C d) (hj : (j + 1) * L ≤ M) (ha : a + w ≤ M) :
    2 * (d * sumN w fun x => row g L j (a + x)) ≤ C * (w + L) := by
  rw [Nat.succ_mul] at hj
  obtain ⟨t, rfl, rfl⟩ := hC
  refine layer_linear (h := fun x y => g (a + x) (j * L + y)) (P := fun x => x) (Q := fun y => y) t (fun _ _ => H.le _ _) (fun _ _ _ _ h1 => h1) (fun _ _ _ _ h1 => h1) fun x y hx hy h1 => ?_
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
theorem strip (H : Thin g (N * L) q) (hs : 1 ≤ s) (hL : 1 ≤ L) {C d : Nat} (hC : Slope q C d) : ∀ J, J ≤ N → ∃ c S,
    S + (min (up L s N J) (bar g q L (N * L) J) + s * L - J * L) ≤ 2 * (s * L) + c ∧ c * L + (min (up L s N J) (bar g q L (N * L) J) + s * L - J * L) ≤ 2 * (s * L) ∧ c + 1 ≤ 2 * s ∧
    2 * (d * sumN J fun j => win g L s N j) ≤ 2 * (d * q) * (1 + c) + C * S
  | 0, _ => ⟨0, 0, by unfold up; omega, by unfold up; omega, by omega, by simp [sumN]⟩
  | J + 1, hJ => by
    obtain ⟨c, S, h1, h2, h3, h4⟩ := strip H hs hL hC J (by omega)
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
        have k3 := piece H (a := a) (w := b - a) (j := J) hC (by omega) (by omega)
        refine ⟨c + 1, S + (b - a + L), by omega, ?_, ?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · have k4 : (c + 1) * L < 2 * s * L := by rw [Nat.succ_mul, Nat.mul_assoc]; omega
          have := Nat.lt_of_mul_lt_mul_right k4
          omega
        · rw [e4]
          have k5 := Nat.mul_le_mul_left d k2
          rw [Nat.mul_add] at k5
          have k6 : 2 * (d * ((sumN J fun j => win g L s N j) + win g L s N J)) = 2 * (d * sumN J fun j => win g L s N j) + 2 * (d * win g L s N J) := by rw [Nat.mul_add, Nat.mul_add]
          have k7 : 2 * (d * q) * (1 + (c + 1)) + C * (S + (b - a + L)) = 2 * (d * q) * (1 + c) + 2 * (d * q) + (C * S + C * (b - a + L)) := by
            rw [Nat.mul_add C, ← Nat.add_assoc 1 c 1, Nat.mul_succ]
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
/-- One page has at most `s ((C / d) (L + 1) + 2 q)` edges in the strip. -/
theorem page_strip {g : Nat → Nat → Nat} {q L s N C d : Nat} (H : Thin g (N * L) q) (hs : 1 ≤ s) (hL : 1 ≤ L) (hC : Slope q C d) :
    d * (sumN N fun j => win g L s N j) ≤ s * (C * (L + 1) + 2 * (d * q)) := by
  obtain ⟨c, S, h1, _, h3, h4⟩ := strip H hs hL hC N (Nat.le_refl N)
  have h5 : C * S ≤ C * (2 * (s * L) + 2 * s) := Nat.mul_le_mul_left _ (by omega)
  have h6 : 2 * (d * q) * (1 + c) ≤ 2 * (d * q) * (2 * s) := Nat.mul_le_mul_left _ (by omega)
  have e1 : 2 * (s * (C * (L + 1) + 2 * (d * q))) = C * (2 * (s * L) + 2 * s) + 2 * (d * q) * (2 * s) := by grind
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
theorem strip_pages {k q t s L : Nat} {c : Nat → Nat → Nat} (hs : 1 ≤ s) (hc : ∀ x y, x < s * s * L → y < s * s * L → c x y < k)
    (H : ∀ p, p < k → Thin (fun x y => if c x y = p then 1 else 0) (s * s * L) q) :
    2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; simp
  have h1 := sumN_le (n := k) fun p hp => page_strip (H p hp) hs h0 ⟨t, rfl, rfl⟩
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
  have e1 : s * (2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L))) = 2 * t * (s * ((s * s + (s - 1) * (s - 1)) * L) * L) := by grind
  have e2 : s * (k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q))) = k * (s * ((t * t + 3 * t + 2 * q) * (L + 1) + 2 * (2 * t * q))) := by grind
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

/-- a sum over different vertices -/
theorem Defect.sum_inj {n M : Nat} {pos : Fin n → Nat} (w : Nat → Fin n) (hw : ∀ i j, i < M → j < M → (pos (w i) < pos (w j) ↔ i < j)) (G : Fin n → Nat) :
    (sumN M fun i => G (w i)) ≤ sumFin n G := by
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0; exact Nat.zero_le _
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (w 0).isLt
  let e : Nat → Fin n := fun j => ⟨j % n, Nat.mod_lt _ hn⟩
  have e2 : ∀ u : Fin n, e u.val = u := fun u => Fin.ext (Nat.mod_eq_of_lt u.isLt)
  have e1 : sumFin n G = sumN n fun j => G (e j) := by
    rw [← sumFin_val]; exact congrArg (sumFin n) (funext fun u => congrArg G (e2 u).symm)
  have h1 : ∀ i, i < M → G (w i) ≤ sumN n fun j => if (w i).val = j then G (e j) else 0 := by
    intro i _
    have h2 := sumN_part (fun j => if (w i).val = j then G (e j) else 0) (a := (w i).val) (k := 1) (n := n) (w i).isLt
    refine Nat.le_trans ?_ h2
    show G (w i) ≤ 0 + if (w i).val = (w i).val + 0 then G (e ((w i).val + 0)) else 0
    rw [ite_eq_left (Nat.add_zero _).symm, Nat.add_zero, e2, Nat.zero_add]
    exact Nat.le_refl _
  refine Nat.le_trans (sumN_le h1) ?_
  rw [sumN_comm, e1]
  refine sumN_le fun j _ => ?_
  have h2 := layer_one_term (fun i => if (w i).val = j then 1 else 0) (fun i => by split <;> omega) M fun i i' hi hi' h3 h4 => by
    have h5 : w i = w i' := Fin.ext ((layer_ite h3).trans (layer_ite h4).symm)
    have h6 := hw i i' hi hi'
    have h7 := hw i' i hi' hi
    rw [h5] at h6 h7
    omega
  have h3 := Nat.mul_le_mul_left (G (e j)) h2
  rw [← sumN_mul, Nat.mul_one] at h3
  refine Nat.le_trans (sumN_le fun i _ => ?_) h3
  by_cases h4 : (w i).val = j
  · rw [ite_eq_left h4, ite_eq_left h4]; omega
  · rw [ite_eq_right h4]; exact Nat.zero_le _

/-! ## Two sets of vertices, one after the other -/
section
variable {n k q s L : Nat} (t : Nat) (hs : 1 ≤ s) (D : GraphDrawing n k) (v : Nat → Fin n)
  (h2 : ∀ i j, i < 2 * (s * s * L) → j < 2 * (s * s * L) → (D.pos (v i) < D.pos (v j) ↔ i < j))
include hs h2
/-- The vertices `v 0, v 1, …` lie in this order on the spine, and the first `s² L` of them are adjacent to the next `s² L`. Every edge between these two sets is crossed at most `q` times. -/
theorem Defect.window_crossings (hf : ∀ x y, x < s * s * L → y < s * s * L → D.page (v x) (v (s * s * L + y)) ≠ none)
    (hq : ∀ x y, x < s * s * L → y < s * s * L → D.edgeCrossings (v x) (v (s * s * L + y)) ≤ q) : 2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := by
  let M := s * s * L
  change ∀ i j, i < 2 * M → j < 2 * M → _ at h2
  refine strip_pages (c := fun x y => code (D.page (v x) (v (M + y)))) hs (fun x y hx hy => (code_lt _).2 (hf x y hx hy)) fun p _ => ⟨fun x y => by split <;> omega, fun x y hx hy h3 => ?_⟩
  change x < M at hx
  change y < M at hy
  have h4 : code (D.page (v x) (v (M + y))) = p := Classical.byContradiction fun h => h3 (ite_eq_right h)
  refine Nat.le_trans ?_ (hq x y hx hy)
  let F : Nat → Nat → Nat := fun a b => if (D.pos (v x) < D.pos (v a) ∧ D.pos (v a) < D.pos (v (M + y))) ∧ (D.pos (v b) < D.pos (v x) ∨ D.pos (v (M + y)) < D.pos (v b)) ∧
    D.page (v x) (v (M + y)) ≠ none ∧ D.page (v a) (v b) = D.page (v x) (v (M + y)) then 1 else 0
  let H : Fin n → Fin n → Nat := fun a b => if (D.pos (v x) < D.pos a ∧ D.pos a < D.pos (v (M + y))) ∧ (D.pos b < D.pos (v x) ∨ D.pos (v (M + y)) < D.pos b) ∧
    D.page (v x) (v (M + y)) ≠ none ∧ D.page a b = D.page (v x) (v (M + y)) then 1 else 0
  have h5 : (sumN (2 * M) fun a => sumN (2 * M) fun b => F a b) ≤ D.edgeCrossings (v x) (v (M + y)) :=
    Nat.le_trans (sumN_le fun a _ => sum_inj v h2 (H (v a))) (sum_inj v h2 fun a => sumFin n (H a))
  have h6 : ∀ a b, x < a → a < M + y → b < 2 * M → (b < x ∨ M + y < b) → (if code (D.page (v a) (v b)) = p then 1 else 0) ≤ F a b := fun a b k1 k2 k3 k4 => by
    by_cases k5 : code (D.page (v a) (v b)) = p
    · have : F a b = 1 := ite_eq_left ⟨⟨(h2 x a (by omega) (by omega)).2 k1, (h2 a (M + y) (by omega) (by omega)).2 k2⟩,
        k4.imp (fun k => (h2 b x (by omega) (by omega)).2 k) (fun k => (h2 (M + y) b (by omega) (by omega)).2 k), hf x y hx hy, code_inj (k5.trans h4.symm)⟩
      rw [this]; split <;> omega
    · rw [ite_eq_right k5]; exact Nat.zero_le _
  refine Nat.le_trans ?_ h5
  -- the crossing edges start between `x` and `M`, or they end between `M` and `M + y`
  have h7 := sumN_split (fun i => sumN (2 * M) fun b => F (x + 1 + i) b) (M - x - 1) y
  have h8 := sumN_part (fun a => sumN (2 * M) fun b => F a b) (a := x + 1) (k := M - x - 1 + y) (n := 2 * M) (by omega)
  refine Nat.le_trans (Nat.add_le_add ?_ ?_) (Nat.le_trans (Nat.le_of_eq ((Nat.add_comm _ _).trans h7.symm)) h8)
  · rw [sumN_comm]
    refine sumN_le fun y' hy' => ?_
    refine Nat.le_trans (sumN_le fun x' hx' => ?_) (sumN_mono _ (show x ≤ 2 * M by omega))
    rw [show x + 1 + (M - x - 1 + y') = M + y' by omega, D.page_symm]
    exact h6 (M + y') x' (by omega) (by omega) (by omega) (Or.inl hx')
  · refine sumN_le fun u hu => ?_
    refine Nat.le_trans (sumN_le fun w hw => ?_) (sumN_part (F (x + 1 + u)) (a := M + (y + 1)) (k := M - y - 1) (by omega))
    show (if code (D.page (v (x + 1 + u)) (v (M + (y + 1 + w)))) = p then 1 else 0) ≤ _
    rw [show M + (y + 1 + w) = M + (y + 1) + w by omega]
    exact h6 _ _ (by omega) (by omega) (by omega) (Or.inr (by omega))
/-- The same for nested edges. -/
theorem Defect.window_nestings (hf : ∀ x y, x < s * s * L → y < s * s * L → D.page (v x) (v (s * s * L + y)) ≠ none)
    (hq : ∀ x y, x < s * s * L → y < s * s * L → D.edgeNestings (v x) (v (s * s * L + y)) ≤ q) : 2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := by
  let M := s * s * L
  let T := 2 * M - 1
  change ∀ i j, i < 2 * M → j < 2 * M → _ at h2
  have hT : ∀ y, y < M → T - y = M + (M - 1 - y) := fun y hy => by omega
  refine strip_pages (c := fun x y => code (D.page (v x) (v (T - y)))) hs (fun x y hx hy => (code_lt _).2 (by show D.page (v x) (v (T - y)) ≠ none; rw [hT y hy]; exact hf x _ hx (by show M - 1 - y < M; change y < M at hy; omega))) fun p _ => ⟨fun x y => by split <;> omega, fun x y hx hy h3 => ?_⟩
  change x < M at hx
  change y < M at hy
  have hne : D.page (v x) (v (T - y)) ≠ none := by rw [hT y hy]; exact hf x _ hx (by show M - 1 - y < M; omega)
  have h4 : code (D.page (v x) (v (T - y))) = p := Classical.byContradiction fun h => h3 (ite_eq_right h)
  refine Nat.le_trans ?_ (show D.edgeNestings (v x) (v (T - y)) ≤ q by rw [hT y hy]; exact hq x _ hx (by show M - 1 - y < M; omega))
  let F : Nat → Nat → Nat := fun a b => if ((D.pos (v x) < D.pos (v a) ∧ D.pos (v a) < D.pos (v b) ∧ D.pos (v b) < D.pos (v (T - y))) ∨ (D.pos (v a) < D.pos (v x) ∧ D.pos (v (T - y)) < D.pos (v b))) ∧
    D.page (v x) (v (T - y)) ≠ none ∧ D.page (v a) (v b) = D.page (v x) (v (T - y)) then 1 else 0
  let H : Fin n → Fin n → Nat := fun a b => if ((D.pos (v x) < D.pos a ∧ D.pos a < D.pos b ∧ D.pos b < D.pos (v (T - y))) ∨ (D.pos a < D.pos (v x) ∧ D.pos (v (T - y)) < D.pos b)) ∧
    D.page (v x) (v (T - y)) ≠ none ∧ D.page a b = D.page (v x) (v (T - y)) then 1 else 0
  have h5 : (sumN (2 * M) fun a => sumN (2 * M) fun b => F a b) ≤ D.edgeNestings (v x) (v (T - y)) :=
    Nat.le_trans (sumN_le fun a _ => sum_inj v h2 (H (v a))) (sum_inj v h2 fun a => sumFin n (H a))
  have h6 : ∀ a b, b < 2 * M → ((x < a ∧ a < b ∧ b < T - y) ∨ (a < x ∧ T - y < b)) → (if code (D.page (v a) (v b)) = p then 1 else 0) ≤ F a b := fun a b k3 k4 => by
    by_cases k5 : code (D.page (v a) (v b)) = p
    · have : F a b = 1 := ite_eq_left ⟨k4.imp (fun k => ⟨(h2 x a (by omega) (by omega)).2 k.1, (h2 a b (by omega) (by omega)).2 k.2.1, (h2 b (T - y) (by omega) (by omega)).2 k.2.2⟩)
        (fun k => ⟨(h2 a x (by omega) (by omega)).2 k.1, (h2 (T - y) b (by omega) (by omega)).2 k.2⟩), hne, code_inj (k5.trans h4.symm)⟩
      rw [this]; split <;> omega
    · rw [ite_eq_right k5]; exact Nat.zero_le _
  refine Nat.le_trans ?_ h5
  refine Nat.le_trans (Nat.add_le_add ?_ ?_) (sum_boxes F (n := 2 * M) (x := x) (a := x + 1) (k := M - x - 1) (y := y) (b := M) (l := M - y - 1) (b' := T + 1 - y) (by omega) (by omega) (by omega) (by omega))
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
end

/-- Drawings of the complete graph `K_n` on `k` pages in which every edge is crossed at most `q` times. For all numbers `s, t ≥ 1` and `L` with `2 s² L ≤ n` we have
`(s² + (s - 1)²) L² ≤ k (c (L + 1) + 2 q)` with `c = (t + 3) / 2 + q / t`. If `n` is large compared with `√q`, we can choose `s` and `L` such that this gives `k ≥ (1 - o(1)) n / c`.
For `q = l (l + 1) / 2` and `t = l + 1` we have `c = l + 2`. -/
theorem complete_few_crossings {n k q s L : Nat} (t : Nat) (hs : 1 ≤ s) (hn : 2 * (s * s * L) ≤ n) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeCrossings u v ≤ q) : 2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; simp
  have hM : 0 < s * s * L := Nat.mul_pos (Nat.mul_pos hs hs) h0
  obtain ⟨v, _, h2⟩ := sorted (show 0 < n by omega) D.pos D.pos_inj
  have h3 : ∀ x y, x < s * s * L → y < s * s * L → D.pos (v x) < D.pos (v (s * s * L + y)) := fun x y hx hy => (h2 _ _ (by omega) (by omega)).2 (by omega)
  exact window_crossings t hs D v (fun i j hi hj => h2 i j (by omega) (by omega)) (fun x y hx hy => hf _ _ fun h4 => by have := h3 x y hx hy; rw [h4] at this; omega) fun x y hx hy => hq _ _ (h3 x y hx hy)

/-- The same bound for nested edges: the vertices of the complete graph `K_n` lie on a line, its edges are divided into `k` sets, and every edge is nested with at most `q` edges of its own set. -/
theorem complete_few_nestings {n k q s L : Nat} (t : Nat) (hs : 1 ≤ s) (hn : 2 * (s * s * L) ≤ n) (D : GraphDrawing n k) (hf : ∀ u v, u ≠ v → D.page u v ≠ none)
    (hq : ∀ u v, D.pos u < D.pos v → D.edgeNestings u v ≤ q) : 2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; simp
  have hM : 0 < s * s * L := Nat.mul_pos (Nat.mul_pos hs hs) h0
  obtain ⟨v, _, h2⟩ := sorted (show 0 < n by omega) D.pos D.pos_inj
  have h3 : ∀ x y, x < s * s * L → y < s * s * L → D.pos (v x) < D.pos (v (s * s * L + y)) := fun x y hx hy => (h2 _ _ (by omega) (by omega)).2 (by omega)
  exact window_nestings t hs D v (fun i j hi hj => h2 i j (by omega) (by omega)) (fun x y hx hy => hf _ _ fun h4 => by have := h3 x y hx hy; rw [h4] at this; omega) fun x y hx hy => hq _ _ (h3 x y hx hy)

/-! ## Fixed `q` and many vertices -/
/-- With `s = 2 (N + 1)` and `L = ⌊n / (2 s²)⌋` the inequality in `complete_few_crossings` gives `k ≥ (1 - 1 / (N + 1)) n / c` for large `n`, where `c = C / (2 t)`. -/
theorem Defect.limit (q t N : Nat) : ∃ m, ∀ n k, m ≤ n →
    (∀ s L, 1 ≤ s → 2 * (s * s * L) ≤ n → 2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q))) →
    N * (2 * t * n) ≤ (N + 1) * ((t * t + 3 * t + 2 * q) * k) := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    exact ⟨0, fun n k _ _ => by simp⟩
  let C := t * t + 3 * t + 2 * q
  let B := C + 4 * (t * q)
  have hC : 1 ≤ C := by show 1 ≤ t * t + 3 * t + 2 * q; omega
  let r := 2 * N + 1
  let s := r + 1
  let l := 2 * N * (C + 2 * B) + 1
  refine ⟨2 * (s * s * l), fun n k hn h => ?_⟩
  show N * (2 * t * n) ≤ (N + 1) * (C * k)
  have hs : 0 < s * s := Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)
  let L := n / (2 * (s * s))
  have h1 : 2 * (s * s * L) ≤ n := by
    have := Nat.div_mul_le_self n (2 * (s * s))
    have e : 2 * (s * s * L) = n / (2 * (s * s)) * (2 * (s * s)) := by show 2 * (s * s * (n / (2 * (s * s)))) = _; grind
    omega
  have h2 : n < 2 * (s * s) * (L + 1) := by
    have := Nat.lt_div_mul_add (a := n) (show 0 < 2 * (s * s) by omega)
    have e : 2 * (s * s) * (L + 1) = n / (2 * (s * s)) * (2 * (s * s)) + 2 * (s * s) := by show 2 * (s * s) * (n / (2 * (s * s)) + 1) = _; grind
    omega
  have h3 : l ≤ L := (Nat.le_div_iff_mul_le (by omega)).2 (by
    have e : l * (2 * (s * s)) = 2 * (s * s * l) := by grind
    omega)
  have h4 := h s L (Nat.succ_pos r) h1
  change 2 * t * ((s * s + r * r) * (L * L)) ≤ k * (C * (L + 1) + 4 * (t * q)) at h4
  have e1 : C * (L + 1) + 4 * (t * q) = C * L + B := by show C * (L + 1) + 4 * (t * q) = C * L + (C + 4 * (t * q)); grind
  rw [e1] at h4
  -- the choice of `s`
  have h5 : (2 * N + 1) * (s * s) ≤ (N + 1) * (s * s + r * r) := by
    have : (N + 1) * ((2 * N + 1 + 1) * (2 * N + 1 + 1) + (2 * N + 1) * (2 * N + 1)) = (2 * N + 1) * ((2 * N + 1 + 1) * (2 * N + 1 + 1)) + (N + 1) := by grind
    show (2 * N + 1) * ((2 * N + 1 + 1) * (2 * N + 1 + 1)) ≤ (N + 1) * ((2 * N + 1 + 1) * (2 * N + 1 + 1) + (2 * N + 1) * (2 * N + 1))
    omega
  -- the choice of `L`
  have h6 : 2 * N * ((L + 1) * (C * L + B)) ≤ (2 * N + 1) * (C * (L * L)) := by
    have a1 : 2 * N * (C + 2 * B) * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    have a2 : L * L ≤ C * (L * L) := Nat.le_mul_of_pos_left _ hC
    have a3 : 2 * N * B ≤ 2 * N * B * L := Nat.le_mul_of_pos_right _ (by omega)
    have e2 : 2 * N * ((L + 1) * (C * L + B)) = 2 * N * (C * (L * L)) + 2 * N * (C + B) * L + 2 * N * B := by grind
    have e3 : 2 * N * (C + 2 * B) * L = 2 * N * (C + B) * L + 2 * N * B * L := by grind
    have e4 : (2 * N + 1) * (C * (L * L)) = 2 * N * (C * (L * L)) + C * (L * L) := by grind
    omega
  have hX : 0 < C * L + B := by show 0 < C * L + (C + 4 * (t * q)); omega
  refine Nat.le_of_mul_le_mul_right ?_ hX
  have b1 : N * (2 * t * n) * (C * L + B) ≤ N * (2 * t * (2 * (s * s) * (L + 1))) * (C * L + B) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt h2)))
  have b2 := Nat.mul_le_mul_left (2 * t * (s * s)) h6
  have b3 := Nat.mul_le_mul_left (2 * t * (C * (L * L))) h5
  have b4 := Nat.mul_le_mul_left ((N + 1) * C) h4
  have f1 : N * (2 * t * (2 * (s * s) * (L + 1))) * (C * L + B) = 2 * t * (s * s) * (2 * N * ((L + 1) * (C * L + B))) := by grind
  have f2 : 2 * t * (s * s) * ((2 * N + 1) * (C * (L * L))) = 2 * t * (C * (L * L)) * ((2 * N + 1) * (s * s)) := by grind
  have f3 : 2 * t * (C * (L * L)) * ((N + 1) * (s * s + r * r)) = (N + 1) * C * (2 * t * ((s * s + r * r) * (L * L))) := by grind
  have f4 : (N + 1) * C * (k * (C * L + B)) = (N + 1) * (C * k) * (C * L + B) := by grind
  omega

theorem Defect.triangular : ∀ l : Nat, ∃ q, l * (l + 1) = 2 * q
  | 0 => ⟨0, rfl⟩
  | l + 1 => by
    obtain ⟨q, h⟩ := Defect.triangular l
    exact ⟨q + (l + 1), by grind⟩
theorem Defect.divide {l q N n k : Nat} (hq : l * (l + 1) = 2 * q) (h1 : N * (2 * (l + 1) * n) ≤ (N + 1) * (((l + 1) * (l + 1) + 3 * (l + 1) + 2 * q) * k)) :
    N * n ≤ (N + 1) * ((l + 2) * k) := by
  have e1 : (l + 1) * (l + 1) + 3 * (l + 1) + 2 * q = 2 * (l + 1) * (l + 2) := by rw [← hq]; grind
  rw [e1] at h1
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * (l + 1) by omega)
  have e2 : 2 * (l + 1) * (N * n) = N * (2 * (l + 1) * n) := by grind
  have e3 : 2 * (l + 1) * ((N + 1) * ((l + 2) * k)) = (N + 1) * (2 * (l + 1) * (l + 2) * k) := by grind
  omega
/-- If `q` is one of the numbers `0, 1, 3, 6, 10, …`, that is, `2 q = l (l + 1)`, then at least `(1 - o(1)) n / (l + 2)` pages are necessary for a drawing of `K_n` in which every edge is crossed at most `q` times,
and at least `(1 - o(1)) n / (l + 2)` sets are necessary if every edge is nested with at most `q` edges of its own set: for every `N` and all large `n` we have `k ≥ (1 - 1 / (N + 1)) n / (l + 2)`. -/
theorem complete_triangular (l N : Nat) : ∃ m, ∀ (n k : Nat) (D : GraphDrawing n k), m ≤ n → (∀ u v, u ≠ v → D.page u v ≠ none) →
    ((∀ u v, D.pos u < D.pos v → 2 * D.edgeCrossings u v ≤ l * (l + 1)) ∨ (∀ u v, D.pos u < D.pos v → 2 * D.edgeNestings u v ≤ l * (l + 1))) →
    N * n ≤ (N + 1) * ((l + 2) * k) := by
  obtain ⟨q, hq⟩ := Defect.triangular l
  obtain ⟨m, hm⟩ := Defect.limit q (l + 1) N
  refine ⟨m, fun n k D hn hf h => ?_⟩
  have h1 := hm n k hn (h.elim
    (fun h s L hs hL => complete_few_crossings (l + 1) hs hL D hf fun u v huv => by have := h u v huv; omega)
    (fun h s L hs hL => complete_few_nestings (l + 1) hs hL D hf fun u v huv => by have := h u v huv; omega))
  exact Defect.divide hq h1
/-- If the vertices of `K_{m,m}` in one class lie before those in the other class, then the inequalities hold for `s² L ≤ m`. -/
theorem Defect.separated {m k q s L : Nat} (t : Nat) (hs : 1 ≤ s) (hL : 2 * (s * s * L) ≤ 2 * m) (D : GraphDrawing (m + m) k)
    (h : ∀ u v, u.val < m → m ≤ v.val → D.pos u < D.pos v ∧ D.page u v ≠ none)
    (hq : (∀ u v, D.pos u < D.pos v → D.edgeCrossings u v ≤ q) ∨ (∀ u v, D.pos u < D.pos v → D.edgeNestings u v ≤ q)) :
    2 * t * ((s * s + (s - 1) * (s - 1)) * (L * L)) ≤ k * ((t * t + 3 * t + 2 * q) * (L + 1) + 4 * (t * q)) := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; simp
  have hM : 0 < s * s * L := Nat.mul_pos (Nat.mul_pos hs hs) h0
  obtain ⟨v, h1, h2⟩ := sorted (show 0 < m + m by omega) D.pos D.pos_inj
  -- the first `m` vertices on the spine are the first class
  have c1 : ∀ i, i < m → (v i).val < m := fun i hi => Classical.byContradiction fun h3 => by
    have a1 : (sumFin (m + m) fun u => if u.val < m then 1 else 0) ≤ sumFin (m + m) fun u => if D.pos u < D.pos (v i) then 1 else 0 := by
      rw [h1, h1]
      refine sumN_le fun j _ => ?_
      by_cases h4 : (v j).val < m
      · rw [ite_eq_left h4, ite_eq_left (h _ _ h4 (by omega)).1]; exact Nat.le_refl _
      · rw [ite_eq_right h4]; exact Nat.zero_le _
    rw [sumFin_val (m + m) fun j => if j < m then 1 else 0, sumN_lt (fun _ => 1) m (m + m) (by omega), sumN_const, h1,
      sumN_congr (G := fun j => if j < i then 1 else 0) fun j hj => by
        by_cases h4 : j < i
        · rw [ite_eq_left h4, ite_eq_left ((h2 j i hj (by omega)).2 h4)]
        · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 ((h2 j i hj (by omega)).1 h5)],
      sumN_lt (fun _ => 1) i (m + m) (by omega), sumN_const] at a1
    omega
  have c2 : ∀ i, m ≤ i → i < m + m → m ≤ (v i).val := fun i hi hi' => Classical.byContradiction fun h3 => by
    have a1 : (sumFin (m + m) fun u => if u.val < m then 0 else 1) ≤ sumFin (m + m) fun u => if D.pos (v i) < D.pos u then 1 else 0 := by
      rw [h1, h1]
      refine sumN_le fun j _ => ?_
      by_cases h4 : (v j).val < m
      · rw [ite_eq_left h4]; exact Nat.zero_le _
      · rw [ite_eq_right h4, ite_eq_left (h _ _ (by omega) (by omega)).1]; exact Nat.le_refl _
    have a2 : (sumFin (m + m) fun u => if u.val < m then 0 else 1) + (sumN (m + m) fun j => if j < m then 1 else 0) = m + m := by
      rw [sumFin_val (m + m) fun j => if j < m then 0 else 1, ← sumN_add]
      refine Eq.trans (sumN_congr fun j _ => ?_) ((sumN_const (m + m) 1).trans (Nat.mul_one _))
      by_cases h4 : j < m
      · rw [ite_eq_left h4, ite_eq_left h4]
      · rw [ite_eq_right h4, ite_eq_right h4]
    have a3 : (sumFin (m + m) fun u => if D.pos (v i) < D.pos u then 1 else 0) + (sumN (m + m) fun j => if j < i + 1 then 1 else 0) = m + m := by
      rw [h1, ← sumN_add]
      refine Eq.trans (sumN_congr fun j hj => ?_) ((sumN_const (m + m) 1).trans (Nat.mul_one _))
      by_cases h4 : j < i + 1
      · rw [ite_eq_left h4, ite_eq_right fun h5 => by have := (h2 i j hi' hj).1 h5; omega]
      · rw [ite_eq_right h4, ite_eq_left ((h2 i j hi' hj).2 (by omega))]
    rw [sumN_lt (fun _ => 1) _ (m + m) (by omega), sumN_const] at a2 a3
    omega
  let w : Nat → Fin (m + m) := fun i => v (m - s * s * L + i)
  have h3 : ∀ x y, x < s * s * L → y < s * s * L → D.pos (w x) < D.pos (w (s * s * L + y)) ∧ D.page (w x) (w (s * s * L + y)) ≠ none := fun x y hx hy =>
    h _ _ (c1 _ (by omega)) (c2 _ (by omega) (by omega))
  have h4 : ∀ i j, i < 2 * (s * s * L) → j < 2 * (s * s * L) → (D.pos (w i) < D.pos (w j) ↔ i < j) := fun i j hi hj =>
    (h2 _ _ (by omega) (by omega)).trans ⟨fun h => by omega, fun h => by omega⟩
  exact hq.elim (fun hq => window_crossings t hs D w h4 (fun x y hx hy => (h3 x y hx hy).2) fun x y hx hy => hq _ _ (h3 x y hx hy).1)
    fun hq => window_nestings t hs D w h4 (fun x y hx hy => (h3 x y hx hy).2) fun x y hx hy => hq _ _ (h3 x y hx hy).1
/-- The same for `K_{m,m}` if the vertices of one class lie before those of the other class: for every `N` and all large `m` we have `k ≥ (1 - 1 / (N + 1)) 2 m / (l + 2)`. -/
theorem bipartite_triangular (l N : Nat) : ∃ m₀, ∀ (m k : Nat) (D : GraphDrawing (m + m) k), m₀ ≤ m → (∀ u v, u.val < m → m ≤ v.val → D.pos u < D.pos v ∧ D.page u v ≠ none) →
    ((∀ u v, D.pos u < D.pos v → 2 * D.edgeCrossings u v ≤ l * (l + 1)) ∨ (∀ u v, D.pos u < D.pos v → 2 * D.edgeNestings u v ≤ l * (l + 1))) →
    N * (2 * m) ≤ (N + 1) * ((l + 2) * k) := by
  obtain ⟨q, hq⟩ := Defect.triangular l
  obtain ⟨m₀, hm⟩ := Defect.limit q (l + 1) N
  refine ⟨m₀, fun m k D hn hf h => ?_⟩
  have h1 := hm (2 * m) k (by omega) fun s L hs hL => Defect.separated (l + 1) hs hL D hf
    (h.imp (fun h u v huv => by have := h u v huv; omega) (fun h u v huv => by have := h u v huv; omega))
  exact Defect.divide hq h1

/-- Any graph with `n ≥ 2` vertices: if the vertices lie on a line and the edges are divided into `k` sets such that every edge is nested with at most `q` edges of its own set,
then there are at most `k (c (n - 2) + 1)` edges with `c = (t + 3) / 2 + q / t`, for every `t ≥ 1`. For `q = l (l + 1) / 2` and `t = l + 1` we have `c = l + 2`. -/
theorem few_nestings_edges {n k q : Nat} (t : Nat) (D : GraphDrawing n k) (hq : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeNestings u v ≤ q) :
    2 * t * D.edges ≤ k * ((t * t + 3 * t + 2 * q) * (n - 2) + 2 * t) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : D.edges = 0 := by unfold GraphDrawing.edges sumFin; rfl
    rw [this]; exact Nat.zero_le _
  obtain ⟨v, h1, h2⟩ := sorted h0 D.pos D.pos_inj
  let g : Nat → Nat → Nat → Nat := fun p a b => if a < b ∧ b < n ∧ code (D.page (v a) (v b)) = p then 1 else 0
  -- every edge lies in one set
  have h3 : D.edges = sumN k fun p => sumN n fun a => sumN n fun b => g p a b := by
    rw [sumN_comm]
    unfold GraphDrawing.edges
    rw [h1]
    refine sumN_congr fun a ha => ?_
    rw [h1, sumN_comm]
    refine sumN_congr fun b hb => ?_
    by_cases c : D.pos (v a) < D.pos (v b) ∧ D.page (v a) (v b) ≠ none
    · rw [ite_eq_left c]
      refine (Eq.trans (sumN_congr fun p _ => ?_) (page_once k _ ((code_lt _).2 c.2))).symm
      by_cases e : code (D.page (v a) (v b)) = p
      · rw [ite_eq_left e]; exact ite_eq_left ⟨(h2 a b ha hb).1 c.1, hb, e⟩
      · rw [ite_eq_right e]; exact ite_eq_right fun h => e h.2.2
    · rw [ite_eq_right c]
      refine (Eq.trans (sumN_congr fun p hp => ?_) (sumN_zero k)).symm
      exact ite_eq_right fun h => c ⟨(h2 a b ha hb).2 h.1, (code_lt _).1 (by rw [h.2.2]; exact hp)⟩
  -- one set
  have h4 : ∀ p, p < k → 2 * t * (sumN n fun a => sumN n fun b => g p a b) ≤ (t * t + 3 * t + 2 * q) * (n - 2) + 2 * t := by
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    -- the last vertex is no left end, and the first vertex is no right end
    have k1 : (sumN (m + 1) fun a => sumN (m + 1) fun b => g p a b) = sumN m fun a => sumN m fun b => g p a (b + 1) := by
      have k2 : ∀ a, (sumN (m + 1) fun b => g p a b) = sumN m fun b => g p a (b + 1) := fun a => by
        rw [sumN_first, show g p a 0 = 0 from ite_eq_right fun h => by omega, Nat.zero_add]
      rw [sumN_congr fun a _ => k2 a]
      show (sumN m fun a => sumN m fun b => g p a (b + 1)) + (sumN m fun b => g p m (b + 1)) = _
      rw [(sumN_congr fun b hb => ite_eq_right fun h => by omega).trans (sumN_zero m), Nat.add_zero]
    rw [k1]
    have h5 := layer_edges (h := fun x y => g p x (y + 1)) (P := fun i => i) (Q := fun j => m - j) (a := m) (b := m) (q := q) (fun _ _ => by show (if _ then 1 else 0) ≤ 1; split <;> omega)
      (fun _ _ _ _ h => h) (fun i j hi hj h => by change m - i = m - j at h; omega) t (fun x y hx hy h5 => ?_)
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; exact Nat.zero_le _
      · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have e : (t * t + 3 * t + 2 * q) * (m + 1 + 1 - 2) + 2 * t = 2 * t * (m + 1) + 2 * q * (m + 1 - 1) + t * (t + 1) * (m + 1 - 1) := by
          rw [show m + 1 + 1 - 2 = m by omega, show m + 1 - 1 = m by omega]; grind
        exact Nat.le_trans h5 (Nat.le_of_eq e.symm)
    · have h6 := layer_ite h5
      have h7 : D.page (v x) (v (y + 1)) ≠ none := (code_lt _).1 (by rw [h6.2.2]; exact hp)
      refine Nat.le_trans ?_ (hq (v x) (v (y + 1)) ((h2 x (y + 1) (by omega) (by omega)).2 h6.1) h7)
      unfold layerCross GraphDrawing.edgeNestings
      rw [h1]
      refine Nat.le_trans (sumN_le fun a ha => ?_) (sumN_mono _ (Nat.le_succ m))
      rw [h1, sumN_first]
      refine Nat.le_trans (sumN_le fun b hb => ?_) (Nat.le_add_left _ _)
      by_cases c : (x < a ∧ m - y < m - b) ∨ (a < x ∧ m - b < m - y)
      · rw [ite_eq_left c]
        show g p a (b + 1) ≤ _
        by_cases c1 : a < b + 1 ∧ b + 1 < m + 1 ∧ code (D.page (v a) (v (b + 1))) = p
        · have c2 : D.page (v a) (v (b + 1)) = D.page (v x) (v (y + 1)) := code_inj (c1.2.2.trans h6.2.2.symm)
          rw [ite_eq_left ⟨c.imp (fun h => ⟨(h2 x a (by omega) (by omega)).2 h.1, (h2 a (b + 1) (by omega) (by omega)).2 c1.1, (h2 (b + 1) (y + 1) (by omega) (by omega)).2 (by omega)⟩)
            (fun h => ⟨(h2 a x (by omega) (by omega)).2 h.1, (h2 (y + 1) (b + 1) (by omega) (by omega)).2 (by omega)⟩), h7, c2⟩]
          show (if _ then 1 else 0) ≤ 1
          split <;> omega
        · rw [show g p a (b + 1) = 0 from ite_eq_right c1]; exact Nat.zero_le _
      · rw [ite_eq_right c]; exact Nat.zero_le _
  have h5 := sumN_le h4
  rw [sumN_mul, sumN_const, ← h3] at h5
  exact h5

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
