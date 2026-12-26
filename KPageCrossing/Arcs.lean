import KPageCrossing.Frame
/-! Two pages and `n = 2 m + 1` vertices: the edges inside the four arcs between the two axes, and the edges in the two divided classes. -/
namespace KPageCrossing

/-- If an edge of the page `h` separates `v` from an arc, then `v` has at most `m - 1` neighbours in this arc. -/
theorem Pair.enclosed {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 1 ≤ m) {x v y l r c : Nat} (h1 : x < v) (h2 : v < y) (h3 : h x y = 1) (h4 : y < l) (h5 : l ≤ r) (h6 : r ≤ x + n)
    (h7 : c ≤ nb h v l r) : c + 1 ≤ m := by
  rcases Nat.eq_zero_or_pos c with h8 | h8
  · omega
  · have h9 := P.count (x := v) (y := y) (p := x + n) (l1 := l) (r1 := r) (l2 := x + n) (r2 := x + n + 1) (c1 := c) (c2 := 1) h2 h8 (Nat.le_refl 1) h7
      (by rw [nb_one, P.H.per', P.H.symm, h3]; exact Nat.le_refl 1) h4 h5 h6 (Nat.le_refl _) (by omega) (by omega)
    omega

namespace Frame
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (F : Frame h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include P F hm hn

/-! ## The page with `m - 1` classes -/
theorem blue_pos {x y : Nat} (h1 : x + 2 ≤ y) (h2 : y ≤ m) (h3 : m + 2 ≤ x + y) : h' x y = 1 := by
  have H := P.H
  rcases Nat.lt_or_ge m (2 * x) with h4 | h4
  · refine Classical.byContradiction fun h5 => ?_
    have h6 := P.swap.other h1 (by omega) h5
    have h7 := P.enclosed (by omega) (x := x) (v := x + 1) (y := y) (l := n - x) (r := n + m - x) (c := m) (by omega) (by omega) h6 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h7 h8 => ?_]
          · omega
          · rcases (by omega : z < n ∨ z = n ∨ n < z) with h9 | h9 | h9
            · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
            · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 (x + 1) (by omega) (by omega))
            · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.posRed (z - n) (x + 1) (by omega) (by omega) (by omega) (by omega) (by omega)))
    omega
  · exact F.posBlue x y h4 h2 h3
theorem blue_neg {p q : Nat} (h1 : p + 2 ≤ q) (h2 : p + q + 1 ≤ m) : h' (n - q) (n - p) = 1 := by
  have H := P.H
  rcases (by omega : (m ≤ 2 * q ∧ (2 * q = m → q ≠ p + 2)) ∨ 2 * q ≤ m) with h4 | h4
  · exact F.negBlue p q (by omega) h4.1 h1 h2 h4.2
  · refine Classical.byContradiction fun h5 => ?_
    have h6 := P.swap.other (by omega) (by omega) h5
    have h7 := P.enclosed (by omega) (x := n - q) (v := n - (p + 1)) (y := n - p) (l := n + p + 2) (r := n + p + 2 + m) (c := m) (by omega) (by omega) h6 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h7 h8 => ?_]
          · omega
          · rw [H.symm]
            rcases Nat.lt_or_ge (n + m) z with h9 | h9
            · exact (H.move (a := n - (2 * n - z)) (b := n - (p + 1)) (Or.inr (by omega)) (Or.inl rfl)).trans (F.negRed (p + 1) (2 * n - z) (by omega) (by omega) (by omega))
            · exact (H.move (a := z - n) (b := n - (p + 1)) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) (p + 1) (by omega) (by omega) (by omega)))
    omega

/-! ## The page with `m` classes, edges that cut off more than one vertex -/
theorem red_pos : ∀ d x y, m ≤ y - x + d → x + 3 ≤ y → x + y ≤ m → h x y = 1 := by
  have H := P.H
  intro d
  induction d with
  | zero => intro x y h1 h2 h3; rw [show x = 0 by omega]; exact F.axis.red0 y (by omega) (by omega)
  | succ d ih =>
    intro x y h1 h2 h3
    rcases Nat.eq_zero_or_pos x with h4 | h4
    · rw [h4]; exact F.axis.red0 y (by omega) (by omega)
    rcases Nat.lt_or_ge m (2 * y) with h5 | h5
    · exact F.posRed x y (by omega) h5 (by omega) h3 (by omega)
    refine Classical.byContradiction fun h6 => ?_
    have h7 := P.other (a := x) (b := y) (by omega) (by omega) h6
    have h8 := P.arm (x := x) (y := y) (m + 1) (y + 1) (m - x + 1) (n - y + 1) (x + n) (by omega) (fun z h8 h9 => ih x z (by omega) (by omega) (by omega))
      (fun z h8 h9 => by
        rcases (by omega : z < n ∨ z = n ∨ n < z) with h10 | h10 | h10
        · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 y (by omega) (by omega))
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (ih (z - n) y (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h7, Nat.one_mul] at h8
    omega
theorem red_neg : ∀ d p q, m ≤ q - p + d → p + 3 ≤ q → q ≤ m → m + 1 ≤ p + q → h (n - q) (n - p) = 1 := by
  have H := P.H
  intro d
  induction d with
  | zero => intro p q h1 h2 h3 h4; omega
  | succ d ih =>
    intro p q h1 h2 h3 h4
    rcases Nat.lt_or_ge (2 * p) m with h5 | h5
    · exact F.negRed p q (by omega) h3 h4
    refine Classical.byContradiction fun h6 => ?_
    have h7 := P.other (a := n - q) (b := n - p) (by omega) (by omega) h6
    have h8 := P.arm (x := n - q) (y := n - p) (n + 1) (n - p + 1) (n + q - m) (n + p + 1) (n - q + n) (by omega)
      (fun z h8 h9 => by rw [show z = n - (n - z) by omega]; exact ih (n - z) q (by omega) (by omega) (by omega) (by omega))
      (fun z h8 h9 => by
        rw [H.symm]
        rcases Nat.lt_or_ge (n + m) z with h10 | h10
        · exact (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans (ih p (2 * n - z) (by omega) (by omega) (by omega) (by omega))
        · exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) p (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h7, Nat.one_mul] at h8
    omega

/-! ## Edges that cut off one vertex `v` -/
theorem short_pos {v : Nat} (h1 : 1 ≤ v) (h2 : 2 * v ≤ m) (h3 : h (v - 1) (v + 1) ≠ 1) : 2 * v + 1 ≤ m ∧ h v (n - v) = 1 ∧ h v (m + 1 - v) = 1 := by
  have h4 := P.other (a := v - 1) (b := v + 1) (by omega) (by omega) h3
  have h5 : 2 * v + 1 ≤ m := by
    refine Classical.byContradiction fun h5 => h3 (F.posRed _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  have h6 : ∀ z, m + 2 - v ≤ z → z < n - v → h' v z = 1 := by
    intro z h6 h7
    rcases Nat.lt_or_ge m z with h8 | h8
    · rw [show z = n - (n - z) by omega]; exact F.axis.blue _ _ h1 (by omega) (by omega)
    · exact F.posBlue v z h2 h8 (by omega)
  refine ⟨h5, ?_, ?_⟩
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := v) (b := n - v) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := v - 1) (v := v) (y := v + 1) (l := m + 2 - v) (r := n - v + 1) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h10) with h11 | h11
            · rw [h11]; exact h8
            · exact h6 z h9 h11)
    omega
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := v) (b := m + 1 - v) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := v - 1) (v := v) (y := v + 1) (l := m + 1 - v) (r := n - v) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le h9 with h11 | h11
            · rw [← h11]; exact h8
            · exact h6 z (by omega) h10)
    omega
theorem short_neg {r : Nat} (h1 : r + 1 ≤ m) (h2 : m + 1 ≤ 2 * r) (h3 : h (n - r - 1) (n - r + 1) ≠ 1) : m + 2 ≤ 2 * r ∧ h r (n - r) = 1 ∧ h (n - r) (n - (m - r)) = 1 := by
  have H' := P.H'
  have h4 := P.other (a := n - r - 1) (b := n - r + 1) (by omega) (by omega) h3
  have h5 : m + 2 ≤ 2 * r := by
    refine Classical.byContradiction fun h5 => h3 ?_
    have h6 := F.negRed (r - 1) (r + 1) (by omega) (by omega) (by omega)
    rw [show n - (r + 1) = n - r - 1 by omega, show n - (r - 1) = n - r + 1 by omega] at h6
    exact h6
  have h6 : ∀ z, n + r + 1 - m ≤ z → z < n + r → h' (n - r) z = 1 := by
    intro z h6 h7
    rcases Nat.lt_or_ge n z with h8 | h8
    · rw [H'.symm]; exact (H'.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.blue (z - n) r (by omega) (by omega) (by omega))
    · rw [show z = n - (n - z) by omega]; exact blue_neg P F hm hn (by omega) (by omega)
  refine ⟨h5, ?_, ?_⟩
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := r) (b := n - r) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := n - r - 1) (v := n - r) (y := n - r + 1) (l := n + r + 1 - m) (r := n + r + 1) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h10) with h11 | h11
            · rw [H'.symm]; exact (H'.move (a := r) (Or.inr (by omega)) (Or.inl rfl)).trans h8
            · exact h6 z h9 h11)
    omega
  · refine Classical.byContradiction fun h7 => ?_
    have h8 := P.other (a := n - r) (b := n - (m - r)) (by omega) (by omega) h7
    have h9 := P.swap.enclosed (by omega) (x := n - r - 1) (v := n - r) (y := n - r + 1) (l := n + r - m) (r := n + r) (c := m) (by omega) (by omega) h4 (by omega) (by omega) (by omega)
      (by rw [nb_full fun z h9 h10 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le h9 with h11 | h11
            · rw [← h11, show n + r - m = n - (m - r) by omega]; exact h8
            · exact h6 z (by omega) h10)
    omega

/-! ## Crossing edges in the two divided classes -/
theorem cross_pos {x i y : Nat} (h1 : 1 ≤ x) (h2 : x < i) (h3 : i < y) (h4 : x + y = m + 1) (h5 : h i (n - i) = 1) (h6 : h x y = 1) : False := by
  have H := P.H
  have red := red_pos P F hm hn m
  -- the edges that cut off one vertex
  have s1 : i = x + 1 → h x (x + 2) = 1 := by
    intro e
    rcases Nat.eq_or_lt_of_le (show x + 2 ≤ y by omega) with h7 | h7
    · rw [h7]; exact h6
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := x) (b := x + 2) (by omega) (by omega) h8
    have h10 := P.arm (x := x) (y := x + 2) (m + 1) (x + 3) (y + 1) (n - x - 1) (x + n) (by omega)
      (fun z h10 h11 => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h11) with h12 | h12
        · rw [h12]; exact h6
        · exact red x z (by omega) h10 (by omega))
      (fun z h10 h11 => by
        rcases (by omega : z < n ∨ z = n ∨ n < z) with h12 | h12 | h12
        · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 (x + 2) (by omega) (by omega))
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (red (z - n) (x + 2) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have s2 : i = x + 1 → h (x - 1) (x + 1) = 1 := by
    intro e
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := x - 1) (b := x + 1) (by omega) (by omega) h8
    have h10 := P.arm (x := x - 1) (y := x + 1) (m + 1) (x + 2) (y + 1) (n - x - 1) (x - 1 + n) (by omega)
      (fun z h10 h11 => red (x - 1) z (by omega) (by omega) (by omega))
      (fun z h10 h11 => by
        rcases (by omega : z = n - (x + 1) ∨ (n - (x + 1) < z ∧ z < n) ∨ z = n ∨ n < z) with h12 | h12 | h12 | h12
        · rw [h12, ← e]; exact h5
        · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red0 (x + 1) (by omega) (by omega))
        · rw [H.symm]; exact (H.move (Or.inr (by omega)) (Or.inl rfl)).trans (red (z - n) (x + 1) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have h7 := P.arm (x := x) (y := i) (m + 1) (i + 1) (y + 1) (n - i) (x + n) h2
    (fun z h7 h8 => by
      rcases (by omega : z = y ∨ (z < y ∧ x + 3 ≤ z) ∨ (i = x + 1 ∧ z = x + 2)) with h9 | h9 | h9
      · rw [h9]; exact h6
      · exact red x z (by omega) h9.2 (by omega)
      · rw [h9.2]; exact s1 h9.1)
    (fun z h7 h8 => by
      rcases (by omega : z = n - i ∨ (n - i < z ∧ z < n) ∨ n ≤ z) with h9 | h9 | h9
      · rw [h9]; exact h5
      · rw [show z = n - (n - z) by omega]; exact F.axis.red _ _ (by omega) (by omega) (by omega)
      · rw [H.symm]
        refine (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans ?_
        rcases (by omega : z - n + 3 ≤ i ∨ (i = x + 1 ∧ z - n = x - 1)) with h10 | h10
        · exact red _ i (by omega) h10 (by omega)
        · rw [h10.2, h10.1]; exact s2 h10.1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
theorem cross_neg {p i q : Nat} (h2 : p < i) (h3 : i < q) (h4 : p + q = m) (h5 : h i (n - i) = 1) (h6 : h (n - q) (n - p) = 1) : False := by
  have H := P.H
  have red := red_neg P F hm hn m
  have h5' : ∀ z, z = n + i → h (n - i) z = 1 := fun z hz => by rw [H.symm]; exact (H.move (a := i) (Or.inr (by omega)) (Or.inl rfl)).trans h5
  have s1 : i + 1 = q → h (n - q) (n - q + 2) = 1 := by
    intro e
    rcases Nat.eq_or_lt_of_le (show p + 2 ≤ q by omega) with h7 | h7
    · rw [show n - q + 2 = n - p by omega]; exact h6
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := n - q) (b := n - q + 2) (by omega) (by omega) h8
    have h10 := P.arm (x := n - q) (y := n - q + 2) (n + 1) (n - q + 3) (n - p + 1) (n + (q - 1)) (n - q + n) (by omega)
      (fun z h10 h11 => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h11) with h12 | h12
        · rw [h12]; exact h6
        · rw [show z = n - (n - z) by omega]; exact red (n - z) q (by omega) (by omega) (by omega) (by omega))
      (fun z h10 h11 => by
        rw [H.symm, show n - q + 2 = n - (q - 2) by omega]
        rcases Nat.lt_or_ge (n + m) z with h12 | h12
        · exact (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans (red (q - 2) (2 * n - z) (by omega) (by omega) (by omega) (by omega))
        · exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) (q - 2) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have s2 : i + 1 = q → q + 1 ≤ m → h (n - (q + 1)) (n - i) = 1 := by
    intro e e'
    refine Classical.byContradiction fun h8 => ?_
    have h9 := P.other (a := n - (q + 1)) (b := n - i) (by omega) (by omega) h8
    have h10 := P.arm (x := n - (q + 1)) (y := n - i) (n + 1) (n - i + 1) (n - p + 1) (n + i) (n - (q + 1) + n) (by omega)
      (fun z h10 h11 => by rw [show z = n - (n - z) by omega]; exact red (n - z) (q + 1) (by omega) (by omega) (by omega) (by omega))
      (fun z h10 h11 => by
        rcases (by omega : z = n + i ∨ (n + i < z ∧ z ≤ n + m) ∨ n + m < z) with h12 | h12 | h12
        · exact h5' z h12
        · rw [H.symm]; exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) i (by omega) (by omega) (by omega))
        · rw [H.symm]; exact (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans (red i (2 * n - z) (by omega) (by omega) (by omega) (by omega)))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h9, Nat.one_mul] at h10
    omega
  have h7 := P.arm (x := n - q) (y := n - i) (n + 1) (n - i + 1) (n - p + 1) (n + i) (n - q + n) (by omega)
    (fun z h7 h8 => by
      rcases (by omega : z = n - p ∨ (n - q + 3 ≤ z ∧ z < n - p) ∨ (i + 1 = q ∧ z = n - q + 2)) with h9 | h9 | h9
      · rw [h9]; exact h6
      · rw [show z = n - (n - z) by omega]; exact red (n - z) q (by omega) (by omega) (by omega) (by omega)
      · rw [h9.2]; exact s1 h9.1)
    (fun z h7 h8 => by
      rcases (by omega : z = n + i ∨ (n + i < z ∧ z ≤ n + m) ∨ n + m < z) with h9 | h9 | h9
      · exact h5' z h9
      · rw [H.symm]; exact (H.move (a := z - n) (Or.inr (by omega)) (Or.inl rfl)).trans (F.axis.red (z - n) i (by omega) (by omega) (by omega))
      · rw [H.symm]
        refine (H.move (a := n - (2 * n - z)) (Or.inr (by omega)) (Or.inl rfl)).trans ?_
        rcases (by omega : i + 3 ≤ 2 * n - z ∨ (i + 1 = q ∧ 2 * n - z = q + 1)) with h10 | h10
        · exact red i _ (by omega) h10 (by omega) (by omega)
        · rw [h10.2]; exact s2 h10.1 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
end Frame
end KPageCrossing
