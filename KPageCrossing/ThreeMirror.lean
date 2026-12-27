import KPageCrossing.TurnCount
import KPageCrossing.ThreeMoved2
/-! Three pages: rotations and reflections of sorted drawings. -/
namespace KPageCrossing

section
variable {n δ : Nat} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {Z B A : Nat → Bool}
/-- the numbers after a rotation -/
theorem Num_turn (t a x y : Nat) : Num n δ t Z B A (x + a) (y + a) = Num n δ (t + 2 * a) Z B A x y := by
  unfold Num
  rw [show x + a + (y + a) + t = x + y + (t + 2 * a) by omega, show y + a - (x + a) = y - x by omega]
include h1 h2
/-- the numbers after a reflection -/
theorem Num_mirror {J t t' u v x y : Nat} (hJ : J % 2 = 0) (a1 : x + 2 ≤ y) (a2 : y + 2 ≤ x + n) (e1 : v - u = y - x) (e2 : u + v + t + (x + y + t') = J * n) :
    Num n δ t Z B A u v + Num n δ t' (fun z => !Z z) (fun y => !A y) (fun w => !B w) x y = 3 * J + 1 := by
  have h0 : 0 < n := by omega
  obtain ⟨q, r, h3, h4⟩ := class_pos t' h0 x y
  rw [Num_eq t' _ _ _ h3 h4]
  have hl : y - x ≤ n := by omega
  rcases Nat.eq_zero_or_pos r with rfl | h5
  · have h6 : q ≤ J := Nat.le_of_mul_le_mul_right (show q * n ≤ J * n by omega) h0
    have h7 : (J - q) * n = J * n - q * n := Nat.sub_mul _ _ _
    rw [Num_eq t _ _ _ (q := J - q) (r := 0) h0 (by omega), e1, show lam n (J - q) (y - x) = lam n q (y - x) by unfold lam; split <;> split <;> omega, fnum_zero, fnum_zero]
    cases Z (lam n q (y - x)) <;> simp <;> omega
  · have h6 : q < J := Classical.byContradiction fun h => by
      have := Nat.mul_le_mul_right n (Nat.le_of_not_lt h); omega
    have h7 : (J - (q + 1)) * n = J * n - (q * n + n) := by rw [Nat.sub_mul, Nat.succ_mul]
    have h8 : q * n + n ≤ J * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n h6
    rw [Num_eq t _ _ _ (q := J - (q + 1)) (r := n - r) (by omega) (by omega), e1, show lam n (J - (q + 1)) (y - x) = n - lam n q (y - x) by unfold lam; split <;> split <;> omega]
    have h9 : n - (n - lam n q (y - x)) = lam n q (y - x) := by unfold lam; split <;> omega
    generalize lam n q (y - x) = l at *
    rcases (by omega : r < δ ∨ r = δ ∨ (δ < r ∧ r < n - δ) ∨ r = n - δ ∨ n - δ < r) with h | h | h | h | h
    · rw [fnum_plus _ h5 h, fnum_minus h1 h2 _ (by omega)]; omega
    · subst h
      rw [fnum_right h1, fnum_left h1 h2, h9]
      cases A l <;> simp <;> omega
    · rw [fnum_mid h1 _ h.1 h.2, fnum_mid h1 _ (by omega) (by omega)]; omega
    · subst h
      rw [fnum_left h1 h2, show n - (n - δ) = δ by omega, fnum_right h1]
      cases B (n - l) <;> simp <;> omega
    · rw [fnum_minus h1 h2 _ h, fnum_plus _ (by omega) (by omega)]; omega
/-- the numbers after a half turn -/
theorem Num_half (t : Nat) {x y : Nat} (a1 : x + 2 ≤ y) (a2 : y + 2 ≤ x + n) : Num n δ (t + n) Z B A x y = Num n δ t (fun z => Z (n - z)) (fun y => B (n - y)) (fun w => A (n - w)) x y + 3 := by
  obtain ⟨q, r, h3, h4⟩ := class_pos t (show 0 < n by omega) x y
  rw [Num_eq t _ _ _ h3 h4, Num_eq (t + n) _ _ _ (q := q + 1) h3 (by rw [Nat.succ_mul]; omega), show lam n (q + 1) (y - x) = n - lam n q (y - x) by unfold lam; split <;> split <;> omega]
  have h5 : fnum n δ (fun z => Z (n - z)) (fun y => B (n - y)) (fun w => A (n - w)) r (lam n q (y - x)) = fnum n δ Z B A r (n - lam n q (y - x)) := rfl
  rw [h5]; omega
/-- another choice of the three classes if one of the pages does not begin with the class `δ`, for `n = 3 δ + 1` -/
theorem Num_next_true (hn : n = 3 * δ + 1) (t : Nat) {x y : Nat} (a1 : x + 2 ≤ y) (a2 : y + 2 ≤ x + n) : Num n δ (t + δ) A Z (fun _ => true) x y = Num n δ t Z (fun _ => false) A x y + 1 := by
  obtain ⟨q, r, h3, h4⟩ := class_pos t (show 0 < n by omega) x y
  rw [Num_eq t _ _ _ h3 h4]
  rcases (by omega : r = 0 ∨ (0 < r ∧ r < δ) ∨ r = δ ∨ r = δ + 1 ∨ (δ + 1 < r ∧ r < n - δ) ∨ r = n - δ ∨ n - δ < r) with h | h | h | h | h | h | h
  · subst h
    rw [Num_eq (t + δ) _ _ _ (q := q) (r := δ) (by omega) (by omega), fnum_right h1, fnum_zero]
    cases Z (lam n q (y - x)) <;> simp
  · rw [Num_eq (t + δ) _ _ _ (q := q) (r := r + δ) (by omega) (by omega), fnum_plus _ h.1 h.2, fnum_mid h1 _ (by omega) (by omega)]
  · subst h
    rw [Num_eq (t + r) _ _ _ (q := q) (r := r + r) (by omega) (by omega), fnum_right h1, fnum_mid h1 _ (by omega) (by omega)]; rfl
  · subst h
    rw [Num_eq (t + δ) _ _ _ (q := q) (r := n - δ) (by omega) (by omega), fnum_left h1 h2, fnum_mid h1 _ (by omega) (by omega)]; rfl
  · rw [Num_eq (t + δ) _ _ _ (q := q) (r := r + δ) (by omega) (by omega), fnum_mid h1 _ (by omega) h.2, fnum_minus h1 h2 _ (by omega)]
  · subst h
    rw [Num_eq (t + δ) _ _ _ (q := q + 1) (r := 0) (by omega) (by rw [Nat.succ_mul]; omega), fnum_left h1 h2, fnum_zero, show lam n (q + 1) (y - x) = n - lam n q (y - x) by unfold lam; split <;> split <;> omega]
    cases A (n - lam n q (y - x)) <;> simp <;> omega
  · rw [Num_eq (t + δ) _ _ _ (q := q + 1) (r := r + δ - n) (by omega) (by rw [Nat.succ_mul]; omega), fnum_minus h1 h2 _ h, fnum_plus _ (by omega) (by omega)]; omega
/-- another choice of the three classes if one of the pages does not begin with the class `n - δ`, for `n + 1 = 3 δ` -/
theorem Num_next_false (hn : n + 1 = 3 * δ) (t : Nat) {x y : Nat} (a1 : x + 2 ≤ y) (a2 : y + 2 ≤ x + n) : Num n δ (t + δ) Z B (fun _ => false) x y = Num n δ t B (fun _ => true) Z x y + 1 := by
  obtain ⟨q, r, h3, h4⟩ := class_pos t (show 0 < n by omega) x y
  rw [Num_eq t _ _ _ h3 h4]
  rcases (by omega : r = 0 ∨ (0 < r ∧ r + 1 < δ) ∨ r + 1 = δ ∨ r = δ ∨ (δ < r ∧ r < n - δ) ∨ r = n - δ ∨ n - δ < r) with h | h | h | h | h | h | h
  · subst h
    rw [Num_eq (t + δ) _ _ _ (q := q) (r := δ) (by omega) (by omega), fnum_right h1, fnum_zero]
    cases B (lam n q (y - x)) <;> simp
  · rw [Num_eq (t + δ) _ _ _ (q := q) (r := r + δ) (by omega) (by omega), fnum_plus _ h.1 (by omega), fnum_mid h1 _ (by omega) (by omega)]
  · rw [Num_eq (t + δ) _ _ _ (q := q) (r := n - δ) (by omega) (by omega), fnum_left h1 h2, fnum_plus (r := r) _ (by omega) (by omega)]; rfl
  · subst h
    rw [Num_eq (t + r) _ _ _ (q := q) (r := r + r) (by omega) (by omega), fnum_right h1, fnum_minus h1 h2 _ (by omega)]; rfl
  · rw [Num_eq (t + δ) _ _ _ (q := q) (r := r + δ) (by omega) (by omega), fnum_mid h1 _ h.1 h.2, fnum_minus h1 h2 _ (by omega)]
  · subst h
    rw [Num_eq (t + δ) _ _ _ (q := q + 1) (r := 0) (by omega) (by rw [Nat.succ_mul]; omega), fnum_left h1 h2, fnum_zero, show lam n (q + 1) (y - x) = n - lam n q (y - x) by unfold lam; split <;> split <;> omega]
    cases Z (n - lam n q (y - x)) <;> simp <;> omega
  · rw [Num_eq (t + δ) _ _ _ (q := q + 1) (r := r + δ - n) (by omega) (by rw [Nat.succ_mul]; omega), fnum_minus h1 h2 _ h, fnum_plus _ (by omega) (by omega)]; omega
end
end KPageCrossing
