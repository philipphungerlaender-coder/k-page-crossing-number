import KPageCrossing.Exceptions
/-! The lengths `3, …, ⌊n / 2⌋` are divided into at most `2 k` windows: the first one ends with the length `2 m - 4`, and the other ones consist of `m - 2` lengths. The last one can be shorter. -/
namespace KPageCrossing

/-- the first length of the window with the number `j` -/
def cutA (n m : Nat) : Nat → Nat
  | 0 => 3
  | j + 1 => min (2 * m - 3 + j * (m - 2)) (n / 2 + 1)
/-- the length `γ` for this window -/
def refA (n m : Nat) : Nat → Nat
  | 0 => m - 1
  | j + 1 => cutA n m (j + 1) - 2
theorem cutA_zero (n m : Nat) : cutA n m 0 = 3 := rfl
theorem cutA_succ (n m j : Nat) : cutA n m (j + 1) = min (2 * m - 3 + j * (m - 2)) (n / 2 + 1) := rfl
section
variable {n m : Nat} (hm : 7 ≤ m)
include hm
theorem cutA_le (hn : 2 * m + 1 ≤ n) : ∀ j, cutA n m j ≤ cutA n m (j + 1)
  | 0 => by rw [cutA_succ, cutA_zero]; omega
  | j + 1 => by rw [cutA_succ, cutA_succ, Nat.succ_mul j (m - 2)]; omega
theorem cutA_low (hn : 2 * m + 1 ≤ n) : ∀ j, 3 ≤ cutA n m j
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (cutA_low hn j) (cutA_le hm hn j)
theorem cutA_win (hn : 2 * m + 1 ≤ n) {j : Nat} (h : cutA n m j < cutA n m (j + 1)) : Win n m (cutA n m j) (cutA n m (j + 1) - 1) (refA n m j) := by
  cases j with
  | zero =>
    show Win n m 3 (min (2 * m - 3 + 0 * (m - 2)) (n / 2 + 1) - 1) (m - 1)
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | succ j =>
    show Win n m (cutA n m (j + 1)) (cutA n m (j + 1 + 1) - 1) (cutA n m (j + 1) - 2)
    rw [cutA_succ, cutA_succ, Nat.succ_mul j (m - 2)] at *
    generalize j * (m - 2) = x at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
/-- the lengths `γ` and `γ + 1` belong to the windows before -/
theorem refA_mem (hn : 2 * m + 1 ≤ n) (j : Nat) : 3 ≤ refA n m (j + 1) ∧ refA n m (j + 1) + 1 < cutA n m (j + 1) := by
  have h1 : 5 ≤ cutA n m (j + 1) := by
    rw [cutA_succ]
    generalize j * (m - 2) = x
    omega
  show 3 ≤ cutA n m (j + 1) - 2 ∧ cutA n m (j + 1) - 2 + 1 < cutA n m (j + 1)
  omega
theorem cutA_range (hn : 3 * m + 1 ≤ n) {j : Nat} (h : cutA n m j < cutA n m (j + 1)) : Range m (cutA n m j) (cutA n m (j + 1) - 1) := by
  unfold Range
  cases j with
  | zero => rw [cutA_succ, cutA_zero]; omega
  | succ j =>
    rw [cutA_succ, cutA_succ, Nat.succ_mul j (m - 2)] at *
    generalize j * (m - 2) = x at *
    omega
theorem cutA_last {k : Nat} (hk : 1 ≤ k) (hkm : n ≤ k * (m + 1)) : cutA n m (2 * k) = n / 2 + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * k = j + 1 := ⟨2 * k - 1, by omega⟩
  have h1 : k * (m + 1) ≤ k * (2 * (m - 2)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : k * (2 * (m - 2)) = (j + 1) * (m - 2) := by rw [← hj, Nat.mul_comm 2 k, Nat.mul_assoc]
  rw [hj, cutA_succ]
  rw [Nat.succ_mul j (m - 2)] at h2
  omega
end
theorem cutA_cover {n m l : Nat} (h1 : cutA n m 0 ≤ l) : ∀ {J : Nat}, l < cutA n m J → ∃ j, j < J ∧ cutA n m j ≤ l ∧ l < cutA n m (j + 1)
  | 0, h2 => absurd h2 (Nat.not_lt.2 h1)
  | J + 1, h2 => by
    rcases Nat.lt_or_ge l (cutA n m J) with h3 | h3
    · obtain ⟨j, j1, j2⟩ := cutA_cover h1 h3
      exact ⟨j, by omega, j2⟩
    · exact ⟨J, by omega, h3, h2⟩

open Classical in
/-- the residue of the numbers of the long diagonals on the page `p` -/
noncomputable def resf (P c : Nat → Nat → Nat) (n k p : Nat) : Nat := if h : ∃ r, r < k ∧ ∀ x y, x + 3 ≤ y → y + 3 ≤ x + n → (c x y = p ↔ P x y % k = r) then Classical.choose h else 0
namespace Colouring
variable {c : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k)
include D hm hn hk
theorem resf_spec {p : Nat} (hp : p < k) : resf (lift c 3) c n k p < k ∧ ∀ x y, x + 3 ≤ y → y + 3 ≤ x + n → (c x y = p ↔ lift c 3 x y % k = resf (lift c 3) c n k p) := by
  have h1 : ∃ r, r < k ∧ ∀ x y, x + 3 ≤ y → y + 3 ≤ x + n → (c x y = p ↔ lift c 3 x y % k = r) := by
    obtain ⟨a, b, a1, a2, a3⟩ := D.exists_long hm hn.1 hp
    exact ⟨lift c 3 a b % k, Nat.mod_lt _ (by omega), fun x y x1 x2 => by rw [← a3]; exact D.same_page hm hn hk x1 x2 a1 a2⟩
  unfold resf
  rw [dite_eq_left h1]
  exact Classical.choose_spec h1
theorem resf_inj {p q : Nat} (hp : p < k) (hq : q < k) (e : resf (lift c 3) c n k p = resf (lift c 3) c n k q) : p = q := by
  obtain ⟨a, b, a1, a2, a3⟩ := D.exists_long hm hn.1 hp
  have h1 := ((D.resf_spec hm hn hk hp).2 a b a1 a2).1 a3
  rw [e] at h1
  exact a3.symm.trans (((D.resf_spec hm hn hk hq).2 a b a1 a2).2 h1)
end Colouring
end KPageCrossing
