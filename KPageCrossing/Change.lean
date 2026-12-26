import KPageCrossing.Axis
/-! Two pages and `n = 2 m + 1` vertices: the edges between opposite vertices do not all lie on the same page. So there are vertices to which the results on the axis apply. -/
namespace KPageCrossing
namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include P hm hn
theorem not_all : ∃ v, h v (v + m) ≠ 1 := by
  refine Classical.byContradiction fun h0 => ?_
  have h1 : ∀ v, h v (v + m) = 1 := fun v => Classical.byContradiction fun h2 => h0 ⟨v, h2⟩
  have h2 : ∀ d, d + 2 ≤ m → ∀ v w, m - d ≤ w → w ≤ m + 1 + d → h v (v + w) = 1 := by
    intro d
    induction d with
    | zero =>
      intro _ v w h3 h4
      rcases (by omega : w = m ∨ w = m + 1) with h5 | h5
      · rw [h5]; exact h1 v
      · rw [h5, P.H.symm, ← P.H.per', show v + n = v + (m + 1) + m by omega]; exact h1 _
    | succ d ih =>
      intro hd v w h3 h4
      have ih := ih (by omega)
      have key : ∀ x, h x (x + (m - d - 1)) = 1 := by
        intro x
        refine Classical.byContradiction fun h5 => ?_
        have h6 := P.other (a := x) (b := x + (m - d - 1)) (by omega) (by omega) h5
        have h7 := P.arm (x := x) (y := x + (m - d - 1)) (x + m + 2 + d) (x + (m - d)) (x + m + 2 + d) (x + max (m + 2 + d) (2 * m - 2 * d - 1)) (x + n) (by omega)
          (fun z h8 h9 => by rw [show z = x + (z - x) by omega]; exact ih x _ (by omega) (by omega))
          (fun z h8 h9 => by rw [show z = x + (m - d - 1) + (z - (x + (m - d - 1))) by omega]; exact ih _ _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [h6, Nat.one_mul] at h7
        omega
      rcases (by omega : w = m - d - 1 ∨ w = m + 2 + d ∨ (m - d ≤ w ∧ w ≤ m + 1 + d)) with h5 | h5 | h5
      · rw [h5]; exact key v
      · rw [h5, P.H.symm, ← P.H.per', show v + n = v + (m + 2 + d) + (m - d - 1) by omega]; exact key _
      · exact ih v w h5.1 h5.2
  have h3 := h2 (m - 2) (by omega)
  have h4 := P.arm (x := 0) (y := 1) (m + 1) 2 (m + 1) (m + 1) n (by omega) (fun z h5 h6 => by rw [show z = 0 + z by omega]; exact h3 0 z (by omega) (by omega))
    (fun z h5 h6 => by rw [show z = 1 + (z - 1) by omega]; exact h3 1 _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
/-- a vertex where the page changes between the two opposite vertices -/
theorem exists_change : ∃ a, h a (a + m) = 1 ∧ h' a (a + m + 1) = 1 := by
  refine Classical.byContradiction fun h0 => ?_
  have h1 : ∀ a, h a (a + m) = 1 → h (a + 1) (a + 1 + m) = 1 := by
    have step : ∀ a, h a (a + m) = 1 → h (a + m + 1) (a + m + 1 + m) = 1 := by
      intro a h2
      have h3 : h a (a + m + 1) = 1 := Classical.byContradiction fun h4 => h0 ⟨a, h2, P.other (by omega) (by omega) h4⟩
      rw [show a + m + 1 + m = a + n by omega, P.H.per', P.H.symm]; exact h3
    intro a h2
    have h3 := step _ (step a h2)
    rw [show a + m + 1 + m + 1 = a + 1 + n by omega, show a + 1 + n + m = a + 1 + m + n by omega, P.H.per, P.H.per'] at h3
    exact h3
  obtain ⟨v, hv⟩ := P.swap.not_all hm hn
  have hv' := P.swap.other (a := v) (b := v + m) (by omega) (by omega) hv
  have h2 : ∀ d, h (v + d) (v + d + m) = 1 := by
    intro d
    induction d with
    | zero => exact hv'
    | succ d ih => exact h1 _ ih
  obtain ⟨u, hu⟩ := P.not_all hm hn
  refine hu ?_
  have h3 := h2 (u + v * (n - 1))
  have e : v + (u + v * (n - 1)) = u + v * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
  have p1 : ∀ k a b, h (a + k * n) b = h a b := by
    intro k
    induction k with
    | zero => intro a b; rw [Nat.zero_mul]; rfl
    | succ k ih => intro a b; rw [Nat.succ_mul, ← Nat.add_assoc, P.H.per, ih]
  rw [e, p1, show u + v * n + m = u + m + v * n by omega, P.H.symm, p1, P.H.symm] at h3
  exact h3
end Pair
end KPageCrossing
