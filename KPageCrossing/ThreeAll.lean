import KPageCrossing.ThreeMoved2
/-! Three pages: all drawings with the least possible number of crossings. -/
namespace KPageCrossing

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 3 ≤ m) (h0 : 0 < n)
include hs hm
theorem three_cases {D : BookDrawing n 3} (hpos : ∀ i, D.pos i = i.val) (h : IsCrossingNumber n 3 (crossings D)) : (∃ t k, t < n ∧ k ∈ tcodes n δ t ∧ SamePages D (tdraw n δ σ t k)) ∨
    (σ = true ∧ ∃ a t u k y p, ∃ hp : p < 3, Moved n m a t u k y p ∧ SamePages D (shift h0 (tdraw n m true t k) a ⟨p, hp⟩)) := by
  have hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ 3 = 2) := by omega
  have C := (optimal_iff_colouring (k := 3) (m := m) (by decide) (by omega) (by omega) (by omega) D hpos h0).1 h
  by_cases h1 : ∀ a, a < n → Tidy (D.col h0) a
  · left
    obtain ⟨P, S, W⟩ := all_tidy h0 hm hn C h1
    obtain ⟨t₀, h2, h3⟩ := tdraw_complete hs (by omega) h0 S W
    obtain ⟨k, h4, h5⟩ := h3 t₀ (Or.inl rfl)
    exact ⟨t₀, k, h2, h4, h5⟩
  · right
    obtain ⟨a, h2⟩ := Classical.not_forall.1 h1
    obtain ⟨ha, h2⟩ := Classical.not_imp.1 h2
    obtain ⟨D₀, _, C₀, e0, f0⟩ := fix_one h0 hm hn (by decide) C ha h2
    have tidy : ∀ c, c < n → Tidy (D₀.col h0) c := fun c hc => by
      by_cases c1 : c = a
      · rw [c1]; exact e0
      · refine (tidy_congr h0 (by omega) f0 (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]; omega)).2 ?_
        exact Classical.byContradiction fun h3 => loose_unique hs hm h0 C ha hc (Ne.symm c1) h2 h3
    obtain ⟨P, S, W⟩ := all_tidy h0 hm hn C₀ tidy
    have s := short_cases (n := n) (a := a) (b := a) (by omega)
    obtain ⟨rfl, t, u, k, y, p, π, k1, k2, k3, k4, k5, k6, k7, k8⟩ := stray_local hs hm h0 S W C (a := a) (fun j j1 j2 => (f0 _ _ (by omega) (by omega) (not_short_at j1 j2)).symm)
      (f0 _ _ (by omega) (by omega) s.1).symm (f0 _ _ (by omega) (by omega) s.2.1).symm h2
    have hn' : n = 3 * m + 1 ∧ δ = m := hs.elim (fun h => h.2) fun h => absurd h.1 (by decide)
    obtain ⟨hn', rfl⟩ := hn'
    have hp : p < 3 := by rw [k5.page]; split <;> decide
    refine ⟨rfl, a, t, u, k, y, p, hp, ⟨ha, k1, k2, k4, k5⟩, SamePages.of_perm h0 k6 fun x z a1 a2 => ?_⟩
    by_cases h3 : short n a x z
    · rw [col_short h0 _ h3, k8, shift_col_short h0 _ a _ h3]
    · rw [shift_col h0 (by omega) _ a _ a1 a2 h3, ← f0 x z a1 a2 h3, k7 x z a1 a2, tdraw_col hm hn' h0 t k a1 a2]
end

/-! ## The lists of all drawings -/
/-- the position for a given vertex and a given length -/
def tpos (n m a y : Nat) : Nat := (m + y + 4 * n - 2 * (a + 2)) % (2 * n)
theorem tpos_spec {n m a y : Nat} (hn : 4 ≤ n) (ha : a < n) (hy : m + y ≤ n) : tpos n m a y < 2 * n ∧ ∃ u, 2 * (a + 2) + tpos n m a y = 2 * u * n + (m + y) := by
  have h1 := Nat.mod_lt (m + y + 4 * n - 2 * (a + 2)) (show 0 < 2 * n by omega)
  have h2 := Nat.div_add_mod (m + y + 4 * n - 2 * (a + 2)) (2 * n)
  have h3 : (m + y + 4 * n - 2 * (a + 2)) / (2 * n) < 3 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  refine ⟨h1, 2 - (m + y + 4 * n - 2 * (a + 2)) / (2 * n), ?_⟩
  unfold tpos
  generalize (m + y + 4 * n - 2 * (a + 2)) / (2 * n) = w at *
  generalize (m + y + 4 * n - 2 * (a + 2)) % (2 * n) = t at *
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl <;> omega
theorem tpos_unique {n m a y t u : Nat} (hn : 4 ≤ n) (ha : a < n) (hy : m + y ≤ n) (ht : t < 2 * n) (h : 2 * (a + 2) + t = 2 * u * n + (m + y)) : t = tpos n m a y := by
  obtain ⟨h1, u', h2⟩ := tpos_spec hn ha hy
  rw [Nat.mul_assoc] at h h2
  have := mul_tri u u' n
  omega
end KPageCrossing
