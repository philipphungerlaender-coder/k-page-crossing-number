import KPageCrossing.Exact
/-! Equality in the one-page inequality for `m` means two inequalities for every pair of vertices and every way to cut the circle. -/
namespace KPageCrossing

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n : Nat}
include hg

theorem U_co (a b : Nat) : U (co g) a b + U g a b = a := by
  unfold U
  rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg r b; unfold co; omega, sumN_const, Nat.mul_one]
theorem R_co (a b : Nat) : R (co g) n a b + R g n a b = n - 1 - b := by
  unfold R
  rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg a (b + 1 + r); unfold co; omega, sumN_const, Nat.mul_one]
/-- the missing edges in the second inequality, for the page and for its complement -/
theorem missing_total (i : Nat) : t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n (fun a b => (1 - co g a b) * (i - out n a b)) = SQ n i := by
  unfold SQ
  rw [← t2_add]
  refine t2_congr fun a b _ _ => ?_
  rcases bit_cases (hg a b) with h | h <;> unfold co <;> rw [h] <;> simp
theorem weight_total {i : Nat} (hi : 2 * i + 2 ≤ n) : t2 n (fun a b => g a b * min (b - a - 1) i) = Y g n i + t2 n fun a b => (1 - co g a b) * (i - out n a b) := by
  unfold Y
  rw [← t2_add]
  refine t2_congr fun a b hab hb => ?_
  rw [show 1 - co g a b = g a b by have := hg a b; unfold co; omega, ← Nat.mul_add]
  congr 1
  unfold lev out; omega

/-- equality in the one-page inequality is equality on every level -/
theorem sharp_levels {q : Nat} (hq : 2 * q + 3 ≤ n) : Sharp g n (q + 1) ↔
    (∀ j, j ≤ q → 3 * SQ n j = SL g n j + SL (co g) n j) ∧ ∀ j, q + 1 ≤ j → 2 * j + 2 ≤ n → SP n j + SQ n j = SL g n j + SL (co g) n j + Y g n j := by
  have h1 := one_page_exact hg q hq
  have h2 : ∀ j, j < q + 1 → 3 * SQ n j ≤ SL g n j + SL (co g) n j := fun j hj => levels_low hg (by omega)
  have h3 : ∀ t, t < n - 2 - 1 - 2 * q → SP n (min (q + 1 + t) (n - 2 - (q + 1 + t))) + SQ n (min (q + 1 + t) (n - 2 - (q + 1 + t))) ≤
      SL g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) + SL (co g) n (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) := fun t ht => levels_middle hg (by omega)
  have h4 := sumN_le h2
  have h5 := sumN_le h3
  rw [sumN_mul] at h4
  have e : sumN (q + 1) (fun i => Y g n i + 2 * SQ n i) = sumN (q + 1) (Y g n) + 2 * sumN (q + 1) (SQ n) := by rw [sumN_add, sumN_mul]
  unfold Sharp
  rw [e]
  constructor
  · intro h
    have c1 : sumN (q + 1) (fun j => 3 * SQ n j) = sumN (q + 1) fun j => SL g n j + SL (co g) n j := by rw [sumN_mul]; omega
    have c2 := Nat.le_antisymm h5 (by omega)
    refine ⟨fun j hj => eq_of_sum_eq _ h2 c1 j (by omega), fun j hj hj' => ?_⟩
    have a0 := eq_of_sum_eq _ h3 c2 (j - (q + 1)) (by omega)
    rw [show min (q + 1 + (j - (q + 1))) (n - 2 - (q + 1 + (j - (q + 1)))) = j by omega] at a0
    exact a0
  · rintro ⟨a1, a2⟩
    have c1 : sumN (q + 1) (fun j => 3 * SQ n j) = sumN (q + 1) fun j => SL g n j + SL (co g) n j := sumN_congr fun j hj => a1 j (by omega)
    have c2 := sumN_congr (n := n - 2 - 1 - 2 * q) fun t ht => a2 (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega) (by omega)
    rw [sumN_mul] at c1
    omega

/-- The two inequalities for an edge or a missing edge between `a < b`: either one of the two arms is empty, or there are at most `m` vertices on the left side,
and either one of the arms is full, or there are at least `m - 1` vertices on the left side. -/
theorem sharp_pairs {m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) : Sharp g n m ↔ ∀ a b, a < b → b < n →
    (U g a b = 0 ∨ R g n a b = 0 ∨ L g n a b ≤ m) ∧ (U g a b = a ∨ R g n a b = n - 1 - b ∨ m ≤ L g n a b + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  constructor
  · intro h a b hab hb
    have h1 := arms_full hg (by omega) h hab hb
    refine ⟨?_, by omega⟩
    have h2 := (sharp_levels hg (by omega)).1 h
    have hU := U_co hg a b
    have hR := R_co hg (n := n) a b
    have hL := L_co hg n a b hab hb
    have hR' := R_le hg n a b
    have hU' := U_le hg a b
    have eL : L g n a b = R g n a b + U g a b + (1 - g a b) * (b - a - 1) := rfl
    have eL' : L (co g) n a b = R (co g) n a b + U (co g) a b + (1 - co g a b) * (b - a - 1) := rfl
    refine Classical.byContradiction fun h3 => ?_
    -- equality on a middle level
    have mid : ∀ j, q + 1 ≤ j → 2 * j + 2 ≤ n → (j - (R g n a b + (1 - g a b) * (b - a - 1)) = (j - L g n a b) + min (U g a b) (j - (1 - g a b) * (b - a - 1))) ∧
        (j - (R (co g) n a b + (1 - co g a b) * (b - a - 1) + a)) + (j - (n - 1 - b) - (U (co g) a b + (1 - co g a b) * (b - a - 1))) = (j - L (co g) n a b) + co g a b * (j - out n a b) := by
      intro j hj hj'
      have a1 := h2.2 j hj hj'
      have a2 := first_bound hg n j
      have a3 := second_bound (co_le g) n j (by omega)
      have a4 := weight_total hg hj'
      refine ⟨first_eq hg (n := n) (i := j) (by unfold SP SQ SL at *; omega) hab hb, second_eq (co_le g) (n := n) (i := j) (by omega) (by unfold SP SQ SL at *; omega) hab hb⟩
    have a5 : q ≤ L (co g) n a b := by omega
    rcases Nat.lt_or_ge n (2 * (q + 1) + 2) with h4 | h4
    · omega
    · rcases Nat.lt_or_ge ((1 - g a b) * (b - a - 1)) (q + 1) with h5 | h5
      · have := (mid (q + 1) (Nat.le_refl _) h4).1; omega
      · rcases Nat.lt_or_ge n (2 * ((1 - g a b) * (b - a - 1) + 1) + 2) with h6 | h6
        · have h7 : g a b = 0 := by
            rcases bit_cases (hg a b) with h7 | h7
            · exact h7
            · rw [h7, Nat.sub_self, Nat.zero_mul] at h5; omega
          have h8 : co g a b = 1 := by unfold co; omega
          rcases Nat.lt_or_ge n (2 * (L (co g) n a b + 1) + 2) with h9 | h9
          · omega
          · have h10 := (mid (L (co g) n a b + 1) (by omega) h9).2
            rw [h8, Nat.sub_self, Nat.zero_mul] at h10 eL'
            omega
        · have := (mid ((1 - g a b) * (b - a - 1) + 1) (by omega) h6).1; omega
  · intro h
    refine (sharp_levels hg (by omega)).2 ⟨fun j hj => ?_, fun j hj hj' => ?_⟩
    · obtain ⟨a1, a2, _⟩ := second_total hg (n := n) (i := j) (by omega)
      obtain ⟨b1, b2, _⟩ := second_total (co_le g) (n := n) (i := j) (by omega)
      have a3 := missing_total hg (n := n) j
      rw [t2_congr (G := fun a b => (j - L g n a b) + g a b * (j - out n a b)) fun a b hab hb => ?_] at a1
      · rw [t2_congr (G := fun a b => (j - L (co g) n a b) + co g a b * (j - out n a b)) fun a b hab hb => ?_] at b1
        · omega
        · obtain ⟨h1, h2⟩ := h a b hab hb
          have hU := U_co hg a b
          have hR := R_co hg (n := n) a b
          have hL := L_co hg n a b hab hb
          have eL' : L (co g) n a b = R (co g) n a b + U (co g) a b + (1 - co g a b) * (b - a - 1) := rfl
          unfold out
          rcases bit_cases (co_le g a b) with h3 | h3
          · rw [h3] at eL' ⊢; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul] at eL' ⊢; omega
          · rw [h3] at eL' ⊢; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul] at eL' ⊢; omega
      · obtain ⟨h1, h2⟩ := h a b hab hb
        have hR' := R_le hg n a b
        have hU' := U_le hg a b
        have eL : L g n a b = R g n a b + U g a b + (1 - g a b) * (b - a - 1) := rfl
        unfold out
        rcases bit_cases (hg a b) with h3 | h3
        · rw [h3] at eL ⊢; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul] at eL ⊢; omega
        · rw [h3] at eL ⊢; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul] at eL ⊢; omega
    · obtain ⟨a1, a2, _⟩ := first_total hg (n := n) j
      obtain ⟨b1, b2, _⟩ := second_total (co_le g) (n := n) (i := j) (by omega)
      have a3 := weight_total hg hj'
      rw [t2_congr (G := fun a b => (j - L g n a b) + min (U g a b) (j - (1 - g a b) * (b - a - 1))) fun a b hab hb => ?_] at a1
      · rw [t2_congr (G := fun a b => (j - L (co g) n a b) + co g a b * (j - out n a b)) fun a b hab hb => ?_] at b1
        · omega
        · obtain ⟨h1, h2⟩ := h a b hab hb
          have hU := U_co hg a b
          have hR := R_co hg (n := n) a b
          have hL := L_co hg n a b hab hb
          have eL' : L (co g) n a b = R (co g) n a b + U (co g) a b + (1 - co g a b) * (b - a - 1) := rfl
          unfold out
          rcases bit_cases (co_le g a b) with h3 | h3
          · rw [h3] at eL' ⊢; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul] at eL' ⊢; omega
          · rw [h3] at eL' ⊢; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul] at eL' ⊢; omega
      · obtain ⟨h1, h2⟩ := h a b hab hb
        have eL : L g n a b = R g n a b + U g a b + (1 - g a b) * (b - a - 1) := rfl
        omega
end
end KPageCrossing
