import KPageCrossing.Strip
/-! Drawings of `K_n` on `k` pages with `Z_k(n)` crossings: every page satisfies the one-page inequality with equality. -/
namespace KPageCrossing

section
variable (k n : Nat)
theorem le_blk {p u : Nat} (hp : p < k) (h : start k n (p + 1) ≤ u) : p + 1 ≤ blk k n u := by
  have h1 : (sumN k fun q => if q < p + 1 then 1 else 0) ≤ blk k n u := by
    refine sumN_le fun q _ => ?_
    by_cases h2 : q < p + 1
    · have := start_mono k n (show q + 1 ≤ p + 1 by omega)
      rw [ite_eq_left h2, ite_eq_left (by omega)]; exact Nat.le_refl _
    · rw [ite_eq_right h2]; exact Nat.zero_le _
  rw [count_lt] at h1; omega
theorem blk_iff {p u : Nat} (hp : p < k) : blk k n u = p ↔ start k n p ≤ u ∧ u < start k n p + size k n p := by
  rw [← start_succ]
  constructor
  · intro h
    constructor
    · rcases Nat.lt_or_ge u (start k n p) with h1 | h1
      · have := blk_lt k n h1; omega
      · exact h1
    · rcases Nat.lt_or_ge u (start k n (p + 1)) with h1 | h1
      · exact h1
      · have := le_blk k n hp h1; omega
  · intro h; exact blk_eq k n hp h.1 h.2
/-- the pages of the standard drawing and its rotations -/
theorem rotd_page (hk : 0 < k) (h0 : 0 < n) {p : Nat} (hp : p < k) (t : Nat) : pg (rotd (blk k n) n t) p = cls n (size k n p) (t + (n - start k n p)) := by
  funext a b
  have h1 := start_succ k n p
  have h2 := start_mono k n (show p + 1 ≤ k by omega)
  rw [start_last k n hk] at h2
  have h3 := blk_iff k n (u := (a + b + t) % n) hp
  have h4 := Nat.mod_lt (a + b + t) h0
  have e : (a + b + (t + (n - start k n p))) % n = ((a + b + t) % n + (n - start k n p)) % n := by rw [Nat.mod_add_mod, ← Nat.add_assoc]
  unfold pg rotd cls
  rw [e]
  generalize (a + b + t) % n = x at *
  have h5 : (x + (n - start k n p)) % n < size k n p ↔ blk k n x = p := by
    rw [h3]
    rcases Nat.lt_or_ge x (start k n p) with h6 | h6
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show x + (n - start k n p) = x - start k n p + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  by_cases h6 : blk k n x = p
  · rw [ite_eq_left h6, ite_eq_left (h5.2 h6)]
  · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 (h5.1 h7)]
/-- all rotations of the standard drawing have the number of crossings of the lower bound -/
theorem rotd_crossings (hk : 0 < k) (h0 : 0 < n) (t : Nat) : 24 * T (rotd (blk k n) n t) n = Z24 k n := by
  have hb : ∀ t a b, rotd (blk k n) n t a b < k := fun t a b => blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ h0)
  have h1 := rotations_sum k n hk
  have h2 := eq_of_sum_eq (F := fun _ => Z24 k n) (G := fun t => 24 * T (rotd (blk k n) n t) n) n (fun t _ => lower_ordered hk _ (hb t) n) (by rw [sumN_const, sumN_mul, h1]) (t % n) (Nat.mod_lt t h0)
  have e : rotd (blk k n) n (t % n) = rotd (blk k n) n t := funext fun a => funext fun b => by unfold rotd; rw [Nat.add_mod_mod]
  rw [e] at h2
  exact h2.symm
end

section
variable {k n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (hk : 0 < k)
include hm hn
/-- the sum of the one-page inequalities over the pages of a drawing -/
theorem sum_pages (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) :
    (∀ p, p < k → sumN m (fun i => Y (pg col p) n i + 2 * SQ n i) ≤ X (pg col p) n + sumN m (SP n)) ∧
    (sumN k fun p => sumN m fun i => Y (pg col p) n i + 2 * SQ n i) = sumN m (fun i => t2 n (lev n i) + k * (2 * SQ n i)) ∧
    (sumN k fun p => X (pg col p) n + sumN m (SP n)) = T col n + k * sumN m (SP n) := by
  refine ⟨fun p _ => ?_, ?_, ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    exact one_page (pg_le col p) n q (by omega)
  · rw [sumN_comm]
    exact sumN_congr fun i _ => by rw [sumN_add, sumN_const, Y_pages col hcol]
  · rw [sumN_add, sumN_const, ← T_pages col hcol]
include hk
/-- the value of the bound -/
theorem bound_value (hs : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1) :
    24 * sumN m (fun i => t2 n (lev n i) + k * (2 * SQ n i)) = Z24 k n + 24 * (k * sumN m (SP n)) := by
  have hb : ∀ a b, rotd (blk k n) n 0 a b < k := fun a b => blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ (by omega))
  obtain ⟨_, h2, h3⟩ := sum_pages hm hn _ hb
  have h4 : (sumN k fun p => sumN m fun i => Y (pg (rotd (blk k n) n 0) p) n i + 2 * SQ n i) = sumN k fun p => X (pg (rotd (blk k n) n 0) p) n + sumN m (SP n) := by
    refine sumN_congr fun p hp => ?_
    rw [rotd_page k n hk (by omega) hp]
    exact cls_sharp hm hn (hs p hp) _
  have h5 := rotd_crossings k n hk (by omega) 0
  omega
/-- A drawing has `Z_k(n)` crossings if and only if every page satisfies the one-page inequality with equality. -/
theorem optimal_iff (hs : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1) (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) :
    24 * T col n = Z24 k n ↔ ∀ p, p < k → sumN m (fun i => Y (pg col p) n i + 2 * SQ n i) = X (pg col p) n + sumN m (SP n) := by
  obtain ⟨h1, h2, h3⟩ := sum_pages hm hn col hcol
  have h4 := bound_value hm hn hk hs
  constructor
  · intro h
    exact eq_of_sum_eq k h1 (by omega)
  · intro h
    have := sumN_congr h
    omega
end

/-! ## `k` divides `n` -/
theorem size_dvd {k m : Nat} (hk : 0 < k) (p : Nat) : size k (k * (m + 1)) p = m + 1 := by
  unfold size
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hk]; rfl
/-- In a drawing of `K_n` with `Z_k(n)` crossings and `n = k (m + 1)`, every page also has equality on level `m`. -/
theorem pages_tight {k m : Nat} (hk : 2 ≤ k) (hm : 1 ≤ m) (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) (h : 24 * T col (k * (m + 1)) = Z24 k (k * (m + 1))) :
    ∀ p, p < k → Tight (pg col p) (k * (m + 1)) m := by
  have hn : 2 * m + 2 ≤ k * (m + 1) := by
    have : 2 * (m + 1) ≤ k * (m + 1) := Nat.mul_le_mul_right _ hk
    omega
  have h1 := (optimal_iff (k := k) (n := k * (m + 1)) hm (by omega) (by omega) (fun p _ => Or.inr (size_dvd (by omega) p)) col hcol).1 h
  have h2 : ∀ p, p < k → Y (pg col p) (k * (m + 1)) m + 2 * SQ (k * (m + 1)) m ≤ SP (k * (m + 1)) m := by
    intro p hp
    have h3 := h1 p hp
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h4 := (levels_eq (pg_le col p) (n := k * (q + 1 + 1)) (q := q) (by omega) h3).2
    have h5 := levels_low (pg_le col p) (n := k * (q + 1 + 1)) (i := q + 1) (by omega)
    omega
  have h3 : (sumN k fun p => Y (pg col p) (k * (m + 1)) m + 2 * SQ (k * (m + 1)) m) = sumN k fun _ => SP (k * (m + 1)) m := by
    rw [sumN_add, sumN_const, sumN_const, Y_pages col hcol]
    have h4 := level_weight (k * (m + 1)) m hn
    refine Nat.eq_of_mul_eq_mul_left (show 0 < m + 1 by omega) ?_
    rw [Nat.mul_add, ← Nat.mul_assoc (m + 1) k, ← Nat.mul_assoc (m + 1) k, Nat.mul_comm (m + 1) k]
    exact h4
  intro p hp
  exact ⟨h1 p hp, eq_of_sum_eq k h2 h3 p hp⟩
end KPageCrossing
