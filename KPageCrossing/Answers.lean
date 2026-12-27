import KPageCrossing.Window
/-! Which diagonals of the divided classes lie behind the boundary? -/
namespace KPageCrossing

/-- a sum around the circle -/
theorem sumN_steps {d : Nat → Nat} (h : ∀ t, d t ≤ d (t + 1)) : ∀ K, sumN K (fun t => d (t + 1) - d t) + d 0 = d K
  | 0 => by simp [sumN]
  | K + 1 => by have := sumN_steps h K; have := h K; simp only [sumN]; omega

section
variable (P : Nat → Nat → Nat) (m α β i₀ : Nat) (d : Nat → Nat)
/-- the class that can be divided by the boundary before the number `i₀ + t` -/
def dcl (t : Nat) : Nat := d (t + 1) - (m + 1)
/-- does the diagonal of the length `l` of this class lie behind the boundary? -/
def ans (t l : Nat) : Bool := decide (α ≤ l ∧ l ≤ β ∧ (dcl m d t + l) % 2 = 0) && decide (i₀ + t ≤ cel P (dcl m d t) l)
theorem ans_true {t l : Nat} : ans P m α β i₀ d t l = true ↔ α ≤ l ∧ l ≤ β ∧ (dcl m d t + l) % 2 = 0 ∧ i₀ + t ≤ cel P (dcl m d t) l := by
  unfold ans
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, and_assoc, and_assoc]
theorem ans_false {t l : Nat} (h1 : α ≤ l) (h2 : l ≤ β) (h3 : (dcl m d t + l) % 2 = 0) (h : ans P m α β i₀ d t l = false) : cel P (dcl m d t) l < i₀ + t := by
  refine Nat.not_le.1 fun h4 => ?_
  rw [(ans_true P m α β i₀ d).2 ⟨h1, h2, h3, h4⟩] at h
  exact absurd h (by decide)
/-- a place where the answer changes -/
theorem ans_ne {t l : Nat} (h1 : α ≤ l) (h2 : l + 2 ≤ β) (h : ans P m α β i₀ d t l ≠ ans P m α β i₀ d t (l + 2)) :
    ∃ u₁ u₂, l ≤ u₁ ∧ u₁ ≤ l + 2 ∧ l ≤ u₂ ∧ u₂ ≤ l + 2 ∧ (dcl m d t + u₁) % 2 = 0 ∧ (dcl m d t + u₂) % 2 = 0 ∧ cel P (dcl m d t) u₁ < i₀ + t ∧ i₀ + t ≤ cel P (dcl m d t) u₂ := by
  cases a1 : ans P m α β i₀ d t l <;> cases a2 : ans P m α β i₀ d t (l + 2)
  · exact absurd (a1.trans a2.symm) h
  · obtain ⟨b1, b2, b3, b4⟩ := (ans_true P m α β i₀ d).1 a2
    exact ⟨l, l + 2, Nat.le_refl _, by omega, by omega, Nat.le_refl _, by omega, b3, ans_false P m α β i₀ d h1 (by omega) (by omega) a1, b4⟩
  · obtain ⟨b1, b2, b3, b4⟩ := (ans_true P m α β i₀ d).1 a1
    exact ⟨l + 2, l, by omega, Nat.le_refl _, Nat.le_refl _, by omega, by omega, b3, ans_false P m α β i₀ d (by omega) h2 (by omega) a2, b4⟩
  · exact absurd (a1.trans a2.symm) h
/-- the answer for the first diagonal of the class -/
def fst1 (t : Nat) : Bool := ans P m α β i₀ d t α || ans P m α β i₀ d t (α + 1)
/-- the steps of the size `m + b` between the first `2 k + 1` boundaries -/
def pick (k b : Nat) : List Nat := (List.range (2 * k)).filter fun t => decide (d (t + 1) = d t + m + b)
end
theorem mem_pick {m k b t : Nat} {d : Nat → Nat} : t ∈ pick m d k b ↔ t < 2 * k ∧ d (t + 1) = d t + m + b := by simp [pick]

namespace Numb
variable {P : Nat → Nat → Nat} {n k m α β γ i₀ : Nat} (Q : Numb P n k m) (w : Win n m α β γ) {d : Nat → Nat} (hd : ∀ t, Cut P n γ (i₀ + t) (d t))
include Q w hd
theorem dcl_spec (t : Nat) : dcl m d t + (m + 1) = d (t + 1) ∧ n ≤ dcl m d t ∧ d t ≤ dcl m d t + 1 := by
  have h1 := Q.cut_gap w (hd t) (hd (t + 1))
  have h2 := (hd t).pos
  unfold dcl; omega
theorem dcl_next (t : Nat) : dcl m d (t + 1) = dcl m d t + m ∨ dcl m d (t + 1) = dcl m d t + (m + 1) := by
  have h1 := Q.cut_gap w (hd (t + 1)) (hd (t + 1 + 1))
  have h2 := Q.dcl_spec w hd t
  have h3 := Q.dcl_spec w hd (t + 1)
  omega
/-- the answers for two consecutive boundaries -/
theorem ans_duo (t : Nat) : Duo m α β (ans P m α β i₀ d t, ans P m α β i₀ d (t + 1)) := by
  have par : ∀ t, ∃ e, e < 2 ∧ ∀ l, ans P m α β i₀ d t l = true → (e + l) % 2 = 0 := fun t =>
    ⟨dcl m d t % 2, Nat.mod_lt _ (by decide), fun l h => by have := ((ans_true P m α β i₀ d).1 h).2.2.1; omega⟩
  refine ⟨fun l h => ⟨((ans_true P m α β i₀ d).1 h).1, ((ans_true P m α β i₀ d).1 h).2.1⟩, fun l h => ⟨((ans_true P m α β i₀ d).1 h).1, ((ans_true P m α β i₀ d).1 h).2.1⟩, par t, par (t + 1), fun l l' h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨u₁, u₂, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ans_ne P m α β i₀ d h1 h2 h5
  obtain ⟨v₁, v₂, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ans_ne P m α β i₀ d h3 h4 h6
  refine Classical.byContradiction fun h7 => ?_
  have s := (Q.dcl_spec w hd t).2.1
  have s' := Q.dcl_next w hd t
  clear par h5 h6
  exact Q.free_two w s s' (by omega) (by omega) (by omega) (by omega) a5 a6 (by omega) (by omega) (by omega) (by omega) b5 b6 a7 a8 b7 b8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
/-- both answers occur only between a step of the size `m` and a step of the size `m + 1` -/
theorem ans_gap {t u₁ u₂ : Nat} (a1 : α ≤ u₁) (a2 : u₁ ≤ β) (a3 : (dcl m d (t + 1) + u₁) % 2 = 0) (h1 : ans P m α β i₀ d (t + 1) u₁ = false) (h2 : ans P m α β i₀ d (t + 1) u₂ = true) : d (t + 2) = d t + 2 * m + 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := (ans_true P m α β i₀ d).1 h2
  have c1 := Q.cut_gap w (hd t) (hd (t + 1))
  have c2 := Q.cut_gap w (hd (t + 1)) (hd (t + 1 + 1))
  have c3 := Q.dcl_spec w hd (t + 1)
  show d (t + 1 + 1) = _
  exact Q.free_gap w (hd t) c3.1 a1 a2 b1 b2 a3 b3 (ans_false P m α β i₀ d a1 a2 a3 h1) b4 (by omega) (by omega)
theorem cut_period (t : Nat) : d (t + 2 * k) = d t + 2 * n := by
  have h1 := Q.cut_turn (β := γ) (by have := w.ref; have := w.hm; omega) (by have := w.half'; omega) w.hn (hd t)
  have h2 := hd (t + 2 * k)
  rw [← Nat.add_assoc] at h2
  exact h2.unique h1
theorem ans_period (t l : Nat) : ans P m α β i₀ d (t + 2 * k) l = ans P m α β i₀ d t l := by
  have h1 : dcl m d (t + 2 * k) = dcl m d t + 2 * n := by
    have := Q.cut_period w hd (t + 1)
    have := Q.dcl_spec w hd t
    unfold dcl at *
    rw [show t + 2 * k + 1 = t + 1 + 2 * k by omega]
    omega
  have h2 := (Q.dcl_spec w hd t).2.1
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := w
  unfold ans
  rw [h1]
  by_cases h6 : α ≤ l ∧ l ≤ β ∧ (dcl m d t + l) % 2 = 0
  · rw [Q.cel_turn (by omega) (by omega) (by omega) h6.2.2]
    congr 1
    · exact decide_eq_decide.2 (by omega)
    · exact decide_eq_decide.2 (by omega)
  · rw [decide_eq_false h6, decide_eq_false (by omega), Bool.false_and, Bool.false_and]
/-- the number of steps of the size `m + 1`; here `n = k m + s` -/
theorem length_pick {s : Nat} (hs : n = k * m + s) (hsk : s ≤ k) : (pick m d k 1).length = 2 * s ∧ (pick m d k 0).length = 2 * (k - s) := by
  have gap := fun t => Q.cut_gap w (hd t) (hd (t + 1))
  have p2 := Q.cut_period w hd 0
  rw [Nat.zero_add] at p2
  have e0 : ∀ (b K : Nat), ((List.range K).filter fun t => decide (d (t + 1) = d t + m + b)).length = sumN K fun t => if d (t + 1) = d t + m + b then 1 else 0 := by
    intro b K
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      show _ = sumN K _ + _
      congr 1
      show _ = if d (K + 1) = d K + m + b then 1 else 0
      by_cases h : d (K + 1) = d K + m + b
      · rw [ite_eq_left h, List.filter_cons_of_pos (by simpa using h)]; rfl
      · rw [ite_eq_right h, List.filter_cons_of_neg (by simpa using h)]; rfl
  have e1 : (sumN (2 * k) fun t => if d (t + 1) = d t + m + 1 then 1 else 0) + 2 * k * m = 2 * n := by
    rw [← sumN_const (2 * k) m, ← sumN_add, sumN_congr (G := fun t => d (t + 1) - d t) fun t _ => by have := gap t; show (if d (t + 1) = d t + m + 1 then 1 else 0) + m = _; split <;> omega]
    have := sumN_steps (d := d) (fun t => by have := gap t; omega) (2 * k)
    omega
  have e2 : (sumN (2 * k) fun t => if d (t + 1) = d t + m + 1 then 1 else 0) + (sumN (2 * k) fun t => if d (t + 1) = d t + m + 0 then 1 else 0) = 2 * k := by
    rw [← sumN_add, sumN_congr (G := fun _ => 1) fun t _ => by have := gap t; show (if d (t + 1) = d t + m + 1 then 1 else 0) + (if d (t + 1) = d t + m + 0 then 1 else 0) = 1; split <;> split <;> omega, sumN_const, Nat.mul_one]
  rw [Nat.mul_assoc] at e1
  unfold pick
  rw [e0, e0]
  omega
end Numb
end KPageCrossing
