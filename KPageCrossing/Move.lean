import KPageCrossing.Short
/-! Moving a diagonal that cuts off only one vertex to another page. -/
namespace KPageCrossing

theorem nb_shift (f : Nat → Nat → Nat) (a p q s : Nat) : nb (fun x y => f (x + s) (y + s)) a p q = nb f (a + s) (p + s) (q + s) := by
  unfold nb cnt
  rw [show q + s - (p + s) = q - p by omega]
  exact sumN_congr fun t _ => by show f (a + s) (p + t + s) = _; rw [Nat.add_right_comm]

namespace Colouring
variable {c c₁ : Nat → Nat → Nat} {h h₁ : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m)
include D
/-- If the vertex `s + 1` has `m - 1` neighbours on both pages, then the diagonal `s, s + 2` can be moved from one page to the other. -/
theorem move (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (hn' : 5 ≤ n) (C₁ : Circle c₁ n) (lt₁ : ∀ a b, c₁ a b < k) (H₁ : ∀ p, p < k → Cyc (h₁ p) n) (one₁ : ∀ p a b, p < k → a + 2 ≤ b → b + 2 ≤ a + n → (h₁ p a b = 1 ↔ c₁ a b = p)) {s : Nat}
    (hc : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → ¬ (a = 0 ∧ b = 2) → c₁ (a + s) (b + s) = c (a + s) (b + s)) (hne : c₁ s (s + 2) ≠ c s (s + 2))
    (h1 : nb (h (c s (s + 2))) (s + 1) (s + 3) (s + n) + 1 = m) (h2 : nb (h (c₁ s (s + 2))) (s + 1) (s + 3) (s + n) + 1 = m) : Colouring c₁ h₁ n k m := by
  refine ⟨C₁, lt₁, fun p hp => ?_, one₁⟩
  have P := D.page p hp
  have H := P.H
  -- the two drawings agree on all other edges
  have same : ∀ a b, a < b → b < n → ¬ (a = 0 ∧ b = 2) → h₁ p (a + s) (b + s) = h p (a + s) (b + s) := by
    intro a b u1 u2 u3
    rcases (by omega : b = a + 1 ∨ b + 1 = a + n ∨ (a + 2 ≤ b ∧ b + 2 ≤ a + n)) with u4 | u4 | ⟨u4, u5⟩
    · rw [u4, show a + 1 + s = a + s + 1 by omega, H.next, (H₁ p hp).next]
    · rw [H.prev (by omega), (H₁ p hp).prev (by omega)]
    · have a1 := one₁ p (a + s) (b + s) hp (by omega) (by omega)
      have a2 := D.one p (a + s) (b + s) hp (by omega) (by omega)
      rw [hc a b u4 u5 u2 u3] at a1
      have a3 := H.le (a + s) (b + s)
      have a4 := (H₁ p hp).le (a + s) (b + s)
      by_cases u6 : c (a + s) (b + s) = p
      · rw [a1.2 u6, a2.2 u6]
      · have := fun e => u6 (a1.1 e)
        have := fun e => u6 (a2.1 e)
        omega
  have deg : ∀ p', p' = p → nb (h p') (s + 1) (s + 3) (s + n) + 1 = m → nb (fun x y => h₁ p (x + s) (y + s)) 1 3 n + 1 = m ∧ nb (fun x y => h p (x + s) (y + s)) 1 3 n + 1 = m := by
    rintro p' rfl u1
    have u2 : nb (fun x y => h p' (x + s) (y + s)) 1 3 n = nb (h p') (s + 1) (s + 3) (s + n) := by rw [nb_shift, Nat.add_comm 1, Nat.add_comm 3, Nat.add_comm n]
    have u3 : nb (fun x y => h₁ p' (x + s) (y + s)) 1 3 n = nb (fun x y => h p' (x + s) (y + s)) 1 3 n :=
      Nat.le_antisymm (nb_mono fun t u4 u5 => Nat.le_of_eq (same 1 t (by omega) u5 (by omega))) (nb_mono fun t u4 u5 => Nat.le_of_eq (same 1 t (by omega) u5 (by omega)).symm)
    omega
  refine (page_iff (H₁ p hp) hm hn).2 ?_
  have S := (page_iff H hm hn).1 P
  rw [← sharp_shift H s] at S
  rw [← sharp_shift (H₁ p hp) s]
  have v1 := D.one p s (s + 2) hp (by omega) (by omega)
  have v2 := one₁ p s (s + 2) hp (by omega) (by omega)
  have v3 := H.le s (s + 2)
  have v4 := (H₁ p hp).le s (s + 2)
  have e0 : ∀ f : Nat → Nat → Nat, f (0 + s) (2 + s) = f s (s + 2) := fun f => by rw [Nat.zero_add, Nat.add_comm 2]
  by_cases h3 : c s (s + 2) = p
  · -- the page that loses the diagonal
    refine (flip_sharp (by omega) (fun a b u1 u2 => ?_) (deg _ h3 h1).1).2 S
    by_cases u3 : a = 0 ∧ b = 2
    · rw [u3.1, u3.2, show tip 0 2 = 1 from ite_eq_left ⟨rfl, rfl⟩]
      show h p (0 + s) (2 + s) = h₁ p (0 + s) (2 + s) + 1
      rw [e0 (h p), e0 (h₁ p), v1.2 h3]
      have := fun e => hne ((v2.1 e).trans h3.symm)
      omega
    · rw [tip_zero u3]; exact (same a b u1 u2 u3).symm
  · by_cases h4 : c₁ s (s + 2) = p
    · -- the page that gets the diagonal
      refine (flip_sharp (by omega) (fun a b u1 u2 => ?_) (deg _ h4 h2).2).1 S
      by_cases u3 : a = 0 ∧ b = 2
      · rw [u3.1, u3.2, show tip 0 2 = 1 from ite_eq_left ⟨rfl, rfl⟩]
        show h₁ p (0 + s) (2 + s) = h p (0 + s) (2 + s) + 1
        rw [e0 (h₁ p), e0 (h p), v2.2 h4]
        have := fun e => h3 (v1.1 e)
        omega
      · rw [tip_zero u3]; exact same a b u1 u2 u3
    · refine Sharp.congr (fun a b u1 u2 => ?_) S
      by_cases u3 : a = 0 ∧ b = 2
      · rw [u3.1, u3.2]
        show h p (0 + s) (2 + s) = h₁ p (0 + s) (2 + s)
        rw [e0 (h p), e0 (h₁ p)]
        have := fun e => h3 (v1.1 e)
        have := fun e => h4 (v2.1 e)
        omega
      · exact (same a b u1 u2 u3).symm
end Colouring
end KPageCrossing
