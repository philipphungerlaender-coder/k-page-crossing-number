import KPageCrossing.Weights
/-! Rotating a drawing on the circle changes neither the number of crossings nor the weights.
A page is now a symmetric function `h` with period `n` in both arguments, and the vertices `a` and `a + n` are the same. -/
namespace KPageCrossing

/-! ## The first element of a sum -/
theorem t2_first (F : Nat → Nat → Nat) : ∀ n, t2 (n + 1) F = t2 n (fun a b => F (a + 1) (b + 1)) + sumN n fun b => F 0 (b + 1)
  | 0 => by simp [t2, sumN]
  | n + 1 => by
    rw [t2_succ, t2_first F n, t2_succ, sumN_first fun a => F a (n + 1)]
    simp only [sumN]; omega
theorem t3_first (F : Nat → Nat → Nat → Nat) : ∀ n, t3 (n + 1) F = t3 n (fun a b c => F (a + 1) (b + 1) (c + 1)) + t2 n fun b c => F 0 (b + 1) (c + 1)
  | 0 => by simp [t3, t2, sumN]
  | n + 1 => by
    rw [t3_succ, t3_first F n, t3_succ, t2_first fun a b => F a b (n + 1), t2_succ]
    omega
theorem t4_first (F : Nat → Nat → Nat → Nat → Nat) : ∀ n, t4 (n + 1) F = t4 n (fun a b c d => F (a + 1) (b + 1) (c + 1) (d + 1)) + t3 n fun b c d => F 0 (b + 1) (c + 1) (d + 1)
  | 0 => by simp [t4, t3, sumN]
  | n + 1 => by
    rw [t4_succ, t4_first F n, t4_succ, t3_first fun a b c => F a b c (n + 1), t3_succ]
    omega

/-- a page on the circle: `h a b = 1` if the vertices `a` and `b` are joined by a diagonal on this page, and `0` otherwise -/
structure Cyc (h : Nat → Nat → Nat) (n : Nat) : Prop where
  le : ∀ a b, h a b ≤ 1
  symm : ∀ a b, h a b = h b a
  per : ∀ a b, h (a + n) b = h a b
  next : ∀ a, h a (a + 1) = 0

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n)
include H
theorem Cyc.per' (a b : Nat) : h a (b + n) = h a b := by rw [H.symm, H.per, H.symm]
theorem X_shift_one : X (fun a b => h (a + 1) (b + 1)) n = X h n := by
  cases n with
  | zero => rfl
  | succ n =>
    refine Eq.trans ?_ (t4_first (fun a b c d => h a c * h b d) n).symm
    refine Eq.trans (t4_succ n fun a b c d => h (a + 1) (c + 1) * h (b + 1) (d + 1)) ?_
    congr 1
    refine t3_congr fun a b c _ _ _ => ?_
    have e := H.per' (b + 1) 0
    rw [Nat.zero_add] at e
    rw [e, H.symm (b + 1) 0, Nat.mul_comm]
theorem Y_shift_one (i : Nat) : Y (fun a b => h (a + 1) (b + 1)) n i = Y h n i := by
  cases n with
  | zero => rfl
  | succ n =>
    refine Eq.trans ?_ (t2_first (fun a b => h a b * lev (n + 1) i a b) n).symm
    refine Eq.trans (t2_succ n fun a b => h (a + 1) (b + 1) * lev (n + 1) i a b) ?_
    congr 1
    · refine t2_congr fun a b hab hb => ?_
      rw [show lev (n + 1) i (a + 1) (b + 1) = lev (n + 1) i a b by unfold lev out; omega]
    · refine sumN_congr fun b hb => ?_
      have e := H.per' (b + 1) 0
      rw [Nat.zero_add] at e
      rw [e, H.symm (b + 1) 0, show lev (n + 1) i 0 (b + 1) = lev (n + 1) i b n by unfold lev out; omega]
theorem Cyc.shift (s : Nat) : Cyc (fun a b => h (a + s) (b + s)) n where
  le a b := H.le _ _
  symm a b := H.symm _ _
  per a b := by show h (a + n + s) (b + s) = _; rw [Nat.add_right_comm]; exact H.per _ _
  next a := by show h (a + s) (a + 1 + s) = 0; rw [Nat.add_right_comm]; exact H.next _
theorem X_shift (s : Nat) : X (fun a b => h (a + s) (b + s)) n = X h n := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih, ← X_shift_one (H.shift s)]
    unfold X
    refine t4_congr fun a b c d _ _ _ _ => ?_
    simp only [Nat.add_right_comm _ s 1, ← Nat.add_assoc]
theorem Y_shift (i s : Nat) : Y (fun a b => h (a + s) (b + s)) n i = Y h n i := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih, ← Y_shift_one (H.shift s)]
    unfold Y
    refine t2_congr fun a b _ _ => ?_
    simp only [Nat.add_right_comm _ s 1, ← Nat.add_assoc]
end
end KPageCrossing
