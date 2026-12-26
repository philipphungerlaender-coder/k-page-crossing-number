import KPageCrossing.Move
/-! Sorted drawings: the diagonals `a, b` with `a + 2 ≤ b` and `b + 2 ≤ a + n` have numbers that do not decrease if `a` or `b` increases, and two diagonals lie on the same page if and only if their numbers are congruent modulo `k`. -/
namespace KPageCrossing

theorem cancel_mod {x y s k : Nat} (h : (x + s) % k = (y + s) % k) : x % k = y % k := by
  have key : ∀ {x y : Nat}, y ≤ x → (x + s) % k = (y + s) % k → x % k = y % k := by
    intro x y h1 h2
    have h3 := Nat.sub_mod_eq_zero_of_mod_eq h2
    rw [show x + s - (y + s) = x - y by omega] at h3
    rw [show x = y + (x - y) by omega, Nat.add_mod, h3, Nat.add_zero, Nat.mod_mod]
  rcases Nat.le_total x y with h1 | h1
  · exact (key h1 h.symm).symm
  · exact key h1 h

structure Sorted (c P : Nat → Nat → Nat) (n k : Nat) : Prop where
  flip : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + k
  right : ∀ a b, a + 2 ≤ b → b + 3 ≤ a + n → P a b ≤ P a (b + 1)
  up : ∀ a b, a + 3 ≤ b → b + 2 ≤ a + n → P a b ≤ P (a + 1) b
  same : ∀ a b x y, a + 2 ≤ b → b + 2 ≤ a + n → x + 2 ≤ y → y + 2 ≤ x + n → (c a b = c x y ↔ P a b % k = P x y % k)

/-- The numbers of two crossing diagonals `a, b` and `a', b'` differ by at most one if their classes `a + b` and `a' + b'` differ by at most `m`, and by at least one if their classes differ by more than `m`. -/
def Width (P : Nat → Nat → Nat) (n m : Nat) : Prop :=
  ∀ a a' b b', a < a' → a' < b → b < b' → b' < a + n → (a' - a + (b' - b) ≤ m → P a' b' ≤ P a b + 1) ∧ (m < a' - a + (b' - b) → P a b + 1 ≤ P a' b')

theorem Sorted.mono {c P : Nat → Nat → Nat} {n k : Nat} (S : Sorted c P n k) (hn : 5 ≤ n) : ∀ (l : Nat) {a b a' b' : Nat}, l = a' - a + (b' - b) → a ≤ a' → b ≤ b' → a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → P a b ≤ P a' b'
  | 0, a, b, a', b', h, h1, h2, _, _, _, _ => by
    rw [show a' = a by omega, show b' = b by omega]; exact Nat.le_refl _
  | l + 1, a, b, a', b', h, h1, h2, h3, h4, h5, h6 => by
    by_cases h7 : a < a' ∧ a + 3 ≤ b
    · exact Nat.le_trans (S.up a b h7.2 h4) (S.mono hn l (by omega) (by omega) h2 (by omega) (by omega) h5 h6)
    · exact Nat.le_trans (S.right a b h3 (by omega)) (S.mono hn l (by omega) h1 (by omega) (by omega) (by omega) h5 h6)
theorem Sorted.le {c P : Nat → Nat → Nat} {n k : Nat} (S : Sorted c P n k) (hn : 5 ≤ n) {a b a' b' : Nat} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : a + 2 ≤ b) (h4 : b + 2 ≤ a + n) (h5 : a' + 2 ≤ b') (h6 : b' + 2 ≤ a' + n) : P a b ≤ P a' b' :=
  S.mono hn _ rfl h1 h2 h3 h4 h5 h6

namespace Colouring
variable {c : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k)
  (tidy : ∀ a, c (a + 1) (a + 3) = c a (a + 3) ∨ c (a + 1) (a + 3) = c (a + 1) (a + 4))
include D hm hn tidy

theorem local_two : Local c n 2 where
  C := D.C
  size := by omega
  up a b h1 h2 := by
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3]; exact tidy a
    · have h4 := (D.page _ (D.lt (a + 1) b)).next_edge hm (u := a) (w := b) (by omega) h2 ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).2 rfl)
      rcases h4 with h4 | h4
      · exact Or.inl ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).1 h4).symm
      · right
        rcases Nat.eq_or_lt_of_le h2 with h5 | h5
        · -- the longest diagonals
          have h6 := (D.page _ (D.lt (a + 1) b)).H
          exact ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).1 h4).symm
        · exact ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).1 h4).symm
/-- the two ways of counting -/
theorem lift_two {a : Nat} : ∀ {b : Nat}, a + 3 ≤ b → b + 3 ≤ a + n → lift c 2 a b = lift c 3 a b + lift c 2 0 3 := by
  have Q := D.local_two hm hn tidy
  have Q' := D.isLocal hm (by omega)
  have base : ∀ a, lift c 2 a (a + 3) = lift c 3 a (a + 3) + lift c 2 0 3 := by
    intro a
    induction a with
    | zero => have : lift c 3 0 (0 + 3) = 0 := by simp [lift, sumN]
              rw [this, Nat.zero_add, Nat.zero_add]
    | succ a ih =>
      have h1 := Q.lift_level (a := a) (b := a + 3) (by omega) (by omega)
      have h2 := Q'.lift_level (a := a) (b := a + 3) (by omega) (by omega)
      rw [show a + 1 + 3 = a + 3 + 1 by omega]; omega
  intro b h1
  induction b, h1 using le_induction with
  | base => intro _; exact base a
  | succ b h1 ih =>
    intro h2
    have h3 := ih (by omega)
    have h4 := Local.lift_right (c := c) (e := 2) (a := a) (b := b) (by omega)
    have h5 := Local.lift_right (c := c) (e := 3) (a := a) (b := b) (by omega)
    omega
include hk
theorem strips_two : lift c 2 2 n = k := by
  have Q := D.local_two hm hn tidy
  have Q' := D.isLocal hm (by omega)
  have h1 := Q.lift_flip (a := 0) (b := 3) (by omega) (by omega)
  have h2 := Q'.lift_flip (a := 0) (b := 3) (by omega) (by omega)
  have h3 := D.lift_two hm hn tidy (a := 3) (b := 0 + n) (by omega) (by omega)
  have h4 := D.lift_two hm hn tidy (a := 0) (b := 3) (by omega) (by omega)
  have h5 := D.strips_eq hm hn hk
  omega
/-- a long diagonal on the same page -/
theorem to_long {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : ∃ x y, x + 3 ≤ y ∧ y + 3 ≤ x + n ∧ c x y = c a b ∧ lift c 2 x y % k = lift c 2 a b % k := by
  have Q := D.local_two hm hn tidy
  have hK := D.strips_two hm hn hk tidy
  have base : ∀ r, ∃ x y, x + 3 ≤ y ∧ y + 3 ≤ x + n ∧ c x y = c (r + 1) (r + 3) ∧ lift c 2 x y % k = lift c 2 (r + 1) (r + 3) % k := by
    intro r
    rcases tidy r with h3 | h3
    · have h4 := Q.lift_up (a := r) (b := r + 3) (by omega) (by omega)
      rw [chg_eq h3.symm] at h4
      exact ⟨r, r + 3, by omega, by omega, h3.symm, (congrArg (· % k) h4).symm⟩
    · have h4 := Local.lift_right (c := c) (e := 2) (a := r + 1) (b := r + 3) (by omega)
      rw [chg_eq h3] at h4
      exact ⟨r + 1, r + 4, by omega, by omega, h3.symm, congrArg (· % k) h4⟩
  have short : ∀ a, ∃ x y, x + 3 ≤ y ∧ y + 3 ≤ x + n ∧ c x y = c a (a + 2) ∧ lift c 2 x y % k = lift c 2 a (a + 2) % k := by
    intro a
    obtain ⟨x, y, x1, x2, x3, x4⟩ := base (a + n - 1)
    refine ⟨x, y, x1, x2, ?_, ?_⟩
    · rw [x3, show a + n - 1 + 1 = a + n by omega, show a + n - 1 + 3 = a + 2 + n by omega, Q.C.per, Q.C.per']
    · rw [x4, show a + n - 1 + 1 = a + n by omega, show a + n - 1 + 3 = a + 2 + n by omega, Q.lift_period (by omega) (by omega), hK, Nat.add_mul_mod_self_right]
  rcases (by omega : b = a + 2 ∨ b + 2 = a + n ∨ (a + 3 ≤ b ∧ b + 3 ≤ a + n)) with h3 | h3 | h3
  · rw [h3]; exact short a
  · obtain ⟨x, y, x1, x2, x3, x4⟩ := short b
    have h4 := Q.lift_flip h1 h2
    rw [h3] at x3 x4
    refine ⟨x, y, x1, x2, x3.trans (Q.C.flip _ _), ?_⟩
    rw [x4, h4, hK, Nat.add_mod_right]
  · exact ⟨a, b, h3.1, h3.2, rfl, rfl⟩
/-- the counting function is a numbering of the diagonals -/
theorem sorted_two : Sorted c (lift c 2) n k where
  flip a b h1 h2 := by rw [(D.local_two hm hn tidy).lift_flip h1 h2, D.strips_two hm hn hk tidy]
  right a b h1 h2 := Local.mono_right h1 (Nat.le_succ b)
  up a b h1 h2 := (D.local_two hm hn tidy).mono_up (Nat.le_succ a) (by omega) h2
  same a b x y h1 h2 h3 h4 := by
    obtain ⟨a', b', u1, u2, u3, u4⟩ := D.to_long hm hn hk tidy h1 h2
    obtain ⟨x', y', v1, v2, v3, v4⟩ := D.to_long hm hn hk tidy h3 h4
    rw [← u3, ← v3, ← u4, ← v4, D.lift_two hm hn tidy u1 u2, D.lift_two hm hn tidy v1 v2, D.same_page hm hn hk u1 u2 v1 v2]
    constructor
    · intro h5; rw [Nat.add_mod, h5, ← Nat.add_mod]
    · exact cancel_mod
end Colouring
end KPageCrossing
