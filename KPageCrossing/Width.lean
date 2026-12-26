import KPageCrossing.Sorted
/-! In a sorted drawing with the least possible number of crossings, the numbers of two crossing diagonals are determined up to one by the distance of their classes. -/
namespace KPageCrossing

/-- an injective map from the numbers below `k` to themselves is surjective -/
theorem surj_of_inj : ∀ {k : Nat} (f : Nat → Nat), (∀ i, i < k → f i < k) → (∀ i j, i < k → j < k → f i = f j → i = j) → ∀ r, r < k → ∃ i, i < k ∧ f i = r
  | 0, _, _, _, r, hr => by omega
  | k + 1, f, h1, h2, r, hr => by
    by_cases h3 : f k = r
    · exact ⟨k, by omega, h3⟩
    have h4 := h1 k (by omega)
    have h5 : ∀ i, i < k → f i ≠ f k := fun i hi e => by have := h2 i k (by omega) (by omega) e; omega
    obtain ⟨i, i1, i2⟩ := surj_of_inj (k := k) (fun i => if f i = k then f k else f i) (fun i hi => by
        show (if f i = k then f k else f i) < k
        have a1 := h1 i (by omega)
        have a2 := h5 i hi
        split <;> omega) (fun i j hi hj e => by
        have e : (if f i = k then f k else f i) = (if f j = k then f k else f j) := e
        have a1 := h5 i hi
        have a2 := h5 j hj
        have a3 := h2 i j (by omega) (by omega)
        split at e <;> split at e <;> omega) (if r = k then f k else r) (by split <;> omega)
    have i2 : (if f i = k then f k else f i) = if r = k then f k else r := i2
    have a1 := h5 i i1
    refine ⟨i, by omega, ?_⟩
    split at i2 <;> split at i2 <;> omega

namespace Colouring
variable {c P : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m)
include D
/-- every page contains a diagonal -/
theorem exists_diagonal (hm : 2 ≤ m) (hn : 2 * m + 1 ≤ n) {p : Nat} (hp : p < k) : ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ c a b = p := by
  refine Classical.byContradiction fun h0 => ?_
  have h1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h p a b = 0 := fun a b h1 h2 => D.zero hp h1 h2 fun h3 => h0 ⟨a, b, h1, h2, h3⟩
  have h2 := (D.page p hp).pole_ge (v := 0) (by omega) (by omega) (h1 0 2 (by omega) (by omega))
  have h3 : nb (h p) (0 + 1) (0 + 3) (0 + n) = 0 := nb_zero fun t _ _ => h1 _ _ (by omega) (by omega)
  omega

variable (hm : 2 ≤ m) (hn : 2 * m + 1 ≤ n) (S : Sorted c P n k)
include hm hn S
/-- all numbers appear, up to multiples of `k` -/
theorem exists_number {r : Nat} (hr : r < k) : ∃ x y, x + 2 ≤ y ∧ y + 2 ≤ x + n ∧ P x y % k = r := by
  have h1 : ∀ p, ∃ i, p < k → i < k ∧ ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ c a b = p ∧ P a b % k = i := fun p => by
    rcases Nat.lt_or_ge p k with hp | hp
    · obtain ⟨a, b, a1, a2, a3⟩ := D.exists_diagonal hm hn hp
      exact ⟨P a b % k, fun _ => ⟨Nat.mod_lt _ (by omega), a, b, a1, a2, a3, rfl⟩⟩
    · exact ⟨0, fun h => by omega⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h1
  obtain ⟨p, p1, p2⟩ := surj_of_inj f (fun p hp => (hf p hp).1) (fun p q hp hq e => by
    obtain ⟨_, a, b, a1, a2, a3, a4⟩ := hf p hp
    obtain ⟨_, x, y, x1, x2, x3, x4⟩ := hf q hq
    rw [← a3, ← x3]
    exact (S.same a b x y a1 a2 x1 x2).2 (by rw [a4, x4, e])) r hr
  obtain ⟨_, a, b, a1, a2, _, a4⟩ := hf p p1
  exact ⟨a, b, a1, a2, a4.trans p2⟩

/-- crossing diagonals with the same number -/
theorem width_same {a a' b b' : Nat} (h1 : a < a') (h2 : a' < b) (h3 : b < b') (h4 : b' < a + n) (h5 : P a' b' = P a b) : a' - a + (b' - b) ≤ m := by
  have hp := D.lt a b
  have A := D.page _ hp
  -- all diagonals between the two lie on the same page
  have mid : ∀ s t, a ≤ s → s ≤ a' → b ≤ t → t ≤ b' → s + 2 ≤ t → t + 2 ≤ s + n → h (c a b) s t = 1 := by
    intro s t u1 u2 u3 u4 u5 u6
    have v1 := S.le (by omega) u1 u3 (by omega) (by omega) u5 u6
    have v2 := S.le (by omega) u2 u4 u5 u6 (by omega) (by omega)
    exact (D.one _ _ _ hp u5 u6).2 ((S.same s t a b u5 u6 (by omega) (by omega)).2 (congrArg (· % k) (by omega)))
  have e1 : nb (h (c a b)) a' (b + 1) (b' + 1) = b' + 1 - (b + 1) := nb_full fun t u1 u2 => mid a' t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e2 : nb (h (c a b)) b (b' + 1) (a' + n) = nb (h (c a b)) b (b' + 1) (a + n) + nb (h (c a b)) b (a + n) (a' + n) := nb_add (by omega) (by omega)
  have e3 : nb (h (c a b)) b (a + n) (a' + n) = a' + n - (a + n) := nb_full fun t u1 u2 => by
    rw [show t = t - n + n by omega, A.H.per', A.H.symm]
    exact mid (t - n) b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e4 : h (c a b) a' b = 1 ∨ b = a' + 1 := by
    rcases Nat.eq_or_lt_of_le h2 with u1 | u1
    · exact Or.inr u1.symm
    · exact Or.inl (mid a' b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have e5 := A.le_edge h2 e4 (p := b' + 1) (by omega) (by omega)
  omega
/-- crossing diagonals with a whole page between them -/
theorem width_far {a a' b b' : Nat} (h1 : a < a') (h2 : a' < b) (h3 : b < b') (h4 : b' < a + n) (h5 : P a b + 2 ≤ P a' b') (hk : 1 ≤ k) : m < a' - a + (b' - b) := by
  have hn5 : 5 ≤ n := by omega
  -- the page with the next number
  obtain ⟨x, y, x1, x2, hx⟩ := D.exists_number hm hn S (Nat.mod_lt (P a b + 1) hk)
  have hq := D.lt x y
  generalize hq' : c x y = q at *
  have A := D.page q hq
  have not : ∀ s t, s + 2 ≤ t → t + 2 ≤ s + n → (P a b + 2 ≤ P s t ∧ P s t ≤ P a b + k) ∨ (P s t ≤ P a b ∧ P a b + 2 ≤ P s t + k) → h q s t = 0 := by
    intro s t u1 u2 u3
    refine D.zero hq u1 u2 fun u4 => ?_
    have u5 := (S.same s t x y u1 u2 x1 x2).1 (u4.trans hq'.symm)
    have u6 := eq_of_res (u5.trans hx) (by omega) (by omega)
    omega
  have top := S.flip a b (by omega) (by omega)
  -- the bounds for diagonals after `a', b'` and before `b, a + n`
  have upper : ∀ s t, a' ≤ s → b' ≤ t → s ≤ b → t ≤ a + n → s + 2 ≤ t → t + 2 ≤ s + n → h q s t = 0 := by
    intro s t u1 u2 u3 u4 u5 u6
    have v1 := S.le hn5 u1 u2 (by omega) (by omega) u5 u6
    have v2 := S.le hn5 u3 u4 u5 u6 (by omega) (by omega)
    exact not s t u5 u6 (by omega)
  -- the two vertices `a'` and `b` are joined by an edge or consecutive
  have edge : h q a' b = 1 ∨ b = a' + 1 → m < a' - a + (b' - b) := by
    intro u1
    have e1 := A.ge_edge h2 u1 (p := b' + 1) (by omega) (by omega)
    have e2 := nb_lt A.H (a := a') (p := b + 1) (q := b' + 1) (t := b') (by omega) (by omega) (upper a' b' (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega))
    have e3 : nb (h q) b (b' + 1) (a' + n) = nb (h q) b (b' + 1) (a + n + 1) + nb (h q) b (a + n + 1) (a' + n) := nb_add (by omega) (by omega)
    have e4 : nb (h q) b (b' + 1) (a + n + 1) = 0 := nb_zero fun t u2 u3 => upper b t (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega)
    have e5 := nb_le A.H b (a + n + 1) (a' + n)
    omega
  rcases (by omega : b = a' + 1 ∨ a' + 2 ≤ b) with h6 | h6
  · exact edge (Or.inr h6)
  · rcases (by omega : P a' b = P a b + 1 ∨ P a b + 2 ≤ P a' b ∨ P a' b ≤ P a b) with h7 | h7 | h7
    · exact edge (Or.inl ((D.one q a' b hq h6 (by omega)).2 (((S.same a' b x y h6 (by omega) x1 x2).2 (by rw [h7, hx])).trans hq')))
    · -- few neighbours of `b`
      have up2 : ∀ s t, a' ≤ s → b ≤ t → s ≤ b → t ≤ a + n → s + 2 ≤ t → t + 2 ≤ s + n → h q s t = 0 := by
        intro s t u1 u2 u3 u4 u5 u6
        have v1 := S.le hn5 u1 u2 h6 (by omega) u5 u6
        have v2 := S.le hn5 u3 u4 u5 u6 (by omega) (by omega)
        exact not s t u5 u6 (by omega)
      have e1 := A.pole_ge (v := b - 1) (by omega) (by omega) (up2 (b - 1) (b - 1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [show b - 1 + 1 = b by omega, show b - 1 + 3 = b + 2 by omega] at e1
      have e2 : nb (h q) b (b + 2) (b - 1 + n) = nb (h q) b (b + 2) (a + n + 1) + (nb (h q) b (a + n + 1) (a' + n) + nb (h q) b (a' + n) (b - 1 + n)) := by
        rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have e3 : nb (h q) b (b + 2) (a + n + 1) = 0 := nb_zero fun t u2 u3 => up2 b t (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega)
      have e4 := nb_le A.H b (a + n + 1) (a' + n)
      have e5 : nb (h q) b (a' + n) (b - 1 + n) = 0 := nb_zero fun t u2 u3 => by
        rw [show t = t - n + n by omega, A.H.per', A.H.symm]
        exact up2 (t - n) b (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega)
      omega
    · -- few neighbours of `a'`
      have low : ∀ s t, s ≤ a' → t ≤ b → a' ≤ t → b' ≤ s + n → s + 2 ≤ t → t + 2 ≤ s + n → h q s t = 0 := by
        intro s t u1 u2 u3 u4 u5 u6
        have v1 := S.le hn5 u1 u2 u5 u6 h6 (by omega)
        have v2 := S.le hn5 u3 u4 (by omega) (by omega) u6 (by omega)
        have v3 := S.flip s t u5 u6
        exact not s t u5 u6 (by omega)
      have e1 := A.pole_ge (v := a' - 1) (by omega) (by omega) (low (a' - 1) (a' - 1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [show a' - 1 + 1 = a' by omega, show a' - 1 + 3 = a' + 2 by omega] at e1
      have e2 : nb (h q) a' (a' + 2) (a' - 1 + n) = nb (h q) a' (a' + 2) (b + 1) + (nb (h q) a' (b + 1) b' + nb (h q) a' b' (a' - 1 + n)) := by
        rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have e3 : nb (h q) a' (a' + 2) (b + 1) = 0 := nb_zero fun t u2 u3 => low a' t (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega)
      have e4 := nb_le A.H a' (b + 1) b'
      have e5 : nb (h q) a' b' (a' - 1 + n) = 0 := nb_zero fun t u2 u3 => by
        have v1 := S.le hn5 (a := a') (b := b') (a' := a') (b' := t) (Nat.le_refl _) u2 (by omega) (by omega) (by omega) (by omega)
        have v2 := S.le hn5 (a := a') (b := t) (a' := b) (b' := a' + n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have v3 := S.flip a' b h6 (by omega)
        exact not a' t (by omega) (by omega) (by omega)
      omega
/-- the condition in the theorem -/
theorem width (hk : 1 ≤ k) : Width P n m := by
  intro a a' b b' h1 h2 h3 h4
  constructor
  · intro h5
    refine Classical.byContradiction fun h6 => ?_
    have := D.width_far hm hn S h1 h2 h3 h4 (by omega) hk
    omega
  · intro h5
    refine Classical.byContradiction fun h6 => ?_
    have h7 := S.le (by omega) (Nat.le_of_lt h1) (Nat.le_of_lt h3) (by omega) (by omega) (by omega) (by omega)
    have := D.width_same hm hn S h1 h2 h3 h4 (by omega)
    omega
end Colouring
end KPageCrossing
