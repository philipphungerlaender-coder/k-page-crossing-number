import KPageCrossing.ThreeList
/-! Three pages: the numbers of diagonals at a vertex on the three pages. -/
namespace KPageCrossing

/-! ## Counting -/
/-- the number of `j` with `2 ≤ j ≤ n - 2` and `f j = i` -/
def dg (f : Nat → Nat) (n i : Nat) : Nat := sumN (n - 3) fun x => if f (x + 2) = i then 1 else 0
theorem count_interval (l r : Nat) : ∀ K, (sumN K fun x => if l ≤ x + 2 ∧ x + 2 < r then 1 else 0) ≤ min (K + 2) r - l ∧ (2 ≤ l → l ≤ r → r ≤ K + 2 → r - l ≤ sumN K fun x => if l ≤ x + 2 ∧ x + 2 < r then 1 else 0)
  | 0 => ⟨Nat.zero_le _, fun _ _ _ => by omega⟩
  | K + 1 => by
    obtain ⟨h1, h2⟩ := count_interval l r K
    simp only [sumN]
    by_cases h : l ≤ K + 2 ∧ K + 2 < r
    · rw [ite_eq_left h]
      refine ⟨by omega, fun a1 a2 a3 => ?_⟩
      -- the interval ends at the last number
      have h3 := count_interval l (r - 1) K
      have h4 : (sumN K fun x => if l ≤ x + 2 ∧ x + 2 < r - 1 then 1 else 0) = sumN K fun x => if l ≤ x + 2 ∧ x + 2 < r then 1 else 0 :=
        sumN_congr fun x hx => by
          by_cases h5 : l ≤ x + 2 ∧ x + 2 < r
          · rw [ite_eq_left h5, ite_eq_left (by omega)]
          · rw [ite_eq_right h5, ite_eq_right (by omega)]
      have h5 := h3.2 a1 (by omega) (by omega)
      omega
    · rw [ite_eq_right h]
      refine ⟨by omega, fun a1 a2 a3 => ?_⟩
      rcases Nat.lt_or_ge (K + 2) r with h3 | h3
      · omega
      · have := h2 a1 a2 h3; omega
/-- a lower bound for the number of values in two intervals -/
theorem dg_ge {f : Nat → Nat} {n i : Nat} (hn : 4 ≤ n) (l₁ r₁ l₂ r₂ : Nat) (h1 : 2 ≤ l₁) (h2 : l₁ ≤ r₁) (h3 : r₁ ≤ l₂) (h4 : l₂ ≤ r₂) (h5 : r₂ < n) (h : ∀ j, (l₁ ≤ j ∧ j < r₁) ∨ (l₂ ≤ j ∧ j < r₂) → f j = i) : r₁ - l₁ + (r₂ - l₂) ≤ dg f n i := by
  have a1 := (count_interval l₁ r₁ (n - 3)).2 h1 h2 (by omega)
  have a2 := (count_interval l₂ r₂ (n - 3)).2 (by omega) h4 (by omega)
  refine Nat.le_trans (Nat.add_le_add a1 a2) ?_
  rw [← sumN_add]
  refine sumN_le fun x _ => ?_
  by_cases b1 : l₁ ≤ x + 2 ∧ x + 2 < r₁
  · rw [ite_eq_left b1, ite_eq_right (by omega), ite_eq_left (h _ (Or.inl b1))]; exact Nat.le_refl _
  · rw [ite_eq_right b1]
    by_cases b2 : l₂ ≤ x + 2 ∧ x + 2 < r₂
    · rw [ite_eq_left b2, ite_eq_left (h _ (Or.inr b2))]; exact Nat.le_refl _
    · rw [ite_eq_right b2]; exact Nat.zero_le _
/-- an upper bound for the number of values, if they lie in two intervals -/
theorem dg_le {f : Nat → Nat} {n i : Nat} (hn : 4 ≤ n) (l₁ r₁ l₂ r₂ : Nat) (h : ∀ j, 2 ≤ j → j + 2 ≤ n → f j = i → (l₁ ≤ j ∧ j < r₁) ∨ (l₂ ≤ j ∧ j < r₂)) : dg f n i ≤ (min (n - 1) r₁ - l₁) + (min (n - 1) r₂ - l₂) := by
  have a1 := (count_interval l₁ r₁ (n - 3)).1
  have a2 := (count_interval l₂ r₂ (n - 3)).1
  rw [show n - 3 + 2 = n - 1 by omega] at a1 a2
  refine Nat.le_trans ?_ (Nat.add_le_add a1 a2)
  rw [← sumN_add]
  refine sumN_le fun x hx => ?_
  by_cases b : f (x + 2) = i
  · rw [ite_eq_left b]
    rcases h (x + 2) (by omega) (by omega) b with b1 | b1
    · rw [ite_eq_left b1]; omega
    · rw [ite_eq_left (c := l₂ ≤ x + 2 ∧ x + 2 < r₂) b1]; omega
  · rw [ite_eq_right b]; exact Nat.zero_le _
theorem dg_sum {f : Nat → Nat} {n : Nat} (h : ∀ j, 2 ≤ j → j + 2 ≤ n → f j < 3) : dg f n 0 + dg f n 1 + dg f n 2 = n - 3 := by
  unfold dg
  rw [← sumN_add, ← sumN_add]
  refine (sumN_congr fun x hx => ?_).trans ((sumN_const _ 1).trans (Nat.mul_one _))
  have := h (x + 2) (by omega) (by omega)
  rcases (by omega : f (x + 2) = 0 ∨ f (x + 2) = 1 ∨ f (x + 2) = 2) with e | e | e <;> rw [e] <;> rfl
theorem dg_congr {f g : Nat → Nat} {n i i' : Nat} (h : ∀ j, 2 ≤ j → j + 2 ≤ n → (f j = i ↔ g j = i')) : dg f n i = dg g n i' :=
  sumN_congr fun x hx => by
    have := h (x + 2) (by omega) (by omega)
    by_cases b : f (x + 2) = i
    · rw [ite_eq_left b, ite_eq_left (this.1 b)]
    · rw [ite_eq_right b, ite_eq_right fun b' => b (this.2 b')]
/-- the number of diagonals at a vertex on a page -/
theorem nb_dg {c : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (C : Colouring c h n k m) (hn : 4 ≤ n) {p v i : Nat} (hp : p < k) {f : Nat → Nat} (H : ∀ j, 2 ≤ j → j + 2 ≤ n → (c v (v + j) = p ↔ f j = i)) : nb (h p) v (v + 2) (v + n - 1) = dg f n i := by
  unfold nb cnt dg
  rw [show v + n - 1 - (v + 2) = n - 3 by omega]
  refine sumN_congr fun x hx => ?_
  rw [show v + 2 + x = v + (x + 2) by omega]
  have h1 := H (x + 2) (by omega) (by omega)
  have h2 := C.one p v (v + (x + 2)) hp (by omega) (by omega)
  by_cases b : f (x + 2) = i
  · rw [ite_eq_left b]; exact h2.2 (h1.2 b)
  · rw [ite_eq_right b]; exact C.zero hp (by omega) (by omega) fun e => b (h1.1 e)
end KPageCrossing
