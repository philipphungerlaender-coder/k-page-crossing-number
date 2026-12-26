import KPageCrossing.Rotate
/-! Equality in the one-page inequality: conditions for every pair of vertices and every way to cut the circle. -/
namespace KPageCrossing

theorem eq_of_t2_eq {n : Nat} {F G : Nat → Nat → Nat} (h : ∀ a b, a < b → b < n → F a b ≤ G a b) (h' : t2 n F = t2 n G) {a b : Nat} (hab : a < b) (hb : b < n) :
    F a b = G a b := by
  have h1 := eq_of_sum_eq n (fun b hb => sumN_le (n := b) fun a ha => h a b ha hb) h' b hb
  exact eq_of_sum_eq b (fun a ha => h a b ha hb) h1 a hab

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n : Nat}
include hg
/-- equality in `second_bound` -/
theorem second_eq {i : Nat} (hi : i + 2 ≤ n) (h : SQ n i + t2 n (fun a b => (1 - g a b) * (i - out n a b)) = SL g n i) {a b : Nat} (hab : a < b) (hb : b < n) :
    (i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + (i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1))) = (i - L g n a b) + g a b * (i - out n a b) := by
  have h1 := rows hg n fun a x => i - (x + a)
  have h2 := cols hg n fun b x => i - (n - 1 - b) - x
  rw [full_rows] at h1
  have e : t2 n (fun a b => i - (n - 1 - b) - a) = t2 n fun a b => i - out n a b := t2_congr fun a b _ _ => by unfold out; omega
  rw [e] at h2
  have h4 : t2 n (fun a b => i - out n a b) = t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n fun a b => g a b * (i - out n a b) := by
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    rcases bit_cases (hg a b) with h | h <;> rw [h] <;> simp
  refine eq_of_t2_eq (F := fun a b => (i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + (i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1))))
    (G := fun a b => (i - L g n a b) + g a b * (i - out n a b)) (fun a b hab hb => ?_) ?_ hab hb
  · have hR := R_le hg n a b
    have hU := U_le hg a b
    unfold L out
    generalize R g n a b = x at *
    generalize U g a b = y at *
    rcases bit_cases (hg a b) with h | h
    · rw [h]; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul]; omega
    · rw [h]; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul]; omega
  · rw [t2_add, t2_add, h1, h2]
    unfold SQ SL at h
    omega
/-- equality in `first_bound` -/
theorem first_eq {i : Nat} (h : SP n i = SL g n i + t2 n fun a b => g a b * min (b - a - 1) i) {a b : Nat} (hab : a < b) (hb : b < n) :
    i - (R g n a b + (1 - g a b) * (b - a - 1)) = (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1)) := by
  have h0 := rows hg n fun _ x => i - x
  have h2 : t2 n (fun a b => min (U g a b) (i - (1 - g a b) * (b - a - 1))) ≤ t2 n fun a b => g a b * min (b - a - 1) i := by
    refine sumN_le fun b _ => ?_
    have h := col_loss i b (fun a => g a b) fun a => hg _ _
    have e1 : (sumN b fun a => min (U g a b) (i - (1 - g a b) * (b - a - 1))) = sumN b fun a => min (sumN a fun r => g r b) (i - (1 - g a b) * (b - 1 - a)) :=
      sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]; rfl
    have e2 : (sumN b fun a => g a b * min (b - a - 1) i) = sumN b fun a => g a b * min (b - 1 - a) i := sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]
    rw [e1, e2]; exact h
  have h1 : ∀ a b, a < b → b < n → i - (R g n a b + (1 - g a b) * (b - a - 1)) ≤ (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1)) := by
    intro a b _ _
    unfold L
    generalize R g n a b = x
    generalize U g a b = y
    generalize (1 - g a b) * (b - a - 1) = z
    omega
  refine eq_of_t2_eq (F := fun a b => i - (R g n a b + (1 - g a b) * (b - a - 1))) (G := fun a b => (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1))) h1 ?_ hab hb
  have h3 := t2_le h1
  rw [t2_add] at h3 ⊢
  unfold SP SL at h
  omega

/-- equality in `one_page` gives equality on every level -/
theorem levels_eq {q : Nat} (hq : 2 * q + 4 ≤ n) (h : sumN (q + 1) (fun i => Y g n i + 2 * SQ n i) = X g n + sumN (q + 1) (SP n)) :
    (∀ j, j ≤ q → 3 * SQ n j = SL g n j + SL (co g) n j) ∧ SP n (q + 1) + SQ n (q + 1) = SL g n (q + 1) + SL (co g) n (q + 1) + Y g n (q + 1) := by
  have hid := crossing_identity hg n
  let A : Nat → Nat := fun j => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) j
  let B : Nat → Nat := fun j => t2 n fun a b => lev n j a b
  have e1 : t2 n (fun a b => L g n a b * L (co g) n a b) = sumN (n - 2 + 1) fun i => A (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, L_co hg n a b hab hb]
  have hs : ∀ a b, a < b → b < n → (b - a - 1) + out n a b = n - 2 := fun a b _ _ => by unfold out; omega
  have e2 : t2 n (fun a b => (b - a - 1) * out n a b) = sumN (n - 2 + 1) fun i => B (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, hs a b hab hb]
  have e3 : t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = sumN (n - 2 + 1) fun i => Y g n (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => g a b * min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [sumN_mul, ← prod_min (b - a - 1), hs a b hab hb]
  rw [e1, e2, e3, sym_split A (n - 2) q (by omega), sym_split B (n - 2) q (by omega), sym_split (Y g n) (n - 2) q (by omega)] at hid
  have hA : ∀ j, 2 * j + 2 ≤ n → A j + (SL g n j + SL (co g) n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := L_co hg n a b hab hb
    omega
  have hB : ∀ j, 2 * j + 2 ≤ n → B j + (SP n j + SQ n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := hs a b hab hb
    unfold lev; omega
  have h1' : ∀ t, t < n - 2 - 1 - 2 * q → A (min (q + 1 + t) (n - 2 - (q + 1 + t))) ≤ B (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) := by
    intro t ht
    have a1 := hA (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a2 := hB (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    have a3 := levels_middle hg (n := n) (i := min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
    omega
  have h2' : ∀ j, j < q + 1 → A j + 2 * SQ n j ≤ B j + SP n j := by
    intro j hj
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    have a3 := levels_low hg (n := n) (i := j) (by omega)
    omega
  have h1 := sumN_le h1'
  have h2 := sumN_le h2'
  have c1 : sumN (n - 2 - 1 - 2 * q) (fun t => A (min (q + 1 + t) (n - 2 - (q + 1 + t)))) =
      sumN (n - 2 - 1 - 2 * q) fun t => B (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) := by
    rw [sumN_add] at h1 h2 h ⊢
    rw [sumN_add, sumN_mul] at h2
    rw [sumN_mul] at h
    omega
  have c2 : sumN (q + 1) (fun j => A j + 2 * SQ n j) = sumN (q + 1) fun j => B j + SP n j := by
    rw [sumN_add] at h1 h2 h ⊢
    rw [sumN_add, sumN_mul] at h2 ⊢
    rw [sumN_mul] at h
    omega
  constructor
  · intro j hj
    have a0 := eq_of_sum_eq _ h2' c2 j (by omega)
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    omega
  · have a0 := eq_of_sum_eq _ h1' c1 0 (by omega)
    rw [show min (q + 1 + 0) (n - 2 - (q + 1 + 0)) = q + 1 by omega] at a0
    have a1 := hA (q + 1) (by omega)
    have a2 := hB (q + 1) (by omega)
    omega
end

/-- A page with equality in the one-page inequality for `m`, and with the least possible weight on level `m`. -/
structure Tight (g : Nat → Nat → Nat) (n m : Nat) : Prop where
  low : sumN m (fun i => Y g n i + 2 * SQ n i) = X g n + sumN m (SP n)
  weight : Y g n m + 2 * SQ n m = SP n m

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) (h : Tight g n m)
include hg hm hn h
theorem low_levels {j : Nat} (hj : j ≤ m) : 3 * SQ n j = SL g n j + SL (co g) n j := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have h1 := levels_eq hg (q := q) (by omega) h.low
  have h2 := h.weight
  rcases Nat.lt_or_ge q j with h3 | h3
  · rw [show j = q + 1 by omega]; omega
  · exact h1.1 j h3
/-- An edge has at least `m` vertices on its left side, or one of the two arms is full. -/
theorem tight_lower {a b : Nat} (hab : a < b) (hb : b < n) : U g a b = a ∨ R g n a b = n - 1 - b ∨ m ≤ L g n a b := by
  rcases Nat.lt_or_ge (L g n a b) m with h1 | h1
  · have h2 := low_levels hg hm hn h (j := L g n a b + 1) (by omega)
    have h3 := second_bound hg n (L g n a b + 1) (by omega)
    have h4 := second_bound (co_le g) n (L g n a b + 1) (by omega)
    have h5 : t2 n (fun x y => (1 - g x y) * (L g n a b + 1 - out n x y)) + t2 n (fun x y => (1 - co g x y) * (L g n a b + 1 - out n x y)) = t2 n fun x y => L g n a b + 1 - out n x y := by
      rw [← t2_add]
      refine t2_congr fun a b _ _ => ?_
      rcases bit_cases (hg a b) with h | h <;> unfold co <;> rw [h] <;> simp
    have h6 := second_eq hg (n := n) (i := L g n a b + 1) (by omega) (by unfold SQ SL at *; omega) hab hb
    have hR := R_le hg n a b
    have hU := U_le hg a b
    have e : L g n a b = R g n a b + U g a b + (1 - g a b) * (b - a - 1) := rfl
    omega
  · exact Or.inr (Or.inr h1)
/-- An edge has at most `m` vertices on its left side, or one of the two arms is empty. -/
theorem tight_upper {a b : Nat} (hab : a < b) (hb : b < n) : U g a b = 0 ∨ R g n a b = 0 ∨ m ≤ (1 - g a b) * (b - a - 1) ∨ L g n a b ≤ m := by
  have h1 := low_levels hg hm hn h (Nat.le_refl m)
  have h2 := h.weight
  have h3 := first_bound hg n m
  have h4 := second_bound (co_le g) n m (by omega)
  have h5 : t2 n (fun a b => g a b * min (b - a - 1) m) = Y g n m + t2 n fun a b => (1 - co g a b) * (m - out n a b) := by
    unfold Y
    rw [← t2_add]
    refine t2_congr fun a b hab hb => ?_
    rw [show 1 - co g a b = g a b by have := hg a b; unfold co; omega, ← Nat.mul_add]
    congr 1
    unfold lev out; omega
  have h6 := first_eq hg (n := n) (i := m) (by unfold SP SQ SL at *; omega) hab hb
  have e : L g n a b = R g n a b + U g a b + (1 - g a b) * (b - a - 1) := rfl
  omega
end
end KPageCrossing
