import KPageCrossing.Arms
/-! The one-page inequality for `m` is an equality if and only if every pair of vertices satisfies two inequalities. -/
namespace KPageCrossing

/-- one column of the first inequality is an equality -/
theorem col_loss_eq (i : Nat) : ∀ (l : Nat) (s : Nat → Nat), (∀ j, s j ≤ 1) → sumN l (fun a => min (sumN a s) (i - (1 - s a) * (l - 1 - a))) = sumN l fun a => s a * min (l - 1 - a) i
  | 0, _, _ => rfl
  | l + 1, s, hs => by
    rw [sumN_first, sumN_first]
    have ih := col_loss_eq i l (fun j => s (j + 1)) fun j => hs _
    have hb := col_bij l (fun j => s (j + 1)) (fun x => if x < i then 1 else 0) fun j => hs _
    rw [count_lt] at hb
    have e1 : sumN l (fun a => min (sumN (a + 1) s) (i - (1 - s (a + 1)) * (l + 1 - 1 - (a + 1)))) =
        sumN l fun a => min (s 0 + sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a)) := by
      refine sumN_congr fun a _ => ?_
      rw [sumN_first, show l + 1 - 1 - (a + 1) = l - 1 - a by omega]
    have e2 : sumN l (fun a => s (a + 1) * min (l + 1 - 1 - (a + 1)) i) = sumN l fun a => s (a + 1) * min (l - 1 - a) i := by
      refine sumN_congr fun a _ => ?_
      rw [show l + 1 - 1 - (a + 1) = l - 1 - a by omega]
    rw [e1, e2]
    show min 0 _ + _ = _
    rw [Nat.zero_min, Nat.zero_add]
    rcases bit_cases (hs 0) with h | h
    · rw [h]
      simp only [Nat.zero_add, Nat.zero_mul]
      exact ih
    · rw [h]
      have h1 : sumN l (fun a => min (1 + sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a))) =
          sumN l (fun a => min (sumN a fun j => s (j + 1)) (i - (1 - s (a + 1)) * (l - 1 - a))) + sumN l fun a => if (sumN a fun j => s (j + 1)) + (1 - s (a + 1)) * (l - 1 - a) < i then 1 else 0 := by
        rw [← sumN_add]
        refine sumN_congr fun a _ => ?_
        generalize (sumN a fun j => s (j + 1)) = u
        generalize (1 - s (a + 1)) * (l - 1 - a) = v
        split <;> omega
      rw [hb] at h1
      rw [show l + 1 - 1 - 0 = l by omega, Nat.one_mul]
      omega

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n : Nat}
include hg

/-- the two sides of the second inequality for one edge -/
theorem second_total {i : Nat} (hi : i + 2 ≤ n) :
    t2 n (fun a b => (i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + (i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1)))) = 2 * SQ n i ∧
    t2 n (fun a b => (i - L g n a b) + g a b * (i - out n a b)) + t2 n (fun a b => (1 - g a b) * (i - out n a b)) = SL g n i + SQ n i ∧
    ∀ a b, a < b → b < n → (i - (R g n a b + (1 - g a b) * (b - a - 1) + a)) + (i - (n - 1 - b) - (U g a b + (1 - g a b) * (b - a - 1))) ≤ (i - L g n a b) + g a b * (i - out n a b) := by
  have h1 := rows hg n fun a x => i - (x + a)
  have h2 := cols hg n fun b x => i - (n - 1 - b) - x
  rw [full_rows] at h1
  have e : t2 n (fun a b => i - (n - 1 - b) - a) = t2 n fun a b => i - out n a b := t2_congr fun a b _ _ => by unfold out; omega
  rw [e] at h2
  have h4 : t2 n (fun a b => i - out n a b) = t2 n (fun a b => (1 - g a b) * (i - out n a b)) + t2 n fun a b => g a b * (i - out n a b) := by
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    rcases bit_cases (hg a b) with h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, fun a b hab hb => ?_⟩
  · rw [t2_add, h1, h2]; unfold SQ; omega
  · rw [t2_add]; unfold SL SQ; omega
  · have hR := R_le hg n a b
    have hU := U_le hg a b
    unfold L out
    generalize R g n a b = x at *
    generalize U g a b = y at *
    rcases bit_cases (hg a b) with h | h
    · rw [h]; simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul]; omega
    · rw [h]; simp only [Nat.sub_self, Nat.zero_mul, Nat.one_mul]; omega
/-- the two sides of the first inequality for one edge -/
theorem first_total (i : Nat) :
    t2 n (fun a b => i - (R g n a b + (1 - g a b) * (b - a - 1))) = SP n i ∧
    t2 n (fun a b => (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1))) = SL g n i + t2 n (fun a b => g a b * min (b - a - 1) i) ∧
    ∀ a b, a < b → b < n → i - (R g n a b + (1 - g a b) * (b - a - 1)) ≤ (i - L g n a b) + min (U g a b) (i - (1 - g a b) * (b - a - 1)) := by
  have h0 := rows hg n fun _ x => i - x
  have h2 : t2 n (fun a b => min (U g a b) (i - (1 - g a b) * (b - a - 1))) = t2 n fun a b => g a b * min (b - a - 1) i := by
    refine sumN_congr fun b _ => ?_
    have h := col_loss_eq i b (fun a => g a b) fun a => hg _ _
    have e1 : (sumN b fun a => min (U g a b) (i - (1 - g a b) * (b - a - 1))) = sumN b fun a => min (sumN a fun r => g r b) (i - (1 - g a b) * (b - 1 - a)) :=
      sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]; rfl
    have e2 : (sumN b fun a => g a b * min (b - a - 1) i) = sumN b fun a => g a b * min (b - 1 - a) i := sumN_congr fun a _ => by rw [show b - a - 1 = b - 1 - a by omega]
    rw [e1, e2]; exact h
  refine ⟨h0, ?_, fun a b _ _ => ?_⟩
  · rw [t2_add, h2]; rfl
  · unfold L
    generalize R g n a b = x
    generalize U g a b = y
    generalize (1 - g a b) * (b - a - 1) = z
    omega

/-- the number of crossings on one page as a sum over the levels -/
theorem one_page_exact (q : Nat) (hq : 2 * q + 3 ≤ n) :
    2 * X g n + 2 * sumN (q + 1) (SP n) + 2 * sumN (q + 1) (SQ n) + sumN (n - 2 - 1 - 2 * q) (fun t => SP n (min (q + 1 + t) (n - 2 - (q + 1 + t))) + SQ n (min (q + 1 + t) (n - 2 - (q + 1 + t)))) =
    2 * sumN (q + 1) (fun j => SL g n j + SL (co g) n j) + 2 * sumN (q + 1) (Y g n) +
      sumN (n - 2 - 1 - 2 * q) (fun t => SL g n (min (q + 1 + t) (n - 2 - (q + 1 + t))) + SL (co g) n (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t)))) := by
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
  let S : Nat → Nat := fun j => SL g n j + SL (co g) n j
  let W : Nat → Nat := fun j => SP n j + SQ n j
  let r : Nat → Nat := fun t => min (q + 1 + t) (n - 2 - (q + 1 + t))
  have c1 : sumN (q + 1) A + sumN (q + 1) S = sumN (q + 1) B + sumN (q + 1) W := by
    rw [← sumN_add, ← sumN_add]
    exact sumN_congr fun j hj => (hA j (by omega)).trans (hB j (by omega)).symm
  have c2 : sumN (n - 2 - 1 - 2 * q) (fun t => A (r t)) + sumN (n - 2 - 1 - 2 * q) (fun t => S (r t)) = sumN (n - 2 - 1 - 2 * q) (fun t => B (r t)) + sumN (n - 2 - 1 - 2 * q) fun t => W (r t) := by
    rw [← sumN_add, ← sumN_add]
    exact sumN_congr fun t ht => (hA (r t) (by show 2 * min _ _ + 2 ≤ n; omega)).trans (hB (r t) (by show 2 * min _ _ + 2 ≤ n; omega)).symm
  have d1 : sumN (q + 1) W = sumN (q + 1) (SP n) + sumN (q + 1) (SQ n) := sumN_add _ _ _
  have d2 := sumN_add (n - 2 - 1 - 2 * q) (fun t => S (r t)) (fun t => Y g n (r t))
  show 2 * X g n + 2 * sumN (q + 1) (SP n) + 2 * sumN (q + 1) (SQ n) + sumN (n - 2 - 1 - 2 * q) (fun t => W (r t)) = 2 * sumN (q + 1) S + 2 * sumN (q + 1) (Y g n) + sumN (n - 2 - 1 - 2 * q) (fun t => S (r t) + Y g n (r t))
  rw [d2]
  change 2 * X g n + (2 * sumN (q + 1) A + sumN (n - 2 - 1 - 2 * q) fun t => A (r t)) = 2 * sumN (q + 1) B + (sumN (n - 2 - 1 - 2 * q) fun t => B (r t)) + (2 * sumN (q + 1) (Y g n) + sumN (n - 2 - 1 - 2 * q) fun t => Y g n (r t)) at hid
  omega
end
end KPageCrossing
