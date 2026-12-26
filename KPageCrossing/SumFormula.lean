import KPageCrossing.Main
/-! The formula for the `k`-page crossing number of `K_n` as a sum. -/
namespace KPageCrossing

/-- twelve times the partial sums, in closed form -/
theorem sum_closed (k n : Nat) : ∀ p : Nat, (∀ i, i < p → k * (i + 1) ≤ n ∧ (i + 2 ≤ n ∨ k * (i + 1) = n)) →
    12 * ((sumN p fun i => i * (n - 2 - i) * (n - k * (i + 1)) : Nat) : Int) =
      6 * ((n : Int) - 2) * (n - k) * (p * (p - 1)) - 2 * ((n : Int) - k + k * (n - 2)) * ((p - 1) * p * (2 * p - 1)) + 3 * k * (p * p * ((p - 1) * (p - 1)))
  | 0, _ => by simp [sumN]
  | p + 1, h => by
    have ih := sum_closed k n p fun i hi => h i (by omega)
    obtain ⟨h1, h2⟩ := h p (by omega)
    have e : ((p * (n - 2 - p) * (n - k * (p + 1)) : Nat) : Int) = p * ((n : Int) - 2 - p) * (n - k * (p + 1)) := by
      have e1 : ((n - k * (p + 1) : Nat) : Int) = (n : Int) - k * (p + 1) := by
        rw [Int.ofNat_sub h1]; simp only [Int.natCast_mul, Int.natCast_add]; rfl
      rcases h2 with h3 | h3
      · rw [Int.natCast_mul, Int.natCast_mul, e1, show ((n - 2 - p : Nat) : Int) = (n : Int) - 2 - p by omega]
      · have h4 : (n : Int) - k * (p + 1) = 0 := by rw [← e1, h3]; simp
        rw [Int.natCast_mul, e1, h4, Int.mul_zero, Int.mul_zero]
    simp only [sumN, Int.natCast_add]
    rw [Int.mul_add, ih, e]
    simp only [Int.natCast_one]
    grind

/-- twelve times the sum is `Z24 k n` -/
theorem Z24_sum (k n : Nat) (hk : 1 ≤ k) : 12 * (sumN (n / k) fun i => i * (n - 2 - i) * (n - k * (i + 1))) = Z24 k n := by
  have hdiv := Nat.div_add_mod n k
  have hr := Nat.mod_lt n hk
  unfold Z24
  generalize n / k = q at *
  generalize n % k = r at *
  have hqn : 1 * q ≤ k * q := Nat.mul_le_mul_right q hk
  have h := sum_closed k n q fun i hi => by
    have h1 : k * (i + 1) ≤ k * q := Nat.mul_le_mul_left k (by omega)
    refine ⟨by omega, ?_⟩
    rcases (by omega : i + 2 ≤ n ∨ n ≤ i + 1) with h2 | h2
    · exact Or.inl h2
    · have h3 : 1 * (i + 1) ≤ k * (i + 1) := Nat.mul_le_mul_right _ hk
      exact Or.inr (by omega)
  have hN : (n : Int) = k * q + r := by rw [← hdiv]; simp only [Int.natCast_add, Int.natCast_mul]
  have hs := strip_int n q (by omega)
  have hkr : ((k - r : Nat) : Int) = (k : Int) - r := by omega
  apply Int.natCast_inj.1
  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hkr, hs]
  refine Eq.trans h ?_
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    simp only [Int.natCast_zero, Int.zero_mul] at *
    grind
  · have hs' := strip_int n (q + 1) (by omega)
    rw [hs']
    simp only [Int.natCast_add, Int.natCast_one]
    generalize (n : Int) = N at *
    clear hs hs' h hkr
    subst hN
    grind

/-- The `k`-page crossing number `c` of `K_n` as a sum: `2 c = ∑ (j - 1) (n - 1 - j) (n - k j)`, where `j` runs from `1` to `⌊n / k⌋`. Here `j = i + 1`. -/
theorem crossing_number_sum (n k c : Nat) (hk : 1 ≤ k) :
    IsCrossingNumber n k c ↔ 2 * c = sumFin (n / k) fun i => i.val * (n - 2 - i.val) * (n - k * (i.val + 1)) := by
  rw [sumFin_val (n / k) fun i => i * (n - 2 - i) * (n - k * (i + 1))]
  have h1 := Z24_sum k n hk
  have h2 := upper_bound n k hk
  constructor
  · intro ⟨⟨D, hD⟩, h⟩
    have h3 := lower_bound hk D
    have h4 := h (blockDrawing n k hk)
    omega
  · intro h
    refine ⟨⟨blockDrawing n k hk, by omega⟩, fun D => ?_⟩
    have h3 := lower_bound hk D
    omega
end KPageCrossing
