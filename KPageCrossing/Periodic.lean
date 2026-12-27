import KPageCrossing.Sums
/-! Periodic sequences of numbers that increase by at most 1 in every step: a lower bound for the sum of `x (i - s) * (x i - s)` over all `i` and all `s` with `1 ≤ s ≤ x i`. -/
namespace KPageCrossing.Intervals

/-! ## Sums of integers -/
/-- `∑ i < n, F i` for integers -/
def sumZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, F => sumZ n F + F n
theorem sumZ_congr {n : Nat} {F G : Nat → Int} (h : ∀ i, i < n → F i = G i) : sumZ n F = sumZ n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ]; rw [ih fun i hi => h i (by omega), h n (by omega)]
theorem sumZ_add (n : Nat) (F G : Nat → Int) : sumZ n (fun i => F i + G i) = sumZ n F + sumZ n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, ih]; omega
theorem sumZ_zero (n : Nat) : sumZ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, ih]; rfl
theorem sumZ_mul (n : Nat) (c : Int) (F : Nat → Int) : sumZ n (fun i => c * F i) = c * sumZ n F := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => simp only [sumZ, ih, Int.mul_add]
theorem sumZ_mul_right (n : Nat) (c : Int) (F : Nat → Int) : sumZ n (fun i => F i * c) = sumZ n F * c := by
  rw [Int.mul_comm, ← sumZ_mul]; exact sumZ_congr fun i _ => Int.mul_comm _ _
theorem sumZ_sub (n : Nat) (F G : Nat → Int) : sumZ n (fun i => F i - G i) = sumZ n F - sumZ n G := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, ih]; omega
theorem sumZ_comm (m n : Nat) (F : Nat → Nat → Int) : sumZ m (fun i => sumZ n fun j => F i j) = sumZ n fun j => sumZ m fun i => F i j := by
  induction m with
  | zero => exact (sumZ_zero n).symm
  | succ m ih => simp only [sumZ, ih, sumZ_add]
theorem sumZ_le {n : Nat} {F G : Nat → Int} (h : ∀ i, i < n → F i ≤ G i) : sumZ n F ≤ sumZ n G := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem sumZ_const (n : Nat) (c : Int) : sumZ n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => simp only [sumZ, ih, Int.natCast_add, Int.add_mul]; simp
theorem sumZ_first (F : Nat → Int) : ∀ n, sumZ (n + 1) F = F 0 + sumZ n fun i => F (i + 1)
  | 0 => by simp [sumZ]
  | n + 1 => by
    rw [show sumZ (n + 1 + 1) F = sumZ (n + 1) F + F (n + 1) from rfl, sumZ_first F n]
    simp only [sumZ]; omega
theorem sumZ_split (F : Nat → Int) (a : Nat) : ∀ b, sumZ (a + b) F = sumZ a F + sumZ b fun i => F (a + i)
  | 0 => by simp [sumZ]
  | b + 1 => by
    rw [show sumZ (a + (b + 1)) F = sumZ (a + b) F + F (a + b) from rfl, sumZ_split F a b]
    simp only [sumZ]; omega
theorem sumZ_cast (n : Nat) (F : Nat → Nat) : sumZ n (fun i => (F i : Int)) = (sumN n F : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, sumN, ih, Int.natCast_add]
theorem sumZ_nonneg {n : Nat} {F : Nat → Int} (h : ∀ i, i < n → 0 ≤ F i) : 0 ≤ sumZ n F := by
  rw [← sumZ_zero n]; exact sumZ_le h

/-! ## Shifts of periodic functions -/
theorem sumZ_shift_one {n : Nat} {F : Int → Int} (hF : ∀ z, F (z + n) = F z) : sumZ n (fun i => F (i + 1)) = sumZ n fun i => F i := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [sumZ_first fun i => F i]
    show sumZ n (fun i => F (i + 1)) + F (n + 1) = _
    have h1 : F ((n : Int) + 1) = F ((0 : Nat) : Int) := by
      have := hF 0
      rw [← show (0 : Int) + ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]; exact this
    rw [h1, Int.add_comm]
    rfl
theorem sumZ_shift_nat {n : Nat} {F : Int → Int} (hF : ∀ z, F (z + n) = F z) : ∀ c : Nat, sumZ n (fun i => F (i + c)) = sumZ n fun i => F i
  | 0 => by simp
  | c + 1 => by
    rw [← sumZ_shift_nat hF c, ← sumZ_shift_one (F := fun z => F (z + c)) fun z => by show F (z + n + c) = F (z + c); rw [show z + n + c = z + c + n by omega, hF]]
    exact sumZ_congr fun i _ => by show F _ = F _; congr 1; omega
/-- The sum of a periodic function over one period does not change if we shift the function. -/
theorem sumZ_shift {n : Nat} {F : Int → Int} (hF : ∀ z, F (z + n) = F z) (c : Int) : sumZ n (fun i => F (i + c)) = sumZ n fun i => F i := by
  rcases Int.le_total 0 c with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact sumZ_shift_nat hF k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -c by omega)
    have := sumZ_shift_nat (F := fun z => F (z + c)) (fun z => by show F (z + n + c) = F (z + c); rw [show z + n + c = z + c + n by omega, hF]) k
    rw [← this]
    exact (sumZ_congr fun i _ => by show F _ = F _; congr 1; omega).symm
end KPageCrossing.Intervals
