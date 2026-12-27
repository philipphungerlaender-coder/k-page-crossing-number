import KPageCrossing.Correlation
/-! The lower bound for periodic sequences: first large and small numbers are replaced, then the quadratic form is used. -/
namespace KPageCrossing.Intervals

theorem raise_level {m a : Int} (h1 : 1 ≤ a) (h2 : 9 * a ≤ 13 * m) : (a - 1) * (4 * (5 * m + 1) - a) ≤ 27 * (m * m) := by
  have k1 : 0 ≤ (13 * m - 9 * a) * (167 * m + 36 - 9 * (a - 1)) := Int.mul_nonneg (by omega) (by omega)
  have k2 : 81 * ((a - 1) * (4 * (5 * m + 1) - a)) = (13 * m - 9) * (167 * m + 36) - (13 * m - 9 * a) * (167 * m + 36 - 9 * (a - 1)) := by grind
  have k3 : (13 * m - 9) * (167 * m + 36) = 2171 * (m * m) - 1035 * m - 324 := by grind
  have k4 : 0 ≤ m * m := square_nonneg m
  omega

section
variable {n m S : Nat} {x : Int → Int} (hp : ∀ z, x (z + n) = x z)
include hp
/-- the bound for numbers between `13 m / 9` and `5 m + 1` -/
theorem middle_seq (hm : 2 ≤ m) {a : Nat} (h1 : 9 * a ≤ 13 * m) (h2 : 13 * m ≤ 9 * a + 8) (ha : ∀ z, a ≤ x z) (hb : ∀ z, x z ≤ 5 * m + 1) (hS : 5 * m + 1 ≤ S) :
    27 * (m * m) * sumZ n (fun i => x i) ≤ 2 * seqSum n S x + 54 * (m * m * (m + 1)) * n := by
  let y : Int → Int := fun z => x z - (3 * m : Nat)
  have hy : ∀ z, y (z + n) = y z := fun z => by show x (z + n) - _ = _; rw [hp]
  have k1 := near_seq (S := S) hp (3 * m) a ha (fun z => by have := hb z; omega) (by omega)
  have k2 := form_bound hy m (by omega)
  change 3 * (((3 * m : Nat) : Int) * (3 * m : Nat)) * _ + 2 * sumZ (3 * m) (fun s => corr n y (s + 1)) + a * corr n y 0 ≤ _ + _ + _ * sumZ n (fun i => y i) at k1
  have k3 : corr n y 0 = sumZ n fun i => y i * y i := sumZ_congr fun i _ => by rw [Int.sub_zero]
  have k4 : 0 ≤ corr n y 0 := by rw [k3]; exact sumZ_nonneg fun i _ => square_nonneg _
  -- the quadratic form
  have k5 : 0 ≤ 2 * sumZ (3 * m) (fun s => corr n y (s + 1)) + a * corr n y 0 + 4 * corr n y 0 := by
    generalize sumZ (3 * m) (fun s => corr n y (s + 1)) = T at *
    generalize corr n y 0 = C at *
    have c1 : (0 : Int) ≤ 2268 * m * (9 * a + 8 - 13 * m) := Int.mul_nonneg (by omega) (by omega)
    have c2 : (0 : Int) ≤ 243 * (m * m) + 3726 * m - 2673 := by
      have := Int.mul_le_mul_of_nonneg_left (show (2 : Int) ≤ m by omega) (show (0 : Int) ≤ m by omega)
      omega
    have c3 := Int.mul_nonneg c1 k4
    have c4 := Int.mul_nonneg c2 k4
    have c5 : (20412 * m) * (2 * T + a * C + 4 * C) = 40824 * m * T + (29241 * (m * m) + 59778 * m + 2673) * C + 2268 * m * (9 * a + 8 - 13 * m) * C + (243 * (m * m) + 3726 * m - 2673) * C := by
      clear k1 k2 k3 c1 c2 c3 c4; grind
    have c6 : 0 ≤ (20412 * (m : Int)) * (2 * T + a * C + 4 * C) := by rw [c5]; omega
    exact Int.nonneg_of_mul_nonneg_right c6 (by omega)
  -- one term
  have k6 : ((3 * m : Nat) + a) * sumZ n (fun i => y i) + 4 * corr n y 0 ≤ 45 * (m * m) * n := by
    rw [k3, ← sumZ_mul, ← sumZ_mul, ← sumZ_add, Int.mul_comm _ (n : Int), ← sumZ_const]
    refine sumZ_le fun i _ => ?_
    have c1 := ha i
    have c2 := hb i
    have c3 : y i ≤ 2 * m + 1 := by show x i - _ ≤ _; omega
    have c4 : -(2 * m + 1) ≤ y i := by show _ ≤ x i - _; omega
    generalize y i = z at *
    have d1 : 0 ≤ (2 * m + 1 - z) * (2 * m + 1 + z) := Int.mul_nonneg (by omega) (by omega)
    have d2 : (0 : Int) ≤ ((3 * m : Nat) + a) * (2 * m + 1 - z) := Int.mul_nonneg (by omega) (by omega)
    have d3 : (0 : Int) ≤ (3 * m - 2 * a) * (2 * m + 1) := Int.mul_nonneg (by omega) (by omega)
    have d4 : (0 : Int) ≤ (m - 2) * (40 * m + 39) := Int.mul_nonneg (by omega) (by omega)
    have e : 2 * (45 * ((m : Int) * m) - (((3 * m : Nat) + a) * z + 4 * (z * z))) = 8 * ((2 * m + 1 - z) * (2 * m + 1 + z)) + 2 * (((3 * m : Nat) + a) * (2 * m + 1 - z)) + (3 * m - 2 * a) * (2 * m + 1) + (m - 2) * (40 * m + 39) + 70 := by
      rw [show ((3 * m : Nat) : Int) = 3 * m by omega]
      clear d1 d2 d3 d4 k1 k2 k5; grind
    omega
  rw [show ((3 * m : Nat) : Int) = 3 * m by omega] at k1 k6
  have k7 : (2 * (3 * (m : Int) * (3 * m) * (3 * m)) + 3 * m * (3 * m)) * n = 54 * (m * m * (m + 1)) * n - 45 * (m * m) * n := by clear k1 k2 k5 k6; grind
  have k8 : 3 * (3 * (m : Int) * (3 * m)) * sumZ n (fun i => x i) = 27 * (m * m) * sumZ n (fun i => x i) := by clear k1 k2 k5 k6; grind
  rw [k7, k8] at k1
  omega
/-- The lower bound for periodic sequences of non-negative numbers that increase by at most 1 in every step. -/
theorem seq_bound (hm : 2 ≤ m) (hs : ∀ z, x (z + 1) ≤ x z + 1) (h0 : ∀ z, 0 ≤ x z) (hS : 6 * m ≤ S) :
    27 * (m * m) * sumZ n (fun i => x i) ≤ 2 * seqSum n S x + 54 * (m * m * (m + 1)) * n := by
  obtain ⟨a, h1, h2⟩ : ∃ a, 9 * a ≤ 13 * m ∧ 13 * m ≤ 9 * a + 8 := ⟨13 * m / 9, by omega, by omega⟩
  let x1 : Int → Int := fun z => min (x z) (6 * m : Nat)
  let x2 : Int → Int := fun z => max (x1 z) m
  let x3 : Int → Int := fun z => min (x2 z) (5 * m + 1 : Nat)
  let x4 : Int → Int := fun z => max (x3 z) a
  have p1 : ∀ z, x1 (z + n) = x1 z := fun z => by show min (x (z + n)) _ = _; rw [hp]
  have p2 : ∀ z, x2 (z + n) = x2 z := fun z => by show max (x1 (z + n)) _ = _; rw [p1]
  have p3 : ∀ z, x3 (z + n) = x3 z := fun z => by show min (x2 (z + n)) _ = _; rw [p2]
  have p4 : ∀ z, x4 (z + n) = x4 z := fun z => by show max (x3 (z + n)) _ = _; rw [p3]
  have s1 : ∀ z, x1 (z + 1) ≤ x1 z + 1 := fun z => by have := hs z; show min _ _ ≤ min _ _ + 1; omega
  have s2 : ∀ z, x2 (z + 1) ≤ x2 z + 1 := fun z => by have := s1 z; show max _ _ ≤ max _ _ + 1; omega
  have s3 : ∀ z, x3 (z + 1) ≤ x3 z + 1 := fun z => by have := s2 z; show min _ _ ≤ min _ _ + 1; omega
  have m2 : (2 : Int) * m ≤ m * m := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have c1 := cut_seq (S := S) hp hs (a := 0) (b := 6 * m) (W := 27 * (m * m)) h0 (Nat.zero_le _) hS (by
    rw [show ((6 * m : Nat) : Int) * (6 * m : Nat) - (6 * m : Nat) + 2 * (((0 : Nat) : Int) * (0 : Nat)) = 36 * (m * m) - 6 * m by rw [show ((6 * m : Nat) : Int) = 6 * m by omega]; grind]; omega)
  have c2 := raise_seq (S := S) p1 s1 (a := m) (b := 6 * m) (W := 27 * (m * m)) (fun z => by have := h0 z; show 0 ≤ min _ _; omega) (fun z => by show min _ _ ≤ _; omega) (by omega) (by omega) hS (by
    rw [show ((m : Int) - 1) * (4 * (6 * m : Nat) - m) = 23 * (m * m) - 23 * m by rw [show ((6 * m : Nat) : Int) = 6 * m by omega]; grind]; omega)
  have c3 := cut_seq (S := S) p2 s2 (a := m) (b := 5 * m + 1) (W := 27 * (m * m)) (fun z => by show _ ≤ max _ _; omega) (by omega) (by omega) (by
    rw [show ((5 * m + 1 : Nat) : Int) * (5 * m + 1 : Nat) - (5 * m + 1 : Nat) + 2 * ((m : Int) * m) = 27 * (m * m) + 5 * m by rw [show ((5 * m + 1 : Nat) : Int) = 5 * m + 1 by omega]; grind]; omega)
  have c4 := raise_seq (S := S) p3 s3 (a := a) (b := 5 * m + 1) (W := 27 * (m * m)) (fun z => by show 0 ≤ min (max _ _) _; omega) (fun z => by show min _ _ ≤ _; omega) (by omega) (by omega) (by omega) (by
    rw [show ((5 * m + 1 : Nat) : Int) = 5 * m + 1 by omega]; exact raise_level (by omega) (by omega))
  have c5 := middle_seq (S := S) p4 hm h1 h2 (fun z => by show _ ≤ max _ _; omega) (fun z => by show max (min _ _) _ ≤ _; omega) (by omega)
  change 2 * seqSum n S x1 + _ * (_ - sumZ n fun i => x1 i) ≤ _ at c1
  change 2 * seqSum n S x2 ≤ _ + _ * ((sumZ n fun i => x2 i) - _) at c2
  change 2 * seqSum n S x3 + _ * (_ - sumZ n fun i => x3 i) ≤ _ at c3
  change 2 * seqSum n S x4 ≤ _ + _ * ((sumZ n fun i => x4 i) - _) at c4
  rw [Int.mul_sub] at c1 c2 c3 c4
  omega
end
end KPageCrossing.Intervals
