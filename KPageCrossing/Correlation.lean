import KPageCrossing.Sequence
/-! A quadratic form in periodic sequences: the sum of `y i * y (i - s)` over all `i` and all `s` with `1 ≤ s ≤ w` is not much smaller than `- w / 4` times the sum of the squares. -/
namespace KPageCrossing.Intervals

theorem square_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
/-- a double sum with a symmetric function of the distance, sorted by the distance -/
theorem sum_by_distance (g : Nat → Int) (c : Int → Int) (hc : ∀ z, c (-z) = c z) : ∀ w : Nat,
    sumZ w (fun s => sumZ w fun t => g s * g t * c (t - s)) = sumZ w (fun s => g s * g s) * c 0 + 2 * sumZ w fun r => c (r + 1) * sumZ (w - 1 - r) fun s => g s * g (s + r + 1)
  | 0 => by simp [sumZ]
  | w + 1 => by
    have ih := sum_by_distance g c hc w
    have e1 : sumZ (w + 1) (fun s => sumZ (w + 1) fun t => g s * g t * c (t - s)) =
        sumZ w (fun s => sumZ w fun t => g s * g t * c (t - s)) + 2 * sumZ w (fun s => g s * g w * c (w - s)) + g w * g w * c 0 := by
      show sumZ w (fun s => sumZ w (fun t => g s * g t * c (t - s)) + g s * g w * c (w - s)) + (sumZ w (fun t => g w * g t * c (t - w)) + g w * g w * c (w - w)) = _
      rw [sumZ_add, Int.sub_self, sumZ_congr (F := fun t : Nat => g w * g t * c (t - w)) (G := fun s : Nat => g s * g w * c (w - s)) fun t _ => by
        rw [← hc, show -((t : Int) - w) = w - t by omega, Int.mul_comm (g w)]]
      omega
    have e2 : sumZ (w + 1) (fun r => c (r + 1) * sumZ (w + 1 - 1 - r) fun s => g s * g (s + r + 1)) =
        sumZ w (fun r => c (r + 1) * sumZ (w - 1 - r) fun s => g s * g (s + r + 1)) + sumZ w fun s => g s * g w * c (w - s) := by
      rw [← sumZ_rev fun s : Nat => g s * g w * c (w - s), ← sumZ_add]
      show sumZ w _ + c (w + 1) * sumZ (w + 1 - 1 - w) _ = _
      rw [show w + 1 - 1 - w = 0 by omega, show ∀ F, sumZ 0 F = 0 from fun _ => rfl, Int.mul_zero, Int.add_zero]
      refine sumZ_congr fun r hr => ?_
      obtain ⟨k, rfl⟩ : ∃ k, w = r + 1 + k := ⟨w - r - 1, by omega⟩
      rw [show r + 1 + k + 1 - 1 - r = k + 1 by omega, show r + 1 + k - 1 - r = k by omega]
      show c (r + 1) * (sumZ k _ + g k * g (k + r + 1)) = _
      rw [show k + r + 1 = r + 1 + k by omega, show (((r + 1 + k : Nat) : Int) - (k : Nat)) = r + 1 by omega]
      grind
    rw [e1, ih, e2]
    show _ = (sumZ w (fun s => g s * g s) + g w * g w) * c 0 + _
    grind
theorem sum_products (R : Int) : ∀ k : Nat, 6 * sumZ k (fun s => ((s : Int) + 1) * (s + 1 + R)) = k * (k + 1) * (2 * k + 1 + 3 * R)
  | 0 => by simp [sumZ]
  | k + 1 => by
    have ih := sum_products R k
    show 6 * (sumZ k (fun s => ((s : Int) + 1) * (s + 1 + R)) + ((k : Int) + 1) * (k + 1 + R)) = _
    grind
/-- the sum of the polynomial `(3 m - r) (m - r) (4 m + r)` for `1 ≤ r ≤ k` -/
theorem sum_cubic (m : Int) : ∀ k : Nat, 4 * sumZ k (fun j => (3 * m - (j + 1)) * (m - (j + 1)) * (4 * m + (j + 1))) = 48 * (m * m * m) * k - 26 * (m * m) * (k * (k + 1)) + k * k * ((k + 1) * (k + 1))
  | 0 => by simp [sumZ]
  | k + 1 => by
    have ih := sum_cubic m k
    show 4 * (sumZ k (fun j => (3 * m - (j + 1)) * (m - (j + 1)) * (4 * m + (j + 1))) + (3 * m - (k + 1)) * (m - (k + 1)) * (4 * m + (k + 1))) = _
    grind

section
variable {n : Nat} {y : Int → Int} (hp : ∀ z, y (z + n) = y z)
include hp
theorem corr_shift (c d : Int) : sumZ n (fun i => y (i - c) * y (i - d)) = corr n y (d - c) := by
  have := sumZ_shift (F := fun z => y z * y (z - (d - c))) (fun z => by show y (z + n) * y (z + n - (d - c)) = _; rw [hp, show z + n - (d - c) = z - (d - c) + n by omega, hp]) (-c)
  unfold corr
  rw [← this]
  exact sumZ_congr fun i _ => by show _ = y (i + -c) * y (i + -c - (d - c)); congr 2; omega
theorem corr_neg (z : Int) : corr n y (-z) = corr n y z := by
  have h1 := corr_shift hp z 0
  have h2 := corr_shift hp 0 z
  rw [show (0 : Int) - z = -z by omega] at h1
  rw [Int.sub_zero] at h2
  rw [← h1, ← h2]
  exact sumZ_congr fun i _ => Int.mul_comm _ _
theorem corr_zero_shift (r : Int) : sumZ n (fun i => y (i - r) * y (i - r)) = corr n y 0 := by
  rw [corr_shift hp, Int.sub_self]
theorem corr_le (r : Int) : corr n y r ≤ corr n y 0 ∧ -corr n y 0 ≤ corr n y r := by
  have h0 : corr n y 0 = sumZ n fun i => y i * y i := sumZ_congr fun i _ => by rw [Int.sub_zero]
  have h1 := corr_zero_shift hp r
  have h2 : 0 ≤ sumZ n fun i => (y i - y (i - r)) * (y i - y (i - r)) := sumZ_nonneg fun i _ => square_nonneg _
  have h3 : 0 ≤ sumZ n fun i => (y i + y (i - r)) * (y i + y (i - r)) := sumZ_nonneg fun i _ => square_nonneg _
  rw [sumZ_congr (G := fun i : Nat => y i * y i + y (i - r) * y (i - r) + (-2) * (y i * y (i - r))) fun i _ => by grind, sumZ_add, sumZ_add, sumZ_mul, h1, ← h0] at h2
  rw [sumZ_congr (G := fun i : Nat => y i * y i + y (i - r) * y (i - r) + 2 * (y i * y (i - r))) fun i _ => by grind, sumZ_add, sumZ_add, sumZ_mul, h1, ← h0] at h3
  unfold corr at *
  omega
/-- The square of a weighted sum of `y i, y (i - 1), …, y (i - w)`, added over all `i`. -/
theorem square_expand (w : Nat) (α β : Int) : sumZ n (fun i => (α * y i + β * sumZ w fun t => ((t : Int) + 1) * y (i - (t + 1))) * (α * y i + β * sumZ w fun t => ((t : Int) + 1) * y (i - (t + 1)))) =
    α * α * corr n y 0 + 2 * (α * β) * sumZ w (fun t => ((t : Int) + 1) * corr n y (t + 1)) +
      β * β * (sumZ w (fun s => ((s : Int) + 1) * (s + 1)) * corr n y 0 + 2 * sumZ w fun r => corr n y (r + 1) * sumZ (w - 1 - r) fun s => ((s : Int) + 1) * (((s + r + 1 : Nat) : Int) + 1)) := by
  let Z : Int → Int := fun i => sumZ w fun t => ((t : Int) + 1) * y (i - (t + 1))
  have h1 : sumZ n (fun i => y i * Z i) = sumZ w fun t => ((t : Int) + 1) * corr n y (t + 1) := by
    show sumZ n (fun i => y i * sumZ w fun t => ((t : Int) + 1) * y (i - (t + 1))) = _
    rw [sumZ_congr (G := fun i : Nat => sumZ w fun t => ((t : Int) + 1) * (y i * y (i - (t + 1)))) fun i _ => by
      rw [← sumZ_mul]; exact sumZ_congr fun t _ => by grind]
    rw [sumZ_comm]
    exact sumZ_congr fun t _ => sumZ_mul _ _ _
  have h2 : sumZ n (fun i => Z i * Z i) = sumZ w fun s => sumZ w fun t => ((s : Int) + 1) * ((t : Int) + 1) * corr n y (t - s) := by
    rw [sumZ_congr (G := fun i : Nat => sumZ w fun s => sumZ w fun t => ((s : Int) + 1) * ((t : Int) + 1) * (y (i - (s + 1)) * y (i - (t + 1)))) fun i _ => by
      show Z i * Z i = _
      rw [← sumZ_mul_right]
      refine sumZ_congr fun s _ => ?_
      rw [← sumZ_mul]; exact sumZ_congr fun t _ => by grind]
    rw [sumZ_comm]
    refine sumZ_congr fun s _ => ?_
    rw [sumZ_comm]
    refine sumZ_congr fun t _ => ?_
    rw [sumZ_mul, corr_shift hp]
    congr 2; omega
  have h3 := sum_by_distance (fun s => (s : Int) + 1) (corr n y) (corr_neg hp) w
  rw [← h3, ← h2, ← h1]
  rw [sumZ_congr (G := fun i : Nat => α * α * (y i * y i) + 2 * (α * β) * (y i * Z i) + β * β * (Z i * Z i)) fun i _ => by show (α * y i + β * Z i) * (α * y i + β * Z i) = _; grind,
    sumZ_add, sumZ_add, sumZ_mul, sumZ_mul, sumZ_mul]
  congr 3
/-- For `w = 3 m`, the sum of `y i * y (i - s)` over all `i` and all `s` with `1 ≤ s ≤ w` is at least `- (0.2388 w + O (1)) * ∑ (y i)²`. -/
theorem form_bound (m : Nat) (hm : 1 ≤ m) : 0 ≤ 40824 * m * sumZ (3 * m) (fun s => corr n y (s + 1)) + (29241 * (m * m) + 59778 * m + 2673) * corr n y 0 := by
  let C : Int := corr n y 0
  let c : Nat → Int := fun r => corr n y (r + 1)
  let P : Int → Int := fun R => (3 * m - R) * (m - R) * (4 * m + R)
  have h1 := square_expand hp (3 * m) (7 * ((3 * m) * (3 * m))) 27
  have h2 : 0 ≤ sumZ n (fun i => (7 * ((3 * (m : Int)) * (3 * m)) * y i + 27 * sumZ (3 * m) fun t => ((t : Int) + 1) * y (i - (t + 1))) * (7 * ((3 * m) * (3 * m)) * y i + 27 * sumZ (3 * m) fun t => ((t : Int) + 1) * y (i - (t + 1)))) :=
    sumZ_nonneg fun i _ => square_nonneg _
  rw [h1] at h2
  -- the coefficients
  have h3 : 2 * (7 * ((3 * (m : Int)) * (3 * m)) * 27) * sumZ (3 * m) (fun t => ((t : Int) + 1) * corr n y (t + 1)) +
      27 * 27 * (2 * sumZ (3 * m) fun r => corr n y (r + 1) * sumZ (3 * m - 1 - r) fun s => ((s : Int) + 1) * (((s + r + 1 : Nat) : Int) + 1)) =
      10206 * (m * m * m) * sumZ (3 * m) c + sumZ (3 * m) fun r => (243 * P (r + 1) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) * c r := by
    rw [← sumZ_mul, ← sumZ_mul, ← sumZ_mul, ← sumZ_mul, ← sumZ_add, ← sumZ_add]
    refine sumZ_congr fun r hr => ?_
    obtain ⟨k, hk⟩ : ∃ k, 3 * m = r + 1 + k := ⟨3 * m - r - 1, by omega⟩
    have k1 := sum_products (r + 1) k
    rw [show 3 * m - 1 - r = k by omega, sumZ_congr (G := fun s : Nat => ((s : Int) + 1) * (s + 1 + (r + 1))) fun s _ => by congr 1; omega]
    have k2 : (k : Int) = 3 * m - (r + 1) := by omega
    rw [k2] at k1
    show _ = 10206 * ((m : Int) * m * m) * c r + (243 * ((3 * m - (r + 1)) * (m - (r + 1)) * (4 * m + (r + 1))) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) * c r
    show 2 * (7 * ((3 * (m : Int)) * (3 * m)) * 27) * (((r : Int) + 1) * c r) + 27 * 27 * (2 * (c r * _)) = _
    grind
  have h4 : sumZ (3 * m) (fun r => (243 * P (r + 1) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) * c r) ≤
      sumZ (3 * m) fun r => (243 * (-P (r + 1) + 2 * (if r < m then P (r + 1) else 0)) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) * C := by
    refine sumZ_le fun r hr => ?_
    have ⟨k1, k2⟩ := corr_le hp (r + 1)
    have k3 : (0 : Int) ≤ (9 * m + 1) * (3 * m - (r + 1)) := Int.mul_nonneg (by omega) (by omega)
    have k4 := Int.mul_le_mul_of_nonneg_left k1 k3
    by_cases h : r < m
    · rw [ite_eq_left h]
      have k5 : 0 ≤ P (r + 1) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have k6 := Int.mul_le_mul_of_nonneg_left k1 k5
      show (243 * P (r + 1) + _) * corr n y (r + 1) ≤ (243 * (-P (r + 1) + 2 * P (r + 1)) + _) * corr n y 0
      grind
    · rw [ite_eq_right h]
      have k5 : 0 ≤ -P (r + 1) := by
        have : 0 ≤ (3 * (m : Int) - (r + 1)) * ((r + 1) - m) * (4 * m + (r + 1)) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        show 0 ≤ -((3 * (m : Int) - (r + 1)) * (m - (r + 1)) * (4 * m + (r + 1)))
        grind
      have k6 := Int.mul_le_mul_of_nonneg_left k2 k5
      show (243 * P (r + 1) + _) * corr n y (r + 1) ≤ (243 * (-P (r + 1) + 2 * 0) + _) * corr n y 0
      grind
  have h5 : 4 * sumZ (3 * m) (fun r => 243 * (-P (r + 1) + 2 * (if r < m then P (r + 1) else 0)) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) =
      243 * (55 * (m * m * (m * m)) - 24 * (m * m * m) - 7 * (m * m)) + 1458 * (m * ((9 * m + 1) * (3 * m - 1))) := by
    have k1 := sum_cubic m (3 * m)
    have k2 := sum_cubic m m
    have k3 : 2 * sumZ (3 * m) (fun r => 3 * (m : Int) - (r + 1)) = 3 * m * (3 * m - 1) := by
      have := sum_down (Nat.le_refl (3 * m))
      rw [show ((3 * m : Nat) : Int) = 3 * m by omega] at this
      rw [← this]
      congr 1
      exact sumZ_congr fun s hs => (pp_of_nonneg (by omega)).symm
    have k4 : sumZ (3 * m) (fun r => -P (r + 1)) = -sumZ (3 * m) fun r => P (r + 1) := by
      rw [sumZ_congr (G := fun r : Nat => (-1) * P (r + 1)) fun r _ => by omega, sumZ_mul]; omega
    have k5 : sumZ (3 * m) (fun r => if r < m then P (r + 1) else 0) = sumZ m fun r => P (r + 1) := by
      rw [sumZ_tail (fun r => if r < m then P (r + 1) else 0) (show m ≤ 3 * m by omega) fun r h _ => ite_eq_right (by omega)]
      exact sumZ_congr fun r h => ite_eq_left h
    have k6 : sumZ (3 * m) (fun r => 243 * (-P (r + 1) + 2 * (if r < m then P (r + 1) else 0)) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) =
        243 * (-sumZ (3 * m) (fun r => P (r + 1)) + 2 * sumZ m fun r => P (r + 1)) + 243 * ((9 * m + 1) * sumZ (3 * m) fun r => 3 * (m : Int) - (r + 1)) := by
      rw [sumZ_add, sumZ_mul, sumZ_mul, sumZ_mul, sumZ_add, sumZ_mul, k4, k5]
    rw [show ((3 * m : Nat) : Int) = 3 * m by omega] at k1
    rw [k6]
    change 4 * sumZ (3 * m) (fun r => P (r + 1)) = _ at k1
    change 4 * sumZ m (fun r => P (r + 1)) = _ at k2
    generalize sumZ (3 * m) (fun r => P (r + 1)) = A at *
    generalize sumZ m (fun r => P (r + 1)) = B at *
    generalize sumZ (3 * m) (fun r => 3 * (m : Int) - (r + 1)) = D at *
    have k7 : 4 * (243 * (-A + 2 * B) + 243 * ((9 * m + 1) * D)) = 243 * (-(4 * A) + 2 * (4 * B)) + 486 * ((9 * m + 1) * (2 * D)) := by clear k1 k2 k3 k6 h1 h2 h3 h4; grind
    rw [k7, k1, k2, k3]
    clear k1 k2 k3 k6 k7 h1 h2 h3 h4
    generalize (m : Int) = z
    grind
  have h6 : 6 * sumZ (3 * m) (fun s => ((s : Int) + 1) * (s + 1)) = 3 * m * (3 * m + 1) * (6 * m + 1) := by
    have := sum_products 0 (3 * m)
    rw [sumZ_congr (G := fun s : Nat => ((s : Int) + 1) * (s + 1)) fun s _ => by rw [Int.add_zero], show ((3 * m : Nat) : Int) = 3 * m by omega] at this
    rw [this]; grind
  rw [sumZ_mul_right] at h4
  have h7 : 0 ≤ (m * m) * (40824 * m * sumZ (3 * m) c + (29241 * (m * m) + 59778 * m + 2673) * C) := by
    have k1 : 4 * (sumZ (3 * m) (fun r => 243 * (-P (r + 1) + 2 * (if r < m then P (r + 1) else 0)) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) * C) =
      (243 * (55 * (m * m * (m * m)) - 24 * (m * m * m) - 7 * (m * m)) + 1458 * (m * ((9 * m + 1) * (3 * m - 1)))) * C := by rw [← h5]; grind
    have k2 : 6 * (sumZ (3 * m) (fun s => ((s : Int) + 1) * (s + 1)) * C) = 3 * m * (3 * m + 1) * (6 * m + 1) * C := by rw [← h6]; grind
    have k3 : 0 ≤ 7 * ((3 * (m : Int)) * (3 * m)) * (7 * ((3 * m) * (3 * m))) * C + 27 * 27 * (sumZ (3 * m) (fun s => ((s : Int) + 1) * (s + 1)) * C) + (10206 * (m * m * m) * sumZ (3 * m) c +
        sumZ (3 * m) (fun r => 243 * (-P (r + 1) + 2 * (if r < m then P (r + 1) else 0)) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) * C) := by
      rw [Int.mul_add (27 * 27)] at h2
      show 0 ≤ 7 * ((3 * (m : Int)) * (3 * m)) * (7 * ((3 * m) * (3 * m))) * corr n y 0 + 27 * 27 * (sumZ (3 * m) (fun s => ((s : Int) + 1) * (s + 1)) * corr n y 0) + _
      omega
    generalize sumZ (3 * m) c = T at *
    generalize sumZ (3 * m) (fun r => 243 * (-P (r + 1) + 2 * (if r < m then P (r + 1) else 0)) + 243 * ((9 * m + 1) * (3 * m - (r + 1)))) * C = U at *
    generalize sumZ (3 * m) (fun s => ((s : Int) + 1) * (s + 1)) * C = V at *
    clear h1 h2 h3 h4 h5 h6
    have k4 : ((m : Int) * m) * (40824 * m * T + (29241 * (m * m) + 59778 * m + 2673) * C) = 4 * (7 * ((3 * (m : Int)) * (3 * m)) * (7 * ((3 * m) * (3 * m))) * C) + 486 * (3 * m * (3 * m + 1) * (6 * m + 1) * C) +
        4 * (10206 * (m * m * m) * T) + (243 * (55 * (m * m * (m * m)) - 24 * (m * m * m) - 7 * (m * m)) + 1458 * (m * ((9 * m + 1) * (3 * m - 1)))) * C := by
      clear k1 k2 k3
      generalize (m : Int) = z
      grind
    rw [k4, ← k1, ← k2]
    omega
  have h8 : (0 : Int) < m * m := Int.mul_pos (by omega) (by omega)
  exact Int.nonneg_of_mul_nonneg_right h7 h8
end
end KPageCrossing.Intervals
