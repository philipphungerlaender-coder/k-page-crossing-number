import KPageCrossing.Degree
/-! One page: a bound for all graphs, from a finite table of numbers. -/
namespace KPageCrossing

/-! ## Sums of functions that are constant on blocks -/
theorem sumN_blocks (t : Nat) (F : Nat → Nat) : ∀ J, sumN (J * t) F = sumN J fun m => sumN t fun r => F (m * t + r)
  | 0 => by rw [Nat.zero_mul]; rfl
  | J + 1 => by rw [Nat.succ_mul, sumN_split, sumN_blocks t F J]; rfl
theorem block_index {t m r : Nat} (hr : r < t) : (m * t + r) / t = m := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
theorem block_sum (t a : Nat) (ha : a ≤ t) (H : Nat → Nat) (c : Nat) : sumN (c * t + a) (fun x => H (x / t)) = t * sumN c H + a * H c := by
  rw [sumN_split, sumN_blocks]
  have h1 : (sumN c fun m => sumN t fun r => H ((m * t + r) / t)) = sumN c fun m => t * H m := sumN_congr fun m _ => by
    rw [sumN_congr (n := t) (G := fun _ => H m) fun r hr => by rw [block_index hr], sumN_const]
  have h2 : (sumN a fun r => H ((c * t + r) / t)) = a * H c := by
    rw [sumN_congr (n := a) (G := fun _ => H c) fun r hr => by rw [block_index (by omega)], sumN_const]
  rw [h1, h2, sumN_mul]
theorem strip_sum (t a : Nat) (ha : a < t) (W : Nat → Nat) (hW : W 0 = 0) (c m : Nat) :
    sumN t (fun r => W ((c * t + a - (m * t + r + 1)) / t)) = a * W (c - m) + (t - a) * W (c - m - 1) := by
  rcases Nat.lt_or_ge c m with h | h
  · have h1 : c * t + t ≤ m * t := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t h
    rw [sumN_congr (n := t) (G := fun _ => 0) fun r _ => by rw [show c * t + a - (m * t + r + 1) = 0 by omega, Nat.zero_div, hW], sumN_zero,
      show c - m = 0 by omega, show 0 - 1 = 0 from rfl, hW, Nat.mul_zero, Nat.mul_zero]
  · obtain ⟨d, rfl⟩ : ∃ d, c = m + d := ⟨c - m, by omega⟩
    have h1 : (m + d) * t = m * t + d * t := Nat.add_mul _ _ _
    have h2 := sumN_split (fun r => W (((m + d) * t + a - (m * t + r + 1)) / t)) a (t - a)
    rw [show a + (t - a) = t by omega] at h2
    rw [h2, show m + d - m = d by omega]
    congr 1
    · rw [sumN_congr (n := a) (G := fun _ => W d) fun r hr => by
        rw [show (m + d) * t + a - (m * t + r + 1) = d * t + (a - r - 1) by omega, block_index (by omega)], sumN_const]
    · rw [sumN_congr (n := t - a) (G := fun _ => W (d - 1)) fun r hr => ?_, sumN_const]
      rcases d with _ | d
      · rw [show (m + 0) * t + a - (m * t + (a + r) + 1) = 0 by omega, Nat.zero_div]
      · have h3 : (d + 1) * t = d * t + t := Nat.succ_mul _ _
        rw [show (m + (d + 1)) * t + a - (m * t + (a + r) + 1) = d * t + (t - r - 1) by omega, block_index (by omega)]; rfl

/-! ## The bound for one vertex -/
section
variable (H : Nat → Nat) (V : Nat → Nat → Nat) (V0 : Nat → Nat) (D h0 α β J : Nat)
theorem vertex_bound (hV : ∀ m, V m 0 = 0) (hG : ∀ c, α * c ≤ sumN c H + (sumN J fun m => V m (c - m - 1)) + β) {t : Nat} (ht : 0 < t) (p : Nat) :
    α * p ≤ sumN p (fun x => H (x / t)) + sumN (J * t) (fun j => V (j / t) ((p - (j + 1)) / t)) + β * t := by
  obtain ⟨c, a, ha, rfl⟩ : ∃ c a, a < t ∧ p = c * t + a := ⟨p / t, p % t, Nat.mod_lt _ ht, by rw [Nat.mul_comm]; exact (Nat.div_add_mod p t).symm⟩
  rw [block_sum t a (by omega), sumN_blocks]
  have h1 : (sumN J fun m => sumN t fun r => V ((m * t + r) / t) ((c * t + a - (m * t + r + 1)) / t)) = sumN J fun m => a * V m (c - m) + (t - a) * V m (c - m - 1) := by
    refine sumN_congr fun m _ => ?_
    rw [← strip_sum t a ha (V m) (hV m) c m]
    exact sumN_congr fun r hr => by rw [block_index hr]
  rw [h1, sumN_add, sumN_mul, sumN_mul]
  have g1 := hG c
  have g2 := hG (c + 1)
  rw [show sumN (c + 1) H = sumN c H + H c from rfl, sumN_congr (n := J) (G := fun m => V m (c - m)) fun m _ => by rw [show c + 1 - m - 1 = c - m by omega]] at g2
  obtain ⟨b, rfl⟩ : ∃ b, t = a + b := ⟨t - a, by omega⟩
  rw [show a + b - a = b by omega]
  generalize sumN c H = s at *
  generalize (sumN J fun m => V m (c - m)) = u at *
  generalize (sumN J fun m => V m (c - m - 1)) = v at *
  have g3 := Nat.mul_le_mul_left b g1
  have g4 := Nat.mul_le_mul_left a g2
  have e1 : α * (c * (a + b) + a) = b * (α * c) + a * (α * (c + 1)) := by grind
  have e2 : (a + b) * s + a * H c + (a * u + b * v) + β * (a + b) = b * (s + v + β) + a * (s + H c + u + β) := by grind
  omega

/-! ## The bound for one pair of vertices -/
theorem pair_table (hA : ∀ i k, H i + H k ≤ D * (i * k) + 2 * h0) (hm : ∀ m i k, i ≤ k → V m i ≤ V m k)
    (hB : ∀ m i k, m < J → V m i + V m k ≤ D * (i * k) + 2 * V0 m) (hC : ∀ m i k, m < J → H i + H k + (V m i + V m k) ≤ D * (i * k) + 2 * h0 + 2 * V0 m)
    {t : Nat} (ht : 0 < t) (x y P Q j e : Nat) (he : e ≤ 1) (hx : P ≤ x + (j + 1)) (hy : Q ≤ y + (j + 1)) :
    t * t * (e * H (x / t) + e * H (y / t) + ((if j + 1 ≤ J * t then V (j / t) ((P - (j + 1)) / t) else 0) + if j + 1 ≤ J * t then V (j / t) ((Q - (j + 1)) / t) else 0)) ≤
      D * (y * x) + t * t * (e * (2 * h0) + if j + 1 ≤ J * t then 2 * V0 (j / t) else 0) := by
  have h1 : t * t * (x / t * (y / t)) ≤ y * x := by
    have a1 := Nat.mul_le_mul (Nat.div_mul_le_self y t) (Nat.div_mul_le_self x t)
    have a2 : t * t * (x / t * (y / t)) = y / t * t * (x / t * t) := by grind
    omega
  have h2 : (P - (j + 1)) / t ≤ x / t := Nat.div_le_div_right (by omega)
  have h3 : (Q - (j + 1)) / t ≤ y / t := Nat.div_le_div_right (by omega)
  have h4 := Nat.mul_le_mul_left D h1
  have h5 : D * (t * t * (x / t * (y / t))) = t * t * (D * (x / t * (y / t))) := by grind
  generalize x / t = i at *
  generalize y / t = k at *
  have key : e * H i + e * H k + ((if j + 1 ≤ J * t then V (j / t) ((P - (j + 1)) / t) else 0) + if j + 1 ≤ J * t then V (j / t) ((Q - (j + 1)) / t) else 0) ≤
      D * (i * k) + (e * (2 * h0) + if j + 1 ≤ J * t then 2 * V0 (j / t) else 0) := by
    by_cases hj : j + 1 ≤ J * t
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
      have hJ : j / t < J := (Nat.div_lt_iff_lt_mul ht).2 (by omega)
      have b1 := hm (j / t) _ _ h2
      have b2 := hm (j / t) _ _ h3
      rcases bit_cases he with h | h
      · have := hB (j / t) i k hJ
        rw [h, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]; omega
      · have := hC (j / t) i k hJ
        rw [h, Nat.one_mul, Nat.one_mul, Nat.one_mul]; omega
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
      rcases bit_cases he with h | h
      · rw [h, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]; omega
      · have := hA i k
        rw [h, Nat.one_mul, Nat.one_mul, Nat.one_mul]; omega
  have h6 := Nat.mul_le_mul_left (t * t) key
  rw [Nat.mul_add (t * t) (D * (i * k))] at h6
  omega
end

/-! ## The sum over all pairs -/
theorem near_ge (w L : Nat) (f : Nat → Nat) (hf : ∀ j, L ≤ j → f j = 0) : sumN w f ≤ sumN L fun j => if j + 1 ≤ w then f j else 0 := by
  rw [← sumN_lt f w (L + w) (by omega), ← sumN_lt (fun j => if j + 1 ≤ w then f j else 0) L (L + w) (by omega)]
  refine sumN_le fun j _ => ?_
  by_cases h1 : j < w
  · rw [ite_eq_left h1]
    by_cases h2 : j < L
    · rw [ite_eq_left h2, ite_eq_left (by omega)]; exact Nat.le_refl _
    · rw [hf j (by omega)]; exact Nat.zero_le _
  · rw [ite_eq_right h1]; exact Nat.zero_le _
theorem near_le (w L : Nat) (f : Nat → Nat) : (sumN L fun j => if j + 1 ≤ w then f j else 0) ≤ sumN w f := by
  rw [← sumN_lt f w (L + w) (by omega)]
  exact sumN_mono (fun j => if j < w then f j else 0) (by omega)

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n : Nat)
include hg
/-- A table with the properties `hV`, …, `hG` gives a bound for the crossings on one page, for every graph and every `t ≥ 1`. -/
theorem table_ordered (H : Nat → Nat) (V : Nat → Nat → Nat) (V0 : Nat → Nat) (D h0 α β J : Nat) (hV : ∀ m, V m 0 = 0) (hm : ∀ m i k, i ≤ k → V m i ≤ V m k)
    (hA : ∀ i k, H i + H k ≤ D * (i * k) + 2 * h0) (hB : ∀ m i k, m < J → V m i + V m k ≤ D * (i * k) + 2 * V0 m)
    (hC : ∀ m i k, m < J → H i + H k + (V m i + V m k) ≤ D * (i * k) + 2 * h0 + 2 * V0 m)
    (hG : ∀ c, α * c ≤ sumN c H + (sumN J fun m => V m (c - m - 1)) + β) {t : Nat} (ht : 0 < t) :
    t * t * (2 * α * t2 n g) ≤ D * X g n + t * t * (2 * h0 * t2 n g) + t * t * t * ((2 * β + 2 * sumN J V0) * n) := by
  let w := J * t
  let f : Nat → Nat := fun x => H (x / t)
  let N : Nat → Nat → Nat := fun p j => V (j / t) ((p - (j + 1)) / t)
  -- one pair
  have h1 : ∀ a b, a < b → b < n →
      t * t * (g a b * f (R g n a b) + g a b * f (U g a b) + ((if b - a - 1 + 1 ≤ w then N (rp g n a) (b - a - 1) else 0) + if b - a - 1 + 1 ≤ w then N (lp g b) (b - a - 1) else 0)) ≤
      D * (U g a b * R g n a b) + t * t * (2 * h0 * g a b + if b - a - 1 + 1 ≤ w then 2 * V0 ((b - a - 1) / t) else 0) := by
    intro a b hab hb
    have a1 := rp_near n hg hab hb
    have a2 := lp_near hg hab
    have := pair_table H V V0 D h0 J hA hm hB hC ht (R g n a b) (U g a b) (rp g n a) (lp g b) (b - a - 1) (g a b) (hg a b) (by omega) (by omega)
    rw [Nat.mul_comm (2 * h0)]
    exact this
  have h2 := t2_le (n := n) h1
  rw [t2_mul, t2_add, t2_add, t2_add, t2_add, t2_mul, t2_mul, t2_add, t2_mul, ← X_middle, row_ranks n hg f, col_ranks n hg f] at h2
  -- the pairs with a small distance
  have e1 : (sumN n fun a => sumN w (N (rp g n a))) ≤ t2 n fun a b => if b - a - 1 + 1 ≤ w then N (rp g n a) (b - a - 1) else 0 := by
    rw [t2_rows]
    refine sumN_le fun a _ => ?_
    refine Nat.le_trans (near_ge w (n - 1 - a) (N (rp g n a)) fun j hj => ?_) (Nat.le_of_eq (sumN_congr fun j _ => ?_))
    · have := R_le hg n a a
      show V (j / t) ((rp g n a - (j + 1)) / t) = 0
      rw [show rp g n a - (j + 1) = 0 by unfold rp; omega, Nat.zero_div, hV]
    · rw [show a + 1 + j - a - 1 = j by omega]
  have e2 : (sumN n fun b => sumN w (N (lp g b))) ≤ t2 n fun a b => if b - a - 1 + 1 ≤ w then N (lp g b) (b - a - 1) else 0 := by
    refine sumN_le fun b _ => ?_
    rw [← sumN_rev fun a => if b - a - 1 + 1 ≤ w then N (lp g b) (b - a - 1) else 0]
    refine Nat.le_trans (near_ge w b (N (lp g b)) fun j hj => ?_) (Nat.le_of_eq (sumN_congr fun j hj => ?_))
    · have := U_le hg b b
      show V (j / t) ((lp g b - (j + 1)) / t) = 0
      rw [show lp g b - (j + 1) = 0 by unfold lp; omega, Nat.zero_div, hV]
    · rw [show b - (b - 1 - j) - 1 = j by omega]
  have e3 : t2 n (fun a b => if b - a - 1 + 1 ≤ w then 2 * V0 ((b - a - 1) / t) else 0) ≤ n * (t * (2 * sumN J V0)) := by
    rw [t2_rows, ← sumN_const]
    refine sumN_le fun a _ => ?_
    refine Nat.le_trans (Nat.le_of_eq (sumN_congr fun j _ => ?_)) (Nat.le_trans (near_le w (n - 1 - a) fun j => 2 * V0 (j / t)) (Nat.le_of_eq ?_))
    · rw [show a + 1 + j - a - 1 = j by omega]
    · have := block_sum t 0 (by omega) (fun m => 2 * V0 m) J
      rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, show (sumN J fun m => 2 * V0 m) = 2 * sumN J V0 from sumN_mul _ _ _] at this
      exact this
  -- the terms of the vertices
  have e4 : ∀ d : Nat → Nat, α * sumN n d ≤ (sumN n fun a => sumN (d a) f) + (sumN n fun a => sumN w (N (d a))) + n * (β * t) := by
    intro d
    rw [← sumN_mul, ← sumN_add, ← sumN_const, ← sumN_add]
    exact sumN_le fun a _ => vertex_bound H V α β J hV hG ht (d a)
  have e5 := e4 (rp g n)
  have e6 := e4 (lp g)
  rw [← edges_right] at e5
  rw [← edges_left] at e6
  have h3 : 2 * α * t2 n g ≤ (sumN n fun a => sumN (rp g n a) f) + (sumN n fun b => sumN (lp g b) f) +
      ((t2 n fun a b => if b - a - 1 + 1 ≤ w then N (rp g n a) (b - a - 1) else 0) + t2 n fun a b => if b - a - 1 + 1 ≤ w then N (lp g b) (b - a - 1) else 0) + 2 * (n * (β * t)) := by
    rw [Nat.mul_assoc]; omega
  have h4 := Nat.mul_le_mul_left (t * t) h3
  rw [Nat.mul_add (t * t) _ (2 * (n * (β * t)))] at h4
  have h5 := Nat.mul_le_mul_left (t * t) e3
  rw [Nat.mul_add (t * t) (2 * h0 * t2 n g)] at h2
  have h6 : t * t * t * ((2 * β + 2 * sumN J V0) * n) = t * t * (2 * (n * (β * t))) + t * t * (n * (t * (2 * sumN J V0))) := by grind
  omega
end
end KPageCrossing
