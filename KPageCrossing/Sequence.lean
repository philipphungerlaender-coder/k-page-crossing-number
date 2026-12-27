import KPageCrossing.Periodic
/-! Periodic sequences of numbers that increase by at most 1 in every step: a lower bound for the sum of `x (i - s) * (x i - s)` over all `i` and all `s` with `1 ≤ s ≤ x i`. -/
namespace KPageCrossing.Intervals

/-- positive part of a number -/
def pp (z : Int) : Int := if 0 ≤ z then z else 0
theorem pp_nonneg (z : Int) : 0 ≤ pp z := by unfold pp; split <;> omega
theorem pp_mono {y z : Int} (h : y ≤ z) : pp y ≤ pp z := by unfold pp; split <;> split <;> omega
theorem le_pp (z : Int) : z ≤ pp z := by unfold pp; split <;> omega
theorem pp_of_nonneg {z : Int} (h : 0 ≤ z) : pp z = z := ite_eq_left h
theorem pp_of_nonpos {z : Int} (h : z ≤ 0) : pp z = 0 := by unfold pp; split <;> omega

/-- the sum of `x (i - s) * (x i - s)` over one period and over all `s` with `1 ≤ s ≤ S` and `s ≤ x i` -/
def seqSum (n S : Nat) (x : Int → Int) : Int := sumZ n fun i => sumZ S fun s => x (i - (s + 1)) * pp (x i - (s + 1))

/-! ## Large and small numbers -/
/-- one term, if all numbers larger than `b` are replaced by `b` -/
theorem cut_point {u v t a b : Int} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) (hu : a ≤ u) (hv : a ≤ v) (huv : v ≤ u + t) :
    min u b * pp (min v b - t) + (v - min v b) * (if t ≤ b then max (b - t) a else 0) + (u - min u b) * pp (a - t) ≤ u * pp (v - t) := by
  have h1 : (u - min u b) * pp (a - t) ≤ (u - min u b) * pp (v - t) := Int.mul_le_mul_of_nonneg_left (pp_mono (by omega)) (by omega)
  have h2 : min u b * pp (min v b - t) + (v - min v b) * (if t ≤ b then max (b - t) a else 0) ≤ min u b * pp (v - t) := by
    by_cases h3 : v ≤ b
    · rw [show min v b = v by omega, Int.sub_self, Int.zero_mul]; omega
    · rw [show min v b = b by omega]
      by_cases h4 : t ≤ b
      · rw [ite_eq_left h4, pp_of_nonneg (show 0 ≤ b - t by omega), pp_of_nonneg (show 0 ≤ v - t by omega)]
        have h5 : (v - b) * max (b - t) a ≤ (v - b) * min u b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h6 : min u b * (v - t) = min u b * (b - t) + (v - b) * min u b := by grind
        omega
      · rw [ite_eq_right h4, pp_of_nonpos (show b - t ≤ 0 by omega), Int.mul_zero, Int.mul_zero]
        exact Int.mul_nonneg (by omega) (pp_nonneg _)
  have h3 : u * pp (v - t) = min u b * pp (v - t) + (u - min u b) * pp (v - t) := by rw [← Int.add_mul]; congr 1; omega
  omega
/-- one term, if all numbers smaller than `a` are replaced by `a` -/
theorem raise_point {u v t a b : Int} (ha : 1 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) (hub : u ≤ b) (hvb : v ≤ b) (huv : v ≤ u + t) :
    max u a * pp (max v a - t) ≤ u * pp (v - t) + (max v a - v) * (if t < a then b else 0) + (max u a - u) * min (a - 1) (pp (b - t)) := by
  have h1 : (max u a - u) * pp (v - t) ≤ (max u a - u) * min (a - 1) (pp (b - t)) := by
    by_cases h : a ≤ u
    · rw [show max u a - u = 0 by omega]; omega
    · refine Int.mul_le_mul_of_nonneg_left ?_ (by omega)
      have h2 := pp_mono (show v - t ≤ b - t by omega)
      have h3 : pp (v - t) ≤ a - 1 := by unfold pp; split <;> omega
      omega
  have h2 : max u a * pp (max v a - t) ≤ max u a * pp (v - t) + (max v a - v) * (if t < a then b else 0) := by
    by_cases h : a ≤ v
    · rw [show max v a = v by omega, Int.sub_self, Int.zero_mul]; omega
    · rw [show max v a = a by omega]
      by_cases h4 : t < a
      · rw [ite_eq_left h4, pp_of_nonneg (show 0 ≤ a - t by omega)]
        have h5 : max u a * (a - t) ≤ max u a * (pp (v - t) + (a - v)) := Int.mul_le_mul_of_nonneg_left (by have := le_pp (v - t); omega) (by omega)
        have h6 : (a - v) * max u a ≤ (a - v) * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h7 : max u a * (pp (v - t) + (a - v)) = max u a * pp (v - t) + (a - v) * max u a := by grind
        omega
      · rw [ite_eq_right h4, pp_of_nonpos (show a - t ≤ 0 by omega), Int.mul_zero, Int.mul_zero]
        have := Int.mul_nonneg (show 0 ≤ max u a by omega) (pp_nonneg (v - t))
        omega
  have h3 : max u a * pp (v - t) = u * pp (v - t) + (max u a - u) * pp (v - t) := by rw [← Int.add_mul]; congr 1; omega
  omega

/-- `∑ max (z, a)` over `z < b` -/
theorem sum_max (a : Nat) : ∀ k : Nat, 2 * sumZ (a + k) (fun z => max (z : Int) a) = (a + k) * (a + k) - (a + k) + a * a + a
  | 0 => by
    rw [Nat.add_zero, sumZ_congr (G := fun _ => (a : Int)) fun z hz => by omega, sumZ_const]
    grind
  | k + 1 => by
    have ih := sum_max a k
    rw [show a + (k + 1) = a + k + 1 by omega]
    show 2 * (sumZ (a + k) (fun z => max (z : Int) a) + max ((a + k : Nat) : Int) a) = _
    rw [show max ((a + k : Nat) : Int) a = a + k by omega]
    grind
theorem sumZ_rev (F : Nat → Int) : ∀ n, sumZ n (fun i => F (n - 1 - i)) = sumZ n F
  | 0 => rfl
  | n + 1 => by
    rw [sumZ_first, show sumZ (n + 1) F = sumZ n F + F n from rfl, ← sumZ_rev F n, Int.add_comm]
    congr 1
    exact sumZ_congr fun i hi => by congr 1; omega
/-- a sum with zeros at the end -/
theorem sumZ_tail (F : Nat → Int) {b S : Nat} (hb : b ≤ S) (h : ∀ i, b ≤ i → i < S → F i = 0) : sumZ S F = sumZ b F := by
  obtain ⟨k, rfl⟩ : ∃ k, S = b + k := ⟨S - b, by omega⟩
  rw [sumZ_split, sumZ_congr (n := k) (G := fun _ => 0) fun i hi => h (b + i) (by omega) (by omega), sumZ_zero, Int.add_zero]
theorem sum_cut (a b S : Nat) (hab : a ≤ b) (hb : b ≤ S) :
    2 * (sumZ S (fun s => if (s : Int) + 1 ≤ b then max ((b : Int) - (s + 1)) a else 0) + sumZ S fun s => pp ((a : Int) - (s + 1))) = (b : Int) * b - b + 2 * (a * a) := by
  have h1 : sumZ S (fun s => if (s : Int) + 1 ≤ b then max ((b : Int) - (s + 1)) a else 0) = sumZ b fun z => max (z : Int) a := by
    rw [sumZ_tail _ hb fun i h1 _ => ite_eq_right (by omega), ← sumZ_rev]
    exact sumZ_congr fun i hi => by rw [ite_eq_left (by omega)]; omega
  have h2 : sumZ S (fun s => pp ((a : Int) - (s + 1))) = sumZ a fun z => max (z : Int) (0 : Nat) := by
    rw [sumZ_tail _ (show a ≤ S by omega) fun i h1 _ => pp_of_nonpos (by omega), ← sumZ_rev]
    exact sumZ_congr fun i hi => by rw [pp_of_nonneg (by omega)]; omega
  have h3 := sum_max a (b - a)
  have h4 := sum_max 0 a
  rw [show a + (b - a) = b by omega, show ((a : Int) + ((b - a : Nat) : Int)) = b by omega] at h3
  rw [show 0 + a = a by omega] at h4
  rw [h1, h2]
  grind
theorem sum_raise (a k S : Nat) (hS : a + k + 1 ≤ S) :
    2 * sumZ S (fun s => min ((a : Int)) (pp (((a + k + 1 : Nat) : Int) - (s + 1)))) = 2 * (a * (a + k)) - a * (a - 1) := by
  have h1 : sumZ S (fun s => min ((a : Int)) (pp (((a + k + 1 : Nat) : Int) - (s + 1)))) = sumZ (a + k + 1) fun z => min (a : Int) z := by
    rw [sumZ_tail _ hS fun i h1 _ => by rw [pp_of_nonpos (by omega)]; omega, ← sumZ_rev]
    exact sumZ_congr fun i hi => by rw [pp_of_nonneg (by omega)]; omega
  have h2 : ∀ a : Nat, 2 * sumZ (a + 1) (fun z => (z : Int)) = a * (a + 1) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      show 2 * (sumZ (a + 1) (fun z => (z : Int)) + ((a + 1 : Nat) : Int)) = _
      grind
  have h3 : ∀ k : Nat, 2 * sumZ (a + k + 1) (fun z => min (a : Int) z) = 2 * (a * (a + k)) - a * (a - 1) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, sumZ_congr (G := fun z => (z : Int)) fun z hz => by omega, h2]
      grind
    | succ k ih =>
      show 2 * (sumZ (a + k + 1) (fun z => min (a : Int) z) + min (a : Int) ((a + (k + 1) : Nat) : Int)) = _
      rw [show min (a : Int) ((a + (k + 1) : Nat) : Int) = a by omega]
      grind
  rw [h1, h3]

section
variable {n S : Nat} {x : Int → Int} (hp : ∀ z, x (z + n) = x z) (hs : ∀ z, x (z + 1) ≤ x z + 1)
include hs in
theorem step_le (z : Int) : ∀ t : Nat, x z ≤ x (z - t) + t
  | 0 => by simp
  | t + 1 => by
    have h1 := step_le z t
    have h2 := hs (z - ((t + 1 : Nat) : Int))
    rw [show z - ((t + 1 : Nat) : Int) + 1 = z - t by omega] at h2
    omega
include hp in
/-- a term that depends on `x (i - s)` and `s` -/
theorem sum_shifted (f : Int → Int) (c : Nat → Int) : sumZ n (fun i => sumZ S fun s => f (x (i - (s + 1))) * c s) = sumZ n (fun i => f (x i)) * sumZ S c := by
  rw [sumZ_comm, Int.mul_comm, ← sumZ_mul_right]
  refine sumZ_congr fun s _ => ?_
  rw [Int.mul_comm (c s), ← sumZ_mul_right, ← sumZ_shift (F := fun z => f (x z) * c s) (fun z => by show f (x (z + n)) * c s = _; rw [hp]) (-(s + 1))]
  rfl
include hp hs
/-- If all numbers are at least `a`, then replacing the numbers larger than `b` by `b` does not increase `2 * seqSum - W * ∑ x`, for `W ≤ b² - b + 2 a²`. -/
theorem cut_seq {a b : Nat} {W : Int} (ha : ∀ z, a ≤ x z) (hab : a ≤ b) (hb : b ≤ S) (hW : W ≤ (b : Int) * b - b + 2 * (a * a)) :
    2 * seqSum n S (fun z => min (x z) b) + W * (sumZ n (fun i => x i) - sumZ n fun i => min (x i) b) ≤ 2 * seqSum n S x := by
  let A : Nat → Int := fun s => if (s : Int) + 1 ≤ b then max ((b : Int) - (s + 1)) a else 0
  let B : Nat → Int := fun s => pp ((a : Int) - (s + 1))
  let e : Int → Int := fun z => z - min z b
  have h1 : sumZ n (fun i => sumZ S fun s => min (x (i - (s + 1))) b * pp (min (x i) b - (s + 1)) + e (x i) * A s + e (x (i - (s + 1))) * B s) ≤ seqSum n S x := by
    refine sumZ_le fun i _ => sumZ_le fun s _ => ?_
    have := step_le hs i (s + 1)
    exact cut_point (by omega) (Int.natCast_nonneg a) (by omega) (ha _) (ha _) (by rw [show (i : Int) - ((s + 1 : Nat) : Int) = i - (s + 1) by omega] at this; omega)
  have h2 : sumZ n (fun i => sumZ S fun s => min (x (i - (s + 1))) b * pp (min (x i) b - (s + 1)) + e (x i) * A s + e (x (i - (s + 1))) * B s) =
      seqSum n S (fun z => min (x z) b) + sumZ n (fun i => e (x i)) * sumZ S A + sumZ n (fun i => e (x i)) * sumZ S B := by
    rw [← sum_shifted hp e B, ← sumZ_mul_right]
    unfold seqSum
    rw [← sumZ_add, ← sumZ_add]
    refine sumZ_congr fun i _ => ?_
    rw [← sumZ_mul, ← sumZ_add, ← sumZ_add]
  have h3 := sum_cut a b S hab hb
  have h4 : sumZ n (fun i => e (x i)) = sumZ n (fun i => x i) - sumZ n fun i => min (x i) b := sumZ_sub n _ _
  have h5 : 0 ≤ sumZ n fun i => e (x i) := sumZ_nonneg fun i _ => by show 0 ≤ x i - min (x i) b; omega
  rw [← h4]
  have h6 := Int.mul_le_mul_of_nonneg_right hW h5
  have h7 : 2 * (sumZ n (fun i => e (x i)) * sumZ S A + sumZ n (fun i => e (x i)) * sumZ S B) = ((b : Int) * b - b + 2 * (a * a)) * sumZ n fun i => e (x i) := by
    rw [← h3]
    show _ = 2 * (sumZ S A + sumZ S B) * _
    grind
  omega
/-- If all numbers are at most `b`, then replacing the numbers smaller than `a` by `a` does not increase `2 * seqSum - W * ∑ x`, for `(a - 1) (4 b - a) ≤ W`. -/
theorem raise_seq {a b : Nat} {W : Int} (h0 : ∀ z, 0 ≤ x z) (hx : ∀ z, x z ≤ b) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (hW : ((a : Int) - 1) * (4 * b - a) ≤ W) :
    2 * seqSum n S (fun z => max (x z) a) ≤ 2 * seqSum n S x + W * (sumZ n (fun i => max (x i) a) - sumZ n fun i => x i) := by
  let A : Nat → Int := fun s => if (s : Int) + 1 < a then (b : Int) else 0
  let B : Nat → Int := fun s => min ((a : Int) - 1) (pp ((b : Int) - (s + 1)))
  let e : Int → Int := fun z => max z a - z
  have h1 : seqSum n S (fun z => max (x z) a) ≤ sumZ n (fun i => sumZ S fun s => x (i - (s + 1)) * pp (x i - (s + 1)) + e (x i) * A s + e (x (i - (s + 1))) * B s) := by
    refine sumZ_le fun i _ => sumZ_le fun s _ => ?_
    have := step_le hs i (s + 1)
    exact raise_point (by omega) (by omega) (h0 _) (hx _) (hx _) (by rw [show (i : Int) - ((s + 1 : Nat) : Int) = i - (s + 1) by omega] at this; omega)
  have h2 : sumZ n (fun i => sumZ S fun s => x (i - (s + 1)) * pp (x i - (s + 1)) + e (x i) * A s + e (x (i - (s + 1))) * B s) =
      seqSum n S x + sumZ n (fun i => e (x i)) * sumZ S A + sumZ n (fun i => e (x i)) * sumZ S B := by
    rw [← sum_shifted hp e B, ← sumZ_mul_right]
    unfold seqSum
    rw [← sumZ_add, ← sumZ_add]
    refine sumZ_congr fun i _ => ?_
    rw [← sumZ_mul, ← sumZ_add, ← sumZ_add]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = c + k + 1 := ⟨b - c - 1, by omega⟩
  have h3 : sumZ S A = (c : Int) * ((c + k + 1 : Nat) : Int) := by
    rw [sumZ_tail A (show c ≤ S by omega) fun i h1 _ => ite_eq_right (by omega), sumZ_congr (G := fun _ => ((c + k + 1 : Nat) : Int)) fun i hi => ite_eq_left (by omega), sumZ_const]
  have h4 : 2 * sumZ S B = 2 * ((c : Int) * (c + k)) - c * (c - 1) := by
    rw [← sum_raise c k S hb]
    congr 1
    exact sumZ_congr fun s _ => by show min (((c + 1 : Nat) : Int) - 1) _ = _; congr 1; omega
  have h5 : sumZ n (fun i => e (x i)) = sumZ n (fun i => max (x i) ((c + 1 : Nat) : Int)) - sumZ n fun i => x i := sumZ_sub n _ _
  have h6 : 0 ≤ sumZ n fun i => e (x i) := sumZ_nonneg fun i _ => by show 0 ≤ max (x i) _ - x i; omega
  rw [← h5]
  have h7 := Int.mul_le_mul_of_nonneg_right hW h6
  have h8 : 2 * (sumZ n (fun i => e (x i)) * sumZ S A + sumZ n (fun i => e (x i)) * sumZ S B) = (((c + 1 : Nat) : Int) - 1) * (4 * ((c + k + 1 : Nat) : Int) - ((c + 1 : Nat) : Int)) * sumZ n fun i => e (x i) := by
    rw [Int.mul_add, ← Int.mul_assoc 2, ← Int.mul_assoc 2, Int.mul_comm 2, Int.mul_assoc, Int.mul_assoc, h4, h3]
    grind
  omega
end

/-! ## Numbers close to `w` -/
/-- `1 + 2 + ... + k`, twice -/
theorem sum_upto : ∀ k : Nat, 2 * sumZ k (fun j => (j : Int) + 1) = k * (k + 1)
  | 0 => rfl
  | k + 1 => by
    have ih := sum_upto k
    show 2 * (sumZ k (fun j => (j : Int) + 1) + ((k : Int) + 1)) = _
    grind
/-- `0 + 1 + ... + (k - 1)`, twice, in decreasing order -/
theorem sum_down {k m : Nat} (h : k ≤ m) : 2 * sumZ m (fun j => pp ((k : Int) - (j + 1))) = k * (k - 1) := by
  have := sum_cut 0 k m (Nat.zero_le _) h
  have h1 : sumZ m (fun s => if (s : Int) + 1 ≤ k then max ((k : Int) - (s + 1)) (0 : Nat) else 0) = sumZ m fun j => pp ((k : Int) - (j + 1)) := by
    refine sumZ_congr fun j _ => ?_
    unfold pp
    split <;> split <;> omega
  have h2 : sumZ m (fun s => pp (((0 : Nat) : Int) - (s + 1))) = 0 := by
    rw [← sumZ_zero m]; exact sumZ_congr fun j _ => pp_of_nonpos (by omega)
  rw [h1, h2] at this
  grind
/-- the sum of the distances between `v` and the numbers between `v` and `w` -/
theorem sum_dist (V w S : Nat) (hV : V ≤ S) (hw : w ≤ S) :
    2 * sumZ S (fun s => if s < w then pp ((s : Int) + 1 - V) else pp ((V : Int) - (s + 1))) = ((V : Int) - w) * (V - w) - (V - w) := by
  obtain ⟨m, rfl⟩ : ∃ m, S = w + m := ⟨S - w, by omega⟩
  rw [sumZ_split, sumZ_congr (n := w) (G := fun s => pp ((s : Int) + 1 - V)) fun s hs => ite_eq_left hs,
    sumZ_congr (n := m) (G := fun j => pp ((V : Int) - w - (j + 1))) fun j _ => by rw [ite_eq_right (by omega)]; congr 1; omega]
  rcases Nat.le_total V w with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, w = V + k := ⟨w - V, by omega⟩
    rw [sumZ_split, sumZ_congr (n := V) (G := fun _ => 0) fun s hs => pp_of_nonpos (by omega), sumZ_zero,
      sumZ_congr (n := k) (G := fun j => (j : Int) + 1) fun j _ => by rw [pp_of_nonneg (by omega)]; omega,
      sumZ_congr (n := m) (G := fun _ => 0) fun j _ => pp_of_nonpos (by omega), sumZ_zero]
    have := sum_upto k
    grind
  · obtain ⟨k, rfl⟩ : ∃ k, V = w + k := ⟨V - w, by omega⟩
    rw [sumZ_congr (n := w) (G := fun _ => 0) fun s hs => pp_of_nonpos (by omega), sumZ_zero,
      sumZ_congr (n := m) (G := fun j => pp ((k : Int) - (j + 1))) fun j _ => by congr 1; omega]
    have := sum_down (show k ≤ m by omega)
    grind
/-- one term, compared with the same term without the positive part -/
theorem near_point {u v t a : Int} {P : Prop} [Decidable P] (hu : a ≤ u) :
    (if P then u * (v - t) else 0) + a * (if P then pp (t - v) else pp (v - t)) ≤ u * pp (v - t) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 : pp (v - t) = v - t + pp (t - v) := by unfold pp; split <;> split <;> omega
    have h2 := Int.mul_le_mul_of_nonneg_right hu (pp_nonneg (t - v))
    rw [h1, Int.mul_add]; omega
  · rw [ite_eq_right h, ite_eq_right h, Int.zero_add]
    exact Int.mul_le_mul_of_nonneg_right hu (pp_nonneg _)

section
variable {n S : Nat} {x : Int → Int} (hp : ∀ z, x (z + n) = x z)
/-- `∑ y i * y (i - r)` over one period -/
def corr (n : Nat) (y : Int → Int) (r : Int) : Int := sumZ n fun i => y i * y (i - r)
include hp
/-- The sum in terms of the differences `x i - w`. -/
theorem near_seq (w a : Nat) (ha : ∀ z, a ≤ x z) (hx : ∀ z, x z ≤ S) (hw : w ≤ S) :
    3 * (w * w) * sumZ n (fun i => x i) + 2 * sumZ w (fun s => corr n (fun z => x z - w) (s + 1)) + a * corr n (fun z => x z - w) 0 ≤
      2 * seqSum n S x + (2 * (w * w * w) + w * w) * n + (w + a) * sumZ n fun i => x i - w := by
  let y : Int → Int := fun z => x z - w
  let H : Int := sumZ n fun i => y i
  have hy : ∀ c, sumZ n (fun i => y (i - c)) = H := fun c => by
    have := sumZ_shift (F := y) (fun z => by show x (z + n) - w = x z - w; rw [hp]) (-c)
    exact this
  -- the sum for a fixed `i`
  have h1 : ∀ i : Int, 2 * sumZ w (fun s => x (i - (s + 1)) * (x i - (s + 1))) + a * (y i * y i - y i) ≤ 2 * sumZ S fun s => x (i - (s + 1)) * pp (x i - (s + 1)) := by
    intro i
    have k1 : sumZ S (fun s => (if s < w then x (i - (s + 1)) * (x i - (s + 1)) else 0) + a * (if s < w then pp ((s : Int) + 1 - x i) else pp (x i - (s + 1)))) ≤
        sumZ S fun s => x (i - (s + 1)) * pp (x i - (s + 1)) := sumZ_le fun s _ => near_point (ha _)
    rw [sumZ_add, sumZ_mul] at k1
    have k2 : sumZ S (fun s => if s < w then x (i - (s + 1)) * (x i - (s + 1)) else 0) = sumZ w fun s => x (i - (s + 1)) * (x i - (s + 1)) := by
      rw [sumZ_tail _ hw fun s h _ => ite_eq_right (by omega)]
      exact sumZ_congr fun s hs => ite_eq_left hs
    have k3 := ha i
    have k4 := hx i
    obtain ⟨V, hV⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x i by omega)
    have k5 := sum_dist V w S (by omega) hw
    rw [show ((V : Nat) : Int) = x i by rw [hV]] at k5
    rw [k2] at k1
    have k6 : (a : Int) * (2 * sumZ S fun s => if s < w then pp ((s : Int) + 1 - x i) else pp (x i - (s + 1))) = a * (y i * y i - y i) := by rw [k5]
    have k7 : (a : Int) * (2 * sumZ S fun s => if s < w then pp ((s : Int) + 1 - x i) else pp (x i - (s + 1))) = 2 * (a * sumZ S fun s => if s < w then pp ((s : Int) + 1 - x i) else pp (x i - (s + 1))) := by grind
    omega
  have h2 := sumZ_le (n := n) fun i _ => h1 i
  rw [sumZ_add, sumZ_mul, sumZ_mul, sumZ_mul, sumZ_sub] at h2
  -- the products for `s ≤ w`
  have h3 : sumZ n (fun i => sumZ w fun s => x (i - (s + 1)) * (x i - (s + 1))) = sumZ w fun s => (w * n * (w - (s + 1)) + w * H + H * (w - (s + 1))) + corr n y (s + 1) := by
    rw [sumZ_comm]
    refine sumZ_congr fun s _ => ?_
    rw [sumZ_congr (G := fun i : Nat => (w : Int) * (w - (s + 1)) + w * y i + (w - (s + 1)) * y (i - (s + 1)) + y i * y (i - (s + 1))) fun i _ => by
      show x (i - (s + 1)) * (x i - (s + 1)) = (w : Int) * (w - (s + 1)) + w * (x i - w) + (w - (s + 1)) * (x (i - (s + 1)) - w) + (x i - w) * (x (i - (s + 1)) - w)
      grind]
    rw [sumZ_add, sumZ_add, sumZ_add, sumZ_const, sumZ_mul, sumZ_mul, hy]
    show _ + corr n y (s + 1) = _
    grind
  have h4 : 2 * sumZ w (fun s => (w : Int) - (s + 1)) = w * (w - 1) := by
    rw [← sum_down (Nat.le_refl w)]
    congr 1
    exact sumZ_congr fun s hs => (pp_of_nonneg (by omega)).symm
  rw [h3, sumZ_add, sumZ_add, sumZ_add, sumZ_mul, sumZ_const, sumZ_mul] at h2
  have h5 : sumZ n (fun i => x i) = H + w * n := by
    show _ = sumZ n (fun i => x i - w) + _
    rw [sumZ_sub, sumZ_const]; grind
  have h6 : sumZ n (fun i => y i * y i) = corr n y 0 := sumZ_congr fun i _ => by show _ = y i * y (i - 0); rw [Int.sub_zero]
  rw [h6] at h2
  show 3 * (w * w) * _ + 2 * sumZ w (fun s => corr n y (s + 1)) + a * corr n y 0 ≤ 2 * seqSum n S x + _ + (w + a) * H
  rw [h5]
  show _ ≤ 2 * sumZ n (fun i => sumZ S fun s => x (i - (s + 1)) * pp (x i - (s + 1))) + _ + _
  have h7 : 2 * ((w : Int) * n * sumZ w (fun s => (w : Int) - (s + 1))) = w * n * (w * (w - 1)) := by rw [← h4]; grind
  have h8 : 2 * (H * sumZ w (fun s => (w : Int) - (s + 1))) = H * (w * (w - 1)) := by rw [← h4]; grind
  grind
end
end KPageCrossing.Intervals
