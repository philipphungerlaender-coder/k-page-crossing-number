import KPageCrossing.AllGraphs
import KPageCrossing.Graphs
/-! One page: every graph has at least `0.23 e³ / n² - 2 e² / n` crossings.
The product `x * y` is the number of pairs `(i, k)` with `i < x` and `k < y`. For the edges we count only the pairs in the set `i k ≤ 25`, and for two vertices at distance `j` only the pairs
with `i k > 25` and `(i + j) (k + j) ≤ 108`. Here `i`, `k` and `j` are measured in blocks of length `t`. -/
namespace KPageCrossing

/-! ## Symmetric sets of pairs -/
/-- the number of pairs `(i, k)` with `i < x` and `k < L` in a set, given by its indicator function -/
def points (L : Nat) (S : Nat → Nat → Nat) (x : Nat) : Nat := sumN x fun i => sumN L fun k => S i k

theorem points_pair {L : Nat} {S : Nat → Nat → Nat} (h1 : ∀ i k, S i k ≤ 1) (hs : ∀ i k, S i k = S k i) (hL : ∀ i k, L ≤ i → S i k = 0) (x y : Nat) :
    points L S x + points L S y ≤ x * y + points L S L := by
  have big : ∀ x, L ≤ x → points L S x = points L S L := by
    intro x hx
    obtain ⟨d, rfl⟩ : ∃ d, x = L + d := ⟨x - L, by omega⟩
    unfold points
    rw [sumN_split, sumN_congr (n := d) (G := fun _ => 0) fun i _ => ?_, sumN_zero, Nat.add_zero]
    rw [sumN_congr (n := L) (G := fun _ => 0) fun k _ => hL _ _ (by omega), sumN_zero]
  have small : ∀ x, points L S x ≤ x * L := by
    intro x
    rw [← sumN_const]
    refine sumN_le fun i _ => ?_
    have := sumN_le (n := L) (F := fun k => S i k) (G := fun _ => 1) fun k _ => h1 i k
    rw [sumN_const, Nat.mul_one] at this
    exact this
  rcases Nat.le_total L x with hx | hx
  · have := small y
    have := Nat.mul_le_mul_left y hx
    rw [big x hx, Nat.mul_comm x y]; omega
  rcases Nat.le_total L y with hy | hy
  · have := small x
    have := Nat.mul_le_mul_left x hy
    rw [big y hy]; omega
  · obtain ⟨d, hd⟩ : ∃ d, L = x + d := ⟨L - x, by omega⟩
    have e1 : points L S L = points L S x + sumN d fun i => sumN L fun k => S (x + i) k := by
      show sumN L _ = sumN x _ + _
      rw [← sumN_split (fun i => sumN L fun k => S i k) x d, ← hd]
    have e2 : points L S y = (sumN x fun i => sumN y fun k => S i k) + sumN d fun i => sumN y fun k => S (x + i) k := by
      rw [← sumN_split (fun i => sumN y fun k => S i k) x d, ← hd]
      unfold points
      rw [sumN_comm]
      exact sumN_congr fun i _ => sumN_congr fun k _ => hs _ _
    have h2 : (sumN x fun i => sumN y fun k => S i k) ≤ x * y := by
      rw [← sumN_const]
      refine sumN_le fun i _ => ?_
      have := sumN_le (n := y) (F := fun k => S i k) (G := fun _ => 1) fun k _ => h1 i k
      rw [sumN_const, Nat.mul_one] at this
      exact this
    have h3 : (sumN d fun i => sumN y fun k => S (x + i) k) ≤ sumN d fun i => sumN L fun k => S (x + i) k :=
      sumN_le fun i _ => sumN_mono (fun k => S (x + i) k) hy
    omega

/-! ## The two sets -/
/-- `i k ≤ 25`, where `i = I + 1` and `k = K + 1` -/
def inR (I K : Nat) : Nat := if (I + 1) * (K + 1) ≤ 25 then 1 else 0
/-- `i k > 25` and `(i + j) (k + j) ≤ 108`, where `i = I + 1`, `k = K + 1` and `j = J + 1` -/
def inE (J I K : Nat) : Nat := if 25 < (I + 1) * (K + 1) ∧ (I + J + 2) * (K + J + 2) ≤ 108 then 1 else 0
def rowR (I : Nat) : Nat := sumN 53 fun K => inR I K
def rowE (J I : Nat) : Nat := sumN 53 fun K => inE J I K

theorem inR_le (I K : Nat) : inR I K ≤ 1 := by unfold inR; split <;> decide
theorem inE_le (J I K : Nat) : inE J I K ≤ 1 := by unfold inE; split <;> decide
theorem inR_inE (J I K : Nat) : inR I K + inE J I K ≤ 1 := by
  unfold inR inE
  by_cases h : (I + 1) * (K + 1) ≤ 25
  · rw [ite_eq_left h, ite_eq_right (by omega)]; decide
  · rw [ite_eq_right h]; split <;> decide
theorem inR_symm (I K : Nat) : inR I K = inR K I := by unfold inR; rw [Nat.mul_comm]
theorem inE_symm (J I K : Nat) : inE J I K = inE J K I := by unfold inE; rw [Nat.mul_comm (I + 1), Nat.mul_comm (I + J + 2)]
theorem inR_zero {I : Nat} (h : 25 ≤ I) (K : Nat) : inR I K = 0 := by
  unfold inR
  refine ite_eq_right fun h1 => ?_
  have := Nat.mul_le_mul h (Nat.le_refl (K + 1))
  have e : (I + 1) * (K + 1) = I * (K + 1) + (K + 1) := Nat.succ_mul _ _
  omega
theorem inE_zero {J I : Nat} (h : 53 ≤ I + J) (K : Nat) : inE J I K = 0 := by
  unfold inE
  refine ite_eq_right fun h1 => ?_
  have h2 := Nat.mul_le_mul (show 55 ≤ I + J + 2 by omega) (show 2 ≤ K + J + 2 by omega)
  omega
theorem inE_late {J : Nat} (h : 5 ≤ J) (I K : Nat) : inE J I K = 0 := by
  unfold inE
  refine ite_eq_right fun h1 => ?_
  have h2 : (I + J + 2) * (K + J + 2) = (I + 1) * (K + 1) + (J + 1) * ((I + 1) + (K + 1)) + (J + 1) * (J + 1) := by grind
  have h3 := Nat.mul_le_mul (show 6 ≤ J + 1 by omega) (Nat.le_refl ((I + 1) + (K + 1)))
  have h4 := Nat.mul_le_mul (show 6 ≤ J + 1 by omega) (show 6 ≤ J + 1 by omega)
  have h5 : (I + 1) * (K + 1) ≤ 25 := by
    have h6 : (I + 1) + (K + 1) ≤ 7 := by omega
    have h7 : ∀ I, I < 6 → ∀ K, K < 6 → I + 1 + (K + 1) ≤ 7 → (I + 1) * (K + 1) ≤ 25 := by decide
    exact h7 I (by omega) K (by omega) h6
  omega

/-! ## The sum for one vertex -/
/-- the numbers of the pairs in the first set with `i ≤ c`, and in the second set with `i + j = c + 1` -/
def countA (c : Nat) : Nat := sumN c rowR + sumN c fun m => rowE m (c - 1 - m)
theorem rowR_zero {I : Nat} (h : 25 ≤ I) : rowR I = 0 := by
  unfold rowR; rw [sumN_congr (n := 53) (G := fun _ => 0) fun K _ => inR_zero h K, sumN_zero]
theorem rowE_zero {J I : Nat} (h : 53 ≤ I + J) : rowE J I = 0 := by
  unfold rowE; rw [sumN_congr (n := 53) (G := fun _ => 0) fun K _ => inE_zero h K, sumN_zero]
theorem rowE_late {J : Nat} (h : 5 ≤ J) (I : Nat) : rowE J I = 0 := by
  unfold rowE; rw [sumN_congr (n := 53) (G := fun _ => 0) fun K _ => inE_late h I K, sumN_zero]
theorem count_last {c : Nat} (h : 54 ≤ c) : countA c = 87 := by
  obtain ⟨d, rfl⟩ : ∃ d, c = 25 + d := ⟨c - 25, by omega⟩
  unfold countA
  rw [sumN_split rowR 25 d, sumN_congr (n := d) (G := fun _ => 0) fun i _ => rowR_zero (by omega), sumN_zero,
    sumN_congr (n := 25 + d) (G := fun _ => 0) fun m hm => rowE_zero (by omega), sumN_zero]
  decide +kernel
/-- the only numbers that have to be checked -/
theorem count_check : ∀ c, c < 56 → 87 * c ≤ sumN c countA + 155 := by decide +kernel
theorem count_sum (c : Nat) : 87 * c ≤ sumN c countA + 155 := by
  rcases Nat.lt_or_ge c 56 with h | h
  · exact count_check c h
  · obtain ⟨d, rfl⟩ : ∃ d, c = 55 + d := ⟨c - 55, by omega⟩
    have h1 := count_check 55 (by decide)
    rw [sumN_split countA 55 d, sumN_congr (n := d) (G := fun _ => 87) fun i _ => count_last (by omega), sumN_const]
    omega
theorem sum_rowR : sumN 53 rowR = 87 := by decide +kernel
theorem sum_rowE : (sumN 5 fun J => sumN 53 (rowE J)) = 428 := by decide +kernel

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
theorem cut_swap (A B : Nat) (G : Nat → Nat) (h : ∀ j, A ≤ j → G j = 0) : (sumN A fun j => if j < B then G j else 0) = sumN B G := by
  rw [← sumN_lt G B (A + B) (by omega), sumN_split, sumN_congr (n := B) (G := fun _ => 0) fun i _ => ?_, sumN_zero, Nat.add_zero]
  rw [h _ (by omega)]; split <;> rfl
/-- a sum over the pairs `(j, i)` with `i + j = c t + a - 1` -/
theorem diagonal_sum {t : Nat} (W : Nat → Nat → Nat) (c a b : Nat) (ht : a + b = t) (hb : 0 < b) :
    (sumN (c * t + a) fun j => W (j / t) ((c * t + a - 1 - j) / t)) = a * (sumN (c + 1) fun m => W m (c - m)) + b * sumN c fun m => W m (c - 1 - m) := by
  rw [sumN_split, sumN_blocks]
  have h1 : ∀ m, m < c → (sumN t fun r => W ((m * t + r) / t) ((c * t + a - 1 - (m * t + r)) / t)) = a * W m (c - m) + b * W m (c - 1 - m) := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, c = m + 1 + d := ⟨c - m - 1, by omega⟩
    have e1 : (m + 1 + d) * t = m * t + (d * t + t) := by rw [Nat.add_mul, Nat.succ_mul]; omega
    have e2 : (d + 1) * t = d * t + t := Nat.succ_mul _ _
    have h2 := sumN_split (fun r => W ((m * t + r) / t) (((m + 1 + d) * t + a - 1 - (m * t + r)) / t)) a b
    rw [ht] at h2
    rw [h2, show m + 1 + d - m = d + 1 by omega, show m + 1 + d - 1 - m = d by omega]
    congr 1
    · refine Eq.trans (sumN_congr fun r hr => ?_) (sumN_const a _)
      rw [block_index (by omega), show (m + 1 + d) * t + a - 1 - (m * t + r) = (d + 1) * t + (a - 1 - r) by omega, block_index (by omega)]
    · refine Eq.trans (sumN_congr fun r hr => ?_) (sumN_const b _)
      rw [block_index (by omega), show (m + 1 + d) * t + a - 1 - (m * t + (a + r)) = d * t + (t - 1 - r) by omega, block_index (by omega)]
  have h3 : (sumN a fun r => W ((c * t + r) / t) ((c * t + a - 1 - (c * t + r)) / t)) = a * W c (c - c) := by
    refine Eq.trans (sumN_congr fun r hr => ?_) (sumN_const a _)
    rw [block_index (by omega), show c * t + a - 1 - (c * t + r) = 0 * t + (a - 1 - r) by omega, block_index (by omega), Nat.sub_self]
  rw [sumN_congr h1, h3, sumN_add, sumN_mul, sumN_mul]
  simp only [sumN]
  rw [Nat.mul_add]; omega

/-! ## Blocks of length `t` -/
section
variable (t : Nat)
/-- the pairs of the first set and of the second set, for blocks of length `t` -/
def Rt (i k : Nat) : Nat := inR (i / t) (k / t)
def Et (j i k : Nat) : Nat := inE (j / t) (i / t) (k / t)
theorem points_R (x : Nat) : points (53 * t) (Rt t) x = sumN x fun i => t * rowR (i / t) :=
  sumN_congr fun i _ => by
    have := block_sum t 0 (Nat.zero_le _) (fun K => inR (i / t) K) 53
    rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero] at this
    exact this
theorem points_E (j x : Nat) : points (53 * t) (Et t j) x = sumN x fun i => t * rowE (j / t) (i / t) :=
  sumN_congr fun i _ => by
    have := block_sum t 0 (Nat.zero_le _) (fun K => inE (j / t) (i / t) K) 53
    rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero] at this
    exact this
theorem size_R : points (53 * t) (Rt t) (53 * t) = t * t * 87 := by
  have := block_sum t 0 (Nat.zero_le _) (fun I => t * rowR I) 53
  rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, sumN_mul 53, sum_rowR, ← Nat.mul_assoc] at this
  rw [points_R]; exact this
theorem size_E : (sumN (5 * t) fun j => points (53 * t) (Et t j) (53 * t)) = t * t * t * 428 := by
  have h1 : ∀ j, points (53 * t) (Et t j) (53 * t) = (fun J => t * t * sumN 53 (rowE J)) (j / t) := by
    intro j
    have := block_sum t 0 (Nat.zero_le _) (fun I => t * rowE (j / t) I) 53
    rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, sumN_mul 53, ← Nat.mul_assoc] at this
    rw [points_E]; exact this
  have := block_sum t 0 (Nat.zero_le _) (fun J => t * t * sumN 53 (rowE J)) 5
  rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, sumN_mul 5, sum_rowE, ← Nat.mul_assoc, ← Nat.mul_assoc] at this
  rw [sumN_congr fun j _ => h1 j]; exact this
/-- the sum for a vertex with `p` neighbours on one side -/
def vsum (p : Nat) : Nat := (sumN p fun x => points (53 * t) (Rt t) x) + sumN (5 * t) fun j => points (53 * t) (Et t j) (p - j - 1)
theorem vsum_step (c a b : Nat) (ht : a + b = t) (hb : 0 < b) : vsum t (c * t + a + 1) = vsum t (c * t + a) + t * (b * countA c + a * countA (c + 1)) := by
  have h1 : points (53 * t) (Rt t) (c * t + a) = t * (t * sumN c rowR + a * rowR c) := by
    rw [points_R, block_sum t a (by omega) (fun I => t * rowR I), sumN_mul]; grind
  have h2 : ∀ j, points (53 * t) (Et t j) (c * t + a + 1 - j - 1) = points (53 * t) (Et t j) (c * t + a - j - 1) + if j < c * t + a then t * rowE (j / t) ((c * t + a - 1 - j) / t) else 0 := by
    intro j
    rw [points_E, points_E]
    by_cases h : j < c * t + a
    · rw [ite_eq_left h, show c * t + a + 1 - j - 1 = (c * t + a - j - 1) + 1 by omega, show c * t + a - 1 - j = c * t + a - j - 1 by omega]; rfl
    · rw [ite_eq_right h, show c * t + a + 1 - j - 1 = 0 by omega, show c * t + a - j - 1 = 0 by omega]; rfl
  unfold vsum
  rw [show sumN (c * t + a + 1) (fun x => points (53 * t) (Rt t) x) = sumN (c * t + a) (fun x => points (53 * t) (Rt t) x) + points (53 * t) (Rt t) (c * t + a) from rfl, h1,
    sumN_congr fun j _ => h2 j, sumN_add, cut_swap (5 * t) (c * t + a) (fun j => t * rowE (j / t) ((c * t + a - 1 - j) / t)) fun j hj => by
      rw [rowE_late ((Nat.le_div_iff_mul_le (by omega)).2 hj), Nat.mul_zero], sumN_mul, diagonal_sum rowE c a b ht hb]
  unfold countA
  rw [show c + 1 - 1 = c from rfl, show sumN (c + 1) rowR = sumN c rowR + rowR c from rfl]
  generalize sumN c rowR = s
  generalize (sumN c fun m => rowE m (c - 1 - m)) = u
  generalize (sumN (c + 1) fun m => rowE m (c - m)) = v
  subst ht
  grind
end

/-- `155 + ∑ i < c, (countA i - 87)` -/
def slack (c : Nat) : Nat := sumN c countA + 155 - 87 * c
theorem slack_spec (c : Nat) : slack c + 87 * c = sumN c countA + 155 := by
  have := count_sum c; unfold slack; omega
theorem slack_step (c : Nat) : slack (c + 1) + 87 = slack c + countA c := by
  have h1 := slack_spec c
  have h2 := slack_spec (c + 1)
  simp only [sumN] at h2
  omega
theorem vsum_poly {T T' t c a b z0 z1 z2 A0 A1 : Nat} (ht : a + (b + 1) = t) (h0 : z1 + 87 = z0 + A0) (h1 : z2 + 87 = z1 + A1) (hT : T' = T + t * ((b + 1) * A0 + a * A1))
    (h : 2 * T + 87 * (t * t) + 223 * (t * t * t) + t * ((b + 1) * z1 + a * z2) =
      174 * (t * t) * (c * t + a) + t * (((b + 1) * (b + 1) + (b + 1)) * z0 + (a * a + (b + 1) * (b + 1) + 4 * (a * (b + 1)) + a) * z1 + a * a * z2)) :
    2 * T' + 87 * (t * t) + 223 * (t * t * t) + t * (b * z1 + (a + 1) * z2) =
      174 * (t * t) * (c * t + (a + 1)) + t * ((b * b + b) * z0 + ((a + 1) * (a + 1) + b * b + 4 * ((a + 1) * b) + (a + 1)) * z1 + (a + 1) * (a + 1) * z2) := by
  have e0 := congrArg (fun x => 2 * (t * (b + 1)) * x) h0
  have e1 := congrArg (fun x => 2 * (t * a) * x) h1
  have e2 : 2 * T' = 2 * T + (2 * (t * (b + 1)) * A0 + 2 * (t * a) * A1) := by rw [hT]; grind
  have e3 : 174 * (t * t) * (c * t + a) + t * (((b + 1) * (b + 1) + (b + 1)) * z0 + (a * a + (b + 1) * (b + 1) + 4 * (a * (b + 1)) + a) * z1 + a * a * z2) +
      (2 * (t * (b + 1)) * (z1 + 87) + 2 * (t * a) * (z2 + 87)) + t * (b * z1 + (a + 1) * z2) =
      174 * (t * t) * (c * t + (a + 1)) + t * ((b * b + b) * z0 + ((a + 1) * (a + 1) + b * b + 4 * ((a + 1) * b) + (a + 1)) * z1 + (a + 1) * (a + 1) * z2) +
      (2 * (t * (b + 1)) * z0 + 2 * (t * a) * z1) + t * ((b + 1) * z1 + a * z2) := by subst ht; grind
  rw [Nat.mul_add _ z0] at e0
  rw [Nat.mul_add _ z1] at e1
  omega
theorem vsum_main (t : Nat) : ∀ c a b, a + b = t → 2 * vsum t (c * t + a) + 87 * (t * t) + 223 * (t * t * t) + t * (b * slack (c + 1) + a * slack (c + 2)) =
    174 * (t * t) * (c * t + a) + t * ((b * b + b) * slack c + (a * a + b * b + 4 * (a * b) + a) * slack (c + 1) + a * a * slack (c + 2)) := by
  have step : ∀ c, 2 * vsum t (c * t) + 87 * (t * t) + 223 * (t * t * t) + t * (t * slack (c + 1)) = 174 * (t * t) * (c * t) + t * ((t * t + t) * slack c + t * t * slack (c + 1)) →
      ∀ a b, a + b = t → 2 * vsum t (c * t + a) + 87 * (t * t) + 223 * (t * t * t) + t * (b * slack (c + 1) + a * slack (c + 2)) =
        174 * (t * t) * (c * t + a) + t * ((b * b + b) * slack c + (a * a + b * b + 4 * (a * b) + a) * slack (c + 1) + a * a * slack (c + 2)) := by
    intro c h0 a
    induction a with
    | zero => intro b hb; rw [show b = t by omega]; simpa using h0
    | succ a ih => intro b hb; exact vsum_poly (by omega) (slack_step c) (slack_step (c + 1)) (vsum_step t c a (b + 1) (by omega) (by omega)) (ih (b + 1) (by omega))
  have start : ∀ c, 2 * vsum t (c * t) + 87 * (t * t) + 223 * (t * t * t) + t * (t * slack (c + 1)) = 174 * (t * t) * (c * t) + t * ((t * t + t) * slack c + t * t * slack (c + 1)) := by
    intro c
    induction c with
    | zero =>
      have h1 : vsum t (0 * t) = 0 := by
        unfold vsum
        rw [Nat.zero_mul, sumN_congr (n := 5 * t) (G := fun _ => 0) fun j _ => by rw [show 0 - j - 1 = 0 by omega]; rfl, sumN_zero]; rfl
      have h2 : slack 0 = 155 := by decide +kernel
      have h3 : slack 1 = 68 := by decide +kernel
      rw [h1, h2, h3]; grind
    | succ c ih =>
      have := step c ih t 0 (by omega)
      rw [show (c + 1) * t = c * t + t from Nat.succ_mul c t]
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at this
      rw [show c + 1 + 1 = c + 2 from rfl]
      exact this
  exact fun c a b h => step c (start c) a b h
/-- the bound for one vertex -/
theorem vsum_bound (t : Nat) (ht : 0 < t) (p : Nat) : 174 * (t * t) * p ≤ 2 * vsum t p + (87 * (t * t) + 223 * (t * t * t)) := by
  obtain ⟨c, a, ha, rfl⟩ : ∃ c a, a < t ∧ p = c * t + a := ⟨p / t, p % t, Nat.mod_lt _ ht, by rw [Nat.mul_comm]; exact (Nat.div_add_mod p t).symm⟩
  have h1 := vsum_main t c a (t - a) (by omega)
  have h2 := Nat.mul_le_mul_right (slack (c + 1)) (Nat.le_mul_self (t - a))
  have h3 := Nat.mul_le_mul_right (slack (c + 2)) (Nat.le_mul_self a)
  have h4 : (t - a) * slack (c + 1) + a * slack (c + 2) ≤ ((t - a) * (t - a) + (t - a)) * slack c + (a * a + (t - a) * (t - a) + 4 * (a * (t - a)) + a) * slack (c + 1) + a * a * slack (c + 2) := by
    rw [Nat.add_mul _ _ (slack (c + 1)), Nat.add_mul _ _ (slack (c + 1)), Nat.add_mul _ _ (slack (c + 1))]; omega
  have h5 := Nat.mul_le_mul_left t h4
  omega

/-! ## The bound for all graphs -/
theorem Rt_far (t : Nat) {i : Nat} (h : 53 * t ≤ i) (ht : 0 < t) (k : Nat) : Rt t i k = 0 := by
  have := (Nat.le_div_iff_mul_le ht).2 h
  exact inR_zero (by omega) _
theorem Et_far (t j : Nat) {i : Nat} (h : 53 * t ≤ i) (ht : 0 < t) (k : Nat) : Et t j i k = 0 := by
  exact inE_zero (Nat.le_trans ((Nat.le_div_iff_mul_le ht).2 h) (Nat.le_add_right _ _)) _
/-- Every graph on one page has at least `87 t² (e - n) - 651 t³ n` crossings, for every `t`. -/
theorem hyperbola_page {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n t : Nat) : 87 * (t * t) * t2 n g ≤ X g n + (87 * (t * t) + 651 * (t * t * t)) * n := by
  rcases Nat.eq_zero_or_pos t with h | ht
  · subst h; simp
  · have h1 := points_ordered hg n (points (53 * t) (Rt t)) (fun j => points (53 * t) (Et t j)) (fun j => points (53 * t) (Et t j) (53 * t))
      (points (53 * t) (Rt t) (53 * t)) (174 * (t * t)) (87 * (t * t) + 223 * (t * t * t)) (5 * t) (fun _ => rfl) (fun j i k hik => sumN_mono _ hik)
      (fun i k => points_pair (fun _ _ => inR_le _ _) (fun _ _ => inR_symm _ _) (fun _ _ h => Rt_far t h ht _) i k)
      (fun j i k => points_pair (fun _ _ => inE_le _ _ _) (fun _ _ => inE_symm _ _ _) (fun _ _ h => Et_far t j h ht _) i k)
      (fun j i k => by
        have h2 := points_pair (L := 53 * t) (S := fun i k => Rt t i k + Et t j i k) (fun _ _ => inR_inE _ _ _) (fun _ _ => by
          show inR _ _ + inE _ _ _ = inR _ _ + inE _ _ _
          rw [inR_symm, inE_symm]) (fun _ _ h => by
          show Rt t _ _ + Et t j _ _ = 0
          rw [Rt_far t h ht, Et_far t j h ht]) i k
        have h3 : ∀ x, points (53 * t) (fun i k => Rt t i k + Et t j i k) x = points (53 * t) (Rt t) x + points (53 * t) (Et t j) x := fun x => by
          unfold points; rw [← sumN_add]; exact sumN_congr fun _ _ => sumN_add _ _ _
        rw [h3, h3, h3] at h2
        omega)
      (vsum_bound t ht)
    rw [size_R, size_E] at h1
    have e1 : 174 * (t * t) * t2 n g = 87 * (t * t) * t2 n g + t * t * 87 * t2 n g := by grind
    have e2 : 87 * (t * t) + 223 * (t * t * t) + t * t * t * 428 = 87 * (t * t) + 651 * (t * t * t) := by omega
    rw [e2] at h1
    omega

/-! ## The best choice of `t` -/
set_option maxRecDepth 20000 in
/-- We take the integer `t` next to `2 A E / (3 B n)`, for `A = 87` and `B = 651`. -/
theorem next_t (n E x : Nat) (hn : 0 < n) (h : ∀ t, 87 * (t * t) * E ≤ x + 651 * (t * t * t) * n) :
    4 * (174 * 174 * 174) * (E * E * E) ≤ 1953 * 1953 * (n * n) * (24 * x + 522 * E + 1953 * n) := by
  obtain ⟨M, hM⟩ : ∃ M, M = 1953 * n := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (348 * E + M) / (2 * M) := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod (348 * E + M) (2 * M)
  have h2 := Nat.mod_lt (348 * E + M) (show 0 < 2 * M by omega)
  rw [← ht] at h1
  have h3 := h t
  -- now with signs
  have k1 : (2 * (M : Int)) * t ≤ 348 * E + M := by
    have : 2 * M * t ≤ 348 * E + M := by omega
    exact_mod_cast this
  have k2 : 348 * (E : Int) ≤ 2 * M * t + M := by
    have : 348 * E ≤ 2 * M * t + M := by omega
    exact_mod_cast this
  have k3 : 87 * ((t : Int) * t) * E ≤ x + 651 * (t * t * t) * n := by exact_mod_cast h3
  have k4 : (M : Int) = 1953 * n := by exact_mod_cast hM
  have k5 : (0 : Int) ≤ M := Int.natCast_nonneg _
  have k6 : (0 : Int) ≤ E := Int.natCast_nonneg _
  have k7 : (0 : Int) ≤ t := Int.natCast_nonneg _
  have goal : 4 * (174 * 174 * 174) * ((E : Int) * E * E) ≤ M * M * (24 * x + 522 * E + M) := by
    generalize (E : Int) = E at *
    generalize (M : Int) = M at *
    generalize (t : Int) = t at *
    generalize (x : Int) = x at *
    generalize (n : Int) = n at *
    -- `r = 174 E - M t`
    have a1 : 0 ≤ (M - 2 * (174 * E - M * t)) * (M + 2 * (174 * E - M * t)) * (174 * E + 2 * (M * t)) :=
      Int.mul_nonneg (Int.mul_nonneg (by grind) (by grind)) (Int.add_nonneg (by omega) (Int.mul_nonneg (by decide) (Int.mul_nonneg k5 k7)))
    have a2 : 0 ≤ M * M * (6 * (x + 651 * (t * t * t) * n - 87 * (t * t) * E)) := Int.mul_nonneg (Int.mul_nonneg k5 k5) (by omega)
    have a3 : 0 ≤ M * M * (M + 2 * (174 * E - M * t)) := Int.mul_nonneg (Int.mul_nonneg k5 k5) (by grind)
    have e : M * M * (24 * x + 522 * E + M) - 4 * (174 * 174 * 174) * (E * E * E) =
        (M - 2 * (174 * E - M * t)) * (M + 2 * (174 * E - M * t)) * (174 * E + 2 * (M * t)) + 4 * (M * M * (6 * (x + 651 * (t * t * t) * n - 87 * (t * t) * E))) + M * M * (M + 2 * (174 * E - M * t)) := by
      subst k4; grind
    omega
  have goal' : 4 * (174 * 174 * 174) * (E * E * E) ≤ M * M * (24 * x + 522 * E + M) := by exact_mod_cast goal
  rw [hM] at goal'
  have e : 1953 * n * (1953 * n) * (24 * x + 522 * E + 1953 * n) = 1953 * 1953 * (n * n) * (24 * x + 522 * E + 1953 * n) := by grind
  omega
theorem small_case {n y x : Nat} (hy : y ≤ 18 * n) (h : (2 * n + y) * y * (2 * n + 2 * y) ≤ 3 * ((2 * n) * (2 * n)) * x) :
    23 * ((2 * n + y) * (2 * n + y) * (2 * n + y)) ≤ 100 * (n * n) * x + 200 * n * ((2 * n + y) * (2 * n + y)) := by
  have h1 := Nat.mul_le_mul_left ((2 * n + y) * y) hy
  have e1 : (2 * n + y) * y * (2 * n + 2 * y) = 4 * (n * n * y) + 6 * (n * (y * y)) + 2 * (y * y * y) := by grind
  have e2 : 3 * ((2 * n) * (2 * n)) * x = 12 * (n * n * x) := by grind
  have e3 : 23 * ((2 * n + y) * (2 * n + y) * (2 * n + y)) = 184 * (n * n * n) + 276 * (n * n * y) + 138 * (n * (y * y)) + 23 * (y * y * y) := by grind
  have e4 : 100 * (n * n) * x + 200 * n * ((2 * n + y) * (2 * n + y)) = 100 * (n * n * x) + 800 * (n * n * n) + 800 * (n * n * y) + 200 * (n * (y * y)) := by grind
  have e5 : (2 * n + y) * y * y = 2 * (n * (y * y)) + y * y * y := by grind
  have e6 : (2 * n + y) * y * (18 * n) = 36 * (n * n * y) + 18 * (n * (y * y)) := by grind
  omega
theorem large_case {n y x : Nat} (h : 4 * (174 * 174 * 174) * ((19 * n + y) * (19 * n + y) * (19 * n + y)) ≤ 1953 * 1953 * (n * n) * (24 * x + 522 * (19 * n + y) + 1953 * n)) :
    23 * ((20 * n + y) * (20 * n + y) * (20 * n + y)) ≤ 100 * (n * n) * x + 200 * n * ((20 * n + y) * (20 * n + y)) := by
  have e1 : (19 * n + y) * (19 * n + y) * (19 * n + y) = 6859 * (n * n * n) + 1083 * (n * n * y) + 57 * (n * (y * y)) + y * y * y := by grind
  have e2 : (n * n) * (24 * x + 522 * (19 * n + y) + 1953 * n) = 24 * (n * n * x) + 11871 * (n * n * n) + 522 * (n * n * y) := by grind
  have e3 : (20 * n + y) * (20 * n + y) * (20 * n + y) = 8000 * (n * n * n) + 1200 * (n * n * y) + 60 * (n * (y * y)) + y * y * y := by grind
  have e4 : 100 * (n * n) * x + 200 * n * ((20 * n + y) * (20 * n + y)) = 100 * (n * n * x) + 80000 * (n * n * n) + 8000 * (n * n * y) + 200 * (n * (y * y)) := by grind
  rw [e1, Nat.mul_assoc (1953 * 1953), e2] at h
  rw [e3, e4]
  omega
/-- Every drawing on one page of a graph with `n` vertices and `e` edges has at least `0.23 e³ / n² - 2 e² / n` crossings. -/
theorem one_page_midrange {n : Nat} (D : GraphDrawing n 1) : 23 * (D.edges * D.edges * D.edges) ≤ 100 * (n * n) * D.crossings + 200 * n * (D.edges * D.edges) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : D.edges = 0 := rfl
    rw [this]; simp
  rcases Nat.lt_or_ge D.edges (2 * n) with h1 | h1
  · -- few edges
    have h2 := Nat.mul_le_mul_right (D.edges * D.edges) (Nat.le_of_lt h1)
    have e1 : D.edges * D.edges * D.edges = D.edges * (D.edges * D.edges) := Nat.mul_assoc _ _ _
    have e2 : 200 * n * (D.edges * D.edges) = 100 * (2 * n * (D.edges * D.edges)) := by grind
    omega
  rcases Nat.lt_or_ge D.edges (20 * n) with h2 | h2
  · -- the crossing lemma
    have h3 := crossing_lemma (Nat.le_refl 1) D h1
    rw [show (1 + 1) * n = 2 * n from rfl] at h3
    obtain ⟨y, hy⟩ : ∃ y, D.edges = 2 * n + y := ⟨D.edges - 2 * n, by omega⟩
    rw [hy, show 2 * n + y - 2 * n = y by omega, show 2 * (2 * n + y) - 2 * n = 2 * n + 2 * y by omega] at h3
    rw [hy]
    exact small_case (by omega) h3
  · -- many edges
    obtain ⟨y, hy⟩ : ∃ y, D.edges = 20 * n + y := ⟨D.edges - 20 * n, by omega⟩
    have h3 : ∀ t, 87 * (t * t) * (19 * n + y) ≤ D.crossings + 651 * (t * t * t) * n := by
      intro t
      have h4 : 87 * (t * t) * D.edges ≤ D.crossings + (87 * (t * t) + 651 * (t * t * t)) * n := by
        obtain ⟨s, s1, s2⟩ := sorted h0 D.pos D.pos_inj
        rw [ordered_edges D s s1 s2, ordered_crossings D s s1 s2, TG_pages]
        generalize hcol : (fun a b => code (D.page (s a) (s b))) = col at *
        have e1 : E col 1 n = t2 n (pg col 0) := by
          unfold E pg
          refine t2_congr fun a b _ _ => ?_
          by_cases h : col a b = 0
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
        have e2 : (sumN 1 fun p => X (pg col p) n) = X (pg col 0) n := Nat.zero_add _
        rw [e1, e2]
        exact hyperbola_page (pg_le col 0) n t
      rw [hy] at h4
      have e3 : 87 * (t * t) * (20 * n + y) = 87 * (t * t) * (19 * n + y) + 87 * (t * t) * n := by grind
      rw [Nat.add_mul] at h4
      omega
    rw [hy]
    exact large_case (next_t n (19 * n + y) D.crossings h0 h3)
end KPageCrossing
