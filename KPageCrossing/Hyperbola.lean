import KPageCrossing.AllGraphs
import KPageCrossing.Graphs
/-! One page: every graph has at least `0.24 e³ / n² - 2 e² / n` crossings.
The product `x * y` is the number of pairs `(i, k)` with `i < x` and `k < y`. For the edges we count only the pairs in a symmetric staircase, and for two vertices at distance `j` only the pairs
outside the staircase with `(i + j) (k + j) ≤ M`. Here `i`, `k` (from `0` on) and `j` (from `1` on) are measured in blocks of length `t`.
We use five staircases. The numbers that belong to a staircase are computed by the kernel of Lean, see `checkNumbers`. -/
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
/-- The rows of a symmetric staircase in a square of side `M`: row `i` consists of the pairs `(i, k)` with `k < r i`. -/
structure Staircase (M : Nat) (r : Nat → Nat) : Prop where
  symm : ∀ i k, k < r i → i < r k
  zero : ∀ i, M ≤ i → r i = 0

/-- the staircase -/
def inR (r : Nat → Nat) (I K : Nat) : Nat := if K < r I then 1 else 0
/-- the pairs outside the staircase with `(i + j) (k + j) ≤ M`, where `j = J + 1` -/
def inE (M : Nat) (r : Nat → Nat) (J I K : Nat) : Nat := if r I ≤ K ∧ (I + J + 1) * (K + J + 1) ≤ M then 1 else 0
/-- the number of pairs in row `I` of the second set -/
def rowE (M : Nat) (r : Nat → Nat) (J I : Nat) : Nat := M / (I + J + 1) - J - r I

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : (if p then 1 else 0) = if q then 1 else 0 := by
  by_cases h1 : p
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h.2 h2)]

section
variable {M : Nat} {r : Nat → Nat}
theorem Staircase.le (h : Staircase M r) (I : Nat) : r I ≤ M := by
  rcases Nat.lt_or_ge M (r I) with h1 | h1
  · have := h.symm I M h1
    rw [h.zero M (Nat.le_refl _)] at this
    omega
  · exact h1
theorem inR_le (I K : Nat) : inR r I K ≤ 1 := by unfold inR; split <;> decide
theorem inE_le (J I K : Nat) : inE M r J I K ≤ 1 := by unfold inE; split <;> decide
theorem inR_inE (J I K : Nat) : inR r I K + inE M r J I K ≤ 1 := by
  unfold inR inE
  by_cases h : K < r I
  · rw [ite_eq_left h, ite_eq_right (by omega)]; decide
  · rw [ite_eq_right h]; split <;> decide
theorem inR_symm (h : Staircase M r) (I K : Nat) : inR r I K = inR r K I := by
  unfold inR
  by_cases h1 : K < r I
  · rw [ite_eq_left h1, ite_eq_left (h.symm _ _ h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h.symm _ _ h2)]
theorem inE_symm (h : Staircase M r) (J I K : Nat) : inE M r J I K = inE M r J K I := by
  have h1 : r I ≤ K ↔ r K ≤ I := by
    constructor
    · intro h1
      rcases Nat.lt_or_ge I (r K) with h2 | h2
      · have := h.symm _ _ h2; omega
      · exact h2
    · intro h1
      rcases Nat.lt_or_ge K (r I) with h2 | h2
      · have := h.symm _ _ h2; omega
      · exact h2
  exact ite_iff (by rw [h1, Nat.mul_comm (I + J + 1)])
theorem inR_zero (h : Staircase M r) {I : Nat} (h1 : M ≤ I) (K : Nat) : inR r I K = 0 := by
  unfold inR; rw [h.zero I h1]; exact ite_eq_right (Nat.not_lt_zero _)
theorem inE_zero {J I : Nat} (h : M ≤ I + J) (K : Nat) : inE M r J I K = 0 := by
  unfold inE
  refine ite_eq_right fun h1 => ?_
  have h2 := Nat.mul_le_mul (show M + 1 ≤ I + J + 1 by omega) (show 1 ≤ K + J + 1 by omega)
  omega
theorem sumN_range (a b : Nat) : ∀ n, b ≤ n → (sumN n fun K => if a ≤ K ∧ K < b then 1 else 0) = b - a := by
  have h1 : ∀ n, (sumN n fun K => if a ≤ K ∧ K < b then 1 else 0) = min n b - a := by
    intro n
    induction n with
    | zero => show 0 = _; omega
    | succ n ih =>
      show sumN n _ + (if a ≤ n ∧ n < b then 1 else 0) = _
      rw [ih]; split <;> omega
  intro n hn
  rw [h1, Nat.min_eq_right hn]
theorem sum_inR (h : Staircase M r) (I : Nat) : (sumN M fun K => inR r I K) = r I := by
  have := sumN_range 0 (r I) M (h.le I)
  rw [Nat.sub_zero] at this
  rw [← this]
  exact sumN_congr fun K _ => by unfold inR; simp
theorem sum_inE (J I : Nat) : (sumN M fun K => inE M r J I K) = rowE M r J I := by
  have h1 : M / (I + J + 1) ≤ M := Nat.div_le_self _ _
  unfold rowE
  rw [← sumN_range (r I) (M / (I + J + 1) - J) M (by omega)]
  refine sumN_congr fun K _ => ?_
  have h2 : (I + J + 1) * (K + J + 1) ≤ M ↔ K < M / (I + J + 1) - J := by
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by omega)]; omega
  exact ite_iff (by rw [h2])
theorem rowE_zero {J I : Nat} (h : M ≤ I + J) : rowE M r J I = 0 := by
  rw [← sum_inE, sumN_congr (n := M) (G := fun _ => 0) fun K _ => inE_zero h K, sumN_zero]
end

/-! ## The sum for one vertex -/
/-- the number of pairs in the second set with `i + j = c`, for all `j` together -/
def countE (M : Nat) (r : Nat → Nat) (c : Nat) : Nat := sumN c fun m => rowE M r m (c - 1 - m)
/-- the number of pairs in the first set with `i < c`, and in the second set with `i + j = c` -/
def countA (M : Nat) (r : Nat → Nat) (c : Nat) : Nat := sumN c r + countE M r c
theorem countE_last {M : Nat} {r : Nat → Nat} {c : Nat} (h : M < c) : countE M r c = 0 := by
  unfold countE
  rw [sumN_congr (n := c) (G := fun _ => 0) fun m hm => rowE_zero (by omega), sumN_zero]
theorem sumN_last {M : Nat} {r : Nat → Nat} (h : Staircase M r) {c : Nat} (hc : M ≤ c) : sumN c r = sumN M r := by
  obtain ⟨d, rfl⟩ : ∃ d, c = M + d := ⟨c - M, by omega⟩
  rw [sumN_split, sumN_congr (n := d) (G := fun _ => 0) fun i _ => h.zero _ (by omega), sumN_zero, Nat.add_zero]
/-- the sum over a triangle, by rows and by diagonals -/
theorem sumN_triangle (G : Nat → Nat → Nat) : ∀ N, (sumN N fun J => sumN (N - J) (G J)) = sumN N fun c => sumN (c + 1) fun m => G m (c - m)
  | 0 => rfl
  | N + 1 => by
    have h1 : (sumN N fun J => sumN (N + 1 - J) (G J)) = (sumN N fun J => sumN (N - J) (G J)) + sumN N fun J => G J (N - J) := by
      rw [← sumN_add]
      refine sumN_congr fun J hJ => ?_
      rw [show N + 1 - J = (N - J) + 1 by omega]; rfl
    show (sumN N fun J => sumN (N + 1 - J) (G J)) + sumN (N + 1 - N) (G N) = (sumN N fun c => sumN (c + 1) fun m => G m (c - m)) + ((sumN N fun m => G m (N - m)) + G N (N - N))
    rw [h1, sumN_triangle G N, show N + 1 - N = 0 + 1 by omega, Nat.sub_self]
    simp only [sumN]
    omega
theorem sum_rowE (M : Nat) (r : Nat → Nat) : (sumN M fun J => sumN M (rowE M r J)) = sumN (M + 1) (countE M r) := by
  have h1 : (sumN M fun J => sumN M (rowE M r J)) = sumN M fun J => sumN (M - J) (rowE M r J) := by
    refine sumN_congr fun J hJ => ?_
    have := sumN_split (rowE M r J) (M - J) J
    rw [show M - J + J = M by omega] at this
    rw [this, sumN_congr (n := J) (G := fun _ => 0) fun i _ => rowE_zero (by omega), sumN_zero, Nat.add_zero]
  rw [h1, sumN_triangle, sumN_first]
  have h2 : countE M r 0 = 0 := rfl
  rw [h2, Nat.zero_add]
  exact sumN_congr fun c _ => sumN_congr fun m _ => by rw [show c + 1 - 1 - m = c - m by omega]

/-- The numbers that belong to a staircase: `L` is the number of pairs in the staircase, `L + d` bounds the sums of `L - countA i`, and `E` is the number of all pairs in the second sets. -/
structure Numbers (M L d E : Nat) (r : Nat → Nat) : Prop extends Staircase M r where
  size : sumN M r = L
  total : sumN (M + 1) (countE M r) = E
  count : ∀ c, L * c ≤ sumN c (countA M r) + (L + d)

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
/-- the case `a = 0` -/
theorem block_total (t : Nat) (H : Nat → Nat) (c : Nat) : sumN (c * t) (fun x => H (x / t)) = t * sumN c H := by
  have := block_sum t 0 (Nat.zero_le _) H c
  rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero] at this
  exact this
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
variable (M : Nat) (r : Nat → Nat) (t : Nat)
/-- the pairs of the first set and of the second set, for blocks of length `t` -/
def Rt (i k : Nat) : Nat := inR r (i / t) (k / t)
def Et (j i k : Nat) : Nat := inE M r (j / t) (i / t) (k / t)
variable {M r}
theorem points_R (h : Staircase M r) (x : Nat) : points (M * t) (Rt r t) x = sumN x fun i => t * r (i / t) :=
  sumN_congr fun i _ => by
    rw [← sum_inR h]; exact block_total t (fun K => inR r (i / t) K) M
theorem points_E (j x : Nat) : points (M * t) (Et M r t j) x = sumN x fun i => t * rowE M r (j / t) (i / t) :=
  sumN_congr fun i _ => by
    rw [← sum_inE]; exact block_total t (fun K => inE M r (j / t) (i / t) K) M
theorem size_R (h : Staircase M r) : points (M * t) (Rt r t) (M * t) = t * t * sumN M r := by
  rw [points_R t h, Nat.mul_assoc, ← sumN_mul]; exact block_total t (fun I => t * r I) M
theorem size_E : (sumN (M * t) fun j => points (M * t) (Et M r t j) (M * t)) = t * t * t * sumN (M + 1) (countE M r) := by
  have h1 : ∀ j, points (M * t) (Et M r t j) (M * t) = (fun J => t * t * sumN M (rowE M r J)) (j / t) := by
    intro j
    rw [points_E]
    show _ = t * t * sumN M (rowE M r (j / t))
    rw [Nat.mul_assoc, ← sumN_mul]; exact block_total t (fun I => t * rowE M r (j / t) I) M
  rw [sumN_congr fun j _ => h1 j, block_total t (fun J => t * t * sumN M (rowE M r J)) M, sumN_mul, sum_rowE]
  simp only [Nat.mul_assoc]
/-- the sum for a vertex with `p` neighbours on one side -/
def vsum (M : Nat) (r : Nat → Nat) (t p : Nat) : Nat := (sumN p fun x => points (M * t) (Rt r t) x) + sumN (M * t) fun j => points (M * t) (Et M r t j) (p - j - 1)
theorem vsum_step (h : Staircase M r) (c a b : Nat) (ht : a + b = t) (hb : 0 < b) :
    vsum M r t (c * t + a + 1) = vsum M r t (c * t + a) + t * (b * countA M r c + a * countA M r (c + 1)) := by
  have h1 : points (M * t) (Rt r t) (c * t + a) = t * (t * sumN c r + a * r c) := by
    rw [points_R t h, block_sum t a (by omega) (fun I => t * r I), sumN_mul]; grind
  have h2 : ∀ j, points (M * t) (Et M r t j) (c * t + a + 1 - j - 1) = points (M * t) (Et M r t j) (c * t + a - j - 1) + if j < c * t + a then t * rowE M r (j / t) ((c * t + a - 1 - j) / t) else 0 := by
    intro j
    rw [points_E, points_E]
    by_cases h : j < c * t + a
    · rw [ite_eq_left h, show c * t + a + 1 - j - 1 = (c * t + a - j - 1) + 1 by omega, show c * t + a - 1 - j = c * t + a - j - 1 by omega]; rfl
    · rw [ite_eq_right h, show c * t + a + 1 - j - 1 = 0 by omega, show c * t + a - j - 1 = 0 by omega]; rfl
  unfold vsum
  rw [show sumN (c * t + a + 1) (fun x => points (M * t) (Rt r t) x) = sumN (c * t + a) (fun x => points (M * t) (Rt r t) x) + points (M * t) (Rt r t) (c * t + a) from rfl, h1,
    sumN_congr fun j _ => h2 j, sumN_add, cut_swap (M * t) (c * t + a) (fun j => t * rowE M r (j / t) ((c * t + a - 1 - j) / t)) fun j hj => by
      rw [rowE_zero (Nat.le_trans ((Nat.le_div_iff_mul_le (by omega)).2 hj) (Nat.le_add_left _ _)), Nat.mul_zero], sumN_mul, diagonal_sum (rowE M r) c a b ht hb]
  unfold countA countE
  rw [show c + 1 - 1 = c from rfl, show sumN (c + 1) r = sumN c r + r c from rfl]
  generalize sumN c r = s
  generalize (sumN c fun m => rowE M r m (c - 1 - m)) = u
  generalize (sumN (c + 1) fun m => rowE M r m (c - m)) = v
  subst ht
  grind
end

section
variable {M L d E : Nat} {r : Nat → Nat}
/-- `L + d + ∑ i < c, (countA i - L)` -/
def slack (M L d : Nat) (r : Nat → Nat) (c : Nat) : Nat := sumN c (countA M r) + (L + d) - L * c
theorem slack_spec (h : Numbers M L d E r) (c : Nat) : slack M L d r c + L * c = sumN c (countA M r) + (L + d) := by
  have := h.count c; unfold slack; omega
theorem slack_step (h : Numbers M L d E r) (c : Nat) : slack M L d r (c + 1) + L = slack M L d r c + countA M r c := by
  have h1 := slack_spec h c
  have h2 := slack_spec h (c + 1)
  rw [Nat.mul_succ] at h2
  simp only [sumN] at h2
  omega
theorem vsum_poly {T T' t c a b z0 z1 z2 A0 A1 : Nat} (ht : a + (b + 1) = t) (h0 : z1 + L = z0 + A0) (h1 : z2 + L = z1 + A1) (hT : T' = T + t * ((b + 1) * A0 + a * A1))
    (h : 2 * T + L * (t * t) + (L + 2 * d) * (t * t * t) + t * ((b + 1) * z1 + a * z2) =
      2 * L * (t * t) * (c * t + a) + t * (((b + 1) * (b + 1) + (b + 1)) * z0 + (a * a + (b + 1) * (b + 1) + 4 * (a * (b + 1)) + a) * z1 + a * a * z2)) :
    2 * T' + L * (t * t) + (L + 2 * d) * (t * t * t) + t * (b * z1 + (a + 1) * z2) =
      2 * L * (t * t) * (c * t + (a + 1)) + t * ((b * b + b) * z0 + ((a + 1) * (a + 1) + b * b + 4 * ((a + 1) * b) + (a + 1)) * z1 + (a + 1) * (a + 1) * z2) := by
  have e0 := congrArg (fun x => 2 * (t * (b + 1)) * x) h0
  have e1 := congrArg (fun x => 2 * (t * a) * x) h1
  have e2 : 2 * T' = 2 * T + (2 * (t * (b + 1)) * A0 + 2 * (t * a) * A1) := by rw [hT]; grind
  have e3 : 2 * L * (t * t) * (c * t + a) + t * (((b + 1) * (b + 1) + (b + 1)) * z0 + (a * a + (b + 1) * (b + 1) + 4 * (a * (b + 1)) + a) * z1 + a * a * z2) +
      (2 * (t * (b + 1)) * (z1 + L) + 2 * (t * a) * (z2 + L)) + t * (b * z1 + (a + 1) * z2) =
      2 * L * (t * t) * (c * t + (a + 1)) + t * ((b * b + b) * z0 + ((a + 1) * (a + 1) + b * b + 4 * ((a + 1) * b) + (a + 1)) * z1 + (a + 1) * (a + 1) * z2) +
      (2 * (t * (b + 1)) * z0 + 2 * (t * a) * z1) + t * ((b + 1) * z1 + a * z2) := by subst ht; grind
  rw [Nat.mul_add _ z0] at e0
  rw [Nat.mul_add _ z1] at e1
  omega
theorem vsum_main (h : Numbers M L d E r) (t : Nat) : ∀ c a b, a + b = t →
    2 * vsum M r t (c * t + a) + L * (t * t) + (L + 2 * d) * (t * t * t) + t * (b * slack M L d r (c + 1) + a * slack M L d r (c + 2)) =
    2 * L * (t * t) * (c * t + a) + t * ((b * b + b) * slack M L d r c + (a * a + b * b + 4 * (a * b) + a) * slack M L d r (c + 1) + a * a * slack M L d r (c + 2)) := by
  have step : ∀ c, 2 * vsum M r t (c * t) + L * (t * t) + (L + 2 * d) * (t * t * t) + t * (t * slack M L d r (c + 1)) =
      2 * L * (t * t) * (c * t) + t * ((t * t + t) * slack M L d r c + t * t * slack M L d r (c + 1)) →
      ∀ a b, a + b = t → 2 * vsum M r t (c * t + a) + L * (t * t) + (L + 2 * d) * (t * t * t) + t * (b * slack M L d r (c + 1) + a * slack M L d r (c + 2)) =
        2 * L * (t * t) * (c * t + a) + t * ((b * b + b) * slack M L d r c + (a * a + b * b + 4 * (a * b) + a) * slack M L d r (c + 1) + a * a * slack M L d r (c + 2)) := by
    intro c h0 a
    induction a with
    | zero => intro b hb; rw [show b = t by omega]; simpa using h0
    | succ a ih => intro b hb; exact vsum_poly (by omega) (slack_step h c) (slack_step h (c + 1)) (vsum_step t h.toStaircase c a (b + 1) (by omega) (by omega)) (ih (b + 1) (by omega))
  have start : ∀ c, 2 * vsum M r t (c * t) + L * (t * t) + (L + 2 * d) * (t * t * t) + t * (t * slack M L d r (c + 1)) =
      2 * L * (t * t) * (c * t) + t * ((t * t + t) * slack M L d r c + t * t * slack M L d r (c + 1)) := by
    intro c
    induction c with
    | zero =>
      have h1 : vsum M r t (0 * t) = 0 := by
        unfold vsum
        rw [Nat.zero_mul, sumN_congr (n := M * t) (G := fun _ => 0) fun j _ => by rw [show 0 - j - 1 = 0 by omega]; rfl, sumN_zero]; rfl
      have h2 : slack M L d r 0 = L + d := by unfold slack; simp [sumN]
      have h3 : slack M L d r 1 = d := by
        have := slack_step h 0
        rw [h2, show countA M r 0 = 0 from rfl, Nat.zero_add] at this
        omega
      rw [h1, h2, Nat.zero_add 1, h3]; grind
    | succ c ih =>
      have := step c ih t 0 (by omega)
      rw [show (c + 1) * t = c * t + t from Nat.succ_mul c t]
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at this
      rw [show c + 1 + 1 = c + 2 from rfl]
      exact this
  exact fun c a b h => step c (start c) a b h
/-- the bound for one vertex -/
theorem vsum_bound (h : Numbers M L d E r) (t : Nat) (ht : 0 < t) (p : Nat) : 2 * L * (t * t) * p ≤ 2 * vsum M r t p + (L * (t * t) + (L + 2 * d) * (t * t * t)) := by
  obtain ⟨c, a, ha, rfl⟩ : ∃ c a, a < t ∧ p = c * t + a := ⟨p / t, p % t, Nat.mod_lt _ ht, by rw [Nat.mul_comm]; exact (Nat.div_add_mod p t).symm⟩
  have h1 := vsum_main h t c a (t - a) (by omega)
  have h2 := Nat.mul_le_mul_right (slack M L d r (c + 1)) (Nat.le_mul_self (t - a))
  have h3 := Nat.mul_le_mul_right (slack M L d r (c + 2)) (Nat.le_mul_self a)
  have h4 : (t - a) * slack M L d r (c + 1) + a * slack M L d r (c + 2) ≤
      ((t - a) * (t - a) + (t - a)) * slack M L d r c + (a * a + (t - a) * (t - a) + 4 * (a * (t - a)) + a) * slack M L d r (c + 1) + a * a * slack M L d r (c + 2) := by
    rw [Nat.add_mul _ _ (slack M L d r (c + 1)), Nat.add_mul _ _ (slack M L d r (c + 1)), Nat.add_mul _ _ (slack M L d r (c + 1))]; omega
  have h5 := Nat.mul_le_mul_left t h4
  omega

/-! ## The bound for all graphs -/
theorem Rt_far (h : Staircase M r) (t : Nat) {i : Nat} (hi : M * t ≤ i) (ht : 0 < t) (k : Nat) : Rt r t i k = 0 :=
  inR_zero h ((Nat.le_div_iff_mul_le ht).2 hi) _
theorem Et_far (t j : Nat) {i : Nat} (hi : M * t ≤ i) (ht : 0 < t) (k : Nat) : Et M r t j i k = 0 :=
  inE_zero (Nat.le_trans ((Nat.le_div_iff_mul_le ht).2 hi) (Nat.le_add_right _ _)) _
/-- Every graph on one page has at least `L t² (e - n) - (E + L + 2 d) t³ n` crossings, for every staircase and every `t`. -/
theorem hyperbola_page (h : Numbers M L d E r) {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n t : Nat) :
    L * (t * t) * t2 n g ≤ X g n + (L * (t * t) + (E + L + 2 * d) * (t * t * t)) * n := by
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0; simp
  · have hS := h.toStaircase
    have h1 := points_ordered hg n (points (M * t) (Rt r t)) (fun j => points (M * t) (Et M r t j)) (fun j => points (M * t) (Et M r t j) (M * t))
      (points (M * t) (Rt r t) (M * t)) (2 * L * (t * t)) (L * (t * t) + (L + 2 * d) * (t * t * t)) (M * t) (fun _ => rfl) (fun j i k hik => sumN_mono _ hik)
      (fun i k => points_pair (fun _ _ => inR_le _ _) (fun _ _ => inR_symm hS _ _) (fun _ _ h => Rt_far hS t h ht _) i k)
      (fun j i k => points_pair (fun _ _ => inE_le _ _ _) (fun _ _ => inE_symm hS _ _ _) (fun _ _ h => Et_far t j h ht _) i k)
      (fun j i k => by
        have h2 := points_pair (L := M * t) (S := fun i k => Rt r t i k + Et M r t j i k) (fun _ _ => inR_inE _ _ _) (fun _ _ => by
          show inR _ _ _ + inE _ _ _ _ _ = inR _ _ _ + inE _ _ _ _ _
          rw [inR_symm hS, inE_symm hS]) (fun _ _ h => by
          show Rt r t _ _ + Et M r t j _ _ = 0
          rw [Rt_far hS t h ht, Et_far t j h ht]) i k
        have h3 : ∀ x, points (M * t) (fun i k => Rt r t i k + Et M r t j i k) x = points (M * t) (Rt r t) x + points (M * t) (Et M r t j) x := fun x => by
          unfold points; rw [← sumN_add]; exact sumN_congr fun _ _ => sumN_add _ _ _
        rw [h3, h3, h3] at h2
        omega)
      (vsum_bound h t ht)
    rw [size_R t hS, size_E, h.size, h.total] at h1
    have e1 : 2 * L * (t * t) * t2 n g = L * (t * t) * t2 n g + t * t * L * t2 n g := by grind
    have e2 : L * (t * t) + (L + 2 * d) * (t * t * t) + t * t * t * E = L * (t * t) + (E + L + 2 * d) * (t * t * t) := by grind
    rw [e2] at h1
    omega
end

/-! ## The best choice of `t` -/
/-- We take the integer `t` next to `2 L e / (3 m n)`. -/
theorem next_t {L m n e x : Nat} (hm : 0 < m) (hn : 0 < n) (h : ∀ t, L * (t * t) * e ≤ x + m * (t * t * t) * n) :
    32 * (L * L * L) * (e * e * e) ≤ 9 * (m * m) * (n * n) * (24 * x + 6 * L * e + 3 * m * n) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * (m * n) := ⟨_, rfl⟩
  have hB0 : 0 < B := by have := Nat.mul_pos hm hn; omega
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * (L * e) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (2 * u + B) / (2 * B) := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod (2 * u + B) (2 * B)
  have h2 := Nat.mod_lt (2 * u + B) (show 0 < 2 * B by omega)
  rw [← ht] at h1
  have h3 := h t
  -- now with signs
  have k1 : (2 * (B : Int)) * t ≤ 2 * u + B := by
    have : 2 * B * t ≤ 2 * u + B := by omega
    exact_mod_cast this
  have k2 : 2 * (u : Int) ≤ 2 * B * t + B := by
    have : 2 * u ≤ 2 * B * t + B := by omega
    exact_mod_cast this
  have k3 : (L : Int) * (t * t) * e ≤ x + m * (t * t * t) * n := by exact_mod_cast h3
  have k4 : (B : Int) = 3 * (m * n) := by exact_mod_cast hB
  have k8 : (u : Int) = 2 * (L * e) := by exact_mod_cast hu
  have k5 : (0 : Int) ≤ B := Int.natCast_nonneg _
  have k6 : (0 : Int) ≤ u := Int.natCast_nonneg _
  have k7 : (0 : Int) ≤ t := Int.natCast_nonneg _
  have goal : 4 * ((u : Int) * u * u) ≤ B * B * (24 * x + 3 * u + B) := by
    generalize (u : Int) = u at *
    generalize (B : Int) = B at *
    generalize (t : Int) = t at *
    generalize (x : Int) = x at *
    generalize (e : Int) = e at *
    generalize (L : Int) = L at *
    generalize (m : Int) = m at *
    generalize (n : Int) = n at *
    have a1 : 0 ≤ (B - 2 * (u - B * t)) * (B + 2 * (u - B * t)) * (u + 2 * (B * t)) :=
      Int.mul_nonneg (Int.mul_nonneg (by grind) (by grind)) (Int.add_nonneg k6 (Int.mul_nonneg (by decide) (Int.mul_nonneg k5 k7)))
    have a2 : 0 ≤ B * B * (x + m * (t * t * t) * n - L * (t * t) * e) := Int.mul_nonneg (Int.mul_nonneg k5 k5) (by omega)
    have a3 : 0 ≤ B * B * (B + 2 * (u - B * t)) := Int.mul_nonneg (Int.mul_nonneg k5 k5) (by grind)
    have e3 : B * B * (24 * x + 3 * u + B) - 4 * (u * u * u) =
        (B - 2 * (u - B * t)) * (B + 2 * (u - B * t)) * (u + 2 * (B * t)) + 24 * (B * B * (x + m * (t * t * t) * n - L * (t * t) * e)) + B * B * (B + 2 * (u - B * t)) := by
      subst k4 k8; grind
    omega
  have goal' : 4 * (u * u * u) ≤ B * B * (24 * x + 3 * u + B) := by exact_mod_cast goal
  subst hB hu
  have e1 : 4 * (2 * (L * e) * (2 * (L * e)) * (2 * (L * e))) = 32 * (L * L * L) * (e * e * e) := by grind
  have e2 : 3 * (m * n) * (3 * (m * n)) * (24 * x + 3 * (2 * (L * e)) + 3 * (m * n)) = 9 * (m * m) * (n * n) * (24 * x + 6 * L * e + 3 * m * n) := by grind
  omega

/-! ## The numbers of a staircase, by computation -/
/-- row `i` of the staircase with the rows `l` -/
def row : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => row l i
theorem row_nil (i : Nat) : row [] i = 0 := by cases i <;> rfl
theorem row_far : ∀ (l : List Nat) (i : Nat), l.length ≤ i → row l i = 0
  | [], i, _ => row_nil i
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => row_far l i (Nat.le_of_succ_le_succ h)

/-- the rows do not increase -/
def decreasing : List Nat → Bool
  | [] => true
  | x :: l => Nat.ble (row l 0) x && decreasing l
/-- `i < r (r i - 1)` for all rows `r i ≠ 0`, beginning with row `i` -/
def conjugate (l : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => (Nat.beq x 0 || Nat.ble (i + 1) (row l (x - 1))) && conjugate l (i + 1) xs
theorem decreasing_spec : ∀ {l : List Nat}, decreasing l = true → ∀ i, row l (i + 1) ≤ row l i
  | [], _, i => by rw [row_nil]; exact Nat.zero_le _
  | x :: l, h, i => by
    unfold decreasing at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => exact Nat.le_of_ble_eq_true h.1
    | succ i => exact decreasing_spec h.2 i
theorem conjugate_spec {l : List Nat} : ∀ {xs : List Nat} {i : Nat}, conjugate l i xs = true → ∀ m, row xs m = 0 ∨ i + m < row l (row xs m - 1)
  | [], _, _, m => Or.inl (row_nil m)
  | x :: xs, i, h, m => by
    unfold conjugate at h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    cases m with
    | zero => exact h.1.imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true
    | succ m =>
      have := conjugate_spec h.2 m
      rw [show i + (m + 1) = i + 1 + m by omega]; exact this
theorem staircase_rows {M : Nat} {l : List Nat} (h1 : decreasing l = true) (h2 : conjugate l 0 l = true) (h3 : l.length ≤ M) : Staircase M (row l) where
  zero i hi := row_far l i (Nat.le_trans h3 hi)
  symm i k hk := by
    have h4 : ∀ d a, row l (a + d) ≤ row l a := by
      intro d a
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => exact Nat.le_trans (decreasing_spec h1 (a + d)) ih
    rcases conjugate_spec h2 i with h5 | h5
    · omega
    · have := h4 (row l i - 1 - k) k
      rw [show k + (row l i - 1 - k) = row l i - 1 by omega] at this
      omega

/-- `k a`, where the kernel of Lean computes `a` first -/
def force {α : Type} (a : Nat) (k : Nat → α) : α :=
  match a with
  | 0 => k 0
  | n + 1 => k (n + 1)
theorem force_eq {α : Type} (a : Nat) (k : Nat → α) : force a k = k a := by cases a <;> rfl
/-- the same for a list -/
def forceList {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: l, k => force x fun x => forceList l fun l => k (x :: l)
theorem forceList_eq {α : Type} : ∀ (l : List Nat) (k : List Nat → α), forceList l k = k l
  | [], _ => rfl
  | x :: l, k => by unfold forceList; rw [force_eq, forceList_eq l]
/-- `acc + ∑ m, (q - m - x m)` for the list `x` -/
def gain : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | x :: xs, q, acc =>
    match q with
    | 0 => acc
    | q + 1 => gain xs q (acc + (q + 1 - x))
/-- The state of the computation after the numbers `countA i` for `i < c`: `rev` contains the first `c` rows (the last one first) and `rest` the other rows, `pre` is the sum of the first `c` rows,
`s` is `L + d + ∑ i < c, (countA i - L)` and `e` is `∑ i < c, countE i`. The computation fails if `s` becomes negative. -/
inductive Sweep where
  | fail
  | after (c : Nat) (rest rev : List Nat) (pre s e : Nat)
/-- the next `f` numbers -/
def sweep (M L : Nat) : Nat → Sweep → Sweep
  | 0, st => st
  | _ + 1, .fail => .fail
  | f + 1, .after c rest rev pre s e =>
    force (gain rev (M / c) 0) fun a => force (s + pre + a) fun s1 => force (e + a) fun e1 => force (c + 1) fun c1 => force (s1 - L) fun s2 =>
      match Nat.ble L s1 with
      | false => .fail
      | true =>
        match rest with
        | [] => sweep M L f (.after c1 [] (0 :: rev) pre s2 e1)
        | x :: xs => force (pre + x) fun p1 => sweep M L f (.after c1 xs (x :: rev) p1 s2 e1)
/-- the next `100 n` numbers (in portions, because some kernels do not like long loops) -/
def sweeps (M L : Nat) : Nat → Sweep → Sweep
  | 0, st => st
  | n + 1, st =>
    match sweep M L 100 st with
    | .fail => .fail
    | .after c rest rev pre s e => sweeps M L n (.after c rest rev pre s e)
/-- the first `c` rows, the last one first -/
def firstRows (r : Nat → Nat) : Nat → List Nat
  | 0 => []
  | c + 1 => r c :: firstRows r c
theorem gain_spec (r : Nat → Nat) : ∀ c q acc, gain (firstRows r c) q acc = acc + sumN c fun m => q - m - r (c - 1 - m)
  | 0, q, acc => rfl
  | c + 1, 0, acc => by
    rw [sumN_congr (n := c + 1) (G := fun _ => 0) fun m _ => by omega, sumN_zero]; rfl
  | c + 1, q + 1, acc => by
    have h1 : (sumN (c + 1) fun m => q + 1 - m - r (c + 1 - 1 - m)) = (q + 1 - r c) + sumN c fun m => q - m - r (c - 1 - m) := by
      rw [sumN_first]
      congr 1
      refine sumN_congr fun m _ => ?_
      rw [show c + 1 - 1 - (m + 1) = c - 1 - m by omega]; omega
    show gain (firstRows r c) q (acc + (q + 1 - r c)) = _
    rw [gain_spec r c, h1]; omega
theorem gain_count (M : Nat) (r : Nat → Nat) (c : Nat) : gain (firstRows r c) (M / c) 0 = countE M r c := by
  rw [gain_spec, Nat.zero_add]
  refine sumN_congr fun m hm => ?_
  unfold rowE
  rw [show c - 1 - m + m + 1 = c by omega]
/-- the state is what it should be -/
def SweepGood (M L d : Nat) (r : Nat → Nat) : Sweep → Prop
  | .fail => True
  | .after c rest rev pre s e => (∀ i, r (c + i) = row rest i) ∧ rev = firstRows r c ∧ pre = sumN c r ∧ e = sumN c (countE M r) ∧ s + L * c = sumN c (countA M r) + (L + d) ∧
      ∀ j, j ≤ c → L * j ≤ sumN j (countA M r) + (L + d)
theorem sweep_good {M L d : Nat} {r : Nat → Nat} : ∀ f st, SweepGood M L d r st → SweepGood M L d r (sweep M L f st)
  | 0, _, h => h
  | _ + 1, .fail, _ => trivial
  | f + 1, .after c rest rev pre s e, ⟨h1, h2, h3, h4, h5, h6⟩ => by
    subst h2 h3 h4
    unfold sweep
    simp only [force_eq, gain_count]
    have h7 : ∀ s1, s1 = s + sumN c r + countE M r c → L ≤ s1 → s1 - L + L * (c + 1) = sumN (c + 1) (countA M r) + (L + d) ∧ ∀ j, j ≤ c + 1 → L * j ≤ sumN j (countA M r) + (L + d) := by
      intro s1 e1 e2
      have e3 : sumN (c + 1) (countA M r) = sumN c (countA M r) + (sumN c r + countE M r c) := rfl
      have e4 : L * (c + 1) = L * c + L := Nat.mul_succ _ _
      have e5 : s1 - L + L * (c + 1) = sumN (c + 1) (countA M r) + (L + d) := by omega
      refine ⟨e5, fun j hj => ?_⟩
      rcases Nat.lt_or_ge c j with h | h
      · rw [show j = c + 1 by omega]; omega
      · exact h6 j h
    split
    · trivial
    · rename_i hb
      obtain ⟨a1, a2⟩ := h7 _ rfl (Nat.le_of_ble_eq_true hb)
      have h0 : r c = row rest 0 := h1 0
      cases rest with
      | nil =>
        have h8 : r c = 0 := h0
        exact sweep_good f _ ⟨fun i => by rw [show c + 1 + i = c + (i + 1) by omega, h1, row_nil, row_nil], by rw [firstRows, h8],
          by show _ = sumN c r + r c; rw [h8, Nat.add_zero], rfl, a1, a2⟩
      | cons x xs =>
        have h8 : r c = x := h0
        exact sweep_good f _ ⟨fun i => by rw [show c + 1 + i = c + (i + 1) by omega, h1]; rfl, by rw [firstRows, h8],
          by show _ = sumN c r + r c; rw [h8], rfl, a1, a2⟩
theorem sweeps_good {M L d : Nat} {r : Nat → Nat} : ∀ n st, SweepGood M L d r st → SweepGood M L d r (sweeps M L n st)
  | 0, _, h => h
  | n + 1, st, h => by
    have h1 := sweep_good 100 st h
    unfold sweeps
    split
    · trivial
    · rename_i h2
      rw [h2] at h1
      exact sweeps_good n _ h1
/-- everything that has to be computed for the staircase with the rows `l` -/
def checkNumbers (M L d E : Nat) (l : List Nat) : Bool :=
  forceList l fun l => decreasing l && (conjugate l 0 l && (Nat.ble l.length M &&
    match sweeps M L (M / 100 + 1) (.after 0 l [] 0 (L + d) 0) with
    | .fail => false
    | .after c _ _ pre _ e => Nat.ble (M + 1) c && (Nat.beq pre L && Nat.beq e E)))
theorem checkNumbers_spec {M L d E : Nat} {l : List Nat} (h : checkNumbers M L d E l = true) : Numbers M L d E (row l) := by
  unfold checkNumbers at h
  rw [forceList_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS := staircase_rows h1 h2 (Nat.le_of_ble_eq_true h3)
  have h5 : SweepGood M L d (row l) (.after 0 l [] 0 (L + d) 0) :=
    ⟨fun i => by rw [Nat.zero_add], rfl, rfl, rfl, by simp [sumN], fun j hj => by rw [Nat.le_zero.1 hj]; exact Nat.zero_le _⟩
  have h6 := sweeps_good (M / 100 + 1) _ h5
  revert h4 h6
  generalize sweeps M L (M / 100 + 1) (.after 0 l [] 0 (L + d) 0) = st
  intro h4 h6
  cases st with
  | fail => exact absurd h4 Bool.false_ne_true
  | after c rest rev pre s e =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h4
    obtain ⟨_, _, b3, b4, _, b6⟩ := h6
    have hc := Nat.le_of_ble_eq_true h4.1
    have c1 : sumN M (row l) = L := by rw [← sumN_last hS (show M ≤ c by omega), ← b3]; exact Nat.eq_of_beq_eq_true h4.2.1
    have c2 : sumN (M + 1) (countE M (row l)) = E := by
      rw [← Nat.eq_of_beq_eq_true h4.2.2, b4]
      obtain ⟨k, rfl⟩ : ∃ k, c = M + 1 + k := ⟨c - (M + 1), by omega⟩
      rw [sumN_split (countE M (row l)) (M + 1) k, sumN_congr (n := k) (G := fun _ => 0) fun i _ => countE_last (by omega), sumN_zero]; rfl
    refine { toStaircase := hS, size := c1, total := c2, count := fun j => ?_ }
    rcases Nat.lt_or_ge c j with hj | hj
    · obtain ⟨k, rfl⟩ : ∃ k, j = c + k := ⟨j - c, by omega⟩
      have a4 := b6 c (Nat.le_refl _)
      rw [sumN_split, sumN_congr (n := k) (G := fun _ => L) fun i _ => ?_, sumN_const, Nat.mul_add, Nat.mul_comm k]
      · omega
      · show sumN (c + i) (row l) + countE M (row l) (c + i) = L
        rw [countE_last (by omega), sumN_last hS (by omega), c1, Nat.add_zero]
    · exact b6 j hj

/-- the largest `k ≤ k0` with `k = 0` or `(2 i + 1) (2 k - 1) (4 M + (i - (k - 1))²) ≤ 4 M²` -/
def walk (M i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (2 * i + 1) * (2 * k + 1) * (4 * M + (i - k + (k - i)) * (i - k + (k - i))) ≤ 4 * (M * M) then k + 1 else walk M i k
/-- the rows `i`, `i + 1`, …, where the row before has the length `k` -/
def nextRows (M : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, i, k => force (walk M i k) fun k => force (i + 1) fun i => k.max 1 :: nextRows M f i k
/-- The rows that we use: the first row and the first column have length `N`, and for `i, k > 0` the pair `(i, k)` belongs to the staircase if `(2 i + 1) (2 k + 1) (4 M + (i - k)²) ≤ 4 M²`. -/
def stairs (M N : Nat) : List Nat := N :: nextRows M (N - 1) 1 N

/-! ## The five staircases -/
theorem numbers_20 : Numbers 20 20 1 53 (row (stairs 20 9)) := checkNumbers_spec (by decide +kernel)
theorem numbers_148 : Numbers 148 148 12 1259 (row (stairs 148 37)) := checkNumbers_spec (by decide +kernel)
theorem numbers_767 : Numbers 767 766 60 15817 (row (stairs 767 118)) := checkNumbers_spec (by decide +kernel)
theorem numbers_2939 : Numbers 2939 2935 187 121696 (row (stairs 2939 296)) := checkNumbers_spec (by decide +kernel)
theorem numbers_15000 : Numbers 15000 15003 1231 1426241 (row (stairs 15000 895)) := checkNumbers_spec (by decide +kernel)

/-- the bound for a drawing -/
theorem staircase_drawing {M L d E : Nat} {r : Nat → Nat} (h : Numbers M L d E r) {n : Nat} (hn : 0 < n) (D : GraphDrawing n 1) {y : Nat} (hy : D.edges = y + n) (hE : 0 < E) :
    32 * (L * L * L) * (y * y * y) ≤ 9 * ((E + L + 2 * d) * (E + L + 2 * d)) * (n * n) * (24 * D.crossings + 6 * L * y + 3 * (E + L + 2 * d) * n) := by
  refine next_t (by omega) hn fun t => ?_
  have h4 : L * (t * t) * D.edges ≤ D.crossings + (L * (t * t) + (E + L + 2 * d) * (t * t * t)) * n := by
    obtain ⟨s, s1, s2⟩ := sorted hn D.pos D.pos_inj
    rw [ordered_edges D s s1 s2, ordered_crossings D s s1 s2, TG_pages]
    generalize hcol : (fun a b => code (D.page (s a) (s b))) = col at *
    have e1 : KPageCrossing.E col 1 n = t2 n (pg col 0) := by
      unfold KPageCrossing.E pg
      refine t2_congr fun a b _ _ => ?_
      by_cases h : col a b = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    have e2 : (sumN 1 fun p => X (pg col p) n) = X (pg col 0) n := Nat.zero_add _
    rw [e1, e2]
    exact hyperbola_page h (pg_le col 0) n t
  rw [hy] at h4
  have e3 : L * (t * t) * (y + n) = L * (t * t) * y + L * (t * t) * n := Nat.mul_add _ _ _
  rw [Nat.add_mul] at h4
  omega
/-! ## The constant `0.24` -/
theorem powers_below {n y lo : Nat} (h : lo * n ≤ y) : lo * (n * n * y) ≤ n * (y * y) ∧ lo * (n * n * n) ≤ n * n * y := by
  have a2 := Nat.mul_le_mul_right (n * y) h
  have a3 := Nat.mul_le_mul_right (n * n) h
  have e3 : lo * n * (n * y) = lo * (n * n * y) := by grind
  have e4 : y * (n * y) = n * (y * y) := by grind
  have e5 : lo * n * (n * n) = lo * (n * n * n) := by grind
  have e6 : y * (n * n) = n * n * y := by grind
  omega
/-- `(y - lo n) (hi n - y) ≥ 0`, multiplied by `y` and by `n` -/
theorem powers_between {n y lo hi : Nat} (h1 : lo * n ≤ y) (h2 : y ≤ hi * n) :
    y * y * y + lo * hi * (n * n * y) ≤ (lo + hi) * (n * (y * y)) ∧ n * (y * y) + lo * hi * (n * n * n) ≤ (lo + hi) * (n * n * y) := by
  obtain ⟨a, ha⟩ : ∃ a, y = lo * n + a := ⟨y - lo * n, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, hi * n = y + b := ⟨hi * n - y, by omega⟩
  have h3 : y * y + lo * n * (hi * n) + a * b = (lo * n + hi * n) * y := by rw [hb, ha]; grind
  have h4 : y * y + lo * n * (hi * n) ≤ (lo * n + hi * n) * y := by omega
  have a1 := Nat.mul_le_mul_right y h4
  have a2 := Nat.mul_le_mul_right n h4
  have e1 : (y * y + lo * n * (hi * n)) * y = y * y * y + lo * hi * (n * n * y) := by grind
  have e2 : (lo * n + hi * n) * y * y = (lo + hi) * (n * (y * y)) := by grind
  have e3 : (y * y + lo * n * (hi * n)) * n = n * (y * y) + lo * hi * (n * n * n) := by grind
  have e4 : (lo * n + hi * n) * y * n = (lo + hi) * (n * n * y) := by grind
  omega
theorem expand_powers (n y x L m : Nat) :
    9 * (m * m) * (n * n) * (24 * x + 6 * L * y + 3 * m * n) = 9 * (m * m) * (24 * (n * n * x) + 6 * L * (n * n * y) + 3 * m * (n * n * n)) ∧
    (y + n) * (y + n) * (y + n) = y * y * y + 3 * (n * (y * y)) + 3 * (n * n * y) + n * n * n ∧
    100 * (n * n) * x + 200 * n * ((y + n) * (y + n)) = 100 * (n * n * x) + 200 * (n * (y * y)) + 400 * (n * n * y) + 200 * (n * n * n) := by
  refine ⟨by grind, by grind, by grind⟩
/-- Every drawing on one page of a graph with `n` vertices and `e` edges has at least `0.24 e³ / n² - 2 e² / n` crossings. -/
theorem one_page_midrange {n : Nat} (D : GraphDrawing n 1) : 24 * (D.edges * D.edges * D.edges) ≤ 100 * (n * n) * D.crossings + 200 * n * (D.edges * D.edges) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : D.edges = 0 := rfl
    rw [this]; simp
  rcases Nat.lt_or_ge D.edges (8 * n) with h1 | h1
  · -- few edges
    have h2 := Nat.mul_le_mul_right (D.edges * D.edges) (Nat.le_of_lt h1)
    have e1 : D.edges * D.edges * D.edges = D.edges * (D.edges * D.edges) := Nat.mul_assoc _ _ _
    have e2 : 200 * n * (D.edges * D.edges) = 25 * (8 * n * (D.edges * D.edges)) := by grind
    omega
  obtain ⟨y, hy⟩ : ∃ y, D.edges = y + n := ⟨D.edges - n, by omega⟩
  rw [hy]
  generalize hx : D.crossings = x
  rcases Nat.lt_or_ge y (39 * n) with h2 | h2
  · have h3 := staircase_drawing numbers_20 h0 D hy (by decide)
    obtain ⟨a1, a2⟩ := powers_below (lo := 7) (n := n) (y := y) (by omega)
    obtain ⟨a3, a4⟩ := powers_between (lo := 7) (hi := 39) (n := n) (y := y) (by omega) (by omega)
    obtain ⟨e1, e2, e3⟩ := expand_powers n y x 20 (53 + 20 + 2 * 1)
    rw [hx, e1] at h3
    rw [e2, e3]
    omega
  rcases Nat.lt_or_ge y (199 * n) with h2' | h2'
  · have h3 := staircase_drawing numbers_148 h0 D hy (by decide)
    obtain ⟨a1, a2⟩ := powers_below (lo := 39) (n := n) (y := y) (by omega)
    obtain ⟨a3, a4⟩ := powers_between (lo := 39) (hi := 199) (n := n) (y := y) (by omega) (by omega)
    obtain ⟨e1, e2, e3⟩ := expand_powers n y x 148 (1259 + 148 + 2 * 12)
    rw [hx, e1] at h3
    rw [e2, e3]
    omega
  rcases Nat.lt_or_ge y (749 * n) with h2'' | h2''
  · have h3 := staircase_drawing numbers_767 h0 D hy (by decide)
    obtain ⟨a1, a2⟩ := powers_below (lo := 199) (n := n) (y := y) (by omega)
    obtain ⟨a3, a4⟩ := powers_between (lo := 199) (hi := 749) (n := n) (y := y) (by omega) (by omega)
    obtain ⟨e1, e2, e3⟩ := expand_powers n y x 766 (15817 + 766 + 2 * 60)
    rw [hx, e1] at h3
    rw [e2, e3]
    omega
  rcases Nat.lt_or_ge y (3199 * n) with h2''' | h2'''
  · have h3 := staircase_drawing numbers_2939 h0 D hy (by decide)
    obtain ⟨a1, a2⟩ := powers_below (lo := 749) (n := n) (y := y) (by omega)
    obtain ⟨a3, a4⟩ := powers_between (lo := 749) (hi := 3199) (n := n) (y := y) (by omega) (by omega)
    obtain ⟨e1, e2, e3⟩ := expand_powers n y x 2935 (121696 + 2935 + 2 * 187)
    rw [hx, e1] at h3
    rw [e2, e3]
    omega
  · have h3 := staircase_drawing numbers_15000 h0 D hy (by decide)
    obtain ⟨a1, a2⟩ := powers_below (lo := 3199) (n := n) (y := y) (by omega)
    obtain ⟨e1, e2, e3⟩ := expand_powers n y x 15003 (1426241 + 15003 + 2 * 1231)
    rw [hx, e1] at h3
    rw [e2, e3]
    omega
end KPageCrossing
