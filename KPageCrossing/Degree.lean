import KPageCrossing.Ladder
/-! One page: a bound for graphs with maximum degree at most `4 w + 1`. The ladders show that it is sharp up to a constant that depends only on `w`. -/
namespace KPageCrossing

/-! ## One pair of vertices -/
theorem sq_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := Nat.mul_le_mul h h
/-- `t ↦ max (t - d) 0 ^ 2` is convex -/
theorem sq_convex (d a b h : Nat) : (a + b - d) * (a + b - d) + (a + h - d) * (a + h - d) ≤ (a + b + h - d) * (a + b + h - d) + (a - d) * (a - d) := by
  rcases Nat.le_total d a with h1 | h1
  · obtain ⟨c, rfl⟩ : ∃ c, a = d + c := ⟨a - d, by omega⟩
    rw [show d + c + b - d = c + b by omega, show d + c + h - d = c + h by omega, show d + c + b + h - d = c + b + h by omega, show d + c - d = c by omega]
    have : (c + b + h) * (c + b + h) + c * c = (c + b) * (c + b) + (c + h) * (c + h) + 2 * (b * h) := by grind
    omega
  · have h2 : (a + b - d) + (a + h - d) ≤ a + b + h - d := by omega
    have h3 := sq_le h2
    have h4 : ((a + b - d) + (a + h - d)) * ((a + b - d) + (a + h - d)) = (a + b - d) * (a + b - d) + (a + h - d) * (a + h - d) + 2 * ((a + b - d) * (a + h - d)) := by grind
    omega
theorem mono_bound (d x y P Q : Nat) (hx : P ≤ x) (hy : Q ≤ y) :
    (P + Q - d) * (P + Q - d) + (x - d) * (x - d) + (y - d) * (y - d) ≤ (x + y - d) * (x + y - d) + (P - d) * (P - d) + (Q - d) * (Q - d) := by
  have h1 := sq_convex d P Q (x - P)
  have h2 := sq_convex d Q x (y - Q)
  rw [show P + (x - P) = x by omega, show P + Q + (x - P) = Q + x by omega] at h1
  rw [show Q + (y - Q) = y by omega, show Q + x + (y - Q) = x + y by omega] at h2
  omega
/-- two vertices that are not adjacent -/
theorem no_edge (d x y : Nat) : (x + y - d) * (x + y - d) ≤ 2 * (x * y) + (x - d) * (x - d) + (y - d) * (y - d) := by
  rcases Nat.le_total d x with h1 | h1 <;> rcases Nat.le_total d y with h2 | h2
  · obtain ⟨a, rfl⟩ : ∃ a, x = d + a := ⟨x - d, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = d + b := ⟨y - d, by omega⟩
    rw [show d + a + (d + b) - d = d + a + b by omega, show d + a - d = a by omega, show d + b - d = b by omega]
    have : 2 * ((d + a) * (d + b)) + a * a + b * b = (d + a + b) * (d + a + b) + d * d := by grind
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, x = d + a := ⟨x - d, by omega⟩
    rw [show d + a + y - d = a + y by omega, show d + a - d = a by omega, show y - d = 0 by omega]
    have : 2 * ((d + a) * y) + a * a = (a + y) * (a + y) + (2 * (d * y) - y * y) := by
      have := Nat.mul_le_mul_right y h2
      have e : (a + y) * (a + y) = a * a + 2 * (a * y) + y * y := by grind
      have e' : 2 * ((d + a) * y) = 2 * (d * y) + 2 * (a * y) := by grind
      omega
    omega
  · obtain ⟨b, rfl⟩ : ∃ b, y = d + b := ⟨y - d, by omega⟩
    rw [show x + (d + b) - d = x + b by omega, show d + b - d = b by omega, show x - d = 0 by omega]
    have := Nat.mul_le_mul_right x h1
    have e : (x + b) * (x + b) = b * b + 2 * (x * b) + x * x := by grind
    have e' : 2 * (x * (d + b)) = 2 * (d * x) + 2 * (x * b) := by grind
    omega
  · have : (x + y - d) * (x + y - d) ≤ x * y := Nat.mul_le_mul (by omega) (by omega)
    omega
/-- two adjacent vertices -/
theorem edge (d x y : Nat) : d * d + (x + y - d) * (x + y - d) ≤ 2 * (x * y) + ((d - x) * (d - x) + (d - y) * (d - y)) + (x - d) * (x - d) + (y - d) * (y - d) := by
  rcases Nat.le_total d x with h1 | h1 <;> rcases Nat.le_total d y with h2 | h2
  · obtain ⟨a, rfl⟩ : ∃ a, x = d + a := ⟨x - d, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = d + b := ⟨y - d, by omega⟩
    rw [show d + a + (d + b) - d = d + a + b by omega, show d + a - d = a by omega, show d + b - d = b by omega, show d - (d + a) = 0 by omega, show d - (d + b) = 0 by omega]
    grind
  · obtain ⟨a, rfl⟩ : ∃ a, x = d + a := ⟨x - d, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, d = y + c := ⟨d - y, by omega⟩
    rw [show y + c + a + y - (y + c) = a + y by omega, show y + c + a - (y + c) = a by omega, show y - (y + c) = 0 by omega, show y + c - (y + c + a) = 0 by omega, show y + c - y = c by omega]
    grind
  · obtain ⟨b, rfl⟩ : ∃ b, y = d + b := ⟨y - d, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, d = x + c := ⟨d - x, by omega⟩
    rw [show x + (x + c + b) - (x + c) = x + b by omega, show x + c + b - (x + c) = b by omega, show x - (x + c) = 0 by omega, show x + c - (x + c + b) = 0 by omega, show x + c - x = c by omega]
    grind
  · rw [show x - d = 0 by omega, show y - d = 0 by omega]
    rcases Nat.le_total d (x + y) with h3 | h3
    · obtain ⟨a, ha⟩ : ∃ a, d = x + a := ⟨d - x, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, d = y + b := ⟨d - y, by omega⟩
      obtain ⟨z, hz⟩ : ∃ z, x + y = d + z := ⟨x + y - d, by omega⟩
      have hx : x = b + z := by omega
      have hy : y = a + z := by omega
      have hd : d = a + b + z := by omega
      subst hx hy
      rw [show b + z + (a + z) - d = z by omega, show d - (b + z) = a by omega, show d - (a + z) = b by omega, hd]
      grind
    · obtain ⟨t, rfl⟩ : ∃ t, d = x + y + t := ⟨d - (x + y), by omega⟩
      rw [show x + y - (x + y + t) = 0 by omega, show x + y + t - x = y + t by omega, show x + y + t - y = x + t by omega]
      have : 2 * (x * y) + ((y + t) * (y + t) + (x + t) * (x + t)) = (x + y + t) * (x + y + t) + t * t := by grind
      omega
/-- the inequality for two vertices at distance `j`; `P` and `Q` are the numbers of neighbours of the first one to the right and of the second one to the left -/
theorem pair_bound (d x y P Q j g : Nat) (hg : g ≤ 1) (hx : P ≤ x + j) (hy : Q ≤ y + j) :
    g * (d * d) + (P + Q - (2 * j + d)) * (P + Q - (2 * j + d)) ≤
      2 * (x * y) + g * ((d - x) * (d - x) + (d - y) * (d - y)) + ((P - (j + d)) * (P - (j + d)) + (Q - (j + d)) * (Q - (j + d))) := by
  have h1 := mono_bound d x y (P - j) (Q - j) (by omega) (by omega)
  have h2 : (P + Q - (2 * j + d)) * (P + Q - (2 * j + d)) ≤ (P - j + (Q - j) - d) * (P - j + (Q - j) - d) := sq_le (by omega)
  rw [show P - (j + d) = P - j - d by omega, show Q - (j + d) = Q - j - d by omega]
  rcases bit_cases hg with h | h
  · rw [h, Nat.zero_mul, Nat.zero_mul]
    have h3 := no_edge d x y
    omega
  · rw [h, Nat.one_mul, Nat.one_mul]
    have h3 := edge d x y
    omega

/-! ## Sums over the neighbours of a vertex -/
/-- the numbers `ones before j`, for the ones of a sequence, are `0, 1, 2, …` -/
theorem ranks_col (f : Nat → Nat) (s : Nat → Nat) (hs : ∀ j, s j ≤ 1) : ∀ l, sumN l (fun j => s j * f (sumN j s)) = sumN (sumN l s) f
  | 0 => rfl
  | l + 1 => by
    simp only [sumN]
    rw [ranks_col f s hs l]
    rcases bit_cases (hs l) with h | h
    · rw [h, Nat.zero_mul]; rfl
    · rw [h, Nat.one_mul]; rfl
/-- the same for the numbers `ones behind j` -/
theorem ranks_row (f : Nat → Nat) : ∀ (l : Nat) (s : Nat → Nat), (∀ j, s j ≤ 1) → sumN l (fun j => s j * f (sumN (l - 1 - j) fun t => s (j + 1 + t))) = sumN (sumN l s) f
  | 0, _, _ => rfl
  | l + 1, s, hs => by
    have ih := ranks_row f l (fun j => s (j + 1)) fun j => hs _
    rw [sumN_first, sumN_first s, show l + 1 - 1 - 0 = l by omega]
    have e1 : sumN l (fun j => s (j + 1) * f (sumN (l + 1 - 1 - (j + 1)) fun t => s (j + 1 + 1 + t))) = sumN l fun j => s (j + 1) * f (sumN (l - 1 - j) fun t => s (j + 1 + t + 1)) := by
      refine sumN_congr fun j _ => ?_
      rw [show l + 1 - 1 - (j + 1) = l - 1 - j by omega]
      congr 2
      exact sumN_congr fun t _ => by congr 1; omega
    have e2 : (sumN l fun t => s (0 + 1 + t)) = sumN l fun t => s (t + 1) := sumN_congr fun t _ => by congr 1; omega
    rw [e1, ih, e2]
    rcases bit_cases (hs 0) with h | h
    · rw [h, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    · rw [h, Nat.one_mul, Nat.add_comm 1, Nat.add_comm]; rfl

section
variable (g : Nat → Nat → Nat) (n : Nat)
/-- number of neighbours of `a` to the right -/
def rp (a : Nat) : Nat := R g n a a
/-- number of neighbours of `b` to the left -/
def lp (b : Nat) : Nat := U g b b
theorem edges_right : t2 n g = sumN n (rp g n) := by
  rw [t2_rows]; rfl
theorem edges_left : t2 n g = sumN n (lp g) := rfl
variable {g}
variable (hg : ∀ a b, g a b ≤ 1)
include hg
theorem rp_near {a b : Nat} (hab : a < b) (hb : b < n) : rp g n a ≤ R g n a b + (b - a) := by
  unfold rp R
  have h1 := sumN_split (fun j => g a (a + 1 + j)) (b - a) (n - 1 - b)
  rw [show b - a + (n - 1 - b) = n - 1 - a by omega] at h1
  have h2 := sumN_le (n := b - a) (F := fun j => g a (a + 1 + j)) (G := fun _ => 1) fun j _ => hg _ _
  rw [sumN_const, Nat.mul_one] at h2
  have h3 : sumN (n - 1 - b) (fun i => g a (a + 1 + (b - a + i))) = sumN (n - 1 - b) fun j => g a (b + 1 + j) := sumN_congr fun i _ => by congr 1; omega
  omega
theorem lp_near {a b : Nat} (hab : a < b) : lp g b ≤ U g a b + (b - a) := by
  unfold lp U
  have h1 := sumN_split (fun r => g r b) a (b - a)
  rw [show a + (b - a) = b by omega] at h1
  have h2 := sumN_le (n := b - a) (F := fun i => g (a + i) b) (G := fun _ => 1) fun j _ => hg _ _
  rw [sumN_const, Nat.mul_one] at h2
  omega
theorem row_ranks (f : Nat → Nat) : t2 n (fun a b => g a b * f (R g n a b)) = sumN n fun a => sumN (rp g n a) f := by
  rw [t2_rows]
  refine sumN_congr fun a _ => ?_
  have h := ranks_row f (n - 1 - a) (fun j => g a (a + 1 + j)) fun _ => hg _ _
  unfold rp
  show _ = sumN (sumN (n - 1 - a) fun j => g a (a + 1 + j)) f
  rw [← h]
  refine sumN_congr fun j _ => ?_
  congr 2
  unfold R
  rw [show n - 1 - (a + 1 + j) = n - 1 - a - 1 - j by omega]
  exact sumN_congr fun t _ => by congr 1; omega
theorem col_ranks (f : Nat → Nat) : t2 n (fun a b => g a b * f (U g a b)) = sumN n fun b => sumN (lp g b) f :=
  sumN_congr fun b _ => ranks_col f (fun a => g a b) (fun _ => hg _ _) b
end

/-! ## Sums over the pairs of vertices with a small distance -/
theorem near_sum (w n : Nat) (F : Nat → Nat → Nat) : t2 n (fun a b => if b - a ≤ w then F (b - a - 1) a else 0) = sumN w fun i => sumN (n - 1 - i) fun a => F i a := by
  rw [t2_rows]
  have h1 : ∀ a, a < n → (sumN (n - 1 - a) fun j => if a + 1 + j - a ≤ w then F (a + 1 + j - a - 1) a else 0) = sumN w fun j => if j < n - 1 - a then F j a else 0 := by
    intro a _
    have e1 := sumN_lt (fun j => if j < w then F j a else 0) (n - 1 - a) (n + w) (by omega)
    have e2 := sumN_lt (fun j => if j < n - 1 - a then F j a else 0) w (n + w) (by omega)
    rw [← e2, sumN_congr (n := n + w) (G := fun j => if j < n - 1 - a then if j < w then F j a else 0 else 0) fun j _ => by by_cases h1 : j < w <;> by_cases h2 : j < n - 1 - a <;> simp [h1, h2], e1]
    refine sumN_congr fun j _ => ?_
    rw [show a + 1 + j - a - 1 = j by omega]
    by_cases h : j < w
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [sumN_congr h1, sumN_comm]
  refine sumN_congr fun i _ => ?_
  rw [← sumN_lt (fun a => F i a) (n - 1 - i) n (by omega)]
  refine sumN_congr fun a ha => ?_
  by_cases h : i < n - 1 - a
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
/-- the last vertices have few neighbours to the right -/
theorem tail_sum (P : Nat → Nat) (n : Nat) (hP : ∀ a, a < n → P a ≤ n - 1 - a) : ∀ i, i < n → 2 * sumN n P ≤ 2 * sumN (n - 1 - i) P + i * (i + 1)
  | 0, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hP m (by omega)
    simp only [sumN, Nat.add_sub_cancel, Nat.sub_zero]; omega
  | i + 1, h => by
    have ih := tail_sum P n hP i (by omega)
    have := hP (n - 1 - (i + 1)) (by omega)
    rw [show n - 1 - i = (n - 1 - (i + 1)) + 1 by omega] at ih
    simp only [sumN] at ih
    have e : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by grind
    omega
/-- the first vertices have few neighbours to the left -/
theorem head_sum (Q : Nat → Nat) (hQ : ∀ b, Q b ≤ b) (m : Nat) : ∀ i, 2 * sumN (i + 1 + m) Q ≤ 2 * sumN m (fun a => Q (i + 1 + a)) + i * (i + 1) := by
  intro i
  rw [sumN_split]
  have h : 2 * sumN (i + 1) Q ≤ i * (i + 1) := by
    have h1 := sumN_le (n := i + 1) fun b _ => hQ b
    have h2 : ∀ k, 2 * sumN (k + 1) (fun b => b) = k * (k + 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [sumN] at ih ⊢; rw [Nat.mul_add, ih]; grind
    have := h2 i
    omega
  omega

/-! ## The inequality for ordered vertices -/
theorem tangent (t s c : Nat) : 2 * (t * s) ≤ (s - c) * (s - c) + (t * t + 2 * (t * c)) := by
  rcases Nat.le_total c s with h | h
  · obtain ⟨z, rfl⟩ : ∃ z, s = c + z := ⟨s - c, by omega⟩
    rw [show c + z - c = z by omega]
    have h1 : 2 * (t * z) ≤ z * z + t * t := by
      rcases Nat.le_total t z with h2 | h2
      · obtain ⟨y, rfl⟩ : ∃ y, z = t + y := ⟨z - t, by omega⟩
        have : (t + y) * (t + y) + t * t = 2 * (t * (t + y)) + y * y := by grind
        omega
      · obtain ⟨y, rfl⟩ : ∃ y, t = z + y := ⟨t - z, by omega⟩
        have : z * z + (z + y) * (z + y) = 2 * ((z + y) * z) + y * y := by grind
        omega
    have e : 2 * (t * (c + z)) = 2 * (t * c) + 2 * (t * z) := by grind
    omega
  · have := Nat.mul_le_mul_left t h
    omega
/-- squared distances from `d` -/
def dist2 (d i : Nat) : Nat := (d - i) * (d - i) + (i - d) * (i - d)
theorem dist2_sum (d P Q : Nat) (h : P + Q ≤ 2 * d + 1) : sumN P (dist2 d) + sumN Q (dist2 d) ≤ sumN (2 * d + 1) (dist2 d) := by
  have h1 := sumN_split (dist2 d) P (2 * d + 1 - P)
  rw [show P + (2 * d + 1 - P) = 2 * d + 1 by omega] at h1
  have h2 : sumN (2 * d + 1 - P) (fun i => dist2 d (P + i)) = sumN (2 * d + 1 - P) (dist2 d) := by
    rw [← sumN_rev fun i => dist2 d (P + i)]
    refine sumN_congr fun i hi => ?_
    unfold dist2
    rw [show d - (P + (2 * d + 1 - P - 1 - i)) = i - d by omega, show P + (2 * d + 1 - P - 1 - i) - d = d - i by omega, Nat.add_comm]
  have h3 := sumN_mono (dist2 d) (show Q ≤ 2 * d + 1 - P by omega)
  omega
theorem dist2_total (d : Nat) : 3 * sumN (2 * d + 1) (dist2 d) = d * (d + 1) * (2 * d + 1) := by
  have h1 : ∀ m, m ≤ d → 6 * sumN (m + 1) (fun i => i * i) = m * (m + 1) * (2 * m + 1) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      have ih := ih (by omega)
      show 6 * (sumN (m + 1) (fun i => i * i) + (m + 1) * (m + 1)) = _
      rw [Nat.mul_add, ih]; grind
  have h2 := sumN_split (dist2 d) d (d + 1)
  rw [show d + (d + 1) = 2 * d + 1 by omega] at h2
  have h3 : sumN (d + 1) (fun i => dist2 d (d + i)) = sumN (d + 1) fun i => i * i := sumN_congr fun i _ => by
    unfold dist2; rw [show d - (d + i) = 0 by omega, show d + i - d = i by omega]; omega
  have h4 : sumN d (dist2 d) + 0 = sumN (d + 1) fun i => i * i := by
    rw [sumN_first, show (0 : Nat) * 0 = 0 from rfl, Nat.zero_add, Nat.add_zero, ← sumN_rev fun i => (i + 1) * (i + 1)]
    refine sumN_congr fun i hi => ?_
    unfold dist2
    rw [show d - i = d - 1 - i + 1 by omega, show i - d = 0 by omega]; omega
  have h5 := h1 d (Nat.le_refl d)
  omega
/-- a truncated sum over the values behind `d` -/
theorem behind_sum (d P : Nat) : ∀ m, sumN m (fun j => (P - (j + 1 + d)) * (P - (j + 1 + d))) ≤ sumN P fun i => (i - d) * (i - d) := by
  intro m
  refine Nat.le_trans (sumN_mono _ (show m ≤ P + m by omega)) ?_
  rw [sumN_split, sumN_congr (n := m) (G := fun _ => 0) fun j _ => by rw [show P - (P + j + 1 + d) = 0 by omega], sumN_zero, Nat.add_zero, ← sumN_rev fun i => (i - d) * (i - d)]
  refine Nat.le_of_eq (sumN_congr fun j hj => ?_)
  rw [show P - (j + 1 + d) = P - 1 - j - d by omega]
/-- the constants in the final sum -/
theorem final_sum (w n : Nat) (hw : w ≤ n) : ∀ m, m ≤ w →
    6 * ((sumN m (fun i => (n - 1 - i) * ((2 * w - 1 - 2 * i) * (2 * w - 1 - 2 * i) + 2 * ((2 * w - 1 - 2 * i) * (2 * (i + 1) + 2 * w))) + (2 * w - 1 - 2 * i) * (2 * (i * (i + 1)))) : Nat) : Int) =
      n * (6 * m * (2 * w - 1) * (6 * w + 3) - 24 * (w + 1) * m * (m - 1) - 4 * (m - 1) * m * (2 * m - 1)) -
        (6 * w + 3) * (6 * m * (2 * w - 1) + 3 * (2 * w - 3) * m * (m - 1) - 2 * (m - 1) * m * (2 * m - 1))
  | 0, _ => by simp [sumN]
  | m + 1, h => by
    have ih := final_sum w n hw m (by omega)
    simp only [sumN]
    rw [Int.natCast_add, Int.mul_add, ih]
    obtain ⟨t, ht⟩ : ∃ t : Nat, w = m + 1 + t := ⟨w - (m + 1), by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : Nat, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
    rw [show 2 * w - 1 - 2 * m = 2 * t + 1 by omega, show n - 1 - m = r by omega]
    subst hr
    subst ht
    simp only [Int.natCast_add, Int.natCast_mul]
    show _ + 6 * ((r : Int) * ((2 * t + 1) * (2 * t + 1) + 2 * ((2 * t + 1) * (2 * (m + 1) + 2 * (m + 1 + t)))) + (2 * t + 1) * (2 * (m * (m + 1)))) = _
    show ((m : Int) + 1 + r) * (6 * m * (2 * (m + 1 + t) - 1) * (6 * (m + 1 + t) + 3) - 24 * (m + 1 + t + 1) * m * (m - 1) - 4 * (m - 1) * m * (2 * m - 1)) -
        (6 * (m + 1 + t) + 3) * (6 * m * (2 * (m + 1 + t) - 1) + 3 * (2 * (m + 1 + t) - 3) * m * (m - 1) - 2 * (m - 1) * m * (2 * m - 1)) + _ =
      ((m : Int) + 1 + r) * (6 * (m + 1) * (2 * (m + 1 + t) - 1) * (6 * (m + 1 + t) + 3) - 24 * (m + 1 + t + 1) * (m + 1) * (m + 1 - 1) - 4 * (m + 1 - 1) * (m + 1) * (2 * (m + 1) - 1)) -
        (6 * (m + 1 + t) + 3) * (6 * (m + 1) * (2 * (m + 1 + t) - 1) + 3 * (2 * (m + 1 + t) - 3) * (m + 1) * (m + 1 - 1) - 2 * (m + 1 - 1) * (m + 1) * (2 * (m + 1) - 1))
    grind

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n w : Nat)
include hg
/-- the pairs of vertices with distance `i + 1` -/
theorem distance_bound (hw : w ≤ n) (i : Nat) (hi : i < w) :
    (2 * w - 1 - 2 * i) * (4 * t2 n g) ≤ sumN (n - 1 - i) (fun a => (rp g n a + lp g (a + i + 1) - (2 * (i + 1) + 2 * w)) * (rp g n a + lp g (a + i + 1) - (2 * (i + 1) + 2 * w))) +
      ((n - 1 - i) * ((2 * w - 1 - 2 * i) * (2 * w - 1 - 2 * i) + 2 * ((2 * w - 1 - 2 * i) * (2 * (i + 1) + 2 * w))) + (2 * w - 1 - 2 * i) * (2 * (i * (i + 1)))) := by
  generalize 2 * w - 1 - 2 * i = t
  generalize 2 * (i + 1) + 2 * w = c
  have h1 := sumN_le (n := n - 1 - i) fun a _ => tangent t (rp g n a + lp g (a + i + 1)) c
  rw [sumN_add, sumN_const, sumN_mul, sumN_mul, sumN_add] at h1
  have h2 := tail_sum (rp g n) n (fun a _ => R_le hg n a a) i (by omega)
  have h3 := head_sum (lp g) (fun b => U_le hg b b) (n - 1 - i) i
  rw [show i + 1 + (n - 1 - i) = n by omega, ← edges_left] at h3
  rw [← edges_right] at h2
  have h4 : sumN (n - 1 - i) (fun a => lp g (i + 1 + a)) = sumN (n - 1 - i) fun a => lp g (a + i + 1) := sumN_congr fun a _ => by congr 1; omega
  rw [h4] at h3
  have h5 : t * (4 * t2 n g) ≤ t * (2 * (sumN (n - 1 - i) (rp g n) + sumN (n - 1 - i) fun a => lp g (a + i + 1)) + 2 * (i * (i + 1))) := Nat.mul_le_mul_left t (by omega)
  have h6 : t * (2 * (sumN (n - 1 - i) (rp g n) + sumN (n - 1 - i) fun a => lp g (a + i + 1)) + 2 * (i * (i + 1))) =
      2 * (t * (sumN (n - 1 - i) (rp g n) + sumN (n - 1 - i) fun a => lp g (a + i + 1))) + t * (2 * (i * (i + 1))) := by grind
  have h7 : sumN (n - 1 - i) (rp g n) = sumN (n - 1 - i) fun a => rp g n a := rfl
  omega
/-- A bound for the crossings on one page. There is equality up to a constant for the ladders. -/
theorem degree_ordered (hw : w ≤ n) (hd : ∀ v, v < n → rp g n v + lp g v ≤ 4 * w + 1) :
    16 * (w * w) * t2 n g + w * (w + 1) * ((2 * w + 1) * (2 * w + 1)) ≤ 4 * X g n + 2 * w * (12 * (w * w) + 6 * w + 1) * n := by
  let A : Nat → Nat := fun i => (2 * w - i) * (2 * w - i)
  let B : Nat → Nat := fun i => (i - 2 * w) * (i - 2 * w)
  let N : Nat → Nat → Nat → Nat := fun a b z => if b - a ≤ w then z else 0
  -- one pair
  have h1 : ∀ a b, a < b → b < n → g a b * (2 * w * (2 * w)) + N a b ((rp g n a + lp g b - (2 * (b - a) + 2 * w)) * (rp g n a + lp g b - (2 * (b - a) + 2 * w))) ≤
      2 * (U g a b * R g n a b) + (g a b * A (R g n a b) + g a b * A (U g a b)) + (N a b (B (rp g n a - (b - a))) + N a b (B (lp g b - (b - a)))) := by
    intro a b hab hb
    have a1 := rp_near n hg hab hb
    have a2 := lp_near hg hab
    by_cases h : b - a ≤ w
    · have := pair_bound (2 * w) (R g n a b) (U g a b) (rp g n a) (lp g b) (b - a) (g a b) (hg a b) a1 a2
      show _ + (if b - a ≤ w then _ else 0) ≤ _ + ((if b - a ≤ w then _ else 0) + if b - a ≤ w then _ else 0)
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      show _ ≤ 2 * (U g a b * R g n a b) + (g a b * ((2 * w - R g n a b) * (2 * w - R g n a b)) + g a b * ((2 * w - U g a b) * (2 * w - U g a b))) +
        ((rp g n a - (b - a) - 2 * w) * (rp g n a - (b - a) - 2 * w) + (lp g b - (b - a) - 2 * w) * (lp g b - (b - a) - 2 * w))
      rw [← Nat.mul_add (g a b), Nat.mul_comm (U g a b), Nat.sub_sub, Nat.sub_sub]
      exact this
    · have := pair_bound (2 * w) (R g n a b) (U g a b) 0 0 0 (g a b) (hg a b) (Nat.zero_le _) (Nat.zero_le _)
      show _ + (if b - a ≤ w then _ else 0) ≤ _ + ((if b - a ≤ w then _ else 0) + if b - a ≤ w then _ else 0)
      rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      show _ ≤ 2 * (U g a b * R g n a b) + (g a b * ((2 * w - R g n a b) * (2 * w - R g n a b)) + g a b * ((2 * w - U g a b) * (2 * w - U g a b))) + (0 + 0)
      rw [← Nat.mul_add (g a b), Nat.mul_comm (U g a b)]
      simp only [Nat.zero_add, Nat.zero_sub, Nat.mul_zero, Nat.add_zero] at this ⊢
      exact this
  -- the sum over all pairs
  have h2 := t2_le (n := n) h1
  rw [t2_add, t2_add, t2_add, t2_add, t2_add, t2_mul, ← X_middle, row_ranks n hg A, col_ranks n hg A] at h2
  have e0 : t2 n (fun a b => g a b * (2 * w * (2 * w))) = 2 * w * (2 * w) * t2 n g := by
    rw [← t2_mul]; exact t2_congr fun a b _ _ => Nat.mul_comm _ _
  rw [e0] at h2
  -- the terms of the vertices
  have e1 : t2 n (fun a b => N a b (B (rp g n a - (b - a)))) ≤ sumN n fun a => sumN (rp g n a) B := by
    rw [t2_rows]
    refine sumN_le fun a _ => Nat.le_trans (sumN_le fun j _ => ?_) (behind_sum (2 * w) (rp g n a) (n - 1 - a))
    show (if a + 1 + j - a ≤ w then _ else 0) ≤ _
    split
    · show (rp g n a - (a + 1 + j - a) - 2 * w) * (rp g n a - (a + 1 + j - a) - 2 * w) ≤ _
      rw [show rp g n a - (a + 1 + j - a) - 2 * w = rp g n a - (j + 1 + 2 * w) by omega]; exact Nat.le_refl _
    · exact Nat.zero_le _
  have e2 : t2 n (fun a b => N a b (B (lp g b - (b - a)))) ≤ sumN n fun b => sumN (lp g b) B := by
    refine sumN_le fun b _ => ?_
    rw [← sumN_rev fun a => N a b (B (lp g b - (b - a)))]
    refine Nat.le_trans (sumN_le fun j hj => ?_) (behind_sum (2 * w) (lp g b) b)
    show (if b - (b - 1 - j) ≤ w then _ else 0) ≤ _
    split
    · show (lp g b - (b - (b - 1 - j)) - 2 * w) * (lp g b - (b - (b - 1 - j)) - 2 * w) ≤ _
      rw [show lp g b - (b - (b - 1 - j)) - 2 * w = lp g b - (j + 1 + 2 * w) by omega]; exact Nat.le_refl _
    · exact Nat.zero_le _
  have e3 : (sumN n fun a => sumN (rp g n a) A) + (sumN n fun b => sumN (lp g b) A) + (sumN n fun a => sumN (rp g n a) B) + (sumN n fun b => sumN (lp g b) B) ≤ n * sumN (2 * (2 * w) + 1) (dist2 (2 * w)) := by
    rw [← sumN_add, ← sumN_add, ← sumN_add, ← sumN_const]
    refine sumN_le fun v hv => ?_
    refine Nat.le_trans (Nat.le_of_eq ?_) (dist2_sum (2 * w) (rp g n v) (lp g v) (by have := hd v hv; omega))
    have a1 : sumN (rp g n v) (dist2 (2 * w)) = sumN (rp g n v) A + sumN (rp g n v) B := (sumN_add _ _ _).symm ▸ rfl
    have a2 : sumN (lp g v) (dist2 (2 * w)) = sumN (lp g v) A + sumN (lp g v) B := (sumN_add _ _ _).symm ▸ rfl
    rw [a1, a2]; omega
  -- the pairs with a small distance
  have e4 : t2 n (fun a b => N a b ((rp g n a + lp g b - (2 * (b - a) + 2 * w)) * (rp g n a + lp g b - (2 * (b - a) + 2 * w)))) =
      sumN w fun i => sumN (n - 1 - i) fun a => (rp g n a + lp g (a + i + 1) - (2 * (i + 1) + 2 * w)) * (rp g n a + lp g (a + i + 1) - (2 * (i + 1) + 2 * w)) := by
    rw [← near_sum w n fun i a => (rp g n a + lp g (a + i + 1) - (2 * (i + 1) + 2 * w)) * (rp g n a + lp g (a + i + 1) - (2 * (i + 1) + 2 * w))]
    refine t2_congr fun a b hab _ => ?_
    show (if b - a ≤ w then _ else 0) = _
    rw [show a + (b - a - 1) + 1 = b by omega, show b - a - 1 + 1 = b - a by omega]
  have e5 := sumN_le (n := w) fun i hi => distance_bound hg n w hw i hi
  rw [sumN_add, ← e4, sumN_mul_right] at e5
  have e6 : ∀ m, m ≤ w → sumN m (fun i => 2 * w - 1 - 2 * i) + (w - m) * (w - m) = w * w := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      have ih := ih (by omega)
      simp only [sumN]
      obtain ⟨t, ht⟩ : ∃ t, w - m = t + 1 := ⟨w - m - 1, by omega⟩
      rw [ht] at ih
      rw [show w - (m + 1) = t by omega, show 2 * w - 1 - 2 * m = 2 * t + 1 by omega]
      grind
  have e7 := e6 w (Nat.le_refl w)
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at e7
  rw [e7] at e5
  have e8 := final_sum w n hw w (Nat.le_refl w)
  have e9 := dist2_total (2 * w)
  generalize sumN (2 * (2 * w) + 1) (dist2 (2 * w)) = s0 at *
  generalize (sumN w fun i => (n - 1 - i) * ((2 * w - 1 - 2 * i) * (2 * w - 1 - 2 * i) + 2 * ((2 * w - 1 - 2 * i) * (2 * (i + 1) + 2 * w))) + (2 * w - 1 - 2 * i) * (2 * (i * (i + 1)))) = K at *
  have h3 : (2 * w * (2 * w) + 4 * (w * w)) * t2 n g ≤ 2 * X g n + n * s0 + K := by
    have : (2 * w * (2 * w) + 4 * (w * w)) * t2 n g = 2 * w * (2 * w) * t2 n g + w * w * (4 * t2 n g) := by grind
    omega
  have h4 : 3 * (n * s0) = n * (2 * w * (2 * w + 1) * (2 * (2 * w) + 1)) := by rw [← e9]; grind
  have h5 : 6 * K + 3 * (w * (w + 1) * ((2 * w + 1) * (2 * w + 1))) = n * (6 * (w * w) * (6 * w + 1) + 2 * w * ((w + 1) * (2 * w + 1))) := by
    apply Int.ofNat_inj.1
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [show ((6 : Nat) : Int) * (K : Int) = 6 * (K : Int) from rfl, e8]
    show _ + 3 * ((w : Int) * (w + 1) * ((2 * w + 1) * (2 * w + 1))) = (n : Int) * (6 * (w * w) * (6 * w + 1) + 2 * w * ((w + 1) * (2 * w + 1)))
    grind
  have h6 : 12 * (4 * (w * w) * t2 n g) = 6 * ((2 * w * (2 * w) + 4 * (w * w)) * t2 n g) := by grind
  have h7 : 3 * (16 * (w * w) * t2 n g) = 12 * (4 * (w * w) * t2 n g) := by grind
  have h8 : 2 * (n * (2 * w * (2 * w + 1) * (2 * (2 * w) + 1))) + n * (6 * (w * w) * (6 * w + 1) + 2 * w * ((w + 1) * (2 * w + 1))) = 3 * (2 * w * (12 * (w * w) + 6 * w + 1) * n) := by grind
  omega
end

/-! ## Drawings with arbitrary positions of the vertices -/
theorem ordered_degree {n : Nat} (D : GraphDrawing n 1) (s : Nat → Fin n) (h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i))
    (h2 : ∀ i j, i < n → j < n → (D.pos (s i) < D.pos (s j) ↔ i < j)) (v : Nat) (hv : v < n) :
    D.degree (s v) = rp (pg (fun a b => code (D.page (s a) (s b))) 0) n v + lp (pg (fun a b => code (D.page (s a) (s b))) 0) v := by
  have ne : ∀ u, u < n → u ≠ v → s u ≠ s v := by
    intro u hu huv h
    have a1 := h2 u v hu hv
    have a2 := h2 v u hv hu
    rw [h] at a1 a2
    omega
  have key : ∀ a b : Nat, pg (fun a b => code (D.page (s a) (s b))) 0 a b = if D.page (s a) (s b) ≠ none then 1 else 0 := by
    intro a b
    show (if code (D.page (s a) (s b)) = 0 then 1 else 0) = _
    have h3 := code_lt (D.page (s a) (s b))
    by_cases h : D.page (s a) (s b) ≠ none
    · rw [ite_eq_left h, ite_eq_left (by have := h3.2 h; omega)]
    · rw [ite_eq_right h, ite_eq_right fun h4 => h (h3.1 (by omega))]
  unfold GraphDrawing.degree rp lp R U
  rw [h1]
  have h3 := sumN_split (fun i => if s i ≠ s v ∧ D.page (s v) (s i) ≠ none then 1 else 0) v (1 + (n - 1 - v))
  have h4 := sumN_split (fun i => if s (v + i) ≠ s v ∧ D.page (s v) (s (v + i)) ≠ none then 1 else 0) 1 (n - 1 - v)
  rw [show v + (1 + (n - 1 - v)) = n by omega, h4] at h3
  rw [h3]
  have e1 : sumN 1 (fun i => if s (v + i) ≠ s v ∧ D.page (s v) (s (v + i)) ≠ none then 1 else 0) = 0 := by
    show 0 + (if s (v + 0) ≠ s v ∧ _ then 1 else 0) = 0
    rw [ite_eq_right fun h => h.1 rfl]
  have e2 : sumN v (fun i => if s i ≠ s v ∧ D.page (s v) (s i) ≠ none then 1 else 0) = sumN v fun r => pg (fun a b => code (D.page (s a) (s b))) 0 r v := by
    refine sumN_congr fun r hr => ?_
    rw [key, D.page_symm (s r) (s v)]
    have := ne r (by omega) (by omega)
    by_cases h : D.page (s v) (s r) ≠ none
    · rw [ite_eq_left h, ite_eq_left ⟨this, h⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
  have e3 : sumN (n - 1 - v) (fun i => if s (v + (1 + i)) ≠ s v ∧ D.page (s v) (s (v + (1 + i))) ≠ none then 1 else 0) =
      sumN (n - 1 - v) fun j => pg (fun a b => code (D.page (s a) (s b))) 0 v (v + 1 + j) := by
    refine sumN_congr fun r hr => ?_
    rw [key, show v + 1 + r = v + (1 + r) by omega]
    have := ne (v + (1 + r)) (by omega) (by omega)
    by_cases h : D.page (s v) (s (v + (1 + r))) ≠ none
    · rw [ite_eq_left h, ite_eq_left ⟨this, h⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
  rw [e1, e2, e3]; omega
/-- Every drawing on one page of a graph with `n ≥ w` vertices, `e` edges and maximum degree at most `4 w + 1` has at least
`4 w² e - w (12 w² + 6 w + 1) n / 2 + w (w + 1) (2 w + 1)² / 4` crossings. -/
theorem one_page_degree {n : Nat} (w : Nat) (hw : w ≤ n) (D : GraphDrawing n 1) (h : ∀ v, D.degree v ≤ 4 * w + 1) :
    16 * (w * w) * D.edges + w * (w + 1) * ((2 * w + 1) * (2 * w + 1)) ≤ 4 * D.crossings + 2 * w * (12 * (w * w) + 6 * w + 1) * n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [show w = 0 by omega]; simp [GraphDrawing.edges, sumFin]
  · obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
    have h3 := ordered_degree D s h1 h2
    rw [ordered_edges D s h1 h2, ordered_crossings D s h1 h2, TG_pages]
    generalize hcol : (fun a b => code (D.page (s a) (s b))) = col at *
    have e1 : E col 1 n = t2 n (pg col 0) := by
      unfold E pg
      refine t2_congr fun a b _ _ => ?_
      by_cases h : col a b = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    have e2 : (sumN 1 fun p => X (pg col p) n) = X (pg col 0) n := Nat.zero_add _
    rw [e1, e2]
    exact degree_ordered (pg_le col 0) n w hw fun v hv => by rw [← h3 v hv]; exact h (s v)
/-- The ladders show that the bound of `one_page_degree` is sharp up to a number that depends only on `w`. -/
theorem one_page_degree_sharp (w M : Nat) : ∃ D : GraphDrawing (2 * M) 1, (∀ v, D.degree v ≤ 4 * w + 1) ∧ M * (4 * w + 1) ≤ D.edges + 2 * (w * (w + 1)) ∧
    4 * D.crossings + 2 * w * (12 * (w * w) + 6 * w + 1) * (2 * M) ≤ 16 * (w * w) * D.edges + 32 * (w * w * w) * (w + 1) := by
  obtain ⟨D, h1, h2, _, h4⟩ := ladder M w
  refine ⟨D, h4, h1, ?_⟩
  have h5 := Nat.mul_le_mul_left (16 * (w * w)) h1
  have e1 : 16 * (w * w) * (M * (4 * w + 1)) = 4 * (4 * M * (w * w * w)) + 2 * w * (12 * (w * w) + 6 * w + 1) * (2 * M) - 4 * (M * (w * (2 * w + 1))) := by
    have : 16 * (w * w) * (M * (4 * w + 1)) + 4 * (M * (w * (2 * w + 1))) = 4 * (4 * M * (w * w * w)) + 2 * w * (12 * (w * w) + 6 * w + 1) * (2 * M) := by grind
    omega
  have e2 : 16 * (w * w) * (D.edges + 2 * (w * (w + 1))) = 16 * (w * w) * D.edges + 32 * (w * w * w) * (w + 1) := by grind
  have e3 : 4 * (M * (w * (2 * w + 1))) ≤ 4 * (4 * M * (w * w * w)) := by omega
  omega

/-! ## Two-layer drawings -/
theorem squares_total (d : Nat) : ∀ m, 6 * sumN m (fun i => (d - i) * (d - i)) ≤ d * (d + 1) * (2 * d + 1) := by
  have h1 : ∀ d, 6 * sumN d (fun i => (d - i) * (d - i)) = d * (d + 1) * (2 * d + 1) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [sumN_first, Nat.mul_add, sumN_congr (G := fun i => (d - i) * (d - i)) fun i _ => by rw [show d + 1 - (i + 1) = d - i by omega], ih, Nat.sub_zero]
      grind
  intro m
  rw [← h1 d]
  refine Nat.mul_le_mul_left 6 (Nat.le_trans (sumN_mono _ (show m ≤ d + m by omega)) ?_)
  rw [sumN_split, sumN_congr (n := m) (G := fun _ => 0) fun i _ => by rw [show d - (d + i) = 0 by omega], sumN_zero]
  exact Nat.le_refl _
/-- If every vertex has only neighbours to the right or only neighbours to the left, then the number of crossings is at least `d² e / 2 - d (d + 1) (2 d + 1) n / 12`, for every `d`. -/
theorem two_layer_ordered {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n d : Nat) (h : ∀ v, v < n → rp g n v = 0 ∨ lp g v = 0) :
    6 * (d * d) * t2 n g ≤ 12 * X g n + d * (d + 1) * (2 * d + 1) * n := by
  let A : Nat → Nat := fun i => (d - i) * (d - i)
  have h1 : ∀ a b, a < b → b < n → g a b * (d * d) ≤ 2 * (U g a b * R g n a b) + (g a b * A (R g n a b) + g a b * A (U g a b)) := by
    intro a b _ _
    have := pair_bound d (R g n a b) (U g a b) 0 0 0 (g a b) (hg a b) (Nat.zero_le _) (Nat.zero_le _)
    show _ ≤ 2 * (U g a b * R g n a b) + (g a b * ((d - R g n a b) * (d - R g n a b)) + g a b * ((d - U g a b) * (d - U g a b)))
    rw [← Nat.mul_add (g a b), Nat.mul_comm (U g a b)]
    simp only [Nat.zero_add, Nat.zero_sub, Nat.mul_zero, Nat.add_zero] at this
    exact this
  have h2 := t2_le (n := n) h1
  rw [t2_add, t2_add, t2_mul, ← X_middle, row_ranks n hg A, col_ranks n hg A] at h2
  have e0 : t2 n (fun a b => g a b * (d * d)) = d * d * t2 n g := by
    rw [← t2_mul]; exact t2_congr fun a b _ _ => Nat.mul_comm _ _
  rw [e0] at h2
  have h3 : 6 * ((sumN n fun a => sumN (rp g n a) A) + sumN n fun b => sumN (lp g b) A) ≤ n * (d * (d + 1) * (2 * d + 1)) := by
    rw [← sumN_add, ← sumN_mul, ← sumN_const]
    refine sumN_le fun v hv => ?_
    rcases h v hv with h4 | h4
    · rw [h4]
      have := squares_total d (lp g v)
      show 6 * (0 + _) ≤ _
      rw [Nat.zero_add]; exact this
    · rw [h4]
      exact squares_total d (rp g n v)
  have h4 : 6 * (d * d) * t2 n g = 6 * (d * d * t2 n g) := Nat.mul_assoc _ _ _
  rw [Nat.mul_comm n] at h3
  omega
theorem sumN_ne_zero {n : Nat} {F : Nat → Nat} (h : sumN n F ≠ 0) : ∃ i, i < n ∧ F i ≠ 0 := by
  apply Classical.byContradiction
  intro h'
  refine h ?_
  rw [← sumN_zero n]
  refine sumN_congr fun i hi => Classical.byContradiction fun h2 => h' ⟨i, hi, h2⟩
/-- If no vertex has neighbours on both sides, then a drawing on one page with `n` vertices and `e` edges has at least
`d² e / 2 - d (d + 1) (2 d + 1) n / 12` crossings, for every `d`. -/
theorem two_layer {n : Nat} (d : Nat) (D : GraphDrawing n 1) (h : ∀ a b c, D.pos a < D.pos b → D.pos b < D.pos c → D.page a b = none ∨ D.page b c = none) :
    6 * (d * d) * D.edges ≤ 12 * D.crossings + d * (d + 1) * (2 * d + 1) * n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp [GraphDrawing.edges, sumFin]
  · obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
    rw [ordered_edges D s h1 h2, ordered_crossings D s h1 h2, TG_pages]
    have h3 : ∀ a b, pg (fun a b => code (D.page (s a) (s b))) 0 a b ≠ 0 → D.page (s a) (s b) ≠ none := by
      intro a b h4 h5
      refine h4 ?_
      show (if code (D.page (s a) (s b)) = 0 then 1 else 0) = 0
      rw [h5, ite_eq_right (by simp [code])]
    generalize hcol : (fun a b => code (D.page (s a) (s b))) = col at *
    have e1 : E col 1 n = t2 n (pg col 0) := by
      unfold E pg
      refine t2_congr fun a b _ _ => ?_
      by_cases h : col a b = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    have e2 : (sumN 1 fun p => X (pg col p) n) = X (pg col 0) n := Nat.zero_add _
    rw [e1, e2]
    refine two_layer_ordered (pg_le col 0) n d fun v hv => ?_
    apply Classical.byContradiction
    intro h4
    have h5 : rp (pg col 0) n v ≠ 0 := fun h => h4 (Or.inl h)
    have h6 : lp (pg col 0) v ≠ 0 := fun h => h4 (Or.inr h)
    obtain ⟨j, hj, h7⟩ := sumN_ne_zero h5
    obtain ⟨i, hi, h8⟩ := sumN_ne_zero h6
    rcases h (s i) (s v) (s (v + 1 + j)) ((h2 i v (by omega) hv).2 hi) ((h2 v (v + 1 + j) hv (by omega)).2 (by omega)) with h9 | h9
    · exact h3 i v h8 h9
    · exact h3 v (v + 1 + j) h7 h9
end KPageCrossing
