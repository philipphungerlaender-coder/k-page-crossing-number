import KPageCrossing.OnePage
/-! The lower bound for `k` pages: closed forms and summation over the pages. The vertices are `0, …, n - 1` in this order. -/
namespace KPageCrossing

/-! ## Closed forms -/
theorem tri_sum (i : Nat) : ∀ m, 2 * sumN m (fun j => i - j) + (i - m) * (i - m + 1) = i * (i + 1)
  | 0 => by simp [sumN]
  | m + 1 => by
    have ih := tri_sum i m
    simp only [sumN]
    rcases Nat.lt_or_ge m i with h | h
    · obtain ⟨x, hx⟩ : ∃ x, i - m = x + 1 := ⟨i - m - 1, by omega⟩
      rw [show i - (m + 1) = x by omega, hx]
      rw [hx] at ih
      grind
    · rw [show i - (m + 1) = 0 by omega]
      rw [show i - m = 0 by omega] at ih ⊢
      omega
theorem tet_sum (i : Nat) : ∀ n, 3 * sumN n (fun m => (i - m) * (i - m + 1)) + (i - n) * (i - n + 1) * (i - n + 2) = i * (i + 1) * (i + 2)
  | 0 => by simp [sumN]
  | n + 1 => by
    have ih := tet_sum i n
    simp only [sumN]
    rcases Nat.lt_or_ge n i with h | h
    · obtain ⟨x, hx⟩ : ∃ x, i - n = x + 1 := ⟨i - n - 1, by omega⟩
      rw [show i - (n + 1) = x by omega, hx]
      rw [hx] at ih
      grind
    · rw [show i - (n + 1) = 0 by omega]
      rw [show i - n = 0 by omega] at ih ⊢
      omega
theorem SP_closed (n i : Nat) (hi : i ≤ n) : 6 * SP n i + i * (i + 1) * (i + 2) = 3 * (n * (i * (i + 1))) := by
  have h1 : 2 * SP n i + sumN n (fun m => (i - m) * (i - m + 1)) = n * (i * (i + 1)) := by
    unfold SP
    rw [t2_rows, ← sumN_mul, ← sumN_rev fun m => (i - m) * (i - m + 1), ← sumN_add, ← sumN_const]
    refine sumN_congr fun a _ => ?_
    rw [← tri_sum i (n - 1 - a)]
    congr 2
    exact sumN_congr fun j _ => by congr 1; omega
  have h2 := tet_sum i n
  rw [show i - n = 0 by omega] at h2
  omega
theorem SQ_closed (n i : Nat) (hi : i + 1 ≤ n) : 6 * SQ n i = i * (i + 1) * (i + 2) := by
  have h1 : 2 * SQ n i = sumN n fun m => (i - m) * (i - m + 1) := by
    unfold SQ
    rw [← full_rows, t2_rows, ← sumN_mul]
    refine sumN_congr fun a _ => ?_
    have h := tri_sum (i - a) (n - 1 - a)
    rw [show i - a - (n - 1 - a) = 0 by omega] at h
    rw [← h, Nat.zero_mul, Nat.add_zero]
    congr 1
    exact sumN_congr fun j _ => by omega
  have h2 := tet_sum i n
  rw [show i - n = 0 by omega] at h2
  omega
theorem edge_count (j : Nat) : ∀ n, 2 * t2 n (fun _ _ => j) = j * (n * (n - 1))
  | 0 => rfl
  | 1 => by simp [t2, sumN]
  | n + 2 => by
    rw [t2_succ, sumN_const, Nat.mul_add, edge_count j (n + 1), show n + 1 - 1 = n from rfl, show n + 2 - 1 = n + 1 from rfl]
    grind
/-- the sum of the weights of all edges at level `j` -/
theorem lev_sum (n j : Nat) (hj : 2 * j + 2 ≤ n) : t2 n (lev n j) + (SP n j + SQ n j) = t2 n fun _ _ => j := by
  unfold SP SQ
  rw [← t2_add, ← t2_add]
  refine t2_congr fun a b hab hb => ?_
  unfold lev out; omega

/-! ## `k` pages -/
theorem sum_single (F : Nat → Nat) (x : Nat) : ∀ k, sumN k (fun p => if x = p then F p else 0) = if x < k then F x else 0
  | 0 => rfl
  | k + 1 => by
    simp only [sumN, sum_single F x k]
    by_cases h : x = k
    · subst h; simp
    · by_cases h1 : x < k
      · simp [h, h1, Nat.lt_succ_of_lt h1]
      · simp [h, h1, show ¬ x < k + 1 by omega]
/-- the edges on page `p`; `col a b` is the page of the edge between `a < b` -/
def pg (col : Nat → Nat → Nat) (p a b : Nat) : Nat := if col a b = p then 1 else 0
theorem pg_le (col : Nat → Nat → Nat) (p a b : Nat) : pg col p a b ≤ 1 := by unfold pg; split <;> omega
/-- number of crossings: the edges `a c` and `b d` with `a < b < c < d` are on the same page -/
def T (col : Nat → Nat → Nat) (n : Nat) : Nat := t4 n fun a b c d => if col a c = col b d then 1 else 0

section
variable {k : Nat} (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k)
include hcol
theorem T_pages (n : Nat) : T col n = sumN k fun p => X (pg col p) n := by
  unfold T X
  rw [← t4_sumN]
  refine t4_congr fun a b c d _ _ _ _ => ?_
  have h := sum_single (fun p => pg col p b d) (col a c) k
  rw [ite_eq_left (hcol a c)] at h
  have e : (sumN k fun p => pg col p a c * pg col p b d) = sumN k fun p => if col a c = p then pg col p b d else 0 := by
    refine sumN_congr fun p _ => ?_
    unfold pg
    by_cases h : col a c = p <;> simp [h]
  rw [e, h]
  unfold pg
  by_cases h : col a c = col b d
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
theorem Y_pages (n i : Nat) : (sumN k fun p => Y (pg col p) n i) = t2 n (lev n i) := by
  unfold Y
  rw [← t2_sumN]
  refine t2_congr fun a b _ _ => ?_
  have h := sum_single (fun _ => lev n i a b) (col a b) k
  rw [ite_eq_left (hcol a b)] at h
  refine Eq.trans (sumN_congr fun p _ => ?_) h
  unfold pg
  by_cases h : col a b = p <;> simp [h]
/-- the one-page inequality, summed over the pages -/
theorem all_pages (n q : Nat) (hq : 2 * q + 3 ≤ n) : sumN (q + 1) (fun i => t2 n (lev n i) + 2 * k * SQ n i) ≤ T col n + k * sumN (q + 1) (SP n) := by
  have h := sumN_le (n := k) fun p _ => one_page (pg_le col p) n q hq
  rw [sumN_add, sumN_const, ← T_pages col hcol, sumN_comm] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  refine sumN_congr fun i _ => ?_
  rw [sumN_add, sumN_const, Y_pages col hcol]
  grind

/-- the bound as a polynomial in `n`, `k` and `m = q + 1` -/
theorem poly_bound (n q : Nat) (hq : 2 * q + 3 ≤ n) :
    6 * (n : Int) * (n - 1) * (q + 1) * q - 4 * (k + 1) * n * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q ≤ 24 * (T col n : Int) := by
  have h := all_pages col hcol n q hq
  have key : ∀ m, m ≤ q + 1 → 24 * ((sumN m (fun i => t2 n (lev n i) + 2 * k * SQ n i) : Nat) : Int) - 24 * k * ((sumN m (SP n) : Nat) : Int) =
      6 * (n : Int) * (n - 1) * m * (m - 1) - 4 * (k + 1) * n * (m + 1) * m * (m - 1) + 3 * k * (m + 2) * (m + 1) * m * (m - 1) := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      have ih := ih (by omega)
      have a1 := SP_closed n m (by omega)
      have a2 := SQ_closed n m (by omega)
      have a3 := lev_sum n m (by omega)
      have a4 := edge_count m n
      have a5 : 2 * ((t2 n fun _ _ => m : Nat) : Int) = m * (n * (n - 1)) := by
        have : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
        rw [← this]; exact_mod_cast a4
      have b1 : 6 * (SP n m : Int) + m * (m + 1) * (m + 2) = 3 * (n * (m * (m + 1))) := by exact_mod_cast a1
      have b2 : 6 * (SQ n m : Int) = m * (m + 1) * (m + 2) := by exact_mod_cast a2
      have b3 : (t2 n (lev n m) : Int) + ((SP n m : Int) + SQ n m) = (t2 n fun _ _ => m : Nat) := by exact_mod_cast a3
      simp only [sumN, Int.natCast_add, Int.natCast_mul]
      generalize ((sumN m fun i => t2 n (lev n i) + 2 * k * SQ n i : Nat) : Int) = s1 at *
      generalize ((sumN m (SP n) : Nat) : Int) = s2 at *
      generalize (t2 n (lev n m) : Int) = y at *
      generalize (SP n m : Int) = p at *
      generalize (SQ n m : Int) = r at *
      generalize ((t2 n fun _ _ => m : Nat) : Int) = e at *
      generalize (n : Int) = N at *
      generalize (m : Int) = M at *
      generalize (k : Int) = K at *
      have c1 : 6 * (K * p) = K * (3 * (N * (M * (M + 1))) - M * (M + 1) * (M + 2)) := by rw [← b1]; grind
      have c2 : 6 * (K * r) = K * (M * (M + 1) * (M + 2)) := by rw [← b2]; grind
      grind
  have h1 := key (q + 1) (Nat.le_refl _)
  have h2 : ((sumN (q + 1) (fun i => t2 n (lev n i) + 2 * k * SQ n i) : Nat) : Int) ≤ (T col n : Int) + k * ((sumN (q + 1) (SP n) : Nat) : Int) := by exact_mod_cast h
  have h3 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
  rw [h3] at h1
  have e : 6 * (n : Int) * (n - 1) * (q + 1) * (q + 1 - 1) - 4 * (k + 1) * n * (q + 1 + 1) * (q + 1) * (q + 1 - 1) + 3 * k * (q + 1 + 2) * (q + 1 + 1) * (q + 1) * (q + 1 - 1) =
      6 * (n : Int) * (n - 1) * (q + 1) * q - 4 * (k + 1) * n * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q := by grind
  rw [e] at h1
  rw [← h1]
  generalize ((sumN (q + 1) (fun i => t2 n (lev n i) + 2 * k * SQ n i) : Nat) : Int) = s1 at *
  generalize ((sumN (q + 1) (SP n) : Nat) : Int) = s2 at *
  have : 24 * (k : Int) * s2 = 24 * (k * s2) := by rw [Int.mul_assoc]
  rw [this]; omega
end
end KPageCrossing
