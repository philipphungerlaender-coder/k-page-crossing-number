import KPageCrossing.Graphs
/-! One page: a drawing with few crossings. The vertices lie on two sides of a ladder with `M` rungs, and two vertices are adjacent if their rungs differ by at most `w`. -/
namespace KPageCrossing

/-- crossings on one page, counted by the two vertices in the middle -/
theorem X_middle (g : Nat → Nat → Nat) : ∀ n, X g n = t2 n fun b c => U g b c * R g n b c
  | 0 => rfl
  | n + 1 => by
    have e1 : t2 n (fun b c => U g b c * R g (n + 1) b c) = t2 n (fun b c => U g b c * R g n b c) + t2 n fun b c => U g b c * g b n := by
      rw [← t2_add]
      refine t2_congr fun b c _ hc => ?_
      rw [← Nat.mul_add]
      congr 1
      unfold R
      rw [show n + 1 - 1 - c = (n - 1 - c) + 1 by omega]
      show _ + g b (c + 1 + (n - 1 - c)) = _
      rw [show c + 1 + (n - 1 - c) = n by omega]
    have e2 : (sumN n fun b => U g b n * R g (n + 1) b n) = 0 := by
      rw [sumN_congr (G := fun _ => 0) fun b _ => ?_, sumN_zero]
      unfold R; rw [show n + 1 - 1 - n = 0 by omega]; rfl
    have e3 : (t3 n fun a b c => g a c * g b n) = t2 n fun b c => U g b c * g b n := by
      unfold t3 t2
      refine sumN_congr fun c _ => sumN_congr fun b _ => ?_
      unfold U
      rw [sumN_mul_right]
    rw [t2_succ, e1, e2, ← X_middle g n, Nat.add_zero, ← e3]
    rfl

/-- the rung of a vertex -/
def rung (M a : Nat) : Nat := if a < M then a else 2 * M - 1 - a
/-- adjacency in the ladder -/
def lad (M w a b : Nat) : Nat := if rung M a ≤ rung M b + w ∧ rung M b ≤ rung M a + w then 1 else 0

/-- a sum of zeros and ones that vanishes outside of an interval -/
theorem sumN_interval (F : Nat → Nat) (hF : ∀ i, F i ≤ 1) (n l r : Nat) (h : ∀ i, i < n → F i ≠ 0 → l ≤ i ∧ i < r) : sumN n F ≤ r - l := by
  have key : ∀ m, m ≤ n → sumN m F ≤ min m r - l := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      have ih := ih (by omega)
      have h1 := hF m
      simp only [sumN]
      by_cases h2 : F m = 0
      · omega
      · have := h m (by omega) h2; omega
  have := key n (Nat.le_refl n); omega

section
variable (M w : Nat)
theorem lad_le (a b : Nat) : lad M w a b ≤ 1 := by unfold lad; split <;> omega
theorem lad_ne {a b : Nat} (h : lad M w a b ≠ 0) : rung M a ≤ rung M b + w ∧ rung M b ≤ rung M a + w := by
  unfold lad at h
  by_cases h1 : rung M a ≤ rung M b + w ∧ rung M b ≤ rung M a + w
  · exact h1
  · rw [ite_eq_right h1] at h; exact absurd rfl h

/-- two vertices on the first side -/
theorem pair_first {b c : Nat} (hbc : b < c) (hc : c < M) : U (lad M w) b c * R (lad M w) (2 * M) b c ≤ (w - (c - b)) * (3 * w + 1 - (c - b)) := by
  have h1 : U (lad M w) b c ≤ b - (c - w) := by
    unfold U
    refine sumN_interval _ (fun _ => lad_le M w _ _) b (c - w) b fun a ha h => ?_
    have := lad_ne M w h
    unfold rung at this
    rw [ite_eq_left (by omega), ite_eq_left hc] at this
    omega
  have h2 : R (lad M w) (2 * M) b c ≤ (w - (c - b)) + (2 * w + 1) := by
    unfold R
    have h3 := sumN_split (fun j => lad M w b (c + 1 + j)) (M - 1 - c) M
    rw [show M - 1 - c + M = 2 * M - 1 - c by omega] at h3
    rw [h3]
    refine Nat.add_le_add ?_ ?_
    · have := sumN_interval (fun j => lad M w b (c + 1 + j)) (fun _ => lad_le M w _ _) (M - 1 - c) 0 (w - (c - b)) fun j hj h => by
        have := lad_ne M w h
        unfold rung at this
        rw [ite_eq_left (by omega), ite_eq_left (by omega)] at this
        omega
      omega
    · have := sumN_interval (fun j => lad M w b (c + 1 + (M - 1 - c + j))) (fun _ => lad_le M w _ _) M (M - 1 - b - w) (M - 1 - b + w + 1) fun j hj h => by
        have := lad_ne M w h
        unfold rung at this
        rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this
        omega
      omega
  have h3 : b - (c - w) ≤ w - (c - b) := by omega
  rcases Nat.lt_or_ge (c - b) w with h | h
  · exact Nat.mul_le_mul (Nat.le_trans h1 h3) (by omega)
  · rw [show U (lad M w) b c = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
/-- two vertices on the second side -/
theorem pair_second {b c : Nat} (hbc : b < c) (hb : M ≤ b) (hc : c < 2 * M) : U (lad M w) b c * R (lad M w) (2 * M) b c ≤ (w - (c - b)) * (3 * w + 1 - (c - b)) := by
  have h1 : R (lad M w) (2 * M) b c ≤ w - (c - b) := by
    unfold R
    have := sumN_interval (fun j => lad M w b (c + 1 + j)) (fun _ => lad_le M w _ _) (2 * M - 1 - c) 0 (w - (c - b)) fun j hj h => by
      have := lad_ne M w h
      unfold rung at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      omega
    omega
  have h2 : U (lad M w) b c ≤ (2 * w + 1) + (w - (c - b)) := by
    unfold U
    have h3 := sumN_split (fun a => lad M w a c) M (b - M)
    rw [show M + (b - M) = b by omega] at h3
    rw [h3]
    refine Nat.add_le_add ?_ ?_
    · have := sumN_interval (fun a => lad M w a c) (fun _ => lad_le M w _ _) M (2 * M - 1 - c - w) (2 * M - 1 - c + w + 1) fun a ha h => by
        have := lad_ne M w h
        unfold rung at this
        rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this
        omega
      omega
    · have := sumN_interval (fun i => lad M w (M + i) c) (fun _ => lad_le M w _ _) (b - M) (b - M - (w - (c - b))) (b - M) fun i hi h => by
        have := lad_ne M w h
        unfold rung at this
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
        omega
      omega
  rcases Nat.lt_or_ge (c - b) w with h | h
  · rw [Nat.mul_comm]; exact Nat.mul_le_mul h1 (by omega)
  · rw [show R (lad M w) (2 * M) b c = 0 by omega, Nat.mul_zero]; exact Nat.zero_le _
/-- one vertex on each side; the rungs are `b` and `r` -/
theorem pair_both {b c : Nat} (hb : b < M) (hc : M ≤ c) (hc' : c < 2 * M) :
    U (lad M w) b c * R (lad M w) (2 * M) b c ≤ (w + b - (2 * M - 1 - c)) * (w + (2 * M - 1 - c) - b) := by
  have h1 : U (lad M w) b c ≤ b - (2 * M - 1 - c - w) := by
    unfold U
    refine sumN_interval _ (fun _ => lad_le M w _ _) b (2 * M - 1 - c - w) b fun a ha h => ?_
    have := lad_ne M w h
    unfold rung at this
    rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this
    omega
  have h1' : 2 * M - 1 - c + w < b → U (lad M w) b c ≤ 2 * w + 1 := by
    intro _
    unfold U
    have := sumN_interval (fun a => lad M w a c) (fun _ => lad_le M w _ _) b (2 * M - 1 - c - w) (2 * M - 1 - c + w + 1) fun a ha h => by
      have := lad_ne M w h
      unfold rung at this
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this
      omega
    omega
  have h2 : R (lad M w) (2 * M) b c ≤ (2 * M - 1 - c) - (b - w) := by
    unfold R
    have := sumN_interval (fun j => lad M w b (c + 1 + j)) (fun _ => lad_le M w _ _) (2 * M - 1 - c) 0 ((2 * M - 1 - c) - (b - w)) fun j hj h => by
      have := lad_ne M w h
      unfold rung at this
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this
      omega
    omega
  exact Nat.mul_le_mul (by omega) (by omega)

/-! ## Sums -/
theorem sumN_mono (F : Nat → Nat) {m n : Nat} (h : m ≤ n) : sumN m F ≤ sumN n F := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [sumN_split]; exact Nat.le_add_right _ _
theorem sum_side (w : Nat) : ∀ m, m ≤ w → 6 * sumN m (fun i => (i + 1) * (2 * w + 2 + i)) = m * (m + 1) * (6 * w + 4 + 2 * m)
  | 0, _ => by simp [sumN]
  | m + 1, h => by
    have ih := sum_side w m (by omega)
    simp only [sumN]
    grind
/-- the pairs on one side of the ladder: `(w - j) (3 w + 1 - j)` for the difference `j` -/
theorem sum_row (w n : Nat) (hw : 1 ≤ w) : 6 * sumN n (fun j => (w - (j + 1)) * (3 * w + 1 - (j + 1))) ≤ (w - 1) * w * (8 * w + 2) := by
  have h0 := sum_side w (w - 1) (by omega)
  have h1 : sumN n (fun j => (w - (j + 1)) * (3 * w + 1 - (j + 1))) ≤ sumN (w - 1 + n) fun j => (w - (j + 1)) * (3 * w + 1 - (j + 1)) := sumN_mono _ (by omega)
  have h2 : sumN (w - 1 + n) (fun j => (w - (j + 1)) * (3 * w + 1 - (j + 1))) = sumN (w - 1) fun i => (i + 1) * (2 * w + 2 + i) := by
    rw [sumN_split, sumN_congr (n := n) (G := fun _ => 0) fun j _ => by rw [show w - (w - 1 + j + 1) = 0 by omega, Nat.zero_mul], sumN_zero, Nat.add_zero,
      ← sumN_rev fun i => (i + 1) * (2 * w + 2 + i)]
    exact sumN_congr fun j hj => by congr 1 <;> omega
  rw [h2] at h1
  have h3 : (w - 1) * (w - 1 + 1) * (6 * w + 4 + 2 * (w - 1)) = (w - 1) * w * (8 * w + 2) := by
    rw [show w - 1 + 1 = w by omega, show 6 * w + 4 + 2 * (w - 1) = 8 * w + 2 by omega]
  omega
theorem sum_parabola (N : Nat) (hN : 2 ≤ N) : ∀ m, m ≤ N → 6 * sumN (m + 1) (fun s => s * (N - s)) = (m + 1) * m * (3 * N - 2 * (m + 1) + 1)
  | 0, _ => by simp [sumN]
  | m + 1, h => by
    have ih := sum_parabola N hN m (by omega)
    rw [show sumN (m + 1 + 1) (fun s => s * (N - s)) = sumN (m + 1) (fun s => s * (N - s)) + (m + 1) * (N - (m + 1)) from rfl, Nat.mul_add, ih]
    obtain ⟨x, rfl⟩ : ∃ x, N = m + 1 + x := ⟨N - (m + 1), by omega⟩
    rw [show 3 * (m + 1 + x) - 2 * (m + 1) + 1 = m + 2 + 3 * x by omega, show 3 * (m + 1 + x) - 2 * (m + 1 + 1) + 1 = m + 3 * x by omega, show m + 1 + x - (m + 1) = x by omega]
    grind
/-- the pairs with one vertex on each side, for a fixed vertex on rung `r` -/
theorem sum_cross (w r M : Nat) : 6 * sumN M (fun b => (w + b - r) * (w + r - b)) ≤ 2 * w * (2 * w - 1) * (2 * w + 1) := by
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · subst h0
    rw [sumN_congr (G := fun _ => 0) fun b _ => ?_, sumN_zero]; · exact Nat.zero_le _
    rcases Nat.le_total b r with h | h
    · rw [show 0 + b - r = 0 by omega, Nat.zero_mul]
    · rw [show 0 + r - b = 0 by omega, Nat.mul_zero]
  · have h1 := sumN_split (fun u => (u - r) * (2 * w + r - u)) w M
    have h2 : sumN M (fun i => (w + i - r) * (2 * w + r - (w + i))) = sumN M fun b => (w + b - r) * (w + r - b) := sumN_congr fun b _ => by congr 1; omega
    have h3 := sumN_mono (fun u => (u - r) * (2 * w + r - u)) (show w + M ≤ r + (2 * w + (w + M)) by omega)
    have h4 := sumN_split (fun u => (u - r) * (2 * w + r - u)) r (2 * w + (w + M))
    have h5 : sumN r (fun u => (u - r) * (2 * w + r - u)) = 0 := by
      rw [sumN_congr (G := fun _ => 0) fun u hu => by rw [show u - r = 0 by omega, Nat.zero_mul], sumN_zero]
    have h6 : sumN (2 * w + (w + M)) (fun i => (r + i - r) * (2 * w + r - (r + i))) = sumN (2 * w + (w + M)) fun s => s * (2 * w - s) := sumN_congr fun s _ => by congr 1 <;> omega
    have h7 := sumN_split (fun s => s * (2 * w - s)) (2 * w) (w + M)
    have h8 : sumN (w + M) (fun i => (2 * w + i) * (2 * w - (2 * w + i))) = 0 := by
      rw [sumN_congr (G := fun _ => 0) fun i _ => by rw [show 2 * w - (2 * w + i) = 0 by omega, Nat.mul_zero], sumN_zero]
    have h9 := sum_parabola (2 * w) (by omega) (2 * w - 1) (by omega)
    rw [show 2 * w - 1 + 1 = 2 * w by omega, show 3 * (2 * w) - 2 * (2 * w) + 1 = 2 * w + 1 by omega] at h9
    omega

/-! ## The number of crossings -/
theorem ladder_crossings (M w : Nat) : X (lad M w) (2 * M) + M * (w * (2 * w + 1)) ≤ 4 * M * (w * w * w) := by
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · subst h0
    rw [X_middle, t2_congr (G := fun _ _ => 0) fun b c hbc hc => ?_]
    · unfold t2; simp only [sumN_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
    · refine Nat.eq_zero_of_le_zero ?_
      rcases Nat.lt_or_ge c M with h | h
      · have := pair_first M 0 hbc h
        rw [show 0 - (c - b) = 0 by omega, Nat.zero_mul] at this; exact this
      · rcases Nat.lt_or_ge b M with h1 | h1
        · have := pair_both M 0 h1 h hc
          refine Nat.le_trans this ?_
          rcases Nat.le_total b (2 * M - 1 - c) with h2 | h2
          · rw [show 0 + b - (2 * M - 1 - c) = 0 by omega, Nat.zero_mul]; exact Nat.le_refl _
          · rw [show 0 + (2 * M - 1 - c) - b = 0 by omega, Nat.mul_zero]; exact Nat.le_refl _
        · have := pair_second M 0 hbc h1 hc
          rw [show 0 - (c - b) = 0 by omega, Nat.zero_mul] at this; exact this
  · have row : ∀ n, 6 * sumN n (fun b => (w - (n - b)) * (3 * w + 1 - (n - b))) ≤ (w - 1) * w * (8 * w + 2) := by
      intro n
      have h := sum_row w n h0
      rw [← sumN_rev fun j => (w - (j + 1)) * (3 * w + 1 - (j + 1))] at h
      rw [sumN_congr (G := fun b => (w - (n - 1 - b + 1)) * (3 * w + 1 - (n - 1 - b + 1))) fun b hb => by rw [show n - 1 - b + 1 = n - b by omega]]
      exact h
    have first : ∀ c, c < M → 6 * sumN c (fun b => U (lad M w) b c * R (lad M w) (2 * M) b c) ≤ (w - 1) * w * (8 * w + 2) := by
      intro c hc
      refine Nat.le_trans (Nat.mul_le_mul_left 6 ?_) (row c)
      exact sumN_le fun b hb => pair_first M w hb hc
    have second : ∀ i, i < M → 6 * sumN (M + i) (fun b => U (lad M w) b (M + i) * R (lad M w) (2 * M) b (M + i)) ≤ (w - 1) * w * (8 * w + 2) + 2 * w * (2 * w - 1) * (2 * w + 1) := by
      intro i hi
      rw [sumN_split, Nat.mul_add]
      have a1 : 6 * sumN M (fun b => U (lad M w) b (M + i) * R (lad M w) (2 * M) b (M + i)) ≤ 2 * w * (2 * w - 1) * (2 * w + 1) := by
        refine Nat.le_trans (Nat.mul_le_mul_left 6 ?_) (sum_cross w (2 * M - 1 - (M + i)) M)
        exact sumN_le fun b hb => pair_both M w hb (by omega) (by omega)
      have a2 : 6 * sumN i (fun j => U (lad M w) (M + j) (M + i) * R (lad M w) (2 * M) (M + j) (M + i)) ≤ (w - 1) * w * (8 * w + 2) := by
        refine Nat.le_trans (Nat.mul_le_mul_left 6 ?_) (row i)
        refine sumN_le fun j hj => ?_
        have := pair_second M w (show M + j < M + i by omega) (by omega) (by omega)
        rw [show M + i - (M + j) = i - j by omega] at this
        exact this
      omega
    have total : 6 * X (lad M w) (2 * M) ≤ M * ((w - 1) * w * (8 * w + 2)) + M * ((w - 1) * w * (8 * w + 2) + 2 * w * (2 * w - 1) * (2 * w + 1)) := by
      have b1 := sumN_le first
      have b2 := sumN_le second
      rw [sumN_const, sumN_mul] at b1 b2
      have b3 := sumN_split (fun c => sumN c fun b => U (lad M w) b c * R (lad M w) (2 * M) b c) M M
      rw [X_middle]
      show 6 * sumN (2 * M) (fun c => sumN c fun b => U (lad M w) b c * R (lad M w) (2 * M) b c) ≤ _
      rw [← Nat.two_mul] at b3
      rw [b3, Nat.mul_add]
      exact Nat.add_le_add b1 b2
    obtain ⟨x, rfl⟩ : ∃ x, w = x + 1 := ⟨w - 1, by omega⟩
    rw [show x + 1 - 1 = x from rfl, show 2 * (x + 1) - 1 = 2 * x + 1 by omega, ← Nat.mul_add] at total
    have e1 : 6 * (4 * M * ((x + 1) * (x + 1) * (x + 1))) = M * (24 * ((x + 1) * (x + 1) * (x + 1))) := by grind
    have e2 : 6 * (M * ((x + 1) * (2 * (x + 1) + 1))) = M * (6 * ((x + 1) * (2 * (x + 1) + 1))) := by grind
    have e3 : x * (x + 1) * (8 * (x + 1) + 2) + (x * (x + 1) * (8 * (x + 1) + 2) + 2 * (x + 1) * (2 * x + 1) * (2 * (x + 1) + 1)) + 6 * ((x + 1) * (2 * (x + 1) + 1)) = 24 * ((x + 1) * (x + 1) * (x + 1)) := by grind
    have e4 := congrArg (M * ·) e3
    simp only [Nat.mul_add M] at e4 total
    omega
end

/-! ## The number of edges -/
theorem interval_le (F : Nat → Nat) (n l r : Nat) (hr : r ≤ n) (h : ∀ i, l ≤ i → i < r → 1 ≤ F i) : r - l ≤ sumN n F := by
  have key : ∀ m, m ≤ r → m - l ≤ sumN m F := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have ih := ih (by omega)
      simp only [sumN]
      rcases Nat.lt_or_ge m l with h1 | h1
      · omega
      · have := h m h1 (by omega); omega
  exact Nat.le_trans (key r (Nat.le_refl r)) (sumN_mono F hr)
theorem sum_min (w : Nat) : ∀ M, 2 * w * M ≤ 2 * sumN M (fun b => min w b) + w * (w + 1)
  | 0 => by simp
  | M + 1 => by
    have ih := sum_min w M
    simp only [sumN]
    rcases Nat.lt_or_ge M w with h | h
    · have key : ∀ m, m ≤ w → 2 * sumN m (fun b => min w b) = m * (m - 1) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          have ih := ih (by omega)
          simp only [sumN]
          rw [Nat.mul_add, ih, show min w m = m by omega]
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0; rfl
          · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
            rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; grind
      have h1 := key (M + 1) (by omega)
      simp only [sumN, Nat.add_sub_cancel] at h1
      rw [h1]
      obtain ⟨x, rfl⟩ : ∃ x, w = M + 1 + x := ⟨w - (M + 1), by omega⟩
      have : (M + 1) * M + (M + 1 + x) * (M + 1 + x + 1) = 2 * (M + 1 + x) * (M + 1) + x * (x + 1) := by grind
      omega
    · rw [show min w M = w by omega, Nat.mul_add, Nat.mul_add]; omega
theorem ladder_edges (M w : Nat) : M * (4 * w + 1) ≤ t2 (2 * M) (lad M w) + 2 * (w * (w + 1)) := by
  have side1 : ∀ c, c < M → min w c ≤ sumN c fun a => lad M w a c := by
    intro c hc
    have := interval_le (fun a => lad M w a c) c (c - w) c (Nat.le_refl c) fun a h1 h2 => by
      unfold lad rung
      rw [ite_eq_left (by omega : a < M), ite_eq_left hc, ite_eq_left ⟨by omega, by omega⟩]; exact Nat.le_refl 1
    omega
  have side2 : ∀ i, i < M → min w i + (min w i + min w (M - 1 - i) + 1) ≤ sumN (M + i) fun a => lad M w a (M + i) := by
    intro i hi
    rw [sumN_split]
    have h1 := interval_le (fun a => lad M w a (M + i)) M (M - 1 - i - w) (min M (M - 1 - i + w + 1)) (by omega) fun a h1 h2 => by
      unfold lad rung
      rw [ite_eq_left (by omega : a < M), ite_eq_right (by omega : ¬ M + i < M), ite_eq_left ⟨by omega, by omega⟩]; exact Nat.le_refl 1
    have h2 := interval_le (fun j => lad M w (M + j) (M + i)) i (i - w) i (Nat.le_refl i) fun j h1 h2 => by
      unfold lad rung
      rw [ite_eq_right (by omega : ¬ M + j < M), ite_eq_right (by omega : ¬ M + i < M), ite_eq_left ⟨by omega, by omega⟩]; exact Nat.le_refl 1
    omega
  have h1 := sumN_le side1
  have h2 := sumN_le side2
  rw [sumN_add, sumN_add, sumN_add, sumN_const, sumN_rev fun b => min w b] at h2
  have h3 := sumN_split (fun c => sumN c fun a => lad M w a c) M M
  rw [← Nat.two_mul] at h3
  have h4 := sum_min w M
  have h5 : t2 (2 * M) (lad M w) = sumN (2 * M) fun c => sumN c fun a => lad M w a c := rfl
  have h6 : M * (4 * w + 1) = 2 * (2 * w * M) + M := by grind
  have h7 : sumN M (min w) = sumN M fun b => min w b := rfl
  omega

theorem ladder_edges_le (M w : Nat) : t2 (2 * M) (lad M w) ≤ 2 * M * (3 * w + 1) := by
  have h : ∀ c, c < 2 * M → (sumN c fun a => lad M w a c) ≤ 3 * w + 1 := by
    intro c hc
    rcases Nat.lt_or_ge c M with h | h
    · have := sumN_interval (fun a => lad M w a c) (fun _ => lad_le M w _ _) c (c - w) c fun a ha h' => by
        have := lad_ne M w h'
        unfold rung at this
        rw [ite_eq_left (by omega : a < M), ite_eq_left h] at this
        omega
      omega
    · have h3 := sumN_split (fun a => lad M w a c) M (c - M)
      rw [show M + (c - M) = c by omega] at h3
      have h1 := sumN_interval (fun a => lad M w a c) (fun _ => lad_le M w _ _) M (2 * M - 1 - c - w) (2 * M - 1 - c + w + 1) fun a ha h' => by
        have := lad_ne M w h'
        unfold rung at this
        rw [ite_eq_left ha, ite_eq_right (by omega : ¬ c < M)] at this
        omega
      have h2 := sumN_interval (fun i => lad M w (M + i) c) (fun _ => lad_le M w _ _) (c - M) (c - M - w) (c - M) fun i hi h' => by
        have := lad_ne M w h'
        unfold rung at this
        rw [ite_eq_right (by omega : ¬ M + i < M), ite_eq_right (by omega : ¬ c < M)] at this
        omega
      omega
  have := sumN_le h
  rw [sumN_const] at this
  exact this

theorem ladder_degree (M w v : Nat) (hv : v < 2 * M) : sumN (2 * M) (fun i => if i ≠ v ∧ lad M w v i = 1 then 1 else 0) ≤ 4 * w + 1 := by
  have h0 : ∀ i, (if i ≠ v ∧ lad M w v i = 1 then 1 else 0) ≤ 1 := fun i => by split <;> omega
  have h1 : ∀ i, (if i ≠ v ∧ lad M w v i = 1 then 1 else 0) ≠ 0 → i ≠ v ∧ rung M v ≤ rung M i + w ∧ rung M i ≤ rung M v + w := by
    intro i h
    by_cases h2 : i ≠ v ∧ lad M w v i = 1
    · exact ⟨h2.1, lad_ne M w (by omega)⟩
    · rw [ite_eq_right h2] at h; exact absurd rfl h
  have h3 := sumN_split (fun i => if i ≠ v ∧ lad M w v i = 1 then 1 else 0) M M
  rw [← Nat.two_mul] at h3
  rcases Nat.lt_or_ge v M with h | h
  · -- first side: the vertices before and behind `v`
    have h4 := sumN_split (fun i => if i ≠ v ∧ lad M w v i = 1 then 1 else 0) v (M - v)
    rw [show v + (M - v) = M by omega] at h4
    have a1 := sumN_interval (fun i => if i ≠ v ∧ lad M w v i = 1 then 1 else 0) h0 v (v - w) v fun i hi hne => by
      have := h1 i hne
      unfold rung at this
      rw [ite_eq_left h, ite_eq_left (by omega : i < M)] at this
      omega
    have a2 := sumN_interval (fun i => if v + i ≠ v ∧ lad M w v (v + i) = 1 then 1 else 0) (fun i => h0 (v + i)) (M - v) 1 (w + 1) fun i hi hne => by
      have := h1 (v + i) hne
      unfold rung at this
      rw [ite_eq_left h, ite_eq_left (by omega : v + i < M)] at this
      omega
    have a3 := sumN_interval (fun i => if M + i ≠ v ∧ lad M w v (M + i) = 1 then 1 else 0) (fun i => h0 (M + i)) M (M - 1 - v - w) (M - 1 - v + w + 1) fun i hi hne => by
      have := h1 (M + i) hne
      unfold rung at this
      rw [ite_eq_left h, ite_eq_right (by omega : ¬ M + i < M)] at this
      omega
    omega
  · have h4 := sumN_split (fun i => if M + i ≠ v ∧ lad M w v (M + i) = 1 then 1 else 0) (v - M) (2 * M - v)
    rw [show v - M + (2 * M - v) = M by omega] at h4
    have a1 := sumN_interval (fun i => if M + i ≠ v ∧ lad M w v (M + i) = 1 then 1 else 0) (fun i => h0 (M + i)) (v - M) (v - M - w) (v - M) fun i hi hne => by
      have := h1 (M + i) hne
      unfold rung at this
      rw [ite_eq_right (by omega : ¬ v < M), ite_eq_right (by omega : ¬ M + i < M)] at this
      omega
    have a2 := sumN_interval (fun i => if M + (v - M + i) ≠ v ∧ lad M w v (M + (v - M + i)) = 1 then 1 else 0) (fun i => h0 (M + (v - M + i))) (2 * M - v) 1 (w + 1) fun i hi hne => by
      have := h1 (M + (v - M + i)) hne
      unfold rung at this
      rw [ite_eq_right (by omega : ¬ v < M), ite_eq_right (by omega : ¬ M + (v - M + i) < M)] at this
      omega
    have a3 := sumN_interval (fun i => if i ≠ v ∧ lad M w v i = 1 then 1 else 0) h0 M (2 * M - 1 - v - w) (2 * M - 1 - v + w + 1) fun i hi hne => by
      have := h1 i hne
      unfold rung at this
      rw [ite_eq_right (by omega : ¬ v < M), ite_eq_left hi] at this
      omega
    omega

/-! ## The drawing -/
/-- the ladder with `M` rungs as a drawing on one page -/
def ladderDrawing (M w : Nat) : GraphDrawing (2 * M) 1 where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := if lad M w i.val j.val = 1 then some 0 else none
  page_symm i j := by
    have : lad M w i.val j.val = lad M w j.val i.val := by
      unfold lad
      by_cases h : rung M i.val ≤ rung M j.val + w ∧ rung M j.val ≤ rung M i.val + w
      · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩]
    rw [this]
/-- For all `M` and `w` there is a graph with `2 M` vertices, maximum degree at most `4 w + 1` and at least `M (4 w + 1) - 2 w (w + 1)` edges and a drawing on one page with at most `M w (4 w² - 2 w - 1)` crossings. -/
theorem ladderDrawing_spec (M w : Nat) : M * (4 * w + 1) ≤ (ladderDrawing M w).edges + 2 * (w * (w + 1)) ∧ (ladderDrawing M w).crossings + M * (w * (2 * w + 1)) ≤ 4 * M * (w * w * w) ∧
    (ladderDrawing M w).edges ≤ 2 * M * (3 * w + 1) ∧ ∀ v, (ladderDrawing M w).degree v ≤ 4 * w + 1 := by
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0; exact ⟨by simp [GraphDrawing.edges, sumFin], by simp [GraphDrawing.crossings, sumFin], by simp [GraphDrawing.edges, sumFin], fun v => v.elim0⟩
  · have hn : 0 < 2 * M := by omega
    have h1 : ∀ F : Fin (2 * M) → Nat, sumFin (2 * M) F = sumN (2 * M) fun i => F ⟨i % (2 * M), Nat.mod_lt _ hn⟩ := by
      intro F
      unfold sumFin
      rw [sum_list ⟨0, hn⟩, List.length_finRange]
      refine sumN_congr fun i hi => congrArg F (Fin.ext ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
      simp [Nat.mod_eq_of_lt hi]
    have h2 : ∀ i j, i < 2 * M → j < 2 * M → ((ladderDrawing M w).pos ⟨i % (2 * M), Nat.mod_lt _ hn⟩ < (ladderDrawing M w).pos ⟨j % (2 * M), Nat.mod_lt _ hn⟩ ↔ i < j) := by
      intro i j hi hj
      show i % (2 * M) < j % (2 * M) ↔ _
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    have h3 : ∀ a b, a < 2 * M → b < 2 * M → code ((ladderDrawing M w).page ⟨a % (2 * M), Nat.mod_lt _ hn⟩ ⟨b % (2 * M), Nat.mod_lt _ hn⟩) = 1 - lad M w a b := by
      intro a b ha hb
      show code (if lad M w (a % (2 * M)) (b % (2 * M)) = 1 then some 0 else none) = _
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      have := lad_le M w a b
      by_cases h : lad M w a b = 1
      · rw [ite_eq_left h, h]; rfl
      · rw [ite_eq_right h, show lad M w a b = 0 by omega]; rfl
    have hdeg : ∀ v, (ladderDrawing M w).degree v ≤ 4 * w + 1 := by
      intro v
      unfold GraphDrawing.degree
      rw [h1]
      refine Nat.le_trans (Nat.le_of_eq (sumN_congr fun i hi => ?_)) (ladder_degree M w v.val v.isLt)
      have a1 : (⟨i % (2 * M), Nat.mod_lt _ hn⟩ : Fin (2 * M)) ≠ v ↔ i ≠ v.val := by
        rw [Ne, Fin.ext_iff]
        show ¬ i % (2 * M) = v.val ↔ _
        rw [Nat.mod_eq_of_lt hi]
      have a2 : (ladderDrawing M w).page v ⟨i % (2 * M), Nat.mod_lt _ hn⟩ ≠ none ↔ lad M w v.val i = 1 := by
        show (if lad M w v.val (i % (2 * M)) = 1 then some 0 else none) ≠ none ↔ _
        rw [Nat.mod_eq_of_lt hi]
        by_cases h : lad M w v.val i = 1 <;> simp [h]
      by_cases h : i ≠ v.val ∧ lad M w v.val i = 1
      · rw [ite_eq_left h, ite_eq_left ⟨a1.2 h.1, a2.2 h.2⟩]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨a1.1 h'.1, a2.1 h'.2⟩]
    rw [ordered_edges _ _ h1 h2, ordered_crossings _ _ h1 h2]
    obtain ⟨col, hcol⟩ : ∃ col : Nat → Nat → Nat, (fun a b => code ((ladderDrawing M w).page ⟨a % (2 * M), Nat.mod_lt _ hn⟩ ⟨b % (2 * M), Nat.mod_lt _ hn⟩)) = col := ⟨_, rfl⟩
    have h4 : ∀ a b, a < 2 * M → b < 2 * M → col a b = 1 - lad M w a b := by rw [← hcol]; exact h3
    rw [hcol]
    have e1 : E col 1 (2 * M) = t2 (2 * M) (lad M w) := by
      unfold E
      refine t2_congr fun a b hab hb => ?_
      rw [h4 a b (by omega) hb]
      have := lad_le M w a b
      split <;> omega
    have e2 : TG col 1 (2 * M) = X (lad M w) (2 * M) := by
      unfold TG X
      refine t4_congr fun a b c d hab hbc hcd hd => ?_
      rw [h4 a c (by omega) (by omega), h4 b d (by omega) hd]
      rcases bit_cases (lad_le M w a c) with h6 | h6 <;> rcases bit_cases (lad_le M w b d) with h7 | h7 <;> rw [h6, h7] <;> simp
    rw [e1, e2]
    exact ⟨ladder_edges M w, ladder_crossings M w, ladder_edges_le M w, hdeg⟩
theorem ladderDrawing_edges (M w : Nat) : M * (4 * w + 1) ≤ (ladderDrawing M w).edges + 2 * (w * (w + 1)) := (ladderDrawing_spec M w).1
theorem ladder (M w : Nat) : ∃ D : GraphDrawing (2 * M) 1, M * (4 * w + 1) ≤ D.edges + 2 * (w * (w + 1)) ∧ D.crossings + M * (w * (2 * w + 1)) ≤ 4 * M * (w * w * w) ∧ D.edges ≤ 2 * M * (3 * w + 1) ∧
    ∀ v, D.degree v ≤ 4 * w + 1 := ⟨ladderDrawing M w, ladderDrawing_spec M w⟩
end KPageCrossing
