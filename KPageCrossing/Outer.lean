import KPageCrossing.Ladder
/-! One page: every edge of the ladder with parameter `w` is crossed at most `w (3 w - 2)` times. -/
namespace KPageCrossing

theorem sumN_three (F : Nat → Nat) (hF : ∀ i, F i ≤ 1) (n l1 r1 l2 r2 l3 r3 : Nat)
    (h : ∀ i, i < n → F i ≠ 0 → (l1 ≤ i ∧ i < r1) ∨ (l2 ≤ i ∧ i < r2) ∨ (l3 ≤ i ∧ i < r3)) : sumN n F ≤ (r1 - l1) + (r2 - l2) + (r3 - l3) := by
  let G : Nat → Nat → Nat → Nat := fun l r i => if l ≤ i ∧ i < r then F i else 0
  have hG : ∀ l r, sumN n (G l r) ≤ r - l := by
    intro l r
    refine sumN_interval _ (fun i => ?_) n l r fun i _ h1 => ?_
    · show (if l ≤ i ∧ i < r then F i else 0) ≤ 1
      split
      · exact hF i
      · omega
    · apply Classical.byContradiction
      intro h2
      exact h1 (ite_eq_right h2)
  have h1 : sumN n F ≤ sumN n fun i => G l1 r1 i + G l2 r2 i + G l3 r3 i := by
    refine sumN_le fun i hi => ?_
    show F i ≤ (if l1 ≤ i ∧ i < r1 then F i else 0) + (if l2 ≤ i ∧ i < r2 then F i else 0) + (if l3 ≤ i ∧ i < r3 then F i else 0)
    by_cases h0 : F i = 0
    · rw [h0]; exact Nat.zero_le _
    · rcases h i hi h0 with h2 | h2 | h2
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_left (c := l2 ≤ i ∧ i < r2) h2]; omega
      · rw [ite_eq_left (c := l3 ≤ i ∧ i < r3) h2]; omega
  rw [sumN_add, sumN_add] at h1
  have := hG l1 r1
  have := hG l2 r2
  have := hG l3 r3
  omega
/-- a sum with summands only between `u` and `v` -/
theorem sumN_between (F : Nat → Nat) (n u v : Nat) (huv : u < v) (hv : v ≤ n) (h : ∀ a, a < n → ¬ (u < a ∧ a < v) → F a = 0) :
    sumN n F = sumN (v - u - 1) fun i => F (u + 1 + i) := by
  have h1 := sumN_split F (u + 1) ((v - u - 1) + (n - v))
  have h2 := sumN_split (fun i => F (u + 1 + i)) (v - u - 1) (n - v)
  rw [show u + 1 + ((v - u - 1) + (n - v)) = n by omega, h2] at h1
  rw [h1, sumN_congr (n := u + 1) (G := fun _ => 0) fun i hi => h i (by omega) (by omega), sumN_zero,
    sumN_congr (n := n - v) (G := fun _ => 0) fun i hi => h _ (by omega) (by omega), sumN_zero]
  omega
theorem sum_steps (m : Nat) : ∀ K, 2 * sumN K (fun i => m - 1 - i) ≤ m * (m - 1) := by
  have h : ∀ K, K ≤ m → 2 * sumN K (fun i => m - 1 - i) + (m - K) * (m - K - 1) = m * (m - 1) := by
    intro K hK
    induction K with
    | zero => simp [sumN]
    | succ K ih =>
      have ih := ih (by omega)
      simp only [sumN]
      obtain ⟨x, hx⟩ : ∃ x, m - K = x + 1 := ⟨m - K - 1, by omega⟩
      rw [hx] at ih
      rw [show m - (K + 1) = x by omega, show m - 1 - K = x by omega]
      cases x with
      | zero => simp at ih ⊢; omega
      | succ x =>
        rw [show x + 1 + 1 - 1 = x + 1 by omega] at ih
        rw [show x + 1 - 1 = x by omega]
        have : (x + 1 + 1) * (x + 1) = (x + 1) * x + 2 * (x + 1) := by grind
        omega
  intro K
  rcases Nat.le_total K m with h1 | h1
  · have := h K h1; omega
  · have h2 := h m (Nat.le_refl m)
    have h3 : sumN K (fun i => m - 1 - i) = sumN m fun i => m - 1 - i := by
      have := sumN_split (fun i => m - 1 - i) m (K - m)
      rw [show m + (K - m) = K by omega] at this
      rw [this, sumN_congr (n := K - m) (G := fun _ => 0) fun i _ => by omega, sumN_zero, Nat.add_zero]
    rw [h3]; omega

section
variable (M w : Nat)
/-- the edge from `a` to `b` crosses the edge from `u` to `v` -/
def ind (u v a b : Nat) : Nat := if (u < a ∧ a < v) ∧ (b < u ∨ v < b) ∧ lad M w a b = 1 then 1 else 0
theorem ind_le (u v a b : Nat) : ind M w u v a b ≤ 1 := by unfold ind; split <;> omega
theorem ind_ne {u v a b : Nat} (h : ind M w u v a b ≠ 0) : (u < a ∧ a < v) ∧ (b < u ∨ v < b) ∧ rung M a ≤ rung M b + w ∧ rung M b ≤ rung M a + w := by
  unfold ind at h
  by_cases h1 : (u < a ∧ a < v) ∧ (b < u ∨ v < b) ∧ lad M w a b = 1
  · exact ⟨h1.1, h1.2.1, lad_ne M w (by omega)⟩
  · rw [ite_eq_right h1] at h; exact absurd rfl h
/-- number of edges that cross the edge from `u` to `v` -/
def rho (u v : Nat) : Nat := sumN (2 * M) fun a => sumN (2 * M) fun b => ind M w u v a b
theorem rho_between {u v : Nat} (huv : u < v) (hv : v < 2 * M) : rho M w u v = sumN (v - u - 1) fun i => sumN (2 * M) fun b => ind M w u v (u + 1 + i) b := by
  unfold rho
  refine sumN_between _ (2 * M) u v huv (by omega) fun a _ h => ?_
  rw [sumN_congr (G := fun _ => 0) fun b _ => ?_, sumN_zero]
  unfold ind
  exact ite_eq_right fun h' => h h'.1

theorem same_bound (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ w) : (j - 1) * (4 * w + 1 - j) ≤ w * (3 * w - 2) := by
  obtain ⟨x, rfl⟩ : ∃ x, j = x + 1 := ⟨j - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, w = x + 1 + y := ⟨w - (x + 1), by omega⟩
  rw [show x + 1 - 1 = x by omega, show 4 * (x + 1 + y) + 1 - (x + 1) = 3 * x + 4 * y + 4 by omega, show 3 * (x + 1 + y) - 2 = 3 * x + 3 * y + 1 by omega]
  have : (x + 1 + y) * (3 * x + 3 * y + 1) = x * (3 * x + 4 * y + 4) + (2 * (x + 1 + y) * y + (1 + y) * (1 + y)) := by grind
  omega
theorem rho_first {u v : Nat} (huv : u < v) (hv : v < M) (h : lad M w u v ≠ 0) : rho M w u v ≤ w * (3 * w - 2) := by
  have h0 := lad_ne M w h
  unfold rung at h0
  rw [ite_eq_left (by omega), ite_eq_left hv] at h0
  rw [rho_between M w huv (by omega)]
  refine Nat.le_trans (sumN_le (G := fun _ => 4 * w + 1 - (v - u)) fun i hi => ?_) ?_
  · have := sumN_three (fun b => ind M w u v (u + 1 + i) b) (fun _ => ind_le M w _ _ _ _) (2 * M) (u + 1 + i - w) u (v + 1) (u + 1 + i + w + 1) (2 * M - 1 - (u + 1 + i) - w) (2 * M - 1 - (u + 1 + i) + w + 1) fun b hb h' => by
      have := ind_ne M w h'
      unfold rung at this
      rw [ite_eq_left (by omega)] at this
      by_cases hb' : b < M
      · rw [ite_eq_left hb'] at this; omega
      · rw [ite_eq_right hb'] at this; omega
    omega
  · rw [sumN_const]
    exact same_bound w (v - u) (by omega) (by omega)
theorem rho_second {u v : Nat} (huv : u < v) (hu : M ≤ u) (hv : v < 2 * M) (h : lad M w u v ≠ 0) : rho M w u v ≤ w * (3 * w - 2) := by
  have h0 := lad_ne M w h
  unfold rung at h0
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
  rw [rho_between M w huv hv]
  refine Nat.le_trans (sumN_le (G := fun _ => 4 * w + 1 - (v - u)) fun i hi => ?_) ?_
  · have := sumN_three (fun b => ind M w u v (u + 1 + i) b) (fun _ => ind_le M w _ _ _ _) (2 * M) (u + 1 + i - w) u (v + 1) (u + 1 + i + w + 1) (2 * M - 1 - (u + 1 + i) - w) (2 * M - 1 - (u + 1 + i) + w + 1) fun b hb h' => by
      have := ind_ne M w h'
      unfold rung at this
      rw [ite_eq_right (by omega)] at this
      by_cases hb' : b < M
      · rw [ite_eq_left hb'] at this; omega
      · rw [ite_eq_right hb'] at this; omega
    omega
  · rw [sumN_const]
    exact same_bound w (v - u) (by omega) (by omega)
theorem rho_both {u v : Nat} (hu : u < M) (hv : M ≤ v) (hv' : v < 2 * M) (h : lad M w u v ≠ 0) : rho M w u v ≤ w * (3 * w - 2) := by
  have h0 := lad_ne M w h
  unfold rung at h0
  rw [ite_eq_left hu, ite_eq_right (by omega)] at h0
  obtain ⟨s, hs⟩ : ∃ s, 2 * M - 1 - v = s := ⟨_, rfl⟩
  rw [hs] at h0
  rw [rho_between M w (by omega) hv']
  have h1 := sumN_split (fun i => sumN (2 * M) fun b => ind M w u v (u + 1 + i) b) (M - u - 1) (v - M)
  rw [show M - u - 1 + (v - M) = v - u - 1 by omega] at h1
  rw [h1]
  have h2 : (sumN (M - u - 1) fun i => sumN (2 * M) fun b => ind M w u v (u + 1 + i) b) ≤ sumN (M - u - 1) fun i => (w - 1 - i) + (w + s - u - 1 - i) := by
    refine sumN_le fun i hi => ?_
    have := sumN_three (fun b => ind M w u v (u + 1 + i) b) (fun _ => ind_le M w _ _ _ _) (2 * M) (u + 1 + i - w) u (v + 1) (2 * M - (u + 1 + i) + w) 0 0 fun b hb h' => by
      have := ind_ne M w h'
      unfold rung at this
      rw [ite_eq_left (by omega)] at this
      by_cases hb' : b < M
      · rw [ite_eq_left hb'] at this; omega
      · rw [ite_eq_right hb'] at this; omega
    omega
  have h3 : (sumN (v - M) fun i => sumN (2 * M) fun b => ind M w u v (u + 1 + (M - u - 1 + i)) b) ≤ sumN (v - M) fun i => (w - 1 - i) + (w + u - s - 1 - i) := by
    rw [← sumN_rev]
    refine sumN_le fun i hi => ?_
    show (sumN (2 * M) fun b => ind M w u v (u + 1 + (M - u - 1 + (v - M - 1 - i))) b) ≤ _
    rw [show u + 1 + (M - u - 1 + (v - M - 1 - i)) = v - 1 - i by omega]
    have := sumN_three (fun b => ind M w u v (v - 1 - i) b) (fun _ => ind_le M w _ _ _ _) (2 * M) (s + 1 + i - w) u (v + 1) (v - 1 - i + w + 1) 0 0 fun b hb h' => by
      have := ind_ne M w h'
      unfold rung at this
      rw [ite_eq_right (by omega)] at this
      by_cases hb' : b < M
      · rw [ite_eq_left hb'] at this; omega
      · rw [ite_eq_right hb'] at this; omega
    omega
  rw [sumN_add] at h2 h3
  have a1 := sum_steps w (M - u - 1)
  have a2 := sum_steps w (v - M)
  have a3 := sum_steps (w + s - u) (M - u - 1)
  have a4 := sum_steps (w + u - s) (v - M)
  obtain ⟨x, hx⟩ : ∃ x, w + s - u = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, w + u - s = y := ⟨_, rfl⟩
  have hxy : x + y = 2 * w := by omega
  rw [hx] at a3 h2
  rw [hy] at a4 h3
  have h2' : (sumN (M - u - 1) fun i => sumN (2 * M) fun b => ind M w u v (u + 1 + i) b) ≤ (sumN (M - u - 1) fun i => w - 1 - i) + sumN (M - u - 1) fun i => x - 1 - i := h2
  have h3' : (sumN (v - M) fun i => sumN (2 * M) fun b => ind M w u v (u + 1 + (M - u - 1 + i)) b) ≤ (sumN (v - M) fun i => w - 1 - i) + sumN (v - M) fun i => y - 1 - i := h3
  have key : x * (x - 1) + y * (y - 1) + 2 * (w * (w - 1)) ≤ 2 * (w * (3 * w - 2)) := by
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      rw [show x = 0 by omega, show y = 0 by omega]; simp
    · have b1 : ∀ z : Nat, z * (z - 1) + z = z * z := by
        intro z
        cases z with
        | zero => rfl
        | succ z => rw [show z + 1 - 1 = z by omega]; grind
      have b2 : w * (3 * w - 2) + 2 * w = 3 * (w * w) := by
        obtain ⟨t, rfl⟩ : ∃ t, w = t + 1 := ⟨w - 1, by omega⟩
        rw [show 3 * (t + 1) - 2 = 3 * t + 1 by omega]; grind
      have b3 : x * x + y * y + 2 * (x * y) = 4 * (w * w) := by
        have : (x + y) * (x + y) = (2 * w) * (2 * w) := by rw [hxy]
        grind
      have := b1 x
      have := b1 y
      have := b1 w
      omega
  omega
theorem rho_le {u v : Nat} (huv : u < v) (hv : v < 2 * M) (h : lad M w u v ≠ 0) : rho M w u v ≤ w * (3 * w - 2) := by
  rcases Nat.lt_or_ge v M with h1 | h1
  · exact rho_first M w huv h1 h
  · rcases Nat.lt_or_ge u M with h2 | h2
    · exact rho_both M w h2 h1 hv h
    · exact rho_second M w huv h2 hv h
end

/-- There are drawings on one page with `2 M` vertices and at least `M (4 w + 1) - 2 w (w + 1)` edges in which every edge is crossed at most `w (3 w - 2)` times. -/
theorem outer_planar_density (w M : Nat) : ∃ D : GraphDrawing (2 * M) 1, M * (4 * w + 1) ≤ D.edges + 2 * (w * (w + 1)) ∧
    ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ w * (3 * w - 2) := by
  refine ⟨ladderDrawing M w, ladderDrawing_edges M w, fun u v huv h => ?_⟩
  have hn : 0 < 2 * M := by have := u.isLt; omega
  have h1 : ∀ F : Fin (2 * M) → Nat, sumFin (2 * M) F = sumN (2 * M) fun i => F ⟨i % (2 * M), Nat.mod_lt _ hn⟩ := by
    intro F
    unfold sumFin
    rw [sum_list ⟨0, hn⟩, List.length_finRange]
    refine sumN_congr fun i hi => congrArg F (Fin.ext ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
    simp [Nat.mod_eq_of_lt hi]
  have h2 : lad M w u.val v.val = 1 := by
    apply Classical.byContradiction
    intro h'
    exact h (ite_eq_right h')
  refine Nat.le_trans (Nat.le_of_eq ?_) (rho_le M w (u := u.val) (v := v.val) huv v.isLt (by omega))
  unfold GraphDrawing.edgeCrossings rho
  rw [h1]
  refine sumN_congr fun a ha => ?_
  rw [h1]
  refine sumN_congr fun b hb => ?_
  have e1 : (ladderDrawing M w).page u v = some 0 := ite_eq_left h2
  have e2 : (ladderDrawing M w).page ⟨a % (2 * M), Nat.mod_lt _ hn⟩ ⟨b % (2 * M), Nat.mod_lt _ hn⟩ = some 0 ↔ lad M w a b = 1 := by
    show (if lad M w (a % (2 * M)) (b % (2 * M)) = 1 then some 0 else none) = some 0 ↔ _
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    by_cases h' : lad M w a b = 1 <;> simp [h']
  have e3 : ((u.val < a % (2 * M) ∧ a % (2 * M) < v.val) ∧ (b % (2 * M) < u.val ∨ v.val < b % (2 * M)) ∧ (ladderDrawing M w).page u v ≠ none ∧
      (ladderDrawing M w).page ⟨a % (2 * M), Nat.mod_lt _ hn⟩ ⟨b % (2 * M), Nat.mod_lt _ hn⟩ = (ladderDrawing M w).page u v) ↔
      ((u.val < a ∧ a < v.val) ∧ (b < u.val ∨ v.val < b) ∧ lad M w a b = 1) := by
    rw [e1, e2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    simp
  show (if _ then 1 else 0) = ind M w u.val v.val a b
  unfold ind
  by_cases h' : (u.val < a ∧ a < v.val) ∧ (b < u.val ∨ v.val < b) ∧ lad M w a b = 1
  · rw [ite_eq_left h']; exact ite_eq_left (e3.2 h')
  · rw [ite_eq_right h']; exact ite_eq_right fun h'' => h' (e3.1 h'')
end KPageCrossing
