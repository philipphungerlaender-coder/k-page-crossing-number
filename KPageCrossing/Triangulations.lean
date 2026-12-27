import KPageCrossing.BookMoves
import KPageCrossing.Graphs
/-! The drawings of `K_n` with the least possible number of crossings for `2 k < n ≤ 3 k`: every page contains a triangulation of the polygon, and every other diagonal on this page crosses exactly one diagonal on this page. -/
namespace KPageCrossing

/-- the edges `u, v` and `x, y` cross -/
def Meet (u v x y : Nat) : Prop := (u < x ∧ x < v ∧ v < y) ∨ (x < u ∧ u < y ∧ y < v)
/-- a single edge -/
def one1 (u v a b : Nat) : Nat := if a = u ∧ b = v then 1 else 0
theorem one1_self (u v : Nat) : one1 u v u v = 1 := ite_eq_left ⟨rfl, rfl⟩
theorem one1_ne {u v a b : Nat} (h : one1 u v a b ≠ 0) : a = u ∧ b = v := Classical.byContradiction fun h1 => h (ite_eq_right h1)
theorem one1_mul {u v x y a b c d : Nat} (h : one1 x y a c * one1 u v b d ≠ 0) : a = x ∧ c = y ∧ b = u ∧ d = v := by
  have h1 := one1_ne (u := x) (v := y) (a := a) (b := c) fun e => h (by rw [e, Nat.zero_mul])
  have h2 := one1_ne (u := u) (v := v) (a := b) (b := d) fun e => h (by rw [e, Nat.mul_zero])
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩
theorem one1_le (u v a b : Nat) : one1 u v a b ≤ 1 := by unfold one1; split <;> omega

theorem t2_one1 {n u v : Nat} (F : Nat → Nat → Nat) (h1 : u < v) (h2 : v < n) : t2 n (fun a b => one1 u v a b * F a b) = F u v := by
  have e : ∀ b, b < n → (sumN b fun a => one1 u v a b * F a b) = if v = b then F u b else 0 := by
    intro b _
    by_cases h : v = b
    · subst h
      rw [ite_eq_left rfl, sumN_congr (G := fun a => if u = a then F a v else 0) fun a _ => ?_, sum_single, ite_eq_left h1]
      unfold one1
      by_cases h3 : u = a
      · rw [ite_eq_left ⟨h3.symm, rfl⟩, ite_eq_left h3, Nat.one_mul]
      · rw [ite_eq_right fun h4 => h3 h4.1.symm, ite_eq_right h3, Nat.zero_mul]
    · rw [ite_eq_right h, sumN_congr (G := fun _ => 0) fun a _ => ?_, sumN_zero]
      unfold one1
      rw [ite_eq_right fun h4 => h h4.2.symm, Nat.zero_mul]
  unfold t2
  rw [sumN_congr e, sum_single (fun b => F u b), ite_eq_left h2]

/-! ## Crossings with a single edge -/
section
variable {g : Nat → Nat → Nat} {n u v : Nat}
theorem between_ge {x y : Nat} (h1 : Meet u v x y) (h2 : v < n) (h3 : y < n) (h4 : g x y ≠ 0) : between g (one1 u v) n ≠ 0 := by
  intro h
  have key := fun a b c d a1 a2 a3 a4 => t4_eq_zero.1 h a b c d a1 a2 a3 a4
  rcases h1 with h1 | h1
  · have := key u x v y h1.1 h1.2.1 h1.2.2 h3
    rw [one1_self] at this; omega
  · have := key x u y v h1.1 h1.2.1 h1.2.2 h2
    rw [one1_self] at this; omega
theorem between_none (h : ∀ x y, y < n → Meet u v x y → g x y = 0) : between g (one1 u v) n = 0 := by
  refine t4_eq_zero.2 fun a b c d h1 h2 h3 h4 => ?_
  have e1 : g a c * one1 u v b d = 0 := by
    rcases Nat.eq_zero_or_pos (one1 u v b d) with h5 | h5
    · rw [h5, Nat.mul_zero]
    · obtain ⟨rfl, rfl⟩ := one1_ne (Nat.pos_iff_ne_zero.1 h5)
      rw [h a c (by omega) (Or.inr ⟨h1, h2, h3⟩), Nat.zero_mul]
  have e2 : one1 u v a c * g b d = 0 := by
    rcases Nat.eq_zero_or_pos (one1 u v a c) with h5 | h5
    · rw [h5, Nat.zero_mul]
    · obtain ⟨rfl, rfl⟩ := one1_ne (Nat.pos_iff_ne_zero.1 h5)
      rw [h b d h4 (Or.inl ⟨h1, h2, h3⟩), Nat.mul_zero]
  show g a c * one1 u v b d + one1 u v a c * g b d = 0
  omega
theorem X_one1 : X (one1 u v) n = 0 := by
  refine t4_eq_zero.2 fun a b c d h1 h2 h3 h4 => ?_
  rcases Nat.eq_zero_or_pos (one1 u v a c) with h5 | h5
  · rw [h5, Nat.zero_mul]
  · have h6 := one1_ne (Nat.pos_iff_ne_zero.1 h5)
    have : one1 u v b d = 0 := ite_eq_right fun h7 => by omega
    rw [this, Nat.mul_zero]
/-- a sum with at most one summand that is not zero -/
theorem sumN_le_one {F : Nat → Nat} : ∀ {k : Nat}, (∀ i, i < k → F i ≤ 1) → (∀ i j, i < k → j < k → F i ≠ 0 → F j ≠ 0 → i = j) → sumN k F ≤ 1
  | 0, _, _ => Nat.zero_le _
  | k + 1, h1, h2 => by
    simp only [sumN]
    have h3 := sumN_le_one (k := k) (fun i hi => h1 i (by omega)) fun i j hi hj => h2 i j (by omega) (by omega)
    have h4 := h1 k (by omega)
    rcases Nat.eq_zero_or_pos (F k) with h5 | h5
    · omega
    · have : sumN k F = 0 := sumN_eq_zero.2 fun i hi => Classical.byContradiction fun h6 => by
        have := h2 i k (by omega) (by omega) h6 (by omega); omega
      omega
theorem ne_of_sum {F : Nat → Nat} {k : Nat} (h : sumN k F ≠ 0) : ∃ i, i < k ∧ F i ≠ 0 :=
  Classical.byContradiction fun h1 => h (sumN_eq_zero.2 fun i hi => Classical.byContradiction fun h2 => h1 ⟨i, hi, h2⟩)
/-- two edges cross at most once -/
theorem between_one {x y : Nat} : between (one1 x y) (one1 u v) n ≤ 1 := by
  have le : ∀ a b c d, a < b → one1 x y a c * one1 u v b d + one1 u v a c * one1 x y b d ≤ 1 := by
    intro a b c d hab
    have h1 := Nat.mul_le_mul (one1_le x y a c) (one1_le u v b d)
    have h2 := Nat.mul_le_mul (one1_le u v a c) (one1_le x y b d)
    rcases Nat.eq_zero_or_pos (one1 x y a c * one1 u v b d) with h3 | h3
    · omega
    · have h4 := one1_mul (Nat.pos_iff_ne_zero.1 h3)
      have h6 : one1 u v a c = 0 := ite_eq_right fun h6 => by omega
      rw [h6, Nat.zero_mul]; omega
  have ne : ∀ a b c d, one1 x y a c * one1 u v b d + one1 u v a c * one1 x y b d ≠ 0 → (a = x ∧ c = y ∧ b = u ∧ d = v) ∨ (a = u ∧ c = v ∧ b = x ∧ d = y) := by
    intro a b c d h
    rcases Nat.eq_zero_or_pos (one1 x y a c * one1 u v b d) with h1 | h1
    · exact Or.inr (one1_mul (by omega))
    · exact Or.inl (one1_mul (Nat.pos_iff_ne_zero.1 h1))
  unfold between t4 t3 t2
  refine sumN_le_one (fun d _ => sumN_le_one (fun c _ => sumN_le_one (fun b _ => sumN_le_one (fun a ha => le a b c d ha) ?_) ?_) ?_) ?_
  · intro a a' h1 h2 h3 h4
    have := ne _ _ _ _ h3; have := ne _ _ _ _ h4; omega
  · intro b b' h1 h2 h3 h4
    obtain ⟨a, a1, a2⟩ := ne_of_sum h3
    obtain ⟨a', a3, a4⟩ := ne_of_sum h4
    have := ne _ _ _ _ a2; have := ne _ _ _ _ a4; omega
  · intro c c' h1 h2 h3 h4
    obtain ⟨b, b1, b2⟩ := ne_of_sum h3
    obtain ⟨b', b3, b4⟩ := ne_of_sum h4
    obtain ⟨a, a1, a2⟩ := ne_of_sum b2
    obtain ⟨a', a3, a4⟩ := ne_of_sum b4
    have := ne _ _ _ _ a2; have := ne _ _ _ _ a4; omega
  · intro d d' h1 h2 h3 h4
    obtain ⟨c, c1, c2⟩ := ne_of_sum h3
    obtain ⟨c', c3, c4⟩ := ne_of_sum h4
    obtain ⟨b, b1, b2⟩ := ne_of_sum c2
    obtain ⟨b', b3, b4⟩ := ne_of_sum c4
    obtain ⟨a, a1, a2⟩ := ne_of_sum b2
    obtain ⟨a', a3, a4⟩ := ne_of_sum b4
    have := ne _ _ _ _ a2; have := ne _ _ _ _ a4; omega
end

/-! ## One page -/
theorem lev_diagonal {n u v : Nat} (h1 : u + 2 ≤ v) (h2 : v + 2 ≤ u + n) (h3 : v < n) : lev n 1 u v = 1 := by unfold lev out; omega
theorem low_values (g : Nat → Nat → Nat) {n : Nat} (hn : 5 ≤ n) : sumN 2 (fun i => Y g n i + 2 * SQ n i) = Y g n 1 + 2 ∧ sumN 2 (SP n) = n - 1 := by
  have h1 := SP_closed n 0 (by omega)
  have h2 := SP_closed n 1 (by omega)
  have h3 := SQ_closed n 0 (by omega)
  have h4 := SQ_closed n 1 (by omega)
  have h5 : Y g n 0 = 0 := by
    unfold Y
    rw [t2_congr (G := fun _ _ => 0) fun a b _ _ => ?_]
    · unfold t2; simp only [sumN_zero]
    · unfold lev; rw [Nat.min_zero, Nat.mul_zero]
  constructor
  · show 0 + (Y g n 0 + 2 * SQ n 0) + (Y g n 1 + 2 * SQ n 1) = _
    omega
  · show 0 + SP n 0 + SP n 1 = _
    omega

section
variable {n : Nat} (hn : 5 ≤ n)
include hn
theorem page_bound {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) : Y g n 1 + 3 ≤ X g n + n := by
  have h1 := one_page hg n 1 (by omega)
  have h2 := low_values g hn
  rw [h2.1, h2.2] at h1
  omega
theorem sharp_iff_two (g : Nat → Nat → Nat) : Sharp g n 2 ↔ Y g n 1 + 3 = X g n + n := by
  unfold Sharp
  rw [(low_values g hn).1, (low_values g hn).2]
  omega
omit hn in
/-- one diagonal is deleted -/
theorem delete {g : Nat → Nat → Nat} {u v : Nat} (h : g u v = 1) : g = fun a b => (g a b - one1 u v a b) + one1 u v a b := by
  funext a b
  by_cases h1 : a = u ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h1
    show _ = g a b - one1 a b a b + one1 a b a b
    rw [one1_self, h]
  · show _ = g a b - one1 u v a b + one1 u v a b
    rw [show one1 u v a b = 0 from ite_eq_right h1]; rfl
omit hn in
theorem delete_X {g : Nat → Nat → Nat} {u v : Nat} (h : g u v = 1) : X g n = X (fun a b => g a b - one1 u v a b) n + between (fun a b => g a b - one1 u v a b) (one1 u v) n := by
  have h1 := X_add (fun a b => g a b - one1 u v a b) (one1 u v) n
  rw [← delete h, X_one1, Nat.add_zero] at h1
  exact h1
omit hn in
theorem delete_Y {g : Nat → Nat → Nat} {u v : Nat} (h : g u v = 1) (h1 : u + 2 ≤ v) (h2 : v + 2 ≤ u + n) (h3 : v < n) : Y g n 1 = Y (fun a b => g a b - one1 u v a b) n 1 + 1 := by
  have h4 := Y_add (fun a b => g a b - one1 u v a b) (one1 u v) n 1
  rw [← delete h] at h4
  have h5 : Y (one1 u v) n 1 = 1 := (t2_one1 (lev n 1) (by omega) h3).trans (lev_diagonal h1 h2 h3)
  rw [h5] at h4; exact h4
omit hn in
theorem delete_other {g : Nat → Nat → Nat} {u v x y : Nat} (h : Meet u v x y) : g x y - one1 u v x y = g x y := by
  rw [show one1 u v x y = 0 from ite_eq_right fun h1 => by unfold Meet at h; omega]; rfl

/-- If there is equality, then every diagonal crosses at most one diagonal on the same page. -/
theorem partner_unique {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (eq : Y g n 1 + 3 = X g n + n) {u v x y x' y' : Nat} (h : g u v = 1) (h1 : u + 2 ≤ v) (h2 : v + 2 ≤ u + n) (h3 : v < n)
    (m : Meet u v x y) (hy : y < n) (gx : g x y = 1) (m' : Meet u v x' y') (hy' : y' < n) (gx' : g x' y' = 1) : x' = x ∧ y' = y := by
  refine Classical.byContradiction fun ne => ?_
  have b1 := page_bound hn (g := fun a b => g a b - one1 u v a b) fun a b => Nat.le_trans (Nat.sub_le _ _) (hg a b)
  have b2 := delete_X (n := n) h
  have b3 := delete_Y h h1 h2 h3
  -- the two diagonals that cross `u, v`
  have e1 := delete (g := fun a b => g a b - one1 u v a b) (u := x) (v := y) ((delete_other m).trans gx)
  have e2 := delete (g := fun a b => g a b - one1 u v a b - one1 x y a b) (u := x') (v := y') (by
    show g x' y' - one1 u v x' y' - one1 x y x' y' = 1
    rw [delete_other m', show one1 x y x' y' = 0 from ite_eq_right ne]; exact gx')
  have c1 := between_add_left (fun a b => g a b - one1 u v a b - one1 x y a b) (one1 x y) (one1 u v) n
  have c2 := between_add_left (fun a b => g a b - one1 u v a b - one1 x y a b - one1 x' y' a b) (one1 x' y') (one1 u v) n
  rw [← e1] at c1
  rw [← e2] at c2
  have c3 := between_ge (g := one1 x y) m h3 hy (by rw [one1_self]; decide)
  have c4 := between_ge (g := one1 x' y') m' h3 hy' (by rw [one1_self]; decide)
  omega

/-- If there is equality, then the page contains `n - 3` diagonals that do not cross each other, and every other diagonal on the page crosses a diagonal on this page. -/
theorem exists_triangulation : ∀ (q : Nat) (g : Nat → Nat → Nat), (∀ a b, g a b ≤ 1) → X g n = q → Y g n 1 + 3 = X g n + n →
    ∃ T : Nat → Nat → Nat, (∀ a b, T a b ≤ g a b) ∧ X T n = 0 ∧ Y T n 1 + 3 = n ∧ ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → g u v = 1 → T u v = 0 → ∃ x y, y < n ∧ Meet u v x y ∧ g x y = 1
  | 0, g, _, h1, h2 => ⟨g, fun _ _ => Nat.le_refl _, h1, by omega, fun u v _ _ _ h3 h4 => by omega⟩
  | q + 1, g, hg, h1, h2 => by
    -- two diagonals that cross
    obtain ⟨a, b, c, d, a1, a2, a3, a4, a5⟩ : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ g a c * g b d ≠ 0 := by
      refine Classical.byContradiction fun h3 => ?_
      have : X g n = 0 := t4_eq_zero.2 fun a b c d a1 a2 a3 a4 => Classical.byContradiction fun h4 => h3 ⟨a, b, c, d, a1, a2, a3, a4, h4⟩
      omega
    have g1 : g a c = 1 := by
      have := hg a c
      have : g a c ≠ 0 := fun e => a5 (by rw [e, Nat.zero_mul])
      omega
    have g2 : g b d = 1 := by
      have := hg b d
      have : g b d ≠ 0 := fun e => a5 (by rw [e, Nat.mul_zero])
      omega
    have m : Meet b d a c := Or.inr ⟨a1, a2, a3⟩
    have b1 := page_bound hn (g := fun x y => g x y - one1 b d x y) fun x y => Nat.le_trans (Nat.sub_le _ _) (hg x y)
    have b2 := delete_X (n := n) g2
    have b3 := delete_Y g2 (n := n) (by omega) (by omega) a4
    have b4 := between_ge (g := fun x y => g x y - one1 b d x y) m a4 (by omega) (by rw [delete_other m, g1]; decide)
    obtain ⟨T, t1, t2, t3, t4⟩ := exists_triangulation q (fun x y => g x y - one1 b d x y) (fun x y => Nat.le_trans (Nat.sub_le _ _) (hg x y)) (by omega) (by omega)
    refine ⟨T, fun x y => Nat.le_trans (t1 x y) (Nat.sub_le _ _), t2, t3, fun u v h3 h4 h5 h6 h7 => ?_⟩
    by_cases h8 : u = b ∧ v = d
    · rw [h8.1, h8.2]; exact ⟨a, c, by omega, m, g1⟩
    · obtain ⟨x, y, x1, x2, x3⟩ := t4 u v h3 h4 h5 (by show g u v - one1 b d u v = 1; rw [show one1 b d u v = 0 from ite_eq_right h8]; exact h6) h7
      exact ⟨x, y, x1, x2, by have := hg x y; have x3 : g x y - one1 b d x y = 1 := x3; omega⟩
omit hn in
/-- The number of crossings is at most the number of the other diagonals if each of them crosses at most one diagonal. -/
theorem crossings_le {T : Nat → Nat → Nat} (hT : X T n = 0) : ∀ (q : Nat) (g : Nat → Nat → Nat), (∀ a b, g a b ≤ 1) → (∀ a b, T a b ≤ g a b) → Y g n 1 = Y T n 1 + q →
    (∀ u v x y x' y', u + 2 ≤ v → v + 2 ≤ u + n → v < n → g u v = 1 → T u v = 0 → Meet u v x y → y < n → g x y = 1 → Meet u v x' y' → y' < n → g x' y' = 1 → x' = x ∧ y' = y) → X g n ≤ q
  | 0, g, _, h1, h2, _ => by
    have h3 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → T a b = g a b := fun a b a1 a2 a3 => by
      have h4 := eq_of_t2_eq (F := fun a b => T a b * lev n 1 a b) (G := fun a b => g a b * lev n 1 a b) (fun a b _ _ => Nat.mul_le_mul_right _ (h1 a b)) h2.symm (a := a) (b := b) (by omega) a3
      rw [lev_diagonal a1 a2 a3, Nat.mul_one, Nat.mul_one] at h4; exact h4
    rw [← hT]
    exact Nat.le_of_eq (t4_congr fun a b c d a1 a2 a3 a4 => by rw [h3 a c (by omega) (by omega) (by omega), h3 b d (by omega) (by omega) a4])
  | q + 1, g, hg, h1, h2, h3 => by
    obtain ⟨u, v, a1, a2, a3, a4, a5⟩ : ∃ u v, u + 2 ≤ v ∧ v + 2 ≤ u + n ∧ v < n ∧ g u v = 1 ∧ T u v = 0 := by
      refine Classical.byContradiction fun h4 => ?_
      have : Y g n 1 = Y T n 1 := t2_congr fun a b a1 a2 => by
        rcases Classical.em (a + 2 ≤ b ∧ b + 2 ≤ a + n) with h5 | h5
        · have h6 : g a b = T a b := by
            have := hg a b; have := h1 a b
            refine Classical.byContradiction fun h7 => h4 ⟨a, b, h5.1, h5.2, a2, by omega, by omega⟩
          rw [h6]
        · rw [show lev n 1 a b = 0 by unfold lev out; omega, Nat.mul_zero, Nat.mul_zero]
      omega
    have b2 := delete_X (n := n) a4
    have b3 := delete_Y a4 a1 a2 a3
    have b4 := crossings_le hT q (fun a b => g a b - one1 u v a b) (fun a b => Nat.le_trans (Nat.sub_le _ _) (hg a b)) (fun a b => by
      show T a b ≤ g a b - one1 u v a b
      by_cases h5 : a = u ∧ b = v
      · rw [h5.1, h5.2, a5]; exact Nat.zero_le _
      · rw [show one1 u v a b = 0 from ite_eq_right h5]; exact h1 a b) (by omega) fun u' v' x y x' y' c1 c2 c3 c4 c5 c6 c7 c8 c9 d1 d2 => by
        have low : ∀ a b, g a b - one1 u v a b = 1 → g a b = 1 := fun a b h => by have := hg a b; omega
        exact h3 u' v' x y x' y' c1 c2 c3 (low _ _ c4) c5 c6 c7 (low _ _ c8) c9 d1 (low _ _ d2)
    -- at most one crossing with the deleted diagonal
    have b5 : between (fun a b => g a b - one1 u v a b) (one1 u v) n ≤ 1 := by
      rcases Classical.em (∃ x y, y < n ∧ Meet u v x y ∧ g x y = 1) with ⟨x, y, x1, x2, x3⟩ | h5
      · have e1 := delete (g := fun a b => g a b - one1 u v a b) (u := x) (v := y) ((delete_other x2).trans x3)
        have c1 := between_add_left (fun a b => g a b - one1 u v a b - one1 x y a b) (one1 x y) (one1 u v) n
        rw [← e1] at c1
        rw [c1, between_none (g := fun a b => g a b - one1 u v a b - one1 x y a b) fun x' y' x1' x2' => ?_, Nat.zero_add]
        · exact between_one
        · show g x' y' - one1 u v x' y' - one1 x y x' y' = 0
          rw [delete_other x2']
          rcases Nat.eq_zero_or_pos (g x' y') with h6 | h6
          · omega
          · obtain ⟨rfl, rfl⟩ := h3 u v x y x' y' a1 a2 a3 a4 a5 x2 x1 x3 x2' x1' (by have := hg x' y'; omega)
            rw [one1_self]; omega
      · rw [between_none fun x y x1 x2 => ?_]
        · exact Nat.zero_le _
        · show g x y - one1 u v x y = 0
          rw [delete_other x2]
          have := hg x y
          exact Classical.byContradiction fun h6 => h5 ⟨x, y, x1, x2, by omega⟩
    omega
end

/-- The optimal drawings for `2 k < n ≤ 3 k`. A drawing of `K_n` on `k ≥ 2` pages with the vertices `0, …, n - 1` in this order has the least possible number of crossings if and only if every page `p` satisfies the following.
There is a set `T` of `n - 3` diagonals on the page `p` that do not cross each other, and every other diagonal on this page crosses exactly one diagonal on this page.
Here a diagonal is an edge between two vertices that are not consecutive on the circle, and `C i j x y` means that the diagonals `i, j` and `x, y` cross. -/
theorem optimal_drawings_triangulations {n k : Nat} (hk : 2 ≤ k) (h1 : 2 * k < n) (h2 : n ≤ 3 * k) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val)
    (C : Fin n → Fin n → Fin n → Fin n → Prop) (hC : ∀ i j x y, C i j x y ↔ (i < x ∧ x < j ∧ j < y) ∨ (x < i ∧ i < y ∧ y < j)) :
    IsCrossingNumber n k (crossings D) ↔ ∀ p : Fin k, ∃ T : Fin n → Fin n → Bool,
      (∀ i j, T i j = true → i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n ∧ D.page i j = p) ∧
      (sumFin n fun i => sumFin n fun j => if T i j = true then 1 else 0) = n - 3 ∧
      (∀ i j x y, T i j = true → T x y = true → ¬ C i j x y) ∧
      ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D.page i j = p → T i j = false →
        ∃ x y, C i j x y ∧ D.page x y = p ∧ ∀ x' y', C i j x' y' → D.page x' y' = p → x' = x ∧ y' = y := by
  have h0 : 0 < n := by omega
  have hn : 5 ≤ n := by omega
  have hm : (n - 1) / k = 2 := by
    refine Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [isCrossingNumber_iff (by omega), natural_order h0 D hpos]
  have e : (fun a b => (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val) = D.col h0 := rfl
  rw [e, optimal_iff (k := k) (m := 2) (by omega) (by omega) (by omega) (size_values (by omega) (by omega) hm.symm) (D.col h0) (D.col_lt h0)]
  -- the pages
  have on : ∀ (p : Fin k) (i j : Fin n), pg (D.col h0) p.val i.val j.val = 1 ↔ D.page i j = p := fun p i j => by
    unfold pg
    rw [D.col_val h0 i j]
    by_cases h3 : (D.page i j).val = p.val
    · rw [ite_eq_left h3]; exact ⟨fun _ => Fin.ext h3, fun _ => rfl⟩
    · rw [ite_eq_right h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd (congrArg Fin.val h) h3⟩
  have meet : ∀ i j x y : Fin n, C i j x y ↔ Meet i.val j.val x.val y.val := fun i j x y => hC i j x y
  -- the number of diagonals in `T`
  have count : ∀ (T : Fin n → Fin n → Bool) (T' : Nat → Nat → Nat), (∀ i j : Fin n, T i j = true → i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n) →
      (∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → T' i.val j.val = if T i j = true then 1 else 0) →
      (sumFin n fun i => sumFin n fun j => if T i j = true then 1 else 0) = Y T' n 1 := by
    intro T T' t1 t2
    rw [sumFin_mod h0]
    unfold Y
    rw [← full2]
    refine sumN_congr fun a ha => ?_
    rw [sumFin_mod h0]
    refine sumN_congr fun b hb => ?_
    have ea : (⟨a % n, Nat.mod_lt _ h0⟩ : Fin n) = ⟨a, ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
    have eb : (⟨b % n, Nat.mod_lt _ h0⟩ : Fin n) = ⟨b, hb⟩ := Fin.ext (Nat.mod_eq_of_lt hb)
    rw [ea, eb]
    by_cases h3 : a + 2 ≤ b ∧ b + 2 ≤ a + n
    · rw [ite_eq_left (show a < b by omega), lev_diagonal h3.1 h3.2 hb, Nat.mul_one]
      exact (t2 ⟨a, ha⟩ ⟨b, hb⟩ h3.1 h3.2).symm
    · rw [ite_eq_right fun h4 => h3 (t1 _ _ h4)]
      split
      · rw [show lev n 1 a b = 0 by unfold lev out; omega, Nat.mul_zero]
      · rfl
  constructor
  · intro h p
    have h3 : Sharp (pg (D.col h0) p.val) n 2 := h p.val p.isLt
    have h4 := (sharp_iff_two hn _).1 h3
    have hg := pg_le (D.col h0) p.val
    obtain ⟨T, t1, t2, t3, t4⟩ := exists_triangulation hn _ _ hg rfl h4
    refine ⟨fun i j => decide (i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n ∧ T i.val j.val = 1), fun i j h5 => ?_, ?_, fun i j x y h5 h6 h7 => ?_, fun i j h5 h6 h7 h8 => ?_⟩
    · have h5 := of_decide_eq_true h5
      refine ⟨h5.1, h5.2.1, (on p i j).1 ?_⟩
      have := t1 i.val j.val; have := hg i.val j.val; omega
    · rw [count _ T (fun i j h5 => ⟨(of_decide_eq_true h5).1, (of_decide_eq_true h5).2.1⟩) fun i j h5 h6 => ?_]
      · omega
      · have a1 := t1 i.val j.val
        have a2 := hg i.val j.val
        by_cases h7 : T i.val j.val = 1
        · rw [ite_eq_left (decide_eq_true ⟨h5, h6, h7⟩)]; exact h7
        · rw [ite_eq_right fun h8 => h7 (of_decide_eq_true h8).2.2]; omega
    · have h5 := (of_decide_eq_true h5).2.2
      have h6 := (of_decide_eq_true h6).2.2
      have key := fun a b c d a1 a2 a3 a4 => t4_eq_zero.1 t2 a b c d a1 a2 a3 a4
      rcases (meet i j x y).1 h7 with h8 | h8
      · have := key _ _ _ _ h8.1 h8.2.1 h8.2.2 y.isLt
        rw [h5, h6] at this; exact absurd this (by decide)
      · have := key _ _ _ _ h8.1 h8.2.1 h8.2.2 j.isLt
        rw [h5, h6] at this; exact absurd this (by decide)
    · have h9 : T i.val j.val = 0 := by
        have a1 := t1 i.val j.val
        have a2 := hg i.val j.val
        have a3 := of_decide_eq_false h8
        exact Classical.byContradiction fun h9 => a3 ⟨h5, h6, by omega⟩
      obtain ⟨x, y, x1, x2, x3⟩ := t4 i.val j.val h5 h6 j.isLt ((on p i j).2 h7) h9
      have x4 : x < y := by unfold Meet at x2; omega
      refine ⟨⟨x, by omega⟩, ⟨y, x1⟩, (meet _ _ _ _).2 x2, (on p ⟨x, by omega⟩ ⟨y, x1⟩).1 x3, fun x' y' h10 h11 => ?_⟩
      have h12 := partner_unique hn hg h4 ((on p i j).2 h7) h5 h6 j.isLt x2 x1 x3 ((meet _ _ _ _).1 h10) y'.isLt ((on p x' y').2 h11)
      exact ⟨Fin.ext h12.1, Fin.ext h12.2⟩
  · intro h p hp
    show Sharp (pg (D.col h0) p) n 2
    rw [sharp_iff_two hn]
    have hg := pg_le (D.col h0) p
    have on := on ⟨p, hp⟩
    obtain ⟨T, t1, t2, t3, t4⟩ := h ⟨p, hp⟩
    let T' : Nat → Nat → Nat := fun a b => if h3 : a < n ∧ b < n then (if T ⟨a, h3.1⟩ ⟨b, h3.2⟩ = true then 1 else 0) else 0
    have T1 : ∀ i j : Fin n, T' i.val j.val = if T i j = true then 1 else 0 := fun i j => dite_eq_left ⟨i.isLt, j.isLt⟩
    have T2 : ∀ a b, T' a b ≠ 0 → ∃ i j : Fin n, i.val = a ∧ j.val = b ∧ T i j = true := fun a b h3 => by
      by_cases h4 : a < n ∧ b < n
      · refine ⟨⟨a, h4.1⟩, ⟨b, h4.2⟩, rfl, rfl, Classical.byContradiction fun h5 => h3 ?_⟩
        rw [T1 ⟨a, h4.1⟩ ⟨b, h4.2⟩, ite_eq_right h5]
      · exact absurd (dite_eq_right h4) h3
    have T3 : ∀ a b, T' a b ≤ pg (D.col h0) p a b := fun a b => by
      by_cases h4 : T' a b = 0
      · rw [h4]; exact Nat.zero_le _
      · obtain ⟨i, j, rfl, rfl, h5⟩ := T2 a b h4
        rw [T1, ite_eq_left h5, (on i j).2 (t1 i j h5).2.2]; exact Nat.le_refl _
    have c1 := (count T T' (fun i j h3 => ⟨(t1 i j h3).1, (t1 i j h3).2.1⟩) fun i j _ _ => T1 i j).symm.trans t2
    have c2 : X T' n = 0 := t4_eq_zero.2 fun a b c d a1 a2 a3 a4 => by
      by_cases h4 : T' a c = 0
      · rw [h4, Nat.zero_mul]
      · by_cases h5 : T' b d = 0
        · rw [h5, Nat.mul_zero]
        · obtain ⟨i, j, rfl, rfl, h6⟩ := T2 a c h4
          obtain ⟨x, y, rfl, rfl, h7⟩ := T2 b d h5
          exact absurd ((meet i j x y).2 (Or.inl ⟨a1, a2, a3⟩)) (t3 i j x y h6 h7)
    have c3 : Y T' n 1 ≤ Y (pg (D.col h0) p) n 1 := KPageCrossing.t2_le fun a b _ _ => Nat.mul_le_mul_right _ (T3 a b)
    have c4 := crossings_le c2 (Y (pg (D.col h0) p) n 1 - Y T' n 1) (pg (D.col h0) p) hg T3 (by omega) fun u v x y x' y' a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 => by
      have hx : x < y := by unfold Meet at a6; omega
      have hx' : x' < y' := by unfold Meet at a9; omega
      obtain ⟨z, w, _, _, z3⟩ := t4 ⟨u, by omega⟩ ⟨v, a3⟩ a1 a2 ((on ⟨u, by omega⟩ ⟨v, a3⟩).1 a4) (by
        have := T1 ⟨u, by omega⟩ ⟨v, a3⟩
        rw [show T' u v = 0 from a5] at this
        refine Bool.eq_false_iff.2 fun h5 => ?_
        rw [ite_eq_left h5] at this; exact absurd this (by decide))
      have z4 := z3 ⟨x, by omega⟩ ⟨y, a7⟩ ((meet _ _ _ _).2 a6) ((on ⟨x, by omega⟩ ⟨y, a7⟩).1 a8)
      have z5 := z3 ⟨x', by omega⟩ ⟨y', b1⟩ ((meet _ _ _ _).2 a9) ((on ⟨x', by omega⟩ ⟨y', b1⟩).1 b2)
      exact ⟨congrArg Fin.val (z5.1.trans z4.1.symm), congrArg Fin.val (z5.2.trans z4.2.symm)⟩
    have c5 := page_bound hn hg
    omega
end KPageCrossing
