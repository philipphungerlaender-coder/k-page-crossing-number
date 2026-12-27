import KPageCrossing.OuterInterval
/-! The number of non-edges inside the shortest interval. -/
namespace KPageCrossing.OuterPlanar

section
variable {q c L n : Nat} {g : Nat → Nat → Nat} (hg : Outer q n g) (hn : c * n < initial g n n)
  (ih : ∀ n', n' < n → ∀ g', Outer q n' g' → initial g' n' n' ≤ c * n') {a b : Nat} (hs : Short q L n g a b) (hL : 1 ≤ L)

include hg hs hL in
/-- the corner without edges -/
theorem short_corner : box g a (b - L) (a + L) b = 0 :=
  box_zero g fun x y h1 h2 h3 h4 h5 => short_inside hg hs hL x y h1 h5 h4 h3 (by omega)

include hg hn ih hs hL in
/-- the interval contains many edges -/
theorem short_edges_inside : c * (b - a) < box g a b a b + q + 2 * L := by
  have hbn := hs.le
  have hab := hs.len
  have hf := hs.few
  have h1 := touch_one hg hn ih (a := a) (b := b) (by omega) hbn
  unfold touch at h1
  unfold leave at hf
  have h2 : box g 0 a a b ≤ box g 0 (a - 1) a b + L := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, box_empty_left g _ _ (Nat.le_refl _)]; exact Nat.zero_le _
    · have p1 := box_eq g (a := 0) (b := a) (c := a) (d := b) (by omega) (by omega)
      have p2 := box_eq g (a := 0) (b := a - 1) (c := a) (d := b) (by omega) (by omega)
      have p3 := box_eq g (a := a - 1) (b := a) (c := a) (d := a + L) (by omega) (by omega)
      have p4 := box_eq g (a := a - 1) (b := a) (c := a + L) (d := b) (by omega) (by omega)
      have c0 := initial_zero g
      have c1 := c0 a
      have c2 := c0 b
      have p5 := box_le g hg.1 (a - 1) a a (a + L)
      rw [show a - (a - 1) = 1 by omega, show a + L - a = L by omega, Nat.one_mul] at p5
      have p6 : box g (a - 1) a (a + L) b = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
        have : i = a - 1 := by omega
        subst this
        exact short_left hg hs l3 l4 h0 hL
      omega
  have h3 : box g a b b n ≤ box g a b (b + 1) n + L := by
    rcases Nat.lt_or_eq_of_le hbn with h0 | h0
    · have p1 := box_eq g (a := a) (b := b) (c := b) (d := n) (by omega) (by omega)
      have p2 := box_eq g (a := a) (b := b) (c := b + 1) (d := n) (by omega) (by omega)
      have p3 := box_eq g (a := a) (b := b - L) (c := b) (d := b + 1) (by omega) (by omega)
      have p4 := box_eq g (a := b - L) (b := b) (c := b) (d := b + 1) (by omega) (by omega)
      have p5 := box_le g hg.1 (b - L) b b (b + 1)
      rw [show b + 1 - b = 1 by omega, show b - (b - L) = L by omega, Nat.mul_one] at p5
      have p6 : box g a (b - L) b (b + 1) = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
        have : j = b := by omega
        subst this
        exact short_right hg hs l1 (by omega) h0
      omega
    · subst h0
      rw [box_empty_right g a b (Nat.le_refl _)]; exact Nat.zero_le _
  omega
end

/-! ## Sums of non-edges -/
theorem box_cols (g : Nat → Nat → Nat) (a b d : Nat) : ∀ k, (sumN k fun i => box g a b (d + i) (d + i + 1)) = box g a b d (d + k)
  | 0 => (box_empty_right g a b (Nat.le_refl _)).symm
  | k + 1 => by
    rw [show sumN (k + 1) (fun i => box g a b (d + i) (d + i + 1)) = sumN k (fun i => box g a b (d + i) (d + i + 1)) + box g a b (d + k) (d + k + 1) from rfl, box_cols g a b d k]
    rcases Nat.lt_or_ge a b with h | h
    · have p1 := box_eq g (a := a) (b := b) (c := d) (d := d + k) (by omega) (by omega)
      have p2 := box_eq g (a := a) (b := b) (c := d + k) (d := d + k + 1) (by omega) (by omega)
      have p3 := box_eq g (a := a) (b := b) (c := d) (d := d + (k + 1)) (by omega) (by omega)
      rw [show d + (k + 1) = d + k + 1 by omega] at p3 ⊢
      omega
    · rw [box_empty_left g _ _ h, box_empty_left g _ _ h, box_empty_left g _ _ h]
theorem box_rows (g : Nat → Nat → Nat) (a c d : Nat) : ∀ k, (sumN k fun i => box g (a + i) (a + i + 1) c d) = box g a (a + k) c d
  | 0 => (box_empty_left g c d (Nat.le_refl _)).symm
  | k + 1 => by
    rw [show sumN (k + 1) (fun i => box g (a + i) (a + i + 1) c d) = sumN k (fun i => box g (a + i) (a + i + 1) c d) + box g (a + k) (a + k + 1) c d from rfl, box_rows g a c d k]
    rcases Nat.lt_or_ge c d with h | h
    · have p1 := box_eq g (a := a) (b := a + k) (c := c) (d := d) (by omega) (by omega)
      have p2 := box_eq g (a := a + k) (b := a + k + 1) (c := c) (d := d) (by omega) (by omega)
      have p3 := box_eq g (a := a) (b := a + (k + 1)) (c := c) (d := d) (by omega) (by omega)
      rw [show a + (k + 1) = a + k + 1 by omega] at p3 ⊢
      omega
    · rw [box_empty_right g _ _ h, box_empty_right g _ _ h, box_empty_right g _ _ h]
theorem sum_zone (T : Nat) : 6 * sumN (T + 1) (fun i => i * (T - i)) + T = T * T * T := by
  have key : ∀ k, k ≤ T + 1 → 6 * sumN k (fun i => i * (T - i)) + k * (k - 1) * (2 * k - 1) = 3 * (T * (k * (k - 1))) := by
    intro k
    induction k with
    | zero => intro _; simp [sumN]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      obtain ⟨r, rfl⟩ : ∃ r, T = k + r := ⟨T - k, by omega⟩
      rw [show sumN (k + 1) (fun i => i * (k + r - i)) = sumN k (fun i => i * (k + r - i)) + k * (k + r - k) from rfl, show k + r - k = r by omega]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [sumN]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [show j + 1 - 1 = j by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at h1
        rw [show j + 1 + 1 - 1 = j + 1 by omega, show 2 * (j + 1 + 1) - 1 = 2 * j + 3 by omega]
        grind
  have h := key (T + 1) (Nat.le_refl _)
  rw [show T + 1 - 1 = T by omega, show 2 * (T + 1) - 1 = 2 * T + 1 by omega] at h
  grind
end KPageCrossing.OuterPlanar
