import KPageCrossing.Arms
/-! Two pages and `n = 2 m + 1` vertices. If the page of the edge between `a` and its opposite vertices changes between `a + m` and `a + m + 1`, then the pages of all edges
that cross the axis through `a` are determined, except for the edges in the class of `2 a`. Here `a = 0`, and the vertex `-t` is `n - t`. -/
namespace KPageCrossing

theorem nb_sub {h : Nat → Nat → Nat} {a p l r q : Nat} (h1 : p ≤ l) (h2 : l ≤ r) (h3 : r ≤ q) : nb h a l r ≤ nb h a p q := by
  rw [nb_add (r := l) h1 (by omega), nb_add (p := l) (r := r) h2 h3]; omega

namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m)
include P
theorem other {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : h a b ≠ 1) : h' a b = 1 := by
  have := P.sum a b h1 h2
  have := P.H.le a b
  omega
theorem not {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : h' a b = 1) : h a b = 0 := by
  have := P.sum a b h1 h2
  omega
/-- the condition for `x < y` if we know enough edges of the page `h` at `x` and at `y` -/
theorem count {x y p l1 r1 l2 r2 c1 c2 : Nat} (hxy : x < y) (a1 : 1 ≤ c1) (a2 : 1 ≤ c2) (b1 : c1 ≤ nb h x l1 r1) (b2 : c2 ≤ nb h y l2 r2)
    (h1 : y < l1) (h2 : l1 ≤ r1) (h3 : r1 ≤ p) (h4 : p ≤ l2) (h5 : l2 ≤ r2) (h6 : r2 ≤ x + n) : c1 + c2 + h' x y * (y - x - 1) ≤ m := by
  rcases Nat.lt_or_ge y p with h7 | h7
  · have h8 := P.arms x y p hxy h7 (by omega)
    have h9 := nb_sub (h := h) (a := x) (p := y + 1) (l := l1) (r := r1) (q := p) (by omega) h2 h3
    have h10 := nb_sub (h := h) (a := y) (p := p) (l := l2) (r := r2) (q := x + n) h4 h5 h6
    omega
  · have := nb_le P.H x l1 r1; omega
/-- the same for intervals of neighbours -/
theorem arm {x y : Nat} (p l1 r1 l2 r2 : Nat) (hxy : x < y) (b1 : ∀ z, l1 ≤ z → z < r1 → h x z = 1) (b2 : ∀ z, l2 ≤ z → z < r2 → h y z = 1)
    (h1 : y < l1) (h2 : l1 < r1) (h3 : r1 ≤ p) (h4 : p ≤ l2) (h5 : l2 < r2) (h6 : r2 ≤ x + n) : (r1 - l1) + (r2 - l2) + h' x y * (y - x - 1) ≤ m :=
  P.count hxy (by omega) (by omega) (Nat.le_of_eq (nb_full b1).symm) (Nat.le_of_eq (nb_full b2).symm) h1 (by omega) h3 h4 (by omega) h6
/-- all edges between `a` and an interval lie on one of the two pages -/
theorem nb_both {a p q : Nat} (h1 : a + 2 ≤ p) (h2 : q + 1 ≤ a + n) (h3 : p ≤ q) : nb h a p q + nb h' a p q = q - p := by
  unfold nb cnt
  rw [← sumN_add, sumN_congr (G := fun _ => 1) fun t ht => P.sum _ _ (by omega) (by omega), sumN_const, Nat.mul_one]
end Pair

/-- the pages of the edges that cross the axis through the vertex `0` -/
structure Axis (h h' : Nat → Nat → Nat) (n m : Nat) : Prop where
  red : ∀ i t, 1 ≤ t → t < i → i ≤ m → h i (n - t) = 1
  blue : ∀ i t, 1 ≤ i → i < t → t ≤ m → h' i (n - t) = 1
  red0 : ∀ i, 3 ≤ i → i ≤ m → h 0 i = 1
  blue0 : ∀ t, 3 ≤ t → t ≤ m → h' 0 (n - t) = 1

theorem Pair.axis {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1) (h1 : h 0 m = 1) (h2 : h' 0 (m + 1) = 1) : Axis h h' n m := by
  have H := P.H
  have H' := P.H'
  have Q := P.swap
  have per : ∀ a b, h a (b + n) = h a b := H.per'
  have per' : ∀ a b, h' a (b + n) = h' a b := H'.per'
  have z : ∀ a, h a n = h a 0 := fun a => by have := per a 0; rwa [Nat.zero_add] at this
  have z' : ∀ a, h' a n = h' a 0 := fun a => by have := per' a 0; rwa [Nat.zero_add] at this
  -- the two opposite vertices `m` and `-m`
  have a1 : ∀ t, 1 ≤ t → t + 1 ≤ m → h m (n - t) = 1 := by
    intro t ht1 ht2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := P.other (a := m) (b := n - t) (by omega) (by omega) h3
    have h5 := Q.arm (x := 0) (y := m) (m + 2) (m + 1) (m + 2) (n - t) (n - t + 1) (by omega) (fun s h6 h7 => by rw [show s = m + 1 by omega]; exact h2)
      (fun s h6 h7 => by rw [show s = n - t by omega]; exact h4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h1, Nat.one_mul] at h5
    omega
  have a2 : ∀ i, 1 ≤ i → i + 1 ≤ m → h' i (m + 1) = 1 := by
    intro i hi1 hi2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := Q.other (a := i) (b := m + 1) (by omega) (by omega) h3
    have h5 := P.arm (x := m + 1) (y := n) (n + m) (n + i) (n + i + 1) (n + m) (n + m + 1) (by omega) (fun s h6 h7 => by rw [show s = i + n by omega, per, H.symm]; exact h4)
      (fun s h6 h7 => by rw [show s = m + n by omega, per, H.symm, z, H.symm]; exact h1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h' (m + 1) n = 1 by rw [z', H'.symm]; exact h2, Nat.one_mul] at h5
    omega
  -- numbers of neighbours on the other side
  have b1 : ∀ i, 1 ≤ i → i + 1 ≤ m → i - 1 ≤ nb h i (m + 2) n := by
    intro i hi1 hi2
    have h3 := P.nb_both (a := i) (p := m + 2) (q := n) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos (nb h' i (m + 2) n) with h4 | h4
    · omega
    · have h5 := Q.count (x := i) (y := m + 1) (p := n) (l1 := m + 2) (r1 := n) (l2 := n) (r2 := n + i) (c1 := nb h' i (m + 2) n) (c2 := i) (by omega) h4 hi1 (Nat.le_refl _)
        (by rw [nb_full fun s h6 h7 => ?_]
            · omega
            · rw [show s = (s - n) + n by omega, per', H'.symm]
              rcases Nat.eq_zero_or_pos (s - n) with h8 | h8
              · rw [h8]; exact h2
              · exact a2 _ h8 (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  have b2 : ∀ t, 1 ≤ t → t + 1 ≤ m → t - 1 ≤ nb h' (n - t) (n + 1) (n + m) := by
    intro t ht1 ht2
    have h3 := P.nb_both (a := n - t) (p := n + 1) (q := n + m) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos (nb h (n - t) (n + 1) (n + m)) with h4 | h4
    · omega
    · have h5 := P.count (x := m) (y := n - t) (p := n + 1) (l1 := n - t + 1) (r1 := n + 1) (l2 := n + 1) (r2 := n + m) (c1 := t) (c2 := nb h (n - t) (n + 1) (n + m)) (by omega) ht1 h4
        (by rw [nb_full fun s h6 h7 => ?_]
            · omega
            · rcases Nat.lt_or_ge s n with h8 | h8
              · rw [show s = n - (n - s) by omega]; exact a1 _ (by omega) (by omega)
              · rw [show s = n by omega, z, H.symm]; exact h1) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  -- the vertex `0`
  have c1 : ∀ i, 3 ≤ i → i ≤ m → h 0 i = 1 := by
    intro i hi1 hi2
    rcases Nat.eq_or_lt_of_le hi2 with h3 | h3
    · rw [h3]; exact h1
    refine Classical.byContradiction fun h4 => ?_
    have h5 := P.other (a := 0) (b := i) (by omega) (by omega) h4
    obtain ⟨y, h6, h7, h8, h9⟩ := last_one (h := h') (a := 0) (p := 3) (m - 3) m (by omega) (by have := nb_pos (h := h') (a := 0) (p := 3) (q := m) hi1 h3 h5; omega) (fun s => H'.le _ _)
    have h10 := b1 y (by omega) (by omega)
    have h11 := P.count (x := 0) (y := y) (p := m + 1) (l1 := y + 1) (r1 := m + 1) (l2 := m + 2) (r2 := n) (c1 := m - y) (c2 := y - 1) (by omega) (by omega) (by omega)
      (by rw [nb_full fun s h12 h13 => ?_]
          · omega
          · rcases Nat.eq_or_lt_of_le (show s ≤ m by omega) with h14 | h14
            · rw [h14]; exact h1
            · exact Q.other (by omega) (by omega) (by rw [h9 s (by omega) h14]; omega)) h10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h8, Nat.one_mul] at h11
    omega
  have c2 : ∀ t, 3 ≤ t → t ≤ m → h' 0 (n - t) = 1 := by
    intro t ht1 ht2
    rcases Nat.eq_or_lt_of_le ht2 with h3 | h3
    · rw [show n - t = m + 1 by omega]; exact h2
    refine Classical.byContradiction fun h4 => ?_
    have h5 := Q.other (a := 0) (b := n - t) (by omega) (by omega) h4
    obtain ⟨y, h6, h7, h8, h9⟩ := first_one (h := h) (a := 0) (q := n - 2) (m - 3) (m + 2) (by omega) (by have := nb_pos (h := h) (a := 0) (p := m + 2) (q := n - 2) (t := n - t) (by omega) (by omega) h5; omega) (fun s => H.le _ _)
    have h10 := b2 (n - y) (by omega) (by omega)
    rw [show n - (n - y) = y by omega] at h10
    have h11 := Q.count (x := y) (y := n) (p := n + m) (l1 := n + 1) (r1 := n + m) (l2 := n + m + 1) (r2 := y + n) (c1 := n - y - 1) (c2 := y - m - 1) (by omega) (by omega) (by omega) h10
      (by rw [nb_full fun s h12 h13 => ?_]
          · omega
          · rw [show s = (s - n) + n by omega, per', H'.symm, z', H'.symm]
            rcases Nat.eq_or_lt_of_le (show m + 1 ≤ s - n by omega) with h14 | h14
            · rw [← h14]; exact h2
            · exact P.other (by omega) (by omega) (by rw [h9 (s - n) (by omega) (by omega)]; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h y n = 1 by rw [z, H.symm]; exact h8, Nat.one_mul] at h11
    omega
  -- the edges between the two sides
  have d1 : ∀ i t, 3 ≤ i → i + 1 ≤ m → 1 ≤ t → t < i → h i (n - t) = 1 := by
    intro i t hi1 hi2 ht1 ht2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := P.other (a := i) (b := n - t) (by omega) (by omega) h3
    have h5 := Q.arm (x := 0) (y := i) (n - i + 1) (m + 1) (n - i + 1) (n - t) (n - t + 1) (by omega) (fun s h6 h7 => by rw [show s = n - (n - s) by omega]; exact c2 _ (by omega) (by omega))
      (fun s h6 h7 => by rw [show s = n - t by omega]; exact h4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [c1 i hi1 (by omega), Nat.one_mul] at h5
    omega
  have d2 : ∀ i t, 3 ≤ t → t + 1 ≤ m → 1 ≤ i → i < t → h' i (n - t) = 1 := by
    intro i t ht1 ht2 hi1 hi2
    refine Classical.byContradiction fun h3 => ?_
    have h4 := Q.other (a := i) (b := n - t) (by omega) (by omega) h3
    have h5 := P.arm (x := n - t) (y := n) (n + t) (n + i) (n + i + 1) (n + t) (n + m + 1) (by omega) (fun s h6 h7 => by rw [show s = i + n by omega, per, H.symm]; exact h4)
      (fun s h6 h7 => by rw [show s = (s - n) + n by omega, per, H.symm, z, H.symm]; exact c1 _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h' (n - t) n = 1 by rw [z', H'.symm]; exact c2 t ht1 (by omega), Nat.one_mul] at h5
    omega
  -- the edges `{-1, 2}` and `{-2, 1}`
  have e1 : h 2 (n - 1) = 1 := by
    refine Classical.byContradiction fun h3 => ?_
    have h4 := P.other (a := 2) (b := n - 1) (by omega) (by omega) h3
    have h5 := b1 2 (by omega) (by omega)
    have h6 : h 2 (n - 2) = 1 := by
      refine Classical.byContradiction fun h7 => ?_
      rw [nb_zero fun s h8 h9 => ?_] at h5
      · omega
      · rcases (by omega : s = n - 1 ∨ s = n - 2 ∨ s < n - 2) with h10 | h10 | h10
        · rw [h10]; exact P.not (by omega) (by omega) h4
        · have := H.le 2 (n - 2); rw [h10]; omega
        · rw [show s = n - (n - s) by omega]; exact P.not (by omega) (by omega) (d2 2 _ (by omega) (by omega) (by omega) (by omega))
    have h7 := P.arm (x := n - 1) (y := n + 2) (n + m + 1) (n + 3) (n + m + 1) (n + (n - 2)) (n + (n - 1)) (by omega)
      (fun s h8 h9 => by
        rw [show s = (s - n) + n by omega, per, H.symm]
        rcases Nat.eq_or_lt_of_le (show s - n ≤ m by omega) with h10 | h10
        · rw [h10]; exact a1 1 (by omega) (by omega)
        · exact d1 _ 1 (by omega) (by omega) (by omega) (by omega))
      (fun s h8 h9 => by rw [show s = (n - 2) + n by omega, per, H.symm, show n + 2 = 2 + n by omega, per, H.symm]; exact h6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h' (n - 1) (n + 2) = 1 by rw [show n + 2 = 2 + n by omega, per', H'.symm]; exact h4, Nat.one_mul] at h7
    omega
  have e2 : h' 1 (n - 2) = 1 := by
    refine Classical.byContradiction fun h3 => ?_
    have h4 := Q.other (a := 1) (b := n - 2) (by omega) (by omega) h3
    have h5 := b2 2 (by omega) (by omega)
    have h6 : h' 2 (n - 2) = 1 := by
      refine Classical.byContradiction fun h7 => ?_
      rw [nb_zero fun s h8 h9 => ?_] at h5
      · omega
      · rw [show s = (s - n) + n by omega, per', H'.symm]
        rcases (by omega : s - n = 1 ∨ s - n = 2 ∨ 2 < s - n) with h10 | h10 | h10
        · rw [h10]; exact Q.not (by omega) (by omega) h4
        · have := H'.le 2 (n - 2); rw [h10]; omega
        · exact Q.not (by omega) (by omega) (d1 _ 2 (by omega) (by omega) (by omega) (by omega))
    have h7 := Q.arm (x := n - 2) (y := n + 1) (n + m + 1) (n + 2) (n + 3) (n + m + 1) (n + (n - 2)) (by omega)
      (fun s h8 h9 => by rw [show s = 2 + n by omega, per', H'.symm]; exact h6)
      (fun s h8 h9 => by
        rw [show s = (s - n) + n by omega, per', H'.symm, show n + 1 = 1 + n by omega, per', H'.symm]
        rcases Nat.eq_or_lt_of_le (show m + 1 ≤ s - n by omega) with h10 | h10
        · rw [← h10]; exact a2 1 (by omega) (by omega)
        · rw [show s - n = n - (n - (s - n)) by omega]; exact d2 1 _ (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show h (n - 2) (n + 1) = 1 by rw [show n + 1 = 1 + n by omega, per, H.symm]; exact h4, Nat.one_mul] at h7
    omega
  refine ⟨fun i t h3 h4 h5 => ?_, fun i t h3 h4 h5 => ?_, c1, c2⟩
  · rcases (by omega : i = m ∨ (3 ≤ i ∧ i + 1 ≤ m) ∨ (i = 2 ∧ t = 1)) with h6 | h6 | h6
    · rw [h6]; exact a1 t h3 (by omega)
    · exact d1 i t h6.1 h6.2 h3 h4
    · rw [h6.1, h6.2]; exact e1
  · rcases (by omega : t = m ∨ (3 ≤ t ∧ t + 1 ≤ m) ∨ (t = 2 ∧ i = 1)) with h6 | h6 | h6
    · rw [show n - t = m + 1 by omega]; exact a2 i h3 (by omega)
    · exact d2 i t h6.1 h6.2 h3 h4
    · rw [h6.1, h6.2]; exact e2
end KPageCrossing
