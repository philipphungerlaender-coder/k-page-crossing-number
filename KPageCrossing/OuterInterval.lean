import KPageCrossing.OuterTouch
/-! A shortest interval of at least `L` vertices with at most `q` edges to the vertices that are not next to it. -/
namespace KPageCrossing.OuterPlanar

theorem least_nat {P : Nat → Prop} (h : ∃ m, P m) : ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  classical
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases h1 : ∃ k, k < m ∧ P k
    · obtain ⟨k, h2, h3⟩ := h1
      exact ih k h2 h3
    · exact ⟨m, hm, fun k h2 h3 => h1 ⟨k, h2, h3⟩⟩

/-- number of edges between the interval from `a` to `b - 1` and the vertices outside, without `a - 1` and `b` -/
def leave (g : Nat → Nat → Nat) (n a b : Nat) : Nat := box g 0 (a - 1) a b + box g a b (b + 1) n
theorem leave_edge (g : Nat → Nat → Nat) (n x y : Nat) : leave g n (x + 1) y = crossed g n x y := rfl

/-- the shortest interval -/
structure Short (q L n : Nat) (g : Nat → Nat → Nat) (a b : Nat) : Prop where
  len : a + L ≤ b
  le : b ≤ n
  few : leave g n a b ≤ q
  min : ∀ a' b', a' + L ≤ b' → b' ≤ n → b' - a' < b - a → q < leave g n a' b'

theorem box_empty_left (g : Nat → Nat → Nat) {a b : Nat} (c d : Nat) (h : b ≤ a) : box g a b c d = 0 := by
  unfold box; rw [show b - a = 0 by omega]; rfl
theorem box_empty_right (g : Nat → Nat → Nat) (a b : Nat) {c d : Nat} (h : d ≤ c) : box g a b c d = 0 := by
  unfold box; rw [show d - c = 0 by omega]; exact sumN_zero _

theorem short_exists {q L n : Nat} (g : Nat → Nat → Nat) (h : L ≤ n) : ∃ a b, Short q L n g a b := by
  have h1 : ∃ m a b, a + L ≤ b ∧ b ≤ n ∧ leave g n a b ≤ q ∧ b - a = m := by
    refine ⟨n, 0, n, by omega, Nat.le_refl _, ?_, rfl⟩
    unfold leave
    rw [box_empty_left g _ _ (by omega), box_empty_right g _ _ (by omega)]
    exact Nat.zero_le _
  obtain ⟨m, ⟨a, b, h2, h3, h4, h5⟩, h6⟩ := least_nat h1
  exact ⟨a, b, h2, h3, h4, fun a' b' h7 h8 h9 => Nat.lt_of_not_le fun h10 => h6 (b' - a') (by omega) ⟨a', b', h7, h8, h10, rfl⟩⟩

section
variable {q L n : Nat} {g : Nat → Nat → Nat} (hg : Outer q n g) {a b : Nat} (hs : Short q L n g a b)
include hg hs
/-- edges from the vertex before the interval -/
theorem short_left {z : Nat} (h1 : a + L ≤ z) (h2 : z < b) (ha : 1 ≤ a) (hL : 1 ≤ L) : g (a - 1) z = 0 := by
  refine Classical.byContradiction fun h3 => ?_
  have h4 := hs.min a z h1 (by have := hs.le; omega) (by omega)
  have h5 := hg.2 (a - 1) z (by omega) (by have := hs.le; omega) h3
  rw [← leave_edge, show a - 1 + 1 = a by omega] at h5
  omega
/-- edges to the vertex after the interval -/
theorem short_right {z : Nat} (h1 : a ≤ z) (h2 : z + 1 + L ≤ b) (hb : b < n) : g z b = 0 := by
  refine Classical.byContradiction fun h3 => ?_
  have h4 := hs.min (z + 1) b h2 hs.le (by omega)
  have h5 := hg.2 z b (by omega) hb h3
  rw [← leave_edge] at h5
  omega
/-- edges inside the interval -/
theorem short_inside (hL : 1 ≤ L) : ∀ x y, a ≤ x → x < y → y < b → a + L ≤ y → x + 1 + L ≤ b → g x y = 0 := by
  intro x0 y0 h1 h2 h3 h4 h5
  refine Classical.byContradiction fun h6 => ?_
  have h7 : ∃ m x y, a ≤ x ∧ x < y ∧ y < b ∧ a + L ≤ y ∧ x + 1 + L ≤ b ∧ g x y ≠ 0 ∧ y - x + m = b - a := ⟨b - a - (y0 - x0), x0, y0, h1, h2, h3, h4, h5, h6, by omega⟩
  obtain ⟨m, ⟨x, y, k1, k2, k3, k4, k5, k6, k7⟩, k8⟩ := least_nat h7
  have max : ∀ x' y', a ≤ x' → x' ≤ x → y ≤ y' → y' < b → (x' < x ∨ y < y') → g x' y' = 0 := by
    intro x' y' l1 l2 l3 l4 l5
    refine Classical.byContradiction fun l6 => ?_
    exact k8 (b - a - (y' - x')) (by omega) ⟨x', y', l1, by omega, l4, by omega, by omega, l6, by omega⟩
  have e1 := hs.min (x + 1) b (by omega) hs.le (by omega)
  have e2 := hs.min a y k4 (by have := hs.le; omega) (by omega)
  have e3 := hs.few
  have e4 := hg.2 x y k2 (by have := hs.le; omega) k6
  have hbn := hs.le
  have z1 : box g (a - 1) a y b = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
    have : i = a - 1 := by omega
    subst this
    exact short_left hg hs (by omega) l4 (by omega) hL
  have z2 : box g a x y b = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => max i j l1 (by omega) l3 l4 (Or.inl l2)
  have z3 : box g a (x + 1) (y + 1) b = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => max i j l1 (by omega) (by omega) l4 (Or.inr (by omega))
  unfold leave at e1 e2 e3
  unfold crossed at e4
  rw [Nat.add_sub_cancel] at e1
  have p1 := box_eq g (a := 0) (b := x) (c := x + 1) (d := b) (by omega) (by omega)
  have p2 := box_eq g (a := 0) (b := a - 1) (c := a) (d := y) (by omega) (by omega)
  have p3 := box_eq g (a := a) (b := y) (c := y + 1) (d := n) (by omega) (by omega)
  have p4 := box_eq g (a := 0) (b := a - 1) (c := a) (d := b) (by omega) (by omega)
  have p5 := box_eq g (a := 0) (b := x) (c := x + 1) (d := y) (by omega) (by omega)
  have p6 := box_eq g (a := x + 1) (b := y) (c := y + 1) (d := n) (by omega) (by omega)
  have p7 := box_eq g (a := a - 1) (b := a) (c := y) (d := b) (by omega) (by omega)
  have p8 := box_eq g (a := a) (b := x) (c := y) (d := b) (by omega) (by omega)
  have p9 := box_eq g (a := a) (b := x + 1) (c := y + 1) (d := b) (by omega) (by omega)
  have c0 := initial_zero g
  have c1 := c0 b
  have c2 := c0 y
  have c3 := c0 a
  have c4 := c0 (x + 1)
  have c5 := initial_low g (a := b) (c := y + 1) (by omega)
  have c6 := initial_low g (a := y) (c := y) (by omega)
  have c7 := initial_low g (a := x + 1) (c := x + 1) (by omega)
  rcases Nat.lt_or_eq_of_le hbn with hb | hb
  · have z4 : box g a (x + 1) b (b + 1) = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
      have : j = b := by omega
      subst this
      exact short_right hg hs l1 (by omega) hb
    have r1 := box_eq g (a := x + 1) (b := b) (c := b + 1) (d := n) (by omega) (by omega)
    have r2 := box_eq g (a := a) (b := b) (c := b + 1) (d := n) (by omega) (by omega)
    have r3 := box_eq g (a := a) (b := x + 1) (c := b) (d := b + 1) (by omega) (by omega)
    omega
  · subst hb
    rw [box_empty_right g (x + 1) b (by omega)] at e1
    rw [box_empty_right g a b (by omega)] at e3
    omega
end
end KPageCrossing.OuterPlanar
