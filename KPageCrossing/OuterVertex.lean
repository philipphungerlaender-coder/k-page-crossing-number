import KPageCrossing.OuterZone
/-! A vertex in the middle of the shortest interval has many non-neighbours among the first and the last vertices of the interval. -/
namespace KPageCrossing.OuterPlanar

/-! ## Arithmetic -/
theorem int_square (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rwa [Int.neg_mul_neg] at this
theorem zone_distance (T s w k : Int) (hT : 0 ≤ T) (hw : 0 ≤ w) (hk : 0 ≤ k) (h : (k + 2 * T) * w < T * T - s * s) :
    s + w ≤ T ∧ -s + w ≤ T := by
  have h0 : 0 ≤ k * w := Int.mul_nonneg hk hw
  constructor
  · refine Classical.byContradiction fun h1 => ?_
    have h2 : 0 ≤ (T - s) * (T - s) := int_square _
    have h3 : 0 ≤ (2 * T) * (w - (T - s)) := Int.mul_nonneg (by omega) (by omega)
    grind
  · refine Classical.byContradiction fun h1 => ?_
    have h2 : 0 ≤ (T + s) * (T + s) := int_square _
    have h3 : 0 ≤ (2 * T) * (w - (T + s)) := Int.mul_nonneg (by omega) (by omega)
    grind
theorem zone_product (T s d w : Int) (hd1 : d ≤ w) (hd2 : -d ≤ w) (hT : 0 ≤ T) (h1 : s + w ≤ T) (h2 : -s + w ≤ T) : d * (2 * s + d) ≤ 2 * T * w := by
  by_cases h : 0 ≤ d
  · have h3 : 0 ≤ d * (2 * T - (2 * s + d)) := Int.mul_nonneg h (by omega)
    have h4 : 0 ≤ 2 * T * (w - d) := Int.mul_nonneg (by omega) (by omega)
    grind
  · have h3 : 0 ≤ (-d) * (2 * T - (-(2 * s) - d)) := Int.mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ 2 * T * (w + d) := Int.mul_nonneg (by omega) (by omega)
    grind
theorem zone_arith (c q L m T h i u v w p r E Ec B Bc t1 t2 : Int) (hc : 2 ≤ c) (hm : m = T + 1 + 2 * h) (hp : p = h + i - u - 1) (hr : r = T - 1 + h - v - i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hi0 : 0 ≤ i) (hi : i ≤ T) (hw : u + v ≤ w)
    (h1 : c * (p + r) + B < t1 + t2) (h2 : 2 * t1 ≤ p * (p - 1) + 2 * q + 4 * p) (h3 : 2 * t2 ≤ r * (r - 1) + 2 * q + 4 * r) (h4 : B + Bc = p * r) (h5 : Bc ≤ Ec)
    (h6 : 2 * (E + Ec) = m * (m - 1)) (h7 : c * m < E + q + 2 * L)
    (H : T * T ≤ (2 * c - 3) * (m - 3) - 4 * q - (m * (m - 1) - 2 * (c * m) - 2 + 2 * q + 4 * L)) :
    4 * (i * (T - i)) ≤ (2 * c - 3 + 2 * T) * w := by
  refine Classical.byContradiction fun h8 => ?_
  have h9 : (2 * c - 3 + 2 * T) * w < 4 * (i * (T - i)) := by omega
  have e1 : 4 * (i * (T - i)) = T * T - (2 * i - T) * (2 * i - T) := by grind
  rw [e1] at h9
  obtain ⟨a1, a2⟩ := zone_distance T (2 * i - T) w (2 * c - 3) (by omega) (by omega) (by omega) h9
  have a3 := zone_product T (2 * i - T) (v - u) (u + v) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a4 : 0 ≤ (2 * c - 3 + 2 * T) * (w - (u + v)) := Int.mul_nonneg (by omega) (by omega)
  have e2 : (p - r) * (p - r) = (2 * i - T) * (2 * i - T) + (v - u) * (2 * (2 * i - T) + (v - u)) := by subst hp hr; grind
  have e3 : p + r = m - 3 - (u + v) := by omega
  have e4 : (2 * c - 3) * (p + r) = (2 * c - 3) * (m - 3) - (2 * c - 3) * (u + v) := by rw [e3]; grind
  have e5 : (p - r) * (p - r) = p * p + r * r - 2 * (p * r) := by grind
  have e6 : (2 * c - 3) * (p + r) = 2 * (c * (p + r)) - 3 * p - 3 * r := by grind
  have e7 : p * (p - 1) = p * p - p := by grind
  have e8 : r * (r - 1) = r * r - r := by grind
  have e9 : (2 * c - 3 + 2 * T) * (w - (u + v)) = (2 * c - 3 + 2 * T) * w - (2 * c - 3) * (u + v) - 2 * T * (u + v) := by grind
  generalize (2 * c - 3 + 2 * T) * w = X1 at *
  generalize (2 * c - 3) * (u + v) = X2 at *
  generalize 2 * T * (u + v) = X3 at *
  generalize (2 * c - 3) * (m - 3) = X4 at *
  generalize c * (p + r) = X5 at *
  generalize (v - u) * (2 * (2 * i - T) + (v - u)) = X6 at *
  generalize (2 * i - T) * (2 * i - T) = X7 at *
  generalize p * r = X8 at *
  generalize p * p = X9 at *
  generalize r * r = X10 at *
  generalize T * T = X11 at *
  generalize m * (m - 1) = X12 at *
  generalize c * m = X13 at *
  omega

/-! ## Counting -/
theorem box_mono (g : Nat → Nat → Nat) {a b c d a1 b1 c1 d1 : Nat} (h1 : a ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 ≤ b) (h4 : c ≤ c1) (h5 : c1 ≤ d1) (h6 : d1 ≤ d) :
    box g a1 b1 c1 d1 ≤ box g a b c d := by
  have p1 := box_eq g (a := a) (b := b) (c := c) (d := d) (by omega) (by omega)
  have p2 := box_eq g (a := a) (b := a1) (c := c) (d := d) (by omega) (by omega)
  have p3 := box_eq g (a := b1) (b := b) (c := c) (d := d) (by omega) (by omega)
  have p4 := box_eq g (a := a1) (b := b1) (c := c) (d := c1) (by omega) (by omega)
  have p5 := box_eq g (a := a1) (b := b1) (c := d1) (d := d) (by omega) (by omega)
  have p6 := box_eq g (a := a1) (b := b1) (c := c1) (d := d1) (by omega) (by omega)
  omega
section
variable {q n : Nat} {g : Nat → Nat → Nat} (hg : Outer q n g)
include hg
/-- the edges that touch the vertices between the ends of an edge -/
theorem touch_edge {x y : Nat} (hxy : x < y) (hy : y < n) (h : g x y ≠ 0) :
    2 * touch g n (x + 1) y ≤ (y - (x + 1)) * (y - (x + 1) - 1) + 2 * q + 4 * (y - (x + 1)) := by
  have h1 := hg.2 x y hxy hy h
  have h2 := inside_le g hg.1 (x + 1) y
  have p1 := box_eq g (a := 0) (b := x + 1) (c := x + 1) (d := y) (by omega) (by omega)
  have p2 := box_eq g (a := 0) (b := x) (c := x + 1) (d := y) (by omega) (by omega)
  have p3 := box_eq g (a := x) (b := x + 1) (c := x + 1) (d := y) (by omega) (by omega)
  have p4 := box_eq g (a := x + 1) (b := y) (c := y) (d := n) (by omega) (by omega)
  have p5 := box_eq g (a := x + 1) (b := y) (c := y) (d := y + 1) (by omega) (by omega)
  have p6 := box_eq g (a := x + 1) (b := y) (c := y + 1) (d := n) (by omega) (by omega)
  have p7 := box_le g hg.1 x (x + 1) (x + 1) y
  have p8 := box_le g hg.1 (x + 1) y y (y + 1)
  rw [show x + 1 - x = 1 by omega, Nat.one_mul] at p7
  rw [show y + 1 - y = 1 by omega, Nat.mul_one] at p8
  unfold touch
  unfold crossed at h1
  omega
/-- the first neighbour of `y` among the vertices `a, …, a + h - 1` -/
theorem first_neighbour {a h y : Nat} (hy : a + h ≤ y) (h1 : box (absent g) a (a + h) y (y + 1) < h) :
    ∃ u, u < h ∧ g (a + u) y ≠ 0 ∧ u ≤ box (absent g) a (a + h) y (y + 1) := by
  have h2 : ∃ u, u < h ∧ g (a + u) y ≠ 0 := by
    refine Classical.byContradiction fun h3 => ?_
    have h4 : box g a (a + h) y (y + 1) = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
      have : j = y := by omega
      subst this
      refine Classical.byContradiction fun h5 => h3 ⟨i - a, by omega, ?_⟩
      rw [show a + (i - a) = i by omega]; exact h5
    have h5 := box_absent g hg.1 (a := a) (b := a + h) (c := y) (d := y + 1) hy
    rw [show a + h - a = h by omega, show y + 1 - y = 1 by omega] at h5
    omega
  obtain ⟨u, ⟨h3, h4⟩, h5⟩ := least_nat h2
  refine ⟨u, h3, h4, ?_⟩
  have h6 : box g a (a + u) y (y + 1) = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
    have : j = y := by omega
    subst this
    refine Classical.byContradiction fun h7 => h5 (i - a) (by omega) ⟨by omega, ?_⟩
    rw [show a + (i - a) = i by omega]; exact h7
  have h7 := box_absent g hg.1 (a := a) (b := a + u) (c := y) (d := y + 1) (by omega)
  rw [show a + u - a = u by omega, show y + 1 - y = 1 by omega] at h7
  have h8 := box_mono (absent g) (a := a) (b := a + h) (c := y) (d := y + 1) (a1 := a) (b1 := a + u) (c1 := y) (d1 := y + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
/-- the last neighbour of `y` among the vertices `b - h, …, b - 1` -/
theorem last_neighbour {b h y : Nat} (hy : y + 1 + h ≤ b) (h1 : box (absent g) y (y + 1) (b - h) b < h) :
    ∃ v, v < h ∧ g y (b - 1 - v) ≠ 0 ∧ v ≤ box (absent g) y (y + 1) (b - h) b := by
  have h2 : ∃ v, v < h ∧ g y (b - 1 - v) ≠ 0 := by
    refine Classical.byContradiction fun h3 => ?_
    have h4 : box g y (y + 1) (b - h) b = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
      have : i = y := by omega
      subst this
      refine Classical.byContradiction fun h5 => h3 ⟨b - 1 - j, by omega, ?_⟩
      rw [show b - 1 - (b - 1 - j) = j by omega]; exact h5
    have h5 := box_absent g hg.1 (a := y) (b := y + 1) (c := b - h) (d := b) (by omega)
    rw [show b - (b - h) = h by omega, show y + 1 - y = 1 by omega] at h5
    omega
  obtain ⟨v, ⟨h3, h4⟩, h5⟩ := least_nat h2
  refine ⟨v, h3, h4, ?_⟩
  have h6 : box g y (y + 1) (b - v) b = 0 := box_zero g fun i j l1 l2 l3 l4 l5 => by
    have : i = y := by omega
    subst this
    refine Classical.byContradiction fun h7 => h5 (b - 1 - j) (by omega) ⟨by omega, ?_⟩
    rw [show b - 1 - (b - 1 - j) = j by omega]; exact h7
  have h7 := box_absent g hg.1 (a := y) (b := y + 1) (c := b - v) (d := b) (by omega)
  rw [show b - (b - v) = v by omega, show y + 1 - y = 1 by omega] at h7
  have h8 := box_mono (absent g) (a := y) (b := y + 1) (c := b - h) (d := b) (a1 := y) (b1 := y + 1) (c1 := b - v) (d1 := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
end

section
variable {q c L n : Nat} {g : Nat → Nat → Nat} (hg : Outer q n g) (hn : c * n < initial g n n)
  (ih : ∀ n', n' < n → ∀ g', Outer q n' g' → initial g' n' n' ≤ c * n') {a m : Nat} (hs : Short q L n g a (a + m)) (hL : 1 ≤ L) (hc : 2 ≤ c)
include hg hn ih hs hL hc
theorem zone_vertex {h T i : Nat} (hm : m = T + 1 + 2 * h) (hi : i ≤ T)
    (H1 : (T : Int) * T ≤ (2 * c - 3) * ((m : Int) - 3) - 4 * q - ((m : Int) * (m - 1) - 2 * ((c : Int) * m) - 2 + 2 * q + 4 * L))
    (H2 : T * T ≤ (2 * c - 3 + 2 * T) * h) :
    4 * (i * (T - i)) ≤ (2 * c - 3 + 2 * T) * (box (absent g) a (a + h) (a + h + i) (a + h + i + 1) + box (absent g) (a + h + i) (a + h + i + 1) (a + m - h) (a + m)) := by
  have hbn := hs.le
  generalize hw : box (absent g) a (a + h) (a + h + i) (a + h + i + 1) + box (absent g) (a + h + i) (a + h + i + 1) (a + m - h) (a + m) = w
  refine Classical.byContradiction fun h0 => ?_
  have h1 : (2 * c - 3 + 2 * T) * w < 4 * (i * (T - i)) := by omega
  have h2 : 4 * (i * (T - i)) ≤ T * T := by
    obtain ⟨j, rfl⟩ : ∃ j, T = i + j := ⟨T - i, by omega⟩
    rw [show i + j - i = j by omega]
    rcases Nat.le_total i j with h3 | h3
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
      have : (i + (i + d)) * (i + (i + d)) = 4 * (i * (i + d)) + d * d := by grind
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
      have : (j + d + j) * (j + d + j) = 4 * ((j + d) * j) + d * d := by grind
      omega
  have h3 : w < h := by
    refine Classical.byContradiction fun h4 => ?_
    have := Nat.mul_le_mul_left (2 * c - 3 + 2 * T) (show h ≤ w by omega)
    omega
  have hT : 1 ≤ T := by
    refine Classical.byContradiction fun h4 => ?_
    have : T = 0 := by omega
    subst this
    omega
  obtain ⟨u, u1, u2, u3⟩ := first_neighbour hg (a := a) (h := h) (y := a + h + i) (by omega) (by omega)
  obtain ⟨v, v1, v2, v3⟩ := last_neighbour hg (b := a + m) (h := h) (y := a + h + i) (by omega) (by omega)
  have t0 := touch_two hg hn ih (a := a + u + 1) (b := a + h + i) (d := a + h + i + 1) (e := a + m - 1 - v) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t1 := touch_edge hg (x := a + u) (y := a + h + i) (by omega) (by omega) u2
  have t2 := touch_edge hg (x := a + h + i) (y := a + m - 1 - v) (by omega) (by omega) v2
  have t3 := box_absent g hg.1 (a := a + u + 1) (b := a + h + i) (c := a + h + i + 1) (d := a + m - 1 - v) (by omega)
  have t4 := box_mono (absent g) (a := a) (b := a + m) (c := a) (d := a + m) (a1 := a + u + 1) (b1 := a + h + i) (c1 := a + h + i + 1) (d1 := a + m - 1 - v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t5 := inside_absent g hg.1 a (a + m)
  have t6 := short_edges_inside hg hn ih hs hL
  rw [show a + m - a = m by omega] at t5 t6
  generalize touch g n (a + u + 1) (a + h + i) = x1 at *
  generalize touch g n (a + h + i + 1) (a + m - 1 - v) = x2 at *
  generalize box g (a + u + 1) (a + h + i) (a + h + i + 1) (a + m - 1 - v) = x3 at *
  generalize box (absent g) (a + u + 1) (a + h + i) (a + h + i + 1) (a + m - 1 - v) = x4 at *
  generalize box (absent g) a (a + m) a (a + m) = x5 at *
  generalize box g a (a + m) a (a + m) = x6 at *
  obtain ⟨p, hp⟩ : ∃ p, a + h + i = a + u + 1 + p := ⟨h + i - u - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, a + m - 1 - v = a + h + i + 1 + r := ⟨m - 1 - v - h - i - 1, by omega⟩
  rw [show a + h + i - (a + u + 1) = p by omega] at t0 t1 t3
  rw [show a + m - 1 - v - (a + h + i + 1) = r by omega] at t0 t2 t3
  have key := zone_arith (c := c) (q := q) (L := L) (m := m) (T := T) (h := h) (i := i) (u := u) (v := v) (w := w) (p := p) (r := r) (E := x6) (Ec := x5) (B := x3) (Bc := x4) (t1 := x1) (t2 := x2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast t0) ?_ ?_ (by exact_mod_cast t3) (by omega) ?_ (by exact_mod_cast t6) H1
  · have e1 : ((4 * (i * (T - i)) : Nat) : Int) = 4 * ((i : Int) * (T - i)) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub hi]; rfl
    have e2 : (((2 * c - 3 + 2 * T) * w : Nat) : Int) = (2 * (c : Int) - 3 + 2 * T) * w := by
      rw [Int.natCast_mul]; congr 1; omega
    omega
  · rcases Nat.eq_zero_or_pos p with h5 | h5
    · subst h5; omega
    · have e1 : ((p * (p - 1) : Nat) : Int) = (p : Int) * (p - 1) := by rw [Int.natCast_mul, Int.ofNat_sub h5]; rfl
      omega
  · rcases Nat.eq_zero_or_pos r with h5 | h5
    · subst h5; omega
    · have e1 : ((r * (r - 1) : Nat) : Int) = (r : Int) * (r - 1) := by rw [Int.natCast_mul, Int.ofNat_sub h5]; rfl
      omega
  · have e1 : ((m * (m - 1) : Nat) : Int) = (m : Int) * (m - 1) := by rw [Int.natCast_mul, Int.ofNat_sub (by omega)]; rfl
    omega
end
end KPageCrossing.OuterPlanar
