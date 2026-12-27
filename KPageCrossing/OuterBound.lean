import KPageCrossing.OuterVertex
/-! Outer `q`-planar graphs with `n` vertices have at most about `7/5 · √q · n` edges. -/
namespace KPageCrossing.OuterPlanar

/-! ## All vertices in the middle -/
section
variable {q c L n : Nat} {g : Nat → Nat → Nat} (hg : Outer q n g) (hn : c * n < initial g n n)
  (ih : ∀ n', n' < n → ∀ g', Outer q n' g' → initial g' n' n' ≤ c * n') {a m : Nat} (hs : Short q L n g a (a + m)) (hL : 1 ≤ L) (hc : 2 ≤ c)
include hg hs hL in
/-- the corner has `(m - L)²` non-edges -/
theorem initial_absent (hm : m ≤ 2 * L) : box (absent g) a (a + m - L) (a + L) (a + m) = (m - L) * (m - L) := by
  have hab := hs.len
  have h1 := short_corner hg hs hL
  have h2 := box_absent g hg.1 (a := a) (b := a + m - L) (c := a + L) (d := a + m) (by omega)
  rw [show a + m - L - a = m - L by omega, show a + m - (a + L) = m - L by omega] at h2
  omega
include hg hn ih hs hL hc
theorem zone_total {h T : Nat} (hm : m = T + 1 + 2 * h) (h1 : m ≤ 2 * L) (h2 : m ≤ h + L)
    (H1 : (T : Int) * T ≤ (2 * c - 3) * ((m : Int) - 3) - 4 * q - ((m : Int) * (m - 1) - 2 * ((c : Int) * m) - 2 + 2 * q + 4 * L))
    (H2 : T * T ≤ (2 * c - 3 + 2 * T) * h) :
    ∃ W, 2 * (T * T * T) ≤ 3 * ((2 * c - 3 + 2 * T) * W) + 2 * T ∧ W + (m - L) * (m - L) ≤ box (absent g) a (a + m) a (a + m) := by
  have hab := hs.len
  refine ⟨box (absent g) a (a + h) (a + h) (a + h + (T + 1)) + box (absent g) (a + h) (a + h + (T + 1)) (a + m - h) (a + m), ?_, ?_⟩
  · have e1 := box_cols (absent g) a (a + h) (a + h) (T + 1)
    have e2 := box_rows (absent g) (a + h) (a + m - h) (a + m) (T + 1)
    rw [← e1, ← e2, ← sumN_add, ← sumN_mul]
    have e3 := sum_zone T
    have e4 : sumN (T + 1) (fun i => 4 * (i * (T - i))) ≤ sumN (T + 1) fun i => (2 * c - 3 + 2 * T) * (box (absent g) a (a + h) (a + h + i) (a + h + i + 1) + box (absent g) (a + h + i) (a + h + i + 1) (a + m - h) (a + m)) :=
      sumN_le fun i hi => zone_vertex hg hn ih hs hL hc hm (by omega) H1 H2
    rw [sumN_mul] at e4
    omega
  · have e1 := initial_absent hg hs hL h1
    have e2 := box_mono (absent g) (a := a) (b := a + h) (c := a + m - h) (d := a + m) (a1 := a) (b1 := a + m - L) (c1 := a + L) (d1 := a + m) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show a + h + (T + 1) = a + m - h by omega]
    have p1 := box_eq (absent g) (a := a) (b := a + h) (c := a + h) (d := a + m - h) (by omega) (by omega)
    have p2 := box_eq (absent g) (a := a + h) (b := a + m - h) (c := a + m - h) (d := a + m) (by omega) (by omega)
    have p3 := box_eq (absent g) (a := a) (b := a + h) (c := a + m - h) (d := a + m) (by omega) (by omega)
    have p4 := box_eq (absent g) (a := a) (b := a + m) (c := a) (d := a + m) (by omega) (by omega)
    have p5 := box_eq (absent g) (a := a) (b := a + h) (c := a) (d := a + h) (by omega) (by omega)
    have p6 := box_eq (absent g) (a := a + h) (b := a + m - h) (c := a + h) (d := a + m - h) (by omega) (by omega)
    have p7 := box_eq (absent g) (a := a + m - h) (b := a + m) (c := a + m - h) (d := a + m) (by omega) (by omega)
    have c1 := initial_low (absent g) (a := a + m) (c := a + m - h) (by omega)
    have c2 := initial_low (absent g) (a := a + m - h) (c := a + h) (by omega)
    have c3 := initial_low (absent g) (a := a + h) (c := a) (by omega)
    have c4 := initial_low (absent g) (a := a + m) (c := a) (by omega)
    omega
end

/-! ## The inequalities for `c = 28 s + 3` and `L = 35 s` -/
theorem cube_positive (s j : Int) (hs : 0 ≤ s) : 0 ≤ s * (390 * (j * j) - 702 * (j * s) + 2102 * (s * s)) := by
  refine Int.mul_nonneg hs ?_
  have h1 := int_square (10 * j - 9 * s)
  have h2 := int_square s
  have h3 : (10 * j - 9 * s) * (10 * j - 9 * s) = 100 * (j * j) - 180 * (j * s) + 81 * (s * s) := by grind
  omega
/-- the general shape of the last step -/
theorem last_step (K T W Y : Int) (hK : 0 ≤ K) (h1 : 2 * (T * T * T) ≤ 3 * (K * W) + 2 * T) (h2 : 2 * W ≤ Y) (h3 : 3 * (K * Y) < 4 * (T * T * T) - 4 * T) : False := by
  have h4 := Int.mul_nonneg hK (show 0 ≤ Y - 2 * W by omega)
  have h5 : K * (Y - 2 * W) = K * Y - 2 * (K * W) := by grind
  omega

section
variable {s n : Nat} {g : Nat → Nat → Nat} (hg : Outer (400 * (s * s)) n g) (hn : (28 * s + 3) * n < initial g n n)
  (ih : ∀ n', n' < n → ∀ g', Outer (400 * (s * s)) n' g' → initial g' n' n' ≤ (28 * s + 3) * n') {a m : Nat} (hs : Short (400 * (s * s)) (35 * s) n g a (a + m)) (h0 : 1 ≤ s)
include hg hn ih hs h0
/-- an upper bound for twice the number of non-edges -/
theorem absent_le_seven : 2 * (box (absent g) a (a + m) a (a + m) : Int) ≤ (m : Int) * (m - 1) - 2 * ((28 * s + 3) * m) - 2 + 800 * ((s : Int) * s) + 140 * s := by
  have hab := hs.len
  have h1 := inside_absent g hg.1 a (a + m)
  have h2 := short_edges_inside hg hn ih hs (by omega)
  rw [show a + m - a = m by omega] at h1 h2
  have e1 : ((m * (m - 1) : Nat) : Int) = (m : Int) * (m - 1) := by rw [Int.natCast_mul, Int.ofNat_sub (by omega)]; rfl
  have e2 : (((28 * s + 3) * m : Nat) : Int) = (28 * s + 3) * m := by rw [Int.natCast_mul]; rfl
  have e3 : ((s * s : Nat) : Int) = (s : Int) * s := Int.natCast_mul _ _
  omega
/-- the last step, with the inequalities that have to be checked -/
theorem seven_step {h T : Nat} (hm : m = T + 1 + 2 * h) (h1 : m ≤ 70 * s) (h2 : m ≤ h + 35 * s)
    (H1 : (T : Int) * T ≤ 112 * ((s : Int) * m) - m * m + 10 * m - 2400 * ((s : Int) * s) - 308 * s - 7)
    (H2 : (T : Int) * T ≤ (56 * s + 3 + 2 * T) * h)
    (H3 : 3 * ((56 * (s : Int) + 3 + 2 * T) * (114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2)) < 4 * ((T : Int) * T * T) - 4 * T) : False := by
  have hab := hs.len
  have K1 : (T : Int) * T ≤ (2 * ((28 * s + 3 : Nat) : Int) - 3) * ((m : Int) - 3) - 4 * ((400 * (s * s) : Nat) : Int) - ((m : Int) * (m - 1) - 2 * (((28 * s + 3 : Nat) : Int) * m) - 2 + 2 * ((400 * (s * s) : Nat) : Int) + 4 * ((35 * s : Nat) : Int)) := by
    have e1 : (2 * ((28 * s + 3 : Nat) : Int) - 3) * ((m : Int) - 3) - 4 * ((400 * (s * s) : Nat) : Int) - ((m : Int) * (m - 1) - 2 * (((28 * s + 3 : Nat) : Int) * m) - 2 + 2 * ((400 * (s * s) : Nat) : Int) + 4 * ((35 * s : Nat) : Int)) =
        112 * ((s : Int) * m) - m * m + 10 * m - 2400 * ((s : Int) * s) - 308 * s - 7 := by
      simp only [Int.natCast_mul, Int.natCast_add]
      grind
    rw [e1]
    exact H1
  have K2 : T * T ≤ (2 * (28 * s + 3) - 3 + 2 * T) * h := by
    have e1 : (((2 * (28 * s + 3) - 3 + 2 * T) * h : Nat) : Int) = (56 * s + 3 + 2 * T) * h := by
      rw [show 2 * (28 * s + 3) - 3 + 2 * T = 56 * s + 3 + 2 * T by omega]
      simp only [Int.natCast_mul, Int.natCast_add]; rfl
    have e2 : ((T * T : Nat) : Int) = (T : Int) * T := Int.natCast_mul _ _
    omega
  obtain ⟨W, h3, h4⟩ := zone_total hg hn ih hs (by omega) (by omega) hm (by omega) h2 K1 K2
  have h5 := absent_le_seven hg hn ih hs h0
  refine last_step (56 * (s : Int) + 3 + 2 * T) T W (114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2) (by omega) ?_ ?_ H3
  · have e1 : ((2 * (T * T * T) : Nat) : Int) = 2 * ((T : Int) * T * T) := by simp only [Int.natCast_mul]; rfl
    have e2 : ((3 * ((2 * (28 * s + 3) - 3 + 2 * T) * W) + 2 * T : Nat) : Int) = 3 * ((56 * (s : Int) + 3 + 2 * T) * W) + 2 * T := by
      rw [show 2 * (28 * s + 3) - 3 + 2 * T = 56 * s + 3 + 2 * T by omega]
      simp only [Int.natCast_mul, Int.natCast_add]; rfl
    omega
  · have e1 : (((m - 35 * s) * (m - 35 * s) : Nat) : Int) = ((m : Int) - 35 * s) * (m - 35 * s) := by
      rw [Int.natCast_mul, Int.ofNat_sub (by omega), Int.natCast_mul]; rfl
    have e2 : (m : Int) * (m - 1) - 2 * ((28 * s + 3) * m) - 2 + 800 * ((s : Int) * s) + 140 * s - 2 * (((m : Int) - 35 * s) * (m - 35 * s)) =
        114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2 := by grind
    omega
/-- `m < 39 s` -/
theorem seven_case_a (h1 : m < 39 * s) : False := by
  have hab := hs.len
  obtain ⟨j, hj⟩ : ∃ j, m = 35 * s + j := ⟨m - 35 * s, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, T + 1 = 17 * s + j := ⟨17 * s + j - 1, by omega⟩
  have f1 : (0 : Int) ≤ (j : Int) * (4 * s - j) := Int.mul_nonneg (by omega) (by omega)
  have f2 : (0 : Int) ≤ (s : Int) * (4 * s - j) := Int.mul_nonneg (by omega) (by omega)
  have f3 : (0 : Int) ≤ (s : Int) * j := Int.mul_nonneg (by omega) (by omega)
  have f4 : (0 : Int) ≤ (j : Int) * j := Int.mul_nonneg (by omega) (by omega)
  have f5 : (0 : Int) ≤ (j : Int) * j * j := Int.mul_nonneg f4 (by omega)
  have f6 : (0 : Int) ≤ (s : Int) * (s - 1) := Int.mul_nonneg (by omega) (by omega)
  have f7 := cube_positive s j (by omega)
  have e1 : (m : Int) = 35 * s + j := by omega
  have e2 : (T : Int) = 17 * s + j - 1 := by omega
  refine seven_step hg hn ih hs h0 (h := 9 * s) (T := T) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · have : 112 * ((s : Int) * m) - m * m + 10 * m - 2400 * ((s : Int) * s) - 308 * s - 7 - T * T = 2 * ((j : Int) * (4 * s - j)) + 6 * ((s : Int) * (s - 1)) + 82 * s + 12 * j - 8 := by
      rw [e1, e2]; grind
    omega
  · have : (56 * (s : Int) + 3 + 2 * T) * ((9 * s : Nat) : Int) - T * T = (j : Int) * (4 * s - j) + 20 * ((s : Int) * (4 * s - j)) + 441 * ((s : Int) * (s - 1)) + 484 * s + 2 * j - 1 := by
      rw [e2, show ((9 * s : Nat) : Int) = 9 * (s : Int) from rfl]; grind
    omega
  · have : 4 * ((T : Int) * T * T) - 4 * T - 3 * ((56 * (s : Int) + 3 + 2 * T) * (114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2)) =
        10 * ((j : Int) * j * j) + 33 * ((j : Int) * j) + (s : Int) * (390 * ((j : Int) * j) - 702 * ((j : Int) * s) + 2102 * ((s : Int) * s)) + 2070 * ((s : Int) * j) + 41 * j + 24687 * ((s : Int) * (s - 1)) + 25678 * s + 6 := by
      rw [e1, e2]; grind
    omega
/-- `53 s ≤ m ≤ 70 s` -/
theorem seven_case_d (h1 : 53 * s ≤ m) (h2 : m ≤ 70 * s) : False := by
  have h3 := initial_absent hg hs (by omega) (by omega)
  have h4 := box_mono (absent g) (a := a) (b := a + m) (c := a) (d := a + m) (a1 := a) (b1 := a + m - 35 * s) (c1 := a + 35 * s) (d1 := a + m) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h5 := absent_le_seven hg hn ih hs h0
  have e1 : (((m - 35 * s) * (m - 35 * s) : Nat) : Int) = ((m : Int) - 35 * s) * (m - 35 * s) := by
    rw [Int.natCast_mul, Int.ofNat_sub (by omega), Int.natCast_mul]; rfl
  have e2 : (m : Int) * (m - 1) - 2 * ((28 * s + 3) * m) - 2 + 800 * ((s : Int) * s) + 140 * s - 2 * (((m : Int) - 35 * s) * (m - 35 * s)) =
      114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2 := by grind
  have e3 : (0 : Int) ≤ ((m : Int) - 42 * s - 11 * s) * (m - 42 * s + 11 * s) := Int.mul_nonneg (by omega) (by omega)
  have e4 : ((m : Int) - 42 * s - 11 * s) * (m - 42 * s + 11 * s) = (m - 42 * s) * (m - 42 * s) - 121 * ((s : Int) * s) := by grind
  have e5 : (0 : Int) ≤ (s : Int) * s := Int.mul_nonneg (by omega) (by omega)
  omega
/-- `70 s < m` -/
theorem seven_case_e (h1 : 70 * s < m) : False := by
  have h2 := short_edges_inside hg hn ih hs (by omega)
  have h3 := short_corner hg hs (by omega)
  have h4 := inside_le g hg.1 a (a + 35 * s)
  have h5 := inside_le g hg.1 (a + m - 35 * s) (a + m)
  have p1 := box_eq g (a := a) (b := a + m) (c := a) (d := a + m) (by omega) (by omega)
  have p2 := box_eq g (a := a) (b := a + 35 * s) (c := a) (d := a + 35 * s) (by omega) (by omega)
  have p3 := box_eq g (a := a + m - 35 * s) (b := a + m) (c := a + m - 35 * s) (d := a + m) (by omega) (by omega)
  have p4 := box_eq g (a := a) (b := a + m - 35 * s) (c := a + 35 * s) (d := a + m) (by omega) (by omega)
  have c1 := initial_low g (a := a + m) (c := a + m - 35 * s) (by omega)
  have c2 := initial_low g (a := a + m - 35 * s) (c := a + 35 * s) (by omega)
  have c3 := initial_low g (a := a + 35 * s) (c := a) (by omega)
  have c4 := initial_low g (a := a + m) (c := a) (by omega)
  rw [show a + 35 * s - a = 35 * s by omega] at h4
  rw [show a + m - (a + m - 35 * s) = 35 * s by omega] at h5
  rw [show a + m - a = m by omega] at h2
  have e1 : (28 * s + 3) * (70 * s) ≤ (28 * s + 3) * m := Nat.mul_le_mul_left _ (by omega)
  have e2 : (28 * s + 3) * (70 * s) = 1960 * (s * s) + 210 * s := by grind
  have e3 : 35 * s * (35 * s - 1) ≤ 35 * s * (35 * s) := Nat.mul_le_mul_left _ (by omega)
  have e4 : 35 * s * (35 * s) = 1225 * (s * s) := by grind
  omega
/-- `39 s ≤ m < 49 s` -/
theorem seven_case_b (h1 : 39 * s ≤ m) (h2 : m < 49 * s) : False := by
  have hab := hs.len
  obtain ⟨h, T, hm, hT1, hT2⟩ : ∃ h T, m = T + 1 + 2 * h ∧ 21 * s ≤ T + 1 ∧ T ≤ 21 * s := by
    rcases Nat.mod_two_eq_zero_or_one (m - 21 * s) with h3 | h3
    · exact ⟨(m - 21 * s) / 2, 21 * s - 1, by omega, by omega, by omega⟩
    · exact ⟨(m - 21 * s) / 2, 21 * s, by omega, by omega, by omega⟩
  have f0 : (0 : Int) ≤ (s : Int) * s := Int.mul_nonneg (by omega) (by omega)
  have f1 : (T : Int) * T ≤ (21 * s) * (21 * s) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have f2 : (21 * (s : Int)) * (21 * s) = 441 * ((s : Int) * s) := by grind
  have f3 : (0 : Int) ≤ ((m : Int) - 39 * s) * (49 * s - m) := Int.mul_nonneg (by omega) (by omega)
  refine seven_step hg hn ih hs h0 (h := h) (T := T) hm (by omega) (by omega) ?_ ?_ ?_
  · have e1 : ((m : Int) - 39 * s) * (49 * s - m) = 88 * ((s : Int) * m) - m * m - 1911 * ((s : Int) * s) := by grind
    have e2 : (0 : Int) ≤ (s : Int) * (m - 39 * s) := Int.mul_nonneg (by omega) (by omega)
    have e3 : (s : Int) * (m - 39 * s) = (s : Int) * m - 39 * ((s : Int) * s) := by grind
    omega
  · have e1 : (0 : Int) ≤ (T : Int) * (4 * h - T) := Int.mul_nonneg (by omega) (by omega)
    have e2 : (0 : Int) ≤ (56 * (s : Int) + 3 - 2 * T) * h := Int.mul_nonneg (by omega) (by omega)
    have e3 : (56 * (s : Int) + 3 + 2 * T) * h - T * T = (56 * (s : Int) + 3 - 2 * T) * h + T * (4 * h - T) := by grind
    omega
  · have e1 : ((m : Int) - 42 * s) * (m - 42 * s) = m * m - 84 * ((s : Int) * m) + 1764 * ((s : Int) * s) := by grind
    have e2 : 114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2 ≤ 114 * ((s : Int) * s) - 133 * s := by
      have := int_square ((m : Int) - 42 * s)
      omega
    generalize 114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2 = Y at *
    rcases Nat.lt_or_eq_of_le h0 with h3 | h3
    · have e3 : (0 : Int) ≤ (56 * (s : Int) + 3 + 2 * T) * (114 * ((s : Int) * s) - Y) := Int.mul_nonneg (by omega) (by omega)
      have e4 : (0 : Int) ≤ (98 * (s : Int) + 3 - (56 * (s : Int) + 3 + 2 * T)) * (114 * ((s : Int) * s)) := Int.mul_nonneg (by omega) (by omega)
      have e5 : (0 : Int) ≤ (s : Int) * s * (s - 2) := Int.mul_nonneg f0 (by omega)
      have e6 : (21 * (s : Int) - 1) * (21 * s - 1) * (21 * s - 1) - (21 * s - 1) ≤ (T : Int) * T * T - T := by
        rcases (show (T : Int) = 21 * s - 1 ∨ (T : Int) = 21 * s by omega) with h4 | h4
        · rw [h4]; exact Int.le_refl _
        · have e7 : (0 : Int) ≤ 3 * ((21 * (s : Int)) * (21 * s - 1)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
          have e8 : (21 * (s : Int)) * (21 * s) * (21 * s) - 21 * s - ((21 * (s : Int) - 1) * (21 * s - 1) * (21 * s - 1) - (21 * s - 1)) = 3 * ((21 * (s : Int)) * (21 * s - 1)) := by grind
          rw [h4]; omega
      have e9 : 4 * ((21 * (s : Int) - 1) * (21 * s - 1) * (21 * s - 1) - (21 * s - 1)) - 3 * ((98 * (s : Int) + 3) * (114 * ((s : Int) * s))) =
          3528 * ((s : Int) * s * (s - 2)) + 738 * ((s : Int) * s) + 168 * s := by grind
      have e10 : (98 * (s : Int) + 3) * (114 * ((s : Int) * s)) = (56 * (s : Int) + 3 + 2 * T) * Y + (56 * (s : Int) + 3 + 2 * T) * (114 * ((s : Int) * s) - Y) + (98 * (s : Int) + 3 - (56 * (s : Int) + 3 + 2 * T)) * (114 * ((s : Int) * s)) := by grind
      omega
    · subst h3
      have e3 : (0 : Int) ≤ (56 * ((1 : Nat) : Int) + 3 + 2 * T) * (-Y) := Int.mul_nonneg (by omega) (by omega)
      have e4 : (56 * ((1 : Nat) : Int) + 3 + 2 * T) * (-Y) = -((56 * ((1 : Nat) : Int) + 3 + 2 * T) * Y) := by grind
      have e5 : (0 : Int) ≤ (T : Int) * ((T - 2) * (T + 2)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      have e6 : (T : Int) * ((T - 2) * (T + 2)) = T * T * T - 4 * T := by grind
      omega
/-- `49 s ≤ m < 53 s` -/
theorem seven_case_c (h1 : 49 * s ≤ m) (h2 : m < 53 * s) : False := by
  have hab := hs.len
  obtain ⟨h, T, hm, hT1, hT2⟩ : ∃ h T, m = T + 1 + 2 * h ∧ 17 * s ≤ T + 1 ∧ T ≤ 17 * s := by
    rcases Nat.mod_two_eq_zero_or_one (m - 17 * s) with h3 | h3
    · exact ⟨(m - 17 * s) / 2, 17 * s - 1, by omega, by omega, by omega⟩
    · exact ⟨(m - 17 * s) / 2, 17 * s, by omega, by omega, by omega⟩
  have f0 : (0 : Int) ≤ (s : Int) * s := Int.mul_nonneg (by omega) (by omega)
  have f1 : (T : Int) * T ≤ (17 * s) * (17 * s) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have f2 : (17 * (s : Int)) * (17 * s) = 289 * ((s : Int) * s) := by grind
  have f3 : (0 : Int) ≤ ((m : Int) - 49 * s) * (53 * s - m) := Int.mul_nonneg (by omega) (by omega)
  refine seven_step hg hn ih hs h0 (h := h) (T := T) hm (by omega) (by omega) ?_ ?_ ?_
  · have e1 : ((m : Int) - 49 * s) * (53 * s - m) = 102 * ((s : Int) * m) - m * m - 2597 * ((s : Int) * s) := by grind
    have e2 : (0 : Int) ≤ (s : Int) * (m - 49 * s) := Int.mul_nonneg (by omega) (by omega)
    have e3 : (s : Int) * (m - 49 * s) = (s : Int) * m - 49 * ((s : Int) * s) := by grind
    omega
  · have e1 : (0 : Int) ≤ (T : Int) * (4 * h - T) := Int.mul_nonneg (by omega) (by omega)
    have e2 : (0 : Int) ≤ (56 * (s : Int) + 3 - 2 * T) * h := Int.mul_nonneg (by omega) (by omega)
    have e3 : (56 * (s : Int) + 3 + 2 * T) * h - T * T = (56 * (s : Int) + 3 - 2 * T) * h + T * (4 * h - T) := by grind
    omega
  · have e1 : ((m : Int) - 42 * s) * (m - 42 * s) = m * m - 84 * ((s : Int) * m) + 1764 * ((s : Int) * s) := by grind
    have e2 : 114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2 ≤ 65 * ((s : Int) * s) - 133 * s := by
      have e3 : (0 : Int) ≤ ((m : Int) - 42 * s - 7 * s) * (m - 42 * s + 7 * s) := Int.mul_nonneg (by omega) (by omega)
      have e4 : ((m : Int) - 42 * s - 7 * s) * (m - 42 * s + 7 * s) = (m - 42 * s) * (m - 42 * s) - 49 * ((s : Int) * s) := by grind
      omega
    generalize 114 * ((s : Int) * s) - (m - 42 * s) * (m - 42 * s) - 7 * m + 140 * s - 2 = Y at *
    rcases Nat.lt_or_eq_of_le h0 with h3 | h3
    · have e3 : (0 : Int) ≤ (56 * (s : Int) + 3 + 2 * T) * (65 * ((s : Int) * s) - Y) := Int.mul_nonneg (by omega) (by omega)
      have e4 : (0 : Int) ≤ (90 * (s : Int) + 3 - (56 * (s : Int) + 3 + 2 * T)) * (65 * ((s : Int) * s)) := Int.mul_nonneg (by omega) (by omega)
      have e5 : (0 : Int) ≤ (s : Int) * s * (s - 2) := Int.mul_nonneg f0 (by omega)
      have e6 : (17 * (s : Int) - 1) * (17 * s - 1) * (17 * s - 1) - (17 * s - 1) ≤ (T : Int) * T * T - T := by
        rcases (show (T : Int) = 17 * s - 1 ∨ (T : Int) = 17 * s by omega) with h4 | h4
        · rw [h4]; exact Int.le_refl _
        · have e7 : (0 : Int) ≤ 3 * ((17 * (s : Int)) * (17 * s - 1)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
          have e8 : (17 * (s : Int)) * (17 * s) * (17 * s) - 17 * s - ((17 * (s : Int) - 1) * (17 * s - 1) * (17 * s - 1) - (17 * s - 1)) = 3 * ((17 * (s : Int)) * (17 * s - 1)) := by grind
          rw [h4]; omega
      have e9 : 4 * ((17 * (s : Int) - 1) * (17 * s - 1) * (17 * s - 1) - (17 * s - 1)) - 3 * ((90 * (s : Int) + 3) * (65 * ((s : Int) * s))) =
          2102 * ((s : Int) * s * (s - 2)) + 151 * ((s : Int) * s) + 136 * s := by grind
      have e10 : (90 * (s : Int) + 3) * (65 * ((s : Int) * s)) = (56 * (s : Int) + 3 + 2 * T) * Y + (56 * (s : Int) + 3 + 2 * T) * (65 * ((s : Int) * s) - Y) + (90 * (s : Int) + 3 - (56 * (s : Int) + 3 + 2 * T)) * (65 * ((s : Int) * s)) := by grind
      omega
    · subst h3
      have e3 : (0 : Int) ≤ (56 * ((1 : Nat) : Int) + 3 + 2 * T) * (-Y) := Int.mul_nonneg (by omega) (by omega)
      have e4 : (56 * ((1 : Nat) : Int) + 3 + 2 * T) * (-Y) = -((56 * ((1 : Nat) : Int) + 3 + 2 * T) * Y) := by grind
      have e5 : (0 : Int) ≤ (T : Int) * ((T - 2) * (T + 2)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      have e6 : (T : Int) * ((T - 2) * (T + 2)) = T * T * T - 4 * T := by grind
      omega
theorem seven_no_interval : False := by
  have hab := hs.len
  rcases Nat.lt_or_ge m (39 * s) with h1 | h1
  · exact seven_case_a hg hn ih hs h0 h1
  · rcases Nat.lt_or_ge m (49 * s) with h2 | h2
    · exact seven_case_b hg hn ih hs h0 h1 h2
    · rcases Nat.lt_or_ge m (53 * s) with h3 | h3
      · exact seven_case_c hg hn ih hs h0 h2 h3
      · rcases Nat.lt_or_ge (70 * s) m with h4 | h4
        · exact seven_case_e hg hn ih hs h0 h4
        · exact seven_case_d hg hn ih hs h0 h3 h4
end

/-- the bound for ordered vertices -/
theorem outer_ordered (s : Nat) (h0 : 1 ≤ s) : ∀ n g, Outer (400 * (s * s)) n g → initial g n n ≤ (28 * s + 3) * n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro g hg
    refine Nat.le_of_not_lt fun hn => ?_
    have h1 : 35 * s ≤ n := by
      have h2 := inside_le g hg.1 0 n
      have h3 : box g 0 n 0 n = initial g n n := by
        have := box_eq g (a := 0) (b := n) (c := 0) (d := n) (by omega) (by omega)
        have c1 := initial_zero g 0
        have c2 := initial_zero g n
        have c3 := initial_low g (a := n) (c := 0) (by omega)
        omega
      rw [h3, Nat.sub_zero] at h2
      refine Nat.le_of_not_lt fun h4 => ?_
      have h5 : n * (n - 1) ≤ n * (35 * s) := Nat.mul_le_mul_left _ (by omega)
      have h6 : n * (35 * s) = 35 * (s * n) := by grind
      have h7 : (28 * s + 3) * n = 28 * (s * n) + 3 * n := by grind
      omega
    obtain ⟨a, b, hs⟩ := short_exists (q := 400 * (s * s)) g h1
    have hab := hs.len
    obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
    exact seven_no_interval hg hn ih hs h0
end KPageCrossing.OuterPlanar
