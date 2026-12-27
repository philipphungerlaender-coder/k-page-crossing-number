import KPageCrossing.ThreeStray
/-! Three pages: the possible positions of a diagonal between the two neighbours of a vertex that does not lie on the page of one of the two next longer diagonals. -/
namespace KPageCrossing

/-- The conditions for `n = 3 m + 1`: a diagonal of the class `m` with the length `y` lies on the second page, and `p` is a page with the same number of diagonals at this vertex. -/
structure Spot (m : Nat) (Z B A : Nat → Bool) (y p : Nat) : Prop where
  lo : 2 ≤ y
  hi : y ≤ m + 1
  right : B y = true
  left : y + 1 ≤ m → A (2 * m + y) = false
  zero : m ≤ y → Z (m + y) = false
  page : p = if Z (m + y) then 0 else 1

section
variable {n m : Nat} {Z B A : Nat → Bool} (hm : 3 ≤ m)
include hm
/-- one such diagonal, for `n = 3 m + 1` -/
theorem stray_true (hn : n = 3 * m + 1) (V : Valid n m true Z B A) {r : Nat} (hr : r < n) (hB : ∃ y, 2 ≤ y ∧ y + 2 ≤ n ∧ (y + r + m) % 2 = 0 ∧ B y = true) {f : Nat → Nat} (hf : ∀ j, 2 ≤ j → j + 2 ≤ n → f j = loc n m Z B A r j)
    {p : Nat} (hp : p < 3) (le : dg f n p + 1 ≤ m) (ge : ∀ i, i < 3 → i ≠ p → m ≤ dg f n i + 1) (t1 : p ≠ nbl n m Z B A r) (t2 : p ≠ nbr n m Z B A r) : ∃ y, r = m + y ∧ Spot m Z B A y p := by
  have g1 : 2 ≤ m := by omega
  have g2 : 2 * m + 2 ≤ n := by omega
  have c1 := nbl_cases (Z := Z) (B := B) (A := A) g1 g2 hr
  have c2 := nbr_cases (Z := Z) (B := B) (A := A) g1 g2 hr
  have L := fun j a1 a2 => loc_cases (Z := Z) (B := B) (A := A) g1 g2 (r := r) (j := j) a1 a2 hr
  rcases (by omega : p = 2 ∨ p = 1 ∨ p = 0) with rfl | rfl | rfl
  · -- the second page
    exfalso
    rcases (by omega : r < m ∨ 2 * m + 2 ≤ r) with h | h
    · have := dg_ge (f := f) (i := 2) (n := n) (by omega) (m + 1 - r) (2 * m + 1 - r) (2 * m + 1 - r) (2 * m + 1 - r) (by omega) (by omega) (by omega) (by omega) (by omega) fun j hj => by
        rw [hf j (by omega) (by omega)]; have := L j (by omega) (by omega); omega
      omega
    · have := dg_ge (f := f) (i := 2) (n := n) (by omega) (n + m + 1 - r) (n + 2 * m + 1 - r) (n + 2 * m + 1 - r) (n + 2 * m + 1 - r) (by omega) (by omega) (by omega) (by omega) (by omega) fun j hj => by
        rw [hf j (by omega) (by omega)]; have := L j (by omega) (by omega); omega
      omega
  · -- the first page
    have r1 : m + 1 ≤ r := by omega
    have lower := fun a b (h1 : 2 ≤ a) (h2 : a ≤ b) (h3 : b < n) (h : ∀ j, a ≤ j → j < b → f j = 1) => dg_ge (f := f) (i := 1) (n := n) (by omega) a b b b h1 h2 (Nat.le_refl _) (Nat.le_refl _) h3 fun j hj => h j (by omega) (by omega)
    have z : r + 2 ≤ n → Z r = false := fun h => by
      cases h3 : Z r
      · rfl
      · have := lower (n - r) (n + m - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
          rw [hf j (by omega) (by omega)]
          rcases Nat.eq_or_lt_of_le a1 with h4 | h4
          · rw [loc_zero (by omega), show n - j = r by omega, h3]; rfl
          · have := L j (by omega) (by omega); omega
        omega
    have b : m + 2 ≤ r → B (r - m) = true := fun h => by
      cases h3 : B (r - m)
      · have := lower (n + 1 - r) (n + m + 1 - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
          rw [hf j (by omega) (by omega)]
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (show j < n + m - r + 1 by omega)) with h4 | h4
          · rw [loc_right' g1 (by omega), show n - j = r - m by omega, h3]; rfl
          · have := L j (by omega) (by omega); omega
        omega
      · rfl
    have r2 : r ≤ 2 * m + 1 := by
      refine Classical.byContradiction fun h => ?_
      have a1 := ge 0 (by omega) (by omega)
      have a2 := dg_le (f := f) (i := 0) (n := n) (by omega) 2 (n - r + 1) (n + 2 * m + 1 - r) (n - 1) fun j b1 b2 b3 => by
        rw [hf j b1 b2] at b3; have := L j b1 b2; omega
      omega
    have a : r ≤ 2 * m - 1 → A (m + r) = false := fun h => by
      cases h3 : A (m + r)
      · rfl
      · have a1 := ge 2 (by omega) (by omega)
        have a2 := dg_le (f := f) (i := 2) (n := n) (by omega) 2 (2 * m + 1 - r) (n + m - r) (n - 1) fun j b1 b2 b3 => by
          rw [hf j b1 b2] at b3
          by_cases h4 : j = 2 * m + 1 - r
          · rw [loc_left g1 g2 (by omega), show n - j = m + r by omega, h3] at b3; exact absurd b3 (by decide)
          · have := L j b1 b2; omega
        omega
    have r3 : m + 2 ≤ r := by
      refine Classical.byContradiction fun h => ?_
      have a1 := a (by omega)
      rw [nbl_right g1 (by omega)] at t1
      cases h3 : B 3
      · rw [h3] at t1; exact t1 rfl
      · have := V.far g1 g2 (y := 3) (w := m + r) (by omega) (by omega) (by omega) (by omega) (by omega) h3 a1; omega
    refine ⟨r - m, by omega, by omega, by omega, b r3, fun h => ?_, fun h => ?_, ?_⟩
    · rw [show 2 * m + (r - m) = m + r by omega]; exact a (by omega)
    · rw [show m + (r - m) = r by omega]; exact z (by omega)
    · rw [show m + (r - m) = r by omega, z (by omega)]; rfl
  · -- the last page
    have r1 : 1 ≤ r ∧ r ≤ 2 * m := by omega
    have lower := fun a b (h1 : 2 ≤ a) (h2 : a ≤ b) (h3 : b < n) (h : ∀ j, a ≤ j → j < b → f j = 0) => dg_ge (f := f) (i := 0) (n := n) (by omega) a b b b h1 h2 (Nat.le_refl _) (Nat.le_refl _) h3 fun j hj => h j (by omega) (by omega)
    have z : 2 ≤ r → Z r = true := fun h => by
      cases h3 : Z r
      · have := lower (2 * m + 2 - r) (n + 1 - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
          rw [hf j (by omega) (by omega)]
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (show j < n - r + 1 by omega)) with h4 | h4
          · rw [loc_zero (by omega), show n - j = r by omega, h3]; rfl
          · have := L j (by omega) (by omega); omega
        omega
      · rfl
    have a : r ≤ 2 * m - 1 → A (m + r) = false := fun h => by
      cases h3 : A (m + r)
      · rfl
      · have := lower (2 * m + 1 - r) (n - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
          rw [hf j (by omega) (by omega)]
          rcases Nat.eq_or_lt_of_le a1 with h4 | h4
          · rw [loc_left g1 g2 (by omega), show n - j = m + r by omega, h3]; rfl
          · have := L j (by omega) (by omega); omega
        omega
    have r2 : m ≤ r := by
      refine Classical.byContradiction fun h => ?_
      have a1 := ge 1 (by omega) (by omega)
      have a2 := dg_le (f := f) (i := 1) (n := n) (by omega) 2 (m + 1 - r) (n - r) (n - 1) fun j b1 b2 b3 => by
        rw [hf j b1 b2] at b3; have := L j b1 b2; omega
      omega
    have r3 : m + 2 ≤ r := by
      refine Classical.byContradiction fun h => ?_
      have a1 := a (by omega)
      obtain ⟨y, y1, y2, y3, y4⟩ := hB
      have := V.far g1 g2 (y := y) (w := m + r) y1 y2 (by omega) (by omega) (by omega) y4 a1
      omega
    have b : B (r - m) = true := by
      cases h3 : B (r - m)
      · have a1 := ge 2 (by omega) (by omega)
        have a2 := dg_le (f := f) (i := 2) (n := n) (by omega) 2 (2 * m + 2 - r) (n + m + 1 - r) (n - 1) fun j b1 b2 b3 => by
          rw [hf j b1 b2] at b3
          by_cases h4 : j = n + m - r
          · rw [loc_right' g1 (by omega), show n - j = r - m by omega, h3] at b3; exact absurd b3 (by decide)
          · have := L j b1 b2; omega
        omega
      · rfl
    have r4 : r ≤ 2 * m - 1 := by
      refine Classical.byContradiction fun h => ?_
      rw [nbr_left g1 g2 (by omega)] at t2
      cases h3 : A (n - 3)
      · have := V.far g1 g2 (y := r - m) (w := n - 3) (by omega) (by omega) (by omega) (by omega) (by omega) b h3; omega
      · rw [h3] at t2; exact t2 rfl
    refine ⟨r - m, by omega, by omega, by omega, b, fun h => ?_, fun h => ?_, ?_⟩
    · rw [show 2 * m + (r - m) = m + r by omega]; exact a (by omega)
    · omega
    · rw [show m + (r - m) = r by omega, z (by omega)]; rfl
/-- For `n = 3 m + 2` there is no such diagonal. -/
theorem stray_false (hn : n = 3 * m + 2) (V : Valid n (m + 1) false Z B A) {r : Nat} (hr : r < n) {f : Nat → Nat} (hf : ∀ j, 2 ≤ j → j + 2 ≤ n → f j = loc n (m + 1) Z B A r j)
    {p : Nat} (hp : p < 3) (le : dg f n p + 1 ≤ m) (t1 : p ≠ nbl n (m + 1) Z B A r) (t2 : p ≠ nbr n (m + 1) Z B A r) : False := by
  have g1 : 2 ≤ m + 1 := by omega
  have g2 : 2 * (m + 1) + 2 ≤ n := by omega
  have c1 := nbl_cases (Z := Z) (B := B) (A := A) g1 g2 hr
  have c2 := nbr_cases (Z := Z) (B := B) (A := A) g1 g2 hr
  have L := fun j a1 a2 => loc_cases (Z := Z) (B := B) (A := A) g1 g2 (r := r) (j := j) a1 a2 hr
  have lower := fun i a b (h1 : 2 ≤ a) (h2 : a ≤ b) (h3 : b < n) (h : ∀ j, a ≤ j → j < b → f j = i) => dg_ge (f := f) (i := i) (n := n) (by omega) a b b b h1 h2 (Nat.le_refl _) (Nat.le_refl _) h3 fun j hj => h j (by omega) (by omega)
  rcases (by omega : p = 1 ∨ p = 0 ∨ p = 2) with rfl | rfl | rfl
  · -- the first page
    have := lower 1 (n + 1 - r) (n + m + 1 - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
      rw [hf j (by omega) (by omega)]; have := L j (by omega) (by omega); omega
    omega
  · -- the last page
    have := lower 0 (2 * m + 2 - r) (n - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
      rw [hf j (by omega) (by omega)]; have := L j (by omega) (by omega); omega
    omega
  · -- the second page
    rcases (by omega : r ≤ m ∨ 2 * m + 2 ≤ r) with h | h
    · have a : A (m + 1 + r) = true := by
        cases h3 : A (m + 1 + r)
        · have := lower 2 (m + 2 - r) (2 * m + 2 - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
            rw [hf j (by omega) (by omega)]
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (show j < 2 * m + 1 - r + 1 by omega)) with h4 | h4
            · rw [loc_left g1 g2 (by omega), show n - j = m + 1 + r by omega, h3]; rfl
            · have := L j (by omega) (by omega); omega
          omega
        · rfl
      rcases Nat.eq_or_lt_of_le h with h5 | h5
      · rw [nbr_right g1 g2 (by omega)] at t2
        cases h3 : B 3
        · have := V.far g1 g2 (y := 3) (w := m + 1 + r) (by omega) (by omega) (by omega) (by omega) (by omega) h3 a; omega
        · rw [h3] at t2; exact t2 rfl
      · have b : B (m + 1 - r) = false := by
          cases h3 : B (m + 1 - r)
          · rfl
          · have := lower 2 (m + 1 - r) (2 * m + 1 - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
              rw [hf j (by omega) (by omega)]
              rcases Nat.eq_or_lt_of_le a1 with h4 | h4
              · rw [loc_right g1 g2 (by omega), ← h4, h3]; rfl
              · have := L j (by omega) (by omega); omega
            omega
        have := V.far g1 g2 (y := m + 1 - r) (w := m + 1 + r) (by omega) (by omega) (by omega) (by omega) (by omega) b a; omega
    · have b : B (r - m - 1) = false := by
        cases h3 : B (r - m - 1)
        · rfl
        · have := lower 2 (n + m + 1 - r) (n + 2 * m + 1 - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
            rw [hf j (by omega) (by omega)]
            rcases Nat.eq_or_lt_of_le a1 with h4 | h4
            · rw [loc_right' g1 (by omega), show n - j = r - m - 1 by omega, h3]; rfl
            · have := L j (by omega) (by omega); omega
          omega
      rcases Nat.eq_or_lt_of_le h with h5 | h5
      · rw [nbl_left g1 g2 (by omega)] at t1
        cases h3 : A (n - 3)
        · rw [h3] at t1; exact t1 rfl
        · have := V.far g1 g2 (y := r - m - 1) (w := n - 3) (by omega) (by omega) (by omega) (by omega) (by omega) b h3; omega
      · have a : A (n + 2 * m + 1 - r) = true := by
          cases h3 : A (n + 2 * m + 1 - r)
          · have := lower 2 (n + m + 2 - r) (n + 2 * m + 2 - r) (by omega) (by omega) (by omega) fun j a1 a2 => by
              rw [hf j (by omega) (by omega)]
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (show j < n + 2 * m + 1 - r + 1 by omega)) with h4 | h4
              · rw [loc_left' g1 g2 (by omega) (by omega), h4, h3]; rfl
              · have := L j (by omega) (by omega); omega
            omega
          · rfl
        have := V.far g1 g2 (y := r - m - 1) (w := n + 2 * m + 1 - r) (by omega) (by omega) (by omega) (by omega) (by omega) b a; omega
end

/-! ## Two such diagonals are impossible -/
section
variable {n m : Nat} {Z B A : Nat → Bool} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (V : Valid n m true Z B A) {y p : Nat} (S : Spot m Z B A y p)
include hm hn V S
theorem Spot.unique {y' p' : Nat} (S' : Spot m Z B A y' p') (e : (y + y') % 2 = 0) : y = y' ∧ p = p' := by
  have key : ∀ {y y' p p' : Nat}, Spot m Z B A y p → Spot m Z B A y' p' → (y + y') % 2 = 0 → ¬ y < y' := by
    intro y y' p p' S S' e h
    have a1 := S.lo; have a2 := S'.hi
    have := V.far (by omega) (by omega) (y := y') (w := 2 * m + y) (by omega) (by omega) (by omega) (by omega) (by omega) S'.right (S.left (by omega))
    omega
  have h : y = y' := by
    have a1 := key S S' e
    have a2 := key S' S (by omega)
    omega
  subst h
  exact ⟨rfl, S.page.trans S'.page.symm⟩
theorem Spot.half_turn {y' : Nat} (a1 : 2 ≤ y') (a2 : y' ≤ m + 1) (hB : B (n - y') = true) (hA : y' + 1 ≤ m → A (n - (2 * m + y')) = false) (e : (y + (n - y')) % 2 = 0) : False := by
  have b1 := S.lo; have b2 := S.hi
  rcases Nat.lt_or_ge y m with h | h
  · have := V.far (by omega) (by omega) (y := n - y') (w := 2 * m + y) (by omega) (by omega) (by omega) (by omega) (by omega) hB (S.left h); omega
  rcases Nat.lt_or_ge y' m with h' | h'
  · have := V.far (by omega) (by omega) (y := y) (w := n - (2 * m + y')) (by omega) (by omega) (by omega) (by omega) (by omega) S.right (hA h'); omega
  exact V.right (m + y) (n - y') (by unfold Cr; omega) ⟨S.zero h, hB⟩
/-- the vertex before -/
theorem Spot.before {f : Nat → Nat} (hf : ∀ j, 3 ≤ j → j + 2 ≤ n → f j = loc n m Z B A (m + y - 2) j) (f2 : f 2 = p) {p' : Nat} (ge : ∀ i, i < 3 → i ≠ p' → m ≤ dg f n i + 1) (t2 : p' ≠ nbr n m Z B A (m + y - 2)) : False := by
  have b1 := S.lo; have b2 := S.hi
  have g1 : 2 ≤ m := by omega
  have g2 : 2 * m + 2 ≤ n := by omega
  have c2 := nbr_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y - 2) (by omega)
  have L := fun j a1 a2 => loc_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y - 2) (j := j) a1 a2 (by omega)
  have p2 : p ≠ 2 := by rw [S.page]; split <;> decide
  have a1 := ge 2 (by omega) (by omega)
  have a2 := dg_le (f := f) (i := 2) (n := n) (by omega) 3 (if y = 2 then m + 1 else m + 4 - y) (n + 2 - y) (n - 1) fun j c1 c3 c4 => by
    rcases Nat.eq_or_lt_of_le c1 with h | h
    · rw [← h, f2] at c4; exact absurd c4 p2
    · rw [hf j h c3] at c4
      have := L j c1 c3
      by_cases h1 : y = 2
      · rw [ite_eq_left h1]
        by_cases h2 : j = m + 1
        · rw [loc_left g1 g2 (by omega), show n - j = 2 * m by omega] at c4
          cases h3 : A (2 * m)
          · have := V.far g1 g2 (y := y) (w := 2 * m) (by omega) (by omega) (by omega) (by omega) (by omega) S.right h3; omega
          · rw [h3] at c4; exact absurd c4 (by decide)
        · omega
      · rw [ite_eq_right h1]; omega
  split at a2 <;> omega
/-- the vertex after -/
theorem Spot.after {f : Nat → Nat} (hf : ∀ j, 2 ≤ j → j + 3 ≤ n → f j = loc n m Z B A (m + y + 2) j) (f2 : f (n - 2) = p) {p' : Nat} (ge : ∀ i, i < 3 → i ≠ p' → m ≤ dg f n i + 1) (t1 : p' ≠ nbl n m Z B A (m + y + 2))
    (t2 : p' ≠ nbr n m Z B A (m + y + 2)) : False := by
  have b1 := S.lo; have b2 := S.hi
  have g1 : 2 ≤ m := by omega
  have g2 : 2 * m + 2 ≤ n := by omega
  have c1 := nbl_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y + 2) (by omega)
  have c2 := nbr_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y + 2) (by omega)
  have L := fun j a1 a2 => loc_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y + 2) (j := j) a1 a2 (by omega)
  have p2 : p ≠ 2 := by rw [S.page]; split <;> decide
  rcases Nat.lt_or_ge y m with h | h
  · have a1 := ge 2 (by omega) (by omega)
    have a2 := dg_le (f := f) (i := 2) (n := n) (by omega) 2 (m - y) (if y + 1 = m then n - 1 - y else n - 2 - y) (n - 2) fun j c1 c3 c4 => by
      rcases Nat.eq_or_lt_of_le (show j ≤ n - 2 by omega) with h1 | h1
      · rw [h1, f2] at c4; exact absurd c4 p2
      · rw [hf j c1 (by omega)] at c4
        have := L j c1 c3
        by_cases h2 : y + 1 = m
        · rw [ite_eq_left h2]
          by_cases h3 : j = 2 * m
          · rw [loc_right' g1 (by omega), show n - j = m + 1 by omega] at c4
            cases h4 : B (m + 1)
            · rw [h4] at c4; exact absurd c4 (by decide)
            · have := V.far g1 g2 (y := m + 1) (w := 2 * m + y) (by omega) (by omega) (by omega) (by omega) (by omega) h4 (S.left h); omega
          · omega
        · rw [ite_eq_right h2]; omega
    split at a2 <;> omega
  · have p1 : p = 1 := by rw [S.page, S.zero h]; rfl
    have a1 := ge 0 (by omega) (by omega)
    have a2 := dg_le (f := f) (i := 0) (n := n) (by omega) 2 (2 * m - y) (n - 1) (n - 1) fun j c1 c3 c4 => by
      rcases Nat.eq_or_lt_of_le (show j ≤ n - 2 by omega) with h1 | h1
      · rw [h1, f2] at c4; omega
      · rw [hf j c1 (by omega)] at c4
        have := L j c1 c3; omega
    omega
end
end KPageCrossing
