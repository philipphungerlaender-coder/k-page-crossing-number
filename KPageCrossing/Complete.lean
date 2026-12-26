import KPageCrossing.Codes
/-! Two pages and `n = 2 m + 1` vertices: every drawing with the least possible number of crossings has a code. -/
namespace KPageCrossing

/-- a number with given binary digits -/
theorem exists_digits (k : Nat) : ∀ P : Nat → Prop, ∃ x, x < 2 ^ k ∧ ∀ i, i < k → (x.testBit i = true ↔ P i) := by
  induction k with
  | zero => exact fun _ => ⟨0, by decide, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro P
    obtain ⟨x, h1, h2⟩ := ih fun i => P (i + 1)
    rcases Classical.em (P 0) with h | h
    · refine ⟨2 * x + 1, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨fun _ => h, fun _ => by rw [Nat.testBit_zero, show (2 * x + 1) % 2 = 1 by omega]; decide⟩
      | succ i => rw [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega]; exact h2 i (by omega)
    · refine ⟨2 * x, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨fun h3 => by rw [Nat.testBit_zero, show 2 * x % 2 = 0 by omega] at h3; exact absurd h3 (by decide), fun h3 => absurd h3 h⟩
      | succ i => rw [Nat.testBit_succ, show 2 * x / 2 = x by omega]; exact h2 i (by omega)

/-- the largest digit -/
theorem exists_top {x : Nat} (h : x ≠ 0) : ∃ i, 2 ^ i ≤ x ∧ x < 2 ^ (i + 1) := ⟨x.log2, Nat.log2_self_le h, Nat.lt_log2_self⟩

section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include hm hn
theorem draw_complete (D : BookDrawing n 2) (hpos : ∀ i, D.pos i = i.val) (h : IsCrossingNumber n 2 (crossings D)) :
    ∃ t k, t < n ∧ Good m k ∧ ∃ p : Fin 2, ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (D.page i j = p ↔ (draw n m t k).page i j = 0) := by
  have h0 : 0 < n := by omega
  obtain ⟨t, p, H1, H2, H3⟩ := (optimal_drawings_two_pages hm hn D hpos).1 h
  -- the edge of the class `r` and the level `l` lies on the page `p`
  let On : Nat → Nat → Prop := fun r l => ∃ i j : Fin n, i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n ∧ (i.val + j.val + t) % n = r ∧ level n i.val j.val = l ∧ D.page i j = p
  have on_iff : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (On ((i.val + j.val + t) % n) (level n i.val j.val) ↔ D.page i j = p) := by
    intro i j h1 h2
    refine ⟨fun ⟨i', j', h3, h4, h5, h6, h7⟩ => ?_, fun h3 => ⟨i, j, h1, h2, rfl, rfl, h3⟩⟩
    have h8 := edge_unique hn h1 h2 j.isLt h3 h4 j'.isLt h5.symm h6.symm
    rw [Fin.ext h8.1, Fin.ext h8.2]; exact h7
  have on_of : ∀ (v u : Fin n) (r l : Nat), (v.val + u.val + t) % n = r → level n v.val u.val = l → 1 ≤ l → D.page v u = p → On r l := by
    intro v u r l h1 h2 h3 h4
    have x1 := level_cases' n v.val u.val
    have x2 := v.isLt
    have x3 := u.isLt
    have x5 : v.val ≠ u.val := fun h5 => by
      rw [h5, level, Nat.max_self, Nat.min_self, Nat.sub_self, Nat.zero_min] at h2; omega
    rcases (by omega : (v.val + 2 ≤ u.val ∧ u.val + 2 ≤ v.val + n) ∨ (u.val + 2 ≤ v.val ∧ v.val + 2 ≤ u.val + n)) with x4 | x4
    · exact ⟨v, u, x4.1, x4.2, h1, h2, h4⟩
    · exact ⟨u, v, x4.1, x4.2, by rw [Nat.add_comm u.val]; exact h1, by rw [level_symm]; exact h2, by rw [D.page_symm]; exact h4⟩
  have F1 : ∀ r l, m + 2 ≤ r → ¬ On r l := by
    intro r l h1 ⟨i, j, h2, h3, h4, _, h5⟩
    exact H1 i j h2 h3 (by omega) h5
  have F2 : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l ∨ (l = 1 ∧ 2 ≤ r ∧ r + 1 ≤ m ∧ On 0 (r - 1) ∧ On (m + 1) (m - r)) := by
    intro r l h1 h2 h3 h4
    obtain ⟨i, j, h5, h6, h7, h8, h9⟩ := edge_exists hn t (show r < n by omega) h3 h4
    rcases H2 ⟨i, by omega⟩ ⟨j, h7⟩ h5 h6 (by show 1 ≤ (i + j + t) % n; omega) (by show (i + j + t) % n ≤ m; omega) with h10 | ⟨h10, h11, v, u, w, h12, h13, h14, h15, h16⟩
    · exact Or.inl ⟨_, _, h5, h6, h8, h9, h10⟩
    · right
      have h10 : 2 ≤ (i + j + t) % n := h10
      have h11 : (i + j + t) % n + 1 ≤ m := h11
      have h12 : ((i + 1) % n = v.val ∧ (v.val + 1) % n = j) ∨ ((j + 1) % n = v.val ∧ (v.val + 1) % n = i) := h12
      rw [h8] at h10 h11
      have hv := v.isLt
      have x1 := level_cases n (show i < j by omega)
      have succ_mod : ∀ x y, x < n → (x + 1) % n = y → (x + 1 < n ∧ y = x + 1) ∨ (x + 1 = n ∧ y = 0) := by
        intro x y y1 y2
        rcases (by omega : x + 1 < n ∨ x + 1 = n) with y3 | y3
        · rw [Nat.mod_eq_of_lt y3] at y2; exact Or.inl ⟨y3, y2.symm⟩
        · rw [y3, Nat.mod_self] at y2; exact Or.inr ⟨y3, y2.symm⟩
      have x2 : l = 1 ∧ (v.val + v.val + t) % n = r := by
        rcases h12 with ⟨x2, x3⟩ | ⟨x2, x3⟩
        · have y1 := succ_mod _ _ (by omega) x2
          have y2 := succ_mod _ _ hv x3
          refine ⟨by omega, ?_⟩
          rw [show v.val + v.val + t = i + j + t by omega]; exact h8
        · have y1 := succ_mod _ _ (by omega) x2
          have y2 := succ_mod _ _ hv x3
          refine ⟨by omega, ?_⟩
          rcases (by omega : v.val + v.val + t = i + j + t + n ∨ v.val + v.val + t + n = i + j + t) with y3 | y3
          · rw [y3, Nat.add_mod_right]; exact h8
          · rw [← Nat.add_mod_right, y3]; exact h8
      have x3 := level_exception hn hv u.isLt h10 h11 x2.2
      have x4 := level_exception hn hv w.isLt h10 h11 x2.2
      exact ⟨x2.1, h10, h11, on_of v u _ _ h13 (x3.1 h13) (by omega) h15, on_of v w _ _ h14 (x4.2 h14) (by omega) h16⟩
  have F3 : ∀ l l', On 0 l → On (m + 1) l' → l + l' + 1 ≤ m := by
    intro l l' ⟨i, j, h1, h2, h3, h4, h5⟩ ⟨i', j', h1', h2', h3', h4', h5'⟩
    refine Classical.byContradiction fun h6 => ?_
    rcases level_cross hn h1 h2 j.isLt h1' h2' j'.isLt h3 h3' (by omega) with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩
    · rcases H3 i i' j j' h7 h8 h9 (Or.inl ⟨h3, h3'⟩) with h10 | h10
      · exact h10 h5
      · exact h10 h5'
    · rcases H3 i' i j' j h7 h8 h9 (Or.inr ⟨h3', h3⟩) with h10 | h10
      · exact h10 h5'
      · exact h10 h5
  obtain ⟨A, hA, hA'⟩ := exists_digits (m - 1) fun i => On 0 (i + 1)
  obtain ⟨B, hB, hB'⟩ := exists_digits (m - 1) fun i => On (m + 1) (i + 1)
  have bitA : ∀ l, 1 ≤ l → l + 1 ≤ m → (A.testBit (l - 1) = true ↔ On 0 l) := fun l h1 h2 => by
    have := hA' (l - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  have bitB : ∀ l, 1 ≤ l → l + 1 ≤ m → (B.testBit (l - 1) = true ↔ On (m + 1) l) := fun l h1 h2 => by
    have := hB' (l - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  -- it is enough to describe the pages by classes and levels
  have fin : ∀ (d : Nat) (k : Code) (q : Fin 2), Good m k → (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → ((On r l ↔ p = q) ↔ k.first m ((r + d) % n) l = true)) →
      ∃ t k, t < n ∧ Good m k ∧ ∃ p : Fin 2, ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (D.page i j = p ↔ (draw n m t k).page i j = 0) := by
    intro d k q G h1
    refine ⟨(t + d) % n, k, Nat.mod_lt _ h0, G, q, fun i j h2 h3 => ?_⟩
    have h4 := level_bounds hn h2 h3
    rw [draw_page, Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod, ← h1 _ _ (Nat.mod_lt _ h0) h4.1 h4.2, on_iff i j h2 h3]
    exact (by decide : ∀ x p q : Fin 2, x = q ↔ (x = p ↔ p = q)) _ _ _
  have other : ∃ q : Fin 2, p ≠ q := (by decide : ∀ p : Fin 2, ∃ q : Fin 2, p ≠ q) p
  have md : ∀ r d c, r + d = c ∨ r + d = c + n → c < n → (r + d) % n = c := by
    intro r d c h1 h2
    rcases h1 with h1 | h1
    · rw [h1]; exact Nat.mod_eq_of_lt h2
    · rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt h2
  have neg : ∀ {P : Prop} {q : Fin 2}, p ≠ q → ((P ↔ p = q) ↔ ¬ P) := fun hq => ⟨fun h1 h2 => hq (h1.1 h2), fun h1 => ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 hq⟩⟩
  rcases Classical.em (A = 0) with a0 | a0
  · -- no edge of the class `0`
    have nA : ∀ l, 1 ≤ l → l + 1 ≤ m → ¬ On 0 l := fun l h1 h2 h3 => by
      have := (bitA l h1 h2).2 h3
      rw [a0, Nat.zero_testBit] at this; exact absurd this (by decide)
    have full : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l := fun r l h1 h2 h3 h4 => by
      rcases F2 r l h1 h2 h3 h4 with h5 | ⟨_, h5, h6, h7, _⟩
      · exact h5
      · exact absurd h7 (nA _ (by omega) (by omega))
    rcases Nat.lt_or_ge (B + 1) (2 ^ (m - 1)) with b0 | b0
    · refine fin 0 ⟨0, B, 0⟩ p (Or.inl ⟨rfl, rfl, b0⟩) fun r l h1 h2 h3 => ?_
      rw [md r 0 r (by omega) h1]
      refine Iff.trans ⟨fun h4 => h4.2 rfl, fun h4 => ⟨fun _ => rfl, fun _ => h4⟩⟩ ?_
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4
      · rw [h4, Code.first_zero, Nat.zero_testBit]
        exact ⟨fun h5 => absurd h5 (nA l h2 h3), fun h5 => absurd h5 (by decide)⟩
      · exact ⟨fun _ => Code.first_true _ _ h4.1 h4.2 (by show ¬ (l = 1 ∧ r = 0); omega), fun _ => full r l h4.1 h4.2 h2 h3⟩
      · rw [h4, Code.first_last]; exact (bitB l h2 h3).symm
      · rw [Code.first_big _ _ h4]
        exact ⟨fun h5 => absurd h5 (F1 r l h4), fun h5 => absurd h5 (by decide)⟩
    · -- all edges of the class `m + 1`: exchange the pages
      obtain ⟨q, hq⟩ := other
      have nB : ∀ l, 1 ≤ l → l + 1 ≤ m → On (m + 1) l := fun l h1 h2 => (bitB l h1 h2).1 (by
        rw [show B = 2 ^ (m - 1) - 1 by omega, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega))
      refine fin m ⟨0, 0, 0⟩ q (Or.inl ⟨rfl, rfl, by have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega); show 0 + 1 < _; omega⟩) fun r l h1 h2 h3 => ?_
      rw [neg hq]
      rcases (by omega : r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4 | h4
      · rw [h4, md 0 m m (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ m = 0); omega), fun _ => nA l h2 h3⟩
      · rw [h4, md 1 m (m + 1) (by omega) (by omega), Code.first_last, Nat.zero_testBit]
        exact ⟨fun h5 => absurd (full 1 l (by omega) (by omega) h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [md r m (r + m) (by omega) (by omega), Code.first_big _ _ (by omega)]
        exact ⟨fun h5 => absurd (full r l (by omega) h4.2 h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [h4, md (m + 1) m 0 (by omega) h0, Code.first_zero, Nat.zero_testBit]
        exact ⟨fun h5 => absurd (nB l h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [md r m (r - (m + 1)) (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ r - (m + 1) = 0); omega), fun _ => F1 r l h4⟩
  · rcases Classical.em (B = 0) with b0 | b0
    · -- no edge of the class `m + 1`: exchange the pages
      obtain ⟨q, hq⟩ := other
      have nB : ∀ l, 1 ≤ l → l + 1 ≤ m → ¬ On (m + 1) l := fun l h1 h2 h3 => by
        have := (bitB l h1 h2).2 h3
        rw [b0, Nat.zero_testBit] at this; exact absurd this (by decide)
      have full : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l := fun r l h1 h2 h3 h4 => by
        rcases F2 r l h1 h2 h3 h4 with h5 | ⟨_, h5, h6, _, h7⟩
        · exact h5
        · exact absurd h7 (nB _ (by omega) (by omega))
      obtain ⟨C, hC, hC'⟩ := exists_digits (m - 1) fun i => ¬ On 0 (i + 1)
      have bitC : ∀ l, 1 ≤ l → l + 1 ≤ m → (C.testBit (l - 1) = true ↔ ¬ On 0 l) := fun l h1 h2 => by
        have := hC' (l - 1) (by omega)
        rwa [Nat.sub_add_cancel h1] at this
      have c0 : C + 1 < 2 ^ (m - 1) := by
        refine Classical.byContradiction fun c0 => a0 (Nat.eq_of_testBit_eq fun i => ?_)
        rw [Nat.zero_testBit]
        rcases Nat.lt_or_ge i (m - 1) with h1 | h1
        · refine Bool.eq_false_iff.2 fun h2 => (hC' i h1).1 ?_ ((hA' i h1).1 h2)
          rw [show C = 2 ^ (m - 1) - 1 by omega, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true h1
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by omega) h1))
      refine fin (m + 1) ⟨0, C, 0⟩ q (Or.inl ⟨rfl, rfl, c0⟩) fun r l h1 h2 h3 => ?_
      rw [neg hq]
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r + 1 ≤ m) ∨ r = m ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4 | h4
      · rw [h4, md 0 (m + 1) (m + 1) (by omega) (by omega), Code.first_last]
        exact (bitC l h2 h3).symm
      · rw [md r (m + 1) (r + (m + 1)) (by omega) (by omega), Code.first_big _ _ (by omega)]
        exact ⟨fun h5 => absurd (full r l (by omega) (by omega) h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [h4, md m (m + 1) 0 (by omega) h0, Code.first_zero, Nat.zero_testBit]
        exact ⟨fun h5 => absurd (full m l (by omega) (by omega) h2 h3) h5, fun h5 => absurd h5 (by decide)⟩
      · rw [h4, md (m + 1) (m + 1) 1 (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ 1 = 0); omega), fun _ => nB l h2 h3⟩
      · rw [md r (m + 1) (r - m) (by omega) (by omega)]
        exact ⟨fun _ => Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ r - m = 0); omega), fun _ => F1 r l h4⟩
    · -- both classes are divided
      obtain ⟨L, h1, h2⟩ := exists_top b0
      have h3 := top_bit h1 h2
      have h4 := bit_lt hB h3
      have h5 : On (m + 1) (L + 1) := (hB' L h4).1 h3
      have h6 : ∀ i, A.testBit i = true → i + L + 3 ≤ m := fun i h6 => by
        have := F3 _ _ ((hA' i (bit_lt hA h6)).1 h6) h5
        omega
      obtain ⟨a, h7⟩ := Nat.exists_testBit_of_ne_zero a0
      have h8 := h6 a h7
      have h9 : A < 2 ^ (m - 2 - L) := Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun h9 => by have := h6 i h9; omega
      -- the only possible exception
      have ex : ∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → On r l ∨ (l = 1 ∧ r = m - (L + 1) ∧ 2 ^ (m - 3 - L) ≤ A) := by
        intro r l x1 x2 x3 x4
        rcases F2 r l x1 x2 x3 x4 with x5 | ⟨x5, x6, x7, x8, x9⟩
        · exact Or.inl x5
        · right
          have y1 := (bitA (r - 1) (by omega) (by omega)).2 x8
          have y2 := bit_lt h2 ((bitB (m - r) (by omega) (by omega)).2 x9)
          have y3 := h6 _ y1
          refine ⟨x5, by omega, ?_⟩
          rw [show r - 1 - 1 = m - 3 - L by omega] at y1
          exact Nat.ge_two_pow_of_testBit y1
      have main : ∀ E, (∀ r l, 1 ≤ r → r ≤ m → 1 ≤ l → l + 1 ≤ m → (On r l ↔ ¬ (l = 1 ∧ r = E))) → Good m ⟨A, B, E⟩ →
          ∃ t k, t < n ∧ Good m k ∧ ∃ p : Fin 2, ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (D.page i j = p ↔ (draw n m t k).page i j = 0) := by
        intro E hE G
        refine fin 0 ⟨A, B, E⟩ p G fun r l x1 x2 x3 => ?_
        rw [md r 0 r (by omega) x1]
        refine Iff.trans ⟨fun h4 => h4.2 rfl, fun h4 => ⟨fun _ => rfl, fun _ => h4⟩⟩ ?_
        rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with x4 | x4 | x4 | x4
        · rw [x4, Code.first_zero]; exact (bitA l x2 x3).symm
        · rw [Code.first_mid _ _ x4.1 x4.2, hE r l x4.1 x4.2 x2 x3]
          rcases Classical.em (l = 1 ∧ r = E) with x5 | x5
          · rw [decide_eq_true x5]; exact ⟨fun x6 => absurd x5 x6, fun x6 => absurd x6 (by decide)⟩
          · rw [decide_eq_false x5]; exact ⟨fun _ => rfl, fun _ => x5⟩
        · rw [x4, Code.first_last]; exact (bitB l x2 x3).symm
        · rw [Code.first_big _ _ x4]
          exact ⟨fun h5 => absurd h5 (F1 r l x4), fun h5 => absurd h5 (by decide)⟩
      have e1 : m - 1 - (L + 1) = m - 2 - L := by omega
      have e2 : m - 2 - (L + 1) = m - 3 - L := by omega
      rcases Classical.em (On (m - (L + 1)) 1) with h10 | h10
      · refine main 0 (fun r l x1 x2 x3 x4 => ⟨fun _ => by omega, fun _ => ?_⟩) (Or.inr ⟨L + 1, by omega, by omega, h1, h2, Or.inl ⟨by show 1 ≤ A; omega, by rw [e1]; exact h9, rfl⟩⟩)
        rcases ex r l x1 x2 x3 x4 with x5 | ⟨x5, x6, _⟩
        · exact x5
        · rw [x5, x6]; exact h10
      · refine main (m - (L + 1)) (fun r l x1 x2 x3 x4 => ⟨fun x5 x6 => h10 (by obtain ⟨rfl, rfl⟩ := x6; exact x5), fun x5 => ?_⟩) (Or.inr ⟨L + 1, by omega, by omega, h1, h2, Or.inr ⟨?_, by rw [e1]; exact h9, rfl⟩⟩)
        · rcases ex r l x1 x2 x3 x4 with x6 | ⟨x6, x7, _⟩
          · exact x6
          · exact absurd ⟨x6, x7⟩ x5
        · rcases ex (m - (L + 1)) 1 (by omega) (by omega) (by omega) (by omega) with x6 | ⟨_, _, x6⟩
          · exact absurd x6 h10
          · rw [e2]; exact x6
end
end KPageCrossing
