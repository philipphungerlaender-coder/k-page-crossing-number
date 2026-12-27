import KPageCrossing.Decode
/-! The number of diagonals between the two neighbours of a vertex that do not lie on the page of the next longer diagonals is bounded in terms of `k`. -/
namespace KPageCrossing

/-- the long diagonals at the vertex `v` with the number `j`: there are exactly `m - 1`, and `v, l` is the first one -/
structure Block (P : Nat → Nat → Nat) (n m v j l : Nat) : Prop where
  first : v + 3 ≤ l
  last : l + m + 1 ≤ v + n
  before : ∀ s, v + 3 ≤ s → s < l → P v s < j
  mid : ∀ t, l ≤ t → t + 1 < l + m → P v t = j
  after : ∀ t, l + m ≤ t + 1 → t + 3 ≤ v + n → j < P v t

/-- Let the diagonal `r + 1, r + 3` lie on another page than the next longer diagonals. Then the vertex `r + 2` has exactly `m - 1` diagonals on this page, and they are long and have the same number. -/
theorem Colouring.stray_block {c : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k)
    {r : Nat} (hr : 1 ≤ r) (h1 : c (r + 1) (r + 3) ≠ c r (r + 3)) (h2 : c (r + 1) (r + 3) ≠ c (r + 1) (r + 4)) : ∃ j l, Block (lift c 3) n m (r + 2) j l := by
  have Q := D.isLocal hm (by omega)
  have hK := D.strips_eq hm hn hk
  have hp := D.lt (r + 1) (r + 3)
  generalize hq : c (r + 1) (r + 3) = p at *
  have P := D.page p hp
  obtain ⟨x, y, x1, x2, x3⟩ := D.exists_long hm (by omega) hp
  -- the numbers of the page
  have res : ∀ {a b : Nat}, a + 3 ≤ b → b + 3 ≤ a + n → (h p a b = 1 ↔ lift c 3 a b % k = lift c 3 x y % k) := fun {a b} u1 u2 => by
    rw [D.one p a b hp (by omega) (by omega), ← D.same_page hm hn hk u1 u2 x1 x2, x3]
  have s1 : lift c 3 (r + 1) (r + 4) ≤ lift c 3 r (r + 3) + 1 := D.level_le hm hn (by omega) (by omega)
  have s2 : lift c 3 r (r + 3) ≤ lift c 3 (r + 1) (r + 4) := D.level_ge hm hn (by omega) (by omega)
  have s3 : lift c 3 (r + 2) (r + 5) ≤ lift c 3 (r + 1) (r + 4) + 1 := D.level_le hm hn (by omega) (by omega)
  have s5 : lift c 3 (r - 1 + 1) (r + 3) ≤ lift c 3 (r - 1) (r + 2) + 1 := D.level_le hm hn (by omega) (by omega)
  have s7 := Q.lift_flip (a := r - 1) (b := r + 2) (by omega) (by omega)
  have s8 := Q.lift_flip (a := r) (b := r + 3) (by omega) (by omega)
  rw [show r - 1 + 1 = r by omega] at s5
  rw [show r - 1 + n = r + n - 1 by omega, hK] at s7
  rw [hK] at s8
  have r1 : lift c 3 r (r + 3) % k ≠ lift c 3 x y % k := fun e => h1 (x3.symm.trans ((D.same_page hm hn hk x1 x2 (by omega) (by omega)).2 e.symm))
  have r2 : lift c 3 (r + 1) (r + 4) % k ≠ lift c 3 x y % k := fun e => h2 (x3.symm.trans ((D.same_page hm hn hk x1 x2 (by omega) (by omega)).2 e.symm))
  obtain ⟨j, j1, j2, j3⟩ := exists_res (lift c 3 (r + 1) (r + 4)) (Nat.mod_lt (lift c 3 x y) (show 0 < k by omega))
  have j4 : lift c 3 (r + 1) (r + 4) ≠ j := by rintro rfl; exact r2 j3
  have j5 : j ≠ lift c 3 r (r + 3) + k := by rintro rfl; rw [Nat.add_mod_right] at j3; exact r1 j3
  -- the first neighbour of `r + 2`
  obtain ⟨l, l1, l2, l3, l4⟩ := Local.first_right (c := c) (e := 3) (a := r + 2) (b := r + 5) (b' := r + n - 1) (i := j) (Nat.le_refl _) (by omega) (by omega) (by omega)
  have c1 := P.ge_edge (a := r + 1) (b := r + 3) (p := l) (by omega) (Or.inl ((D.one p _ _ hp (by omega) (by omega)).2 hq)) (by omega) (by omega)
  have e1 : nb (h p) (r + 1) (r + 3 + 1) l = 0 := nb_zero fun t u1 u2 => by
    have u3 : ¬ lift c 3 (r + 1) t % k = lift c 3 x y % k := by
      intro u4
      have u5 := Local.mono_right (c := c) (e := 3) (a := r + 1) (b := r + 4) (b' := t) (by omega) u1
      have u6 : lift c 3 (r + 1) t < j := by
        rcases Nat.eq_or_lt_of_le u1 with u7 | u7
        · rw [← u7]; exact Nat.lt_of_le_of_ne j1 j4
        · exact Nat.lt_of_le_of_lt (Q.mono_up (a := r + 1) (a' := r + 2) (b := t) (by omega) (by omega) (by omega)) (l4 t (by omega) u2)
      have := eq_of_res (u4.trans j3.symm) (by omega) (by omega)
      omega
    have := P.H.le (r + 1) t
    have := (res (a := r + 1) (b := t) (by omega) (by omega))
    omega
  have last : h p (r + 3) (r + n) = 0 := by
    refine D.zero hp (by omega) (by omega) ?_
    rw [Q.C.flip]; exact fun e => h1 e.symm
  have e2 := nb_lt P.H (a := r + 3) (p := l) (q := r + 1 + n) (t := r + n) (by omega) (by omega) last
  -- the neighbours of `r + 3` behind `l` are neighbours of `r + 2` with the number `j`
  have e3 : ∀ t, l ≤ t → t < r + 1 + n → h p (r + 3) t = 1 → t + 1 ≤ r + n ∧ lift c 3 (r + 2) t = j := fun t u1 u2 u3 => by
    have u4 : t ≠ r + n := by rintro rfl; omega
    refine ⟨by omega, ?_⟩
    have u5 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := l) (b' := t) (by omega) u1
    rcases Nat.eq_or_lt_of_le (show r + 5 ≤ t by omega) with u6 | u6
    · have : t = l := by omega
      rw [this, l3]
    · have u7 := (res (a := r + 3) (b := t) (by omega) (by omega)).1 u3
      have u8 := Q.mono_up (a := r + 2) (a' := r + 3) (b := t) (by omega) (by omega) (by omega)
      have u9 := Local.mono_right (c := c) (e := 3) (a := r + 3) (b := t) (b' := r + n) (by omega) (by omega)
      have := eq_of_res (u7.trans j3.symm) (by omega) (by omega)
      omega
  -- there are at least `m - 1` of them
  have f1 : l + m ≤ r + n + 1 ∧ lift c 3 (r + 2) (l + m - 2) = j := by
    refine Classical.byContradiction fun f0 => ?_
    have f2 : ∀ t, l ≤ t → t < r + 1 + n → h p (r + 3) t = 1 → t < l + (m - 2) := fun t u1 u2 u3 => by
      obtain ⟨u4, u5⟩ := e3 t u1 u2 u3
      refine Classical.byContradiction fun u6 => f0 ⟨by omega, ?_⟩
      have u7 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := l) (b' := l + m - 2) (by omega) (by omega)
      have u8 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := l + m - 2) (b' := t) (by omega) (by omega)
      omega
    have f3 : nb (h p) (r + 3) l (r + 1 + n) ≤ m - 2 := by
      rcases Nat.lt_or_ge (l + (m - 2)) (r + 1 + n) with u1 | u1
      · have u2 : nb (h p) (r + 3) l (r + 1 + n) = nb (h p) (r + 3) l (l + (m - 2)) + nb (h p) (r + 3) (l + (m - 2)) (r + 1 + n) := nb_add (by omega) (by omega)
        have u3 : nb (h p) (r + 3) (l + (m - 2)) (r + 1 + n) = 0 := nb_zero fun t v1 v2 => by
          rcases bit_cases (P.H.le (r + 3) t) with v3 | v3
          · exact v3
          · have := f2 t (by omega) v2 v3; omega
        have u4 := nb_le P.H (r + 3) l (l + (m - 2))
        omega
      · have u4 := nb_le P.H (r + 3) l (r + 1 + n)
        omega
    omega
  have f4 : ∀ t, l ≤ t → t + 1 < l + m → lift c 3 (r + 2) t = j := fun t u1 u2 => by
    have u7 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := l) (b' := t) (by omega) u1
    have u8 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := t) (b' := l + m - 2) (by omega) (by omega)
    omega
  refine ⟨j, l, l1, by omega, l4, f4, fun t u1 u2 => ?_⟩
  -- there are at most `m - 1` neighbours
  have g1 := P.pole_le (v := r + 1) (by omega) ((D.one _ _ _ hp (by omega) (by omega)).2 hq) (by omega)
  refine Classical.byContradiction fun u3 => ?_
  have g2 : nb (h p) (r + 2) l (l + m) = l + m - l := nb_full fun s v1 v2 => by
    refine (res (by omega) (by omega)).2 ?_
    rcases Nat.lt_or_ge (s + 1) (l + m) with v3 | v3
    · rw [f4 s v1 v3, j3]
    · have v4 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := l) (b' := s) (by omega) (by omega)
      have v5 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := s) (b' := t) (by omega) (by omega)
      rw [show lift c 3 (r + 2) s = j by omega, j3]
  have g3 : nb (h p) (r + 1 + 1) (r + 1 + 3) (r + 1 + n) = nb (h p) (r + 2) (r + 4) l + (nb (h p) (r + 2) l (l + m) + nb (h p) (r + 2) (l + m) (r + 1 + n)) := by
    rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
  omega

/-- two blocks with the same number at similar lengths -/
theorem Block.next {P : Nat → Nat → Nat} {n k m v v' j l l' : Nat} (Q : Numb P n k m) (hm : 5 ≤ m) (hn : 2 * m + 1 ≤ n) (B : Block P n m v j l) (B' : Block P n m v' j l') (h : v < v')
    (h1 : l + v' + 4 ≤ l' + v + m) (h2 : l' + v + 4 ≤ l + v' + m) : v + l + 1 ≤ v' + l' ∧ v' + l' ≤ v + l + 2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := B
  obtain ⟨b1, b2, b3, b4, b5⟩ := B'
  have h3 : l' ≤ l := by
    refine Classical.byContradiction fun h3 => ?_
    rcases Nat.eq_or_lt_of_le b1 with h4 | h4
    · have c1 := a5 (l + m - 1) (by omega) (by omega)
      have c2 := b4 (l' + m - 2) (by omega) (by omega)
      have c3 := Q.le (a := v) (b := l + m - 1) (a' := v') (b' := l' + m - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · have c1 := a4 l (by omega) (by omega)
      have c2 := b3 (l' - 1) (by omega) (by omega)
      have c3 := Q.le (a := v) (b := l) (a' := v') (b' := l' - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  constructor
  · refine Classical.byContradiction fun h4 => ?_
    have c1 := a3 (l - 1) (by omega) (by omega)
    have c2 := b5 (l' + m - 1) (by omega) (by omega)
    have c3 := Q.near (a := v) (a' := v') (b := l - 1) (b' := l' + m - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · refine Classical.byContradiction fun h4 => ?_
    have c1 := a4 l (by omega) (by omega)
    have c2 := b4 (l' + m - 2) (by omega) (by omega)
    have c3 := Q.far (a := v) (a' := v') (b := l) (b' := l' + m - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
end KPageCrossing
