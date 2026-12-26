import KPageCrossing.Once
import KPageCrossing.Flip
/-! The diagonals that cut off only one vertex. In an optimal drawing they are sorted like the long diagonals, or they can be moved to such a page without changing the number of crossings. -/
namespace KPageCrossing

theorem exists_res {k : Nat} (i : Nat) {r : Nat} (hr : r < k) : ∃ j, i ≤ j ∧ j < i + k ∧ j % k = r := by
  have h1 := Nat.mod_lt i (show 0 < k by omega)
  have h2 := Nat.div_add_mod i k
  rcases Nat.lt_or_ge r (i % k) with h3 | h3
  · refine ⟨k * (i / k) + k + r, by omega, by omega, ?_⟩
    rw [Nat.add_assoc, Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  · exact ⟨k * (i / k) + r, by omega, by omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
/-- numbers with the same residue that are close to each other -/
theorem eq_of_res {k i j : Nat} (h : i % k = j % k) (h1 : i < j + k) (h2 : j < i + k) : i = j := by
  have key : ∀ {i j : Nat}, i % k = j % k → j ≤ i → i < j + k → i = j := by
    intro i j h h3 h4
    have h5 := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [Nat.mod_eq_of_lt (by omega)] at h5
    omega
  rcases Nat.le_total i j with h3 | h3
  · exact (key h.symm h3 h2).symm
  · exact key h h3 h1

section
variable {h : Nat → Nat → Nat}
theorem nb_mono {h' : Nat → Nat → Nat} {a a' p q : Nat} (H : ∀ t, p ≤ t → t < q → h a t ≤ h' a' t) : nb h a p q ≤ nb h' a' p q := by
  unfold nb cnt
  exact sumN_le fun t ht => H (p + t) (by omega) (by omega)
end

namespace Colouring
variable {c : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2))
include D hm hn
theorem level_le {a b : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) : lift c 3 (a + 1) (b + 1) ≤ lift c 3 a b + 1 := by
  have h3 := (D.isLocal hm (by omega)).lift_level h1 h2
  have h4 := chg_le (c a b) (c (a + 1) (b + 1))
  omega
theorem level_ge {a b : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) : lift c 3 a b ≤ lift c 3 (a + 1) (b + 1) := by
  have h3 := (D.isLocal hm (by omega)).lift_level h1 h2
  omega

variable (hk : 2 ≤ k)
include hk

/-- Let the diagonal `r + 1, r + 3` lie on another page than the next longer diagonals. Then `r + 2` has at least `m - 1` neighbours on this page. -/
theorem stray_ge {r : Nat} (hr : 1 ≤ r) (h1 : c (r + 1) (r + 3) ≠ c r (r + 3)) (h2 : c (r + 1) (r + 3) ≠ c (r + 1) (r + 4)) :
    m ≤ nb (h (c (r + 1) (r + 3))) (r + 2) (r + 4) (r + 1 + n) + 1 := by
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
  have e3 : nb (h p) (r + 3) l (r + 1 + n) ≤ nb (h p) (r + 2) l (r + 1 + n) := nb_mono fun t u1 u2 => by
    rcases bit_cases (P.H.le (r + 3) t) with u3 | u3
    · omega
    · rw [u3]
      have u4 : t ≠ r + n := by rintro rfl; omega
      suffices h p (r + 2) t = 1 by omega
      refine (res (by omega) (by omega)).2 ?_
      have u5 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := l) (b' := t) (by omega) u1
      rcases Nat.eq_or_lt_of_le (show r + 5 ≤ t by omega) with u6 | u6
      · have : t = l := by omega
        rw [this, l3, j3]
      · have u7 := (res (a := r + 3) (b := t) (by omega) (by omega)).1 u3
        have u8 := Q.mono_up (a := r + 2) (a' := r + 3) (b := t) (by omega) (by omega) (by omega)
        have u9 := Local.mono_right (c := c) (e := 3) (a := r + 3) (b := t) (b' := r + n) (by omega) (by omega)
        have := eq_of_res (u7.trans j3.symm) (by omega) (by omega)
        rw [show lift c 3 (r + 2) t = j by omega, j3]
  have e4 : nb (h p) (r + 2) (r + 4) (r + 1 + n) = nb (h p) (r + 2) (r + 4) l + nb (h p) (r + 2) l (r + 1 + n) := nb_add (by omega) (by omega)
  omega
/-- Let the diagonal `r + 1, r + 3` lie on another page than the next longer diagonals, and let these two lie on the same page. Then `r + 2` has at most `m - 1` neighbours on this page. -/
theorem inner_le {r : Nat} (hr : 1 ≤ r) (h1 : c (r + 1) (r + 3) ≠ c r (r + 3)) (h2 : c (r + 1) (r + 4) = c r (r + 3)) :
    nb (h (c r (r + 3))) (r + 2) (r + 4) (r + 1 + n) + 1 ≤ m := by
  have Q := D.isLocal hm (by omega)
  have hK := D.strips_eq hm hn hk
  have hp := D.lt r (r + 3)
  generalize hq : c r (r + 3) = p at *
  have P := D.page p hp
  have res : ∀ {a b : Nat}, a + 3 ≤ b → b + 3 ≤ a + n → (h p a b = 1 ↔ lift c 3 a b % k = lift c 3 r (r + 3) % k) := fun {a b} u1 u2 => by
    rw [D.one p a b hp (by omega) (by omega), ← D.same_page hm hn hk u1 u2 (by omega) (by omega), hq]
  have s1 : lift c 3 (r + 1) (r + 4) ≤ lift c 3 r (r + 3) + 1 := D.level_le hm hn (by omega) (by omega)
  have s2 : lift c 3 r (r + 3) ≤ lift c 3 (r + 1) (r + 4) := D.level_ge hm hn (by omega) (by omega)
  have s3 : lift c 3 (r + 2) (r + 5) ≤ lift c 3 (r + 1) (r + 4) + 1 := D.level_le hm hn (by omega) (by omega)
  have s5 : lift c 3 (r - 1 + 1) (r + 3) ≤ lift c 3 (r - 1) (r + 2) + 1 := D.level_le hm hn (by omega) (by omega)
  have s6 : lift c 3 (r - 1) (r + 2) ≤ lift c 3 (r - 1 + 1) (r + 3) := D.level_ge hm hn (by omega) (by omega)
  have s7 := Q.lift_flip (a := r - 1) (b := r + 2) (by omega) (by omega)
  have s8 := Q.lift_flip (a := r) (b := r + 3) (by omega) (by omega)
  rw [show r - 1 + 1 = r by omega] at s5 s6
  rw [show r - 1 + n = r + n - 1 by omega, hK] at s7
  rw [hK] at s8
  have s9 : lift c 3 (r + 1) (r + 4) = lift c 3 r (r + 3) := eq_of_res ((D.same_page hm hn hk (by omega) (by omega) (by omega) (by omega)).1 (h2.trans hq.symm)) (by omega) (by omega)
  obtain ⟨l, l1, l2, l3, l4⟩ := Local.first_right (c := c) (e := 3) (a := r + 2) (b := r + 5) (b' := r + n - 1) (i := lift c 3 r (r + 3) + 1) (Nat.le_refl _) (by omega) (by omega) (by omega)
  have c1 := P.le_miss (a := r + 1) (b := r + 3) (p := l) (by omega) (D.zero hp (by omega) (by omega) h1) (by omega) (by omega)
  -- the neighbours of `r + 1`
  have e1 : nb (h p) (r + 1) (r + 3 + 1) l = l - (r + 3 + 1) := nb_full fun t u1 u2 => by
    refine (res (by omega) (by omega)).2 ?_
    have u5 := Local.mono_right (c := c) (e := 3) (a := r + 1) (b := r + 4) (b' := t) (by omega) u1
    rcases Nat.eq_or_lt_of_le u1 with u7 | u7
    · rw [← u7]; exact congrArg (· % k) s9
    · have u8 := Q.mono_up (a := r + 1) (a' := r + 2) (b := t) (by omega) (by omega) (by omega)
      have u9 := l4 t (by omega) u2
      rw [show lift c 3 (r + 1) t = lift c 3 r (r + 3) by omega]
  -- the neighbours of `r + 3`
  have last : h p (r + 3) (r + n) = 1 := by
    refine (D.one p _ _ hp (by omega) (by omega)).2 ?_
    rw [Q.C.flip]; exact hq
  have e2 := nb_pos (h := h p) (a := r + 3) (p := l) (q := r + 1 + n) (t := r + n) (by omega) (by omega) last
  have e3 : nb (h p) (r + 2) l (r + 1 + n) ≤ nb (h p) (r + 3) l (r + 1 + n) := nb_mono fun t u1 u2 => by
    rcases bit_cases (P.H.le (r + 2) t) with u3 | u3
    · omega
    · rw [u3]
      rcases Nat.eq_or_lt_of_le (show t ≤ r + n by omega) with u4 | u4
      · rw [u4]; omega
      · suffices h p (r + 3) t = 1 by omega
        have u5 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := l) (b' := t) (by omega) u1
        have u6 := Local.mono_right (c := c) (e := 3) (a := r + 2) (b := t) (b' := r + n - 1) (by omega) (by omega)
        have u7 := (res (a := r + 2) (b := t) (by omega) (by omega)).1 u3
        have u10 : lift c 3 (r + 2) t = lift c 3 r (r + 3) + k := by
          refine eq_of_res (by rw [Nat.add_mod_right]; exact u7) (by omega) ?_
          rcases Nat.lt_or_ge (lift c 3 r (r + 3) + k) (lift c 3 (r + 2) t + k) with u8 | u8
          · exact u8
          · omega
        have u11 : t ≠ r + 5 := by rintro rfl; omega
        refine (res (by omega) (by omega)).2 ?_
        have u8 := Q.mono_up (a := r + 2) (a' := r + 3) (b := t) (by omega) (by omega) (by omega)
        have u9 := Local.mono_right (c := c) (e := 3) (a := r + 3) (b := t) (b' := r + n) (by omega) (by omega)
        rw [show lift c 3 (r + 3) t = lift c 3 r (r + 3) + k by omega, Nat.add_mod_right]
  have e4 : nb (h p) (r + 2) (r + 4) (r + 1 + n) = nb (h p) (r + 2) (r + 4) l + nb (h p) (r + 2) l (r + 1 + n) := nb_add (by omega) (by omega)
  have e5 := nb_le P.H (r + 2) (r + 4) l
  omega
omit hk in
/-- Let the diagonal `r + 1, r + 3` lie on another page than the next longer diagonals, and let these two lie on different pages. Then `r + 2` has at most `m - 1` neighbours on one of these two pages. -/
theorem border_le {r : Nat} (h1 : c (r + 1) (r + 3) ≠ c r (r + 3)) (h2 : c (r + 1) (r + 3) ≠ c (r + 1) (r + 4)) (h3 : c (r + 1) (r + 4) ≠ c r (r + 3)) :
    nb (h (c r (r + 3))) (r + 2) (r + 4) (r + 1 + n) + 1 ≤ m ∨ nb (h (c (r + 1) (r + 4))) (r + 2) (r + 4) (r + 1 + n) + 1 ≤ m := by
  have Q := D.isLocal hm (by omega)
  refine Classical.byContradiction fun h0 => ?_
  have hp := D.lt r (r + 3)
  have hq := D.lt (r + 1) (r + 4)
  have hr := Q.down (a := r) (b := r + 3) (by omega) (by omega)
  have hr' : c r (r + 4) = c r (r + 3) ∨ c r (r + 4) = c (r + 1) (r + 4) := hr
  generalize hc : c r (r + 3) = p at *
  generalize hd : c (r + 1) (r + 4) = q at *
  have P := D.page p hp
  have P' := D.page q hq
  have two : ∀ {f : Nat → Nat → Nat} {a x y : Nat}, y = x + 2 → nb f a x y = f a x + f a (x + 1) := fun {f a x y} e => by
    rw [e, nb_add (r := x + 1) (by omega) (by omega), nb_one, nb_one (a := a) (x + 1)]
  -- the page `p`: the vertices `r + 2` and `r + 3`
  have a1 : h p (r + 3) (r + n) = 1 := (D.one p _ _ hp (by omega) (by omega)).2 ((Q.C.flip _ _).trans hc)
  have a2 : h p (r + 3) (r + n + 1) = 0 := D.zero hp (by omega) (by omega) (by rw [show r + n + 1 = r + 1 + n by omega, Q.C.flip]; exact h1)
  have a3 := P.le_edge (a := r + 2) (b := r + 3) (p := r + n) (by omega) (Or.inr rfl) (by omega) (by omega)
  have a4 : nb (h p) (r + 3) (r + n) (r + 2 + n) = 1 := by rw [two (by omega), a1, a2]
  have a5 : nb (h p) (r + 2) (r + 4) (r + 1 + n) = nb (h p) (r + 2) (r + 4) (r + n) + h p (r + 2) (r + n) := by rw [show r + 1 + n = r + n + 1 by omega, nb_add (r := r + n) (by omega) (by omega), nb_one]
  have a6 := P.H.le (r + 2) (r + n)
  rw [show r + 3 + 1 = r + 4 from rfl, a4] at a3
  have a7 : h p (r + 2) (r + n) = 1 := by omega
  -- the page `q`: the vertices `r + 1` and `r + 2`
  have b1 : h q (r + 1) (r + 4) = 1 := (D.one q _ _ hq (by omega) (by omega)).2 hd
  have b2 : h q (r + 1) (r + 3) = 0 := D.zero hq (by omega) (by omega) h2
  have b3 := P'.le_edge (a := r + 1) (b := r + 2) (p := r + 5) (by omega) (Or.inr rfl) (by omega) (by omega)
  have b4 : nb (h q) (r + 1) (r + 3) (r + 5) = 1 := by rw [two rfl, b2, b1]
  have b5 : nb (h q) (r + 2) (r + 4) (r + 1 + n) = h q (r + 2) (r + 4) + nb (h q) (r + 2) (r + 5) (r + 1 + n) := by rw [nb_add (r := r + 5) (by omega) (by omega), nb_one]
  have b6 := P'.H.le (r + 2) (r + 4)
  rw [show r + 2 + 1 = r + 3 from rfl, b4] at b3
  have b7 : h q (r + 2) (r + 4) = 1 := by omega
  -- the diagonal `r, r + 4` does not lie on `p`
  have c1 : h p (r + 2) (r + 4) = 0 := D.zero hp (by omega) (by omega) (by rw [(D.one q _ _ hq (by omega) (by omega)).1 b7]; exact h3)
  have c2 : h p r (r + 2) = 1 := by rw [P.H.symm, ← P.H.per']; exact a7
  have c3 := P.le_edge (a := r) (b := r + 2) (p := r + 5) (by omega) (Or.inl c2) (by omega) (by omega)
  have c4 : nb (h p) r (r + 3) (r + 5) = 1 + h p r (r + 4) := by rw [two rfl, (D.one p _ _ hp (by omega) (by omega)).2 hc]
  have c5 : nb (h p) (r + 2) (r + 4) (r + n) = h p (r + 2) (r + 4) + nb (h p) (r + 2) (r + 5) (r + n) := by rw [nb_add (r := r + 5) (by omega) (by omega), nb_one]
  rw [show r + 2 + 1 = r + 3 from rfl, c4] at c3
  have c6 : c r (r + 4) ≠ p := fun e => by have := (D.one p _ _ hp (by omega) (by omega)).2 e; omega
  -- the diagonal `r, r + 4` does not lie on `q`
  have d1 : h q (r + 2) (r + n) = 0 := D.zero hq (by omega) (by omega) (by rw [(D.one p _ _ hp (by omega) (by omega)).1 a7]; exact fun e => h3 e.symm)
  have d3 := P'.le_edge (a := r + 2) (b := r + 4) (p := r + n) (by omega) (Or.inl b7) (by omega) (by omega)
  have d4 : nb (h q) (r + 4) (r + n) (r + 2 + n) = h q (r + 4) (r + n) + 1 := by rw [two (by omega), show r + n + 1 = r + 1 + n by omega, P'.H.per' (r + 4) (r + 1), P'.H.symm (r + 4) (r + 1), b1]
  have d5 : nb (h q) (r + 2) (r + 5) (r + 1 + n) = nb (h q) (r + 2) (r + 5) (r + n) + h q (r + 2) (r + n) := by rw [show r + 1 + n = r + n + 1 by omega, nb_add (r := r + n) (by omega) (by omega), nb_one]
  rw [show r + 4 + 1 = r + 5 from rfl, d4] at d3
  have d6 : c r (r + 4) ≠ q := fun e => by have := (D.one q _ _ hq (by omega) (by omega)).2 ((Q.C.flip r (r + 4)).trans e); omega
  rcases hr' with e | e
  · exact c6 e
  · exact d6 e
end Colouring
end KPageCrossing
