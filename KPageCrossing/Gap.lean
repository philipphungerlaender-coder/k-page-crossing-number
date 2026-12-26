import KPageCrossing.Cuts
/-! Gaps between the neighbours of a vertex. The case `m ≥ 4` is `Page.gap`. Here we treat the case `m = 3` and draw two conclusions for all `m ≥ 3`. -/
namespace KPageCrossing

/-- the only neighbour in an interval -/
theorem nb_unique {h : Nat → Nat → Nat} (hh : ∀ a b, h a b ≤ 1) {a p q : Nat} (h1 : nb h a p q = 1) : ∃ d, p ≤ d ∧ d < q ∧ h a d = 1 ∧ ∀ t, p ≤ t → t < q → t ≠ d → h a t = 0 := by
  have h0 : p ≤ q := by
    refine Classical.byContradiction fun h2 => ?_
    unfold nb at h1
    rw [show q - p = 0 by omega] at h1
    simp [cnt, sumN] at h1
  obtain ⟨d, d1, d2, d3, d4⟩ := first_one (h := h) (a := a) (q := q) (q - p) p (by omega) (by omega) (hh a)
  refine ⟨d, d1, d2, d3, fun t t1 t2 t3 => ?_⟩
  rcases Nat.lt_or_ge t d with h2 | h2
  · exact d4 t t1 h2
  · have e : nb h a p q = nb h a p d + (nb h a d (d + 1) + nb h a (d + 1) q) := by rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
    rw [nb_one, d3] at e
    exact of_nb_zero (h := h) (a := a) (p := d + 1) (q := q) (by omega) (by omega) t2

/-- The neighbours `b` and `c` of `a` have a gap between them, and `b` and `c` are not as close to `a` as possible. -/
structure Bad (h : Nat → Nat → Nat) (n a b c : Nat) : Prop where
  ab : a + 3 ≤ b
  bc : b + 2 ≤ c
  ca : c + 3 ≤ a + n
  hb : h a b = 1
  hc : h a c = 1
  gap : ∀ t, b < t → t < c → h a t = 0

namespace Page
variable {h : Nat → Nat → Nat} {n : Nat} (P : Page h n 3)
include P
/-- the vertices `b` and `c` are adjacent, and each of them has exactly one neighbour on the other side of `a` -/
theorem triangle {a b c : Nat} (B : Bad h n a b c) : h b c = 1 ∧ (∃ d, c < d ∧ d < a + n ∧ h b d = 1 ∧ ∀ t, c < t → t < a + n → t ≠ d → h b t = 0) ∧
    ∃ s, a < s ∧ s < b ∧ h c s = 1 ∧ ∀ t, a < t → t < b → t ≠ s → h c t = 0 := by
  have H := P.H
  obtain ⟨h1, h2, h3, hb, hc, h0⟩ := B
  have hc' : h c (a + n) = 1 := by rw [H.per', H.symm]; exact hc
  have p1 := P.ge_edge (a := a) (b := b) (p := c) (by omega) (Or.inl hb) (by omega) (by omega)
  have p2 := P.ge_edge (a := a) (b := b) (p := c + 1) (by omega) (Or.inl hb) (by omega) (by omega)
  have e1 : nb h a (b + 1) c = 0 := nb_zero fun t h4 h5 => h0 t (by omega) h5
  have e2 : nb h a (b + 1) (c + 1) = 1 := by rw [nb_add (r := c) (by omega) (by omega), e1, nb_one, hc]
  have e3 : nb h b c (a + n) = h b c + nb h b (c + 1) (a + n) := by rw [nb_add (r := c + 1) (by omega) (by omega), nb_one]
  have e4 := nb_le H b (c + 1) (a + n)
  have e5 := H.le b c
  have p3 := P.ge_edge (a := c) (b := a + n) (p := b + n + 1) (by omega) (Or.inl hc') (by omega) (by omega)
  have p4 := P.ge_edge (a := c) (b := a + n) (p := b + n) (by omega) (Or.inl hc') (by omega) (by omega)
  have f1 : nb h (a + n) (b + n + 1) (c + n) = 0 := by rw [nb_per H, show b + n + 1 = b + 1 + n by omega, nb_per' H]; exact e1
  have f2 : nb h (a + n) (b + n) (c + n) = 1 := by rw [nb_per H, nb_per' H, nb_add (r := b + 1) (by omega) (by omega), nb_one, e1, hb]
  have f3 : nb h c (a + n + 1) (b + n + 1) = nb h c (a + n + 1) (b + n) + h c b := by rw [nb_add (r := b + n) (by omega) (by omega), nb_one, H.per']
  have f4 := nb_le H c (a + n + 1) (b + n)
  have f5 : h c b = h b c := H.symm _ _
  have f6 : nb h c (a + n + 1) (b + n) = nb h c (a + 1) b := by rw [show a + n + 1 = a + 1 + n by omega, nb_per' H]
  have g1 : nb h b (c + 1) (a + n + 1) = nb h b (c + 1) (a + n) + 1 := by rw [nb_add (r := a + n) (by omega) (by omega), nb_one, H.per', H.symm b a, hb]
  have hbc : h b c = 1 := by
    refine Classical.byContradiction fun h4 => ?_
    have h5 : h b c = 0 := by omega
    have p5 := P.le_miss (a := b) (b := c) (p := a + n + 1) (by omega) h5 (by omega) (by omega)
    omega
  have p5 := P.le_edge (a := b) (b := c) (p := a + n + 1) (by omega) (Or.inl hbc) (by omega) (by omega)
  refine ⟨hbc, ?_, ?_⟩
  · obtain ⟨d, d1, d2, d3, d4⟩ := nb_unique H.le (a := b) (p := c + 1) (q := a + n) (by omega)
    exact ⟨d, by omega, d2, d3, fun t t1 t2 t3 => d4 t (by omega) t2 t3⟩
  · obtain ⟨s, s1, s2, s3, s4⟩ := nb_unique H.le (a := c) (p := a + 1) (q := b) (by omega)
    exact ⟨s, by omega, s2, s3, fun t t1 t2 t3 => s4 t (by omega) t2 t3⟩

section
variable {a b c d s : Nat} (B : Bad h n a b c) (d1 : c < d) (d2 : d + 2 ≤ a + n) (d3 : h b d = 1) (d4 : ∀ t, c < t → t < a + n → t ≠ d → h b t = 0)
  (s1 : a < s) (s2 : s < b) (s3 : h c s = 1) (s4 : ∀ t, a < t → t < b → t ≠ s → h c t = 0)
include B d1 d2 d3 d4 s1 s2 s3 s4
omit s1 s2 s3 s4 in
/-- If the vertices `d` and `a` are not consecutive, then there is another gap at `b`. -/
theorem second : Bad h n b d (a + n) :=
  ⟨by have := B.bc; omega, d2, by have := B.ab; omega, d3, by rw [P.H.per', P.H.symm]; exact B.hb, fun t t1 t2 => d4 t (by omega) t2 (by omega)⟩
/-- the neighbours of the five vertices -/
theorem five : d = c + 1 ∧ h a d = 1 ∧ h d s = 1 ∧ (∀ t, a < t → t < b → t ≠ s → h d t = 0) ∧ (∀ t, s < t → t < b → h a t = 0) ∧ (a + 2 ≤ s → h a s = 1) := by
  have H := P.H
  obtain ⟨hbc, -, -⟩ := P.triangle B
  obtain ⟨t1, ⟨t, t2, t3, t4, t5⟩, r, r1, r2, r3, r4⟩ := P.triangle (P.second B d1 d2 d3 d4)
  obtain ⟨h1, h2, h3, hb, hc, h0⟩ := B
  have had : h a d = 1 := by rw [H.symm, ← H.per']; exact t1
  rw [H.per] at r3
  have r5 : c = r := by
    refine Classical.byContradiction fun e => ?_
    have := r4 c (by omega) d1 e
    rw [H.per] at this; omega
  subst r5
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + n := ⟨t - n, by omega⟩
  rw [H.per'] at t4
  have t6 : ∀ x, a < x → x < b → x ≠ t' → h d x = 0 := fun x x1 x2 x3 => by rw [← H.per']; exact t5 _ (by omega) (by omega) (by omega)
  have hcb : h c b = 1 := by rw [H.symm]; exact hbc
  have hdb : h d b = 1 := by rw [H.symm]; exact d3
  have hda : h d a = 1 := by rw [H.symm]; exact had
  have hca : h c a = 1 := by rw [H.symm]; exact hc
  -- `d` has no neighbours between `b` and `c`
  have q1 := P.le_edge (a := d) (b := a + n) (p := c + n) (by omega) (Or.inl t1) (by omega) (by omega)
  have u1 : nb h d (a + n + 1) (c + n) = nb h d (a + 1) b + (h d b + nb h d (b + 1) c) := by
    rw [show a + n + 1 = a + 1 + n by omega, nb_per' H, ← nb_one (h := h) d b, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
  have u2 := nb_pos (h := h) (a := d) (p := a + 1) (q := b) (t := t') (by omega) (by omega) t4
  have u3 : nb h (a + n) (c + n) (d + n) = nb h a c d := by rw [nb_per H, nb_per' H]
  have u4 := nb_pos (h := h) (a := a) (p := c) (q := d) (Nat.le_refl c) d1 hc
  have u5 : nb h d (b + 1) c = 0 := by omega
  -- `c` and `d` are consecutive
  have q2 := P.ge_edge (a := d) (b := b + n) (p := c + n) (by omega) (Or.inl (by rw [H.per']; exact hdb)) (by omega) (by omega)
  have u6 : nb h d (b + n + 1) (c + n) = 0 := by rw [show b + n + 1 = b + 1 + n by omega, nb_per' H]; exact u5
  have u7 : nb h (b + n) (c + n) (d + n) = 1 := by
    rw [nb_per H, nb_per' H, nb_add (r := c + 1) (by omega) (by omega), nb_one, hbc, nb_zero fun x x1 x2 => d4 x (by omega) (by omega) (by omega)]
  have hd : d = c + 1 := by omega
  subst hd
  -- `t'` does not lie behind `s`
  have q3 := P.le_edge (a := c) (b := c + 1) (p := s + n + 1) (by omega) (Or.inr rfl) (by omega) (by omega)
  have v1 : nb h c (c + 1 + 1) (s + n + 1) = nb h c (c + 1 + 1) (a + n) + (h c (a + n) + (nb h c (a + n + 1) (s + n) + h c (s + n))) := by
    rw [← nb_one (h := h) c (a + n), ← nb_one (h := h) c (s + n), ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
  rw [H.per', H.per', hca, s3] at v1
  have v2 : nb h (c + 1) (s + n + 1) (c + n) = nb h (c + 1) (s + 1) b + (h (c + 1) b + nb h (c + 1) (b + 1) c) := by
    rw [show s + n + 1 = s + 1 + n by omega, nb_per' H, ← nb_one (h := h) (c + 1) b, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
  have v3 : t' ≤ s := by
    refine Classical.byContradiction fun e => ?_
    have := nb_pos (h := h) (a := c + 1) (p := s + 1) (q := b) (t := t') (by omega) (by omega) t4
    omega
  -- `a` has no neighbours between `t'` and `b`
  have q4 := P.le_edge (a := c + 1) (b := a + n) (p := t' + n + 1) (by omega) (Or.inl t1) (by omega) (by omega)
  have w1 := nb_pos (h := h) (a := c + 1) (p := a + n + 1) (q := t' + n + 1) (t := t' + n) (by omega) (by omega) (by rw [H.per']; exact t4)
  have w2 : nb h (a + n) (t' + n + 1) (c + 1 + n) = nb h a (t' + 1) b + (h a b + (nb h a (b + 1) c + h a c)) := by
    rw [nb_per H, show t' + n + 1 = t' + 1 + n by omega, nb_per' H, ← nb_one (h := h) a b, ← nb_one (h := h) a c, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
  have w3 : nb h a (t' + 1) b = 0 := by omega
  -- `a` has a neighbour between `s` and `b`
  have q5 := P.ge_edge (a := c) (b := a + n) (p := s + n) (by omega) (Or.inl (by rw [H.per']; exact hca)) (by omega) (by omega)
  have x1 : nb h c (a + n + 1) (s + n) = 0 := nb_zero fun x x1 x2 => by
    rw [show x = x - n + n by omega, H.per']; exact s4 _ (by omega) (by omega) (by omega)
  have x2 : nb h (a + n) (s + n) (c + n) = nb h a s b + (h a b + nb h a (b + 1) c) := by
    rw [nb_per H, nb_per' H, ← nb_one (h := h) a b, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
  have x3 : nb h a (b + 1) c = 0 := nb_zero fun x x1 x2 => h0 x (by omega) x2
  have x4 := nb_le H a s b
  have x5 : a + 2 ≤ s → 1 ≤ nb h a s b := fun e => by omega
  have x6 : s = t' := by
    refine Classical.byContradiction fun e => ?_
    have := x5 (by omega)
    have x7 : nb h a s b ≤ nb h a (t' + 1) b := by rw [nb_add (p := t' + 1) (r := s) (by omega) (by omega)]; omega
    omega
  subst x6
  refine ⟨rfl, had, t4, t6, fun x x1 x2 => of_nb_zero w3 (by omega) x2, fun e => ?_⟩
  have := x5 e
  rw [nb_add (r := s + 1) (by omega) (by omega), nb_one] at this
  have := H.le a s
  omega
/-- the first case is impossible -/
theorem no_five (h1 : a + 2 ≤ s) : False := by
  have H := P.H
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := P.five B d1 d2 d3 d4 s1 s2 s3 s4
  subst f1
  have f6 := f6 h1
  obtain ⟨h1', h2, h3, hb, hc, h0⟩ := B
  have hsc : h s c = 1 := by rw [H.symm]; exact s3
  have hsd : h s (c + 1) = 1 := by rw [H.symm]; exact f3
  have q1 := P.le_edge (a := a) (b := s) (p := b + 1) (by omega) (Or.inl f6) (by omega) (by omega)
  have u1 := nb_pos (h := h) (a := a) (p := s + 1) (q := b + 1) (t := b) (by omega) (by omega) hb
  have u2 : nb h s (b + 1) (a + n) = nb h s (b + 1) c + (h s c + (h s (c + 1) + nb h s (c + 2) (a + n))) := by
    rw [← nb_one (h := h) s c, ← nb_one (h := h) s (c + 1), ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
  have q2 := P.ge_edge (a := s) (b := c + 1) (p := a + n) (by omega) (Or.inl hsd) (by omega) (by omega)
  have u3 : nb h (c + 1) (a + n) (s + n) = 1 := by
    rw [nb_per' H, nb_add (r := a + 1) (by omega) (by omega), nb_one, H.symm, f2, nb_zero fun x x1 x2 => f4 x (by omega) (by omega) (by omega)]
  rw [show c + 1 + 1 = c + 2 from rfl] at q2
  omega
end

/-- the vertices `d` and `a` are consecutive -/
theorem no_first {a b c d : Nat} (B : Bad h n a b c) (d1 : c < d) (d2 : d + 2 ≤ a + n) (d3 : h b d = 1) (d4 : ∀ t, c < t → t < a + n → t ≠ d → h b t = 0) : False := by
  have H := P.H
  obtain ⟨-, -, s, s1, s2, s3, s4⟩ := P.triangle B
  rcases Nat.lt_or_ge s (a + 2) with h1 | h1
  · -- look at the gap between `d` and `a`
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := P.five B d1 d2 d3 d4 s1 s2 s3 s4
    have B' := P.second B d1 d2 d3 d4
    have i1 := B.ab
    have i2 := B.bc
    have i3 := B.ca
    refine P.no_five B' (d := s + n) (s := c) (by omega) (by omega) (by rw [H.per']; exact f3) (fun t t1 t2 t3 => ?_) (by omega) (by omega) (by rw [H.per]; exact B.hc) (fun t t1 t2 t3 => ?_) (by omega)
    · rw [show t = t - n + n by omega, H.per']; exact f4 _ (by omega) (by omega) (by omega)
    · rw [H.per]; exact B.gap t t1 (by omega)
  · exact P.no_five B d1 d2 d3 d4 s1 s2 s3 s4 h1
/-- For `m = 3` there are no gaps of this kind. -/
theorem no_bad {a b c : Nat} (B : Bad h n a b c) : False := by
  have H := P.H
  obtain ⟨hbc, ⟨d, d1, d2, d3, d4⟩, s, s1, s2, s3, s4⟩ := P.triangle B
  have B0 := B
  obtain ⟨h1, h2, h3, hb, hc, h0⟩ := B
  rcases Nat.lt_or_ge (a + n) (d + 2) with e1 | e1
  · rcases Nat.lt_or_ge s (a + 2) with e2 | e2
    · -- both neighbours are next to `a`
      obtain rfl : s = a + 1 := by omega
      have hda : d + 1 = a + n := by omega
      have hdb : h d (b + n) = 1 := by rw [H.per', H.symm]; exact d3
      -- the vertex `d` before `a`
      have p1 := P.ge_edge (a := d) (b := b + n) (p := c + n + 1) (by omega) (Or.inl hdb) (by omega) (by omega)
      have x1 : nb h (b + n) (c + n + 1) (d + n) = 0 := by
        rw [nb_per H, show c + n + 1 = c + 1 + n by omega, nb_per' H]
        exact nb_zero fun t t1 t2 => d4 t (by omega) (by omega) (by omega)
      have x2 : nb h d (b + n + 1) (c + n + 1) = nb h d (b + 1) c + h d c := by
        rw [show b + n + 1 = b + 1 + n by omega, show c + n + 1 = c + 1 + n by omega, nb_per' H, nb_add (r := c) (by omega) (by omega), nb_one]
      have p2 := P.le_edge (a := d) (b := a + n) (p := c + n) (by omega) (Or.inr hda.symm) (by omega) (by omega)
      have x3 : nb h d (a + n + 1) (c + n) = nb h d (a + 1) b + (h d b + nb h d (b + 1) c) := by
        rw [show a + n + 1 = a + 1 + n by omega, nb_per' H, ← nb_one (h := h) d b, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have x4 := nb_pos (h := h) (a := a + n) (p := c + n) (q := d + n) (t := c + n) (Nat.le_refl _) (by omega) (by rw [H.per, H.per']; exact hc)
      have x5 : h d b = 1 := by rw [H.symm]; exact d3
      have x6 := H.le d c
      have x7 : h d c = 1 := by omega
      have x8 : nb h d (b + 1) c = 1 := by omega
      -- the vertex `a + 1`
      have p3 := P.ge_edge (a := c) (b := a + 1 + n) (p := b + n) (by omega) (Or.inl (by rw [H.per']; exact s3)) (by omega) (by omega)
      have y1 : nb h c (a + 1 + n + 1) (b + n) = 0 := by
        rw [show a + 1 + n + 1 = a + 2 + n by omega, nb_per' H]
        exact nb_zero fun t t1 t2 => s4 t (by omega) (by omega) (by omega)
      have y2 : nb h (a + 1 + n) (b + n) (c + n) = h (a + 1) b + nb h (a + 1) (b + 1) c := by rw [nb_per H, nb_per' H, nb_add (r := b + 1) (by omega) (by omega), nb_one]
      have p4 := P.le_edge (a := a) (b := a + 1) (p := b + 1) (by omega) (Or.inr rfl) (by omega) (by omega)
      have y3 := nb_pos (h := h) (a := a) (p := a + 1 + 1) (q := b + 1) (t := b) (by omega) (by omega) hb
      have y4 : nb h (a + 1) (b + 1) (a + n) = nb h (a + 1) (b + 1) c + (h (a + 1) c + nb h (a + 1) (c + 1) (a + n)) := by
        rw [← nb_one (h := h) (a + 1) c, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have y5 : h (a + 1) c = 1 := by rw [H.symm]; exact s3
      have y6 := H.le (a + 1) b
      have y7 : 1 ≤ nb h (a + 1) (b + 1) c := by omega
      -- `d` and `a + 1` are adjacent
      have p5 := P.le d (a + 1 + n) (b + n + 1) (by omega) (by omega) (by omega)
      have z1 := nb_pos (h := h) (a := d) (p := a + 1 + n + 1) (q := b + n + 1) (t := b + n) (by omega) (by omega) hdb
      have z2 : nb h (a + 1 + n) (b + n + 1) (d + n) = nb h (a + 1) (b + 1) c + (h (a + 1) c + nb h (a + 1) (c + 1) d) := by
        rw [nb_per H, show b + n + 1 = b + 1 + n by omega, nb_per' H, ← nb_one (h := h) (a + 1) c, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have z3 : h d (a + 1) = 1 := by
        refine Classical.byContradiction fun e => ?_
        have e' : h d (a + 1 + n) = 0 := by have := H.le d (a + 1); rw [H.per']; omega
        rw [e', Nat.sub_zero, Nat.one_mul] at p5
        omega
      -- now `d` has too many neighbours
      have p6 := P.le_edge (a := c) (b := d) (p := a + n + 1) (by omega) (Or.inl (by rw [H.symm]; exact x7)) (by omega) (by omega)
      have w1 : nb h c (d + 1) (a + n + 1) = 1 := by rw [hda, nb_one, H.per', H.symm]; exact hc
      have w2 : nb h d (a + n + 1) (c + n) = h d (a + 1) + (nb h d (a + 2) b + (h d b + nb h d (b + 1) c)) := by
        rw [show a + n + 1 = a + 1 + n by omega, nb_per' H, ← nb_one (h := h) d (a + 1), ← nb_one (h := h) d b, ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      omega
    · -- the gap between `a` and `s` at `c`
      have B' : Bad h n c (a + n) (s + n) := ⟨by omega, by omega, by omega, by rw [H.per', H.symm]; exact hc, by rw [H.per']; exact s3, fun t t1 t2 => by
        rw [show t = t - n + n by omega, H.per']; exact s4 _ (by omega) (by omega) (by omega)⟩
      obtain ⟨-, ⟨r, r1, r2, r3, r4⟩, -⟩ := P.triangle B'
      have r5 : b + n = r := by
        refine Classical.byContradiction fun e => ?_
        have := r4 (b + n) (by omega) (by omega) e
        rw [H.per, H.per'] at this; omega
      exact P.no_first B' r1 (by omega) r3 r4
  · exact P.no_first B0 d1 (by omega) d3 d4
end Page

namespace Page
variable {h : Nat → Nat → Nat} {n m : Nat} (P : Page h n m)
include P
/-- If the neighbours of `a` have a gap between `b` and `c`, then the other vertices are close to `a`, or `b` or `c` is as close to `a` as possible. -/
theorem far (hm : 3 ≤ m) {a b c : Nat} (h1 : a < b) (h2 : b + 2 ≤ c) (h3 : c < a + n) (hb : h a b = 1) (hc : h a c = 1) (h0 : ∀ t, b < t → t < c → h a t = 0) :
    (b - a - 1) + (a + n - c - 1) + 1 ≤ m ∨ b = a + 2 ∨ c + 2 = a + n := by
  rcases Nat.eq_or_lt_of_le hm with h4 | h4
  · subst h4
    refine Classical.byContradiction fun h5 => ?_
    have hb2 : b ≠ a + 1 := by rintro rfl; have := P.H.next a; omega
    have hc2 : c + 1 ≠ a + n := fun e => by have := P.H.prev e; omega
    exact P.no_bad ⟨by omega, h2, by omega, hb, hc, h0⟩
  · exact P.gap h4 h1 h2 h3 hb hc h0

/-- An edge with at least two vertices on both sides has a neighbour on the same page: if `u + 1` and `w` are joined by an edge, then `w` is joined to `u`, or `u + 1` is joined to `w + 1`. -/
theorem next_edge (hm : 3 ≤ m) {u w : Nat} (h1 : u + 4 ≤ w) (h2 : w + 2 ≤ u + n) (hw : h (u + 1) w = 1) : h u w = 1 ∨ h (u + 1) (w + 1) = 1 := by
  have H := P.H
  refine Classical.byContradiction fun h0 => ?_
  have h3 : h u w = 0 := by have := H.le u w; omega
  have h4 : h (u + 1) (w + 1) = 0 := by have := H.le (u + 1) (w + 1); omega
  have p1 := P.ge_edge (a := u + 1) (b := w) (p := u + n) (by omega) (Or.inl hw) (by omega) (by omega)
  have e1 : nb h w (u + n) (u + 1 + n) = 0 := by
    rw [show u + 1 + n = u + n + 1 by omega, nb_one, H.per', H.symm]; exact h3
  have e2 := nb_lt H (a := u + 1) (p := w + 1) (q := u + n) (Nat.le_refl _) (by omega) h4
  have e3 : m ≤ nb h (u + 1) (w + 1) (u + n) + 1 := by omega
  obtain ⟨c, c1, c2, c3, c4⟩ := first_one (h := h) (a := u + 1) (q := u + n) (u + n - (w + 1)) (w + 1) (by omega) (by omega) (H.le _)
  have c5 : c ≠ w + 1 := by rintro rfl; omega
  have g := P.far hm (a := u + 1) (b := w) (c := c) (by omega) (by omega) (by omega) hw c3 fun t h5 h6 => c4 t (by omega) h6
  have e4 : nb h (u + 1) (w + 1) c = 0 := nb_zero c4
  have e5 := nb_le H (u + 1) c (u + n)
  rw [nb_add c1 (Nat.le_of_lt c2)] at e3
  omega
/-- If `v` is joined to `x` and `y`, and at least `m` vertices lie before `x` and behind `y`, then `v` is also joined to all vertices between `x` and `y`. -/
theorem interval (hm : 3 ≤ m) {v x y : Nat} (h1 : v + 3 ≤ x) (h2 : y + 3 ≤ v + n) (hx : h v x = 1) (hy : h v y = 1) (h3 : m ≤ (x - v - 1) + (v + n - y - 1)) {t : Nat} (h4 : x ≤ t) (h5 : t ≤ y) : h v t = 1 := by
  have H := P.H
  refine Classical.byContradiction fun h6 => ?_
  have h7 : h v t = 0 := by have := H.le v t; omega
  have h8 : x ≠ t := by rintro rfl; exact h6 hx
  have h9 : t ≠ y := by rintro rfl; exact h6 hy
  obtain ⟨b, b1, b2, b3, b4⟩ := last_one (h := h) (a := v) (p := x) (t - x) t (by omega) (by have := nb_pos (Nat.le_refl x) (show x < t by omega) hx; omega) (H.le _)
  obtain ⟨d, d1, d2, d3, d4⟩ := first_one (h := h) (a := v) (q := y + 1) (y + 1 - (t + 1)) (t + 1) (by omega) (by have := nb_pos (h := h) (a := v) (p := t + 1) (q := y + 1) (t := y) (by omega) (by omega) hy; omega) (H.le _)
  have g := P.far hm (a := v) (b := b) (c := d) (by omega) (by omega) (by omega) b3 d3 fun s s1 s2 => by
    rcases (by omega : s < t ∨ s = t ∨ t < s) with h10 | h10 | h10
    · exact b4 s s1 h10
    · rw [h10]; exact h7
    · exact d4 s h10 s2
  omega
end Page
end KPageCrossing
