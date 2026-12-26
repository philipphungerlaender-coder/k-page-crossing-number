import KPageCrossing.Width
/-! A sorted drawing in which the numbers of crossing diagonals satisfy the condition of `Width` has the least possible number of crossings. -/
namespace KPageCrossing

theorem last_true {Q : Nat → Prop} {p : Nat} : ∀ (l q : Nat), p + l = q → (∃ t, p ≤ t ∧ t < q ∧ Q t) → ∃ t, p ≤ t ∧ t < q ∧ Q t ∧ ∀ s, t < s → s < q → ¬ Q s
  | 0, q, h, ⟨t, h1, h2, _⟩ => by omega
  | l + 1, q, h, ⟨t, h1, h2, h3⟩ => by
    rcases Classical.em (Q (q - 1)) with h4 | h4
    · exact ⟨q - 1, by omega, by omega, h4, fun s h5 h6 => by omega⟩
    · have h5 : t ≠ q - 1 := by rintro rfl; exact h4 h3
      obtain ⟨u, u1, u2, u3, u4⟩ := last_true l (q - 1) (by omega) ⟨t, h1, by omega, h3⟩
      refine ⟨u, u1, by omega, u3, fun s h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le (show s ≤ q - 1 by omega) with h8 | h8
      · rw [h8]; exact h4
      · exact u4 s h6 h8
theorem first_true {Q : Nat → Prop} {q : Nat} : ∀ (l p : Nat), p + l = q → (∃ t, p ≤ t ∧ t < q ∧ Q t) → ∃ t, p ≤ t ∧ t < q ∧ Q t ∧ ∀ s, p ≤ s → s < t → ¬ Q s
  | 0, p, h, ⟨t, h1, h2, _⟩ => by omega
  | l + 1, p, h, ⟨t, h1, h2, h3⟩ => by
    rcases Classical.em (Q p) with h4 | h4
    · exact ⟨p, Nat.le_refl _, by omega, h4, fun s h5 h6 => by omega⟩
    · have h5 : t ≠ p := by rintro rfl; exact h4 h3
      obtain ⟨u, u1, u2, u3, u4⟩ := first_true l (p + 1) (by omega) ⟨t, by omega, h2, h3⟩
      refine ⟨u, by omega, u2, u3, fun s h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le h6 with h8 | h8
      · rw [← h8]; exact h4
      · exact u4 s h8 h7

section
variable {c P h : Nat → Nat → Nat} {n k m r : Nat} (S : Sorted c P n k) (W : Width P n m) (H : Cyc h n) (hn : 5 ≤ n) (hr : r < k)
  (on : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → (h a b = 1 ↔ P a b % k = r))
include S W H hn hr on

/-- the first inequality for a page -/
theorem Sorted.page_le {a b p : Nat} (h1 : a < b) (h2 : b < p) (h3 : p ≤ a + n) :
    nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) ≤ m := by
  by_cases hx : nb h a (b + 1) p = 0
  · exact Or.inl hx
  by_cases hy : nb h b p (a + n) = 0
  · exact Or.inr (Or.inl hy)
  refine Or.inr (Or.inr ?_)
  obtain ⟨t, t1, t2, t3, t4⟩ := first_one (p - (b + 1)) (b + 1) (by omega) hx (H.le _)
  obtain ⟨s, s1, s2, s3, s4⟩ := last_one (a + n - p) (a + n) (by omega) hy (H.le _)
  have rt := (on a t (by omega) (by omega)).1 t3
  have rs := (on b s (by omega) (by omega)).1 s3
  have g1 := S.le hn (a := a) (b := t) (a' := b) (b' := s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g2 := S.le hn (a := b) (b := s) (a' := t) (b' := a + n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [S.flip a t (by omega) (by omega)] at g2
  rcases Nat.lt_or_ge (P b s) (P a t + k) with h4 | h4
  · -- one number
    have h5 := eq_of_res (rt.trans rs.symm) (by omega) h4
    have w := (W a b t s h1 (by omega) (by omega) (by omega)).2
    have x1 : nb h a (b + 1) p = nb h a (b + 1) t + nb h a t p := nb_add (by omega) (by omega)
    have x2 : nb h a (b + 1) t = 0 := nb_zero t4
    have x3 := nb_le H a t p
    have y1 : nb h b p (a + n) = nb h b p (s + 1) + nb h b (s + 1) (a + n) := nb_add (by omega) (by omega)
    have y2 : nb h b (s + 1) (a + n) = 0 := nb_zero fun u u1 u2 => s4 u (by omega) u2
    have y3 := nb_le H b p (s + 1)
    have z1 : (1 - h a b) * (b - a - 1) ≤ 1 * (b - a - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · -- two numbers
    have h5 : P b s = P a t + k := by omega
    have z1 : (1 - h a b) * (b - a - 1) = 0 := by
      rcases Nat.eq_or_lt_of_le h1 with h6 | h6
      · rw [show b - a - 1 = 0 by omega, Nat.mul_zero]
      · have g3 := S.le hn (a := a) (b := b) (a' := a) (b' := t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have g4 := S.le hn (a := b) (b := s) (a' := b) (b' := a + n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [S.flip a b (by omega) (by omega)] at g4
        rw [(on a b (by omega) (by omega)).2 (by rw [show P a b = P a t by omega]; exact rt), Nat.sub_self, Nat.zero_mul]
    obtain ⟨e, e1, e2, e3, e4⟩ := last_true (Q := fun u => P a u ≤ P a t) (s - t) s (by omega) ⟨t, Nat.le_refl _, by omega, Nat.le_refl _⟩
    obtain ⟨w, w1, w2, w3, w4⟩ := first_true (Q := fun u => P a t + k ≤ P b u) (q := s + 1) (s + 1 - (e + 1)) (e + 1) (by omega) ⟨s, by omega, by omega, by omega⟩
    have a1 := S.le hn (a := a) (b := t) (a' := a) (b' := e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have a2 := S.le hn (a := b) (b := w) (a' := b) (b' := s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have a3 := (W b e w (a + n) (by omega) (by omega) (by omega) (by omega)).2
    rw [S.flip a e (by omega) (by omega)] at a3
    have e3 : P a e ≤ P a t := e3
    have w3 : P a t + k ≤ P b w := w3
    -- no neighbours between `e` and `w`
    have mid : ∀ u, e < u → u < w → h a u = 0 ∧ h b u = 0 := by
      intro u u1 u2
      have b1 := e4 u u1 (by omega)
      have b2 := w4 u (by omega) u2
      have b3 := S.le hn (a := a) (b := u) (a' := b) (b' := u) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have b4 := H.le a u
      have b5 := H.le b u
      constructor
      · refine Classical.byContradiction fun b6 => ?_
        have b7 := (on a u (by omega) (by omega)).1 (by omega)
        have := eq_of_res (b7.trans rt.symm) (by omega) (by omega)
        omega
      · refine Classical.byContradiction fun b6 => ?_
        have b7 := (on b u (by omega) (by omega)).1 (by omega)
        have := eq_of_res (b7.trans rt.symm) (by omega) (by omega)
        omega
    rcases Nat.lt_or_ge e p with q1 | q1
    · have x1 : nb h a (b + 1) p = nb h a (b + 1) (e + 1) + nb h a (e + 1) p := nb_add (by omega) (by omega)
      have x2 := nb_le H a (b + 1) (e + 1)
      rcases Nat.lt_or_ge p w with q2 | q2
      · have x3 : nb h a (e + 1) p = 0 := nb_zero fun u u1 u2 => (mid u (by omega) (by omega)).1
        have y1 : nb h b p (a + n) = nb h b p w + nb h b w (a + n) := nb_add (by omega) (by omega)
        have y2 : nb h b p w = 0 := nb_zero fun u u1 u2 => (mid u (by omega) (by omega)).2
        have y3 := nb_le H b w (a + n)
        omega
      · have x4 : nb h a (e + 1) p = nb h a (e + 1) w + nb h a w p := nb_add (by omega) (by omega)
        have x3 : nb h a (e + 1) w = 0 := nb_zero fun u u1 u2 => (mid u (by omega) (by omega)).1
        have x5 := nb_le H a w p
        have y3 := nb_le H b p (a + n)
        omega
    · have x2 := nb_le H a (b + 1) p
      have y1 : nb h b p (a + n) = nb h b p (e + 1) + (nb h b (e + 1) w + nb h b w (a + n)) := by rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have y2 : nb h b (e + 1) w = 0 := nb_zero fun u u1 u2 => (mid u (by omega) (by omega)).2
      have y3 := nb_le H b w (a + n)
      have y4 := nb_le H b p (e + 1)
      omega
/-- the second inequality for a page -/
theorem Sorted.page_ge {a b p : Nat} (h1 : a < b) (h2 : b < p) (h3 : p ≤ a + n) :
    nb h a (b + 1) p = p - b - 1 ∨ nb h b p (a + n) = a + n - p ∨ m ≤ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) + 1 := by
  by_cases hx : nb h a (b + 1) p = p - b - 1
  · exact Or.inl hx
  by_cases hy : nb h b p (a + n) = a + n - p
  · exact Or.inr (Or.inl hy)
  refine Or.inr (Or.inr ?_)
  have ex : ∃ t, b + 1 ≤ t ∧ t < p ∧ h a t ≠ 1 := by
    refine Classical.byContradiction fun h4 => hx ?_
    rw [nb_full fun t t1 t2 => Classical.byContradiction fun h5 => h4 ⟨t, t1, t2, h5⟩]; omega
  have ey : ∃ s, p ≤ s ∧ s < a + n ∧ h b s ≠ 1 := by
    refine Classical.byContradiction fun h4 => hy ?_
    exact nb_full fun t t1 t2 => Classical.byContradiction fun h5 => h4 ⟨t, t1, t2, h5⟩
  obtain ⟨t, t1, t2, t3, t4⟩ := last_true (Q := fun u => h a u ≠ 1) (p - (b + 1)) p (by omega) ex
  obtain ⟨s, s1, s2, s3, s4⟩ := first_true (Q := fun u => h b u ≠ 1) (q := a + n) (a + n - p) p (by omega) ey
  have rt : P a t % k ≠ r := fun e => t3 ((on a t (by omega) (by omega)).2 e)
  have rs : P b s % k ≠ r := fun e => s3 ((on b s (by omega) (by omega)).2 e)
  -- the first number
  obtain ⟨b1, b2, b3, b4⟩ : ∃ b1, b ≤ b1 ∧ a + 2 ≤ b1 ∧ (b1 = b ∨ (b1 = b + 1 ∧ b = a + 1)) := by
    rcases Nat.eq_or_lt_of_le h1 with h6 | h6
    · exact ⟨b + 1, by omega, by omega, Or.inr ⟨rfl, h6.symm⟩⟩
    · exact ⟨b, Nat.le_refl _, h6, Or.inl rfl⟩
  have low : ∀ u, b + 1 ≤ u → u + 2 ≤ a + n → P a b1 ≤ P a u := fun u u1 u2 => S.le hn (Nat.le_refl _) (by omega) b3 (by omega) (by omega) u2
  have hig : ∀ u, b + 2 ≤ u → u < a + n → P b u ≤ P a b1 + k := by
    intro u u1 u2
    rw [← S.flip a b1 b3 (by omega)]
    exact S.le hn b2 (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hj : P a b1 % k = r
  · -- the page of the first number
    obtain ⟨e, e1, e2, e3, e4⟩ := first_true (Q := fun u => P a b1 < P a u) (q := p) (p - (b + 1)) (b + 1) (by omega) ⟨t, t1, t2, by
      have := low t t1 (by omega)
      have : P a b1 ≠ P a t := fun e => rt (by rw [← e]; exact hj)
      omega⟩
    obtain ⟨w, w1, w2, w3, w4⟩ := last_true (Q := fun u => P b u < P a b1 + k) (p := p) (a + n - p) (a + n) (by omega) ⟨s, s1, s2, by
      have := hig s (by omega) (by omega)
      have : P b s ≠ P a b1 + k := fun e => rs (by rw [e, Nat.add_mod_right]; exact hj)
      omega⟩
    have e3 : P a b1 < P a e := e3
    have w3 : P b w < P a b1 + k := w3
    have a3 := (W b e w (a + n) (by omega) (by omega) (by omega) (by omega)).1
    rw [S.flip a e (by omega) (by omega)] at a3
    have x1 : nb h a (b + 1) p = nb h a (b + 1) e + nb h a e p := nb_add (by omega) (by omega)
    have x2 : nb h a (b + 1) e = e - (b + 1) := nb_full fun u u1 u2 => (on a u (by omega) (by omega)).2 (by
      have := e4 u u1 u2
      have := low u u1 (by omega)
      rw [show P a u = P a b1 by omega]; exact hj)
    have y1 : nb h b p (a + n) = nb h b p (w + 1) + nb h b (w + 1) (a + n) := nb_add (by omega) (by omega)
    have y2 : nb h b (w + 1) (a + n) = a + n - (w + 1) := nb_full fun u u1 u2 => (on b u (by omega) (by omega)).2 (by
      have := w4 u (by omega) u2
      have := hig u (by omega) u2
      rw [show P b u = P a b1 + k by omega, Nat.add_mod_right]; exact hj)
    omega
  · -- another page
    have z1 : (1 - h a b) * (b - a - 1) = b - a - 1 := by
      rcases b4 with h6 | ⟨_, h6⟩
      · have h7 := (on a b (by omega) (by omega))
        have h8 := H.le a b
        rw [h6] at hj
        have : h a b ≠ 1 := fun e => hj (h7.1 e)
        rw [show h a b = 0 by omega, Nat.sub_zero, Nat.one_mul]
      · rw [show b - a - 1 = 0 by omega, Nat.mul_zero]
    have w := (W a b t s h1 (by omega) (by omega) (by omega)).1
    have x1 : nb h a (b + 1) p = nb h a (b + 1) (t + 1) + nb h a (t + 1) p := nb_add (by omega) (by omega)
    have x2 : nb h a (t + 1) p = p - (t + 1) := nb_full fun u u1 u2 => Classical.byContradiction (t4 u (by omega) u2)
    have y1 : nb h b p (a + n) = nb h b p s + nb h b s (a + n) := nb_add (by omega) (by omega)
    have y2 : nb h b p s = s - p := nb_full fun u u1 u2 => Classical.byContradiction (s4 u u1 u2)
    rcases Nat.lt_or_ge (P a t + 1) (P b s) with h6 | h6
    · omega
    -- the last vertex before the cut and the first vertex behind the cut
    have t5 : t + 1 = p := by
      refine Classical.byContradiction fun h7 => ?_
      have r1 := (on a (p - 1) (by omega) (by omega)).1 (Classical.byContradiction (t4 (p - 1) (by omega) (by omega)))
      have g1 := S.le hn (a := a) (b := t) (a' := a) (b' := p - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := S.le hn (a := a) (b := p - 1) (a' := b) (b' := s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have : P a t ≠ P a (p - 1) := fun e => rt (by rw [e]; exact r1)
      have : P a (p - 1) ≠ P b s := fun e => rs (by rw [← e]; exact r1)
      omega
    have s5 : s = p := by
      refine Classical.byContradiction fun h7 => ?_
      have r1 := (on b p (by omega) (by omega)).1 (Classical.byContradiction (s4 p (by omega) (by omega)))
      have g1 := S.le hn (a := a) (b := t) (a' := b) (b' := p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := S.le hn (a := b) (b := p) (a' := b) (b' := s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have : P a t ≠ P b p := fun e => rt (by rw [e]; exact r1)
      have : P b p ≠ P b s := fun e => rs (by rw [← e]; exact r1)
      omega
    -- the next number `j` of the page
    obtain ⟨j, j1, j2, j3⟩ := exists_res (P a t) hr
    have j4 : P a t ≠ j := by rintro rfl; exact rt j3
    have j5 : P b s ≠ j := by rintro rfl; exact rs j3
    have j6 : P a b1 + k ≠ j := by rintro rfl; rw [Nat.add_mod_right] at j3; exact hj j3
    rcases Nat.lt_or_ge (P a b1 + k) j with h8 | h8
    · -- the page appears before the cut
      obtain ⟨e, e1, e2, e3, e4⟩ := last_true (Q := fun u => P a u + k < j) (p := b1) (p - b1) p (by omega) ⟨b1, Nat.le_refl _, by omega, h8⟩
      have e3 : P a e + k < j := e3
      have e5 : e ≠ t := by rintro rfl; omega
      obtain ⟨f, f1, f2, f3, f4⟩ := first_true (Q := fun u => j < P a u + k) (q := p) (p - (e + 1)) (e + 1) (by omega) ⟨t, by omega, t2, by omega⟩
      have f3 : j < P a f + k := f3
      have g1 := S.le hn (a := a) (b := f) (a' := a + 1) (b' := f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have a3 := (W a (a + 1) e f (by omega) (by omega) (by omega) (by omega)).1
      have x3 : nb h a (b + 1) p = nb h a (b + 1) (e + 1) + (nb h a (e + 1) f + nb h a f p) := by rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have x4 : nb h a (e + 1) f = f - (e + 1) := nb_full fun u u1 u2 => (on a u (by omega) (by omega)).2 (by
        have := e4 u (by omega) (by omega)
        have := f4 u u1 u2
        rw [← j3, show j = P a u + k by omega, Nat.add_mod_right])
      omega
    · -- the page appears behind the cut
      obtain ⟨e, e1, e2, e3, e4⟩ := last_true (Q := fun u => P b u < j) (p := p) (a + n - p) (a + n) (by omega) ⟨p, Nat.le_refl _, by omega, by rw [← s5]; omega⟩
      have e3 : P b e < j := e3
      obtain ⟨f, f1, f2, f3, f4⟩ := first_true (Q := fun u => u = a + n ∨ j < P b u) (q := a + n + 1) (a + n + 1 - (e + 1)) (e + 1) (by omega) ⟨a + n, by omega, by omega, Or.inl rfl⟩
      have g1 : j < P (b + 1) f := by
        rcases (by omega : f = a + n ∨ f < a + n) with f5 | f5
        · have g2 := low (b + 1) (Nat.le_refl _) (by omega)
          rw [f5, S.flip a (b + 1) (by omega) (by omega)]; omega
        · have f3 := f3.resolve_left (by omega)
          have g2 := S.le hn (a := b) (b := f) (a' := b + 1) (b' := f) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
      have a3 := (W b (b + 1) e f (by omega) (by omega) (by omega) (by omega)).1
      have x3 : nb h b p (a + n) = nb h b p (e + 1) + (nb h b (e + 1) f + nb h b f (a + n)) := by rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega)]
      have x4 : nb h b (e + 1) f = f - (e + 1) := nb_full fun u u1 u2 => (on b u (by omega) (by omega)).2 (by
        have v1 : ¬ P b u < j := e4 u (by omega) (by omega)
        have v2 : ¬ j < P b u := fun e => f4 u u1 u2 (Or.inr e)
        rw [show P b u = j by omega]; exact j3)
      omega
/-- the conditions for a page -/
theorem Sorted.page : Page h n m := ⟨H, fun _ _ _ h1 h2 h3 => S.page_le W H hn hr on h1 h2 h3, fun _ _ _ h1 h2 h3 => S.page_ge W H hn hr on h1 h2 h3⟩
end
end KPageCrossing
