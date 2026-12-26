import KPageCrossing.Cyclic
/-! A page with equality for `m` and on level `m` consists of `m + 1` consecutive classes of parallel edges. -/
namespace KPageCrossing

/-- number of neighbours of `a` among the vertices `p, …, q - 1` -/
def nb (h : Nat → Nat → Nat) (a p q : Nat) : Nat := cnt h a p (q - p)

section
variable {h : Nat → Nat → Nat}
theorem nb_add {a p r q : Nat} (h1 : p ≤ r) (h2 : r ≤ q) : nb h a p q = nb h a p r + nb h a r q := by
  unfold nb
  rw [show q - p = (r - p) + (q - r) by omega, cnt_add, show p + (r - p) = r by omega]
theorem nb_one (a p : Nat) : nb h a p (p + 1) = h a p := by
  unfold nb
  rw [show p + 1 - p = 1 by omega, cnt_one]
theorem nb_zero {a p q : Nat} (H : ∀ t, p ≤ t → t < q → h a t = 0) : nb h a p q = 0 := cnt_zero_of fun t h1 h2 => H t h1 (by omega)
theorem nb_full {a p q : Nat} (H : ∀ t, p ≤ t → t < q → h a t = 1) : nb h a p q = q - p := cnt_full_of fun t h1 h2 => H t h1 (by omega)
theorem of_nb_zero {a p q t : Nat} (h0 : nb h a p q = 0) (h1 : p ≤ t) (h2 : t < q) : h a t = 0 := by
  rw [nb_add h1 (Nat.le_of_lt h2), nb_add (Nat.le_succ t) h2, nb_one] at h0; omega
theorem first_one {a q : Nat} : ∀ (l p : Nat), p + l = q → nb h a p q ≠ 0 → (∀ t, h a t ≤ 1) → ∃ t, p ≤ t ∧ t < q ∧ h a t = 1 ∧ ∀ s, p ≤ s → s < t → h a s = 0
  | 0, p, e, h0, _ => absurd (nb_zero fun t h1 h2 => by omega) h0
  | l + 1, p, e, h0, hh => by
    rcases bit_cases (hh p) with h1 | h1
    · have e1 := nb_add (h := h) (a := a) (p := p) (r := p + 1) (q := q) (by omega) (by omega)
      rw [nb_one, h1] at e1
      obtain ⟨t, h2, h3, h4, h5⟩ := first_one (a := a) (q := q) l (p + 1) (by omega) (by omega) hh
      refine ⟨t, by omega, h3, h4, fun s h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le h6 with h8 | h8
      · rw [← h8]; exact h1
      · exact h5 s h8 h7
    · exact ⟨p, Nat.le_refl p, by omega, h1, fun s h2 h3 => by omega⟩
theorem last_one {a p : Nat} : ∀ (l q : Nat), p + l = q → nb h a p q ≠ 0 → (∀ t, h a t ≤ 1) → ∃ t, p ≤ t ∧ t < q ∧ h a t = 1 ∧ ∀ s, t < s → s < q → h a s = 0
  | 0, q, e, h0, _ => absurd (nb_zero fun t h1 h2 => by omega) h0
  | l + 1, q, e, h0, hh => by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rcases bit_cases (hh r) with h1 | h1
    · have e1 := nb_add (h := h) (a := a) (p := p) (r := r) (q := r + 1) (by omega) (by omega)
      rw [nb_one, h1] at e1
      obtain ⟨t, h2, h3, h4, h5⟩ := last_one (a := a) (p := p) l r (by omega) (by omega) hh
      refine ⟨t, h2, by omega, h4, fun s h6 h7 => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h7) with h8 | h8
      · rw [h8]; exact h1
      · exact h5 s h6 h8
    · exact ⟨r, by omega, by omega, h1, fun s h2 h3 => by omega⟩
theorem nb_pos {a p q t : Nat} (h1 : p ≤ t) (h2 : t < q) (h3 : h a t = 1) : 1 ≤ nb h a p q := by
  rw [nb_add h1 (Nat.le_of_lt h2), nb_add (Nat.le_succ t) h2, nb_one]; omega
end

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n)
include H
theorem nb_le (a p q : Nat) : nb h a p q ≤ q - p := cnt_le H _ _ _
theorem nb_lt {a p q t : Nat} (h1 : p ≤ t) (h2 : t < q) (h3 : h a t = 0) : nb h a p q < q - p := cnt_lt H h1 (by omega) h3
theorem of_nb_full {a p q t : Nat} (h0 : q - p ≤ nb h a p q) (h1 : p ≤ t) (h2 : t < q) : h a t = 1 := of_cnt_full H h0 h1 (by omega)
theorem nb_per (a p q : Nat) : nb h (a + n) p q = nb h a p q := cnt_per H _ _ _
theorem nb_per' (a p q : Nat) : nb h a (p + n) (q + n) = nb h a p q := by
  unfold nb
  rw [show q + n - (p + n) = q - p by omega]; exact cnt_per' H _ _ _
/-- the edges between consecutive vertices -/
theorem Cyc.prev {a t : Nat} (h1 : t + 1 = a + n) : h a t = 0 := by
  rw [← H.per, ← h1, H.symm]; exact H.next t

variable {m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight h n m)
include hm hn T
/-- the conditions for an edge, or for two consecutive vertices -/
theorem cut_edge {a b p : Nat} (hab : a < b) (hb : h a b = 1 ∨ b = a + 1) (h1 : b < p) (h2 : p ≤ a + n) :
    (nb h a (b + 1) p = p - b - 1 ∨ nb h b p (a + n) = a + n - p ∨ m ≤ nb h a (b + 1) p + nb h b p (a + n)) ∧
    (nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) ≤ m) := by
  have h3 := cut H T (by omega) hn (a := a) (b := b) (s := p - (b + 1)) (t := a + n - p) hab (by omega)
  have e : (1 - h a b) * (b - a - 1) = 0 := by
    rcases hb with hb | hb
    · rw [hb, Nat.sub_self, Nat.zero_mul]
    · rw [show b - a - 1 = 0 by omega, Nat.mul_zero]
  rw [e, show b + 1 + (p - (b + 1)) = p by omega] at h3
  unfold nb
  omega
/-- the conditions for two vertices at distance 2 that are not joined by an edge -/
theorem cut_two {a p : Nat} (hb : h a (a + 2) = 0) (h1 : a + 2 < p) (h2 : p ≤ a + n) :
    (nb h a (a + 3) p = p - a - 3 ∨ nb h (a + 2) p (a + n) = a + n - p ∨ m ≤ nb h a (a + 3) p + nb h (a + 2) p (a + n) + 1) ∧
    (nb h a (a + 3) p = 0 ∨ nb h (a + 2) p (a + n) = 0 ∨ nb h a (a + 3) p + nb h (a + 2) p (a + n) + 1 ≤ m) := by
  have h3 := cut H T (by omega) hn (a := a) (b := a + 2) (s := p - (a + 3)) (t := a + n - p) (by omega) (by omega)
  rw [hb, show (1 - 0) * (a + 2 - a - 1) = 1 by omega, show a + 2 + 1 + (p - (a + 3)) = p by omega] at h3
  unfold nb
  rw [show a + 2 + 1 = a + 3 from rfl] at h3
  omega

/-- If the neighbours of `a` have a gap between `b` and `c`, then the other vertices are close to `a`. -/
theorem gap {a b c : Nat} (h1 : a < b) (h2 : b + 2 ≤ c) (h3 : c < a + n) (hb : h a b = 1) (hc : h a c = 1) (h0 : ∀ t, b < t → t < c → h a t = 0) :
    (∀ t, a < t → t < b → h c t = 1) ∧ (b - a - 1) + (a + n - c - 1) + 1 ≤ m := by
  have hb2 : b ≠ a + 1 := by rintro rfl; have := H.next a; omega
  have hc2 : c + 1 ≠ a + n := fun e => by have := H.prev e; omega
  have hc' : h c (a + n) = 1 := by rw [H.per', H.symm]; exact hc
  -- the vertices `a` and `b`
  have p1 := (cut_edge H hm hn T (a := a) (b := b) (p := c) h1 (Or.inl hb) (by omega) (by omega)).1
  have p2 := (cut_edge H hm hn T (a := a) (b := b) (p := c + 1) h1 (Or.inl hb) (by omega) (by omega)).2
  have e1 : nb h a (b + 1) c = 0 := nb_zero fun t h4 h5 => h0 t (by omega) h5
  have e2 : nb h a (b + 1) (c + 1) = 1 := by rw [nb_add (r := c) (by omega) (by omega), e1, nb_one, hc]
  have e3 : nb h b c (a + n) = h b c + nb h b (c + 1) (a + n) := by rw [nb_add (r := c + 1) (by omega) (by omega), nb_one]
  have e4 := nb_le H b (c + 1) (a + n)
  have e5 := H.le b c
  -- the vertices `c` and `a`
  have p3 := (cut_edge H hm hn T (a := c) (b := a + n) (p := b + n + 1) h3 (Or.inl hc') (by omega) (by omega)).1
  have p4 := (cut_edge H hm hn T (a := c) (b := a + n) (p := b + n) h3 (Or.inl hc') (by omega) (by omega)).2
  have f1 : nb h (a + n) (b + n + 1) (c + n) = 0 := by rw [nb_per H, show b + n + 1 = b + 1 + n by omega, nb_per' H]; exact e1
  have f2 : nb h (a + n) (b + n) (c + n) = 1 := by rw [nb_per H, nb_per' H, nb_add (r := b + 1) (by omega) (by omega), nb_one, e1, hb]
  have f3 : nb h c (a + n + 1) (b + n + 1) = nb h c (a + n + 1) (b + n) + h c b := by rw [nb_add (r := b + n) (by omega) (by omega), nb_one, H.per']
  have f4 := nb_le H c (a + n + 1) (b + n)
  have f5 : h c b = h b c := H.symm _ _
  -- the vertices `b` and `c`
  have hbc : h b c = 1 := by omega
  have p5 := (cut_edge H hm hn T (a := b) (b := c) (p := a + n + 1) (by omega) (Or.inl hbc) (by omega) (by omega)).2
  have g1 : nb h b (c + 1) (a + n + 1) = nb h b (c + 1) (a + n) + 1 := by rw [nb_add (r := a + n) (by omega) (by omega), nb_one, H.per', H.symm b a, hb]
  have g2 : nb h c (a + n + 1) (b + n) = nb h c (a + 1) b := by rw [show a + n + 1 = a + 1 + n by omega, nb_per' H]
  constructor
  · intro t h4 h5
    exact of_nb_full H (a := c) (p := a + 1) (q := b) (by omega) (by omega) h5
  · omega

/-- Let `b` be the last neighbour of `a = e + 2`. Then `b + 1` is the last neighbour of `a - 1`. -/
theorem step {e b : Nat} (h1 : e + 2 < b) (hb : h (e + 2) b = 1) (h0 : ∀ t, b < t → t < e + 2 + n → h (e + 2) t = 0) (h2 : b + 4 ≤ e + 2 + n) (h3 : m + e + 1 ≤ b) :
    h (e + 1) (b + 1) = 1 ∧ ∀ t, b + 1 < t → t < e + 1 + n → h (e + 1) t = 0 := by
  have hb1 : b ≠ e + 3 := by
    intro h4
    have h5 : h (e + 2) (e + 3) = 0 := H.next (e + 2)
    rw [h4] at hb; omega
  have he : h e (e + 2) = 0 := by rw [H.symm, ← H.per']; exact h0 _ (by omega) (by omega)
  -- `b` is a neighbour of `e + 1`
  have p1 := (cut_edge H hm hn T (a := e + 2) (b := b) (p := e + 1 + n) h1 (Or.inl hb) (by omega) (by omega)).1
  have a1 : nb h (e + 2) (b + 1) (e + 1 + n) = 0 := nb_zero fun t h4 h5 => h0 t (by omega) (by omega)
  have a2 : nb h b (e + 1 + n) (e + 2 + n) = h (e + 1) b := by rw [show e + 2 + n = e + 1 + n + 1 by omega, nb_one, H.per', H.symm]
  have hb' : h (e + 1) b = 1 := by have := H.le (e + 1) b; omega
  -- exactly one neighbour of `e + 1` lies behind `b`
  have p2 := (cut_two H hm hn T (a := e) (p := b) he h1 (by omega)).2
  have p3 := (cut_two H hm hn T (a := e) (p := b + 1) he (by omega) (by omega)).1
  have p4 := cut_edge H hm hn T (a := e) (b := e + 1) (p := b + 1) (by omega) (Or.inr rfl) (by omega) (by omega)
  have a3 : nb h (e + 2) (b + 1) (e + n) = 0 := nb_zero fun t h4 h5 => h0 t (by omega) (by omega)
  have a4 : nb h (e + 2) b (e + n) = 1 := by rw [nb_add (r := b + 1) (by omega) (by omega), nb_one, a3, hb]
  have a5 : nb h e (e + 3) (b + 1) = nb h e (e + 3) b + h e b := by rw [nb_add (r := b) (by omega) (by omega), nb_one]
  have a6 : nb h e (e + 1 + 1) (b + 1) = nb h e (e + 3) (b + 1) := by rw [nb_add (r := e + 3) (by omega) (by omega), nb_one, he, Nat.zero_add]
  have a7 := H.le e b
  have a8 := nb_le H e (e + 3) (b + 1)
  have a9 : nb h (e + 1) (b + 1) (e + n) = 1 := by omega
  -- it is `b + 1`
  have hb2 : h (e + 1) (b + 1) = 1 := by
    obtain ⟨c, c1, c2, c3, c4⟩ := first_one (h := h) (a := e + 1) (q := e + n) (e + n - (b + 1)) (b + 1) (by omega) (by omega) (H.le _)
    rcases Nat.eq_or_lt_of_le c1 with h4 | h4
    · rw [h4]; exact c3
    · have g := (gap H hm hn T (a := e + 1) (b := b) (c := c) (by omega) (by omega) (by omega) hb' c3 fun t h5 h6 => c4 t (by omega) h6).1 (e + 2) (by omega) h1
      rw [H.symm, h0 c (by omega) (by omega)] at g
      omega
  refine ⟨hb2, fun t h4 h5 => ?_⟩
  rcases Nat.lt_or_ge t (e + n) with h6 | h6
  · rw [nb_add (r := b + 2) (by omega) (by omega), nb_one, hb2] at a9
    exact of_nb_zero (p := b + 2) (q := e + n) (by omega) (by omega) h6
  · exact H.prev (by omega)
/-- the last neighbours of the vertices `a, a - 1, a - 2, …` -/
theorem steps {a b : Nat} (h1 : a < b) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0) (h3 : m + a ≤ b + 1) :
    ∀ j, j < a → b + 2 * j + 2 ≤ a + n → h (a - j) (b + j) = 1 ∧ ∀ t, b + j < t → t < a - j + n → h (a - j) t = 0
  | 0, _, _ => ⟨hb, h0⟩
  | j + 1, h4, h5 => by
    obtain ⟨h6, h7⟩ := steps h1 hb h0 h3 j (by omega) (by omega)
    obtain ⟨e, he⟩ : ∃ e, a - j = e + 2 := ⟨a - j - 2, by omega⟩
    rw [he] at h6 h7
    rw [show a - (j + 1) = e + 1 by omega]
    exact step H hm hn T (e := e) (b := b + j) (by omega) h6 h7 (by omega) (by omega)
/-- The last neighbour `b` of `a` is also joined to `a - 1, …, a - m`, as long as these vertices lie behind `b + 1`. -/
theorem column {a b i : Nat} (h1 : a < b) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0) (h2 : 1 ≤ i) (h3 : i ≤ m) (h4 : b + i + 2 ≤ a + n) : h b (a + n - i) = 1 := by
  have p1 := (cut_edge H hm hn T (a := a) (b := b) (p := a + n - i) h1 (Or.inl hb) (by omega) (by omega)).1
  have a1 : nb h a (b + 1) (a + n - i) = 0 := nb_zero fun t h4 h5 => h0 t (by omega) (by omega)
  rcases bit_cases (H.le b (a + n - i)) with h5 | h5
  · have a2 := nb_lt H (a := b) (p := a + n - i) (q := a + n) (Nat.le_refl _) (by omega) h5
    omega
  · exact h5
/-- the edges between the vertices before `a` and the vertices before `b` -/
theorem corner {a b i j : Nat} (h1 : a < b) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0) (h0' : ∀ t, a < t → t < b → h b t = 0)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ m) (h2 : b + j + 2 ≤ a + n) (h3 : a + i + 2 ≤ b) (h4 : j ≤ a) : h (a - j) (b - i) = 1 := by
  have e1 := column H hm hn T h1 hb h0 hj (by omega) h2
  have p1 := (cut_edge H hm hn T (a := b) (b := a + n - j) (p := b + n - i) (by omega) (Or.inl e1) (by omega) (by omega)).1
  have a1 : nb h b (a + n - j + 1) (b + n - i) ≤ j := by
    have a2 := nb_le H b (a + n - j + 1) (a + n + 1)
    have a3 : nb h b (a + n + 1) (b + n - i) = 0 := nb_zero fun t h5 h6 => by
      have := h0' (t - n) (by omega) (by omega)
      rw [← H.per', show t - n + n = t by omega] at this
      exact this
    rw [nb_add (r := a + n + 1) (by omega) (by omega), a3]
    omega
  have e2 : h (a + n - j) (b + n - i) = h (a - j) (b - i) := by rw [show a + n - j = a - j + n by omega, show b + n - i = b - i + n by omega, H.per, H.per']
  rcases bit_cases (H.le (a - j) (b - i)) with h5 | h5
  · have a2 := nb_lt H (a := a + n - j) (p := b + n - i) (q := b + n) (Nat.le_refl _) (by omega) (by rw [e2]; exact h5)
    omega
  · exact h5
end
end KPageCrossing
