import KPageCrossing.Arcs
/-! Two pages and `n = 2 m + 1` vertices: the shape of all drawings with the least possible number of crossings, for pages on the circle. -/
namespace KPageCrossing

/-- The classes of parallel edges are counted by `(a + b + t) mod n`. The classes `1, …, m` lie on the page `h` and the classes `m + 2, …, 2 m` on the page `h'`.
The edges of the classes `0` and `m + 1` can lie on both pages, but on `h` they do not cross each other. There is one exception: an edge of the classes `2, …, m - 1` that cuts off only one vertex `v`
can lie on `h'` if the edges from `v` in the classes `0` and `m + 1` lie on `h`. -/
structure Form (h h' : Nat → Nat → Nat) (n m t : Nat) : Prop where
  blue : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → m + 2 ≤ (a + b + t) % n → h' a b = 1
  red : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 ∨ (2 ≤ (a + b + t) % n ∧ (a + b + t) % n + 1 ≤ m ∧
    ∃ v u w, ((a + 2 = b ∧ v = a + 1) ∨ (b + 2 = a + n ∧ v = b + 1)) ∧ (v + u + t) % n = 0 ∧ (v + w + t) % n = m + 1 ∧ h v u = 1 ∧ h v w = 1)
  cross : ∀ a a' b b', a < a' → a' < b → b < b' → b' < a + n → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) →
    h a b = 0 ∨ h a' b' = 0

theorem mod_sub {x n : Nat} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- It is enough to check the conditions for `b < n`. -/
theorem Form.of_lt {h h' : Nat → Nat → Nat} {n m t : Nat} (H : Cyc h n) (H' : Cyc h' n) (b1 : ∀ a b, b < n → a + 2 ≤ b → b + 2 ≤ a + n → m + 2 ≤ (a + b + t) % n → h' a b = 1)
    (b2 : ∀ a b, b < n → a + 2 ≤ b → b + 2 ≤ a + n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 ∨ (2 ≤ (a + b + t) % n ∧ (a + b + t) % n + 1 ≤ m ∧
      ∃ v u w, ((a + 2 = b ∧ v = a + 1) ∨ (b + 2 = a + n ∧ v = b + 1)) ∧ (v + u + t) % n = 0 ∧ (v + w + t) % n = m + 1 ∧ h v u = 1 ∧ h v w = 1))
    (b3 : ∀ a a' b b', b' < n → a < a' → a' < b → b < b' → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) → h a b = 0 ∨ h a' b' = 0) :
    Form h h' n m t := by
  have cl : ∀ a b, n ≤ b → (b - n + a + t) % n = (a + b + t) % n := fun a b h1 => by rw [← Nat.add_mod_right, show b - n + a + t + n = a + b + t by omega]
  have sw : ∀ (f : Nat → Nat → Nat), Cyc f n → ∀ a b, n ≤ b → f (b - n) a = f a b := fun f C a b h1 => by rw [C.symm a b]; exact (C.move (Or.inr (by omega)) (Or.inl rfl)).symm
  refine ⟨?_, ?_, ?_⟩
  · have main : ∀ s a b, a + b ≤ s → a + 2 ≤ b → b + 2 ≤ a + n → m + 2 ≤ (a + b + t) % n → h' a b = 1 := by
      intro s
      induction s with
      | zero => intro a b h1 h2; omega
      | succ s ih =>
        intro a b h1 h2 h3 h4
        rcases Nat.lt_or_ge b n with h5 | h5
        · exact b1 a b h5 h2 h3 h4
        · rw [← sw h' H' a b h5]
          exact ih (b - n) a (by omega) (by omega) (by omega) (by rw [cl a b h5]; exact h4)
    exact fun a b => main (a + b) a b (Nat.le_refl _)
  · have main : ∀ s a b, a + b ≤ s → a + 2 ≤ b → b + 2 ≤ a + n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 ∨ (2 ≤ (a + b + t) % n ∧ (a + b + t) % n + 1 ≤ m ∧
        ∃ v u w, ((a + 2 = b ∧ v = a + 1) ∨ (b + 2 = a + n ∧ v = b + 1)) ∧ (v + u + t) % n = 0 ∧ (v + w + t) % n = m + 1 ∧ h v u = 1 ∧ h v w = 1) := by
      intro s
      induction s with
      | zero => intro a b h1 h2; omega
      | succ s ih =>
        intro a b h1 h2 h3 h4 h4'
        rcases Nat.lt_or_ge b n with h5 | h5
        · exact b2 a b h5 h2 h3 h4 h4'
        · have h6 := ih (b - n) a (by omega) (by omega) (by omega) (by rw [cl a b h5]; exact h4) (by rw [cl a b h5]; exact h4')
          rw [cl a b h5, sw h H a b h5] at h6
          rcases h6 with h6 | ⟨h6, h7, v, u, w, h8, h9, h10, h11, h12⟩
          · exact Or.inl h6
          · right
            rcases h8 with h8 | h8
            · exact ⟨h6, h7, v + n, u, w, Or.inr (by omega), by rw [show v + n + u + t = v + u + t + n by omega, Nat.add_mod_right]; exact h9,
                by rw [show v + n + w + t = v + w + t + n by omega, Nat.add_mod_right]; exact h10, by rw [H.per]; exact h11, by rw [H.per]; exact h12⟩
            · exact ⟨h6, h7, v, u, w, Or.inl (by omega), h9, h10, h11, h12⟩
    exact fun a b => main (a + b) a b (Nat.le_refl _)
  · have main : ∀ s a a' b b', a + a' + b + b' ≤ s → a < a' → a' < b → b < b' → b' < a + n → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) →
        h a b = 0 ∨ h a' b' = 0 := by
      intro s
      induction s with
      | zero => intro a a' b b' h1 h2; omega
      | succ s ih =>
        intro a a' b b' h1 h2 h3 h4 h5 h6
        rcases Nat.lt_or_ge b' n with h7 | h7
        · exact b3 a a' b b' h7 h2 h3 h4 h6
        · have h8 := ih (b' - n) a a' b (by omega) (by omega) h2 h3 (by omega) (by rw [cl a' b' h7]; omega)
          rw [sw h H a' b' h7] at h8
          exact h8.symm
    exact fun a a' b b' => main (a + a' + b + b') a a' b b' (Nat.le_refl _)

/-- The frame determines all pages. -/
theorem Frame.form {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1) (F : Frame h h' n m) : Form h h' n m 0 := by
  have H := P.H
  have H' := P.H'
  refine Form.of_lt H H' (fun a b h5 h2 h3 h4 => ?_) (fun a b h5 h2 h3 h4 h4' => ?_) fun a a' b b' h7 h2 h3 h4 h6 => ?_
  · rcases (by omega : b ≤ m ∨ (a ≤ m ∧ m < b) ∨ m < a) with h6 | h6 | h6
    · rw [Nat.mod_eq_of_lt (by omega)] at h4
      exact F.blue_pos P hm hn h2 h6 (by omega)
    · rcases Nat.lt_or_ge (a + b) n with h7 | h7
      · rw [Nat.mod_eq_of_lt (by omega)] at h4
        rw [show b = n - (n - b) by omega]
        rcases Nat.eq_zero_or_pos a with h8 | h8
        · rw [h8, H'.symm]
          exact (H'.move (Or.inl rfl) (Or.inr (by omega))).symm.trans (F.blue_neg P hm hn (p := 0) (q := n - b) (by omega) (by omega))
        · exact F.axis.blue a (n - b) h8 (by omega) (by omega)
      · rw [mod_sub (by omega) (by omega)] at h4; omega
    · rw [mod_sub (by omega) (by omega)] at h4
      have := F.blue_neg P hm hn (p := n - b) (q := n - a) (by omega) (by omega)
      rw [show n - (n - a) = a by omega, show n - (n - b) = b by omega] at this
      exact this
  · rcases (by omega : b ≤ m ∨ (a ≤ m ∧ m < b) ∨ m < a) with h6 | h6 | h6
    · have e : (a + b + 0) % n = a + b := Nat.mod_eq_of_lt (by omega)
      rw [e] at h4 h4' ⊢
      rcases Nat.eq_or_lt_of_le h2 with h7 | h7
      · rcases Classical.em (h a b = 1) with h8 | h8
        · exact Or.inl h8
        · have h9 := F.short_pos P hm hn (v := a + 1) (by omega) (by omega) (by rw [show a + 1 - 1 = a by omega, show a + 1 + 1 = b by omega]; exact h8)
          exact Or.inr ⟨by omega, by omega, a + 1, n - (a + 1), m + 1 - (a + 1), Or.inl ⟨h7, rfl⟩, by rw [show a + 1 + (n - (a + 1)) + 0 = n by omega]; exact Nat.mod_self n,
            by rw [show a + 1 + (m + 1 - (a + 1)) + 0 = m + 1 by omega]; exact Nat.mod_eq_of_lt (by omega), h9.2⟩
      · exact Or.inl (F.red_pos P hm hn m a b (by omega) (by omega) h4')
    · left
      rcases Nat.lt_or_ge (a + b) n with h7 | h7
      · rw [Nat.mod_eq_of_lt (by omega)] at h4'; omega
      · rw [mod_sub (by omega) (by omega)] at h4
        rw [show b = n - (n - b) by omega]
        exact F.axis.red a (n - b) (by omega) (by omega) h6.1
    · have e : (a + b + 0) % n = a + b - n := mod_sub (by omega) (by omega)
      rw [e] at h4 h4' ⊢
      rcases Nat.eq_or_lt_of_le h2 with h7 | h7
      · rcases Classical.em (h a b = 1) with h8 | h8
        · exact Or.inl h8
        · have h9 := F.short_neg P hm hn (r := n - (a + 1)) (by omega) (by omega) (by rw [show n - (n - (a + 1)) - 1 = a by omega, show n - (n - (a + 1)) + 1 = b by omega]; exact h8)
          rw [show n - (n - (a + 1)) = a + 1 by omega] at h9
          exact Or.inr ⟨by omega, by omega, a + 1, n - (a + 1), n - (m - (n - (a + 1))), Or.inl ⟨h7, rfl⟩, by rw [show a + 1 + (n - (a + 1)) + 0 = n by omega]; exact Nat.mod_self n,
            by rw [show a + 1 + (n - (m - (n - (a + 1)))) + 0 = m + 1 + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega), by rw [H.symm]; exact h9.2.1, h9.2.2⟩
      · left
        have := F.red_neg P hm hn m (n - b) (n - a) (by omega) (by omega) (by omega) (by omega)
        rw [show n - (n - a) = a by omega, show n - (n - b) = b by omega] at this
        exact this
  · refine Classical.byContradiction fun h8 => ?_
    have h9 : h a b = 1 := by have := H.le a b; omega
    have h10 : h a' b' = 1 := by have := H.le a' b'; omega
    -- an edge of the class `0` is `{i, -i}`
    have c0 : ∀ x y, x < y → y < n → (x + y + 0) % n = 0 → x + y = n := fun x y h1 h2 h3 => by
      rcases Nat.lt_or_ge (x + y) n with h4 | h4
      · rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [mod_sub (by omega) (by omega)] at h3; omega
    have c1 : ∀ x y, x < y → y < n → (x + y + 0) % n = m + 1 → x + y = m + 1 ∨ x + y = n + (m + 1) := fun x y h1 h2 h3 => by
      rcases Nat.lt_or_ge (x + y) n with h4 | h4
      · rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [mod_sub (by omega) (by omega)] at h3; omega
    -- the edge `{0, m + 1}` lies on the other page
    have c2 : h 0 (m + 1) = 0 := P.not (by omega) (by omega) (by have := F.axis.blue0 m hm (Nat.le_refl m); rwa [show n - m = m + 1 by omega] at this)
    have key : ∀ i x y, 1 ≤ i → i ≤ m → x < y → y < n → h i (n - i) = 1 → h x y = 1 → (x + y = m + 1 ∨ x + y = n + (m + 1)) → (x < i ∧ i < y ∧ y < n - i) ∨ (i < x ∧ x < n - i ∧ n - i < y) → False := by
      intro i x y k1 k1' k2 k3 k4 k5 k6 k7
      rcases k6 with k6 | k6
      · rcases Nat.eq_zero_or_pos x with k8 | k8
        · rw [k8, show y = m + 1 by omega, c2] at k5; omega
        · exact F.cross_pos P hm hn k8 (by omega) (by omega) k6 k4 k5
      · exact F.cross_neg P hm hn (p := n - y) (i := i) (q := n - x) (by omega) (by omega) (by omega) k4 (by rw [show n - (n - x) = x by omega, show n - (n - y) = y by omega]; exact k5)
    rcases h6 with h6 | h6
    · have e := c0 a b (by omega) (by omega) h6.1
      exact key a a' b' (by omega) (by omega) (by omega) h7 (by rw [show n - a = b by omega]; exact h9) h10 (c1 a' b' (by omega) h7 h6.2) (Or.inr (by omega))
    · have e := c0 a' b' (by omega) (by omega) h6.2
      exact key a' a b (by omega) (by omega) (by omega) (by omega) (by rw [show n - a' = b' by omega]; exact h10) h9 (c1 a b (by omega) (by omega) h6.1) (Or.inl (by omega))

/-- the same after a rotation -/
theorem Form.unshift {h h' : Nat → Nat → Nat} {n m s : Nat} (H : Cyc h n) (H' : Cyc h' n) (h0 : 0 < n) (F : Form (fun a b => h (a + s) (b + s)) (fun a b => h' (a + s) (b + s)) n m 0) :
    Form h h' n m (2 * (s * (n - 1))) := by
  have e : s * (n - 1) + s = s * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
  have e1 : ∀ (f : Nat → Nat → Nat), Cyc f n → ∀ a b, f (a + s * (n - 1) + s) (b + s * (n - 1) + s) = f a b := fun f C a b => by
    rw [Nat.add_assoc, Nat.add_assoc, e, C.mul, C.symm, C.mul, C.symm]
  have e2 : ∀ a b, a + b + 2 * (s * (n - 1)) = a + s * (n - 1) + (b + s * (n - 1)) + 0 := fun a b => by omega
  have F1 := F.blue
  have F2 := F.red
  have F3 := F.cross
  refine ⟨fun a b h1 h2 h3 => ?_, fun a b h1 h2 h3 h4 => ?_, fun a a' b b' h1 h2 h3 h4 h5 => ?_⟩
  · rw [e2] at h3
    exact (e1 h' H' a b).symm.trans (F1 _ _ (by omega) (by omega) h3)
  · rw [e2] at h3 h4 ⊢
    rcases F2 _ _ (by omega) (by omega) h3 h4 with h5 | ⟨h5, h6, v, u, w, h7, h8, h9, h10, h11⟩
    · exact Or.inl ((e1 h H a b).symm.trans h5)
    · refine Or.inr ⟨h5, h6, v - s * (n - 1), u + s, w + s, by omega, ?_, ?_, ?_, ?_⟩
      · rw [show v - s * (n - 1) + (u + s) + 2 * (s * (n - 1)) = v + u + 0 + s * n by omega, Nat.add_mul_mod_self_right]; exact h8
      · rw [show v - s * (n - 1) + (w + s) + 2 * (s * (n - 1)) = v + w + 0 + s * n by omega, Nat.add_mul_mod_self_right]; exact h9
      · rw [← H.mul s, show v - s * (n - 1) + s * n = v + s by omega]; exact h10
      · rw [← H.mul s, show v - s * (n - 1) + s * n = v + s by omega]; exact h11
  · rw [e2, e2] at h5
    rcases F3 _ _ _ _ (by omega) (by omega) (by omega) (by omega) h5 with h6 | h6
    · exact Or.inl ((e1 h H a b).symm.trans h6)
    · exact Or.inr ((e1 h H a' b').symm.trans h6)

/-- All pairs of pages with the conditions for equality have this shape. -/
theorem Pair.exists_form {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1) : ∃ t, Form h h' n m t ∨ Form h' h n m t := by
  obtain ⟨s, h1 | h1⟩ := P.exists_frame hm hn
  · exact ⟨_, Or.inl (Form.unshift P.H P.H' (by omega) (Frame.form (P.shift s) hm hn h1))⟩
  · exact ⟨_, Or.inr (Form.unshift P.H' P.H (by omega) (Frame.form (P.swap.shift s) hm hn h1))⟩
end KPageCrossing
