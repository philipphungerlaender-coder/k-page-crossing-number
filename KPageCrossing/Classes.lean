import KPageCrossing.Unique
/-! Every page with equality consists of `m + 1` consecutive classes of parallel edges, up to edges between consecutive vertices on the circle. -/
namespace KPageCrossing

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight h n m)
include H hm hn T

/-! ## A first edge -/
/-- A shortest edge has exactly one vertex on one side. -/
theorem exists_short : ∃ v, h v (v + 2) = 1 := by
  refine Classical.byContradiction fun hc => ?_
  have h2 : ∀ v, h v (v + 2) = 0 := fun v => by
    rcases bit_cases (H.le v (v + 2)) with h1 | h1
    · exact h1
    · exact absurd ⟨v, h1⟩ hc
  have key : ∀ d, 2 ≤ d → d + 2 ≤ n → ∀ a, h a (a + d) = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd hd' a
      rcases Nat.eq_or_lt_of_le hd with h3 | h3
      · rw [← h3]; exact h2 a
      · rcases bit_cases (H.le a (a + d)) with h4 | h4
        · exact h4
        · have h5 : h (a + d) (a + n) = 1 := by rw [H.per', H.symm]; exact h4
          have p1 := (cut_edge H hm hn T (a := a + d) (b := a + n) (p := a + n + 2) (by omega) (Or.inl h5) (by omega) (by omega)).1
          have a1 : nb h (a + d) (a + n + 1) (a + n + 2) = 0 := by
            rw [nb_one, show a + n + 1 = a + 1 + n by omega, H.per', H.symm]
            have := ih (d - 1) (by omega) (by omega) (by omega) (a + 1)
            rw [show a + 1 + (d - 1) = a + d by omega] at this
            exact this
          have a2 : nb h (a + n) (a + n + 2) (a + d + n) = 0 := by
            rw [nb_per H, show a + n + 2 = a + 2 + n by omega, nb_per' H]
            refine nb_zero fun t h6 h7 => ?_
            have := ih (t - a) (by omega) (by omega) (by omega) a
            rw [show a + (t - a) = t by omega] at this
            exact this
          omega
  have p1 := (cut_edge H hm hn T (a := 0) (b := 1) (p := 3) (by omega) (Or.inr rfl) (by omega) (by omega)).1
  have a1 : nb h 0 (1 + 1) 3 = 0 := by rw [nb_one]; exact h2 0
  have a2 : nb h 1 3 (0 + n) = 0 := nb_zero fun t h6 h7 => by
    have := key (t - 1) (by omega) (by omega) 1
    rw [show 1 + (t - 1) = t by omega] at this
    exact this
  omega
/-- Not all vertices have joined neighbours on the circle. -/
theorem not_all_short : ∃ v, h v (v + 2) = 0 := by
  refine Classical.byContradiction fun hc => ?_
  have h2 : ∀ v, h v (v + 2) = 1 := fun v => by
    rcases bit_cases (H.le v (v + 2)) with h1 | h1
    · exact absurd ⟨v, h1⟩ hc
    · exact h1
  have key : ∀ e, nb h (e + 1) (e + m + 2) (e + 1 + n) + 1 ≤ nb h (e + 2) (e + m + 3) (e + 2 + n) := by
    intro e
    have p1 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := e + m + 2) (by omega) (Or.inr rfl) (by omega) (by omega)).2
    have p2 := (cut_edge H hm hn T (a := e) (b := e + 2) (p := e + m + 2) (by omega) (Or.inl (h2 e)) (by omega) (by omega)).1
    have a1 : nb h e (e + 1 + 1) (e + m + 2) = 1 + nb h e (e + 2 + 1) (e + m + 2) := by rw [nb_add (r := e + 2 + 1) (by omega) (by omega), nb_one, h2]
    have a2 : 1 ≤ nb h (e + 1) (e + m + 2) (e + n) := by
      refine nb_pos (t := e + n - 1) (by omega) (by omega) ?_
      have := h2 (e + n - 1)
      rw [show e + n - 1 + 2 = e + 1 + n by omega, H.per', H.symm] at this
      exact this
    have a3 : nb h (e + 1) (e + m + 2) (e + 1 + n) = nb h (e + 1) (e + m + 2) (e + n) := by
      rw [show e + 1 + n = e + n + 1 by omega, nb_add (r := e + n) (by omega) (by omega), nb_one, H.prev (by omega)]; rfl
    have a4 : nb h (e + 2) (e + m + 2) (e + 2 + n) = nb h (e + 2) (e + m + 2) (e + n) + 1 := by
      rw [nb_add (r := e + n) (by omega) (by omega), nb_add (p := e + n) (r := e + n + 1) (by omega) (by omega), show e + 2 + n = e + n + 1 + 1 by omega, nb_one, nb_one,
        H.prev (a := e + 2) (t := e + n + 1) (by omega), H.per', H.symm, h2]
    have a5 : nb h (e + 2) (e + m + 2) (e + 2 + n) = h (e + 2) (e + m + 2) + nb h (e + 2) (e + m + 3) (e + 2 + n) := by
      rw [nb_add (r := e + m + 3) (by omega) (by omega)]; congr 1; exact nb_one _ _
    have a6 := H.le (e + 2) (e + m + 2)
    omega
  have grow : ∀ i, nb h 1 (m + 2) (1 + n) + i ≤ nb h (1 + i) (m + 2 + i) (1 + i + n) := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have := key i
      rw [show i + 1 = 1 + i by omega, show i + m + 2 = m + 2 + i by omega, show i + 2 = 1 + (i + 1) by omega, show i + m + 3 = m + 2 + (i + 1) by omega] at this
      omega
  have h3 := grow n
  rw [nb_per H, nb_per' H] at h3
  omega
/-- There is a vertex `e + 1` whose neighbours on the circle are not joined, while those of `e + 2` are joined. -/
theorem exists_boundary : ∃ e, 2 * n ≤ e ∧ h e (e + 2) = 0 ∧ h (e + 1) (e + 3) = 1 := by
  obtain ⟨v, hv⟩ := exists_short H hm hn T
  obtain ⟨w, hw⟩ := not_all_short H hm hn T
  refine Classical.byContradiction fun hc => ?_
  have up : ∀ (a i : Nat), h (a + i * n) (a + i * n + 2) = h a (a + 2) := by
    intro a i
    induction i with
    | zero => rw [Nat.zero_mul]; rfl
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, show a + i * n + n + 2 = a + i * n + 2 + n by omega, H.per, H.per']
      exact ih
  have h1 : ∀ i, h (w + 2 * n + i) (w + 2 * n + i + 2) = 0 := by
    intro i
    induction i with
    | zero => have := up w 2; rw [hw] at this; exact this
    | succ i ih =>
      rcases bit_cases (H.le (w + 2 * n + (i + 1)) (w + 2 * n + (i + 1) + 2)) with h2 | h2
      · exact h2
      · exact absurd ⟨w + 2 * n + i, by omega, ih, h2⟩ hc
  have h2 := up v (w + 2)
  have h3 : w ≤ w * n := Nat.le_mul_of_pos_right w (by omega)
  have h4 := h1 (v + (w + 2) * n - (w + 2 * n))
  have h5 : (w + 2) * n = w * n + 2 * n := Nat.add_mul _ _ _
  rw [show w + 2 * n + (v + (w + 2) * n - (w + 2 * n)) = v + (w + 2) * n by omega, h2, hv] at h4
  omega
/-- Two vertices `a` and `b` such that `b` is the last neighbour of `a` in one direction and `a` is the last neighbour of `b` in the other direction. -/
theorem exists_first : ∃ a b, 2 * n ≤ a ∧ a + m + 1 ≤ b ∧ b ≤ a + m + 2 ∧ b + 2 ≤ a + n ∧ h a b = 1 ∧ (∀ t, b < t → t < a + n → h a t = 0) ∧ ∀ t, a < t → t < b → h b t = 0 := by
  obtain ⟨e, he, h0, h1⟩ := exists_boundary H hm hn T
  -- the last neighbour of `a = e + 1`
  have a1 := nb_pos (h := h) (a := e + 1) (p := e + 3) (q := e + 1 + n) (t := e + 3) (by omega) (by omega) h1
  obtain ⟨b, b1, b2, b3, b4⟩ := last_one (h := h) (a := e + 1) (p := e + 3) (e + 1 + n - (e + 3)) (e + 1 + n) (by omega) (by omega) (H.le _)
  have b5 : b + 1 ≠ e + 1 + n := fun h2 => by have := H.prev h2; omega
  -- `a` has at least `m` neighbours
  have p1 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := e + 3) (by omega) (Or.inr rfl) (by omega) (by omega)).1
  have a2 : nb h e (e + 1 + 1) (e + 3) = 0 := by rw [show e + 3 = e + 1 + 1 + 1 by omega, nb_one]; exact h0
  -- they are consecutive
  have full : ∀ t, e + 3 ≤ t → t ≤ b → h (e + 1) t = 1 := by
    intro t0 h2 h3
    rcases bit_cases (H.le (e + 1) t0) with h4 | h4
    · exfalso
      have c0 : t0 ≠ e + 3 := by rintro rfl; omega
      have c0' : t0 ≠ b := by rintro rfl; omega
      have n1 := nb_pos (h := h) (a := e + 1) (p := t0 + 1) (q := b + 1) (t := b) (by omega) (by omega) b3
      have n2 := nb_pos (h := h) (a := e + 1) (p := e + 3) (q := t0) (t := e + 3) (by omega) (by omega) h1
      obtain ⟨c, c1, c2, c3, c4⟩ := first_one (h := h) (a := e + 1) (q := b + 1) (b + 1 - (t0 + 1)) (t0 + 1) (by omega) (by omega) (H.le _)
      obtain ⟨d, d1, d2, d3, d4⟩ := last_one (h := h) (a := e + 1) (p := e + 3) (t0 - (e + 3)) t0 (by omega) (by omega) (H.le _)
      have z : ∀ t, d < t → t < c → h (e + 1) t = 0 := fun t h5 h6 => by
        rcases (by omega : t < t0 ∨ t = t0 ∨ t0 < t) with h7 | h7 | h7
        · exact d4 t h5 h7
        · rw [h7]; exact h4
        · exact c4 t (by omega) h6
      have g := (gap H hm hn T (a := e + 1) (b := d) (c := c) (by omega) (by omega) (by omega) d3 c3 z).2
      have n3 : nb h (e + 1) (e + 3) (e + n) = nb h (e + 1) (e + 3) (d + 1) + (nb h (e + 1) (d + 1) c + nb h (e + 1) c (e + n)) := by
        rw [nb_add (r := d + 1) (by omega) (by omega), nb_add (p := d + 1) (r := c) (by omega) (by omega)]
      have n4 : nb h (e + 1) (d + 1) c = 0 := nb_zero fun t h5 h6 => z t (by omega) h6
      have n5 := nb_le H (e + 1) (e + 3) (d + 1)
      have n6 := nb_le H (e + 1) c (e + n)
      omega
    · exact h4
  have a3 : nb h (e + 1) (e + 3) (e + n) = b - e - 2 := by
    rw [nb_add (r := b + 1) (by omega) (by omega), nb_full fun t h2 h3 => full t h2 (by omega), nb_zero fun t h2 h3 => b4 t (by omega) (by omega)]; omega
  have low : e + 1 + m + 1 ≤ b := by omega
  -- there are at most `m + 1` neighbours
  have up : b ≤ e + 1 + m + 2 := by
    refine Classical.byContradiction fun hc => ?_
    have q1 := (cut_edge H hm hn T (a := e + 1) (b := e + 1 + 1) (p := e + m + 3) (by omega) (Or.inr rfl) (by omega) (by omega)).2
    have c1 : nb h (e + 1) (e + 1 + 1 + 1) (e + m + 3) = m := by rw [nb_full fun t h2 h3 => full t (by omega) (by omega)]; omega
    have c2 : nb h (e + 1 + 1) (e + m + 3) (e + 1 + n) = nb h (e + 2) (e + m + 3) (e + n) + h (e + 2) (e + n) := by
      rw [show e + 1 + n = e + n + 1 by omega, nb_add (r := e + n) (by omega) (by omega), nb_one]
    have q2 := (cut_two H hm hn T (a := e) (p := e + m + 3) h0 (by omega) (by omega)).1
    have q3 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := e + m + 3) (by omega) (Or.inr rfl) (by omega) (by omega)).2
    have c3 : nb h e (e + 1 + 1) (e + m + 3) = nb h e (e + 3) (e + m + 3) := by rw [nb_add (r := e + 1 + 1 + 1) (by omega) (by omega), nb_one, h0]; exact Nat.zero_add _
    have c4 : 2 ≤ nb h (e + 1) (e + m + 3) (e + n) := by
      rw [nb_add (r := e + m + 5) (by omega) (by omega), nb_full (q := e + m + 5) fun t h2 h3 => full t (by omega) (by omega)]; omega
    omega
  -- `b` is not joined to `a + 1`
  have a4 : h (e + 2) b = 0 := by
    rcases (by omega : b = e + 1 + m + 2 ∨ b = e + 1 + m + 1) with h2 | h2
    · have q1 := (cut_edge H hm hn T (a := e + 1) (b := e + 1 + 1) (p := b) (by omega) (Or.inr rfl) (by omega) (by omega)).2
      have c1 : nb h (e + 1) (e + 1 + 1 + 1) b = m := by rw [nb_full fun t h2 h3 => full t (by omega) (by omega)]; omega
      have c2 : nb h (e + 1 + 1) b (e + 1 + n) = 0 := by omega
      exact of_nb_zero c2 (Nat.le_refl b) (by omega)
    · have r1 := (cut_edge H hm hn T (a := e) (b := e + 1) (p := b + 1) (by omega) (Or.inr rfl) (by omega) (by omega)).1
      have c1 : nb h (e + 1) (b + 1) (e + n) = 0 := nb_zero fun t h3 h4 => b4 t (by omega) (by omega)
      have c2 : nb h e (e + 1 + 1) (b + 1) = nb h e (e + 3) b + h e b := by
        rw [nb_add (r := e + 1 + 1 + 1) (by omega) (by omega), nb_one, h0, Nat.zero_add, nb_add (r := b) (by omega) (by omega), nb_one]
      have c3 := H.le e b
      have c4 := nb_le H e (e + 3) b
      have r2 := (cut_two H hm hn T (a := e) (p := b) h0 (by omega) (by omega)).2
      have c5 : nb h (e + 2) b (e + n) = 0 := by omega
      exact of_nb_zero c5 (Nat.le_refl b) (by omega)
  refine ⟨e + 1, b, by omega, low, up, by omega, b3, b4, fun t h2 h3 => ?_⟩
  rcases bit_cases (H.le b t) with h4 | h4
  · exact h4
  · exfalso
    have n1 := nb_pos (h := h) (a := b) (p := e + 2) (q := b) (t := t) (by omega) h3 h4
    obtain ⟨c, c1, c2, c3, c4⟩ := first_one (h := h) (a := b) (q := b) (b - (e + 2)) (e + 2) (by omega) (by omega) (H.le _)
    have c5 : c ≠ e + 2 := by rintro rfl; rw [H.symm] at c3; omega
    have c6 : c + 1 ≠ b := by rintro rfl; rw [H.symm, H.next] at c3; omega
    have g := (gap H hm hn T (a := b) (b := e + 1 + n) (c := c + n) (by omega) (by omega) (by omega) (by rw [H.per', H.symm]; exact b3) (by rw [H.per']; exact c3) fun t h5 h6 => by
      have := c4 (t - n) (by omega) (by omega)
      rw [← H.per', show t - n + n = t by omega] at this
      exact this).2
    omega

/-! ## All edges of `m + 1` consecutive classes -/
theorem classes {a b : Nat} (ha : n ≤ a) (h1 : a + m + 1 ≤ b) (h2 : b ≤ a + m + 2) (h3 : b + 2 ≤ a + n) (hb : h a b = 1) (h0 : ∀ t, b < t → t < a + n → h a t = 0)
    (h0' : ∀ t, a < t → t < b → h b t = 0) {i u v : Nat} (hi : i ≤ m) (e : u + v + i = a + b) (h4 : u + 2 ≤ v) (h5 : v + 2 ≤ u + n) : h u v = 1 := by
  have hb' : h b (a + n) = 1 := by rw [H.per', H.symm]; exact hb
  have h0n : ∀ t, a + n < t → t < b + n → h b t = 0 := fun t h6 h7 => by
    have := h0' (t - n) (by omega) (by omega)
    rw [← H.per', show t - n + n = t by omega] at this
    exact this
  rcases (by omega : a ≤ u ∨ u + i ≤ a ∨ (u < a ∧ a < u + i)) with h6 | h6 | h6
  · obtain ⟨t, rfl⟩ : ∃ t, u = a + t := ⟨u - a, by omega⟩
    obtain ⟨s1, s2⟩ := steps H hm hn T (a := b) (b := a + n) (by omega) hb' h0n (by omega) t (by omega) (by omega)
    rcases Nat.eq_zero_or_pos i with h7 | h7
    · rw [show a + n + t = a + t + n by omega, H.per', H.symm, show b - t = v by omega] at s1
      exact s1
    · have c := column H hm hn T (a := b - t) (b := a + n + t) (i := i) (by omega) s1 s2 h7 hi (by omega)
      rw [show a + n + t = a + t + n by omega, H.per, show b - t + n - i = v + n by omega, H.per'] at c
      exact c
  · obtain ⟨j, hj⟩ : ∃ j, a = u + i + j := ⟨a - (u + i), by omega⟩
    obtain ⟨s1, s2⟩ := steps H hm hn T (a := a) (b := b) (by omega) hb h0 (by omega) j (by omega) (by omega)
    rcases Nat.eq_zero_or_pos i with h7 | h7
    · rw [show a - j = u by omega, show b + j = v by omega] at s1
      exact s1
    · have c := column H hm hn T (a := a - j) (b := b + j) (i := i) (by omega) s1 s2 h7 hi (by omega)
      rw [show b + j = v by omega, show a - j + n - i = u + n by omega, H.per', H.symm] at c
      exact c
  · rcases Nat.lt_or_ge (a + n) (b + (a - u) + 2) with h7 | h7
    · -- the edge between the two neighbours of `b`
      have e1 : v = b - 1 := by omega
      have e2 : u + n = b + 1 := by omega
      rw [H.symm, ← H.per', e1, e2]
      have p1 := (cut_edge H hm hn T (a := b - 1) (b := b) (p := b + 2) (by omega) (Or.inr (by omega)) (by omega) (by omega)).1
      have a1 : nb h (b - 1) (b + 1) (b + 2) = h (b - 1) (b + 1) := nb_one _ _
      have a2 := H.le (b - 1) (b + 1)
      have a3 : nb h b (b + 2) (b - 1 + n) = nb h b (b + 2) (a + n + 1) + nb h b (a + n + 1) (b - 1 + n) := nb_add (by omega) (by omega)
      have a4 : nb h b (a + n + 1) (b - 1 + n) = 0 := nb_zero fun t h8 h9 => h0n t (by omega) (by omega)
      have a5 := nb_le H b (b + 2) (a + n + 1)
      omega
    · have c := corner H hm hn T (a := a) (b := b) (i := i - (a - u)) (j := a - u) (by omega) hb h0 h0' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [show a - (a - u) = u by omega, show b - (i - (a - u)) = v by omega] at c
      exact c
/-- the edges of `m + 1` consecutive classes belong to the page -/
theorem exists_classes : ∃ t, ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → (u + v + t) % n < m + 1 → h u v = 1 := by
  obtain ⟨a, b, a1, a2, a3, a4, a5, a6, a7⟩ := exists_first H hm hn T
  -- `a + b + t` is `m` modulo `n`
  refine ⟨m + (a + b) * (n - 1), fun u v h1 h2 h3 h4 => ?_⟩
  have e1 : (a + b) * (n - 1) + (a + b) = (a + b) * n := by
    obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
  have hd := Nat.div_add_mod (u + v + (m + (a + b) * (n - 1))) n
  generalize (u + v + (m + (a + b) * (n - 1))) % n = r at *
  generalize (u + v + (m + (a + b) * (n - 1))) / n = w at *
  generalize hs : a + b = s at *
  -- the difference of the sums is a multiple of `n`
  have e2 : u + v + (m - r) + s * n = n * w + s := by omega
  have e3 : w ≤ s := by
    rcases Nat.lt_or_ge s w with h5 | h5
    · have h6 : n * (s + 1) ≤ n * w := Nat.mul_le_mul_left n h5
      rw [Nat.mul_succ, Nat.mul_comm n s] at h6
      omega
    · exact h5
  obtain ⟨d, rfl⟩ : ∃ d, s = w + d := ⟨s - w, by omega⟩
  have e4 : u + v + (m - r) + d * n = a + b := by
    rw [Nat.add_mul, Nat.mul_comm w n] at e2; omega
  -- shift the edge to the sum `a + b - (m - r)`
  have move : ∀ (d u v : Nat), u + 2 ≤ v → v + 2 ≤ u + n → ∃ u' v', u' + 2 ≤ v' ∧ v' + 2 ≤ u' + n ∧ u' + v' = u + v + d * n ∧ h u' v' = h u v := by
    intro d
    induction d with
    | zero => intro u v h1 h2; exact ⟨u, v, h1, h2, by omega, rfl⟩
    | succ d ih =>
      intro u v h1 h2
      obtain ⟨u', v', b1, b2, b3, b4⟩ := ih v (u + n) h2 (by omega)
      exact ⟨u', v', b1, b2, by rw [Nat.succ_mul]; omega, by rw [b4, H.per', H.symm]⟩
  obtain ⟨u', v', b1, b2, b3, b4⟩ := move d u v h1 h2
  rw [← b4]
  exact classes H hm hn T (by omega) a2 a3 a4 a5 a6 a7 (i := m - r) (by omega) (by omega) b1 b2
end
end KPageCrossing
