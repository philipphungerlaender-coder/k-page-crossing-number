import KPageCrossing.ThreeStab
/-! Three pages and `n = 3 m + 1`: a drawing that is not sorted has no symmetries. -/
namespace KPageCrossing

theorem col_res {n k : Nat} (h0 : 0 < n) (D : BookDrawing n k) {x y x' y' : Nat} (h1 : x % n = x' % n) (h2 : y % n = y' % n) : D.col h0 x y = D.col h0 x' y' := by
  unfold BookDrawing.col; simp only [h1, h2]
theorem samePages_of_col {n k : Nat} (h0 : 0 < n) {D D' : BookDrawing n k} (h : ∀ x y x' y', x + 2 ≤ y → y + 2 ≤ x + n → x' + 2 ≤ y' → y' + 2 ≤ x' + n → (D.col h0 x y = D.col h0 x' y' ↔ D'.col h0 x y = D'.col h0 x' y')) : SamePages D D' := by
  intro i j x y a1 a2 a3 a4
  have := h i.val j.val x.val y.val a1 a2 a3 a4
  simp only [BookDrawing.col_val] at this
  exact ⟨fun e => Fin.ext (this.1 (congrArg Fin.val e)), fun e => Fin.ext (this.2 (congrArg Fin.val e))⟩
theorem dg_rev (f : Nat → Nat) (n q : Nat) : dg (fun j => f (n - j)) n q = dg f n q := by
  unfold dg
  rw [← sumN_rev (fun x => if f (x + 2) = q then 1 else 0) (n - 3)]
  exact sumN_congr fun x hx => by rw [show n - 3 - 1 - x + 2 = n - (x + 2) by omega]

section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (h0 : 0 < n) {a t u y p : Nat} {k : TCode} (M : Moved n m a t u k y p) (hp : p < 3)
include hm hn M
theorem rots_moved : rots h0 (shift h0 (tdraw n m true t k) a ⟨p, hp⟩) (shift h0 (tdraw n m true t k) a ⟨p, hp⟩) = 1 := by
  refine cntN_one (a₀ := 0) h0 fun b hb => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := M.loose hm hn h0 hp
    have h2 : ¬ Tidy ((shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0) (a + b) := fun h3 => h1 ((h.tidy h0 (by omega) a).2 (by
      unfold Tidy at h3 ⊢
      simp only [pull_turn_col]
      rwa [show a + 1 + b = a + b + 1 by omega, show a + 3 + b = a + b + 3 by omega, show a + 4 + b = a + b + 4 by omega]))
    have h3 := Nat.mod_lt (a + b) h0
    have h4 : (a + b) % n = a := Classical.byContradiction fun h4 =>
      loose_unique (Or.inl ⟨rfl, hn, rfl⟩) hm h0 (M.colouring hm hn h0 hp) M.ha h3 (Ne.symm h4) h1 fun h5 => h2 ((tidy_mod h0 (Nat.mod_mod _ _)).1 h5)
    have := mod_cases a hb
    rw [Nat.mod_eq_of_lt M.ha] at this; omega
  · subst h
    intro i j x z _ _ _ _
    show _ ↔ (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).page (turn h0 0 i) (turn h0 0 j) = (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).page (turn h0 0 x) (turn h0 0 z)
    rw [turn_zero, turn_zero, turn_zero, turn_zero]
/-- a reflection that does not change the drawing also does not change the sorted drawing -/
theorem moved_mirr {s : Nat} (hs : s < n) (h : SamePages (shift h0 (tdraw n m true t k) a ⟨p, hp⟩) ((shift h0 (tdraw n m true t k) a ⟨p, hp⟩).pull (mirr h0 s))) :
    s = (2 * a + 4) % n ∧ SamePages (tdraw n m true t k) ((tdraw n m true t k).pull (mirr h0 s)) := by
  have h1 := M.loose hm hn h0 hp
  have C := M.colouring hm hn h0 hp
  obtain ⟨i, i1, _, i3, i4, i5, i6, _, _, i9⟩ := M.facts hm hn h0
  have hD : ∀ X Y, ¬ ((X % n = (a + 1) % n ∧ Y % n = (a + 3) % n) ∨ (X % n = (a + 3) % n ∧ Y % n = (a + 1) % n)) → (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0 X Y = (tdraw n m true t k).col h0 X Y := fun X Y hXY =>
    congrArg Fin.val (ite_eq_right fun h5 => hXY (h5.imp (fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩) fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩))
  have hp' := shift_col_short h0 (tdraw n m true t k) a ⟨p, hp⟩ (short_self a)
  have c : ∀ j, 2 ≤ j → j + 2 ≤ n → (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0 (a + 2) (a + 2 + j) = loc n m (k.Z n m) (k.B true) (k.A true) (m + y) j := fun j j1 j2 => by
    rw [shift_col h0 (by omega) _ a _ (by omega) (by omega) (not_short_at j1 j2), i9 j j1 j2]
  have hs' : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → ¬ short n a x y → (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0 x y = (tdraw n m true t k).col h0 x y := fun x y a1 a2 => shift_col h0 (by omega) _ a _ a1 a2
  have hl : ∀ j, loc n m (k.Z n m) (k.B true) (k.A true) (m + y) j < 3 := fun j => loc_lt _ _ _ _ _ _ _
  generalize shift h0 (tdraw n m true t k) a ⟨p, hp⟩ = D at *
  generalize tdraw n m true t k = D₀ at *
  generalize loc n m (k.Z n m) (k.B true) (k.A true) (m + y) = f at *
  obtain ⟨N, N1, N2⟩ := exists_big h0 s (a + 4)
  have ha := M.ha
  have e : ∀ (E : BookDrawing n 3) x y, x ≤ N → y ≤ N → (E.pull (mirr h0 s)).col h0 x y = E.col h0 (N - x) (N - y) := fun E x y x1 y1 => by
    rw [pull_mirr_col]; exact col_res h0 E (mir_mod h0 N1 x1) (mir_mod h0 N1 y1)
  -- the vertex
  have h2 : ¬ Tidy (D.col h0) (N - (a + 4)) := fun h3 => h1 ((h.tidy h0 (by omega) a).2 (by
    unfold Tidy at h3 ⊢
    rw [e D _ _ (by omega) (by omega), e D _ _ (by omega) (by omega), e D _ _ (by omega) (by omega), (D.circle h0).symm (N - (a + 1)), (D.circle h0).symm (N - a), (D.circle h0).symm (N - (a + 1)) (N - (a + 4))]
    rw [show N - (a + 4) + 1 = N - (a + 3) by omega, show N - (a + 4) + 3 = N - (a + 1) by omega, show N - (a + 4) + 4 = N - a by omega] at h3
    exact h3.symm))
  have h3 := Nat.mod_lt (N - (a + 4)) h0
  have h4 : (N - (a + 4)) % n = a := Classical.byContradiction fun h4 =>
    loose_unique (Or.inl ⟨rfl, hn, rfl⟩) hm h0 C ha h3 (Ne.symm h4) h1 fun h5 => h2 ((tidy_mod h0 (Nat.mod_mod _ _)).1 h5)
  have h5 : N % n = (2 * a + 4) % n := by
    have h6 : (N - (a + 4) + (a + 4)) % n = (a + (a + 4)) % n := by rw [Nat.add_mod, h4, Nat.add_mod_mod]
    rwa [Nat.sub_add_cancel (by omega), show a + (a + 4) = 2 * a + 4 by omega] at h6
  have es : s = (2 * a + 4) % n := by rw [← h5, N1, Nat.mod_eq_of_lt hs]
  refine ⟨es, ?_⟩
  -- the residues of the images
  have r : ∀ x x' d, x ≤ N → x + x' = 2 * a + 4 + d * n → (N - x) % n = x' % n := fun x x' d x1 x2 => by
    refine cancel_mod (s := x) ?_
    rw [Nat.sub_add_cancel x1, h5, Nat.add_comm x' x, x2, Nat.add_mul_mod_self_right]
  have m1 : ∀ E : BookDrawing n 3, (E.pull (mirr h0 s)).col h0 (a + 1) (a + 3) = E.col h0 (a + 1) (a + 3) := fun E => by
    rw [e E _ _ (by omega) (by omega), col_res h0 E (r (a + 1) (a + 3) 0 (by omega) (by omega)) (r (a + 3) (a + 1) 0 (by omega) (by omega)), (E.circle h0).symm]
  have m2 : ∀ j, 2 ≤ j → j + 2 ≤ n → (D.pull (mirr h0 s)).col h0 (a + 2) (a + 2 + j) = f (n - j) := fun j j1 j2 => by
    rw [e D _ _ (by omega) (by omega), col_res h0 D (r (a + 2) (a + 2) 0 (by omega) (by omega)) (r (a + 2 + j) (a + 2 + (n - j)) 1 (by omega) (by omega)), c _ (by omega) (by omega)]
  have F1 : ∀ j j', 2 ≤ j → j + 2 ≤ n → 2 ≤ j' → j' + 2 ≤ n → (f j = f j' ↔ f (n - j) = f (n - j')) := fun j j' j1 j2 j3 j4 => by
    rw [← c j j1 j2, ← c j' j3 j4, h.col h0 (by omega) (by omega) (by omega) (by omega), m2 j j1 j2, m2 j' j3 j4]
  have F2 : ∀ j, 2 ≤ j → j + 2 ≤ n → (f j = p ↔ f (n - j) = p) := fun j j1 j2 => by
    have := h.col h0 (show a + 2 + 2 ≤ a + 2 + j by omega) (by omega) (show a + 1 + 2 ≤ a + 3 by omega) (by omega)
    rwa [m1, hp', c j j1 j2, m2 j j1 j2] at this
  have F3 : ∀ j, 2 ≤ j → j + 2 ≤ n → f j = i → f (n - j) = i := by
    intro j j1 j2 j3
    refine Classical.byContradiction fun j4 => ?_
    have j5 : f (n - j) ≠ p := fun j5 => i3 (j3.symm.trans ((F2 j j1 j2).2 j5))
    have d1 : dg f n i = dg f n (f (n - j)) := (dg_congr fun j' j6 j7 => by rw [← F1 j' j j6 j7 j1 j2, j3]).trans (dg_rev f n _)
    have d2 := dg_sum (n := n) (f := f) fun j _ _ => hl j
    have d3 := hl (n - j)
    generalize f (n - j) = q at *
    have d4 : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (p = 0 ∨ p = 1 ∨ p = 2) ∧ (q = 0 ∨ q = 1 ∨ q = 2) := by omega
    clear r e hs' hD
    obtain ⟨e1, e2, e3⟩ := d4
    rcases e1 with rfl | rfl | rfl <;> rcases e2 with rfl | rfl | rfl <;> rcases e3 with rfl | rfl | rfl <;> first | exact absurd rfl i3 | exact absurd rfl j4 | exact absurd rfl j5 | omega
  obtain ⟨j₀, k1, k2, k3⟩ := dg_pos (f := f) (n := n) (i := i) (by omega) (by omega)
  -- the pages of the two sorted drawings
  have s1 : ∀ x y, short n a x y → D₀.col h0 x y = i ∧ (D₀.pull (mirr h0 s)).col h0 x y = i := fun x y sh => ⟨(col_short h0 D₀ sh).trans i4, ((col_short h0 _ sh).trans (m1 D₀)).trans i4⟩
  have s2 : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → ¬ short n a x y → D₀.col h0 x y = D.col h0 x y ∧ (D₀.pull (mirr h0 s)).col h0 x y = (D.pull (mirr h0 s)).col h0 x y := fun x y x1 x2 sh => by
    refine ⟨(hs' x y x1 x2 sh).symm, ?_⟩
    rw [pull_mirr_col, pull_mirr_col]
    refine (hD _ _ fun h6 => sh ?_).symm
    have b1 : ∀ z, (mir n s z + z) % n = (2 * a + 4) % n := fun z => by rw [mir_add h0, Nat.add_mul_mod_self_right, es, Nat.mod_mod]
    have b2 : ∀ z w w', mir n s z % n = w % n → w + w' = 2 * a + 4 → z % n = w' % n := fun z w w' h7 h8 => by
      have h9 := b1 z
      rw [Nat.add_mod, h7, ← Nat.add_mod, ← h8, Nat.add_comm w z, Nat.add_comm w w'] at h9
      exact cancel_mod h9
    rcases h6 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · have c1 := b2 x _ (a + 3) h6 (by omega)
      have c2 := b2 y _ (a + 1) h7 (by omega)
      right
      refine ⟨c2, ?_⟩
      have c3 : (x + (y - x)) % n = (a + 1) % n := by rw [show x + (y - x) = y by omega]; exact c2
      have c4 := mod_cases (n := n) (a + 1) (d := 2) (by omega)
      have c5 := mod_cases (n := n) x (d := y - x) (by omega)
      rw [show a + 1 + 2 = a + 3 by omega] at c4
      have := Nat.mod_lt (a + 1) h0
      omega
    · have c1 := b2 x _ (a + 1) h6 (by omega)
      have c2 := b2 y _ (a + 3) h7 (by omega)
      left
      refine ⟨c1, ?_⟩
      have c3 : (x + (y - x)) % n = (a + 3) % n := by rw [show x + (y - x) = y by omega]; exact c2
      have c4 := mod_cases (n := n) (a + 1) (d := 2) (by omega)
      have c5 := mod_cases (n := n) x (d := y - x) (by omega)
      rw [show a + 1 + 2 = a + 3 by omega] at c4
      have := Nat.mod_lt (a + 1) h0
      omega
  have s3 : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → (D.col h0 x y = i ↔ (D.pull (mirr h0 s)).col h0 x y = i) := fun x y x1 x2 => by
    have := h.col h0 x1 x2 (show a + 2 + 2 ≤ a + 2 + j₀ by omega) (by omega)
    rwa [c j₀ k1 k2, m2 j₀ k1 k2, k3, F3 j₀ k1 k2 k3] at this
  refine samePages_of_col h0 fun x y x' y' a1 a2 a3 a4 => ?_
  by_cases g1 : short n a x y <;> by_cases g2 : short n a x' y'
  · rw [(s1 _ _ g1).1, (s1 _ _ g1).2, (s1 _ _ g2).1, (s1 _ _ g2).2]
  · rw [(s1 _ _ g1).1, (s1 _ _ g1).2, (s2 _ _ a3 a4 g2).1, (s2 _ _ a3 a4 g2).2]
    exact ⟨fun h => ((s3 _ _ a3 a4).1 h.symm).symm, fun h => ((s3 _ _ a3 a4).2 h.symm).symm⟩
  · rw [(s1 _ _ g2).1, (s1 _ _ g2).2, (s2 _ _ a1 a2 g1).1, (s2 _ _ a1 a2 g1).2]
    exact s3 _ _ a1 a2
  · rw [(s2 _ _ a1 a2 g1).1, (s2 _ _ a1 a2 g1).2, (s2 _ _ a3 a4 g2).1, (s2 _ _ a3 a4 g2).2]
    exact h.col h0 a1 a2 a3 a4
theorem refs_moved : refs h0 (shift h0 (tdraw n m true t k) a ⟨p, hp⟩) (shift h0 (tdraw n m true t k) a ⟨p, hp⟩) = 0 := by
  refine cntN_zero fun s hs h => ?_
  obtain ⟨es, h1⟩ := moved_mirr hm hn h0 M hp hs h
  have hs' : (true = true ∧ n = 3 * m + 1 ∧ m = m) ∨ (true = false ∧ n = 3 * m + 2 ∧ m = m + 1) := Or.inl ⟨rfl, hn, rfl⟩
  have G := code_good (by omega) (by omega) M.hk
  have ha := M.ha; have ht := M.ht; have b1 := M.spot.lo; have b2 := M.spot.hi
  have hpos := M.pos
  rw [Nat.mul_assoc] at hpos
  rw [tdraw_eq] at h1
  -- the position
  have e1 : ∃ w, 2 * a + 4 = s + w * n := ⟨(2 * a + 4) / n, by have := Nat.div_add_mod (2 * a + 4) n; rw [Nat.mul_comm n] at this; omega⟩
  obtain ⟨w, hw⟩ := e1
  have e2 : 2 * s + 2 * t + 2 * (w * n) = 4 * (u * n) + 2 * (m + y) := by omega
  have e3 : (m + y + t) % 2 = 0 := by omega
  -- multiples of `n`
  have tri : ∀ r c, 2 * s + 2 * t = r + 2 * c * n → r + 2 * ((c + w) * n) = 4 * (u * n) + 2 * (m + y) := fun r c hr => by
    rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 2 c n]; omega
  by_cases hW : k.W = []
  · have y1 : m ≤ y := Classical.byContradiction fun hy => by
      have : (!inW k (2 * m + y)) = false := M.spot.left (by omega)
      rw [inW_nil hW] at this; exact absurd this (by decide)
    have hX : ∃ x, 2 ≤ x ∧ x + 2 ≤ n ∧ (x + t) % 2 = 0 ∧ k.X n m x = true := ⟨m + y, by omega, by omega, e3, by
      have : (!k.X n m (m + y)) = false := M.spot.zero y1
      cases h2 : k.X n m (m + y)
      · rw [h2] at this; exact absurd this (by decide)
      · rfl⟩
    have h2 := ((mirr_sym_X hs' hm h0 ht G ((code_nil (by omega) (by omega) M.hk).1 hW) hX hs).1 h1).1
    have j1 : jump n m true = m := rfl
    rw [j1] at h2
    have h3 : ∃ c, 2 * s + 2 * t = m + 2 * c * n := by
      rcases h2 with h2 | h2 | h2
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    obtain ⟨c, h3⟩ := h3
    have h4 := tri _ _ h3
    have h5 := mul_tri (c + w) (2 * u) n
    rw [Nat.mul_assoc 2 u n] at h5
    omega
  · have h2 := (mirr_sym_W hs' hm h0 ht G (code_cons (by omega) (by omega) M.hk hW) hs).1 h1
    have h3 : ∃ c, 2 * s + 2 * t = n + 2 * c * n := by
      rcases h2.1 with h2 | h2 | h2
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    obtain ⟨c, h3⟩ := h3
    have h4 := tri _ _ h3
    have h5 := mul_tri (c + w) (2 * u) n
    rw [Nat.mul_assoc 2 u n] at h5
    have h6 : 2 * (m + y) = n := by omega
    have h7 := h2.2.x (m + y) (by omega) (by omega) e3
    rw [show n - (m + y) = m + y by omega] at h7
    cases h8 : k.X n m (m + y) <;> rw [h8] at h7 <;> exact absurd h7 (by decide)
end
end KPageCrossing
