import KPageCrossing.ThreeMoved
/-! Three pages and `n = 3 m + 1`: the drawings with the least possible number of crossings that are not sorted. -/
namespace KPageCrossing

theorem col_short {n k : Nat} (h0 : 0 < n) (D : BookDrawing n k) {a x y : Nat} (h : short n a x y) : D.col h0 x y = D.col h0 (a + 1) (a + 3) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold BookDrawing.col
    congr 2
    · exact Fin.ext h1
    · refine Fin.ext ?_
      show y % n = (a + 3) % n
      rw [h2, Nat.add_mod, h1, ← Nat.add_mod]
  · rw [(D.circle h0).symm]
    unfold BookDrawing.col
    congr 2
    · exact Fin.ext h1
    · refine Fin.ext ?_
      show x % n = (a + 3) % n
      rw [← Nat.add_mod_right x n, ← h2, Nat.add_mod, h1, ← Nat.add_mod]
/-- two multiples of `n` -/
theorem mul_tri (u u' n : Nat) : (u = u' ∧ u * n = u' * n) ∨ (u' = u + 1 ∧ u' * n = u * n + n) ∨ u * n + 2 * n ≤ u' * n ∨ (u = u' + 1 ∧ u * n = u' * n + n) ∨ u' * n + 2 * n ≤ u * n := by
  rcases (by omega : u = u' ∨ u' = u + 1 ∨ u + 2 ≤ u' ∨ u = u' + 1 ∨ u' + 2 ≤ u) with h | h | h | h | h
  · exact Or.inl ⟨h, by rw [h]⟩
  · exact Or.inr (Or.inl ⟨h, by rw [h, Nat.succ_mul]⟩)
  · exact Or.inr (Or.inr (Or.inl (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right n h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by rw [h, Nat.succ_mul]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right n h))))
/-- the data of a drawing that is not sorted -/
structure Moved (n m a t u : Nat) (k : TCode) (y p : Nat) : Prop where
  ha : a < n
  ht : t < 2 * n
  hk : k ∈ tcodes n m t
  pos : 2 * (a + 2) + t = 2 * u * n + (m + y)
  spot : Spot m (k.Z n m) (k.B true) (k.A true) y p

theorem Perm3.id : Perm3 id := ⟨fun _ h => h, fun _ _ _ _ h => h⟩
section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (h0 : 0 < n)
include hm hn
theorem tdraw_colouring {t : Nat} {k : TCode} (hk : k ∈ tcodes n m t) : Colouring ((tdraw n m true t k).col h0) ((tdraw n m true t k).leaf h0) n 3 m :=
  (optimal_iff_colouring (k := 3) (by decide) (by omega) (by omega) (by omega) _ (fun _ => rfl) h0).1 (tdraw_optimal (Or.inl ⟨rfl, hn, rfl⟩) (by omega) hk)
theorem tdraw_col (t : Nat) (k : TCode) {x y : Nat} (a1 : x + 2 ≤ y) (a2 : y + 2 ≤ x + n) : (tdraw n m true t k).col h0 x y = Num n m t (k.Z n m) (k.B true) (k.A true) x y % 3 := draw3_col h0 (by omega) (by omega) a1 a2
theorem tdraw_tidy (t : Nat) {k : TCode} (hk : k ∈ tcodes n m t) (a : Nat) : Tidy ((tdraw n m true t k).col h0) a :=
  (draw3_sorted t _ _ _ h0 (by omega) (by omega)).tidy ((tcode_valid (by omega) (by omega) hk true).width (Or.inl ⟨rfl, hn, rfl⟩) (by omega) t) (by omega) (by omega) a
variable {a t u y p : Nat} {k : TCode} (M : Moved n m a t u k y p)
include M
/-- the pages at the vertex `a + 2` -/
theorem Moved.facts : ∃ i, i < 3 ∧ p < 3 ∧ i ≠ p ∧ (tdraw n m true t k).col h0 (a + 1) (a + 3) = i ∧ dg (loc n m (k.Z n m) (k.B true) (k.A true) (m + y)) n i + 1 = m ∧ dg (loc n m (k.Z n m) (k.B true) (k.A true) (m + y)) n p + 1 = m ∧
    p ≠ (tdraw n m true t k).col h0 a (a + 3) ∧ p ≠ (tdraw n m true t k).col h0 (a + 1) (a + 4) ∧ ∀ j, 2 ≤ j → j + 2 ≤ n → (tdraw n m true t k).col h0 (a + 2) (a + 2 + j) = loc n m (k.Z n m) (k.B true) (k.A true) (m + y) j := by
  have V := tcode_valid (by omega) (by omega) M.hk true
  obtain ⟨i, i1, i2, i3, i4, i5, i6, i7, i8⟩ := M.spot.degrees hm hn V
  have b1 := M.spot.hi
  have e : (tdraw n m true t k).col h0 (a + 1) (a + 3) = i := by
    rw [tdraw_col hm hn h0 t k (by omega) (by omega), Num_even _ _ _ (u := u) (c := m + y) (by omega) (by have := M.pos; omega), show a + 3 - (a + 1) = 2 by omega]; exact i4
  have f : ∀ j, 2 ≤ j → j + 2 ≤ n → (tdraw n m true t k).col h0 (a + 2) (a + 2 + j) = loc n m (k.Z n m) (k.B true) (k.A true) (m + y) j := fun j j1 j2 => by
    rw [tdraw_col hm hn h0 t k (by omega) (by omega), Num_loc _ _ _ M.pos (by omega) j2]
  obtain ⟨le, ge⟩ := poles h0 hm (by omega) (tdraw_colouring hm hn h0 M.hk) Perm3.id i1 e (f := loc n m (k.Z n m) (k.B true) (k.A true) (m + y)) fun j j1 j2 => ⟨loc_lt _ _ _ _ _ _ _, f j j1 j2⟩
  have ge := ge p i2 (Ne.symm i3)
  refine ⟨i, i1, i2, i3, e, by omega, by omega, ?_, ?_, f⟩
  · rw [tdraw_col hm hn h0 t k (by omega) (by omega), Num_nbl _ _ _ (by omega) (by omega) M.pos (by omega)]; exact i7
  · rw [tdraw_col hm hn h0 t k (by omega) (by omega), Num_nbr _ _ _ (by omega) M.pos (by omega)]; exact i8
theorem Moved.colouring (hp : p < 3) : Colouring ((shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0) ((shift h0 (tdraw n m true t k) a ⟨p, hp⟩).leaf h0) n 3 m := by
  obtain ⟨i, i1, i2, i3, i4, i5, i6, _, _, i9⟩ := M.facts hm hn h0
  have C := tdraw_colouring hm hn h0 M.hk
  refine Move.colouring (D := tdraw n m true t k) h0 (by omega) (by omega) (by omega) ⟨⟨(a + 1) % n, Nat.mod_lt _ h0⟩, ⟨(a + 2) % n, Nat.mod_lt _ h0⟩, ⟨(a + 3) % n, Nat.mod_lt _ h0⟩, Nat.mod_add_mod _ _ _, Nat.mod_add_mod _ _ _, ?_, ?_, shift_agree h0 _ a _⟩ C
  · intro e
    have e1 : (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0 (a + 1) (a + 3) = (tdraw n m true t k).col h0 (a + 1) (a + 3) := congrArg Fin.val e
    rw [shift_col_short h0 _ a _ (short_self a), i4] at e1
    exact i3 e1.symm
  · have key : ∀ q : Fin 3, (tdraw n m true t k).deg ⟨(a + 2) % n, Nat.mod_lt _ h0⟩ q = dg (loc n m (k.Z n m) (k.B true) (k.A true) (m + y)) n q.val := fun q => by
      rw [BookDrawing.deg_eq _ h0 (by omega) ⟨(a + 2) % n, Nat.mod_lt _ h0⟩ q (s := a + 1) rfl, show a + 1 + n = a + 2 + n - 1 by omega]
      exact nb_dg C (by omega) q.isLt fun j j1 j2 => by rw [i9 j j1 j2]
    rw [key, key]
    have e1 : ((tdraw n m true t k).page ⟨(a + 1) % n, Nat.mod_lt _ h0⟩ ⟨(a + 3) % n, Nat.mod_lt _ h0⟩).val = i := i4
    have e2 : ((shift h0 (tdraw n m true t k) a ⟨p, hp⟩).page ⟨(a + 1) % n, Nat.mod_lt _ h0⟩ ⟨(a + 3) % n, Nat.mod_lt _ h0⟩).val = p := shift_col_short h0 _ a _ (short_self a)
    rw [e1, e2]; omega
theorem Moved.optimal (hp : p < 3) : IsCrossingNumber n 3 (crossings (shift h0 (tdraw n m true t k) a ⟨p, hp⟩)) :=
  (optimal_iff_colouring (k := 3) (by decide) (by omega) (by omega) (by omega) _ (fun _ => rfl) h0).2 (M.colouring hm hn h0 hp)
theorem Moved.loose (hp : p < 3) : ¬ Tidy ((shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0) a := by
  obtain ⟨i, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := M.facts hm hn h0
  have s := short_cases (n := n) (a := a) (b := a) (by omega)
  unfold Tidy
  rw [shift_col_short h0 _ a _ (short_self a), shift_col h0 (by omega) _ a _ (by omega) (by omega) s.1, shift_col h0 (by omega) _ a _ (by omega) (by omega) s.2.1]
  exact fun h => h.elim i7 i8
/-- two such drawings with the same pages -/
theorem Moved.same (hp : p < 3) {a' t' u' y' p' : Nat} {k' : TCode} (M' : Moved n m a' t' u' k' y' p') (hp' : p' < 3) (h : SamePages (shift h0 (tdraw n m true t k) a ⟨p, hp⟩) (shift h0 (tdraw n m true t' k') a' ⟨p', hp'⟩)) :
    a = a' ∧ t = t' ∧ k = k' ∧ y = y' := by
  -- the vertex
  have ea : a = a' := by
    refine Classical.byContradiction fun h1 => ?_
    exact loose_unique (Or.inl ⟨rfl, hn, rfl⟩) hm h0 (M'.colouring hm hn h0 hp') M.ha M'.ha h1 (fun h2 => M.loose hm hn h0 hp ((h.tidy h0 (by omega) a).2 h2)) (M'.loose hm hn h0 hp')
  subst ea
  obtain ⟨i, i1, _, i3, i4, i5, i6, _, _, i9⟩ := M.facts hm hn h0
  obtain ⟨i', i1', _, i3', i4', i5', i6', _, _, i9'⟩ := M'.facts hm hn h0
  -- the permutation of the pages
  have ex : ∀ q, ∃ j, q < 3 → 2 ≤ j ∧ j + 2 ≤ n ∧ loc n m (k'.Z n m) (k'.B true) (k'.A true) (m + y') j = q := by
    intro q
    by_cases hq : q < 3
    · have C' := M'.colouring hm hn h0 hp'
      have hf : ∀ j, 2 ≤ j → j + 2 ≤ n → loc n m (k'.Z n m) (k'.B true) (k'.A true) (m + y') j < 3 ∧ (shift h0 (tdraw n m true t' k') a ⟨p', hp'⟩).col h0 (a + 2) (a + 2 + j) = loc n m (k'.Z n m) (k'.B true) (k'.A true) (m + y') j := fun j j1 j2 =>
        ⟨loc_lt _ _ _ _ _ _ _, by rw [shift_col h0 (by omega) _ a _ (by omega) (by omega) (not_short_at j1 j2), i9' j j1 j2]⟩
      obtain ⟨_, ge⟩ := poles h0 hm (by omega) C' Perm3.id hp' (shift_col_short h0 _ a _ (short_self a)) (f := loc n m (k'.Z n m) (k'.B true) (k'.A true) (m + y')) hf
      have : dg (loc n m (k'.Z n m) (k'.B true) (k'.A true) (m + y')) n q ≠ 0 := by
        by_cases e : q = p'
        · rw [e]; omega
        · have := ge q hq e; omega
      obtain ⟨j, j1, j2, j3⟩ := dg_pos (by omega) this
      exact ⟨j, fun _ => ⟨j1, j2, j3⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice ex
  have c : ∀ j, 2 ≤ j → j + 2 ≤ n → (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0 (a + 2) (a + 2 + j) = loc n m (k.Z n m) (k.B true) (k.A true) (m + y) j := fun j j1 j2 => by
    rw [shift_col h0 (by omega) _ a _ (by omega) (by omega) (not_short_at j1 j2), i9 j j1 j2]
  have c' : ∀ j, 2 ≤ j → j + 2 ≤ n → (shift h0 (tdraw n m true t' k') a ⟨p', hp'⟩).col h0 (a + 2) (a + 2 + j) = loc n m (k'.Z n m) (k'.B true) (k'.A true) (m + y') j := fun j j1 j2 => by
    rw [shift_col h0 (by omega) _ a _ (by omega) (by omega) (not_short_at j1 j2), i9' j j1 j2]
  have hρ : Perm3 fun q => loc n m (k.Z n m) (k.B true) (k.A true) (m + y) (g q) := ⟨fun q _ => loc_lt _ _ _ _ _ _ _, fun q r hq hr e => by
    obtain ⟨q1, q2, q3⟩ := hg q hq
    obtain ⟨r1, r2, r3⟩ := hg r hr
    have e : loc n m (k.Z n m) (k.B true) (k.A true) (m + y) (g q) = loc n m (k.Z n m) (k.B true) (k.A true) (m + y) (g r) := e
    rw [← c _ q1 q2, ← c _ r1 r2, h.col h0 (by omega) (by omega) (by omega) (by omega), c' _ q1 q2, c' _ r1 r2, q3, r3] at e
    exact e⟩
  have H : ∀ x z, x + 2 ≤ z → z + 2 ≤ x + n → (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0 x z = loc n m (k.Z n m) (k.B true) (k.A true) (m + y) (g ((shift h0 (tdraw n m true t' k') a ⟨p', hp'⟩).col h0 x z)) := fun x z a1 a2 => by
    obtain ⟨q1, q2, q3⟩ := hg _ ((shift h0 (tdraw n m true t' k') a ⟨p', hp'⟩).col_lt h0 x z)
    rw [← c _ q1 q2, h.col h0 a1 a2 (by omega) (by omega), c' _ q1 q2, q3]
  generalize hρ' : (fun q => loc n m (k.Z n m) (k.B true) (k.A true) (m + y) (g q)) = ρ at hρ
  have H : ∀ x z, x + 2 ≤ z → z + 2 ≤ x + n → (shift h0 (tdraw n m true t k) a ⟨p, hp⟩).col h0 x z = ρ ((shift h0 (tdraw n m true t' k') a ⟨p', hp'⟩).col h0 x z) := fun x z a1 a2 => by rw [H x z a1 a2, ← hρ']
  clear hρ' hg
  have ep : p = ρ p' := by
    have := H (a + 1) (a + 3) (by omega) (by omega)
    rw [shift_col_short h0 _ a _ (short_self a), shift_col_short h0 _ a _ (short_self a)] at this; exact this
  have ei : i = ρ i' := by
    refine Classical.byContradiction fun h1 => ?_
    have h2 : dg (loc n m (k.Z n m) (k.B true) (k.A true) (m + y)) n (ρ i') = dg (loc n m (k'.Z n m) (k'.B true) (k'.A true) (m + y')) n i' := dg_congr fun j j1 j2 => by
      rw [← c j j1 j2, H _ _ (by omega) (by omega), c' j j1 j2]
      exact ⟨fun e => hρ.inj _ _ (loc_lt _ _ _ _ _ _ _) i1' e, fun e => by rw [e]⟩
    have h3 : ρ i' ≠ p := fun e => i3' (hρ.inj _ _ i1' hp' (e.trans ep))
    have h4 := hρ.lt i' i1'
    have h5 := dg_sum (n := n) (f := loc n m (k.Z n m) (k.B true) (k.A true) (m + y)) fun j _ _ => loc_lt _ _ _ _ _ _ _
    generalize ρ i' = q at *
    have h6 : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (p = 0 ∨ p = 1 ∨ p = 2) ∧ (q = 0 ∨ q = 1 ∨ q = 2) := by omega
    obtain ⟨e1, e2, e3⟩ := h6
    rcases e1 with rfl | rfl | rfl <;> rcases e2 with rfl | rfl | rfl <;> rcases e3 with rfl | rfl | rfl <;> first | exact absurd rfl i3 | exact absurd rfl h1 | exact absurd rfl h3 | omega
  have same : SamePages (tdraw n m true t k) (tdraw n m true t' k') := SamePages.of_perm h0 hρ fun x z a1 a2 => by
    by_cases s : short n a x z
    · rw [col_short h0 _ s, col_short h0 _ s, i4, i4', ei]
    · have := H x z a1 a2
      rw [shift_col h0 (by omega) _ a _ a1 a2 s, shift_col h0 (by omega) _ a _ a1 a2 s] at this; exact this
  -- the positions
  have hs : (true = true ∧ n = 3 * m + 1 ∧ m = m) ∨ (true = false ∧ n = 3 * m + 2 ∧ m = m + 1) := Or.inl ⟨rfl, hn, rfl⟩
  have V := tcode_valid (by omega) (by omega) M.hk true
  have V' := tcode_valid (by omega) (by omega) M'.hk true
  obtain ⟨q, q', h4, h5, h6, h7⟩ := draw3_same hs (by omega) M.ht M'.ht V V' (tcode_begins (by omega) (by omega) M.hk true) (tcode_begins (by omega) (by omega) M'.hk true) same
  have e : t = t' ∧ y = y' ∧ q = q' := by
    have p1 := M.pos; have p2 := M'.pos
    rw [Nat.mul_assoc] at p1 p2
    have b1 := M.ht; have b2 := M'.ht
    have b3 := M.spot.lo; have b4 := M.spot.hi
    have b5 := M'.spot.lo; have b6 := M'.spot.hi
    have c1 := mul_tri u u' n
    have c2 := mul_tri q q' n
    clear h5 h6 h7 H V V' same hs i9 i9' c c'
    generalize u * n = U at *
    generalize u' * n = U' at *
    generalize q * n = Q at *
    generalize q' * n = Q' at *
    rcases c2 with c2 | c2 | c2 | c2 | c2 <;> rcases c1 with c1 | c1 | c1 | c1 | c1 <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := e
  have l : ∀ z, lam n (q + q) z = z := fun z => ite_eq_left (by omega)
  simp only [l] at h5 h6 h7
  exact ⟨rfl, rfl, tcode_ext (by omega) (by omega) M.hk M'.hk h5 h6 h7, rfl⟩
end
end KPageCrossing
