import KPageCrossing.ThreeLocal
/-! Three pages: there is at most one short diagonal that does not lie on the page of one of the two next longer diagonals. -/
namespace KPageCrossing

theorem not_short_at {n a j : Nat} (h1 : 2 ≤ j) (h2 : j + 2 ≤ n) : ¬ short n a (a + 2) (a + 2 + j) := by
  rintro (h | h)
  · exact mod_ne (show a + 2 = a + 1 + 1 by omega) (by omega) (by omega) h.1.symm
  · rw [show a + 2 + j = a + n by omega, Nat.add_mod_right] at h
    exact mod_ne rfl (by omega) (by omega) h.1
theorem not_short_at' {n a b j : Nat} (hab : a % n ≠ (b + 1) % n) (hba : b % n ≠ (a + 1) % n)  : ¬ short n b (a + 2) (a + 2 + j) := by
  rintro (h | h)
  · exact hba (mod_inj 1 h.1).symm
  · rw [show a + 2 + j = a + n by omega, Nat.add_mod_right] at h
    exact hab h.1

section
variable {n k : Nat} (h0 : 0 < n)
/-- all diagonals are tidy: the drawing is sorted -/
theorem all_tidy {D : BookDrawing n 3} {m : Nat} (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ 3 = 2)) (C : Colouring (D.col h0) (D.leaf h0) n 3 m) (h : ∀ a, a < n → Tidy (D.col h0) a) :
    ∃ P, Sorted (D.col h0) P n 3 ∧ Width P n m := by
  have S := C.sorted_two hm hn (by decide) fun a => (tidy_mod h0 (Nat.mod_mod a n)).1 (h _ (Nat.mod_lt a h0))
  exact ⟨_, S, C.width (by omega) hn.1 S (by decide)⟩
end

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 3 ≤ m) (h0 : 0 < n)
include hs hm
theorem loose_unique {D : BookDrawing n 3} (C : Colouring (D.col h0) (D.leaf h0) n 3 m) {a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) (h1 : ¬ Tidy (D.col h0) a) (h2 : ¬ Tidy (D.col h0) b) : False := by
  have hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ 3 = 2) := by omega
  have ma := Nat.mod_eq_of_lt ha
  have mb := Nat.mod_eq_of_lt hb
  obtain ⟨D₂, _, C₂, e2, f2⟩ := fix_others h0 hm hn (by decide) C a b n (Nat.le_refl _)
  -- the diagonals at `a` and `b` have not changed
  have keep : ∀ c, c < n → (c = a ∨ c = b) → ¬ Tidy (D.col h0) c → ¬ Tidy (D₂.col h0) c := by
    intro c hc hc' h h'
    have s := fun d (hd : d < n) (d1 : d ≠ a) (d2 : d ≠ b) => short_cases (n := n) (a := d) (b := c) (by omega)
    refine h ?_
    unfold Tidy at h' ⊢
    rw [f2 (c + 1) (c + 3) (by omega) (by omega) fun d hd d1 d2 => (s d hd d1 d2).2.2 (by rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hc]; omega), f2 c (c + 3) (by omega) (by omega) fun d hd d1 d2 => (s d hd d1 d2).1,
      f2 (c + 1) (c + 4) (by omega) (by omega) fun d hd d1 d2 => (s d hd d1 d2).2.1] at h'
    exact h'
  have h1 := keep a ha (Or.inl rfl) h1
  have h2 := keep b hb (Or.inr rfl) h2
  obtain ⟨D₁, _, C₁, e1, f1⟩ := fix_one h0 hm hn (by decide) C₂ ha h1
  have h3 : ¬ Tidy (D₁.col h0) b := fun h => h2 ((tidy_congr h0 (by omega) f1 (by rw [ma, mb]; exact hab)).1 h)
  obtain ⟨D₀, _, C₀, e0, f0⟩ := fix_one h0 hm hn (by decide) C₁ hb h3
  have tidy : ∀ c, c < n → Tidy (D₀.col h0) c := fun c hc => by
    by_cases c1 : c = b
    · rw [c1]; exact e0
    · refine (tidy_congr h0 (by omega) f0 (by rw [mb, Nat.mod_eq_of_lt hc]; omega)).2 ?_
      by_cases c2 : c = a
      · rw [c2]; exact e1
      · exact (tidy_congr h0 (by omega) f1 (by rw [ma, Nat.mod_eq_of_lt hc]; omega)).2 (e2 c hc c2 c1)
  obtain ⟨P, S, W⟩ := all_tidy h0 hm hn C₀ tidy
  have sb := short_cases (n := n) (a := b) (b := b) (by omega)
  have sab := short_cases (n := n) (a := a) (b := b) (by omega)
  have sba := short_cases (n := n) (a := b) (b := a) (by omega)
  have saa := short_cases (n := n) (a := a) (b := a) (by omega)
  -- the vertex `b + 2` in the drawing `D₁`
  obtain ⟨rfl, t, u, k, y, p, π, k1, k2, k3, k4, k5, k6, k7, k8⟩ := stray_local hs hm h0 S W C₁ (a := b) (fun j j1 j2 => (f0 _ _ (by omega) (by omega) (not_short_at j1 j2)).symm)
    (f0 _ _ (by omega) (by omega) sb.1).symm (f0 _ _ (by omega) (by omega) sb.2.1).symm h3
  have hn' : n = 3 * m + 1 ∧ δ = m := hs.elim (fun h => h.2) fun h => absurd h.1 (by decide)
  obtain ⟨hn', rfl⟩ := hn'
  have V := tcode_valid (by omega) (by omega) k2 true
  have pb : D₂.col h0 (b + 1) (b + 3) = π p := by
    rw [← k8]; exact (f1 _ _ (by omega) (by omega) (sab.2.2 (by rw [ma, mb]; exact hab))).symm
  -- the drawings `D₂` and `D₀` agree on all other diagonals
  have f : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → ¬ short n a x y → ¬ short n b x y → D₂.col h0 x y = D₀.col h0 x y := fun x y x1 x2 x3 x4 => ((f0 x y x1 x2 x4).trans (f1 x y x1 x2 x3)).symm
  by_cases c1 : a % n = (b + 1) % n
  · -- the vertex `a + 2` is the next vertex
    have h4 : ¬ Tidy (D₂.col h0) (b + 1) := fun h => h1 ((tidy_mod h0 c1).2 h)
    have sa : ∀ x y, short n a x y → short n (b + 1) x y := fun x y h => by
      have e : (a + 1) % n = (b + 1 + 1) % n := by rw [Nat.add_mod, c1, ← Nat.add_mod]
      unfold short at h ⊢; rw [← e]; exact h
    obtain ⟨p', hp', hp2⟩ := k6.surj (D₂.col_lt h0 (b + 1 + 1) (b + 1 + 3))
    let f' : Nat → Nat := fun j => if j = n - 2 then p else loc n δ (k.Z n δ) (k.B true) (k.A true) (δ + y + 2) j
    have F1 : ∀ j, 2 ≤ j → j + 3 ≤ n → f' j = loc n δ (k.Z n δ) (k.B true) (k.A true) (δ + y + 2) j := fun j _ j2 => ite_eq_right (by omega)
    have F2 : f' (n - 2) = p := ite_eq_left rfl
    have hp : p < 3 := by rw [k5.page]; split <;> decide
    have hu : 2 * (b + 1 + 2) + t = 2 * u * n + (δ + y + 2) := by omega
    have hy := k5.hi
    obtain ⟨_, ge⟩ := poles h0 hm (by omega) C₂ k6 hp' hp2.symm (f := f') fun j j1 j2 => by
      by_cases h5 : j = n - 2
      · rw [h5, F2, ← pb]
        refine ⟨hp, ?_⟩
        rw [show b + 1 + 2 + (n - 2) = b + 1 + n by omega]
        exact (D₂.circle h0).flip _ _
      · rw [F1 j j1 (by omega)]
        refine ⟨loc_lt _ _ _ _ _ _ _, ?_⟩
        rw [f _ _ (by omega) (by omega) (fun h => not_short_at j1 j2 (sa _ _ h)) fun h => ?_, k7 _ _ (by omega) (by omega), Num_loc _ _ _ hu (by omega) j2]
        rcases h with h | h
        · exact mod_ne (show b + 1 + 2 = b + 1 + 2 from rfl) (by omega) (by omega) h.1.symm
        · omega
    have s1 := short_cases (n := n) (a := b + 1) (b := b + 1) (by omega)
    have s2 := short_cases (n := n) (a := b) (b := b + 1) (by omega)
    refine k5.after hm hn' V F1 F2 ge (fun e => h4 (Or.inl ?_)) fun e => h4 (Or.inr ?_)
    · rw [f _ _ (by omega) (by omega) (fun h => s1.1 (sa _ _ h)) s2.1, k7 _ _ (by omega) (by omega), Num_nbl _ _ _ (by omega) (by omega) hu (by omega), ← e, hp2]
    · rw [f _ _ (by omega) (by omega) (fun h => s1.2.1 (sa _ _ h)) s2.2.1, k7 _ _ (by omega) (by omega), Num_nbr _ _ _ (by omega) hu (by omega), ← e, hp2]
  by_cases c2 : b % n = (a + 1) % n
  · -- the vertex `a + 2` is the previous vertex
    have hy := k5.hi; have hy' := k5.lo
    obtain ⟨u', hu⟩ : ∃ u', 2 * (a + 2) + t = 2 * u' * n + (δ + y - 2) := by
      have e := mod_cases (n := n) a (d := 1) (by omega)
      rw [ma, ← c2, mb] at e
      rcases e with ⟨_, e⟩ | ⟨_, e⟩
      · exact ⟨u, by omega⟩
      · exact ⟨u + 1, by rw [Nat.mul_add 2 u 1, Nat.add_mul (2 * u)]; omega⟩
    have e2 : (a + 2) % n = (b + 1) % n := by rw [show a + 2 = a + 1 + 1 from rfl, Nat.add_mod (a + 1), ← c2, ← Nat.add_mod]
    have e4 : (a + 2 + 2) % n = (b + 3) % n := by rw [Nat.add_mod (a + 2), e2, ← Nat.add_mod]
    obtain ⟨p', hp', hp2⟩ := k6.surj (D₂.col_lt h0 (a + 1) (a + 3))
    let f' : Nat → Nat := fun j => if j = 2 then p else loc n δ (k.Z n δ) (k.B true) (k.A true) (δ + y - 2) j
    have F1 : ∀ j, 3 ≤ j → j + 2 ≤ n → f' j = loc n δ (k.Z n δ) (k.B true) (k.A true) (δ + y - 2) j := fun j _ j2 => ite_eq_right (by omega)
    have F2 : f' 2 = p := ite_eq_left rfl
    have hp : p < 3 := by rw [k5.page]; split <;> decide
    obtain ⟨_, ge⟩ := poles h0 hm (by omega) C₂ k6 hp' hp2.symm (f := f') fun j j1 j2 => by
      by_cases h5 : j = 2
      · rw [h5, F2, ← pb]
        refine ⟨hp, ?_⟩
        unfold BookDrawing.col
        congr 2 <;> exact Fin.ext (by assumption)
      · rw [F1 j (by omega) j2]
        refine ⟨loc_lt _ _ _ _ _ _ _, ?_⟩
        rw [f _ _ (by omega) (by omega) (not_short_at j1 j2) fun h => ?_, k7 _ _ (by omega) (by omega), Num_loc _ _ _ hu (by omega) j2]
        rcases h with h | h
        · omega
        · rw [show a + 2 + j = a + n by omega, Nat.add_mod_right, ← e2] at h
          exact mod_ne rfl (by omega) (by omega) h.1
    refine k5.before hm hn' V F1 F2 ge fun e => h1 (Or.inr ?_)
    rw [f _ _ (by omega) (by omega) saa.2.1 sba.2.1, k7 _ _ (by omega) (by omega), Num_nbr _ _ _ (by omega) hu (by omega), ← e, hp2]
  · -- two vertices that are not neighbours
    obtain ⟨_, t', u', k', y', p', π', k1', k2', k3', k4', k5', _⟩ := stray_local hs hm h0 S W C₂ (a := a) (fun j j1 j2 => f _ _ (by omega) (by omega) (not_short_at j1 j2) (not_short_at' c1 c2))
      (f _ _ (by omega) (by omega) saa.1 sba.1) (f _ _ (by omega) (by omega) saa.2.1 sba.2.1) h1
    have V' := tcode_valid (by omega) (by omega) k2' true
    obtain ⟨q, q', h4, h5, h6, h7⟩ := draw3_same hs (by omega) k1 k1' V V' (tcode_begins (by omega) (by omega) k2 true) (tcode_begins (by omega) (by omega) k2' true) (k3.symm.trans k3')
    have y1 := k5'.lo; have y2 := k5'.hi
    have z1 := k5.lo; have z2 := k5.hi
    have m1 : 2 * u * n = 2 * (u * n) := Nat.mul_assoc _ _ _
    have m2 : 2 * u' * n = 2 * (u' * n) := Nat.mul_assoc _ _ _
    have par : (t + δ + y) % 2 = 0 ∧ (t' + δ + y') % 2 = 0 := by omega
    rw [m1] at k4; rw [m2] at k4'
    clear m1 m2
    have half : q + q' = 2 * q + 1 ∨ q + q' = 2 * q' + 1 → (t = t' + n ∨ t' = t + n) → False := fun e e' => by
      have l : ∀ z, lam n (q + q') z = n - z := fun z => ite_eq_right (by omega)
      refine k5.half_turn hm hn' V (y' := y') y1 y2 ?_ (fun h => ?_) (by omega)
      · rw [h6 (n - y') (by omega) (by omega) (by omega), l, show n - (n - y') = y' by omega]; exact k5'.right
      · rw [h7 (n - (2 * δ + y')) (by omega) (by omega) (by omega), l, show n - (n - (2 * δ + y')) = 2 * δ + y' by omega]; exact k5'.left h
    rcases Nat.lt_trichotomy q q' with h | h | h
    · -- the positions differ by a half turn
      have e : q' = q + 1 := by
        refine Classical.byContradiction fun h' => ?_
        have : (q + 2) * n ≤ q' * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul] at this; omega
      subst e
      rw [Nat.succ_mul] at h4
      exact half (Or.inl (by omega)) (Or.inr (by omega))
    · -- the same position
      subst h
      have e : t = t' := by omega
      subst e
      have l : ∀ z, lam n (q + q) z = z := fun z => ite_eq_left (by omega)
      simp only [l] at h5 h6 h7
      have k5'' : Spot δ (k.Z n δ) (k.B true) (k.A true) y' p' := ⟨y1, y2, by rw [h6 y' (by omega) (by omega) (by omega)]; exact k5'.right, fun h => by rw [h7 _ (by omega) (by omega) (by omega)]; exact k5'.left h,
        fun h => by rw [h5 _ (by omega) (by omega) (by omega)]; exact k5'.zero h, by rw [h5 _ (by omega) (by omega) (by omega)]; exact k5'.page⟩
      have e := (k5.unique hm hn' V k5'' (by omega)).1
      subst e
      rcases Nat.lt_trichotomy u u' with h | h | h
      · have : (u + 1) * n ≤ u' * n := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at this; omega
      · subst h; omega
      · have : (u' + 1) * n ≤ u * n := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at this; omega
    · have e : q = q' + 1 := by
        refine Classical.byContradiction fun h' => ?_
        have : (q' + 2) * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul] at this; omega
      subst e
      rw [Nat.succ_mul] at h4
      exact half (Or.inr (by omega)) (Or.inl (by omega))
end
end KPageCrossing
