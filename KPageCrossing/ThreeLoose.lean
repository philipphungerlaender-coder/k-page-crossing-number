import KPageCrossing.ThreeSpot
/-! Three pages: a drawing with the least possible number of crossings has at most one vertex such that the diagonal between its two neighbours does not lie on the page of one of the two next longer diagonals. -/
namespace KPageCrossing

/-- the diagonal `x, y` is the diagonal `a + 1, a + 3` -/
def short (n a x y : Nat) : Prop := (x % n = (a + 1) % n ∧ y = x + 2) ∨ (y % n = (a + 1) % n ∧ y + 2 = x + n)
theorem mod_ne {n x y d : Nat} (h1 : y = x + d) (h2 : 0 < d) (h3 : d < n) : x % n ≠ y % n := by
  subst h1
  have := mod_cases (n := n) x (d := d) h3
  omega
theorem mod_inj {n x y : Nat} (d : Nat) (h : (x + d) % n = (y + d) % n) : x % n = y % n := cancel_mod h
/-- the diagonals that are not affected by a change of a short diagonal -/
theorem short_cases {n a b : Nat} (hn : 6 ≤ n) : (¬ short n a b (b + 3)) ∧ (¬ short n a (b + 1) (b + 4)) ∧ (a % n ≠ b % n → ¬ short n a (b + 1) (b + 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h) <;> omega
  · rintro (h | h) <;> omega
  · rintro h (h1 | h1)
    · exact h (mod_inj 1 h1.1).symm
    · omega

section
variable {n k : Nat} (h0 : 0 < n)
/-- the condition of `Tidy` depends only on three diagonals -/
theorem tidy_congr {D D' : BookDrawing n k} {a b : Nat} (hn : 6 ≤ n) (h : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → ¬ short n a x y → D'.col h0 x y = D.col h0 x y) (hab : a % n ≠ b % n) : Tidy (D'.col h0) b ↔ Tidy (D.col h0) b := by
  obtain ⟨s1, s2, s3⟩ := short_cases (n := n) (a := a) (b := b) hn
  unfold Tidy
  rw [h (b + 1) (b + 3) (by omega) (by omega) (s3 hab), h b (b + 3) (by omega) (by omega) s1, h (b + 1) (b + 4) (by omega) (by omega) s2]
theorem tidy_mod {D : BookDrawing n k} {a b : Nat} (h : a % n = b % n) : Tidy (D.col h0) a ↔ Tidy (D.col h0) b := by
  have e : ∀ i j, D.col h0 (a + i) (a + j) = D.col h0 (b + i) (b + j) := fun i j => by
    unfold BookDrawing.col
    congr 2 <;> exact Fin.ext (by show (a + _) % n = (b + _) % n; rw [Nat.add_mod, h, ← Nat.add_mod])
  have e0 : ∀ j, D.col h0 a (a + j) = D.col h0 b (b + j) := fun j => e 0 j
  unfold Tidy; rw [e, e, e0]
/-- one short diagonal is moved to the page of one of the two next longer diagonals -/
theorem fix_one {D : BookDrawing n k} {m : Nat} (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k) (C : Colouring (D.col h0) (D.leaf h0) n k m) {a : Nat} (ha : a < n) (h : ¬ Tidy (D.col h0) a) :
    ∃ D' : BookDrawing n k, D'.pos = D.pos ∧ Colouring (D'.col h0) (D'.leaf h0) n k m ∧ Tidy (D'.col h0) a ∧ ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → ¬ short n a x y → D'.col h0 x y = D.col h0 x y := by
  have cyc : ∀ (A : BookDrawing n k) (x y : Nat), A.col h0 (x + n) (y + n) = A.col h0 x y := fun A x y => by rw [(A.circle h0).per, (A.circle h0).per']
  have e0 : ∀ i, a + n + i = a + i + n := fun i => by omega
  have h1 : ¬ Tidy (D.col h0) (a + n) := fun h2 => h ((tidy_mod h0 (Nat.add_mod_right a n)).1 h2)
  obtain ⟨q, q1, q2⟩ := C.exists_page hm hn hk (r := a + n) (by omega) h1
  have q3 : q < k := by rcases q1 with q1 | q1 <;> (rw [q1]; exact C.lt _ _)
  rw [e0, e0, e0, cyc, cyc] at q1
  rw [show D.col h0 (a + n + 1) (a + n + 3) = D.col h0 (a + 1) (a + 3) by rw [e0, e0, cyc]] at q2
  -- the three vertices
  let u : Fin n := ⟨(a + 1) % n, Nat.mod_lt _ h0⟩
  let v : Fin n := ⟨(a + 2) % n, Nat.mod_lt _ h0⟩
  let w : Fin n := ⟨(a + 3) % n, Nat.mod_lt _ h0⟩
  have u1 : (u.val + 1) % n = v.val := Nat.mod_add_mod _ _ _
  have v1 : (v.val + 1) % n = w.val := Nat.mod_add_mod _ _ _
  have uw : (D.page u w).val = D.col h0 (a + 1) (a + 3) := rfl
  have h2 : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ¬ (i = u ∧ j = w) → ¬ (i = w ∧ j = u) → (D.put u w ⟨q, q3⟩).page i j = D.page i j := fun i j _ _ h3 h4 =>
    ite_eq_right fun h5 => h5.elim h3 h4
  have h3 : (D.put u w ⟨q, q3⟩).page u w = ⟨q, q3⟩ := ite_eq_left (Or.inl ⟨rfl, rfl⟩)
  have h4 : ⟨q, q3⟩ ≠ D.page u w := fun e => by
    have h5 : q = D.col h0 (a + 1) (a + 3) := congrArg Fin.val e
    exact h (q1.elim (fun e' => Or.inl (h5.symm.trans e')) fun e' => Or.inr (h5.symm.trans e'))
  have same : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → ¬ short n a x y → (D.put u w ⟨q, q3⟩).col h0 x y = D.col h0 x y := fun x y a1 a2 a3 =>
    Move.agree h0 (by omega) u1 v1 h2 a1 a2 (fun h => a3 (Or.inl h)) fun h => a3 (Or.inr h)
  have M : Move D (D.put u w ⟨q, q3⟩) := ⟨u, v, w, u1, v1, by rw [h3]; exact h4, by
    have s1 : (a + n + 1 + 1) % n = v.val := by show _ = (a + 2) % n; rw [show a + n + 1 + 1 = a + 2 + n by omega, Nat.add_mod_right]
    rw [h3, D.deg_eq h0 (by omega) v _ s1, D.deg_eq h0 (by omega) v _ s1, uw]
    exact q2, h2⟩
  refine ⟨D.put u w ⟨q, q3⟩, rfl, M.colouring h0 (by omega) hn.1 (by omega) C, ?_, same⟩
  obtain ⟨s1, s2, _⟩ := short_cases (n := n) (a := a) (b := a) (by omega)
  unfold Tidy
  have h5 : (D.put u w ⟨q, q3⟩).col h0 (a + 1) (a + 3) = q := congrArg Fin.val h3
  rw [h5, same a (a + 3) (by omega) (by omega) s1, same (a + 1) (a + 4) (by omega) (by omega) s2]
  exact q1
/-- all short diagonals except two are moved to the page of one of the two next longer diagonals -/
theorem fix_others {D : BookDrawing n k} {m : Nat} (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k) (C : Colouring (D.col h0) (D.leaf h0) n k m) (a b : Nat) : ∀ T, T ≤ n →
    ∃ D' : BookDrawing n k, D'.pos = D.pos ∧ Colouring (D'.col h0) (D'.leaf h0) n k m ∧ (∀ c, c < T → c ≠ a → c ≠ b → Tidy (D'.col h0) c) ∧
      ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → (∀ c, c < n → c ≠ a → c ≠ b → ¬ short n c x y) → D'.col h0 x y = D.col h0 x y
  | 0, _ => ⟨D, rfl, C, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  | T + 1, hT => by
    obtain ⟨D₁, d1, d2, d3, d4⟩ := fix_others hm hn hk C a b T (by omega)
    by_cases h : T = a ∨ T = b ∨ Tidy (D₁.col h0) T
    · refine ⟨D₁, d1, d2, fun c c1 c2 c3 => ?_, d4⟩
      rcases Nat.lt_or_ge c T with c4 | c4
      · exact d3 c c4 c2 c3
      · rw [show c = T by omega] at c2 c3 ⊢
        rcases h with h | h | h
        · exact absurd h c2
        · exact absurd h c3
        · exact h
    · have h1 : T ≠ a ∧ T ≠ b ∧ ¬ Tidy (D₁.col h0) T := ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr e))⟩
      obtain ⟨D₂, f1, f2, f3, f4⟩ := fix_one h0 hm hn hk d2 (a := T) (by omega) h1.2.2
      refine ⟨D₂, f1.trans d1, f2, fun c c1 c2 c3 => ?_, fun x y x1 x2 x3 => (f4 x y x1 x2 (x3 T (by omega) h1.1 h1.2.1)).trans (d4 x y x1 x2 x3)⟩
      rcases Nat.lt_or_ge c T with c4 | c4
      · exact (tidy_congr h0 (by omega) f4 (by rw [Nat.mod_eq_of_lt (show T < n by omega), Nat.mod_eq_of_lt (show c < n by omega)]; omega)).2 (d3 c c4 c2 c3)
      · rw [show c = T by omega]; exact f3
end
end KPageCrossing
