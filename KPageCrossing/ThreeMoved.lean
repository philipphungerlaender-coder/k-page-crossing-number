import KPageCrossing.ThreeOnce
/-! Three pages: moving one short diagonal of a sorted drawing. -/
namespace KPageCrossing

/-- the drawing `D` with the diagonal `a + 1, a + 3` on the page `p` -/
def shift {n : Nat} (h0 : 0 < n) (D : BookDrawing n 3) (a : Nat) (p : Fin 3) : BookDrawing n 3 := D.put ⟨(a + 1) % n, Nat.mod_lt _ h0⟩ ⟨(a + 3) % n, Nat.mod_lt _ h0⟩ p
section
variable {n : Nat} (h0 : 0 < n) (hn : 6 ≤ n) (D : BookDrawing n 3) (a : Nat) (p : Fin 3)
theorem shift_col_short {x y : Nat} (h : short n a x y) : (shift h0 D a p).col h0 x y = p.val := by
  refine congrArg Fin.val (ite_eq_left ?_ : (shift h0 D a p).page ⟨x % n, Nat.mod_lt _ h0⟩ ⟨y % n, Nat.mod_lt _ h0⟩ = p)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨Fin.ext h1, Fin.ext ?_⟩
    show y % n = (a + 3) % n
    rw [h2, Nat.add_mod, h1, ← Nat.add_mod]
  · refine Or.inr ⟨Fin.ext ?_, Fin.ext h1⟩
    show x % n = (a + 3) % n
    rw [← Nat.add_mod_right x n, ← h2, Nat.add_mod, h1, ← Nat.add_mod]
theorem shift_agree : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ¬ (i = ⟨(a + 1) % n, Nat.mod_lt _ h0⟩ ∧ j = ⟨(a + 3) % n, Nat.mod_lt _ h0⟩) → ¬ (i = ⟨(a + 3) % n, Nat.mod_lt _ h0⟩ ∧ j = ⟨(a + 1) % n, Nat.mod_lt _ h0⟩) →
    (shift h0 D a p).page i j = D.page i j := fun _ _ _ _ h3 h4 => ite_eq_right fun h5 => h5.elim h3 h4
include hn in
theorem shift_col {x y : Nat} (a1 : x + 2 ≤ y) (a2 : y + 2 ≤ x + n) (h : ¬ short n a x y) : (shift h0 D a p).col h0 x y = D.col h0 x y :=
  Move.agree (u := ⟨(a + 1) % n, Nat.mod_lt _ h0⟩) (v := ⟨(a + 2) % n, Nat.mod_lt _ h0⟩) (w := ⟨(a + 3) % n, Nat.mod_lt _ h0⟩) h0 (by omega) (Nat.mod_add_mod _ _ _) (Nat.mod_add_mod _ _ _) (shift_agree h0 D a p) a1 a2 (fun h' => h (Or.inl h')) fun h' => h (Or.inr h')
theorem short_self : short n a (a + 1) (a + 3) := Or.inl ⟨rfl, rfl⟩
end

/-- drawings with the same pages, up to a permutation -/
theorem SamePages.of_perm {n : Nat} (h0 : 0 < n) {D D' : BookDrawing n 3} {π : Nat → Nat} (hπ : Perm3 π) (h : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → D.col h0 x y = π (D'.col h0 x y)) : SamePages D D' := by
  intro i j x y a1 a2 a3 a4
  have e1 := h i.val j.val a1 a2
  have e2 := h x.val y.val a3 a4
  simp only [BookDrawing.col_val] at e1 e2
  constructor
  · intro e
    rw [e, e2] at e1
    exact (Fin.ext (hπ.inj _ _ (D'.page x y).isLt (D'.page i j).isLt e1)).symm
  · intro e
    rw [e, ← e2] at e1
    exact Fin.ext e1
theorem SamePages.tidy {n : Nat} (h0 : 0 < n) (hn : 6 ≤ n) {D D' : BookDrawing n 3} (h : SamePages D D') (a : Nat) : Tidy (D.col h0) a ↔ Tidy (D'.col h0) a := by
  unfold Tidy
  rw [h.col h0 (show a + 1 + 2 ≤ a + 3 by omega) (by omega) (show a + 2 ≤ a + 3 by omega) (by omega), h.col h0 (show a + 1 + 2 ≤ a + 3 by omega) (by omega) (show a + 1 + 2 ≤ a + 4 by omega) (by omega)]
/-- sorted drawings are tidy -/
theorem Sorted.tidy {c P : Nat → Nat → Nat} {n m : Nat} (S : Sorted c P n 3) (W : Width P n m) (hm : 2 ≤ m) (hn : 6 ≤ n) (a : Nat) : Tidy c a := by
  have a1 := S.up a (a + 3) (by omega) (by omega)
  have a2 : P (a + 1) (a + 3) ≤ P (a + 1) (a + 4) := S.right (a + 1) (a + 3) (by omega) (by omega)
  have a3 := (W a (a + 1) (a + 3) (a + 4) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
  unfold Tidy
  rw [S.same _ _ _ _ (by omega) (by omega) (by omega) (by omega), S.same _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  rcases (by omega : P (a + 1) (a + 3) = P a (a + 3) ∨ P (a + 1) (a + 3) = P (a + 1) (a + 4)) with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])
theorem dg_pos {f : Nat → Nat} {n i : Nat} (hn : 4 ≤ n) (h : dg f n i ≠ 0) : ∃ j, 2 ≤ j ∧ j + 2 ≤ n ∧ f j = i := by
  refine Classical.byContradiction fun h' => h ?_
  have := dg_le (f := f) (i := i) hn 0 0 0 0 fun j j1 j2 j3 => absurd ⟨j, j1, j2, j3⟩ h'
  omega

section
variable {n m : Nat} {Z B A : Nat → Bool} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (V : Valid n m true Z B A) {y p : Nat} (S : Spot m Z B A y p)
include hm hn V S
/-- the numbers of diagonals on the two pages between which the short diagonal can be moved -/
theorem Spot.degrees : ∃ i, i < 3 ∧ p < 3 ∧ i ≠ p ∧ fnum n m Z B A (m + y) 2 % 3 = i ∧ m ≤ dg (loc n m Z B A (m + y)) n i + 1 ∧ dg (loc n m Z B A (m + y)) n p + 1 ≤ m ∧ p ≠ nbl n m Z B A (m + y) ∧ p ≠ nbr n m Z B A (m + y) := by
  have b1 := S.lo; have b2 := S.hi
  have g1 : 2 ≤ m := by omega
  have g2 : 2 * m + 2 ≤ n := by omega
  have c1 := nbl_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y) (by omega)
  have c2 := nbr_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y) (by omega)
  have L := fun j a1 a2 => loc_cases (Z := Z) (B := B) (A := A) g1 g2 (r := m + y) (j := j) a1 a2 (by omega)
  have hp := S.page
  have hz : loc n m Z B A (m + y) (2 * m + 1 - y) = if Z (m + y) then 1 else 0 := by rw [loc_zero (by omega), show n - (2 * m + 1 - y) = m + y by omega]
  have hu : 2 * m + 1 ≤ n → loc n m Z B A (m + y) (n - y) = 2 := fun _ => by rw [loc_right' g1 (by omega), show n - (n - y) = y by omega, S.right]; rfl
  have hu := hu (by omega)
  have hx : y + 1 ≤ m → loc n m Z B A (m + y) (m + 1 - y) = 2 := fun h => by rw [loc_left g1 g2 (by omega), show n - (m + 1 - y) = 2 * m + y by omega, S.left h]; rfl
  have p3 : p = 0 ∨ p = 1 := by rw [hp]; split <;> simp
  -- the new page
  have le : dg (loc n m Z B A (m + y)) n p + 1 ≤ m := by
    rcases p3 with h | h
    · have hy : y + 1 ≤ m := by
        refine Classical.byContradiction fun h' => ?_
        rw [S.zero (by omega)] at hp; rw [h] at hp; exact absurd hp (by decide)
      have hz' : loc n m Z B A (m + y) (2 * m + 1 - y) = 1 := by
        rw [hz]; cases h' : Z (m + y)
        · rw [h', h] at hp; exact absurd hp (by decide)
        · rfl
      have := dg_le (f := loc n m Z B A (m + y)) (i := p) (n := n) (by omega) (m + 2 - y) (2 * m + 1 - y) 0 0 fun j j1 j2 j3 => by
        have := L j j1 j2
        by_cases e1 : j = 2 * m + 1 - y
        · rw [e1] at j3; omega
        by_cases e2 : j = m + 1 - y
        · have := hx hy; rw [e2] at j3; omega
        omega
      omega
    · have hz' : loc n m Z B A (m + y) (2 * m + 1 - y) = 0 := by
        rw [hz]; cases h' : Z (m + y)
        · rfl
        · rw [h', h] at hp; exact absurd hp (by decide)
      have := dg_le (f := loc n m Z B A (m + y)) (i := p) (n := n) (by omega) (2 * m + 2 - y) (n - y) 0 0 fun j j1 j2 j3 => by
        have := L j j1 j2
        by_cases e1 : j = 2 * m + 1 - y
        · rw [e1] at j3; omega
        by_cases e2 : j = n - y
        · rw [e2] at j3; omega
        omega
      omega
  rcases Nat.lt_or_ge y (m + 1) with h | h
  · refine ⟨2, by decide, by omega, by omega, by rw [fnum_mid g1 _ (by omega) (by omega)], ?_, le, by omega, ?_⟩
    · have := dg_ge (f := loc n m Z B A (m + y)) (i := 2) (n := n) (by omega) 2 (if y = m then 2 else m + 2 - y) (n - y) (n - 1) (by omega) (by split <;> omega) (by split <;> omega) (by omega) (by omega) fun j hj => by
        by_cases e2 : j = n - y
        · rw [e2]; exact hu
        by_cases e1 : y = m
        · rw [ite_eq_left e1] at hj
          have := L j (by omega) (by omega); omega
        · rw [ite_eq_right e1] at hj
          by_cases e3 : j = m + 1 - y
          · rw [e3]; exact hx (by omega)
          · have := L j (by omega) (by omega); omega
      split at this <;> omega
    · by_cases e1 : y = m
      · have : p = 1 := by rw [hp, S.zero (by omega)]; rfl
        omega
      · omega
  · obtain rfl : y = m + 1 := by omega
    have hp1 : p = 1 := by rw [hp, S.zero (by omega)]; rfl
    have hA : A (n - 2) = true := by
      cases h' : A (n - 2)
      · have := V.far g1 g2 (y := m + 1) (w := n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) S.right h'; omega
      · rfl
    refine ⟨0, by decide, by omega, by omega, by rw [show m + (m + 1) = n - m by omega, fnum_left g1 g2, hA]; rfl, ?_, le, by omega, by omega⟩
    have := dg_ge (f := loc n m Z B A (m + (m + 1))) (i := 0) (n := n) (by omega) 2 (m + 1) (m + 1) (m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) fun j hj => by
      by_cases e1 : j = m
      · rw [e1]; rw [S.zero (by omega), show 2 * m + 1 - (m + 1) = m by omega] at hz; exact hz
      · have := L j (by omega) (by omega); omega
    omega
end
end KPageCrossing
