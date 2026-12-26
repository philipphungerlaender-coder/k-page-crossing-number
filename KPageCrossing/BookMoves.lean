import KPageCrossing.Books
/-! Moving diagonals that cut off only one vertex to pages with the same number of diagonals at this vertex. -/
namespace KPageCrossing

/-- the number of diagonals at the vertex `v` on the page `p` -/
def BookDrawing.deg {n k : Nat} (D : BookDrawing n k) (v : Fin n) (p : Fin k) : Nat :=
  sumFin n fun x => if x ≠ v ∧ (v.val + 1) % n ≠ x.val ∧ (x.val + 1) % n ≠ v.val ∧ D.page v x = p then 1 else 0
/-- `D'` arises from `D` if the diagonal between the two neighbours `u` and `w` of a vertex `v` is moved to a page with the same number of diagonals at `v`. -/
def Move {n k : Nat} (D D' : BookDrawing n k) : Prop :=
  ∃ u v w : Fin n, (u.val + 1) % n = v.val ∧ (v.val + 1) % n = w.val ∧ D'.page u w ≠ D.page u w ∧ D.deg v (D.page u w) = D.deg v (D'.page u w) ∧
    ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ¬ (i = u ∧ j = w) → ¬ (i = w ∧ j = u) → D'.page i j = D.page i j

theorem sumFin_mod {n : Nat} (h0 : 0 < n) (F : Fin n → Nat) : sumFin n F = sumN n fun i => F ⟨i % n, Nat.mod_lt _ h0⟩ := by
  rw [← sumFin_val]
  unfold sumFin
  congr 1
  refine List.map_congr_left fun i _ => congrArg F (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)
/-- the sum over a full turn -/
theorem nb_turn {f : Nat → Nat → Nat} {n : Nat} (H : Cyc f n) (a p : Nat) : nb f a p (p + n) = nb f a 0 n := by
  induction p with
  | zero => rw [Nat.zero_add]
  | succ p ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (nb_zero fun t _ _ => by omega).trans (nb_zero fun t _ _ => by omega).symm
    · have h1 : nb f a p (p + 1 + n) = nb f a p (p + n) + nb f a (p + n) (p + 1 + n) := nb_add (by omega) (by omega)
      have h2 : nb f a p (p + 1 + n) = nb f a p (p + 1) + nb f a (p + 1) (p + 1 + n) := nb_add (by omega) (by omega)
      have h3 : nb f a (p + n) (p + 1 + n) = f a p := by rw [show p + 1 + n = p + n + 1 by omega, nb_one, H.per']
      rw [nb_one] at h2
      omega

section
variable {n k : Nat} (D : BookDrawing n k) (h0 : 0 < n)
theorem mod_cases (x : Nat) {d : Nat} (hd : d < n) : x % n + d < n ∧ (x + d) % n = x % n + d ∨ n ≤ x % n + d ∧ (x + d) % n + n = x % n + d := by
  have h1 : (x + d) % n = (x % n + d) % n := (Nat.mod_add_mod _ _ _).symm
  rcases Nat.lt_or_ge (x % n + d) n with h2 | h2
  · exact Or.inl ⟨h2, by rw [h1, Nat.mod_eq_of_lt h2]⟩
  · have := Nat.mod_lt x (show 0 < n by omega)
    refine Or.inr ⟨h2, ?_⟩
    rw [h1, mod_sub h2 (by omega)]; omega
/-- the number of diagonals at a vertex, counted on the circle -/
theorem BookDrawing.deg_eq (hn : 5 ≤ n) (v : Fin n) (p : Fin k) {s : Nat} (hs : (s + 1) % n = v.val) : D.deg v p = nb (D.leaf h0 p.val) (s + 1) (s + 3) (s + n) := by
  have H := D.leaf_cyc h0 p.val
  have h1 : nb (D.leaf h0 p.val) (s + 1) (s + 1) (s + 1 + n) = nb (D.leaf h0 p.val) (s + 1) (s + 1) (s + 2) + (nb (D.leaf h0 p.val) (s + 1) (s + 2) (s + 3) + (nb (D.leaf h0 p.val) (s + 1) (s + 3) (s + n) + nb (D.leaf h0 p.val) (s + 1) (s + n) (s + n + 1))) := by
    rw [← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega), ← nb_add (by omega) (by omega), show s + 1 + n = s + n + 1 by omega]
  rw [nb_one, nb_one, nb_one, nb_turn H, H.next, H.prev (show s + n + 1 = s + 1 + n by omega)] at h1
  have h2 : D.leaf h0 p.val (s + 1) (s + 1) = 0 := by
    unfold BookDrawing.leaf onCircle
    exact ite_eq_right fun h => by omega
  have h3 : D.deg v p = nb (D.leaf h0 p.val) (s + 1) 0 n := by
    unfold BookDrawing.deg nb cnt
    rw [sumFin_mod h0, Nat.sub_zero]
    refine sumN_congr fun x hx => ?_
    show (if (⟨x % n, _⟩ : Fin n) ≠ v ∧ (v.val + 1) % n ≠ x % n ∧ (x % n + 1) % n ≠ v.val ∧ D.page v ⟨x % n, _⟩ = p then 1 else 0) = _
    have hv := v.isLt
    rw [Nat.zero_add]
    have e1 := mod_cases (n := n) v.val (d := 1) (by omega)
    have e2 := mod_cases (n := n) x (d := 1) (by omega)
    have e3 : (x % n + 1) % n = (x + 1) % n := by rw [Nat.mod_add_mod]
    rw [Nat.mod_eq_of_lt hv] at e1
    rw [Nat.mod_eq_of_lt hx] at e2
    rw [e3]
    have e4 : ((⟨x % n, Nat.mod_lt _ h0⟩ : Fin n) ≠ v) ↔ x ≠ v.val := by
      constructor
      · intro h e; exact h (Fin.ext (by show x % n = v.val; rw [Nat.mod_eq_of_lt hx, e]))
      · intro h e; exact h (by have := congrArg Fin.val e; rw [← this]; exact (Nat.mod_eq_of_lt hx).symm)
    have e5 : D.page v ⟨x % n, Nat.mod_lt _ h0⟩ = p ↔ D.col h0 v.val x = p.val := by
      have e6 := D.col_val h0 v ⟨x % n, Nat.mod_lt _ h0⟩
      rw [show D.col h0 v.val (⟨x % n, Nat.mod_lt _ h0⟩ : Fin n).val = D.col h0 v.val x by unfold BookDrawing.col; congr 2; exact Fin.ext (Nat.mod_mod _ _)] at e6
      rw [e6]
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have e6 : D.leaf h0 p.val (s + 1) x = D.leaf h0 p.val v.val x := by
      have := H.mod (s + 1) (x + n * (s + 1) - (s + 1))
      have e7 : s + 1 ≤ n * (s + 1) := Nat.le_mul_of_pos_left _ h0
      unfold BookDrawing.leaf onCircle
      rw [hs, Nat.mod_eq_of_lt hv]
    rw [e6]
    have L := H.le v.val x
    by_cases h4 : x ≠ v.val ∧ (v.val + 1) % n ≠ x ∧ (x + 1) % n ≠ v.val
    · have h5 : D.leaf h0 p.val v.val x = 1 ↔ D.col h0 v.val x = p.val := by
        rcases Nat.lt_or_ge v.val x with h6 | h6
        · exact D.leaf_one h0 (by omega) (by omega)
        · rw [H.symm, (D.circle h0).symm]; exact D.leaf_one h0 (by omega) (by omega)
      by_cases h7 : D.page v ⟨x % n, Nat.mod_lt _ h0⟩ = p
      · rw [ite_eq_left ⟨e4.2 h4.1, by rw [Nat.mod_eq_of_lt hx]; exact h4.2.1, h4.2.2, h7⟩, h5.2 (e5.1 h7)]
      · rw [ite_eq_right fun h => h7 h.2.2.2]
        have := fun e => h7 (e5.2 (h5.1 e))
        omega
    · rw [ite_eq_right fun h => h4 ⟨e4.1 h.1, by have := h.2.1; rw [Nat.mod_eq_of_lt hx] at this; exact this, h.2.2.1⟩]
      refine (ite_eq_right fun h => ?_ : onCircle (pg (D.col h0) p.val) n v.val x = 0).symm
      rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hx] at h
      omega
  omega

/-- the rest of two consecutive vertices -/
theorem step_mod {u v : Fin n} (h : (u.val + 1) % n = v.val) (hn : 5 ≤ n) : u.val + 1 = v.val ∨ u.val + 1 = v.val + n := by
  have h1 := mod_cases (n := n) u.val (d := 1) (by omega)
  rw [Nat.mod_eq_of_lt u.isLt] at h1
  omega
variable {D}
/-- a move does not change the number of diagonals at the vertex `v` -/
theorem Move.deg_eq {D' : BookDrawing n k} (hn : 5 ≤ n) {u v w : Fin n} (h1 : (u.val + 1) % n = v.val) (h2 : (v.val + 1) % n = w.val)
    (h3 : ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ¬ (i = u ∧ j = w) → ¬ (i = w ∧ j = u) → D'.page i j = D.page i j) (p : Fin k) : D'.deg v p = D.deg v p := by
  unfold BookDrawing.deg
  congr 1
  funext x
  have hv := v.isLt
  have hx := x.isLt
  have e1 := mod_cases (n := n) v.val (d := 1) (by omega)
  have e2 := mod_cases (n := n) x.val (d := 1) (by omega)
  rw [Nat.mod_eq_of_lt hv] at e1
  rw [Nat.mod_eq_of_lt hx] at e2
  have e3 := step_mod h1 hn
  have e4 := step_mod h2 hn
  by_cases h4 : x ≠ v ∧ (v.val + 1) % n ≠ x.val ∧ (x.val + 1) % n ≠ v.val
  · have h5 : x.val ≠ v.val := fun e => h4.1 (Fin.ext e)
    have h6 : D'.page v x = D.page v x := by
      rcases Nat.lt_or_ge v.val x.val with h6 | h6
      · refine h3 v x (by omega) (by omega) (fun h => ?_) fun h => ?_
        · have := congrArg Fin.val h.1; omega
        · have := congrArg Fin.val h.1; omega
      · rw [D'.page_symm, D.page_symm]
        refine h3 x v (by omega) (by omega) (fun h => ?_) fun h => ?_
        · have := congrArg Fin.val h.2; omega
        · have := congrArg Fin.val h.2; omega
    rw [h6]
  · rw [ite_eq_right fun h => h4 ⟨h.1, h.2.1, h.2.2.1⟩, ite_eq_right fun h => h4 ⟨h.1, h.2.1, h.2.2.1⟩]
/-- moves can be reversed -/
theorem Move.symm {D' : BookDrawing n k} (hn : 5 ≤ n) (M : Move D D') : Move D' D := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5⟩ := M
  refine ⟨u, v, w, h1, h2, fun e => h3 e.symm, ?_, fun i j a1 a2 a3 a4 => (h5 i j a1 a2 a3 a4).symm⟩
  rw [Move.deg_eq hn h1 h2 h5, Move.deg_eq hn h1 h2 h5]; exact h4.symm
/-- the other diagonals keep their pages -/
theorem Move.agree {D' : BookDrawing n k} (hn : 5 ≤ n) {u v w : Fin n} (h1 : (u.val + 1) % n = v.val) (h2 : (v.val + 1) % n = w.val)
    (h3 : ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ¬ (i = u ∧ j = w) → ¬ (i = w ∧ j = u) → D'.page i j = D.page i j)
    {x y : Nat} (hxy : x + 2 ≤ y) (hyx : y + 2 ≤ x + n) (h4 : ¬ (x % n = u.val ∧ y = x + 2)) (h5 : ¬ (y % n = u.val ∧ y + 2 = x + n)) : D'.col h0 x y = D.col h0 x y := by
  have e3 := step_mod h1 hn
  have e4 := step_mod h2 hn
  have hx := Nat.mod_lt x h0
  have e1 := mod_cases (n := n) x (d := y - x) (by omega)
  rw [show x + (y - x) = y by omega] at e1
  have hv := v.isLt
  have hw := w.isLt
  refine congrArg Fin.val ?_
  rcases e1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · refine h3 _ _ (by show x % n + 2 ≤ y % n; omega) (by show y % n + 2 ≤ x % n + n; omega) (fun h => ?_) fun h => ?_
    · have b1 : x % n = u.val := congrArg Fin.val h.1
      have b2 : y % n = w.val := congrArg Fin.val h.2
      exact h4 ⟨b1, by omega⟩
    · have b1 : x % n = w.val := congrArg Fin.val h.1
      have b2 : y % n = u.val := congrArg Fin.val h.2
      exact h5 ⟨b2, by omega⟩
  · rw [D'.page_symm, D.page_symm]
    refine h3 _ _ (by show y % n + 2 ≤ x % n; omega) (by show x % n + 2 ≤ y % n + n; omega) (fun h => ?_) fun h => ?_
    · have b1 : y % n = u.val := congrArg Fin.val h.1
      have b2 : x % n = w.val := congrArg Fin.val h.2
      exact h5 ⟨b1, by omega⟩
    · have b1 : y % n = w.val := congrArg Fin.val h.1
      have b2 : x % n = u.val := congrArg Fin.val h.2
      exact h4 ⟨b2, by omega⟩
/-- A move does not change the number of crossings of a drawing with the least possible number of crossings. -/
theorem Move.colouring {D' : BookDrawing n k} {m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (hn' : 5 ≤ n) (M : Move D D') (C : Colouring (D.col h0) (D.leaf h0) n k m) : Colouring (D'.col h0) (D'.leaf h0) n k m := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5⟩ := M
  have e3 := step_mod h1 hn'
  have e4 := step_mod h2 hn'
  have hu := u.isLt
  -- the page of the moved diagonal
  have col : ∀ A : BookDrawing n k, A.col h0 u.val (u.val + 2) = (A.page u w).val := by
    intro A
    unfold BookDrawing.col
    congr 2
    · exact Fin.ext (Nat.mod_eq_of_lt hu)
    · refine Fin.ext ?_
      show (u.val + 2) % n = w.val
      rw [← h2, ← h1, Nat.mod_add_mod]
  rw [D.deg_eq h0 hn' v _ h1, D.deg_eq h0 hn' v _ h1, ← col, ← col] at h4
  have h6 : D'.col h0 u.val (u.val + 2) ≠ D.col h0 u.val (u.val + 2) := by
    rw [col, col]; exact fun e => h3 (Fin.ext e)
  have p1 := (C.page _ (C.lt u.val (u.val + 2))).pole_le (v := u.val) (by omega) ((C.one _ _ _ (C.lt _ _) (by omega) (by omega)).2 rfl) hm
  have p2 := (C.page _ (D'.col_lt h0 u.val (u.val + 2))).pole_ge (v := u.val) (by omega) (by omega) (C.zero (D'.col_lt h0 _ _) (by omega) (by omega) fun e => h6 e.symm)
  refine C.move hm hn hn' (D'.circle h0) (D'.col_lt h0) (fun p _ => D'.leaf_cyc h0 p) (fun p a b _ a1 a2 => D'.leaf_one h0 a1 a2) (s := u.val) (fun a b a1 a2 a3 a4 => ?_) h6 (by omega) (by omega)
  refine Move.agree h0 hn' h1 h2 h5 (by omega) (by omega) (fun h => a4 ?_) fun h => ?_
  · have b1 := mod_cases (n := n) u.val (d := a) (by omega)
    rw [Nat.mod_eq_of_lt hu, Nat.add_comm u.val a] at b1
    omega
  · have b1 := mod_cases (n := n) u.val (d := b) (by omega)
    rw [Nat.mod_eq_of_lt hu, Nat.add_comm u.val b] at b1
    omega
end
end KPageCrossing
