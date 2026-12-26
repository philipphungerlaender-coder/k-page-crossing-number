import KPageCrossing.BookMoves
/-! Every drawing with the least possible number of crossings becomes sorted after at most `n` moves. -/
namespace KPageCrossing

/-- the diagonal `a + 1, a + 3` lies on the page of one of the two next longer diagonals -/
def Tidy (c : Nat → Nat → Nat) (a : Nat) : Prop := c (a + 1) (a + 3) = c a (a + 3) ∨ c (a + 1) (a + 3) = c (a + 1) (a + 4)

/-- the diagonal between the two neighbours of the vertex `r + 2` can be moved to the page of one of the two next longer diagonals -/
theorem Colouring.exists_page {c : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k) {r : Nat} (hr : 1 ≤ r) (h0 : ¬ Tidy c r) :
    ∃ q, (q = c r (r + 3) ∨ q = c (r + 1) (r + 4)) ∧ nb (h (c (r + 1) (r + 3))) (r + 2) (r + 4) (r + 1 + n) = nb (h q) (r + 2) (r + 4) (r + 1 + n) := by
  have h1 : c (r + 1) (r + 3) ≠ c r (r + 3) := fun e => h0 (Or.inl e)
  have h2 : c (r + 1) (r + 3) ≠ c (r + 1) (r + 4) := fun e => h0 (Or.inr e)
  have a1 := D.stray_ge hm hn hk hr h1 h2
  have a2 := (D.page _ (D.lt (r + 1) (r + 3))).pole_le (v := r + 1) (by omega) ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).2 rfl) (by omega)
  have a3 : ∀ q, q < k → c (r + 1) (r + 3) ≠ q → m ≤ nb (h q) (r + 2) (r + 4) (r + 1 + n) + 1 := fun q hq e =>
    (D.page q hq).pole_ge (v := r + 1) (by omega) (by omega) (D.zero hq (by omega) (by omega) e)
  rw [show r + 1 + 1 = r + 2 from rfl, show r + 1 + 3 = r + 4 from rfl] at a2
  by_cases h3 : c (r + 1) (r + 4) = c r (r + 3)
  · have a4 := D.inner_le hm hn hk hr h1 h3
    have a5 := a3 _ (D.lt r (r + 3)) h1
    exact ⟨_, Or.inl rfl, by omega⟩
  · rcases D.border_le hm hn h1 h2 h3 with a4 | a4
    · have a5 := a3 _ (D.lt r (r + 3)) h1
      exact ⟨_, Or.inl rfl, by omega⟩
    · have a5 := a3 _ (D.lt (r + 1) (r + 4)) h2
      exact ⟨_, Or.inr rfl, by omega⟩

open Classical in
/-- the drawing after a change of the page of one edge -/
def BookDrawing.put {n k : Nat} (D : BookDrawing n k) (u w : Fin n) (q : Fin k) : BookDrawing n k where
  pos := D.pos
  pos_inj := D.pos_inj
  page i j := if (i = u ∧ j = w) ∨ (i = w ∧ j = u) then q else D.page i j
  page_symm i j := by
    by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
    · rw [ite_eq_left h, ite_eq_left (h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h'.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩)]
      exact D.page_symm i j

section
variable {n k : Nat} (h0 : 0 < n)
/-- a move to a sorted position -/
theorem exists_move {D : BookDrawing n k} {m : Nat} (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k) (C : Colouring (D.col h0) (D.leaf h0) n k m) {a : Nat} (ha : a < n) (h : ¬ Tidy (D.col h0) a) :
    ∃ D' : BookDrawing n k, D'.pos = D.pos ∧ Move D D' ∧ Tidy (D'.col h0) a ∧ ∀ b, b < n → b ≠ a → Tidy (D.col h0) b → Tidy (D'.col h0) b := by
  have cyc : ∀ (A : BookDrawing n k) (x y : Nat), A.col h0 (x + n) (y + n) = A.col h0 x y := fun A x y => by rw [(A.circle h0).per, (A.circle h0).per']
  have e0 : ∀ i, a + n + i = a + i + n := fun i => by omega
  have h1 : ¬ Tidy (D.col h0) (a + n) := fun h2 => h (by
    unfold Tidy at h2 ⊢
    rw [e0, e0, e0, cyc, cyc, cyc] at h2; exact h2)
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
  -- the other diagonals
  have same : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → ¬ (x % n = (a + 1) % n ∧ y = x + 2) → ¬ (y % n = (a + 1) % n ∧ y + 2 = x + n) → (D.put u w ⟨q, q3⟩).col h0 x y = D.col h0 x y := fun x y a1 a2 a3 a4 =>
    Move.agree h0 (by omega) u1 v1 h2 a1 a2 a3 a4
  refine ⟨D.put u w ⟨q, q3⟩, rfl, ⟨u, v, w, u1, v1, by rw [h3]; exact h4, ?_, h2⟩, ?_, ?_⟩
  · have s1 : (a + n + 1 + 1) % n = v.val := by show _ = (a + 2) % n; rw [show a + n + 1 + 1 = a + 2 + n by omega, Nat.add_mod_right]
    rw [h3, D.deg_eq h0 (by omega) v _ s1, D.deg_eq h0 (by omega) v _ s1, uw]
    exact q2
  · unfold Tidy
    have h5 : (D.put u w ⟨q, q3⟩).col h0 (a + 1) (a + 3) = q := congrArg Fin.val h3
    rw [h5, same a (a + 3) (by omega) (by omega) (fun h => by omega) (fun h => by omega), same (a + 1) (a + 4) (by omega) (by omega) (fun h => by omega) (fun h => by omega)]
    exact q1
  · intro b hb hab h5
    unfold Tidy at h5 ⊢
    have h6 : (b + 1) % n ≠ (a + 1) % n := by
      have a1 := mod_cases (n := n) a (d := 1) (by omega)
      have a2 := mod_cases (n := n) b (d := 1) (by omega)
      rw [Nat.mod_eq_of_lt ha] at a1
      rw [Nat.mod_eq_of_lt hb] at a2
      omega
    rw [same (b + 1) (b + 3) (by omega) (by omega) (fun h => h6 h.1) (fun h => by omega), same b (b + 3) (by omega) (by omega) (fun h => by omega) (fun h => by omega),
      same (b + 1) (b + 4) (by omega) (by omega) (fun h => by omega) (fun h => by omega)]
    exact h5

/-- a sequence of moves to a sorted drawing -/
theorem exists_chain {D : BookDrawing n k} {m : Nat} (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k) (C : Colouring (D.col h0) (D.leaf h0) n k m) : ∀ T, T ≤ n →
    ∃ (N : Nat) (E : Nat → BookDrawing n k), N ≤ T ∧ E 0 = D ∧ (∀ t, (E t).pos = D.pos) ∧ (∀ t, t < N → Move (E t) (E (t + 1))) ∧ Colouring ((E N).col h0) ((E N).leaf h0) n k m ∧ ∀ a, a < T → Tidy ((E N).col h0) a
  | 0, _ => ⟨0, fun _ => D, Nat.le_refl _, rfl, fun _ => rfl, fun t ht => by omega, C, fun a ha => by omega⟩
  | T + 1, hT => by
    obtain ⟨N, E, e1, e2, e3, e4, e5, e6⟩ := exists_chain hm hn hk C T (by omega)
    rcases Classical.em (Tidy ((E N).col h0) T) with h1 | h1
    · refine ⟨N, E, by omega, e2, e3, e4, e5, fun a ha => ?_⟩
      rcases Nat.lt_or_ge a T with h2 | h2
      · exact e6 a h2
      · rw [show a = T by omega]; exact h1
    · obtain ⟨D', d1, d2, d3, d4⟩ := exists_move h0 hm hn hk e5 (a := T) (by omega) h1
      have f1 : ∀ t, t ≤ N → (if t ≤ N then E t else D') = E t := fun t ht => ite_eq_left ht
      have f2 : (if N + 1 ≤ N then E (N + 1) else D') = D' := ite_eq_right (by omega)
      refine ⟨N + 1, fun t => if t ≤ N then E t else D', by omega, (f1 0 (Nat.zero_le _)).trans e2, fun t => ?_, fun t ht => ?_, ?_, fun a ha => ?_⟩
      · show (if t ≤ N then E t else D').pos = D.pos
        split
        · exact e3 t
        · exact d1.trans (e3 N)
      · show Move (if t ≤ N then E t else D') (if t + 1 ≤ N then E (t + 1) else D')
        rw [f1 t (by omega)]
        rcases Nat.lt_or_ge t N with h2 | h2
        · rw [f1 (t + 1) h2]; exact e4 t h2
        · rw [show t = N by omega, f2]; exact d2
      · show Colouring ((if N + 1 ≤ N then E (N + 1) else D').col h0) ((if N + 1 ≤ N then E (N + 1) else D').leaf h0) n k m
        rw [f2]; exact d2.colouring h0 (by omega) (by omega) (by omega) e5
      · show Tidy ((if N + 1 ≤ N then E (N + 1) else D').col h0) a
        rw [f2]
        rcases Nat.lt_or_ge a T with h2 | h2
        · exact d4 a (by omega) (by omega) (e6 a h2)
        · rw [show a = T by omega]; exact d3
end
end KPageCrossing
