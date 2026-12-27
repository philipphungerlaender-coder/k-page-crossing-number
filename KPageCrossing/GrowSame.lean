import KPageCrossing.Grow
import KPageCrossing.Count
/-! Two optimal drawings with the same code are the same up to a permutation of the pages. -/
namespace KPageCrossing

theorem Val.num_inj {x y : Nat} (h : Val.num x = Val.num y) : x = y := congrArg Prod.fst h

section
variable {n k m s : Nat} (h0 : 0 < n) (hm : 7 ≤ m) (hk : 3 ≤ k) (hs : n = k * m + s) (hs1 : 1 ≤ s) (hsk : s ≤ k)
include hm hk hs hs1 hsk
/-- the number of steps of the size `m + b` -/
theorem length_steps {D : BookDrawing n k} (C : Colouring (D.col h0) (D.leaf h0) n k m) {b r j : Nat} (hb : (b = 1 ∧ r = s) ∨ (b = 0 ∧ r = k - s)) (hj : cutA n m j < cutA n m (j + 1)) : (pick m (bnd h0 m D j) k b).length = 2 * r := by
  obtain ⟨hn, _, _⟩ := size_facts hm hk hs hs1 hsk
  have := (num_numb h0 hm hk hs hs1 hsk C).length_pick (cutA_win hm (by omega) hj) (fun t => (bnd_spec h0 hm hk hs hs1 hsk C hj t).1) hs hsk
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this.1
  · exact this.2

variable {D D' : BookDrawing n k} (C : Colouring (D.col h0) (D.leaf h0) n k m) (C' : Colouring (D'.col h0) (D'.leaf h0) n k m) {b r E : Nat} (hb : (b = 1 ∧ r = s) ∨ (b = 0 ∧ r = k - s)) (hE : (8 * k) ^ 4 ≤ E)
  (h : ∀ j, j ∈ slots k r E → drawCode h0 m b D j = drawCode h0 m b D' j)
include C C' hb h
omit hb in
/-- the first window -/
theorem same_first : ∀ t, t ≤ 2 * k + 1 → bnd h0 m D 0 t = bnd h0 m D' 0 t := by
  obtain ⟨hn, _, _⟩ := size_facts hm hk hs hs1 hsk
  have hj := first_window hm (show 2 * m + 1 ≤ n by omega)
  intro t
  induction t with
  | zero => intro _; exact Val.num_inj (h .pos (List.mem_append_left _ List.mem_cons_self))
  | succ t ih =>
    intro ht
    have e := Val.num_inj (h (.gap t) (mem_gap (by omega)))
    have c := (num_numb h0 hm hk hs hs1 hsk C).cut_gap (cutA_win hm (by omega) hj) (bnd_spec h0 hm hk hs hs1 hsk C hj t).1 (bnd_spec h0 hm hk hs hs1 hsk C hj (t + 1)).1
    have c' := (num_numb h0 hm hk hs hs1 hsk C').cut_gap (cutA_win hm (by omega) hj) (bnd_spec h0 hm hk hs hs1 hsk C' hj t).1 (bnd_spec h0 hm hk hs hs1 hsk C' hj (t + 1)).1
    have := ih (by omega)
    omega
/-- all windows, one after the other -/
theorem same_below : ∀ j, j ≤ 2 * k → ∀ l, 3 ≤ l → l < cutA n m j → Same (num h0 D) (num h0 D') n k (6 * k) l := by
  obtain ⟨hn, _, _⟩ := size_facts hm hk hs hs1 hsk
  have Q := num_numb h0 hm hk hs hs1 hsk C
  have Q' := num_numb h0 hm hk hs hs1 hsk C'
  intro j
  induction j with
  | zero => intro _ l h1 h2; exact absurd h2 (Nat.not_lt.2 h1)
  | succ j ih =>
    intro hj2 l h1 h2
    rcases Nat.lt_or_ge l (cutA n m j) with h3 | h3
    · exact ih (by omega) l h1 h3
    have hj : cutA n m j < cutA n m (j + 1) := by omega
    have w := cutA_win hm (by omega) hj
    have hd := fun t => (bnd_spec h0 hm hk hs hs1 hsk C hj t).1
    have hd' := fun t => (bnd_spec h0 hm hk hs hs1 hsk C' hj t).1
    -- the boundaries are the same
    have e : ∀ t, t ≤ 2 * k + 1 → bnd h0 m D j t = bnd h0 m D' j t := by
      cases j with
      | zero => exact same_first h0 hm hk hs hs1 hsk C C' h
      | succ j =>
        obtain ⟨r1, r2⟩ := refA_mem hm (show 2 * m + 1 ≤ n by omega) j
        exact Q.ref_same Q' w hd hd' (ih (by omega) _ r1 (by omega)) (ih (by omega) _ (by omega) r2) (by omega)
    -- the first diagonals of the divided classes
    have f : ∀ t, t < 2 * k → fst1 (num h0 D) m (cutA n m j) (cutA n m (j + 1) - 1) (6 * k) (bnd h0 m D j) (t + 1) = fst1 (num h0 D') m (cutA n m j) (cutA n m (j + 1) - 1) (6 * k) (bnd h0 m D' j) (t + 1) := fun t ht => by
      have e := Val.num_inj (h (.fst j t) (mem_fst (by omega) ht))
      cases x : fst1 (num h0 D) m (cutA n m j) (cutA n m (j + 1) - 1) (6 * k) (bnd h0 m D j) (t + 1) <;> cases y : fst1 (num h0 D') m (cutA n m j) (cutA n m (j + 1) - 1) (6 * k) (bnd h0 m D' j) (t + 1) <;> simp [x, y, hj] at e ⊢
    refine Q.window_same Q' w hd hd' e (b := b) (by omega) f (fun t ht l => ?_) (fun t ht => (f t ht).symm) h3 (by omega)
    -- the pairs of sets
    obtain ⟨p, p1, p2⟩ := List.getElem_of_mem ht
    have p3 := length_steps h0 hm hk hs hs1 hsk C hb hj
    have q1 : pstep h0 m b D j p = t := by unfold pstep; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p1]; exact p2
    have q2 : pstep h0 m b D' j p = t := by unfold pstep; rw [← Numb.pick_congr (m := m) e b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p1]; exact p2
    have g := h (.duo j p) (mem_duo (by omega) (by omega))
    rw [drawCode_duo h0 m b D hj, drawCode_duo h0 m b D' hj, q1, q2] at g
    injection g with _ g
    injection g with g1 g2
    exact ⟨congrFun g1 l, congrFun g2 l⟩
/-- the numbers of the long diagonals are the same -/
theorem same_num {a b : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) : num h0 D a b = num h0 D' a b := by
  obtain ⟨hn, hkm, hkn⟩ := size_facts hm hk hs hs1 hsk
  have Q := num_numb h0 hm hk hs hs1 hsk C
  have Q' := num_numb h0 hm hk hs hs1 hsk C'
  have z := num_zero h0 D
  have z' := num_zero h0 D'
  have row : ∀ {c l : Nat}, 3 ≤ l → 2 * l ≤ n → l ≤ c → (c + l) % 2 = 0 → c + l ≤ 4 * n → cel (num h0 D) c l = cel (num h0 D') c l := by
    intro c l a1 a2 a3 a4 a5
    refine Q.same_row Q' (by omega) z z' a1 a2 (by omega) (same_below h0 hm hk hs hs1 hsk C C' hb h (2 * k) (Nat.le_refl _) l a1 ?_) a3 a4 a5
    rw [cutA_last hm (by omega) hkm]; omega
  have small : ∀ {a b : Nat}, a + 3 ≤ b → b + 3 ≤ a + n → a < n → num h0 D a b = num h0 D' a b := by
    intro a b h1 h2 h3
    rcases Nat.lt_or_ge n (2 * (b - a)) with h4 | h4
    · have e1 := row (c := a + b + n) (l := a + n - b) (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold cel at e1
      rw [show (a + b + n - (a + n - b)) / 2 = b by omega, show (a + b + n + (a + n - b)) / 2 = a + n by omega, Q.flip a b h1 h2, Q'.flip a b h1 h2] at e1
      omega
    · have e1 := row (c := a + b) (l := b - a) (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold cel at e1
      rw [show (a + b - (b - a)) / 2 = a by omega, show (a + b + (b - a)) / 2 = b by omega] at e1
      exact e1
  -- full turns
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rcases Nat.lt_or_ge a n with h3 | h3
    · exact small h1 h2 h3
    · obtain ⟨x, rfl⟩ : ∃ x, a = x + n := ⟨a - n, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = y + n := ⟨b - n, by omega⟩
      rw [Q.full_turn (a := x) (b := y) (by omega) (by omega), Q'.full_turn (a := x) (b := y) (by omega) (by omega), ih x (by omega) (by omega) (by omega)]
include hE
/-- the pages are the same, up to a permutation -/
theorem same_pages : SamePages D D' := by
  obtain ⟨hn, hkm, hkn⟩ := size_facts hm hk hs hs1 hsk
  have hn9 : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2) := ⟨by omega, by omega⟩
  let f := resf (num h0 D) (D.col h0) n k
  let f' := resf (num h0 D') (D'.col h0) n k
  have F := fun {p} (hp : p < k) => C.resf_spec (by omega) hn9 (by omega) hp
  have F' := fun {p} (hp : p < k) => C'.resf_spec (by omega) hn9 (by omega) hp
  -- the long diagonals
  have long : ∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → a < n → f (D.col h0 a b) = f' (D'.col h0 a b) := by
    intro a b h1 h2 h3
    have e := same_num h0 hm hk hs hs1 hsk C C' hb h h1 h2
    have e1 := ((F (D.col_lt h0 a b)).2 a b h1 h2).1 rfl
    have e2 := ((F' (D'.col_lt h0 a b)).2 a b h1 h2).1 rfl
    show resf (num h0 D) (D.col h0) n k (D.col h0 a b) = resf (num h0 D') (D'.col h0) n k (D'.col h0 a b)
    unfold num at e ⊢
    rw [← e1, ← e2, e]
  -- the short diagonals
  have cc : cand (num h0 D) n k m = cand (num h0 D') n k m := cand_congr (by omega) (by omega) fun a b h1 h2 => same_num h0 hm hk hs hs1 hsk C C' hb h h1 h2
  have L := Nat.le_trans (length_cand (num_numb h0 hm hk hs hs1 hsk C) hm (by omega)) hE
  have cyc : ∀ (A : BookDrawing n k) (x y : Nat), A.col h0 (x + n) (y + n) = A.col h0 x y := fun A x y => by rw [(A.circle h0).per, (A.circle h0).per']
  have short : ∀ i, i < n → f (D.col h0 (i + 2) (i + 4)) = f' (D'.col h0 (i + 2) (i + 4)) := by
    intro i hi
    by_cases h3 : i ∈ cand (num h0 D) n k m
    · obtain ⟨t, t1, t2⟩ := List.getElem_of_mem h3
      have t3 : (cand (num h0 D) n k m).getD t n = i := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t1]; exact t2
      have d1 := Val.num_inj (h (.short t) (mem_short (by omega)))
      rw [← cc, t3] at d1
      exact d1
    · have h4 : ¬ i ∈ cand (num h0 D') n k m := cc ▸ h3
      have e1 : D.col h0 (i + 2) (i + 4) = D.col h0 (i + 1) (i + 4) := Classical.byContradiction fun e => h3 (C.exc_sub h0 hm (by omega) (by omega) hkm (mem_exc.2 ⟨hi, e⟩))
      have e2 : D'.col h0 (i + 2) (i + 4) = D'.col h0 (i + 1) (i + 4) := Classical.byContradiction fun e => h4 (C'.exc_sub h0 hm (by omega) (by omega) hkm (mem_exc.2 ⟨hi, e⟩))
      rw [e1, e2]
      rcases Nat.lt_or_ge (i + 1) n with h5 | h5
      · exact long _ _ (by omega) (by omega) h5
      · have h6 := long 0 3 (by omega) (by omega) h0
        have e3 : i + 1 = 0 + n := by omega
        have e4 : i + 4 = 3 + n := by omega
        rw [e3, e4, cyc, cyc]; exact h6
  have all : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → f (D.page i j).val = f' (D'.page i j).val := by
    intro i j h1 h2
    rw [← D.col_val h0, ← D'.col_val h0]
    have hi := i.isLt
    have hj := j.isLt
    rcases (by omega : (i.val + 3 ≤ j.val ∧ j.val + 3 ≤ i.val + n) ∨ j.val = i.val + 2 ∨ j.val + 2 = i.val + n) with h3 | h3 | h3
    · exact long _ _ h3.1 h3.2 hi
    · rcases Nat.lt_or_ge i.val 2 with h4 | h4
      · have := short (i.val + n - 2) (by omega)
        rw [show i.val + n - 2 + 2 = i.val + n by omega, show i.val + n - 2 + 4 = j.val + n by omega, cyc, cyc] at this
        exact this
      · have := short (i.val - 2) (by omega)
        rw [show i.val - 2 + 2 = i.val by omega, show i.val - 2 + 4 = j.val by omega] at this
        exact this
    · have := short (j.val - 2) (by omega)
      rw [show j.val - 2 + 2 = j.val by omega, show j.val - 2 + 4 = i.val + n by omega, (D.circle h0).flip, (D'.circle h0).flip] at this
      exact this
  intro i j x y h1 h2 h3 h4
  have a1 := all i j h1 h2
  have a2 := all x y h3 h4
  constructor
  · intro e
    have e1 : f' (D'.page i j).val = f' (D'.page x y).val := by rw [← a1, ← a2, e]
    exact Fin.ext (C'.resf_inj (by omega) hn9 (by omega) (D'.page i j).isLt (D'.page x y).isLt e1)
  · intro e
    have e1 : f (D.page i j).val = f (D.page x y).val := by rw [a1, a2, e]
    exact Fin.ext (C.resf_inj (by omega) hn9 (by omega) (D.page i j).isLt (D.page x y).isLt e1)
end
end KPageCrossing
