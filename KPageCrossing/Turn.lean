import KPageCrossing.Burnside
import KPageCrossing.ThreeSame
import KPageCrossing.Symmetry
/-! Rotations and reflections of the circle: they do not change the number of crossings, and the drawings with the same pages. -/
namespace KPageCrossing

/-! ## One page after a rotation or a reflection -/
theorem Cyc.res {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) (a b : Nat) : h a b = h (a % n) (b % n) := by
  have e : ∀ x, x = x % n + x / n * n := fun x => by have := Nat.div_add_mod x n; rw [Nat.mul_comm] at this; omega
  have h1 := H.mul (a / n) (a % n) b
  have h2 := H.mul (b / n) (b % n) (a % n)
  rw [← e] at h1 h2
  rw [h1, H.symm, h2, H.symm]
theorem Cyc.congr {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {a b a' b' : Nat} (h1 : a % n = a' % n) (h2 : b % n = b' % n) : h a b = h a' b' := by
  rw [H.res a b, h1, h2, ← H.res a' b']
/-- the vertex `s - x`, as a natural number for all `x` -/
def mir (n s x : Nat) : Nat := s + x * (n - 1)
theorem mir_add {n : Nat} (h0 : 0 < n) (s x : Nat) : mir n s x + x = s + x * n := by
  unfold mir
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
theorem mir_mod {n s x N : Nat} (h0 : 0 < n) (h1 : N % n = s % n) (h2 : x ≤ N) : mir n s x % n = (N - x) % n := by
  refine cancel_mod (s := x) ?_
  rw [mir_add h0, Nat.sub_add_cancel h2, h1, Nat.add_mul_mod_self_right]
theorem exists_big {n : Nat} (h0 : 0 < n) (s p : Nat) : ∃ N, N % n = s % n ∧ p + n ≤ N := by
  refine ⟨s + n * (p + 1), Nat.add_mul_mod_self_left _ _ _, ?_⟩
  have := Nat.le_mul_of_pos_left p h0
  rw [Nat.mul_succ]; omega
theorem Page.turn {h : Nat → Nat → Nat} {n m : Nat} (P : Page h n m) (s : Nat) : Page (fun x y => h (x + s) (y + s)) n m where
  H := P.H.shift s
  le a b p h1 h2 h3 := by
    have := P.le (a + s) (b + s) (p + s) (by omega) (by omega) (by omega)
    rw [nb_shift, nb_shift, show b + 1 + s = b + s + 1 by omega, show a + n + s = a + s + n by omega]
    rw [show b + s - (a + s) - 1 = b - a - 1 by omega] at this
    exact this
  ge a b p h1 h2 h3 := by
    have := P.ge (a + s) (b + s) (p + s) (by omega) (by omega) (by omega)
    rw [nb_shift, nb_shift, show b + 1 + s = b + s + 1 by omega, show a + n + s = a + s + n by omega]
    rw [show b + s - (a + s) - 1 = b - a - 1 by omega, show p + s - (b + s) - 1 = p - b - 1 by omega, show a + s + n - (p + s) = a + n - p by omega] at this
    exact this
section
variable {h : Nat → Nat → Nat} {n m : Nat} (h0 : 0 < n) (H : Cyc h n)
include h0 H
theorem nb_mir {s N a p q : Nat} (h1 : N % n = s % n) (h2 : a ≤ N) (h3 : p ≤ q) (h4 : q ≤ N) : nb (fun x y => h (mir n s x) (mir n s y)) a p q = nb h (N - a) (N - q + 1) (N - p + 1) := by
  unfold nb cnt
  rw [show N - p + 1 - (N - q + 1) = q - p by omega, ← sumN_rev (fun t => h (N - a) (N - q + 1 + t)) (q - p)]
  refine sumN_congr fun t ht => ?_
  refine H.congr (mir_mod h0 h1 h2) ?_
  rw [mir_mod h0 h1 (show p + t ≤ N by omega)]; congr 1; omega
theorem Cyc.mirror (s : Nat) : Cyc (fun x y => h (mir n s x) (mir n s y)) n where
  le _ _ := H.le _ _
  symm _ _ := H.symm _ _
  per a b := H.congr (by unfold mir; rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_mul_mod_self_left]) rfl
  next a := by
    obtain ⟨N, h1, h2⟩ := exists_big h0 s (a + 1)
    show h (mir n s a) (mir n s (a + 1)) = 0
    rw [H.congr (mir_mod h0 h1 (by omega)) (mir_mod h0 h1 (show a + 1 ≤ N by omega)), show N - a = N - (a + 1) + 1 by omega, H.symm]
    exact H.next _
end
theorem Page.mirror {h : Nat → Nat → Nat} {n m : Nat} (h0 : 0 < n) (P : Page h n m) (s : Nat) : Page (fun x y => h (mir n s x) (mir n s y)) n m := by
  -- the same pair of vertices in the other direction
  have key : ∀ a b p, a < b → b < p → p ≤ a + n → ∃ a' b' p', a' < b' ∧ b' < p' ∧ p' ≤ a' + n ∧ nb (fun x y => h (mir n s x) (mir n s y)) a (b + 1) p = nb h b' p' (a' + n) ∧
      nb (fun x y => h (mir n s x) (mir n s y)) b p (a + n) = nb h a' (b' + 1) p' ∧ h (mir n s a) (mir n s b) = h a' b' ∧ b' - a' = b - a ∧ p' - b' - 1 = a + n - p ∧ a' + n - p' = p - b - 1 := by
    intro a b p h1 h2 h3
    obtain ⟨N, h4, h5⟩ := exists_big h0 s p
    refine ⟨N - b, N - a, N - p + 1 + n, by omega, by omega, by omega, ?_, ?_, ?_, by omega, by omega, by omega⟩
    · rw [nb_mir h0 P.H h4 (by omega) (by omega) (by omega), nb_per' P.H, show N - (b + 1) + 1 = N - b by omega]
    · rw [nb_mir h0 P.H h4 (by omega) (by omega) (by omega), ← nb_per' P.H, show N - (a + n) + 1 + n = N - a + 1 by omega]
    · rw [P.H.congr (mir_mod h0 h4 (by omega)) (mir_mod h0 h4 (show b ≤ N by omega)), P.H.symm]
  refine ⟨P.H.mirror h0 s, fun a b p h1 h2 h3 => ?_, fun a b p h1 h2 h3 => ?_⟩
  · obtain ⟨a', b', p', g1, g2, g3, e1, e2, e3, e4, e5, e6⟩ := key a b p h1 h2 h3
    have := P.le a' b' p' g1 g2 g3
    show _ ∨ _ ∨ _ + _ + (1 - h (mir n s a) (mir n s b)) * _ ≤ m
    rw [e1, e2, e3, ← e4]
    generalize (1 - h a' b') * (b' - a' - 1) = z at *
    omega
  · obtain ⟨a', b', p', g1, g2, g3, e1, e2, e3, e4, e5, e6⟩ := key a b p h1 h2 h3
    have := P.ge a' b' p' g1 g2 g3
    show _ ∨ _ ∨ m ≤ _ + _ + (1 - h (mir n s a) (mir n s b)) * _ + 1
    rw [e1, e2, e3, ← e4]
    generalize (1 - h a' b') * (b' - a' - 1) = z at *
    omega

/-! ## Drawings after a map of the vertices -/
/-- the drawing in which the edge `i j` lies on the page of the edge `σ i, σ j` of `D` -/
def BookDrawing.pull {n k : Nat} (D : BookDrawing n k) (σ : Fin n → Fin n) : BookDrawing n k where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := D.page (σ i) (σ j)
  page_symm _ _ := D.page_symm _ _
def turn {n : Nat} (h0 : 0 < n) (a : Nat) (i : Fin n) : Fin n := ⟨(i.val + a) % n, Nat.mod_lt _ h0⟩
def mirr {n : Nat} (h0 : 0 < n) (s : Nat) (i : Fin n) : Fin n := ⟨(s + (n - i.val)) % n, Nat.mod_lt _ h0⟩

section
variable {n k : Nat} (D : BookDrawing n k) (h0 : 0 < n)
theorem BookDrawing.leaf_val (p x y : Nat) : D.leaf h0 p x y = if 1 ≤ level n (x % n) (y % n) ∧ D.col h0 x y = p then 1 else 0 := by
  have h1 := Nat.mod_lt x h0
  have h2 := Nat.mod_lt y h0
  have e : D.col h0 (min (x % n) (y % n)) (max (x % n) (y % n)) = D.col h0 x y := by
    have e1 : ∀ a b, D.col h0 (a % n) (b % n) = D.col h0 a b := fun a b => by unfold BookDrawing.col; simp only [Nat.mod_mod]
    rcases Nat.le_total (x % n) (y % n) with h | h
    · rw [Nat.min_eq_left h, Nat.max_eq_right h, e1]
    · rw [Nat.min_eq_right h, Nat.max_eq_left h, e1, (D.circle h0).symm]
  unfold BookDrawing.leaf onCircle pg
  rw [e]
  by_cases h3 : 1 ≤ level n (x % n) (y % n)
  · rw [ite_eq_left (by unfold level at h3; omega)]
    by_cases h4 : D.col h0 x y = p
    · rw [ite_eq_left h4, ite_eq_left ⟨h3, h4⟩]
    · rw [ite_eq_right h4, ite_eq_right fun h => h4 h.2]
  · rw [ite_eq_right (by unfold level at h3; omega), ite_eq_right fun h => h3 h.1]
theorem pull_turn_col (a x y : Nat) : (D.pull (turn h0 a)).col h0 x y = D.col h0 (x + a) (y + a) := by
  show (D.page ⟨(x % n + a) % n, _⟩ ⟨(y % n + a) % n, _⟩).val = _
  unfold BookDrawing.col; simp only [Nat.mod_add_mod]
include h0 in
theorem mirr_mod (s x : Nat) : (s + (n - x % n)) % n = mir n s x % n := by
  refine cancel_mod (s := x) ?_
  have h1 := Nat.mod_lt x h0
  rw [mir_add h0, Nat.add_mul_mod_self_right, ← Nat.add_mod_mod, show s + (n - x % n) + x % n = s + n by omega, Nat.add_mod_right]
theorem pull_mirr_col (s x y : Nat) : (D.pull (mirr h0 s)).col h0 x y = D.col h0 (mir n s x) (mir n s y) := by
  show (D.page ⟨(s + (n - x % n)) % n, _⟩ ⟨(s + (n - y % n)) % n, _⟩).val = _
  unfold BookDrawing.col; simp only [mirr_mod h0]
theorem pull_turn_colouring {m a : Nat} (C : Colouring (D.col h0) (D.leaf h0) n k m) : Colouring ((D.pull (turn h0 a)).col h0) ((D.pull (turn h0 a)).leaf h0) n k m where
  C := BookDrawing.circle _ h0
  lt := BookDrawing.col_lt _ h0
  one _ _ _ _ h1 h2 := BookDrawing.leaf_one _ h0 h1 h2
  page p hp := by
    have e : (D.pull (turn h0 a)).leaf h0 p = fun x y => D.leaf h0 p (x + a) (y + a) := by
      funext x y
      rw [BookDrawing.leaf_val, BookDrawing.leaf_val, pull_turn_col, ← Nat.mod_add_mod x, ← Nat.mod_add_mod y, level_rotate (Nat.mod_lt _ h0) (Nat.mod_lt _ h0)]
    rw [e]; exact (C.page p hp).turn a
theorem pull_mirr_colouring {m s : Nat} (C : Colouring (D.col h0) (D.leaf h0) n k m) : Colouring ((D.pull (mirr h0 s)).col h0) ((D.pull (mirr h0 s)).leaf h0) n k m where
  C := BookDrawing.circle _ h0
  lt := BookDrawing.col_lt _ h0
  one _ _ _ _ h1 h2 := BookDrawing.leaf_one _ h0 h1 h2
  page p hp := by
    have e : (D.pull (mirr h0 s)).leaf h0 p = fun x y => D.leaf h0 p (mir n s x) (mir n s y) := by
      funext x y
      have e1 : ∀ x, (mir n s x % n + x % n) % n = s % n := fun x => by rw [← Nat.add_mod, mir_add h0, Nat.add_mul_mod_self_right]
      rw [BookDrawing.leaf_val, BookDrawing.leaf_val, pull_mirr_col, level_reflect (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) (e1 x) (e1 y)]
    rw [e]; exact (C.page p hp).mirror h0 s
end
end KPageCrossing
