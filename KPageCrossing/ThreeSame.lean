import KPageCrossing.ThreeCode
/-! Sorted drawings with the same pages have the same numbers, up to a constant. -/
namespace KPageCrossing

/-- two drawings with the same pages, up to a permutation of the pages; edges between consecutive vertices on the circle are not considered -/
def SamePages {n k : Nat} (D D' : BookDrawing n k) : Prop :=
  ∀ i j x y : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → x.val + 2 ≤ y.val → y.val + 2 ≤ x.val + n → (D.page i j = D.page x y ↔ D'.page i j = D'.page x y)

/-- every diagonal is a diagonal between two of the vertices `0, …, n - 1` -/
theorem fin_diagonal {n : Nat} (h0 : 0 < n) {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) :
    ∃ i j : Fin n, i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n ∧ ∀ {k : Nat} (D : BookDrawing n k), D.col h0 a b = (D.page i j).val := by
  have h3 := Nat.mod_lt a h0
  have h6 : ∀ {k : Nat} (D : BookDrawing n k), D.col h0 a b = D.col h0 (a % n) (a % n + (b - a)) := fun D => by
    unfold BookDrawing.col
    congr 2
    · exact Fin.ext (Nat.mod_mod _ _).symm
    · exact Fin.ext (by show b % n = (a % n + (b - a)) % n; rw [Nat.mod_add_mod, show a + (b - a) = b by omega])
  rcases Nat.lt_or_ge (a % n + (b - a)) n with h7 | h7
  · exact ⟨⟨a % n, h3⟩, ⟨a % n + (b - a), h7⟩, by show a % n + 2 ≤ a % n + (b - a); omega, by show a % n + (b - a) + 2 ≤ a % n + n; omega,
      fun D => (h6 D).trans (D.col_val h0 ⟨a % n, h3⟩ ⟨a % n + (b - a), h7⟩)⟩
  · obtain ⟨d, hd⟩ : ∃ d, a % n + (b - a) = d + n := ⟨a % n + (b - a) - n, by omega⟩
    refine ⟨⟨d, by omega⟩, ⟨a % n, h3⟩, by show d + 2 ≤ a % n; omega, by show a % n + 2 ≤ d + n; omega, fun D => ?_⟩
    rw [h6, hd, (D.circle h0).flip]
    exact D.col_val h0 ⟨d, by omega⟩ ⟨a % n, h3⟩
theorem SamePages.col {n k : Nat} {D D' : BookDrawing n k} (h : SamePages D D') (h0 : 0 < n) {a b x y : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : x + 2 ≤ y) (h4 : y + 2 ≤ x + n) :
    D.col h0 a b = D.col h0 x y ↔ D'.col h0 a b = D'.col h0 x y := by
  obtain ⟨i, j, i1, i2, i3⟩ := fin_diagonal h0 h1 h2
  obtain ⟨u, v, u1, u2, u3⟩ := fin_diagonal h0 h3 h4
  rw [i3, i3, u3, u3]
  have := h i j u v i1 i2 u1 u2
  exact ⟨fun e => congrArg Fin.val (this.1 (Fin.ext e)), fun e => congrArg Fin.val (this.2 (Fin.ext e))⟩
theorem SamePages.symm {n k : Nat} {D D' : BookDrawing n k} (h : SamePages D D') : SamePages D' D := fun i j x y h1 h2 h3 h4 => (h i j x y h1 h2 h3 h4).symm
theorem SamePages.trans {n k : Nat} {D D' D'' : BookDrawing n k} (h : SamePages D D') (h' : SamePages D' D'') : SamePages D D'' :=
  fun i j x y h1 h2 h3 h4 => (h i j x y h1 h2 h3 h4).trans (h' i j x y h1 h2 h3 h4)

section
variable {c c' P P' : Nat → Nat → Nat} {n k m : Nat} (S : Sorted c P n k) (S' : Sorted c' P' n k) (W : Width P n m) (W' : Width P' n m) (hm : 2 ≤ m) (hn : 5 ≤ n) (hk : 2 ≤ k)
  (h : ∀ a b x y, a + 2 ≤ b → b + 2 ≤ a + n → x + 2 ≤ y → y + 2 ≤ x + n → (c a b = c x y ↔ c' a b = c' x y))
include S W hm hn
omit S' W' hk h in
/-- the numbers of two diagonals that are next to each other -/
theorem Sorted.next_number {a b a' b' : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : a' + 2 ≤ b') (h4 : b' + 2 ≤ a' + n) (h5 : a ≤ a') (h6 : a' ≤ a + 1) (h7 : b ≤ b') (h8 : b' ≤ b + 1) :
    P a b ≤ P a' b' ∧ P a' b' ≤ P a b + 1 :=
  ⟨S.le hn h5 h7 h1 h2 h3 h4, Nat.le_trans (S.le hn (a' := a + 1) (b' := b + 1) h6 h8 h3 h4 (by omega) (by omega)) ((W a (a + 1) b (b + 1) (by omega) (by omega) (by omega) (by omega)).1 (by omega))⟩
include S' W' hk h
/-- Two sorted drawings with the same pages have the same numbers, up to a constant. -/
theorem Sorted.same_numbers {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : P a b + P' 0 2 = P' a b + P 0 2 := by
  have step : ∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → a' ≤ a + 1 → b ≤ b' → b' ≤ b + 1 → P a b + P' 0 2 = P' a b + P 0 2 → P a' b' + P' 0 2 = P' a' b' + P 0 2 := by
    intro a b a' b' a1 a2 a3 a4 a5 a6 a7 a8 a9
    have b1 := S.next_number W hm hn a1 a2 a3 a4 a5 a6 a7 a8
    have b2 := S'.next_number W' hm hn a1 a2 a3 a4 a5 a6 a7 a8
    have b3 := h a b a' b' a1 a2 a3 a4
    rw [S.same a b a' b' a1 a2 a3 a4, S'.same a b a' b' a1 a2 a3 a4] at b3
    have key : ∀ x, x % k ≠ (x + 1) % k := fun x e => by
      have := eq_of_res e (by omega) (by omega); omega
    rcases (by omega : P a' b' = P a b ∨ P a' b' = P a b + 1) with c1 | c1 <;> rcases (by omega : P' a' b' = P' a b ∨ P' a' b' = P' a b + 1) with c2 | c2
    · omega
    · rw [c1, c2] at b3; exact absurd (b3.1 rfl) (key _)
    · rw [c1, c2] at b3; exact absurd (b3.2 rfl) (key _)
    · omega
  have base : ∀ a, P a (a + 2) + P' 0 2 = P' a (a + 2) + P 0 2 := by
    intro a
    induction a with
    | zero => rw [Nat.zero_add]; omega
    | succ a ih =>
      exact step a (a + 3) (a + 1) (a + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (step a (a + 2) a (a + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih)
  induction b, h1 using le_induction with
  | base => exact base a
  | succ b h1 ih => exact step a b a (b + 1) h1 (by omega) (by omega) h2 (by omega) (by omega) (by omega) (by omega) (ih (by omega))
end

/-! ## The first classes with given numbers -/
theorem First.unique {P : Nat → Nat → Nat} {n i s s' : Nat} (F : First P n i s) (F' : First P n i s') : s = s' := by
  obtain ⟨⟨a, b, a1, a2, a3, a4⟩, a5⟩ := F
  obtain ⟨⟨x, y, b1, b2, b3, b4⟩, b5⟩ := F'
  have := a5 x y b1 b2 b4
  have := b5 a b a1 a2 a4
  omega
theorem lam_lam (n p q : Nat) {l : Nat} (h : l ≤ n) : lam n q (lam n p l) = lam n (p + q) l := by unfold lam; split <;> split <;> split <;> omega
theorem lam_self {n q l : Nat} (h : l ≤ n) : lam n q (lam n q l) = l := by unfold lam; split <;> omega
/-- a diagonal with a given class and a given length -/
theorem exists_diag {n t q r l : Nat} (h1 : t + n ≤ q * n + r) (h2 : 2 ≤ l) (h3 : l + 2 ≤ n) (h4 : (l + t + r) % 2 = 0) :
    ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b + t = q * n + r ∧ b - a = lam n q l := by
  obtain ⟨u, hu⟩ : ∃ u, q = 2 * u ∨ q = 2 * u + 1 := ⟨q / 2, by omega⟩
  rcases hu with hu | hu
  · have e : q * n = 2 * (u * n) := by rw [hu, Nat.mul_assoc]
    have e' : lam n q l = l := ite_eq_left (by omega)
    rw [e'] ; rw [e] at h1 ⊢
    exact ⟨(2 * (u * n) + r - t - l) / 2, (2 * (u * n) + r - t - l) / 2 + l, by omega, by omega, by omega, by omega⟩
  · have e : q * n = 2 * (u * n) + n := by rw [hu, Nat.succ_mul, Nat.mul_assoc]
    have e' : lam n q l = n - l := ite_eq_right (by omega)
    rw [e'] ; rw [e] at h1 ⊢
    exact ⟨(2 * (u * n) + n + r - t - (n - l)) / 2, (2 * (u * n) + n + r - t - (n - l)) / 2 + (n - l), by omega, by omega, by omega, by omega⟩

section
variable {n δ : Nat} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) (t : Nat) {Z B A : Nat → Bool}
include h1 h2
/-- Every diagonal with a number of at least `3 q + j` lies in the class `r` or later, if the diagonals of all earlier classes have smaller numbers. -/
theorem Num_after {q r j a b : Nat} (hr : r < n) (hj : 0 < j) (h3 : ∀ r', r' < r → ∀ l, fnum n δ Z B A r' l < j) (h4 : 3 * q + j ≤ Num n δ t Z B A a b) : q * n + r ≤ a + b + t := by
  obtain ⟨q', r', h5, h6⟩ := class_pos t (show 0 < n by omega) a b
  rw [Num_eq t Z B A h5 h6] at h4
  have h7 := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 r' (lam n q' (b - a))
  rcases Nat.lt_trichotomy q' q with h8 | h8 | h8
  · omega
  · subst h8
    refine Classical.byContradiction fun h9 => ?_
    have := h3 r' (by omega) (lam n q' (b - a))
    omega
  · have : (q + 1) * n ≤ q' * n := Nat.mul_le_mul_right n h8
    rw [Nat.succ_mul] at this
    omega
/-- the first class with the number `3 q + 1` -/
theorem Num_first_zero {q z : Nat} (h3 : t + n ≤ q * n) (z1 : 2 ≤ z) (z2 : z + 2 ≤ n) (z3 : (z + t) % 2 = 0) (hz : Z z = true) : First (Num n δ t Z B A) n (3 * q + 1) (q * n - t) := by
  obtain ⟨a, b, a1, a2, a3, a4⟩ := exists_diag (n := n) (t := t) (q := q) (r := 0) (by omega) z1 z2 (by omega)
  refine ⟨⟨a, b, a1, a2, by omega, ?_⟩, fun x y _ _ x3 => ?_⟩
  · rw [Num_eq t Z B A (by omega) a3, a4, lam_self (by omega), fnum_zero, ite_eq_left hz]; exact Nat.le_refl _
  · have := Num_after h1 h2 t (q := q) (r := 0) (j := 1) (by omega) (by omega) (fun r' h => absurd h (Nat.not_lt_zero _)) x3
    omega
/-- the first class with the number `3 q + 2` -/
theorem Num_first_right {q y : Nat} (h3 : t + n ≤ q * n) (y1 : 2 ≤ y) (y2 : y + 2 ≤ n) (y3 : (y + t + δ) % 2 = 0) (hy : B y = true) : First (Num n δ t Z B A) n (3 * q + 2) (q * n + δ - t) := by
  obtain ⟨a, b, a1, a2, a3, a4⟩ := exists_diag (n := n) (t := t) (q := q) (r := δ) (by omega) y1 y2 y3
  refine ⟨⟨a, b, a1, a2, by omega, ?_⟩, fun x y _ _ x3 => ?_⟩
  · rw [Num_eq t Z B A (by omega) a3, a4, lam_self (by omega), fnum_right h1, ite_eq_left hy]; exact Nat.le_refl _
  · have := Num_after h1 h2 t (q := q) (r := δ) (j := 2) (by omega) (by omega) (fun r' h l => by have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 r' l; omega) x3
    omega
/-- the first class with the number `3 q + 3` -/
theorem Num_first_left {q w : Nat} (h3 : t + n ≤ q * n) (w1 : 2 ≤ w) (w2 : w + 2 ≤ n) (w3 : (w + t + δ) % 2 = 0) (hw : A w = true) : First (Num n δ t Z B A) n (3 * q + 3) (q * n + (n - δ) - t) := by
  obtain ⟨a, b, a1, a2, a3, a4⟩ := exists_diag (n := n) (t := t) (q := q) (r := n - δ) (l := n - w) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨a, b, a1, a2, by omega, ?_⟩, fun x y _ _ x3 => ?_⟩
  · rw [Num_eq t Z B A (by omega) a3, a4, lam_self (by omega), fnum_left h1 h2, show n - (n - w) = w by omega, ite_eq_left hw]; exact Nat.le_refl _
  · have := Num_after h1 h2 t (q := q) (r := n - δ) (j := 3) (by omega) (by omega) (fun r' h l => by have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 r' l; omega) x3
    omega
end

/-- none of the three divided classes lies on one page only because of the choice of the classes: every page begins with one of the three classes -/
structure Begins (n δ t : Nat) (Z B A : Nat → Bool) : Prop where
  zero : ∃ z, 2 ≤ z ∧ z + 2 ≤ n ∧ (z + t) % 2 = 0 ∧ Z z = true
  right : ∃ y, 2 ≤ y ∧ y + 2 ≤ n ∧ (y + t + δ) % 2 = 0 ∧ B y = true
  left : ∃ w, 2 ≤ w ∧ w + 2 ≤ n ∧ (w + t + δ) % 2 = 0 ∧ A w = true

theorem Num_zero_two {n δ t : Nat} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) (ht : t < 2 * n) (Z B A : Nat → Bool) : Num n δ t Z B A 0 2 ≤ 9 := by
  obtain ⟨q, r, h3, h4⟩ := class_pos (n := n) t (by omega) 0 2
  rw [Num_eq t Z B A h3 h4]
  have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 r (lam n q (2 - 0))
  have : q ≤ 2 := by
    refine Classical.byContradiction fun h => ?_
    have : 3 * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
    omega
  omega

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 2 ≤ m)
include hs hm
/-- Two of our drawings with the same pages belong to the same position and to the same three sets, up to a half turn. -/
theorem draw3_same {t t' : Nat} (ht : t < 2 * n) (ht' : t' < 2 * n) {Z B A Z' B' A' : Nat → Bool} (V : Valid n δ σ Z B A) (V' : Valid n δ σ Z' B' A') (I : Begins n δ t Z B A) (I' : Begins n δ t' Z' B' A')
    (h : SamePages (draw3 n δ t Z B A) (draw3 n δ t' Z' B' A')) :
    ∃ q q', q * n + t' = q' * n + t ∧ (∀ z, 2 ≤ z → z + 2 ≤ n → (z + t) % 2 = 0 → Z z = Z' (lam n (q + q') z)) ∧ (∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → B y = B' (lam n (q + q') y)) ∧
      ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → A w = A' (lam n (q + q') w) := by
  have h0 : 0 < n := by omega
  have g1 : 2 ≤ δ := by omega
  have g2 : 2 * δ + 2 ≤ n := by omega
  have S := draw3_sorted t Z B A h0 g1 g2
  have S' := draw3_sorted t' Z' B' A' h0 g1 g2
  have key : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → Num n δ t Z B A a b + Num n δ t' Z' B' A' 0 2 = Num n δ t' Z' B' A' a b + Num n δ t Z B A 0 2 := fun a b a1 a2 =>
    S.same_numbers S' (V.width hs hm t) (V'.width hs hm t') hm (by omega) (by decide) (fun a b x y a1 a2 a3 a4 => h.col h0 a1 a2 a3 a4) a1 a2
  have k1 := Num_zero_two g1 g2 ht Z B A
  have k2 := Num_zero_two g1 g2 ht' Z' B' A'
  generalize Num n δ t Z B A 0 2 = κ at *
  generalize Num n δ t' Z' B' A' 0 2 = κ' at *
  -- the first classes with given numbers are the same
  have first : ∀ i i' s, i + κ' = i' + κ → First (Num n δ t Z B A) n i s → First (Num n δ t' Z' B' A') n i' s := by
    intro i i' s e ⟨⟨a, b, a1, a2, a3, a4⟩, a5⟩
    refine ⟨⟨a, b, a1, a2, a3, by have := key a b a1 a2; omega⟩, fun x y x1 x2 x3 => a5 x y x1 x2 (by have := key x y x1 x2; omega)⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := I.zero
  obtain ⟨y, y1, y2, y3, y4⟩ := I.right
  obtain ⟨w, w1, w2, w3, w4⟩ := I.left
  obtain ⟨z', z1', z2', z3', z4'⟩ := I'.zero
  obtain ⟨y', y1', y2', y3', y4'⟩ := I'.right
  obtain ⟨w', w1', w2', w3', w4'⟩ := I'.left
  have big : ∀ q, 3 ≤ q → ∀ t, t < 2 * n → t + n ≤ q * n := fun q hq t ht => by have : 3 * n ≤ q * n := Nat.mul_le_mul_right n hq; omega
  have f1 := fun q (hq : 3 ≤ q) => Num_first_zero g1 g2 t (Z := Z) (B := B) (A := A) (big q hq t ht) z1 z2 z3 z4
  have f2 := fun q (hq : 3 ≤ q) => Num_first_right g1 g2 t (Z := Z) (B := B) (A := A) (big q hq t ht) y1 y2 y3 y4
  have f3 := fun q (hq : 3 ≤ q) => Num_first_left g1 g2 t (Z := Z) (B := B) (A := A) (big q hq t ht) w1 w2 w3 w4
  have f1' := fun q (hq : 3 ≤ q) => Num_first_zero g1 g2 t' (Z := Z') (B := B') (A := A') (big q hq t' ht') z1' z2' z3' z4'
  have f2' := fun q (hq : 3 ≤ q) => Num_first_right g1 g2 t' (Z := Z') (B := B') (A := A') (big q hq t' ht') y1' y2' y3' y4'
  have f3' := fun q (hq : 3 ≤ q) => Num_first_left g1 g2 t' (Z := Z') (B := B') (A := A') (big q hq t' ht') w1' w2' w3' w4'
  clear z4 y4 w4 z4' y4' w4' z1 z2 z3 y1 y2 y3 w1 w2 w3 z1' z2' z3' y1' y2' y3' w1' w2' w3' I I' h V V'
  have g3 : n ≠ 3 * δ := by omega
  clear hs hm
  have b1 := big 7 (by omega) t ht
  obtain ⟨q', j, hj, e⟩ : ∃ q' j, j < 3 ∧ 3 * 7 + 1 + κ' = 3 * q' + 1 + j + κ := ⟨(3 * 7 + κ' - κ) / 3, (3 * 7 + κ' - κ) % 3, by omega, by omega⟩
  have b2 := big q' (by omega) t' ht'
  have c1 := first _ (3 * q' + 1 + j) _ (by omega) (f1 7 (by omega))
  have c2 := first _ (3 * q' + 2 + j) _ (by omega) (f2 7 (by omega))
  have c3 := first _ (3 * q' + 3 + j) _ (by omega) (f3 7 (by omega))
  have e2 : (q' + 1) * n = q' * n + n := Nat.succ_mul _ _
  have b3 := big (q' + 1) (by omega) t' ht'
  have ej : j = 0 := by
    refine Classical.byContradiction fun h => ?_
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · have d1 := c1.unique (f2' q' (by omega))
      have d2 := c2.unique (f3' q' (by omega))
      omega
    · have d1 := c1.unique (f3' q' (by omega))
      have d2 := c2.unique (f1' (q' + 1) (by omega))
      have d3 := c3.unique (f2' (q' + 1) (by omega))
      omega
  subst ej
  have d1 := c1.unique (f1' q' (by omega))
  refine ⟨7, q', by omega, fun z z1 z2 z3 => ?_, fun y y1 y2 y3 => ?_, fun w w1 w2 w3 => ?_⟩
  · obtain ⟨a, b, a1, a2, a3, a4⟩ := exists_diag (n := n) (t := t) (q := 7) (r := 0) (by omega) z1 z2 (by omega)
    have a5 := key a b a1 a2
    rw [Num_eq t Z B A (by omega) a3, Num_eq t' Z' B' A' (q := q') (r := 0) (by omega) (by omega), a4, lam_self (by omega), lam_lam _ _ _ (by omega), fnum_zero, fnum_zero] at a5
    cases e1 : Z z <;> cases e2 : Z' (lam n (7 + q') z) <;> simp [e1, e2] at a5 ⊢ <;> omega
  · obtain ⟨a, b, a1, a2, a3, a4⟩ := exists_diag (n := n) (t := t) (q := 7) (r := δ) (by omega) y1 y2 y3
    have a5 := key a b a1 a2
    rw [Num_eq t Z B A (by omega) a3, Num_eq t' Z' B' A' (q := q') (r := δ) (by omega) (by omega), a4, lam_self (by omega), lam_lam _ _ _ (by omega), fnum_right g1, fnum_right g1] at a5
    cases e1 : B y <;> cases e2 : B' (lam n (7 + q') y) <;> simp [e1, e2] at a5 ⊢ <;> omega
  · obtain ⟨a, b, a1, a2, a3, a4⟩ := exists_diag (n := n) (t := t) (q := 7) (r := n - δ) (l := n - w) (by omega) (by omega) (by omega) (by omega)
    have a5 := key a b a1 a2
    have a6 : n - lam n (7 + q') (n - w) = lam n (7 + q') w := by unfold lam; split <;> omega
    rw [Num_eq t Z B A (by omega) a3, Num_eq t' Z' B' A' (q := q') (r := n - δ) (by omega) (by omega), a4, lam_self (by omega), lam_lam _ _ _ (by omega), fnum_left g1 g2, fnum_left g1 g2, a6, show n - (n - w) = w by omega] at a5
    cases e1 : A w <;> cases e2 : A' (lam n (7 + q') w) <;> simp [e1, e2] at a5 ⊢ <;> omega
end
end KPageCrossing
