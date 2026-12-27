import KPageCrossing.ThreeMirror
/-! Three pages: sorted drawings that are given by three sets of lengths, and their rotations and reflections. -/
namespace KPageCrossing

def eB (σ : Bool) (Y W : Nat → Bool) (y : Nat) : Bool := if σ then Y y else !W y
def eA (σ : Bool) (Y W : Nat → Bool) (w : Nat) : Bool := if σ then !W w else Y w
/-- the drawing for three sets of lengths -/
def draw4 (n δ : Nat) (σ : Bool) (t : Nat) (X Y W : Nat → Bool) : BookDrawing n 3 := draw3 n δ t (fun x => !X x) (eB σ Y W) (eA σ Y W)
def none3 : Nat → Bool := fun _ => false
/-- the conditions for the three sets; `Y` is not empty -/
structure Good3 (n δ t : Nat) (X Y W : Nat → Bool) : Prop where
  xy : ∀ x y, Cr n δ x y → X x = true → Y y = true → False
  yw : ∀ y w, Cr n (2 * δ) y w → Y y = true → W w = true → False
  xw : ∀ x w, Cr n δ x w → X x = false → W w = true → False
  ne : ∃ y, 2 ≤ y ∧ y + 2 ≤ n ∧ (y + t + δ) % 2 = 0 ∧ Y y = true

theorem Cr.comm {n d x y : Nat} (h : Cr n d x y) : Cr n d y x := by unfold Cr at h ⊢; omega

/-! ## Drawings with the same pages -/
section
variable {n : Nat} (h0 : 0 < n) {D D' : BookDrawing n 3}
theorem same_shift (c : Nat) (h : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → D.col h0 x y = (D'.col h0 x y + c) % 3) : SamePages D D' :=
  SamePages.of_perm h0 (π := fun i => (i + c) % 3) ⟨fun _ _ => Nat.mod_lt _ (by decide), fun i j hi hj e => by have e : (i + c) % 3 = (j + c) % 3 := e; omega⟩ h
theorem same_mirror (h : ∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → (D.col h0 x y + D'.col h0 x y) % 3 = 1) : SamePages D D' :=
  SamePages.of_perm h0 (π := fun i => (4 - i) % 3) ⟨fun _ _ => Nat.mod_lt _ (by decide), fun i j hi hj e => by have e : (4 - i) % 3 = (4 - j) % 3 := e; omega⟩ fun x y a1 a2 => by
    have h1 := h x y a1 a2
    have h2 := D.col_lt h0 x y
    have h3 := D'.col_lt h0 x y
    show _ = (4 - D'.col h0 x y) % 3
    omega
end
section
variable {n δ : Nat} (h0 : 0 < n) (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n)
include h1 h2
theorem draw3_ext {t : Nat} {Z B A Z' B' A' : Nat → Bool} (hZ : ∀ z, 2 ≤ z → z + 2 ≤ n → (z + t) % 2 = 0 → Z z = Z' z) (hB : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → B y = B' y)
    (hA : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → A w = A' w) : SamePages (draw3 n δ t Z B A) (draw3 n δ t Z' B' A') := by
  have h0 : 0 < n := by omega
  refine same_shift h0 0 fun x y a1 a2 => ?_
  rw [draw3_col h0 h1 h2 a1 a2, draw3_col h0 h1 h2 a1 a2, Num_congr h1 h2 hZ hB hA a1 a2]; omega
variable (σ : Bool)
theorem draw4_ext {t : Nat} {X Y W X' Y' W' : Nat → Bool} (hX : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → X x = X' x) (hY : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → Y y = Y' y)
    (hW : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → W w = W' w) : SamePages (draw4 n δ σ t X Y W) (draw4 n δ σ t X' Y' W') := by
  refine draw3_ext h1 h2 (fun z a b c => by rw [hX z a b c]) (fun y a b c => ?_) fun w a b c => ?_
  · unfold eB; rw [hY y a b c, hW y a b c]
  · unfold eA; rw [hY w a b c, hW w a b c]
/-- the position after a half turn -/
theorem draw4_half (t : Nat) (X Y W : Nat → Bool) : SamePages (draw4 n δ σ (t + n) X Y W) (draw4 n δ σ t (fun x => X (n - x)) (fun y => Y (n - y)) (fun w => W (n - w))) := by
  have h0 : 0 < n := by omega
  refine same_shift h0 0 fun x y a1 a2 => ?_
  unfold draw4
  rw [draw3_col h0 h1 h2 a1 a2, draw3_col h0 h1 h2 a1 a2, Num_half h1 h2 t a1 a2]
  have e : ∀ a b : Nat, a = b → (a + 3) % 3 = (b % 3 + 0) % 3 := fun a b h => by omega
  exact e _ _ rfl
theorem draw4_full (t : Nat) (X Y W : Nat → Bool) : SamePages (draw4 n δ σ (t + 2 * n) X Y W) (draw4 n δ σ t X Y W) := by
  refine (show t + 2 * n = t + n + n by omega) ▸ (draw4_half h1 h2 σ (t + n) X Y W).trans ((draw4_half h1 h2 σ t _ _ _).trans (draw4_ext h1 h2 σ (fun x a b _ => ?_) (fun x a b _ => ?_) fun x a b _ => ?_))
  all_goals show _ = _; rw [show n - (n - x) = x by omega]
theorem draw4_turn (t a : Nat) (X Y W : Nat → Bool) : SamePages ((draw4 n δ σ t X Y W).pull (turn h0 a)) (draw4 n δ σ (t + 2 * a) X Y W) := by
  refine same_shift h0 0 fun x y a1 a2 => ?_
  unfold draw4
  rw [pull_turn_col, draw3_col h0 h1 h2 (by omega) (by omega), draw3_col h0 h1 h2 a1 a2, Num_turn]; omega
theorem draw4_mirr {t t' s j : Nat} (h : 2 * s + t + t' = 2 * j * n) (X Y W : Nat → Bool) : SamePages ((draw4 n δ σ t X Y W).pull (mirr h0 s)) (draw4 n δ σ t' (fun x => !X x) W Y) := by
  refine same_mirror h0 fun x y a1 a2 => ?_
  obtain ⟨M, hM⟩ : ∃ M, y + n ≤ s + M * n := ⟨y + 1, by have := Nat.le_mul_of_pos_right y h0; rw [Nat.succ_mul]; omega⟩
  have e1 : ∀ z, z ≤ s + M * n → mir n s z % n = (s + M * n - z) % n := fun z hz => mir_mod h0 (Nat.add_mul_mod_self_right _ _ _) hz
  have e2 : (draw4 n δ σ t X Y W).col h0 (mir n s x) (mir n s y) = (draw4 n δ σ t X Y W).col h0 (s + M * n - y) (s + M * n - x) := by
    rw [((draw4 n δ σ t X Y W).circle h0).symm (s + M * n - y)]
    unfold BookDrawing.col
    simp only [e1 x (by omega), e1 y (by omega)]
  rw [pull_mirr_col, e2]
  unfold draw4
  rw [draw3_col h0 h1 h2 (by omega) (by omega), draw3_col h0 h1 h2 a1 a2]
  have key := Num_mirror h1 h2 (Z := fun x => !X x) (B := eB σ Y W) (A := eA σ Y W) (J := 2 * j + 2 * M) (t := t) (t' := t') (u := s + M * n - y) (v := s + M * n - x) (x := x) (y := y) (by omega) a1 a2 (by omega) (by
    rw [Nat.add_mul, Nat.mul_assoc 2 M]; omega)
  rw [show (fun y => !eA σ Y W y) = eB σ W Y from funext fun y => by unfold eA eB; cases σ <;> simp, show (fun y => !eB σ Y W y) = eA σ W Y from funext fun y => by unfold eA eB; cases σ <;> simp] at key
  generalize Num n δ t _ _ _ _ _ = P at *
  generalize Num n δ t' _ _ _ _ _ = P' at *
  omega
end
end KPageCrossing
