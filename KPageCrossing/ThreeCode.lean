import KPageCrossing.Three
/-! Three pages: drawings that are described by three sets of diagonals. One class of parallel edges, the class `0`, is divided arbitrarily between two pages, and the classes `δ` and `n - δ` can also be divided. -/
namespace KPageCrossing

/-- Two diagonals of the lengths `x` and `y` in two classes at distance `d` cross. -/
def Cr (n d x y : Nat) : Prop := (x + y + d) % 2 = 0 ∧ x < y + d ∧ y < x + d ∧ d < x + y ∧ x + y + d < 2 * n
instance (n d x y : Nat) : Decidable (Cr n d x y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- the number of a diagonal in the class `r < n` with the length `l`; for the class `n - δ` we use the length `n - l` -/
def fnum (n δ : Nat) (Z B A : Nat → Bool) (r l : Nat) : Nat :=
  if r = 0 then (if Z l then 1 else 0) else if r < δ then 1 else if r = δ then (if B l then 2 else 1) else if r < n - δ then 2 else if r = n - δ then (if A (n - l) then 3 else 2) else 3
/-- the length after `q` half turns -/
def lam (n q l : Nat) : Nat := if q % 2 = 0 then l else n - l
/-- the number of the diagonal `a, b` -/
def Num (n δ t : Nat) (Z B A : Nat → Bool) (a b : Nat) : Nat := 3 * ((a + b + t) / n) + fnum n δ Z B A ((a + b + t) % n) (lam n ((a + b + t) / n) (b - a))

section
variable {n δ : Nat} {Z B A : Nat → Bool}
theorem fnum_zero (l : Nat) : fnum n δ Z B A 0 l = if Z l then 1 else 0 := ite_eq_left rfl
theorem fnum_plus {r : Nat} (l : Nat) (h3 : 0 < r) (h4 : r < δ) : fnum n δ Z B A r l = 1 := (ite_eq_right (by omega)).trans (ite_eq_left h4)
theorem fnum_right (h1 : 2 ≤ δ) (l : Nat) : fnum n δ Z B A δ l = if B l then 2 else 1 := (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))
theorem fnum_mid (h1 : 2 ≤ δ) {r : Nat} (l : Nat) (h3 : δ < r) (h4 : r < n - δ) : fnum n δ Z B A r l = 2 := (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left h4)))
theorem fnum_left (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) (l : Nat) : fnum n δ Z B A (n - δ) l = if A (n - l) then 3 else 2 :=
  (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))))
theorem fnum_minus (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {r : Nat} (l : Nat) (h3 : n - δ < r) : fnum n δ Z B A r l = 3 :=
  (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))))
/-- the numbers of the diagonals of a class -/
theorem fnum_cases (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) (r l : Nat) : (r = 0 ∧ fnum n δ Z B A r l ≤ 1) ∨ (0 < r ∧ r < δ ∧ fnum n δ Z B A r l = 1) ∨ (r = δ ∧ 1 ≤ fnum n δ Z B A r l ∧ fnum n δ Z B A r l ≤ 2) ∨
    (δ < r ∧ r < n - δ ∧ fnum n δ Z B A r l = 2) ∨ (r = n - δ ∧ 2 ≤ fnum n δ Z B A r l ∧ fnum n δ Z B A r l ≤ 3) ∨ (n - δ < r ∧ fnum n δ Z B A r l = 3) := by
  rcases (by omega : r = 0 ∨ (0 < r ∧ r < δ) ∨ r = δ ∨ (δ < r ∧ r < n - δ) ∨ r = n - δ ∨ n - δ < r) with h | h | h | h | h | h
  · subst h; rw [fnum_zero]; left; exact ⟨rfl, by split <;> omega⟩
  · rw [fnum_plus l h.1 h.2]; exact Or.inr (Or.inl ⟨h.1, h.2, rfl⟩)
  · subst h; rw [fnum_right h1]; right; right; left; exact ⟨rfl, by split <;> omega, by split <;> omega⟩
  · rw [fnum_mid h1 l h.1 h.2]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2, rfl⟩)))
  · subst h; rw [fnum_left h1 h2]; right; right; right; right; left; exact ⟨rfl, by split <;> omega, by split <;> omega⟩
  · rw [fnum_minus h1 h2 l h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))
end

section
variable {n δ : Nat} (t : Nat) (Z B A : Nat → Bool)
/-- the number of a diagonal whose class is known -/
theorem Num_eq {a b q r : Nat} (h0 : r < n) (h : a + b + t = q * n + r) : Num n δ t Z B A a b = 3 * q + fnum n δ Z B A r (lam n q (b - a)) := by
  have e1 : (a + b + t) / n = q := by rw [h, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h0, Nat.add_zero]
  have e2 : (a + b + t) % n = r := by rw [h, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  unfold Num; rw [e1, e2]
theorem class_pos (h0 : 0 < n) (a b : Nat) : ∃ q r, r < n ∧ a + b + t = q * n + r :=
  ⟨(a + b + t) / n, (a + b + t) % n, Nat.mod_lt _ h0, by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm⟩
theorem Num_flip (h0 : 0 < n) {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : Num n δ t Z B A b (a + n) = Num n δ t Z B A a b + 3 := by
  obtain ⟨q, r, h3, h4⟩ := class_pos t h0 a b
  rw [Num_eq t Z B A h3 h4, Num_eq t Z B A (q := q + 1) h3 (by rw [Nat.succ_mul]; omega)]
  have : lam n (q + 1) (a + n - b) = lam n q (b - a) := by unfold lam; split <;> split <;> omega
  rw [this]; omega
theorem Num_step (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {a b a' b' : Nat} (h3 : a + b + 1 = a' + b') : Num n δ t Z B A a b ≤ Num n δ t Z B A a' b' := by
  obtain ⟨q, r, h4, h5⟩ := class_pos (n := n) t (by omega) a b
  rw [Num_eq t Z B A h4 h5]
  rcases (by omega : r + 1 < n ∨ r + 1 = n) with h6 | h6
  · rw [Num_eq t Z B A (q := q) h6 (by omega)]
    have a1 := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 r (lam n q (b - a))
    have a2 := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 (r + 1) (lam n q (b' - a'))
    rcases a1 with a1 | a1 | a1 | a1 | a1 | a1 <;> omega
  · rw [Num_eq t Z B A (q := q + 1) (r := 0) (by omega) (by rw [Nat.succ_mul]; omega)]
    have a1 := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 r (lam n q (b - a))
    omega

/-- the drawing with the given numbers -/
def draw3 (n δ t : Nat) (Z B A : Nat → Bool) : BookDrawing n 3 where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := ⟨Num n δ t Z B A (min i.val j.val) (max i.val j.val) % 3, Nat.mod_lt _ (by decide)⟩
  page_symm i j := by rw [Nat.min_comm, Nat.max_comm]
theorem draw3_page {i j : Fin n} (h : i.val ≤ j.val) : ((draw3 n δ t Z B A).page i j).val = Num n δ t Z B A i.val j.val % 3 := by
  show Num n δ t Z B A (min i.val j.val) (max i.val j.val) % 3 = _
  rw [Nat.min_eq_left h, Nat.max_eq_right h]
theorem draw3_sorted (h0 : 0 < n) (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) : Sorted ((draw3 n δ t Z B A).col h0) (Num n δ t Z B A) n 3 :=
  (draw3 n δ t Z B A).sorted h0 (fun _ _ h3 h4 => Num_flip t Z B A h0 h3 h4) (fun a b _ _ => Num_step t Z B A h1 h2 (by omega)) (fun a b _ _ => Num_step t Z B A h1 h2 (by omega))
    fun i j x y h3 _ h5 _ => by
      rw [← draw3_page t Z B A (show i.val ≤ j.val by omega), ← draw3_page t Z B A (show x.val ≤ y.val by omega)]
      exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
end

/-- The conditions for the three sets. For `n = 3 m + 1` we have `δ = m` and `σ = true`, for `n = 3 m + 2` we have `δ = m + 1` and `σ = false`. -/
structure Valid (n δ : Nat) (σ : Bool) (Z B A : Nat → Bool) : Prop where
  right : ∀ x y, Cr n δ x y → ¬ (Z x = !σ ∧ B y = σ)
  opposite : ∀ y w, Cr n (2 * δ) y w → ¬ (B y = σ ∧ A w = !σ)
  left : ∀ x w, Cr n δ x w → ¬ (A w = !σ ∧ Z x = σ)

section
variable {n a a' b b' : Nat} (h1 : a < a') (h2 : a' < b) (h3 : b < b') (h4 : b' < a + n) (q : Nat)
include h1 h2 h3 h4
/-- the lengths of two crossing diagonals after `q` half turns -/
theorem Cr.of_cross {d : Nat} (hd : a' - a + (b' - b) = d) : Cr n d (lam n q (b - a)) (lam n q (b' - a')) := by
  unfold Cr lam; split <;> omega
theorem Cr.of_cross' {d : Nat} (hd : a' - a + (b' - b) + d = n) : Cr n d (lam n q (b - a)) (n - lam n q (b' - a')) := by
  unfold Cr lam; split <;> omega
theorem Cr.of_cross'' {d : Nat} (hd : a' - a + (b' - b) = d) : Cr n d (lam n (q + 1) (b' - a')) (n - lam n q (b - a)) := by
  unfold Cr lam; split <;> split <;> omega
end

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 2 ≤ m) (t : Nat) {Z B A : Nat → Bool}
include hs hm
theorem Valid.width (V : Valid n δ σ Z B A) : Width (Num n δ t Z B A) n m := by
  intro a a' b b' h1 h2 h3 h4
  have g1 : 2 ≤ δ := by omega
  have g2 : 2 * δ + 2 ≤ n := by omega
  obtain ⟨q, r, h5, h6⟩ := class_pos t (show 0 < n by omega) a b
  rw [Num_eq t Z B A h5 h6]
  have a1 := fnum_cases (Z := Z) (B := B) (A := A) g1 g2 r (lam n q (b - a))
  rcases (by omega : r + (a' - a + (b' - b)) < n ∨ n ≤ r + (a' - a + (b' - b))) with h7 | h7
  · rw [Num_eq t Z B A (q := q) h7 (by omega)]
    have a2 := fnum_cases (Z := Z) (B := B) (A := A) g1 g2 (r + (a' - a + (b' - b))) (lam n q (b' - a'))
    rcases Classical.em (r = 0 ∧ a' - a + (b' - b) = δ) with ⟨h8, h9⟩ | h8
    · -- the classes `0` and `δ`
      have v := V.right _ _ (Cr.of_cross h1 h2 h3 h4 q h9)
      clear a1 a2
      subst h8
      rw [show 0 + (a' - a + (b' - b)) = δ by omega, fnum_zero, fnum_right g1]
      rcases hs with ⟨rfl, h10, h11⟩ | ⟨rfl, h10, h11⟩ <;> cases e1 : Z (lam n q (b - a)) <;> cases e2 : B (lam n q (b' - a')) <;> simp [e1, e2] at v ⊢ <;> omega
    · rcases Classical.em (r = δ ∧ a' - a + (b' - b) = n - 2 * δ) with ⟨h9, h10⟩ | h9
      · -- the classes `δ` and `n - δ`
        have v := V.opposite _ _ (Cr.of_cross' h1 h2 h3 h4 q (d := 2 * δ) (by omega))
        clear a1 a2
        subst h9
        rw [show r + (a' - a + (b' - b)) = n - r by omega, fnum_left g1 g2, fnum_right g1]
        rcases hs with ⟨rfl, h10, h11⟩ | ⟨rfl, h10, h11⟩ <;> cases e1 : B (lam n q (b - a)) <;> cases e2 : A (n - lam n q (b' - a')) <;> simp [e1, e2] at v ⊢ <;> omega
      · rcases a1 with a1 | a1 | a1 | a1 | a1 | a1 <;> rcases hs with hs | hs <;> omega
  · rw [Num_eq t Z B A (q := q + 1) (r := r + (a' - a + (b' - b)) - n) (by omega) (by rw [Nat.succ_mul]; omega)]
    have a2 := fnum_cases (Z := Z) (B := B) (A := A) g1 g2 (r + (a' - a + (b' - b)) - n) (lam n (q + 1) (b' - a'))
    rcases Classical.em (r = n - δ ∧ a' - a + (b' - b) = δ) with ⟨h8, h9⟩ | h8
    · -- the classes `n - δ` and `0`
      have v := V.left _ _ (Cr.of_cross'' h1 h2 h3 h4 q h9)
      clear a1 a2
      subst h8
      rw [show n - δ + (a' - a + (b' - b)) - n = 0 by omega, fnum_left g1 g2, fnum_zero]
      rcases hs with ⟨rfl, h10, h11⟩ | ⟨rfl, h10, h11⟩ <;> cases e1 : A (n - lam n q (b - a)) <;> cases e2 : Z (lam n (q + 1) (b' - a')) <;> simp [e1, e2] at v ⊢ <;> omega
    · rcases a1 with a1 | a1 | a1 | a1 | a1 | a1 <;> rcases hs with hs | hs <;> omega
theorem Valid.optimal (V : Valid n δ σ Z B A) : IsCrossingNumber n 3 (crossings (draw3 n δ t Z B A)) := by
  have h0 : 0 < n := by omega
  have S := draw3_sorted t Z B A h0 (δ := δ) (by omega) (by omega)
  refine (sorted_drawings (k := 3) (by decide) (by omega) (draw3 n δ t Z B A) (fun _ => rfl) (Num n δ t Z B A) S.flip (fun a b a' b' a1 a2 a3 a4 a5 a6 => S.le (by omega) a5 a6 a1 a2 a3 a4)
    fun i j x y a1 a2 a3 a4 => ?_).2 ?_
  · rw [← S.same _ _ _ _ a1 a2 a3 a4, BookDrawing.col_val, BookDrawing.col_val]
    exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
  · rw [show (n - 1) / 3 = m by omega]
    exact V.width hs hm t
end
end KPageCrossing
