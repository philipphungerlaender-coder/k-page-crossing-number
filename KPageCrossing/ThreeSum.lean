import KPageCrossing.ThreeList
/-! Three pages: the number of the sorted drawings with the least possible number of crossings. -/
namespace KPageCrossing

section
variable {α : Type}
theorem length_filter_not (q : α → Bool) (L : List α) : (L.filter q).length + (L.filter fun x => !q x).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases h : q x
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]), List.length_cons, List.length_cons]; omega
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h]), List.length_cons, List.length_cons]; omega
theorem length_filter_or (p q : α → Bool) (L : List α) (h : ∀ x, x ∈ L → ¬ (p x = true ∧ q x = true)) : (L.filter fun x => p x || q x).length = (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := h x List.mem_cons_self
    cases h2 : p x <;> cases h3 : q x
    · rw [List.filter_cons_of_neg (by simp [h2, h3]), List.filter_cons_of_neg (by simp [h2]), List.filter_cons_of_neg (by simp [h3])]; exact ih
    · rw [List.filter_cons_of_pos (by simp [h3]), List.filter_cons_of_neg (by simp [h2]), List.filter_cons_of_pos h3, List.length_cons, List.length_cons]; omega
    · rw [List.filter_cons_of_pos (by simp [h2]), List.filter_cons_of_pos h2, List.filter_cons_of_neg (by simp [h3]), List.length_cons, List.length_cons]; omega
    · exact absurd ⟨h2, h3⟩ h1
end

/-! ## The number of diagonals that are not crossed -/
/-- the number of diagonals in the class `0` that cross neither `y` nor `w` -/
def fr (n δ t y w : Nat) : Nat := ((lens n t).filter fun x => !decide (Cr n δ x y) && !decide (Cr n δ x w)).length
section
variable {n δ : Nat} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) (t : Nat)
theorem length_lens : (lens n t).length = (n - 2 - t % 2) / 2 := length_seg _ _
theorem fr_compl (y w : Nat) : fr n δ t y w + ((lens n t).filter fun x => decide (Cr n δ x y) || decide (Cr n δ x w)).length = (n - 2 - t % 2) / 2 := by
  rw [← length_lens t, ← length_filter_not (fun x => decide (Cr n δ x y) || decide (Cr n δ x w)) (lens n t), Nat.add_comm]
  unfold fr; simp only [Bool.not_or]
include h1 h2
/-- the number of lengths in an interval -/
theorem count_lens {lo hi : Nat} {q : Nat → Bool} (h3 : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → (q x = true ↔ lo ≤ x ∧ x ≤ hi)) (h4 : 2 ≤ lo) (h5 : lo ≤ hi) (h6 : hi + 2 ≤ n) (h7 : (lo + t) % 2 = 0) (h8 : (hi + t) % 2 = 0) :
    2 * ((lens n t).filter q).length + lo = hi + 2 := by
  have := count_seg lo hi q ((n - 2 - t % 2) / 2) (2 + t % 2) fun x hx => by
    have := (mem_lens (n := n) (e := t) (by omega)).1 hx
    exact h3 x this.1 this.2.1 this.2.2
  unfold lens
  rw [this]; omega
theorem fr_none : fr n δ t 0 n = (n - 2 - t % 2) / 2 := by
  rw [← fr_compl t 0 n, List.filter_eq_nil_iff.2 fun x hx => by
    have := (mem_lens (n := n) (e := t) (by omega)).1 hx
    show ¬ (decide (Cr n δ x 0) || decide (Cr n δ x n)) = true
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; unfold Cr; omega]
  rfl
theorem fr_small {y : Nat} (y1 : 2 ≤ y) (y2 : y ≤ δ) (y3 : (y + t + δ) % 2 = 0) : fr n δ t y n + (y - 1) = (n - 2 - t % 2) / 2 := by
  have a1 := fr_compl (n := n) (δ := δ) t y n
  have a2 := count_lens h1 h2 t (lo := δ + 2 - y) (hi := δ + y - 2) (q := fun x => decide (Cr n δ x y) || decide (Cr n δ x n)) (fun x x1 x2 x3 => by
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; unfold Cr; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
theorem fr_large {w : Nat} (w1 : w + 2 ≤ n) (w2 : n ≤ w + δ) (w3 : (w + t + δ) % 2 = 0) : fr n δ t 0 w + (n - w - 1) = (n - 2 - t % 2) / 2 := by
  have a1 := fr_compl (n := n) (δ := δ) t 0 w
  have a2 := count_lens h1 h2 t (lo := w + 2 - δ) (hi := n + n - w - δ - 2) (q := fun x => decide (Cr n δ x 0) || decide (Cr n δ x w)) (fun x x1 x2 x3 => by
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; unfold Cr; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
theorem fr_far {y w : Nat} (y1 : 2 ≤ y) (y2 : y ≤ δ) (y3 : (y + t + δ) % 2 = 0) (w1 : w + 2 ≤ n) (w2 : n ≤ w + δ) (w3 : (w + t + δ) % 2 = 0) (h : y + 2 * δ ≤ w) : fr n δ t y w + (y - 1) + (n - w - 1) = (n - 2 - t % 2) / 2 := by
  have a1 := fr_compl (n := n) (δ := δ) t y w
  rw [length_filter_or _ _ _ fun x _ h3 => by rw [decide_eq_true_iff, decide_eq_true_iff] at h3; exact not_far h3.1 h3.2 (Or.inl h)] at a1
  have a2 := count_lens h1 h2 t (lo := δ + 2 - y) (hi := δ + y - 2) (q := fun x => decide (Cr n δ x y)) (fun x x1 x2 x3 => by
    rw [decide_eq_true_iff]; unfold Cr; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a3 := count_lens h1 h2 t (lo := w + 2 - δ) (hi := n + n - w - δ - 2) (q := fun x => decide (Cr n δ x w)) (fun x x1 x2 x3 => by
    rw [decide_eq_true_iff]; unfold Cr; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
theorem fr_near (h3 : 3 * δ ≤ n + 1) {y w : Nat} (y2 : y ≤ δ) (y3 : (y + t + δ) % 2 = 0) (w1 : w + 2 ≤ n) (w2 : n ≤ w + δ) (w3 : (w + t + δ) % 2 = 0) (h : w < y + 2 * δ) : 2 * fr n δ t y w + (2 * n - 2 * δ + y - w - 2) = 2 * ((n - 2 - t % 2) / 2) := by
  have a1 := fr_compl (n := n) (δ := δ) t y w
  have a2 := count_lens h1 h2 t (lo := δ + 2 - y) (hi := n + n - w - δ - 2) (q := fun x => decide (Cr n δ x y) || decide (Cr n δ x w)) (fun x x1 x2 x3 => by
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; unfold Cr; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
end

/-! ## The first and the last element of a set of lengths -/
theorem ends {n e : Nat} (hn : 4 ≤ n) {S : List Nat} (hS : S ∈ subl (lens n e)) : (S = [] ∧ top S = 0 ∧ bot n S = n) ∨ (S ≠ [] ∧ top S ∈ S ∧ bot n S ∈ S ∧ (2 ≤ top S ∧ top S + 2 ≤ n ∧ (top S + e) % 2 = 0) ∧
    (2 ≤ bot n S ∧ bot n S + 2 ≤ n ∧ (bot n S + e) % 2 = 0) ∧ ∀ y, y ∈ S → bot n S ≤ y ∧ y ≤ top S ∧ (y + e) % 2 = 0) := by
  have m := fun y (hy : y ∈ S) => (mem_lens hn).1 ((mem_subl.1 hS).subset hy)
  rcases top_max (by omega) hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; exact Or.inl ⟨rfl, h2, rfl⟩
  · rcases bot_min n hS with ⟨h3, _⟩ | ⟨h3, h4⟩
    · subst h3; exact absurd h1 List.not_mem_nil
    · exact Or.inr ⟨List.ne_nil_of_mem h1, h1, h3, m _ h1, m _ h3, fun y hy => ⟨h4 y hy, h2 y hy, (m y hy).2.2⟩⟩
section
variable {n δ : Nat} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) (h3 : 3 * δ ≤ n + 1) (h4 : n ≤ 3 * δ + 1)
theorem Cr.up (h2 : 2 * δ + 2 ≤ n) {x y y' : Nat} (h : Cr n δ x y) (e : (y + y') % 2 = 0) (a1 : y ≤ y') (a2 : y' ≤ δ) : Cr n δ x y' := by unfold Cr at h ⊢; omega
theorem Cr.down (h2 : 2 * δ + 2 ≤ n) {x w w' : Nat} (h : Cr n δ x w) (e : (w + w') % 2 = 0) (a1 : w' ≤ w) (a2 : n ≤ w' + δ) : Cr n δ x w' := by unfold Cr at h ⊢; omega
include h1 h2
/-- the diagonals that are not crossed depend only on the ends -/
theorem free_ends {e x : Nat} {Y W : List Nat} (hY : Y ∈ subl (lens n e)) (hW : W ∈ subl (lens n e)) (a1 : top Y ≤ δ) (a2 : n ≤ bot n W + δ) : (free n δ Y x && free n δ W x) = (!decide (Cr n δ x (top Y)) && !decide (Cr n δ x (bot n W))) := by
  have b1 : free n δ Y x = !decide (Cr n δ x (top Y)) := by
    rcases ends (by omega) hY with ⟨c1, c2, _⟩ | ⟨_, c1, _, c2, _, c3⟩
    · rw [c2, c1, decide_eq_false (by unfold Cr; omega)]; rfl
    · by_cases h : Cr n δ x (top Y)
      · rw [free_not.2 ⟨_, c1, h⟩, decide_eq_true h]; rfl
      · rw [decide_eq_false h, free_iff.2 fun y hy h' => h (h'.up h2 (by have := (c3 y hy).2.2; omega) (c3 y hy).2.1 a1)]; rfl
  have b2 : free n δ W x = !decide (Cr n δ x (bot n W)) := by
    rcases ends (by omega) hW with ⟨c1, _, c2⟩ | ⟨_, _, c1, c4, c2, c3⟩
    · rw [c2, c1, decide_eq_false (by unfold Cr; omega)]; rfl
    · by_cases h : Cr n δ x (bot n W)
      · rw [free_not.2 ⟨_, c1, h⟩, decide_eq_true h]; rfl
      · rw [decide_eq_false h, free_iff.2 fun y hy h' => h (h'.down h2 (by have := (c3 y hy).2.2; omega) (c3 y hy).1 a2)]; rfl
  rw [b1, b2]

/-! ## Codes with two sets that are not empty -/
/-- the number of codes for given ends -/
def gfar (n δ t y w : Nat) : Nat := if y ≠ 0 ∧ w ≠ n ∧ y + 2 * δ ≤ w then 2 ^ fr n δ t y w else 0
omit h1 h2 in
theorem gfar_zero (t w : Nat) : gfar n δ t 0 w = 0 := ite_eq_right fun h => h.1 rfl
omit h1 h2 in
theorem gfar_n (t y : Nat) : gfar n δ t y n = 0 := ite_eq_right fun h => h.2.1 rfl
include h3 h4
omit h1 in
theorem far_ends {e : Nat} {Y W : List Nat} (hY : Y ∈ subl (lens n e)) (hW : W ∈ subl (lens n e)) (a1 : Y ≠ []) (a2 : W ≠ []) : W.all (far δ Y) = true ↔ top Y + 2 * δ ≤ bot n W ∨ top W + 2 * δ ≤ bot n Y := by
  rcases ends (by omega) hY with ⟨c1, _⟩ | ⟨_, c1, c2, c3, c4, c5⟩
  · exact absurd c1 a1
  rcases ends (by omega) hW with ⟨d1, _⟩ | ⟨_, d1, d2, d3, d4, d5⟩
  · exact absurd d1 a2
  rw [List.all_eq_true]
  constructor
  · intro h
    have e1 := far_iff.1 (h _ d2) _ c1
    have e2 := far_iff.1 (h _ d2) _ c2
    have e3 := far_iff.1 (h _ d1) _ c2
    omega
  · intro h w hw
    refine far_iff.2 fun y hy => ?_
    have := c5 y hy; have := d5 w hw; omega
theorem gfar_sum {t : Nat} {Y W : List Nat} (hY : Y ∈ subl (lens n (t + δ))) (hW : W ∈ subl (lens n (t + δ))) (a1 : Y ≠ []) :
    (if W = [] then 0 else if W.all (far δ Y) then 2 ^ ((lens n t).filter fun x => free n δ Y x && free n δ W x).length else 0) = gfar n δ t (top Y) (bot n W) + gfar n δ t (top W) (bot n Y) := by
  by_cases a2 : W = []
  · subst a2
    rw [ite_eq_left rfl]
    unfold gfar
    rw [ite_eq_right fun h => h.2.1 rfl, ite_eq_right fun h => h.1 rfl]
  rw [ite_eq_right a2]
  have h := far_ends h2 h3 h4 hY hW a1 a2
  rcases ends (by omega) hY with ⟨c1, _⟩ | ⟨_, c1, c2, c3, c4, c5⟩
  · exact absurd c1 a1
  rcases ends (by omega) hW with ⟨d1, _⟩ | ⟨_, d1, d2, d3, d4, d5⟩
  · exact absurd d1 a2
  have := c5 _ c1; have := d5 _ d1
  unfold gfar
  by_cases a3 : top Y + 2 * δ ≤ bot n W
  · rw [ite_eq_left (h.2 (Or.inl a3)), ite_eq_left ⟨by omega, by omega, a3⟩, ite_eq_right fun h => by omega, Nat.add_zero]
    unfold fr
    rw [List.filter_congr fun x _ => free_ends h1 h2 hY hW (by omega) (by omega)]
  · by_cases a4 : top W + 2 * δ ≤ bot n Y
    · rw [ite_eq_left (h.2 (Or.inr a4)), ite_eq_right fun h => a3 h.2.2, ite_eq_left ⟨by omega, by omega, a4⟩, Nat.zero_add]
      unfold fr
      rw [List.filter_congr fun x _ => (Bool.and_comm _ _).trans (free_ends h1 h2 hW hY (by omega) (by omega))]
    · rw [ite_eq_right fun h' => (h.1 h').elim a3 a4, ite_eq_right fun h => a3 h.2.2, ite_eq_right fun h => a4 h.2.2]
/-- the number of codes, separated by the set `W` -/
theorem length_split (t : Nat) : (tcodes n δ t).length + 2 ^ (lens n t).length = (Sm (subl (lens n (t + δ))) fun Y => 2 ^ ((lens n t).filter (free n δ Y)).length) +
    2 * Sm (subl (lens n (t + δ))) fun Y => Sm (subl (lens n (t + δ))) fun W => gfar n δ t (top Y) (bot n W) := by
  rw [length_tcodes]
  have e1 : ∀ Y, Y ∈ subl (lens n (t + δ)) → (if Y = [] then 0 else Sm (subl ((lens n (t + δ)).filter (far δ Y))) fun W => 2 ^ ((lens n t).filter fun x => free n δ Y x && free n δ W x).length) =
      (if Y = [] then 0 else 2 ^ ((lens n t).filter (free n δ Y)).length) + ((Sm (subl (lens n (t + δ))) fun W => gfar n δ t (top Y) (bot n W)) + Sm (subl (lens n (t + δ))) fun W => gfar n δ t (top W) (bot n Y)) := by
    intro Y hY
    by_cases a1 : Y = []
    · subst a1
      rw [ite_eq_left rfl, ite_eq_left rfl, Sm_congr (f := fun W => gfar n δ t (top []) (bot n W)) (g := fun _ => 0) fun W _ => gfar_zero t _, Sm_congr (f := fun W => gfar n δ t (top W) (bot n [])) (g := fun _ => 0) fun W _ => gfar_n t _, Sm_zero]
    · rw [ite_eq_right a1, ite_eq_right a1, Sm_subl_filter, Sm_subl_nil, ← Sm_add]
      congr 1
      · refine (ite_eq_left (show [].all (far δ Y) = true from rfl)).trans ?_
        congr 2
        exact List.filter_congr fun x _ => Bool.and_true _
      · exact Sm_congr fun W hW => gfar_sum h1 h2 h3 h4 hY hW a1
  rw [Sm_congr e1, Sm_add, Sm_add, Sm_comm (subl (lens n (t + δ))) (subl (lens n (t + δ))) fun Y W => gfar n δ t (top W) (bot n Y), Sm_subl_nil (fun Y => 2 ^ ((lens n t).filter (free n δ Y)).length)]
  have e2 : (lens n t).filter (free n δ []) = lens n t := List.filter_eq_self.2 fun _ _ => rfl
  rw [e2]
  omega
end

/-! ## Independent pairs of sets -/
section
variable {α β : Type}
theorem Sm_subl_mid (A B C : List α) (g : List α → Nat) : Sm (subl (A ++ (B ++ C))) g = Sm (subl (A ++ C)) g + Sm (subl A) fun X₁ => Sm (subl B) fun X₂ => if X₂ = [] then 0 else Sm (subl C) fun X₃ => g (X₁ ++ (X₂ ++ X₃)) := by
  rw [Sm_subl_append, Sm_subl_append, ← Sm_add]
  exact Sm_congr fun X₁ _ => by rw [Sm_subl_append, Sm_subl_nil]; rfl
/-- If the middle parts of both lists cannot be used together, then we can count the pairs separately. -/
theorem Sm_pairs {A B C : List α} {A' B' C' : List β} {ψ : List α → List β → Nat}
    (h : ∀ X₁ X₂ X₃ Y₁ Y₂ Y₃, X₂ ∈ subl B → Y₂ ∈ subl B' → X₂ ≠ [] → Y₂ ≠ [] → ψ (X₁ ++ (X₂ ++ X₃)) (Y₁ ++ (Y₂ ++ Y₃)) = 0) :
    (Sm (subl (A ++ (B ++ C))) fun X => Sm (subl (A' ++ (B' ++ C'))) fun Y => ψ X Y) + (Sm (subl (A ++ C)) fun X => Sm (subl (A' ++ C')) fun Y => ψ X Y) =
      (Sm (subl (A ++ (B ++ C))) fun X => Sm (subl (A' ++ C')) fun Y => ψ X Y) + Sm (subl (A ++ C)) fun X => Sm (subl (A' ++ (B' ++ C'))) fun Y => ψ X Y := by
  have e : ∀ X, (Sm (subl (A' ++ (B' ++ C'))) fun Y => ψ X Y) = (Sm (subl (A' ++ C')) fun Y => ψ X Y) + Sm (subl A') fun Y₁ => Sm (subl B') fun Y₂ => if Y₂ = [] then 0 else Sm (subl C') fun Y₃ => ψ X (Y₁ ++ (Y₂ ++ Y₃)) :=
    fun X => Sm_subl_mid A' B' C' (ψ X)
  have e1 := Sm_subl_mid A B C fun X => Sm (subl A') fun Y₁ => Sm (subl B') fun Y₂ => if Y₂ = [] then 0 else Sm (subl C') fun Y₃ => ψ X (Y₁ ++ (Y₂ ++ Y₃))
  have e2 : (Sm (subl A) fun X₁ => Sm (subl B) fun X₂ => if X₂ = [] then 0 else Sm (subl C) fun X₃ => Sm (subl A') fun Y₁ => Sm (subl B') fun Y₂ => if Y₂ = [] then 0 else Sm (subl C') fun Y₃ => ψ (X₁ ++ (X₂ ++ X₃)) (Y₁ ++ (Y₂ ++ Y₃))) = 0 := by
    refine (Sm_congr fun X₁ _ => ?_).trans (Sm_zero _)
    refine (Sm_congr fun X₂ h1 => ?_).trans (Sm_zero _)
    by_cases h2 : X₂ = []
    · exact ite_eq_left h2
    rw [ite_eq_right h2]
    refine (Sm_congr fun X₃ _ => ?_).trans (Sm_zero _)
    refine (Sm_congr fun Y₁ _ => ?_).trans (Sm_zero _)
    refine (Sm_congr fun Y₂ h3 => ?_).trans (Sm_zero _)
    by_cases h4 : Y₂ = []
    · exact ite_eq_left h4
    rw [ite_eq_right h4]
    exact (Sm_congr fun Y₃ _ => h X₁ X₂ X₃ Y₁ Y₂ Y₃ h1 h3 h2 h4).trans (Sm_zero _)
  rw [e2, Nat.add_zero] at e1
  rw [Sm_congr fun X _ => e X, Sm_congr (L := subl (A ++ C)) (f := fun X => Sm (subl (A' ++ (B' ++ C'))) fun Y => ψ X Y) fun X _ => e X, Sm_add, Sm_add, e1]
  omega
end

/-- the numbers of small and of large lengths in a class -/
def low (δ e : Nat) : Nat := (δ - e % 2) / 2
def mid (n δ e : Nat) : Nat := (n - 2 - e % 2) / 2 - low δ e - low δ (n + e)
def lensA (δ e : Nat) : List Nat := seg (2 + e % 2) (low δ e)
def lensB (n δ e : Nat) : List Nat := seg (2 + e % 2 + 2 * low δ e) (mid n δ e)
def lensC (n δ e : Nat) : List Nat := seg (2 + e % 2 + 2 * low δ e + 2 * mid n δ e) (low δ (n + e))
section
variable {n δ : Nat} (h1 : 3 ≤ δ) (h3 : 3 * δ ≤ n + 1) (h4 : n ≤ 3 * δ + 1)
include h1 h3 h4
theorem low_mid (e : Nat) : low δ e + (mid n δ e + low δ (n + e)) = (n - 2 - e % 2) / 2 ∧ 2 * low δ e + e % 2 ≤ δ ∧ δ ≤ 2 * low δ e + e % 2 + 1 ∧ 2 * low δ (n + e) + (n + e) % 2 ≤ δ ∧ δ ≤ 2 * low δ (n + e) + (n + e) % 2 + 1 ∧
    2 + e % 2 + 2 * low δ e + 2 * mid n δ e + 2 * low δ (n + e) + (n + e) % 2 = n := by
  unfold mid low; omega
theorem lens_split (e : Nat) : lens n e = lensA δ e ++ (lensB n δ e ++ lensC n δ e) := by
  unfold lens lensA lensB lensC
  rw [← (low_mid h1 h3 h4 e).1, seg_append, seg_append]
theorem mem_lensA {e x : Nat} : x ∈ lensA δ e ↔ 2 ≤ x ∧ x ≤ δ ∧ (x + e) % 2 = 0 := by
  have := low_mid h1 h3 h4 e
  unfold lensA; rw [mem_seg]; omega
theorem mem_lensB {e x : Nat} : x ∈ lensB n δ e ↔ δ < x ∧ x + δ < n ∧ (x + e) % 2 = 0 := by
  have := low_mid h1 h3 h4 e
  unfold lensB; rw [mem_seg]; omega
theorem mem_lensC {e x : Nat} : x ∈ lensC n δ e ↔ n ≤ x + δ ∧ x + 2 ≤ n ∧ (x + e) % 2 = 0 := by
  obtain ⟨_, a2, a3, a4, a5, a6⟩ := low_mid h1 h3 h4 e
  unfold lensC; rw [mem_seg]
  generalize low δ e = a at *
  generalize low δ (n + e) = b at *
  generalize mid n δ e = c at *
  clear h1 h3 h4 a2 a3
  omega
/-- the pairs of sets without crossings -/
def apart (n δ : Nat) (Y X : List Nat) : Nat := if X.all (free n δ Y) then 1 else 0
omit h1 h3 h4 in
theorem apart_comm (X Y : List Nat) : apart n δ Y X = apart n δ X Y := by
  have : X.all (free n δ Y) = true ↔ Y.all (free n δ X) = true := by
    simp only [List.all_eq_true, free_iff]
    exact ⟨fun h y hy x hx c => h x hx y hy (by unfold Cr at c ⊢; omega), fun h x hx y hy c => h y hy x hx (by unfold Cr at c ⊢; omega)⟩
  unfold apart
  by_cases h : X.all (free n δ Y) = true
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (this.2 h')]
omit h1 h3 h4 in
theorem pow_apart (L Y : List Nat) : 2 ^ (L.filter (free n δ Y)).length = Sm (subl L) fun X => apart n δ Y X := pow_filter _ _
theorem apart_split (t : Nat) : (Sm (subl (lens n (t + δ))) fun Y => 2 ^ ((lens n t).filter (free n δ Y)).length) + (Sm (subl (lensA δ (t + δ) ++ lensC n δ (t + δ))) fun Y => 2 ^ ((lensA δ t ++ lensC n δ t).filter (free n δ Y)).length) =
    (Sm (subl (lensA δ (t + δ) ++ lensC n δ (t + δ))) fun Y => 2 ^ ((lens n t).filter (free n δ Y)).length) + Sm (subl (lensA δ t ++ lensC n δ t)) fun X => 2 ^ ((lens n (t + δ)).filter (free n δ X)).length := by
  simp only [pow_apart]
  have key := Sm_pairs (A := lensA δ (t + δ)) (B := lensB n δ (t + δ)) (C := lensC n δ (t + δ)) (A' := lensA δ t) (B' := lensB n δ t) (C' := lensC n δ t) (ψ := fun Y X => apart n δ Y X) fun X₁ X₂ X₃ Y₁ Y₂ Y₃ a1 a2 a3 a4 => by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ a3
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ a4
    have b1 := (mem_lensB h1 h3 h4).1 ((mem_subl.1 a1).subset hy)
    have b2 := (mem_lensB h1 h3 h4).1 ((mem_subl.1 a2).subset hx)
    refine ite_eq_right fun h => ?_
    have := free_iff.1 (List.all_eq_true.1 h x (by simp [hx])) y (by simp [hy])
    exact this (by unfold Cr; omega)
  rw [← lens_split h1 h3 h4, ← lens_split h1 h3 h4] at key
  rw [key, Nat.add_comm]
  congr 1
  rw [Sm_comm]
  exact Sm_congr fun X _ => Sm_congr fun Y _ => apart_comm X Y
end

/-! ## The sums -/
section
variable {n δ : Nat} (h1 : 3 ≤ δ) (h3 : n = 3 * δ + 1 ∨ n + 1 = 3 * δ)
include h1 h3
/-- the numbers of small, middle and large lengths -/
theorem low_mid' (t : Nat) : low δ (t + δ) + low δ (n + (t + δ)) + 1 = δ ∧ (n - 2 - t % 2) / 2 + 1 = δ + mid n δ t ∧ low δ (t + δ) + (t + δ) % 2 = low δ (n + (t + δ)) + (n + (t + δ)) % 2 ∧ low δ (t + δ) = low δ t ∧
    low δ (n + (t + δ)) = low δ (n + t) ∧ ((n = 3 * δ + 1 ∧ mid n δ t = low δ (t + δ) + (t + δ) % 2) ∨ (n + 1 = 3 * δ ∧ mid n δ t + 1 = low δ (t + δ) + (t + δ) % 2)) ∧
    n + (t + δ) % 2 + (n + (t + δ)) % 2 = 2 * δ + 2 * mid n δ t + 2 := by
  obtain ⟨u, hu⟩ : ∃ u, δ = 2 * u ∨ δ = 2 * u + 1 := ⟨δ / 2, by omega⟩
  unfold mid low
  rcases h3 with h3 | h3 <;> rcases hu with hu | hu <;> rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · rw [show (t + δ) % 2 = 0 by omega, show (n + (t + δ)) % 2 = 1 by omega, show (n + t) % 2 = 1 by omega, ht]; omega
  · rw [show (t + δ) % 2 = 1 by omega, show (n + (t + δ)) % 2 = 0 by omega, show (n + t) % 2 = 0 by omega, ht]; omega
  · rw [show (t + δ) % 2 = 1 by omega, show (n + (t + δ)) % 2 = 1 by omega, show (n + t) % 2 = 0 by omega, ht]; omega
  · rw [show (t + δ) % 2 = 0 by omega, show (n + (t + δ)) % 2 = 0 by omega, show (n + t) % 2 = 1 by omega, ht]; omega
  · rw [show (t + δ) % 2 = 0 by omega, show (n + (t + δ)) % 2 = 1 by omega, show (n + t) % 2 = 1 by omega, ht]; omega
  · rw [show (t + δ) % 2 = 1 by omega, show (n + (t + δ)) % 2 = 0 by omega, show (n + t) % 2 = 0 by omega, ht]; omega
  · rw [show (t + δ) % 2 = 1 by omega, show (n + (t + δ)) % 2 = 1 by omega, show (n + t) % 2 = 0 by omega, ht]; omega
  · rw [show (t + δ) % 2 = 0 by omega, show (n + (t + δ)) % 2 = 0 by omega, show (n + t) % 2 = 1 by omega, ht]; omega
omit h3 in
/-- the lengths in a class, counted from both ends -/
theorem len_small (t : Nat) {i : Nat} (hi : i < low δ (t + δ)) : 2 ≤ 2 + (t + δ) % 2 + 2 * i ∧ 2 + (t + δ) % 2 + 2 * i ≤ δ ∧ (2 + (t + δ) % 2 + 2 * i + t + δ) % 2 = 0 := by
  unfold low at hi; omega
theorem len_large (t : Nat) {j : Nat} (hj : j < low δ (n + (t + δ))) : n - (2 + (n + (t + δ)) % 2 + 2 * j) + 2 ≤ n ∧ n ≤ n - (2 + (n + (t + δ)) % 2 + 2 * j) + δ ∧ (n - (2 + (n + (t + δ)) % 2 + 2 * j) + t + δ) % 2 = 0 := by
  unfold low at hj; omega
/-- the values of `fr` -/
theorem fr_values (t : Nat) : fr n δ t 0 n = δ - 3 + (mid n δ t + 2) ∧
    (∀ j, j < low δ (n + (t + δ)) → j + fr n δ t 0 (n - (2 + (n + (t + δ)) % 2 + 2 * j)) = δ - 3 + (mid n δ t - (n + (t + δ)) % 2 - j + 1)) ∧
    (∀ i, i < low δ (t + δ) → i + fr n δ t (2 + (t + δ) % 2 + 2 * i) n = δ - 3 + (mid n δ t - (t + δ) % 2 - i + 1)) ∧
    ∀ i j, i < low δ (t + δ) → j < low δ (n + (t + δ)) → i + (j + fr n δ t (2 + (t + δ) % 2 + 2 * i) (n - (2 + (n + (t + δ)) % 2 + 2 * j))) = δ - 3 + (mid n δ t - (t + δ) % 2 - i - (n + (t + δ)) % 2 - j) := by
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := low_mid' h1 h3 t
  have g1 : 2 ≤ δ := by omega
  have g2 : 2 * δ + 2 ≤ n := by omega
  have g3 : 3 * δ ≤ n + 1 := by omega
  have c0 := fr_none g1 g2 t
  have c1 := fun j hj => fr_large g1 g2 t (len_large h1 h3 t (j := j) hj).1 (len_large h1 h3 t hj).2.1 (len_large h1 h3 t hj).2.2
  have c2 := fun i hi => fr_small g1 g2 t (len_small h1 t (i := i) hi).1 (len_small h1 t hi).2.1 (len_small h1 t hi).2.2
  have c3 := fun i j hi hj => fr_near g1 g2 t g3 (len_small h1 t (i := i) hi).2.1 (len_small h1 t hi).2.2 (len_large h1 h3 t (j := j) hj).1 (len_large h1 h3 t hj).2.1 (len_large h1 h3 t hj).2.2
  have c4 := fun i j hi hj => fr_far g1 g2 t (len_small h1 t (i := i) hi).1 (len_small h1 t hi).2.1 (len_small h1 t hi).2.2 (len_large h1 h3 t (j := j) hj).1 (len_large h1 h3 t hj).2.1 (len_large h1 h3 t hj).2.2
  have d1 := fun j hj => (len_large h1 h3 t (j := j) hj).1
  have d2 := fun j hj => (len_large h1 h3 t (j := j) hj).2.1
  clear F4 F5 g3
  generalize (n - 2 - t % 2) / 2 = K at *
  generalize low δ (t + δ) = a at *
  generalize low δ (n + (t + δ)) = b at *
  generalize mid n δ t = T at *
  generalize (t + δ) % 2 = e at *
  generalize (n + (t + δ)) % 2 = f at *
  refine ⟨by omega, fun j hj => ?_, fun i hi => ?_, fun i j hi hj => ?_⟩
  · have := c1 j hj; have := d1 j hj; have := d2 j hj; clear c1 c2 c3 c4 d1 d2; omega
  · have := c2 i hi; clear c1 c2 c3 c4 d1 d2; omega
  · have e1 := d1 j hj; have e2 := d2 j hj
    have e3 := c3 i j hi hj; have e4 := c4 i j hi hj
    clear c1 c2 c3 c4 d1 d2 c0
    rcases Nat.lt_or_ge (n - (2 + f + 2 * j)) (2 + e + 2 * i + 2 * δ) with h | h
    · have := e3 h; clear e3 e4; omega
    · have := e4 h; clear e3 e4; omega

omit h1 h3 in
theorem free_append (Y₁ Y₂ : List Nat) (x : Nat) : free n δ (Y₁ ++ Y₂) x = (free n δ Y₁ x && free n δ Y₂ x) := by unfold free; exact List.all_append
theorem sub_small {e : Nat} {Y : List Nat} (hY : Y ∈ subl (lensA δ e)) : Y ∈ subl (lens n e) ∧ top Y ≤ δ := by
  have h : Y ∈ subl (lens n e) := by
    rw [mem_subl, lens_split h1 (by omega) (by omega)]; exact (mem_subl.1 hY).trans (List.sublist_append_left _ _)
  refine ⟨h, ?_⟩
  rcases ends (by omega) h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
  · omega
  · exact ((mem_lensA (n := n) h1 (by omega) (by omega)).1 ((mem_subl.1 hY).subset h2)).2.1
theorem sub_large {e : Nat} {Y : List Nat} (hY : Y ∈ subl (lensC n δ e)) : Y ∈ subl (lens n e) ∧ n ≤ bot n Y + δ := by
  have h : Y ∈ subl (lens n e) := by
    rw [mem_subl, lens_split h1 (by omega) (by omega)]; exact (mem_subl.1 hY).trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
  refine ⟨h, ?_⟩
  rcases ends (by omega) h with ⟨_, _, h2⟩ | ⟨_, _, h2, _⟩
  · omega
  · exact ((mem_lensC h1 (by omega) (by omega)).1 ((mem_subl.1 hY).subset h2)).1
/-- sums over the sets of small and of large lengths -/
theorem Sm_ends (e : Nat) (G : Nat → Nat → Nat) : (Sm (subl (lensA δ e)) fun Y₁ => Sm (subl (lensC n δ e)) fun Y₂ => G (top Y₁) (bot n Y₂)) =
    G 0 n + (sumN (low δ (n + e)) fun j => 2 ^ j * G 0 (n - (2 + (n + e) % 2 + 2 * j))) + sumN (low δ e) fun i => 2 ^ i * G (2 + e % 2 + 2 * i) n + sumN (low δ (n + e)) fun j => 2 ^ i * (2 ^ j * G (2 + e % 2 + 2 * i) (n - (2 + (n + e) % 2 + 2 * j))) := by
  have a := (low_mid (n := n) h1 (by omega) (by omega) e).2.2.2.2.2
  have e1 : ∀ y, (Sm (subl (lensC n δ e)) fun Y₂ => G y (bot n Y₂)) = G y n + sumN (low δ (n + e)) fun j => 2 ^ j * G y (n - (2 + (n + e) % 2 + 2 * j)) := fun y => by
    unfold lensC
    rw [Sm_bot n (G y)]
    congr 1
    exact sumN_congr fun j hj => by congr 2; omega
  rw [Sm_congr fun Y₁ _ => e1 (top Y₁)]
  unfold lensA
  rw [Sm_top fun y => G y n + sumN (low δ (n + e)) fun j => 2 ^ j * G y (n - (2 + (n + e) % 2 + 2 * j))]
  congr 1
  exact sumN_congr fun i _ => by rw [Nat.mul_add, sumN_mul]
end
/-- the sum in the following theorem -/
def Phi (T e f a b : Nat) : Nat := 2 * 2 ^ (T + 1) + (sumN b fun j => 2 ^ (T - f - j + 1)) + sumN a fun i => 2 ^ (T - e - i + 1) + sumN b fun j => 2 ^ (T - e - i - f - j)
section
variable {n δ : Nat} (h1 : 3 ≤ δ) (h3 : n = 3 * δ + 1 ∨ n + 1 = 3 * δ)
include h1 h3
theorem ends_sum (t : Nat) : (Sm (subl (lensA δ (t + δ) ++ lensC n δ (t + δ))) fun Y => 2 ^ ((lens n t).filter (free n δ Y)).length) = 2 ^ (δ - 3) * Phi (mid n δ t) ((t + δ) % 2) ((n + (t + δ)) % 2) (low δ (t + δ)) (low δ (n + (t + δ))) := by
  obtain ⟨v0, v1, v2, v3⟩ := fr_values h1 h3 t
  rw [Sm_subl_append, Sm_congr fun Y₁ a1 => Sm_congr fun Y₂ a2 => show 2 ^ ((lens n t).filter (free n δ (Y₁ ++ Y₂))).length = 2 ^ fr n δ t (top Y₁) (bot n Y₂) by
    have b1 := sub_small h1 h3 a1
    have b2 := sub_large h1 h3 a2
    unfold fr
    rw [List.filter_congr fun x _ => (free_append Y₁ Y₂ x).trans (free_ends (by omega) (by omega) b1.1 b2.1 b1.2 b2.2)], Sm_ends h1 h3 _ fun y w => 2 ^ fr n δ t y w]
  unfold Phi
  rw [Nat.mul_add, Nat.mul_add, ← sumN_mul, ← sumN_mul]
  congr 1
  · congr 1
    · rw [v0, Nat.pow_add, show mid n δ t + 2 = mid n δ t + 1 + 1 from rfl, Nat.pow_succ 2 (mid n δ t + 1), Nat.mul_comm (2 ^ (mid n δ t + 1)) 2]
    · exact sumN_congr fun j hj => by rw [← Nat.pow_add, v1 j hj, Nat.pow_add]
  · refine sumN_congr fun i hi => ?_
    rw [Nat.mul_add, ← sumN_mul, ← Nat.pow_add, v2 i hi, Nat.pow_add]
    congr 1
    exact sumN_congr fun j hj => by rw [← Nat.pow_add, ← Nat.pow_add, v3 i j hi hj, Nat.pow_add]
end
end KPageCrossing
