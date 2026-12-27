import KPageCrossing.ThreeSame
/-! Counting with codes: a list of pairwise different objects is not longer than the number of possible codes. -/
namespace KPageCrossing

/-- the list is divided according to the value of `φ` -/
theorem length_parts {X : Type} (φ : X → Nat) (B : Nat) : ∀ L : List X, (∀ x, x ∈ L → φ x < B) → L.length = sumN B fun v => (L.filter fun x => decide (φ x = v)).length
  | [], _ => (sumN_zero B).symm
  | x :: L, h => by
    have ih := length_parts φ B L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have e : ∀ v, ((x :: L).filter fun y => decide (φ y = v)).length = (L.filter fun y => decide (φ y = v)).length + if v = φ x then 1 else 0 := by
      intro v
      by_cases hv : φ x = v
      · rw [List.filter_cons_of_pos (p := fun y => decide (φ y = v)) (decide_eq_true hv), List.length_cons, ite_eq_left hv.symm]
      · rw [List.filter_cons_of_neg (p := fun y => decide (φ y = v)) (by simp [hv]), ite_eq_right fun e => hv e.symm]
        rfl
    have one : sumN B (fun v => if v = φ x then 1 else 0) = 1 := by
      have key : ∀ (C a : Nat), a < C → sumN C (fun v => if v = a then 1 else 0) = 1 := by
        intro C
        induction C with
        | zero => intro a ha; omega
        | succ C ih =>
          intro a ha
          simp only [sumN]
          rcases Nat.lt_or_ge a C with h1 | h1
          · rw [ih a h1, ite_eq_right (by omega)]
          · have : a = C := by omega
            subst this
            rw [sumN_congr (G := fun _ => 0) fun i hi => ite_eq_right (by omega), sumN_zero, ite_eq_left rfl]
      exact key B (φ x) hx
    rw [sumN_congr fun v _ => e v, sumN_add, one, ← ih, List.length_cons]

/-- the product of the numbers `B j` over a list -/
def prodL {ι : Type} (B : ι → Nat) : List ι → Nat
  | [] => 1
  | j :: js => B j * prodL B js
theorem prodL_append {ι : Type} (B : ι → Nat) : ∀ l l' : List ι, prodL B (l ++ l') = prodL B l * prodL B l'
  | [], l' => (Nat.one_mul _).symm
  | j :: l, l' => by show B j * prodL B (l ++ l') = B j * prodL B l * prodL B l'; rw [prodL_append B l l', Nat.mul_assoc]
theorem prodL_const {ι : Type} (B : ι → Nat) (b : Nat) : ∀ l : List ι, (∀ j, j ∈ l → B j = b) → prodL B l = b ^ l.length
  | [], _ => rfl
  | j :: l, h => by
    show B j * prodL B l = b ^ (l.length + 1)
    rw [h j List.mem_cons_self, prodL_const B b l fun i hi => h i (List.mem_cons_of_mem _ hi), Nat.pow_succ, Nat.mul_comm]
theorem prodL_map {ι κ : Type} (B : ι → Nat) (g : κ → ι) : ∀ l : List κ, prodL B (l.map g) = prodL (fun x => B (g x)) l
  | [] => rfl
  | x :: l => by show B (g x) * prodL B (l.map g) = B (g x) * _; rw [prodL_map B g l]

open Classical in
/-- all values of a map on a list, each of them once -/
theorem exists_values {X Y : Type} (φ : X → Y) (F : Nat) : ∀ (N : Nat) (L : List X), L.length ≤ N → (∀ v, (L.filter fun x => decide (φ x = v)).length ≤ F) →
    ∃ V : List Y, V.Nodup ∧ (∀ v, v ∈ V → ∃ x, x ∈ L ∧ φ x = v) ∧ L.length ≤ V.length * F
  | _, [], _, _ => ⟨[], List.nodup_nil, fun v h => absurd h List.not_mem_nil, Nat.zero_le _⟩
  | 0, x :: L, h, _ => absurd h (by simp)
  | N + 1, x :: L, h, hF => by
    have e := List.length_eq_countP_add_countP (l := x :: L) (fun y => decide (φ y = φ x))
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at e
    have sub : (x :: L).filter (fun y => decide (¬ decide (φ y = φ x) = true)) = L.filter fun y => decide (¬ decide (φ y = φ x) = true) := by
      rw [List.filter_cons_of_neg (p := fun y => decide (¬ decide (φ y = φ x) = true)) (by simp)]
    rw [sub] at e
    have h1 := List.length_filter_le (fun y => decide (¬ decide (φ y = φ x) = true)) L
    obtain ⟨V, v1, v2, v3⟩ := exists_values φ F N (L.filter fun y => decide (¬ decide (φ y = φ x) = true)) (by rw [List.length_cons] at h; omega) fun v =>
      Nat.le_trans (((List.filter_sublist (l := L)).trans (List.sublist_cons_self x L)).filter _).length_le (hF v)
    refine ⟨φ x :: V, List.nodup_cons.2 ⟨fun h2 => ?_, v1⟩, fun v hv => ?_, ?_⟩
    · obtain ⟨y, y1, y2⟩ := v2 _ h2
      have := (List.mem_filter.1 y1).2
      simp [y2] at this
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨x, List.mem_cons_self, rfl⟩
      · obtain ⟨y, y1, y2⟩ := v2 v hv
        exact ⟨y, List.mem_cons_of_mem _ (List.mem_filter.1 y1).1, y2⟩
    · have h2 := hF (φ x)
      rw [List.length_cons (as := V), Nat.succ_mul]
      omega

section
variable {X ι Y : Type}
open Classical in
/-- Objects that are different have different codes. The part of the code with the index `j` has at most `B j` values. -/
theorem count_maps (R : X → X → Prop) (B : ι → Nat) : ∀ (js : List ι) (F : ι → X → Y) (L : List X), (∀ j, j ∈ js → ∀ V : List Y, V.Nodup → (∀ v, v ∈ V → ∃ x, x ∈ L ∧ F j x = v) → V.length ≤ B j) →
    L.Pairwise (fun x y => ¬ R x y) → (∀ x y, x ∈ L → y ∈ L → (∀ j, j ∈ js → F j x = F j y) → R x y) → L.length ≤ prodL B js
  | [], F, L, _, h2, h3 => by
    match L, h2, h3 with
    | [], _, _ => exact Nat.zero_le _
    | [_], _, _ => exact Nat.le_refl 1
    | x :: y :: L, h2, h3 =>
      exact absurd (h3 x y List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) fun j hj => absurd hj List.not_mem_nil) ((List.pairwise_cons.1 h2).1 y List.mem_cons_self)
  | j :: js, F, L, h1, h2, h3 => by
    obtain ⟨V, v1, v2, v3⟩ := exists_values (F j) (prodL B js) L.length L (Nat.le_refl _) fun v => by
      refine count_maps R B js F _ (fun i hi V w1 w2 => h1 i (List.mem_cons_of_mem _ hi) V w1 fun u hu => ?_) (h2.filter _) fun x y hx hy h => ?_
      · obtain ⟨x, x1, x2⟩ := w2 u hu
        exact ⟨x, (List.mem_filter.1 x1).1, x2⟩
      · obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
        obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
        refine h3 x y hx1 hy1 fun i hi => ?_
        rcases List.mem_cons.1 hi with e | hi
        · rw [e, of_decide_eq_true hx2, of_decide_eq_true hy2]
        · exact h i hi
    exact Nat.le_trans v3 (Nat.mul_le_mul_right _ (h1 j List.mem_cons_self V v1 v2))
end

/-- different numbers below `b` -/
theorem nodup_below {b : Nat} {V : List Nat} (h1 : V.Nodup) (h2 : ∀ v, v ∈ V → v < b) : V.length ≤ b := by
  have := h1.length_le_of_subset (l₂ := List.range b) fun v hv => List.mem_range.2 (h2 v hv)
  rwa [List.length_range] at this
/-- Now a part of the code consists of a number below `B`. -/
theorem count_digits {X ι : Type} (R : X → X → Prop) (B : Nat) (js : List ι) (F : ι → X → Nat) (L : List X) (h1 : ∀ x, x ∈ L → ∀ j, j ∈ js → F j x < B) (h2 : L.Pairwise fun x y => ¬ R x y)
    (h3 : ∀ x y, x ∈ L → y ∈ L → (∀ j, j ∈ js → F j x = F j y) → R x y) : L.length ≤ B ^ js.length := by
  rw [← prodL_const (fun _ => B) B js fun _ _ => rfl]
  refine count_maps R (fun _ => B) js F L (fun j hj V v1 v2 => nodup_below v1 fun v hv => ?_) h2 h3
  obtain ⟨x, x1, rfl⟩ := v2 v hv
  exact h1 x x1 j hj
end KPageCrossing
