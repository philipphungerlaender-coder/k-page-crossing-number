import KPageCrossing.Degree
import KPageCrossing.Triangle
/-! Two-layer drawings in which every edge is crossed at most `q` times. -/
namespace KPageCrossing

/-! ## Sums with few terms -/
theorem layer_ite {P : Prop} [Decidable P] (h : (if P then 1 else 0) ≠ 0) : P := Classical.byContradiction fun h' => h (ite_eq_right h')
/-- if at most one term is not zero -/
theorem layer_one_term (F : Nat → Nat) (hF : ∀ i, F i ≤ 1) : ∀ n, (∀ i j, i < n → j < n → F i ≠ 0 → F j ≠ 0 → i = j) → sumN n F ≤ 1
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have ih := layer_one_term F hF n fun i j hi hj => h i j (by omega) (by omega)
    show sumN n F + F n ≤ 1
    by_cases h1 : F n = 0
    · omega
    · have : sumN n F = 0 := by
        rw [← sumN_zero n]
        refine sumN_congr fun i hi => Classical.byContradiction fun h2 => ?_
        have := h i n (by omega) (by omega) h2 h1
        omega
      have := hF n
      omega
/-- among the numbers `i < n` with a property there is one with the smallest key -/
theorem layer_least (P : Nat → Prop) (key : Nat → Nat) : ∀ n, (∃ i, i < n ∧ P i) → ∃ i, i < n ∧ P i ∧ ∀ j, j < n → P j → key i ≤ key j
  | 0, ⟨i, hi, _⟩ => absurd hi (by omega)
  | n + 1, h => by
    by_cases h1 : ∃ i, i < n ∧ P i
    · obtain ⟨i, hi, h2, h3⟩ := layer_least P key n h1
      by_cases h4 : P n ∧ key n < key i
      · refine ⟨n, by omega, h4.1, fun j hj h5 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h6 | h6
        · have := h3 j h6 h5; omega
        · subst h6; exact Nat.le_refl _
      · refine ⟨i, by omega, h2, fun j hj h5 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h6 | h6
        · exact h3 j h6 h5
        · subst h6
          exact Nat.le_of_not_lt fun h7 => h4 ⟨h5, h7⟩
    · obtain ⟨i, hi, h2⟩ := h
      have : i = n := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h6 | h6
        · exact absurd ⟨i, h6, h2⟩ h1
        · exact h6
      subst this
      refine ⟨i, hi, h2, fun j hj h5 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h6 | h6
      · exact absurd ⟨j, h6, h5⟩ h1
      · subst h6; exact Nat.le_refl _

/-! ## The bound for the number of edges -/
section
variable (h : Nat → Nat → Nat) (P Q : Nat → Nat) (a b : Nat)
/-- The vertices of the two classes are `i < a` with the positions `P i` and `j < b` with the positions `Q j`, and `h i j = 1` if they are adjacent. This is the number of edges that cross the edge between `i` and `j`. -/
def layerCross (i j : Nat) : Nat := sumN a fun x => sumN b fun y => if (P i < P x ∧ Q j < Q y) ∨ (P x < P i ∧ Q y < Q j) then h x y else 0
/-- the edge between `i` and `j` is neither the first nor the last edge at `i` -/
def layerInner (i j : Nat) : Prop := h i j ≠ 0 ∧ (∃ y, y < b ∧ h i y ≠ 0 ∧ Q y < Q j) ∧ ∃ y, y < b ∧ h i y ≠ 0 ∧ Q j < Q y
open Classical in
/-- `1` for the edges with `layerInner` -/
noncomputable def layerOne (i j : Nat) : Nat := if layerInner h Q b i j then 1 else 0
variable {h P Q a b} (hh : ∀ i j, h i j ≤ 1) (hP : ∀ i j, i < a → j < a → P i = P j → i = j) (hQ : ∀ i j, i < b → j < b → Q i = Q j → i = j)
theorem layerOne_le (i j : Nat) : layerOne h Q b i j ≤ h i j := by
  unfold layerOne
  split
  · next h1 => have := h1.1; omega
  · exact Nat.zero_le _
include hh hQ
/-- at every vertex of the first class at most two edges are not inner edges -/
theorem layer_count (i : Nat) : sumN b (h i) ≤ sumN b (layerOne h Q b i) + 2 := by
  classical
  let F : Nat → Nat := fun j => if h i j ≠ 0 ∧ ¬ ∃ y, y < b ∧ h i y ≠ 0 ∧ Q y < Q j then 1 else 0
  let G : Nat → Nat := fun j => if h i j ≠ 0 ∧ ¬ ∃ y, y < b ∧ h i y ≠ 0 ∧ Q j < Q y then 1 else 0
  have h1 : sumN b F ≤ 1 := by
    refine layer_one_term F (fun j => by show (if _ then 1 else 0) ≤ 1; split <;> omega) b fun j k hj hk h1 h2 => ?_
    have a1 := layer_ite h1
    have a2 := layer_ite h2
    refine hQ j k hj hk ?_
    have b1 : ¬ Q k < Q j := fun h3 => a1.2 ⟨k, hk, a2.1, h3⟩
    have b2 : ¬ Q j < Q k := fun h3 => a2.2 ⟨j, hj, a1.1, h3⟩
    omega
  have h2 : sumN b G ≤ 1 := by
    refine layer_one_term G (fun j => by show (if _ then 1 else 0) ≤ 1; split <;> omega) b fun j k hj hk h1 h2 => ?_
    have a1 := layer_ite h1
    have a2 := layer_ite h2
    refine hQ j k hj hk ?_
    have b1 : ¬ Q j < Q k := fun h3 => a1.2 ⟨k, hk, a2.1, h3⟩
    have b2 : ¬ Q k < Q j := fun h3 => a2.2 ⟨j, hj, a1.1, h3⟩
    omega
  have h3 : sumN b (h i) ≤ sumN b fun j => layerOne h Q b i j + (F j + G j) := by
    refine sumN_le fun j hj => ?_
    have := hh i j
    by_cases c0 : h i j = 0
    · omega
    · by_cases c1 : ∃ y, y < b ∧ h i y ≠ 0 ∧ Q y < Q j
      · by_cases c2 : ∃ y, y < b ∧ h i y ≠ 0 ∧ Q j < Q y
        · have : layerOne h Q b i j = 1 := ite_eq_left ⟨c0, c1, c2⟩
          omega
        · have : G j = 1 := ite_eq_left ⟨c0, c2⟩
          omega
      · have : F j = 1 := ite_eq_left ⟨c0, c1⟩
        omega
  rw [sumN_add, sumN_add] at h3
  omega
omit hQ
include hP
/-- every edge between an inner neighbour of `i` and another vertex of the first class crosses the first or the last edge at `i` -/
theorem layer_row {q i : Nat} (hi : i < a) (hq : ∀ j, j < b → h i j ≠ 0 → layerCross h P Q a b i j ≤ q) :
    (sumN b fun j => layerOne h Q b i j * sumN a fun x => h x j) ≤ 2 * q + sumN b (layerOne h Q b i) := by
  by_cases h0 : ∃ j, j < b ∧ h i j ≠ 0
  · obtain ⟨j1, b1, c1, d1⟩ := layer_least (fun j => h i j ≠ 0) Q b h0
    obtain ⟨j2, b2, c2, d2⟩ := layer_least (fun j => h i j ≠ 0) (fun j => sumN b Q - Q j) b h0
    have le : ∀ j, j < b → Q j ≤ sumN b Q := by
      intro j hj
      have := sumN_split Q (j + 1) (b - (j + 1))
      rw [show j + 1 + (b - (j + 1)) = b by omega, show sumN (j + 1) Q = sumN j Q + Q j from rfl] at this
      omega
    have h1 : (sumN b fun j => layerOne h Q b i j * sumN a fun x => h x j) ≤
        sumN b fun j => (sumN a fun x => if (P i < P x ∧ Q j1 < Q j) ∨ (P x < P i ∧ Q j < Q j1) then h x j else 0) +
          ((sumN a fun x => if (P i < P x ∧ Q j2 < Q j) ∨ (P x < P i ∧ Q j < Q j2) then h x j else 0) + layerOne h Q b i j) := by
      refine sumN_le fun j hj => ?_
      by_cases h2 : layerInner h Q b i j
      · have e : layerOne h Q b i j = 1 := ite_eq_left h2
        rw [e, Nat.one_mul]
        obtain ⟨_, ⟨y, hy, h3, h4⟩, z, hz, h5, h6⟩ := h2
        have a1 := d1 y hy h3
        have a2 := d2 z hz h5
        have a3 := le z hz
        have a4 := le j2 b2
        have h7 : (sumN a fun x => h x j) ≤ sumN a fun x => (if (P i < P x ∧ Q j1 < Q j) ∨ (P x < P i ∧ Q j < Q j1) then h x j else 0) +
            ((if (P i < P x ∧ Q j2 < Q j) ∨ (P x < P i ∧ Q j < Q j2) then h x j else 0) + if x = i then 1 else 0) := by
          refine sumN_le fun x hx => ?_
          rcases Nat.lt_trichotomy (P i) (P x) with h8 | h8 | h8
          · rw [ite_eq_left (Or.inl ⟨h8, by omega⟩)]; omega
          · have := hP i x hi hx h8
            subst this
            have := hh i j
            rw [ite_eq_left rfl]; omega
          · rw [ite_eq_left (c := (P i < P x ∧ Q j2 < Q j) ∨ (P x < P i ∧ Q j < Q j2)) (Or.inr ⟨h8, by omega⟩)]; omega
        have h8 : (sumN a fun x => if x = i then 1 else 0) ≤ 1 :=
          layer_one_term _ (fun x => by split <;> omega) a fun x y _ _ h9 h10 => by
            have := layer_ite h9
            have := layer_ite h10
            omega
        rw [sumN_add, sumN_add] at h7
        omega
      · have e : layerOne h Q b i j = 0 := ite_eq_right h2
        rw [e, Nat.zero_mul]; exact Nat.zero_le _
    have h2 := hq j1 b1 c1
    have h3 := hq j2 b2 c2
    unfold layerCross at h2 h3
    rw [sumN_comm] at h2 h3
    rw [sumN_add, sumN_add] at h1
    omega
  · have : (sumN b fun j => layerOne h Q b i j * sumN a fun x => h x j) = 0 := by
      rw [← sumN_zero b]
      refine sumN_congr fun j hj => ?_
      have : layerOne h Q b i j = 0 := ite_eq_right fun h1 => h0 ⟨j, hj, h1.1⟩
      rw [this, Nat.zero_mul]
    omega
include hQ
/-- If every edge is crossed at most `q` times, then there are at most `√(2 q a b) + 2 a + b` edges. -/
theorem layer_edges {q r : Nat} (hq : ∀ i j, i < a → j < b → h i j ≠ 0 → layerCross h P Q a b i j ≤ q) (hr : (sumN a fun i => sumN b fun j => h i j) = 2 * a + b + r) :
    r * r ≤ 2 * q * (a * b) := by
  let M : Nat → Nat := fun j => sumN a fun i => layerOne h Q b i j
  have h1 : 2 * a + b + r ≤ sumN b M + a * 2 := by
    have := sumN_le (n := a) fun i _ => layer_count hh hQ i
    rw [sumN_add, sumN_const, sumN_comm a b fun i j => layerOne h Q b i j] at this
    rw [← hr]; exact this
  have h2 : (sumN b fun j => M j * M j) ≤ 2 * q * a + sumN b M := by
    have a1 : (sumN b fun j => M j * M j) ≤ sumN b fun j => sumN a fun i => layerOne h Q b i j * sumN a fun x => h x j := by
      refine sumN_le fun j _ => ?_
      rw [sumN_mul_right]
      exact Nat.mul_le_mul_left _ (sumN_le fun i _ => layerOne_le i j)
    rw [sumN_comm] at a1
    have a2 := sumN_le (n := a) fun i hi => layer_row hh hP hi fun j hj => hq i j hi hj
    rw [sumN_add, sumN_const, sumN_comm a b fun i j => layerOne h Q b i j, Nat.mul_comm a] at a2
    exact Nat.le_trans a1 a2
  have h3 := square_sum M b
  have h4 := Nat.le_trans h3 (Nat.mul_le_mul_left b h2)
  obtain ⟨t, ht⟩ : ∃ t, sumN b M = b + r + t := ⟨sumN b M - (b + r), by omega⟩
  rw [ht] at h4
  have e1 : (b + r + t) * (b + r + t) = b * (b + r + t) + (b * r + b * t + 2 * (r * t) + t * t) + r * r := by grind
  have e2 : b * (2 * q * a + (b + r + t)) = b * (b + r + t) + 2 * q * (a * b) := by grind
  omega
end

/-- Two-layer drawings with few crossings on every edge. The first `a` vertices and the last `b` vertices are the two classes, and on the spine the first class comes before the second one.
If every edge is crossed at most `q` times, then there are at most `√(2 q a b) + a + b + min (a, b)` edges: for `a + b + min (a, b) + r` edges we have `r² ≤ 2 q a b`. -/
theorem two_layer_edges {a b q r : Nat} (D : GraphDrawing (a + b) 1) (h1 : ∀ u v, u.val < a → a ≤ v.val → D.pos u < D.pos v)
    (h2 : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → u.val < a ∧ a ≤ v.val) (h3 : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ q)
    (hr : D.edges = a + b + min a b + r) : r * r ≤ 2 * q * (a * b) := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · have : D.edges = 0 := by
      unfold GraphDrawing.edges sumFin
      rw [show List.finRange (a + b) = [] from List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, h0])]; rfl
    rw [show r = 0 by omega]; simp
  · let v : Nat → Fin (a + b) := fun i => ⟨i % (a + b), Nat.mod_lt _ h0⟩
    have e1 : ∀ F : Fin (a + b) → Nat, sumFin (a + b) F = sumN a (fun i => F (v i)) + sumN b fun j => F (v (a + j)) := by
      intro F
      rw [← sumN_split, ← sumFin_val]
      unfold sumFin
      congr 1
      refine List.map_congr_left fun i _ => congrArg F (Fin.ext ?_)
      exact (Nat.mod_eq_of_lt i.isLt).symm
    have va : ∀ i, i < a → (v i).val = i := fun i hi => Nat.mod_eq_of_lt (by omega)
    have vb : ∀ j, j < b → (v (a + j)).val = a + j := fun j hj => Nat.mod_eq_of_lt (by omega)
    let h : Nat → Nat → Nat := fun i j => if D.page (v i) (v (a + j)) ≠ none then 1 else 0
    let P : Nat → Nat := fun i => D.pos (v i)
    let Q : Nat → Nat := fun j => D.pos (v (a + j))
    have lt : ∀ i j, i < a → j < b → P i < Q j := fun i j hi hj => h1 _ _ (by rw [va i hi]; exact hi) (by rw [vb j hj]; omega)
    have ge : ∀ i j, i < a → j < b → ¬ Q j < P i := fun i j hi hj => Nat.lt_asymm (lt i j hi hj)
    -- there are no edges inside the classes
    have na : ∀ i x, i < a → x < a → D.pos (v i) < D.pos (v x) → ¬ D.page (v i) (v x) ≠ none := by
      intro i x hi hx h4 h5
      have := (h2 _ _ h4 h5).2
      rw [va x hx] at this; omega
    have nb : ∀ j y, j < b → D.pos (v (a + j)) < D.pos y → ¬ D.page (v (a + j)) y ≠ none := by
      intro j y hj h4 h5
      have := (h2 _ _ h4 h5).1
      rw [vb j hj] at this; omega
    have inj : ∀ x y, x < a + b → y < a + b → D.pos (v x) = D.pos (v y) → x = y := by
      intro x y hx hy h4
      have h5 : x % (a + b) = y % (a + b) := congrArg Fin.val (D.pos_inj _ _ h4)
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h5
      exact h5
    have hh : ∀ i j, h i j ≤ 1 := fun i j => by show (if _ then 1 else 0) ≤ 1; split <;> omega
    have hP : ∀ i j, i < a → j < a → P i = P j → i = j := fun i j hi hj h4 => inj i j (by omega) (by omega) h4
    have hQ : ∀ i j, i < b → j < b → Q i = Q j → i = j := fun i j hi hj h4 => by
      have := inj (a + i) (a + j) (by omega) (by omega) h4
      omega
    -- the number of edges
    have e2 : D.edges = sumN a fun i => sumN b fun j => h i j := by
      unfold GraphDrawing.edges
      rw [e1, sumN_congr (n := b) (G := fun _ => 0) fun j hj => ?_, sumN_zero, Nat.add_zero]
      · refine sumN_congr fun i hi => ?_
        rw [e1, sumN_congr (n := a) (G := fun _ => 0) fun x hx => ite_eq_right fun h4 => na i x hi hx h4.1 h4.2, sumN_zero, Nat.zero_add]
        refine sumN_congr fun j hj => ?_
        show _ = if D.page (v i) (v (a + j)) ≠ none then 1 else 0
        by_cases h4 : D.page (v i) (v (a + j)) ≠ none
        · rw [ite_eq_left h4, ite_eq_left ⟨lt i j hi hj, h4⟩]
        · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 h5.2]
      · rw [e1, sumN_congr (n := a) (G := fun _ => 0) fun x _ => ite_eq_right fun h4 => nb j _ hj h4.1 h4.2, sumN_zero,
          sumN_congr (n := b) (G := fun _ => 0) fun x _ => ite_eq_right fun h4 => nb j _ hj h4.1 h4.2, sumN_zero]
    -- the crossings of an edge
    have e3 : ∀ i j, i < a → j < b → h i j ≠ 0 → layerCross h P Q a b i j ≤ q := by
      intro i j hi hj h4
      have h5 := layer_ite h4
      refine Nat.le_trans ?_ (h3 _ _ (lt i j hi hj) h5)
      have one : ∀ x y, D.page x y ≠ none → D.page x y = D.page (v i) (v (a + j)) := by
        intro x y h6
        generalize D.page x y = o at *
        generalize D.page (v i) (v (a + j)) = o' at *
        cases o with
        | none => exact absurd rfl h6
        | some z =>
          cases o' with
          | none => exact absurd rfl h5
          | some z' => exact congrArg some (Fin.ext (by omega))
      let c : Fin (a + b) → Fin (a + b) → Nat := fun x y => if (D.pos (v i) < D.pos x ∧ D.pos x < D.pos (v (a + j))) ∧ (D.pos y < D.pos (v i) ∨ D.pos (v (a + j)) < D.pos y) ∧
        D.page (v i) (v (a + j)) ≠ none ∧ D.page x y = D.page (v i) (v (a + j)) then 1 else 0
      have h6 : D.edgeCrossings (v i) (v (a + j)) = sumFin (a + b) fun x => sumFin (a + b) (c x) := rfl
      have h7 : layerCross h P Q a b i j ≤ sumN a fun x => sumN b fun y => c (v x) (v (a + y)) + c (v (a + y)) (v x) := by
        refine sumN_le fun x hx => sumN_le fun y hy => ?_
        by_cases h8 : h x y = 0
        · rw [h8]; split <;> exact Nat.zero_le _
        · have h9 := layer_ite h8
          have := hh x y
          by_cases k1 : P i < P x ∧ Q j < Q y
          · have : c (v x) (v (a + y)) = 1 := ite_eq_left ⟨⟨k1.1, lt x j hx hj⟩, Or.inr k1.2, h5, one _ _ h9⟩
            split <;> omega
          · by_cases k2 : P x < P i ∧ Q y < Q j
            · have : c (v (a + y)) (v x) = 1 := ite_eq_left ⟨⟨lt i y hi hy, k2.2⟩, Or.inl k2.1, h5, one _ _ (by rw [D.page_symm]; exact h9)⟩
              split <;> omega
            · rw [ite_eq_right fun h10 => h10.elim k1 k2]; exact Nat.zero_le _
      have h8 : (sumN a fun x => sumFin (a + b) (c (v x))) = sumN a (fun x => sumN a fun y => c (v x) (v y)) + sumN a fun x => sumN b fun y => c (v x) (v (a + y)) := by
        rw [← sumN_add]; exact sumN_congr fun x _ => e1 _
      have h9 : (sumN b fun y => sumFin (a + b) (c (v (a + y)))) = sumN b (fun y => sumN a fun x => c (v (a + y)) (v x)) + sumN b fun y => sumN b fun x => c (v (a + y)) (v (a + x)) := by
        rw [← sumN_add]; exact sumN_congr fun x _ => e1 _
      have h10 : (sumN a fun x => sumN b fun y => c (v x) (v (a + y)) + c (v (a + y)) (v x)) =
          (sumN a fun x => sumN b fun y => c (v x) (v (a + y))) + sumN b fun y => sumN a fun x => c (v (a + y)) (v x) := by
        rw [← sumN_comm a b fun x y => c (v (a + y)) (v x), ← sumN_add]; exact sumN_congr fun x _ => sumN_add _ _ _
      rw [h6, e1]
      omega
    -- the smaller class
    rcases Nat.le_total a b with h4 | h4
    · refine layer_edges hh hP hQ e3 ?_
      rw [← e2, hr, Nat.min_eq_left h4]; omega
    · rw [Nat.mul_comm a]
      refine layer_edges (h := fun j i => h i j) (P := Q) (Q := P) (fun j i => hh i j) hQ hP (fun j i hj hi h5 => Nat.le_trans (Nat.le_of_eq ?_) (e3 i j hi hj h5)) ?_
      · unfold layerCross
        rw [sumN_comm]
        refine sumN_congr fun x _ => sumN_congr fun y _ => ?_
        by_cases k1 : (P i < P x ∧ Q j < Q y) ∨ (P x < P i ∧ Q y < Q j)
        · rw [ite_eq_left k1, ite_eq_left (k1.imp And.symm And.symm)]
        · rw [ite_eq_right k1, ite_eq_right fun k2 => k1 (k2.imp And.symm And.symm)]
      · rw [sumN_comm, ← e2, hr, Nat.min_eq_right h4]; omega
end KPageCrossing
