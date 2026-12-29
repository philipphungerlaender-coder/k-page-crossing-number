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

/-- `n` numbers that are at most `c`, and one of them is `0` -/
theorem layer_drop {f : Nat → Nat} {n c : Nat} (h : ∀ i, i < n → f i ≤ c) (h0 : 0 < n → ∃ i, i < n ∧ f i = 0) : sumN n f ≤ (n - 1) * c := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨i, hi, h1⟩ := h0 (Nat.succ_pos n)
    have h2 := sumN_split f i (n - i + 1)
    rw [show i + (n - i + 1) = n + 1 by omega] at h2
    have h6 := sumN_first (fun j => f (i + j)) (n - i)
    change sumN (n - i + 1) (fun j => f (i + j)) = f i + sumN (n - i) (fun j => f (i + (j + 1))) at h6
    have h3 := sumN_le (n := i) (F := f) (G := fun _ => c) fun j hj => h j (by omega)
    have h4 := sumN_le (n := n - i) (F := fun j => f (i + (j + 1))) (G := fun _ => c) fun j hj => h _ (by omega)
    rw [sumN_const] at h3 h4
    have h5 : i * c + (n - i) * c = n * c := by rw [← Nat.add_mul]; congr 1; omega
    rw [h1] at h6
    show sumN (n + 1) f ≤ (n + 1 - 1) * c
    rw [Nat.add_sub_cancel]
    omega

/-! ## Pairs -/
/-- for `u = ∑ f i` with `f i ≤ 1`: the number of pairs is `u (u - 1) / 2`, and the pairs are ordered by `P` -/
theorem layer_pairs {f P : Nat → Nat} {a : Nat} (hf : ∀ i, f i ≤ 1) (hP : ∀ i j, i < a → j < a → P i = P j → i = j) :
    sumN a f * sumN a f ≤ sumN a f + 2 * sumN a fun i => f i * sumN a fun x => if P i < P x then f x else 0 := by
  have h1 : sumN a f * sumN a f = sumN a fun i => sumN a fun x => f i * f x := by
    rw [← sumN_mul_right]; exact sumN_congr fun i _ => (sumN_mul a (f i) f).symm
  let U : Nat → Nat → Nat := fun i x => f i * if P i < P x then f x else 0
  have h2 : ∀ i, i < a → (sumN a fun x => f i * f x) ≤ sumN a fun x => (if x = i then f i else 0) + (U i x + U x i) := by
    intro i hi
    refine sumN_le fun x hx => ?_
    show f i * f x ≤ (if x = i then f i else 0) + ((f i * if P i < P x then f x else 0) + f x * if P x < P i then f i else 0)
    rcases Nat.lt_trichotomy (P i) (P x) with h | h | h
    · rw [ite_eq_left (c := P i < P x) h]; omega
    · have := hP i x hi hx h
      subst this
      rw [ite_eq_left (c := i = i) rfl]
      have := Nat.mul_le_mul_left (f i) (hf i)
      omega
    · rw [ite_eq_left (c := P x < P i) h, Nat.mul_comm (f i) (f x)]; omega
  have h3 : ∀ i, i < a → (sumN a fun x => if x = i then f i else 0) ≤ f i := by
    intro i _
    have h4 := layer_one_term (fun x => if x = i then 1 else 0) (fun x => by split <;> omega) a fun x y _ _ h5 h6 => by
      have := layer_ite h5
      have := layer_ite h6
      omega
    have h5 := Nat.mul_le_mul_left (f i) h4
    rw [← sumN_mul, Nat.mul_one] at h5
    refine Nat.le_trans (sumN_le fun x _ => ?_) h5
    by_cases h6 : x = i
    · rw [ite_eq_left h6, ite_eq_left h6]; omega
    · rw [ite_eq_right h6]; exact Nat.zero_le _
  have h4 := sumN_le (n := a) fun i hi => Nat.le_trans (h2 i hi) (Nat.le_trans (Nat.le_of_eq (sumN_add _ _ _)) (Nat.add_le_add_right (h3 i hi) _))
  rw [← h1, sumN_add] at h4
  have h5 : (sumN a fun i => sumN a fun x => U i x + U x i) = (sumN a fun i => sumN a fun x => U i x) + sumN a fun i => sumN a fun x => U i x := by
    rw [sumN_congr fun i _ => sumN_add a (U i) fun x => U x i, sumN_add, ← sumN_comm a a U]
  have h6 : (sumN a fun i => sumN a fun x => U i x) = sumN a fun i => f i * sumN a fun x => if P i < P x then f x else 0 := sumN_congr fun i _ => sumN_mul a (f i) _
  rw [h5, h6] at h4
  omega
/-- `(u - t) (u - t - 1) ≥ 0` -/
theorem layer_tangent (u t : Nat) : 2 * t * u + u ≤ u * u + t * (t + 1) := by
  rcases Nat.lt_or_ge t u with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, u = t + 1 + c := ⟨u - (t + 1), by omega⟩
    have : (t + 1 + c) * (t + 1 + c) + t * (t + 1) = 2 * t * (t + 1 + c) + (t + 1 + c) + (c * c + c) := by grind
    omega
  · obtain ⟨c, rfl⟩ := Nat.le.dest h
    have : u * u + (u + c) * (u + c + 1) = 2 * (u + c) * u + u + (c * c + c) := by grind
    omega

/-! ## The bound for the number of edges -/
section
variable (h : Nat → Nat → Nat) (P Q : Nat → Nat) (a b : Nat)
/-- The vertices of the two classes are `i < a` with the positions `P i` and `j < b` with the positions `Q j`, and `h i j = 1` if they are adjacent. This is the number of edges that cross the edge between `i` and `j`. -/
def layerCross (i j : Nat) : Nat := sumN a fun x => sumN b fun y => if (P i < P x ∧ Q j < Q y) ∨ (P x < P i ∧ Q y < Q j) then h x y else 0
/-- there is an edge between `i` and `j`, and it is not the first edge at `i` -/
def layerLater (i j : Nat) : Prop := h i j ≠ 0 ∧ ∃ y, y < b ∧ h i y ≠ 0 ∧ Q y < Q j
open Classical in
/-- `1` for the edges with `layerLater` -/
noncomputable def layerOne (i j : Nat) : Nat := if layerLater h Q b i j then 1 else 0
variable {h P Q a b} (hh : ∀ i j, h i j ≤ 1) (hP : ∀ i j, i < a → j < a → P i = P j → i = j) (hQ : ∀ i j, i < b → j < b → Q i = Q j → i = j)
theorem layerOne_le (i j : Nat) : layerOne h Q b i j ≤ h i j := by
  unfold layerOne
  split
  · next h1 => have := h1.1; omega
  · exact Nat.zero_le _
include hh hQ
/-- at every vertex of the first class at most one edge is the first one -/
theorem layer_count (i : Nat) : sumN b (h i) ≤ sumN b (layerOne h Q b i) + 1 := by
  classical
  let F : Nat → Nat := fun j => if h i j ≠ 0 ∧ ¬ ∃ y, y < b ∧ h i y ≠ 0 ∧ Q y < Q j then 1 else 0
  have h1 : sumN b F ≤ 1 := by
    refine layer_one_term F (fun j => by show (if _ then 1 else 0) ≤ 1; split <;> omega) b fun j k hj hk h1 h2 => ?_
    have a1 := layer_ite h1
    have a2 := layer_ite h2
    refine hQ j k hj hk ?_
    have b1 : ¬ Q k < Q j := fun h3 => a1.2 ⟨k, hk, a2.1, h3⟩
    have b2 : ¬ Q j < Q k := fun h3 => a2.2 ⟨j, hj, a1.1, h3⟩
    omega
  have h3 : sumN b (h i) ≤ sumN b fun j => layerOne h Q b i j + F j := by
    refine sumN_le fun j hj => ?_
    have := hh i j
    by_cases c0 : h i j = 0
    · omega
    · by_cases c1 : ∃ y, y < b ∧ h i y ≠ 0 ∧ Q y < Q j
      · have : layerOne h Q b i j = 1 := ite_eq_left ⟨c0, c1⟩
        omega
      · have : F j = 1 := ite_eq_left ⟨c0, c1⟩
        omega
  rw [sumN_add] at h3
  omega
omit hh hQ
/-- every edge between a later vertex of the first class and a neighbour of `i`, but not the first one, crosses the first edge at `i` -/
theorem layer_row {q i : Nat} (hq : ∀ j, j < b → h i j ≠ 0 → layerCross h P Q a b i j ≤ q) :
    (sumN b fun j => layerOne h Q b i j * sumN a fun x => if P i < P x then h x j else 0) ≤ q := by
  by_cases h0 : ∃ j, j < b ∧ h i j ≠ 0
  · obtain ⟨j1, b1, c1, d1⟩ := layer_least (fun j => h i j ≠ 0) Q b h0
    refine Nat.le_trans ?_ (hq j1 b1 c1)
    unfold layerCross
    rw [sumN_comm]
    refine sumN_le fun j hj => ?_
    by_cases h2 : layerLater h Q b i j
    · have e : layerOne h Q b i j = 1 := ite_eq_left h2
      obtain ⟨_, y, hy, h3, h4⟩ := h2
      have a1 := d1 y hy h3
      rw [e, Nat.one_mul]
      refine sumN_le fun x _ => ?_
      by_cases h5 : P i < P x
      · rw [ite_eq_left h5, ite_eq_left (Or.inl ⟨h5, by omega⟩)]; exact Nat.le_refl _
      · rw [ite_eq_right h5]; exact Nat.zero_le _
    · have e : layerOne h Q b i j = 0 := ite_eq_right h2
      rw [e, Nat.zero_mul]; exact Nat.zero_le _
  · have : (sumN b fun j => layerOne h Q b i j * sumN a fun x => if P i < P x then h x j else 0) = 0 := by
      rw [← sumN_zero b]
      refine sumN_congr fun j hj => ?_
      have : layerOne h Q b i j = 0 := ite_eq_right fun h1 => h0 ⟨j, hj, h1.1⟩
      rw [this, Nat.zero_mul]
    omega
include hh hP hQ
/-- If every edge is crossed at most `q` times, then there are at most `a + (a - 1) q / t + (b - 1) (t + 1) / 2` edges, for every `t ≥ 1`. -/
theorem layer_edges {q : Nat} (t : Nat) (hq : ∀ i j, i < a → j < b → h i j ≠ 0 → layerCross h P Q a b i j ≤ q) :
    2 * t * (sumN a fun i => sumN b fun j => h i j) ≤ 2 * t * a + 2 * q * (a - 1) + t * (t + 1) * (b - 1) := by
  let U : Nat → Nat := fun j => sumN a fun i => layerOne h Q b i j
  let W : Nat → Nat := fun j => sumN a fun i => layerOne h Q b i j * sumN a fun x => if P i < P x then h x j else 0
  -- the number of edges that are not the first ones
  have h1 : (sumN a fun i => sumN b fun j => h i j) ≤ sumN b U + a := by
    have := sumN_le (n := a) fun i _ => layer_count hh hQ i
    rw [sumN_add, sumN_const, sumN_comm a b fun i j => layerOne h Q b i j, Nat.mul_one] at this
    exact this
  -- the crossings of the first edges; the last vertex of the first class does not count
  have h2 : sumN b W ≤ (a - 1) * q := by
    rw [show sumN b W = sumN a fun i => sumN b fun j => layerOne h Q b i j * sumN a fun x => if P i < P x then h x j else 0 from (sumN_comm _ _ _).symm]
    refine layer_drop (fun i hi => layer_row fun j hj => hq i j hi hj) fun h0 => ?_
    obtain ⟨i, hi, _, h3⟩ := layer_least (fun _ => True) (fun i => sumN a P - P i) a ⟨0, h0, trivial⟩
    refine ⟨i, hi, ?_⟩
    have h4 : ∀ x, x < a → P x ≤ sumN a P := fun x hx => by
      have := sumN_split P (x + 1) (a - (x + 1))
      rw [show x + 1 + (a - (x + 1)) = a by omega, show sumN (x + 1) P = sumN x P + P x from rfl] at this
      omega
    refine (sumN_congr fun j _ => ?_).trans (sumN_zero b)
    rw [(sumN_congr fun x hx => ite_eq_right (by have := h3 x hx trivial; have := h4 x hx; have := h4 i hi; omega)).trans (sumN_zero a), Nat.mul_zero]
  -- the pairs at every vertex of the second class
  have h3 : ∀ j, j < b → 2 * t * U j ≤ 2 * W j + t * (t + 1) := by
    intro j _
    have a1 := layer_pairs (f := fun i => layerOne h Q b i j) (fun i => Nat.le_trans (layerOne_le i j) (hh i j)) hP
    have a2 := layer_tangent (U j) t
    have a3 : (sumN a fun i => layerOne h Q b i j * sumN a fun x => if P i < P x then layerOne h Q b x j else 0) ≤ W j :=
      sumN_le fun i _ => Nat.mul_le_mul_left _ (sumN_le fun x _ => by
        by_cases c : P i < P x
        · rw [ite_eq_left c, ite_eq_left c]; exact layerOne_le x j
        · rw [ite_eq_right c]; exact Nat.zero_le _)
    change U j * U j ≤ U j + _ at a1
    omega
  -- at the first vertex of the second class all edges are first edges
  have h4 : (sumN b fun j => 2 * t * U j - 2 * W j) ≤ (b - 1) * (t * (t + 1)) := by
    refine layer_drop (fun j hj => by have := h3 j hj; omega) fun h0 => ?_
    obtain ⟨j, hj, _, h5⟩ := layer_least (fun _ => True) Q b ⟨0, h0, trivial⟩
    refine ⟨j, hj, ?_⟩
    have h6 : U j = 0 := (sumN_congr fun i _ => ite_eq_right fun h7 => by
      obtain ⟨_, y, hy, _, h8⟩ := h7
      have := h5 y hy trivial
      omega).trans (sumN_zero a)
    rw [h6, Nat.mul_zero, Nat.zero_sub]
  have h5 : 2 * t * sumN b U ≤ (sumN b fun j => 2 * t * U j - 2 * W j) + 2 * sumN b W := by
    rw [← sumN_mul, ← sumN_mul, ← sumN_add]
    exact sumN_le fun j _ => by omega
  have h6 := Nat.mul_le_mul_left (2 * t) h1
  have e1 : 2 * t * (sumN b U + a) = 2 * t * sumN b U + 2 * t * a := Nat.mul_add _ _ _
  have e2 : 2 * ((a - 1) * q) = 2 * q * (a - 1) := by grind
  have e3 : (b - 1) * (t * (t + 1)) = t * (t + 1) * (b - 1) := Nat.mul_comm _ _
  omega
end

/-- Two-layer drawings with few crossings on every edge. The first `a` vertices and the last `b` vertices are the two classes, and on the spine the first class comes before the second one.
If every edge is crossed at most `q` times, then there are at most `a + (a - 1) q / t + (b - 1) (t + 1) / 2` edges for every `t ≥ 1`, and also with `a` and `b` exchanged.
For `q = l (l + 1) / 2` and `t = l + 1` this is `(l + 2) (a + b) / 2 - (l + 1)` if `a, b ≥ 1`. -/
theorem two_layer_edges {a b q : Nat} (t : Nat) (D : GraphDrawing (a + b) 1) (h1 : ∀ u v, u.val < a → a ≤ v.val → D.pos u < D.pos v)
    (h2 : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → u.val < a ∧ a ≤ v.val) (h3 : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ q) :
    2 * t * D.edges ≤ 2 * t * a + 2 * q * (a - 1) + t * (t + 1) * (b - 1) ∧ 2 * t * D.edges ≤ 2 * t * b + 2 * q * (b - 1) + t * (t + 1) * (a - 1) := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · have : D.edges = 0 := by
      unfold GraphDrawing.edges sumFin
      rw [show List.finRange (a + b) = [] from List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, h0])]; rfl
    rw [this, Nat.mul_zero]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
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
    rw [e2]
    refine ⟨layer_edges hh hP hQ t e3, ?_⟩
    rw [sumN_comm]
    refine layer_edges (h := fun j i => h i j) (P := Q) (Q := P) (fun j i => hh i j) hQ hP t fun j i hj hi h5 => Nat.le_trans (Nat.le_of_eq ?_) (e3 i j hi hj h5)
    unfold layerCross
    rw [sumN_comm]
    refine sumN_congr fun x _ => sumN_congr fun y _ => ?_
    by_cases k1 : (P i < P x ∧ Q j < Q y) ∨ (P x < P i ∧ Q y < Q j)
    · rw [ite_eq_left k1, ite_eq_left (k1.imp And.symm And.symm)]
    · rw [ite_eq_right k1, ite_eq_right fun k2 => k1 (k2.imp And.symm And.symm)]
end KPageCrossing
