import KPageCrossing.ThreeSum3
/-! Three pages and `n = 3 m + 1`: the number of the sorted drawings in which a given short diagonal can be moved. -/
namespace KPageCrossing

/-- the condition for a code -/
def spotb (n m y : Nat) (k : TCode) : Bool := decide (y ∈ k.Y) && if y + 1 ≤ m then decide (2 * m + y ∈ k.W) else k.X n m (m + y)

theorem sum_pick (c : Nat) (g : Nat → Nat) : ∀ {K i₀ : Nat}, i₀ < K → (∀ i, i < K → i ≠ i₀ → g i = 0) → g i₀ = c → sumN K g = c
  | K + 1, i₀, h, h1, h2 => by
    simp only [sumN]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with h3 | h3
    · subst h3
      rw [h2, sumN_congr (G := fun _ => 0) fun i hi => h1 i (by omega) (by omega), sumN_zero, Nat.zero_add]
    · rw [h1 K (by omega) (by omega), Nat.add_zero]
      exact sum_pick c g h3 (fun i hi => h1 i (by omega)) h2
section
variable {n e : Nat} (hn : 4 ≤ n)
include hn
theorem top_count {y : Nat} (hy : 2 ≤ y ∧ y + 2 ≤ n ∧ (y + e) % 2 = 0) : (Sm (subl (lens n e)) fun S => if top S = y then 1 else 0) = 2 ^ ((y - 2 - e % 2) / 2) := by
  unfold lens
  rw [Sm_top fun x => if x = y then 1 else 0, ite_eq_right (by omega), Nat.zero_add]
  refine sum_pick _ _ (i₀ := (y - 2 - e % 2) / 2) (by omega) (fun i hi h => ?_) ?_
  · rw [ite_eq_right (by omega), Nat.mul_zero]
  · rw [ite_eq_left (by omega), Nat.mul_one]
theorem bot_count {w : Nat} (hw : 2 ≤ w ∧ w + 2 ≤ n ∧ (w + e) % 2 = 0) : (Sm (subl (lens n e)) fun S => if bot n S = w then 1 else 0) = 2 ^ ((n - 2 - w) / 2) := by
  unfold lens
  rw [Sm_bot n fun x => if x = w then 1 else 0, ite_eq_right (by omega), Nat.zero_add]
  refine sum_pick _ _ (i₀ := (n - 2 - w) / 2) (by omega) (fun i hi h => ?_) ?_
  · rw [ite_eq_right (by omega), Nat.mul_zero]
  · rw [ite_eq_left (by omega), Nat.mul_one]
end
theorem length_filter_flatMap {α β : Type} (p : β → Bool) (f : α → List β) (L : List α) : ((L.flatMap f).filter p).length = Sm L fun x => ((f x).filter p).length := by
  rw [List.filter_flatMap, length_flatMap_Sm]
theorem length_filter_map {α β : Type} (p : β → Bool) (g : α → β) (L : List α) : ((L.map g).filter p).length = (L.filter fun x => p (g x)).length := by
  rw [List.filter_map, List.length_map]; rfl
theorem length_filter_Sm {α : Type} (p : α → Bool) (L : List α) : (L.filter p).length = Sm L fun x => if p x then 1 else 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [Sm_cons, ← ih]
    cases h : p x
    · rw [List.filter_cons_of_neg (by simp [h])]; simp
    · rw [List.filter_cons_of_pos h, List.length_cons]; simp; omega
theorem Sm_product {α β : Type} (L : List α) (L' : List β) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (c : Nat) :
    (Sm L fun x => Sm L' fun y => if P x ∧ Q y then c else 0) = (Sm L fun x => if P x then 1 else 0) * ((Sm L' fun y => if Q y then 1 else 0) * c) := by
  rw [← Sm_mul_right]
  refine Sm_congr fun x _ => ?_
  by_cases h : P x
  · rw [ite_eq_left h, Nat.one_mul, ← Sm_mul_right]
    refine Sm_congr fun y _ => ?_
    by_cases h' : Q y
    · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h', Nat.one_mul]
    · rw [ite_eq_right fun h'' => h' h''.2, ite_eq_right h', Nat.zero_mul]
  · rw [ite_eq_right h, Nat.zero_mul, Sm_congr (g := fun _ => 0) fun y _ => ite_eq_right fun h'' => h h''.1, Sm_zero]

theorem exponent_one {n m t y z : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (y1 : 2 ≤ y) (h : y < m) (ht : (t + m + y) % 2 = 0) (hz : z + (y - 1) + (n - (2 * m + y) - 1) = (n - 2 - t % 2) / 2) :
    (y - 2 - (t + m) % 2) / 2 + ((n - 2 - (2 * m + y)) / 2 + z) = m - 2 := by
  rw [show (t + m) % 2 = y % 2 by omega]
  rw [show t % 2 = (m + y) % 2 by omega] at hz
  clear ht
  subst hn
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one y with h2 | h2
  · rw [show (m + y) % 2 = 0 by omega] at hz; rw [h2]; omega
  · rw [show (m + y) % 2 = 1 by omega] at hz; rw [h2]; omega
  · rw [show (m + y) % 2 = 1 by omega] at hz; rw [h2]; omega
  · rw [show (m + y) % 2 = 0 by omega] at hz; rw [h2]; omega
theorem exponent_two {n m t y : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (y1 : 2 ≤ y) (h : m ≤ y) (y2 : y ≤ m + 1) (ht : (t + m + y) % 2 = 0) : (y - 2 - (t + m) % 2) / 2 + (n - 2 - (m + y)) / 2 = m - 2 := by
  rw [show (t + m) % 2 = y % 2 by omega]
  clear ht
  subst hn
  rcases (by omega : y = m ∨ y = m + 1) with rfl | rfl <;> omega
theorem cross_above {n m y y' : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (h : m ≤ y) (y2 : y ≤ m + 1) (h1 : y < y') (h2 : y' + 2 ≤ n) (h3 : (y + y') % 2 = 0) : Cr n m (m + y) y' := by unfold Cr; omega
theorem cross_below {n m y x : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (h : m ≤ y) (y2 : y ≤ m + 1) (h1 : x < m + y) (h2 : 2 ≤ x) (h3 : (m + y + x) % 2 = 0) : Cr n m x y := by unfold Cr; omega
section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) {t y : Nat} (y1 : 2 ≤ y) (y2 : y ≤ m + 1) (ht : (t + m + y) % 2 = 0)
include hm hn y1 y2 ht
omit y2 in
theorem spots_small (h : y + 1 ≤ m) {Y : List Nat} (hY : Y ∈ subl (lens n (t + m))) (hY' : Y ≠ []) {W : List Nat} (hW : W ∈ subl (lens n (t + m))) :
    (if W.all (far m Y) then (((subl ((lens n t).filter fun x => free n m Y x && free n m W x)).map fun S => (⟨Y, W, S⟩ : TCode)).filter (spotb n m y)).length else 0) = if top Y = y ∧ bot n W = 2 * m + y then 2 ^ fr n m t y (2 * m + y) else 0 := by
  have g1 : 2 ≤ m := by omega
  have g2 : 2 * m + 2 ≤ n := by omega
  rcases ends (by omega) hY with ⟨c1, _⟩ | ⟨_, c1, c2, c3, c4, c5⟩
  · exact absurd c1 hY'
  by_cases h1 : top Y = y ∧ bot n W = 2 * m + y
  · rw [ite_eq_left h1]
    rcases ends (by omega) hW with ⟨_, _, d1⟩ | ⟨d0, d1, d2, d3, d4, d5⟩
    · omega
    rw [ite_eq_left ((far_ends g2 (by omega) (by omega) hY hW hY' d0).2 (Or.inl (by omega))), length_filter_map, List.filter_eq_self.2 fun S _ => ?_, length_subl]
    · unfold fr
      rw [List.filter_congr fun x _ => free_ends g1 g2 hY hW (by omega) (by omega), h1.1, h1.2]
    · unfold spotb
      rw [ite_eq_left h, ← h1.1, show 2 * m + top Y = bot n W by omega]
      show (decide (top Y ∈ Y) && decide (bot n W ∈ W)) = true
      rw [decide_eq_true c1, decide_eq_true d2]; rfl
  · rw [ite_eq_right h1]
    by_cases h2 : W.all (far m Y) = true
    · rw [ite_eq_left h2, length_filter_map, List.filter_eq_nil_iff.2 fun S _ h3 => h1 ?_]
      · rfl
      unfold spotb at h3
      rw [ite_eq_left h, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h3
      have h3 : y ∈ Y ∧ 2 * m + y ∈ W := h3
      rcases ends (by omega) hW with ⟨d1, _⟩ | ⟨d0, d1, d2, d3, d4, d5⟩
      · rw [d1] at h3; exact absurd h3.2 List.not_mem_nil
      have a1 := (far_ends g2 (by omega) (by omega) hY hW hY' d0).1 h2
      have a2 := c5 y h3.1
      have a3 := d5 _ h3.2
      have a4 := c4.1; have a5 := c4.2.1
      clear c3 c4 c5 d3 d4 d5 h1 h2 h3 ht hY hW hn
      omega
    · rw [ite_eq_right h2]
theorem spots_large (h : m ≤ y) {Y : List Nat} (hY : Y ∈ subl (lens n (t + m))) {S : List Nat} (hS : S ∈ subl (lens n t)) :
    (if S.all (fun x => free n m Y x && free n m [] x) then (if y ∈ Y ∧ m + y ∈ S then 1 else 0) else 0) = if top Y = y ∧ bot n S = m + y then 1 else 0 := by
  have hY'' := ends (by omega) hY
  have hS'' := ends (by omega) hS
  by_cases h1 : top Y = y ∧ bot n S = m + y
  · rw [ite_eq_left h1]
    rcases hY'' with ⟨_, c1, _⟩ | ⟨_, c1, c2, c3, c4, c5⟩
    · omega
    rcases hS'' with ⟨_, _, d1⟩ | ⟨_, d1, d2, d3, d4, d5⟩
    · omega
    rw [ite_eq_left (List.all_eq_true.2 fun x hx => ?_), ite_eq_left ⟨by rw [← h1.1]; exact c1, by rw [← h1.2]; exact d2⟩]
    rw [Bool.and_eq_true]
    refine ⟨free_iff.2 fun y' hy' hc => ?_, rfl⟩
    have e1 := (c5 y' hy').2.1; have e2 := (d5 x hx).1; have e3 := hc.2.1
    rw [h1.1] at e1; rw [h1.2] at e2
    exact absurd e3 (by clear ht hn; omega)
  · rw [ite_eq_right h1]
    by_cases h2 : S.all (fun x => free n m Y x && free n m [] x) = true
    · rw [ite_eq_left h2]
      refine ite_eq_right fun h3 => h1 ?_
      have free' : ∀ x, x ∈ S → ∀ y', y' ∈ Y → ¬ Cr n m x y' := fun x hx => by
        have := List.all_eq_true.1 h2 x hx
        rw [Bool.and_eq_true] at this
        exact free_iff.1 this.1
      rcases hY'' with ⟨c1, _⟩ | ⟨_, c1, c2, c3, c4, c5⟩
      · rw [c1] at h3; exact absurd h3.1 List.not_mem_nil
      rcases hS'' with ⟨d1, _⟩ | ⟨_, d1, d2, d3, d4, d5⟩
      · rw [d1] at h3; exact absurd h3.2 List.not_mem_nil
      have a1 := (c5 y h3.1).2.1
      have a2 := (d5 _ h3.2).1
      clear c4 c5 d3 d5 h2 hY hS
      constructor
      · refine Classical.byContradiction fun h4 => free' _ h3.2 _ c1 (cross_above hm hn h y2 (by omega) (by omega) (by omega))
      · refine Classical.byContradiction fun h4 => free' _ d2 _ h3.1 (cross_below hm hn h y2 (by omega) (by omega) (by omega))
    · rw [ite_eq_right h2]
theorem spots_count : ((tcodes n m t).filter (spotb n m y)).length = 2 ^ (m - 2) := by
  have g1 : 2 ≤ m := by omega
  have g2 : 2 * m + 2 ≤ n := by omega
  unfold tcodes
  rw [length_filter_flatMap]
  rcases Nat.lt_or_ge y m with h | h
  · rw [Sm_congr (g := fun Y => Sm (subl (lens n (t + m))) fun W => if top Y = y ∧ bot n W = 2 * m + y then 2 ^ fr n m t y (2 * m + y) else 0) fun Y hY => ?_, Sm_product, top_count (by omega) (by omega), bot_count (by omega) (by omega), ← Nat.pow_add, ← Nat.pow_add]
    · congr 1
      have := fr_far g1 g2 t (y := y) (w := 2 * m + y) y1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize fr n m t y (2 * m + y) = z at *
      exact exponent_one hm hn y1 h ht this
    · by_cases h1 : Y = []
      · subst h1
        rw [ite_eq_left rfl, Sm_congr (g := fun _ => 0) fun W _ => ite_eq_right fun h2 => ?_, Sm_zero]
        · rfl
        · have : 0 = y := h2.1
          omega
      · rw [ite_eq_right h1, length_filter_flatMap, Sm_subl_filter]
        exact Sm_congr fun W hW => spots_small hm hn y1 ht h hY h1 hW
  · rw [Sm_congr (g := fun Y => Sm (subl (lens n t)) fun S => if top Y = y ∧ bot n S = m + y then 1 else 0) fun Y hY => ?_, Sm_product, top_count (by omega) (by omega), bot_count (by omega) (by omega), Nat.mul_one, ← Nat.pow_add]
    · congr 1; exact exponent_two hm hn y1 h y2 ht
    · by_cases h1 : Y = []
      · subst h1
        rw [ite_eq_left rfl, Sm_congr (g := fun _ => 0) fun S _ => ite_eq_right fun h2 => ?_, Sm_zero]
        · rfl
        · have : 0 = y := h2.1
          omega
      rw [ite_eq_right h1, ← Sm_congr fun S hS => spots_large hm hn y1 y2 ht h hY hS, length_filter_flatMap]
      by_cases h2 : y ∈ Y
      · -- the set `W` is empty
        have e : (lens n (t + m)).filter (far m Y) = [] := List.filter_eq_nil_iff.2 fun w hw h3 => by
          have a1 := far_iff.1 h3 y h2
          have a2 := ((mem_lens (by omega)).1 hw).2.1
          clear ht hY hw; omega
        rw [e]
        show Sm [[]] _ = _
        rw [Sm_cons, Sm_nil, Nat.add_zero, length_filter_map, length_filter_Sm, Sm_subl_filter]
        refine Sm_congr fun S _ => ?_
        congr 1
        have e2 : spotb n m y ⟨Y, [], S⟩ = decide (m + y ∈ S) := by
          unfold spotb
          rw [ite_eq_right (by omega)]
          show (decide (y ∈ Y) && (decide (m + y ∈ S) || !true)) = _
          rw [decide_eq_true h2]; simp
        rw [e2]
        by_cases h3 : m + y ∈ S
        · rw [decide_eq_true h3]; exact (ite_eq_left (c := y ∈ Y ∧ m + y ∈ S) ⟨h2, h3⟩).symm
        · rw [decide_eq_false h3]; exact (ite_eq_right (c := y ∈ Y ∧ m + y ∈ S) fun h4 => h3 h4.2).symm
      · rw [Sm_congr (g := fun _ => 0) fun W _ => ?_, Sm_zero, Sm_congr (g := fun _ => 0) fun S _ => ?_, Sm_zero]
        · split
          · exact ite_eq_right fun h3 => h2 h3.1
          · rfl
        · rw [length_filter_map, List.filter_eq_nil_iff.2 fun S _ h3 => ?_]
          · rfl
          · unfold spotb at h3
            rw [Bool.and_eq_true, decide_eq_true_iff] at h3
            exact h2 h3.1
end
end KPageCrossing
