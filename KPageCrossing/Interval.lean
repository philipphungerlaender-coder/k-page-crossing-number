import KPageCrossing.Ladder
import KPageCrossing.SequenceBound
/-! Interval graphs on one page: the crossings are counted at the last of the four vertices, in the order of the left ends of the intervals. -/
namespace KPageCrossing.Intervals

/-! ## Counting with zeros and ones -/
/-- the pairs of ones in the order given by a key -/
theorem pairs_of_ones (K M : Nat → Nat) (i : Nat) (hM : ∀ y, y < i → M y ≤ 1) (hK : ∀ y z, y < i → z < i → K y = K z → y = z) :
    2 * sumN i (fun y => sumN i fun z => if K y < K z then M y * M z else 0) + sumN i M = sumN i M * sumN i M := by
  have h1 : sumN i (fun y => sumN i fun z => (if K y < K z then M y * M z else 0) + (if K z < K y then M z * M y else 0) + (if z = y then M y else 0)) = sumN i fun y => sumN i fun z => M y * M z := by
    refine sumN_congr fun y hy => sumN_congr fun z hz => ?_
    have a1 := hM y hy
    have a2 := hM z hz
    rcases Nat.lt_trichotomy (K y) (K z) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (fun h' => by subst h'; omega)]; omega
    · have := hK y z hy hz h
      subst this
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      rcases bit_cases a1 with h' | h' <;> rw [h']
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (fun h' => by subst h'; omega), Nat.mul_comm (M z)]; omega
  have h2 : sumN i (fun y => sumN i fun z => if z = y then M y else 0) = sumN i M := by
    refine sumN_congr fun y hy => ?_
    obtain ⟨k, rfl⟩ : ∃ k, i = y + (1 + k) := ⟨i - y - 1, by omega⟩
    rw [sumN_split, sumN_split, sumN_congr (n := y) (G := fun _ => 0) fun z hz => ite_eq_right (by omega), sumN_zero,
      sumN_congr (n := k) (G := fun _ => 0) fun z hz => ite_eq_right (by omega), sumN_zero]
    show 0 + (0 + (if y + 0 = y then M y else 0) + 0) = M y
    rw [ite_eq_left (by omega)]; omega
  have h3 : sumN i (fun y => sumN i fun z => if K z < K y then M z * M y else 0) = sumN i fun y => sumN i fun z => if K y < K z then M y * M z else 0 := sumN_comm _ _ _
  have h4 : sumN i (fun y => sumN i fun z => M y * M z) = sumN i M * sumN i M := by
    simp only [sumN_mul, sumN_mul_right]
  simp only [sumN_add] at h1
  rw [h3, h2, h4] at h1
  omega
/-- the triples of ones in the order given by a key -/
theorem triples_of_ones (K M : Nat → Nat) (i : Nat) (hM : ∀ y, y < i → M y ≤ 1) (hK : ∀ y z, y < i → z < i → K y = K z → y = z) :
    6 * sumN i (fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then M u * M y * M z else 0) + 3 * (sumN i M * sumN i M) = sumN i M * sumN i M * sumN i M + 2 * sumN i M := by
  let W : Nat → Nat → Nat → Nat := fun u y z => if K u < K y ∧ K y < K z then M u * M y * M z else 0
  have h1 : sumN i (fun u => sumN i fun y => sumN i fun z => M u * M y * M z + ((if u = y ∧ z = y then M u else 0) + if u = y ∧ z = y then M u else 0)) =
      sumN i fun u => sumN i fun y => sumN i fun z => W u y z + W u z y + W y u z + W y z u + W z u y + W z y u + (if u = y then M u * M z else 0) + (if y = z then M y * M u else 0) + (if u = z then M u * M y else 0) := by
    refine sumN_congr fun u hu => sumN_congr fun y hy => sumN_congr fun z hz => ?_
    have a1 : u = y → M u = M y := congrArg M
    have a2 : y = z → M y = M z := congrArg M
    have a3 : u = z → M u = M z := congrArg M
    have b1 := hK u y hu hy
    have b2 := hK y z hy hz
    have b3 := hK u z hu hz
    have c1 : u = y → K u = K y := congrArg K
    have c2 : y = z → K y = K z := congrArg K
    have c3 : u = z → K u = K z := congrArg K
    simp only [W]
    rcases bit_cases (hM u hu) with d1 | d1 <;> rcases bit_cases (hM y hy) with d2 | d2 <;> rcases bit_cases (hM z hz) with d3 | d3 <;> simp only [d1, d2, d3, Nat.mul_zero, Nat.mul_one, ite_self, Nat.add_zero, Nat.zero_add] at * <;> grind
  -- the sums over the six orders are equal
  have s12 : ∀ F : Nat → Nat → Nat → Nat, sumN i (fun u => sumN i fun y => sumN i fun z => F y u z) = sumN i fun u => sumN i fun y => sumN i fun z => F u y z := fun F => sumN_comm _ _ _
  have s23 : ∀ F : Nat → Nat → Nat → Nat, sumN i (fun u => sumN i fun y => sumN i fun z => F u z y) = sumN i fun u => sumN i fun y => sumN i fun z => F u y z := fun F => sumN_congr fun u _ => sumN_comm _ _ _
  let T : Nat := sumN i fun u => sumN i fun y => sumN i (W u y)
  have e1 : sumN i (fun u => sumN i fun y => sumN i fun z => W u z y) = T := s23 W
  have e2 : sumN i (fun u => sumN i fun y => sumN i fun z => W y u z) = T := s12 W
  have e3 : sumN i (fun u => sumN i fun y => sumN i fun z => W y z u) = T := (s12 fun y u z => W y z u).trans (s23 W)
  have e4 : sumN i (fun u => sumN i fun y => sumN i fun z => W z u y) = T := (s23 fun u z y => W z u y).trans (s12 W)
  have e5 : sumN i (fun u => sumN i fun y => sumN i fun z => W z y u) = T := (s12 fun y u z => W z y u).trans ((s23 fun y z u => W z y u).trans (s12 W))
  -- the sums over two equal vertices
  have single : ∀ (y : Nat) (F : Nat → Nat), y < i → sumN i (fun z => if y = z then F z else 0) = F y := by
    intro y F hy
    obtain ⟨k, rfl⟩ : ∃ k, i = y + (1 + k) := ⟨i - y - 1, by omega⟩
    rw [sumN_split, sumN_split, sumN_congr (n := y) (G := fun _ => 0) fun z hz => ite_eq_right (by omega), sumN_zero,
      sumN_congr (n := k) (G := fun _ => 0) fun z hz => ite_eq_right (by omega), sumN_zero]
    show 0 + (0 + (if y = y + 0 then F (y + 0) else 0) + 0) = F y
    rw [ite_eq_left (by omega)]; show 0 + (0 + F y + 0) = _; omega
  have f0 : sumN i (fun u => sumN i fun y => M u * M y) = sumN i M * sumN i M := by simp only [sumN_mul, sumN_mul_right]
  have f1 : sumN i (fun u => sumN i fun y => sumN i fun z => if u = y then M u * M z else 0) = sumN i M * sumN i M := by
    rw [← f0]
    refine sumN_congr fun u hu => ?_
    rw [sumN_comm]
    exact sumN_congr fun z _ => single u (fun _ => M u * M z) hu
  have f2 : sumN i (fun u => sumN i fun y => sumN i fun z => if y = z then M y * M u else 0) = sumN i M * sumN i M := by
    rw [← f0, sumN_comm]
    exact sumN_congr fun y hy => sumN_congr fun u _ => single y (fun _ => M y * M u) hy
  have f3 : sumN i (fun u => sumN i fun y => sumN i fun z => if u = z then M u * M y else 0) = sumN i M * sumN i M := by
    rw [← f0]
    exact sumN_congr fun u hu => sumN_congr fun y _ => single u (fun _ => M u * M y) hu
  have f4 : sumN i (fun u => sumN i fun y => sumN i fun z => if u = y ∧ z = y then M u else 0) = sumN i M := by
    refine sumN_congr fun u hu => ?_
    rw [sumN_congr (G := fun y => if u = y then M u else 0) fun y hy => ?_]
    · exact single u (fun _ => M u) hu
    · by_cases h : u = y
      · subst h
        rw [ite_eq_left rfl, sumN_congr (G := fun z => if u = z then M u else 0) fun z _ => by by_cases h' : u = z <;> simp [h', eq_comm]]
        exact single u (fun _ => M u) hu
      · rw [ite_eq_right h]
        exact (sumN_congr fun z _ => ite_eq_right fun (h' : u = y ∧ z = y) => h h'.1).trans (sumN_zero i)
  have f5 : sumN i (fun u => sumN i fun y => sumN i fun z => M u * M y * M z) = sumN i M * sumN i M * sumN i M := by simp only [sumN_mul, sumN_mul_right]
  simp only [sumN_add] at h1
  rw [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5] at h1
  change _ = T + T + T + T + T + T + _ + _ + _ at h1
  show 6 * T + _ = _
  omega

/-! ## Sums of small numbers -/
theorem sum_halves : ∀ m : Nat, 4 * sumN m (fun j => j / 2) + 2 * m = m * m + m % 2
  | 0 => rfl
  | m + 1 => by
    have ih := sum_halves m
    show 4 * (sumN m (fun j => j / 2) + m / 2) + 2 * (m + 1) = _
    have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by grind
    omega
theorem sum_shifted_squares : ∀ d : Nat, 3 * sumN d (fun j => j * (j - 1)) + 3 * (d * d) = d * d * d + 2 * d
  | 0 => rfl
  | d + 1 => by
    have ih := sum_shifted_squares d
    show 3 * (sumN d (fun j => j * (j - 1)) + d * (d - 1)) + 3 * ((d + 1) * (d + 1)) = _
    have h1 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by grind
    have h2 : (d + 1) * (d + 1) * (d + 1) = d * d * d + 3 * (d * d) + 3 * d + 1 := by grind
    have h3 : d * (d - 1) + d = d * d := by
      cases d with
      | zero => rfl
      | succ c => rw [Nat.add_sub_cancel]; grind
    omega

/-! ## The crossings with a given last vertex -/
section
variable {n : Nat} {adj : Nat → Nat → Nat} (h01 : ∀ a b, adj a b ≤ 1) (hsy : ∀ a b, adj a b = adj b a) (hint : ∀ h i j, h < i → i < j → j < n → adj h j = 1 → adj h i = 1)
/-- number of neighbours before `i` -/
def dg (adj : Nat → Nat → Nat) (i : Nat) : Nat := sumN i fun h => adj h i
include h01 in
theorem dg_le (i : Nat) : dg adj i ≤ i := by
  have := sumN_le (n := i) (F := fun h => adj h i) (G := fun _ => 1) fun h _ => h01 _ _
  rw [sumN_const, Nat.mul_one] at this
  exact this
include h01 hint in
theorem dg_step {i : Nat} (hi : i + 1 < n) : dg adj (i + 1) ≤ dg adj i + 1 := by
  refine Nat.add_le_add (sumN_le fun h hh => ?_) (h01 _ _)
  rcases bit_cases (h01 h (i + 1)) with h1 | h1
  · rw [h1]; exact Nat.zero_le _
  · rw [h1, hint h i (i + 1) hh (by omega) hi h1]; exact Nat.le_refl _
include h01 hint in
theorem dg_back {i : Nat} (hi : i < n) : ∀ t, t ≤ i → dg adj i ≤ dg adj (i - t) + t
  | 0, _ => Nat.le_refl _
  | t + 1, ht => by
    have h1 := dg_back hi t (by omega)
    have h2 := dg_step h01 hint (i := i - (t + 1)) (by omega)
    rw [show i - (t + 1) + 1 = i - t by omega] at h2
    omega
include hsy hint
/-- two neighbours of `i` before `i` are adjacent -/
theorem neighbours_adj {i u z : Nat} (hi : i < n) (hu : u < i) (hz : z < i) (huz : u ≠ z) (h1 : adj u i = 1) (h2 : adj z i = 1) : adj u z = 1 := by
  rcases Nat.lt_or_ge u z with h | h
  · exact hint u z i h hz hi h1
  · rw [hsy]; exact hint z u i (by omega) hu hi h2
include h01
/-- A vertex `w` that is not adjacent to `i` but is adjacent to `t` or comes after `t` has many common neighbours with `i`. -/
theorem common_neighbours {i w t : Nat} (hi : i < n) (hw : w < i) (ht : t < i) (h0 : adj w i = 0) (h : t ≤ w ∨ adj w t = 1) :
    dg adj i ≤ sumN i (fun y => adj y i * adj w y) + (i - 1 - t) := by
  have h1 : dg adj i ≤ sumN i fun y => adj y i * adj w y + if t < y then 1 else 0 := by
    refine sumN_le fun y hy => ?_
    have a1 := h01 y i
    by_cases h2 : t < y
    · rw [ite_eq_left h2]; omega
    · rcases bit_cases a1 with h3 | h3
      · rw [h3]; exact Nat.zero_le _
      · have h4 : adj w y = 1 := by
          rcases Nat.lt_trichotomy y w with h5 | h5 | h5
          · rw [hsy]; exact hint y w i h5 hw hi h3
          · subst h5; omega
          · rcases h with h | h
            · omega
            · rcases Nat.lt_or_eq_of_le (show y ≤ t by omega) with h6 | h6
              · exact hint w y t h5 h6 (by omega) h
              · subst h6; exact h
        rw [h3, h4]; omega
  rw [sumN_add] at h1
  have h2 : sumN i (fun y => if t < y then 1 else 0) = i - 1 - t := by
    obtain ⟨k, rfl⟩ : ∃ k, i = t + 1 + k := ⟨i - t - 1, by omega⟩
    rw [sumN_split, sumN_congr (n := t + 1) (G := fun _ => 0) fun y hy => ite_eq_right (by omega), sumN_zero, sumN_congr (n := k) (G := fun _ => 1) fun y _ => ite_eq_left (by omega), sumN_const]
    omega
  omega
/-- the number of vertices that are not adjacent to `i` and have more than `j` common neighbours with `i` -/
theorem many_common {i j : Nat} (hi : i < n) (hj : j < dg adj i) :
    dg adj (i - (dg adj i - j)) ≤ sumN i (fun w => (1 - adj w i) * if j < sumN i (fun y => adj y i * adj w y) then 1 else 0) + j := by
  have hd := dg_le h01 i
  obtain ⟨t, ht⟩ : ∃ t, t = i - (dg adj i - j) := ⟨_, rfl⟩
  rw [← ht]
  have h1 : sumN i (fun w => (if w < t then adj w t else 0) + if t ≤ w then 1 else 0) ≤ sumN i fun w => (1 - adj w i) * (if j < sumN i (fun y => adj y i * adj w y) then 1 else 0) + adj w i := by
    refine sumN_le fun w hw => ?_
    have a1 := h01 w t
    rcases bit_cases (h01 w i) with h2 | h2
    · rw [h2]
      by_cases h3 : t ≤ w ∨ adj w t = 1
      · have := common_neighbours h01 hsy hint hi hw (show t < i by omega) h2 h3
        rw [ite_eq_left (c := j < _) (by omega)]
        split <;> split <;> omega
      · have h4 : ¬ t ≤ w := fun h => h3 (Or.inl h)
        have h5 : adj w t ≠ 1 := fun h => h3 (Or.inr h)
        rw [ite_eq_left (by omega), ite_eq_right h4]; omega
    · rw [h2]; split <;> split <;> omega
  rw [sumN_add, sumN_add, sumN_lt (fun w => adj w t) t i (by omega)] at h1
  have h2 : sumN i (fun w => if t ≤ w then 1 else 0) = i - t := by
    obtain ⟨k, hk⟩ : ∃ k, i = t + k := ⟨i - t, by omega⟩
    rw [hk, sumN_split, sumN_congr (n := t) (G := fun _ => 0) fun y hy => ite_eq_right (by omega), sumN_zero, sumN_congr (n := k) (G := fun _ => 1) fun y _ => ite_eq_left (by omega), sumN_const]
    omega
  change dg adj t + _ ≤ _ + dg adj i at h1
  omega
omit hint in
/-- The number of crossings with the last vertex `i`, where the neighbours of `i` before `i` are pairwise adjacent: the key `K` gives the order of the other vertices on the circle, starting from `i`.
For the number `N j` of vertices that are not adjacent to `i` and have more than `j` common neighbours with `i`, there are at least `d (d - 1) (d - 2) / 6 + ∑ j, ⌊j / 2⌋ N j` crossings. -/
theorem last_vertex_floor {i : Nat} (hcl : ∀ u z, u < i → z < i → u ≠ z → adj u i = 1 → adj z i = 1 → adj u z = 1) (N : Nat → Nat)
    (hN : ∀ j, j < dg adj i → N j ≤ sumN i fun w => (1 - adj w i) * if j < sumN i (fun y => adj y i * adj w y) then 1 else 0) (K : Nat → Nat) (hK : ∀ y z, y < i → z < i → K y = K z → y = z) :
    dg adj i * dg adj i * dg adj i + 2 * dg adj i + 6 * sumN (dg adj i) (fun j => j / 2 * N j) ≤
      6 * (sumN i fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then adj y i * adj u z else 0) + 3 * (dg adj i * dg adj i) := by
  let Q : Nat → Nat := fun y => adj y i
  let M : Nat → Nat → Nat := fun w y => adj y i * adj w y
  let E : Nat → Nat := fun w => sumN i fun y => sumN i fun z => (if K w < K y ∧ K y < K z then M w y * M w z else 0) + if K y < K z ∧ K z < K w then M w y * M w z else 0
  have hM : ∀ w y, M w y ≤ 1 := fun w y => by
    show adj y i * adj w y ≤ 1
    have := Nat.mul_le_mul (h01 y i) (h01 w y)
    omega
  -- triples of neighbours of `i`, and a vertex that is not a neighbour together with two common neighbours
  have h1 : sumN i (fun u => sumN i fun y => sumN i fun z => (if K u < K y ∧ K y < K z then Q u * Q y * Q z else 0) + ((1 - Q u) * (if K u < K y ∧ K y < K z then M u y * M u z else 0) + (1 - Q z) * if K u < K y ∧ K y < K z then M z u * M z y else 0)) ≤
      sumN i fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then adj y i * adj u z else 0 := by
    refine sumN_le fun u hu => sumN_le fun y hy => sumN_le fun z hz => ?_
    by_cases ho : K u < K y ∧ K y < K z
    · simp only [ite_eq_left ho]
      have huz : u ≠ z := fun h => by subst h; omega
      have a1 : adj u i = 1 → adj z i = 1 → adj u z = 1 := hcl u z hu hz huz
      have a2 := hsy z u
      show adj u i * adj y i * adj z i + ((1 - adj u i) * (adj y i * adj u y * (adj z i * adj u z)) + (1 - adj z i) * (adj u i * adj z u * (adj y i * adj z y))) ≤ adj y i * adj u z
      rw [a2]
      rcases bit_cases (h01 u i) with b1 | b1 <;> rcases bit_cases (h01 y i) with b2 | b2 <;> rcases bit_cases (h01 z i) with b3 | b3 <;> rcases bit_cases (h01 u z) with b4 | b4 <;>
        rcases bit_cases (h01 u y) with b5 | b5 <;> rcases bit_cases (h01 z y) with b6 | b6 <;> simp [b1, b2, b3, b4, b5, b6] at a1 ⊢
    · simp only [ite_eq_right ho, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
  have h2 : sumN i (fun u => sumN i fun y => sumN i fun z => (1 - Q u) * (if K u < K y ∧ K y < K z then M u y * M u z else 0) + (1 - Q z) * if K u < K y ∧ K y < K z then M z u * M z y else 0) = sumN i fun w => (1 - Q w) * E w := by
    simp only [sumN_add]
    have e1 : sumN i (fun u => sumN i fun y => sumN i fun z => (1 - Q z) * if K u < K y ∧ K y < K z then M z u * M z y else 0) =
        sumN i fun w => (1 - Q w) * sumN i fun y => sumN i fun z => if K y < K z ∧ K z < K w then M w y * M w z else 0 := by
      rw [sumN_congr fun u _ => sumN_comm i i _, sumN_comm]
      refine sumN_congr fun w _ => ?_
      rw [← sumN_mul]
      exact sumN_congr fun y _ => sumN_mul _ _ _
    rw [e1, ← sumN_add]
    refine sumN_congr fun w _ => ?_
    simp only [E, sumN_add, sumN_mul, Nat.mul_add]
  simp only [sumN_add] at h1
  simp only [sumN_add] at h2
  -- the pairs of common neighbours on the same side
  have h3 : ∀ w, w < i → Q w = 0 → sumN i (M w) * sumN i (M w) ≤ 4 * E w + 2 * sumN i (M w) := by
    intro w hw hQ
    let M1 : Nat → Nat := fun y => if K w < K y then M w y else 0
    let M2 : Nat → Nat := fun y => if K y < K w then M w y else 0
    have b1 := pairs_of_ones K M1 i (fun y _ => by have := hM w y; show (if _ then _ else 0) ≤ 1; split <;> omega) hK
    have b2 := pairs_of_ones K M2 i (fun y _ => by have := hM w y; show (if _ then _ else 0) ≤ 1; split <;> omega) hK
    have b3 : E w = sumN i (fun y => sumN i fun z => if K y < K z then M1 y * M1 z else 0) + sumN i fun y => sumN i fun z => if K y < K z then M2 y * M2 z else 0 := by
      show sumN i (fun y => sumN i fun z => _) = _
      simp only [sumN_add]
      congr 1
      · refine sumN_congr fun y _ => sumN_congr fun z _ => ?_
        show _ = if K y < K z then (if K w < K y then M w y else 0) * (if K w < K z then M w z else 0) else 0
        by_cases c1 : K y < K z
        · by_cases c2 : K w < K y
          · rw [ite_eq_left ⟨c2, c1⟩, ite_eq_left c1, ite_eq_left c2, ite_eq_left (by omega)]
          · rw [ite_eq_right fun h => c2 h.1, ite_eq_left c1, ite_eq_right c2, Nat.zero_mul]
        · rw [ite_eq_right fun h => c1 h.2, ite_eq_right c1]
      · refine sumN_congr fun y _ => sumN_congr fun z _ => ?_
        show _ = if K y < K z then (if K y < K w then M w y else 0) * (if K z < K w then M w z else 0) else 0
        by_cases c1 : K y < K z
        · by_cases c2 : K z < K w
          · rw [ite_eq_left ⟨c1, c2⟩, ite_eq_left c1, ite_eq_left c2, ite_eq_left (by omega)]
          · rw [ite_eq_right fun h => c2 h.2, ite_eq_left c1, ite_eq_right c2, Nat.mul_zero]
        · rw [ite_eq_right fun h => c1 h.1, ite_eq_right c1]
    have b4 : sumN i (M w) = sumN i M1 + sumN i M2 := by
      rw [← sumN_add]
      refine sumN_congr fun y hy => ?_
      show M w y = (if K w < K y then M w y else 0) + if K y < K w then M w y else 0
      rcases Nat.lt_trichotomy (K w) (K y) with c | c | c
      · rw [ite_eq_left c, ite_eq_right (by omega)]; rfl
      · have := hK w y hw hy c
        subst this
        have : M w w = 0 := by show adj w i * _ = 0; rw [show adj w i = 0 from hQ, Nat.zero_mul]
        rw [this, ite_self]
      · rw [ite_eq_right (by omega), ite_eq_left c]; omega
    rw [b3, b4]
    generalize sumN i M1 = p at *
    generalize sumN i M2 = q at *
    have b5 : 2 * (p * q) ≤ p * p + q * q := by
      rcases Nat.le_total p q with h | h
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; grind
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; grind
    have b6 : (p + q) * (p + q) = p * p + q * q + 2 * (p * q) := by grind
    omega
  let d : Nat := dg adj i
  have h4 : ∀ w, w < i → sumN d (fun j => j / 2 * ((1 - Q w) * if j < sumN i (M w) then 1 else 0)) ≤ (1 - Q w) * E w := by
    intro w hw
    rcases bit_cases (h01 w i) with c | c
    · have c1 := h3 w hw c
      have c2 := sum_halves (sumN i (M w))
      have c3 : sumN d (fun j => j / 2 * ((1 - Q w) * if j < sumN i (M w) then 1 else 0)) ≤ sumN (sumN i (M w)) fun j => j / 2 := by
        rw [← sumN_lt (fun j => j / 2) (sumN i (M w)) (sumN i (M w) + d) (by omega)]
        refine Nat.le_trans (sumN_le fun j _ => ?_) (sumN_mono _ (show d ≤ sumN i (M w) + d by omega))
        show j / 2 * ((1 - adj w i) * _) ≤ _
        rw [c]; split <;> omega
      have : 1 - Q w = 1 := by show 1 - adj w i = 1; omega
      rw [this, Nat.one_mul]
      rw [this] at c3
      omega
    · have : 1 - Q w = 0 := by show 1 - adj w i = 0; omega
      rw [this, Nat.zero_mul]
      exact Nat.le_of_eq ((sumN_congr fun j _ => by rw [Nat.zero_mul, Nat.mul_zero]).trans (sumN_zero d))
  have h5 := sumN_le h4
  rw [sumN_comm] at h5
  -- the number of vertices with many common neighbours
  have h6 : sumN d (fun j => j / 2 * N j) ≤ sumN d fun j => sumN i fun w => j / 2 * ((1 - Q w) * if j < sumN i (M w) then 1 else 0) :=
    sumN_le fun j hj => by rw [sumN_mul]; exact Nat.mul_le_mul_left _ (hN j hj)
  -- the triples
  have h7 := triples_of_ones K Q i (fun y _ => h01 y i) hK
  change 6 * _ + 3 * (d * d) = d * d * d + 2 * d at h7
  show d * d * d + 2 * d + 6 * sumN d (fun j => j / 2 * N j) ≤ 6 * _ + 3 * (d * d)
  omega
omit hint in
/-- a weaker bound without rounding -/
theorem last_vertex_count {i : Nat} (hcl : ∀ u z, u < i → z < i → u ≠ z → adj u i = 1 → adj z i = 1 → adj u z = 1) (N : Nat → Nat)
    (hN : ∀ j, j < dg adj i → N j ≤ sumN i (fun w => (1 - adj w i) * if j < sumN i (fun y => adj y i * adj w y) then 1 else 0) + j) (K : Nat → Nat) (hK : ∀ y z, y < i → z < i → K y = K z → y = z) :
    sumN (dg adj i) (fun j => N j * (j - 1)) ≤ 2 * sumN i fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then adj y i * adj u z else 0 := by
  let m : Nat → Nat := fun j => sumN i fun w => (1 - adj w i) * if j < sumN i (fun y => adj y i * adj w y) then 1 else 0
  have h1 := last_vertex_floor h01 hsy hcl m (fun _ _ => Nat.le_refl _) K hK
  have h2 : sumN (dg adj i) (fun j => N j * (j - 1)) ≤ sumN (dg adj i) fun j => 2 * (j / 2 * m j) + j * (j - 1) := by
    refine sumN_le fun j hj => ?_
    have c1 := Nat.mul_le_mul_right (j - 1) (hN j hj)
    have c2 := Nat.mul_le_mul_right (m j) (show j - 1 ≤ 2 * (j / 2) by omega)
    change N j * (j - 1) ≤ (m j + j) * (j - 1) at c1
    rw [Nat.add_mul] at c1
    rw [Nat.mul_assoc, Nat.mul_comm (j - 1) (m j)] at c2
    omega
  rw [sumN_add, sumN_mul] at h2
  have h3 := sum_shifted_squares (dg adj i)
  omega
/-- the same for the order of the left ends of the intervals -/
theorem last_vertex {i : Nat} (hi : i < n) (K : Nat → Nat) (hK : ∀ y z, y < i → z < i → K y = K z → y = z) :
    sumN (dg adj i) (fun j => dg adj (i - (dg adj i - j)) * (j - 2)) ≤ 2 * sumN i fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then adj y i * adj u z else 0 :=
  Nat.le_trans (sumN_le fun _ _ => Nat.mul_le_mul_left _ (by omega)) (last_vertex_count h01 hsy (fun _ _ hu hz huz => neighbours_adj hsy hint hi hu hz huz) _ (fun _ hj => many_common h01 hsy hint hi hj) K hK)
end
end KPageCrossing.Intervals
