import KPageCrossing.IntervalGraph
/-! Crossings and nestings: for every order of the vertices of a graph, there are together at least `e³ / (2 n²) - 6 e² / n` of them. -/
namespace KPageCrossing.Nest
open KPageCrossing.Intervals

/-! ## The function `x y - min x y` -/
/-- number of pairs of different elements, one from each of two nested sets with `x` and `y` elements -/
def hh (x y : Nat) : Nat := x * y - min x y
theorem hh_symm (x y : Nat) : hh x y = hh y x := by unfold hh; rw [Nat.mul_comm, Nat.min_comm]
theorem hh_zero (x : Nat) : hh x 0 = 0 := by simp [hh]
theorem hh_step (z a : Nat) : hh (z + 1) (a + 1) = hh z a + z + a := by
  unfold hh
  have h1 : (z + 1) * (a + 1) = z * a + z + a + 1 := by grind
  have h2 : min z a ≤ z * a := by
    cases z with
    | zero => omega
    | succ z => have := Nat.mul_le_mul_right a (show 1 ≤ z + 1 by omega); omega
  omega
theorem hh_mono (x : Nat) {y z : Nat} (h : y ≤ z) : hh x y ≤ hh x z := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    refine Nat.le_trans ih ?_
    cases x with
    | zero => simp [hh]
    | succ x => 
      rename_i m
      cases m with
      | zero => rw [hh_zero]; exact Nat.zero_le _
      | succ m => rw [hh_step, hh_step]; have : hh x m ≤ hh x (m + 1) := by
                    unfold hh; rw [Nat.mul_add, Nat.mul_one]; 
                    have : min x m ≤ x * m := by
                      cases x with
                      | zero => omega
                      | succ x => have := Nat.mul_le_mul_right m (show 1 ≤ x + 1 by omega); omega
                    omega
                  omega
/-- the effect of exchanging two values -/
theorem hh_swap {x y : Nat} (a : Nat) (h : x ≤ y) : hh y a + hh (x + 1) (a + 1) ≤ hh x a + hh (y + 1) (a + 1) := by
  rw [hh_step, hh_step]; omega
theorem hh_ge (x j : Nat) : x * (j - 2) ≤ hh x j := by
  unfold hh
  rcases Nat.lt_or_ge j 2 with h | h
  · rw [show j - 2 = 0 by omega]; omega
  · obtain ⟨t, rfl⟩ := Nat.le.dest h
    rw [show 2 + t - 2 = t by omega, Nat.mul_add]; omega

/-! ## Sorting -/
/-- a lower bound for the number of crossings and nestings of a graph in which the vertex `v` has `d v` neighbours before it -/
def val (n : Nat) (d : Nat → Nat) : Nat := t2 n fun u v => hh (d u) (d v + u - v)
/-- a change at two consecutive places -/
theorem two_changes {n i : Nat} (hi : i + 1 < n) (G G' : Nat → Nat) (h : ∀ u, u ≠ i → u ≠ i + 1 → G' u = G u) :
    sumN n G' + (G i + G (i + 1)) = sumN n G + (G' i + G' (i + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.le.dest (show i + 2 ≤ n by omega)
  rw [sumN_split G', sumN_split G]
  show sumN i G' + G' i + G' (i + 1) + _ + _ = sumN i G + G i + G (i + 1) + _ + _
  rw [sumN_congr (n := i) (F := G') (G := G) fun u hu => h u (by omega) (by omega), sumN_congr (n := m) (F := fun t => G' (i + 2 + t)) (G := fun t => G (i + 2 + t)) fun t _ => h _ (by omega) (by omega)]
  omega
theorem val_swap {n i : Nat} {d d' : Nat → Nat} (hi : i + 1 < n) (h1 : d' i + 1 = d (i + 1)) (h2 : d' (i + 1) = d i + 1) (h3 : d i + 1 ≤ d (i + 1))
    (hd : ∀ u, u ≠ i → u ≠ i + 1 → d' u = d u) : val n d' ≤ val n d := by
  obtain ⟨m, rfl⟩ := Nat.le.dest (show i + 2 ≤ n by omega)
  unfold val t2
  rw [sumN_split _ (i + 2) m, sumN_split _ (i + 2) m]
  refine Nat.add_le_add ?_ (sumN_le fun t _ => ?_)
  · let R : (Nat → Nat) → Nat → Nat := fun d v => sumN v fun u => hh (d u) (d v + u - v)
    show sumN i (R d') + R d' i + R d' (i + 1) ≤ sumN i (R d) + R d i + R d (i + 1)
    have e1 : sumN i (R d') = sumN i (R d) := sumN_congr fun v hv => sumN_congr fun u hu => by
      rw [hd v (by omega) (by omega), hd u (by omega) (by omega)]
    have e2 : R d' i = sumN i fun u => hh (d u) (d (i + 1) + u - (i + 1)) := sumN_congr fun u hu => by
      rw [hd u (by omega) (by omega), show d' i + u - i = d (i + 1) + u - (i + 1) by omega]
    have e3 : R d' (i + 1) = R d i + hh (d' i) (d i) := by
      show sumN i _ + _ = _
      refine congr (congrArg _ (sumN_congr fun u hu => ?_)) ?_
      · rw [hd u (by omega) (by omega), h2, show d i + 1 + u - (i + 1) = d i + u - i by omega]
      · show hh (d' i) (d' (i + 1) + i - (i + 1)) = _
        rw [h2, show d i + 1 + i - (i + 1) = d i by omega]
    have e4 : R d (i + 1) = (sumN i fun u => hh (d u) (d (i + 1) + u - (i + 1))) + hh (d i) (d' i) := by
      show sumN i _ + _ = _
      refine congrArg _ ?_
      show hh (d i) (d (i + 1) + i - (i + 1)) = _
      rw [show d (i + 1) + i - (i + 1) = d' i by omega]
    rw [e1, e2, e3, e4, hh_symm (d' i)]; omega
  · show (sumN (i + 2 + t) fun u => hh (d' u) (d' (i + 2 + t) + u - (i + 2 + t))) ≤ sumN (i + 2 + t) fun u => hh (d u) (d (i + 2 + t) + u - (i + 2 + t))
    have hv : d' (i + 2 + t) = d (i + 2 + t) := hd _ (by omega) (by omega)
    rw [hv]
    generalize d (i + 2 + t) = c
    have e := two_changes (n := i + 2 + t) (i := i) (by omega) (fun u => hh (d u) (c + u - (i + 2 + t))) (fun u => hh (d' u) (c + u - (i + 2 + t))) fun u h4 h5 => by
      show hh (d' u) _ = hh (d u) _; rw [hd u h4 h5]
    have e' : hh (d' i) (c + i - (i + 2 + t)) + hh (d' (i + 1)) (c + (i + 1) - (i + 2 + t)) ≤ hh (d i) (c + i - (i + 2 + t)) + hh (d (i + 1)) (c + (i + 1) - (i + 2 + t)) := by
      rw [h2, ← h1]
      rcases Nat.lt_or_ge (c + i) (i + 2 + t) with h | h
      · rw [show c + i - (i + 2 + t) = 0 by omega, show c + (i + 1) - (i + 2 + t) = 0 by omega, hh_zero, hh_zero, hh_zero, hh_zero]; exact Nat.le_refl _
      · rw [show c + (i + 1) - (i + 2 + t) = c + i - (i + 2 + t) + 1 by omega]
        exact hh_swap _ (by omega)
    omega
/-- We can sort the numbers `v - d v` without increasing the bound. -/
theorem exists_sorted (n : Nat) : ∀ (N : Nat) (d : Nat → Nat), (sumN n fun i => i * d i) ≤ N → (∀ i, i < n → d i ≤ i) →
    ∃ d' : Nat → Nat, (∀ i, i < n → d' i ≤ i) ∧ (∀ i, i + 1 < n → d' (i + 1) ≤ d' i + 1) ∧ sumN n d' = sumN n d ∧ val n d' ≤ val n d := by
  intro N
  induction N with
  | zero =>
    intro d h1 h2
    refine ⟨d, h2, fun i hi => ?_, rfl, Nat.le_refl _⟩
    have h4 := sumN_mono (fun i => i * d i) (show i + 1 + 1 ≤ n by omega)
    have h3 : (i + 1) * d (i + 1) = 0 := by
      have : sumN (i + 1 + 1) (fun i => i * d i) = sumN (i + 1) (fun i => i * d i) + (i + 1) * d (i + 1) := rfl
      omega
    rcases Nat.mul_eq_zero.1 h3 with h | h <;> omega
  | succ N ih =>
    intro d h1 h2
    by_cases h3 : ∀ i, i + 1 < n → d (i + 1) ≤ d i + 1
    · exact ⟨d, h2, h3, rfl, Nat.le_refl _⟩
    · obtain ⟨i, h4⟩ := Classical.not_forall.1 h3
      obtain ⟨hi, h5⟩ := Classical.not_imp.1 h4
      let d' : Nat → Nat := fun u => if u = i then d (i + 1) - 1 else if u = i + 1 then d i + 1 else d u
      have a1 : d' i = d (i + 1) - 1 := ite_eq_left rfl
      have a2 : d' (i + 1) = d i + 1 := by show (if i + 1 = i then _ else _) = _; rw [ite_eq_right (by omega), ite_eq_left rfl]
      have a3 : ∀ u, u ≠ i → u ≠ i + 1 → d' u = d u := fun u h6 h7 => by show (if u = i then _ else _) = _; rw [ite_eq_right h6, ite_eq_right h7]
      have b1 := two_changes hi d d' a3
      have b2 := two_changes hi (fun u => u * d u) (fun u => u * d' u) fun u h6 h7 => by show u * d' u = u * d u; rw [a3 u h6 h7]
      have b3 : i * d' i + (i + 1) * d' (i + 1) + 1 ≤ i * d i + (i + 1) * d (i + 1) := by
        rw [a1, a2]
        obtain ⟨k, hk⟩ := Nat.le.dest (show d i + 2 ≤ d (i + 1) by omega)
        rw [← hk, show d i + 2 + k - 1 = d i + 1 + k by omega]
        have : i * d i + (i + 1) * (d i + 2 + k) = i * (d i + 1 + k) + (i + 1) * (d i + 1) + 1 + k := by grind
        omega
      have b4 := val_swap hi (d := d) (d' := d') (by omega) a2 (by omega) a3
      obtain ⟨e, c1, c2, c3, c4⟩ := ih d' (by omega) fun u hu => by
        by_cases h6 : u = i
        · rw [h6, a1]; have := h2 (i + 1) hi; omega
        · by_cases h7 : u = i + 1
          · rw [h7, a2]; have := h2 i (by omega); omega
          · rw [a3 u h6 h7]; exact h2 u hu
      exact ⟨e, c1, c2, by omega, Nat.le_trans c4 b4⟩

/-! ## The bound for sorted sequences -/
theorem seq_ordered {n : Nat} (h0 : 0 < n) {d : Nat → Nat} (hd : ∀ i, i < n → d i ≤ i) (hstep : ∀ i, i + 1 < n → d (i + 1) ≤ d i + 1) {m : Nat} (hm : 2 ≤ m) :
    27 * (m * m) * sumN n (fun i => d i - 2) ≤ 2 * val n d + 54 * (m * m * (m + 1)) * n := by
  let r : Int → Nat := fun z => (z % n).toNat
  let x : Int → Int := fun z => ((d (r z) - 2 : Nat) : Int)
  have hn : (0 : Int) < n := by omega
  have rlt : ∀ z, r z < n := fun z => by
    have h1 := Int.emod_nonneg z (show (n : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos z hn
    show (z % n).toNat < n; omega
  have rnat : ∀ i : Nat, i < n → r i = i := fun i hi => by
    show ((i : Int) % n).toNat = i
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hp : ∀ z, x (z + n) = x z := fun z => by
    show ((d ((z + n) % n).toNat - 2 : Nat) : Int) = _
    rw [Int.add_emod_right]
  have hs : ∀ z, x (z + 1) ≤ x z + 1 := fun z => by
    have h1 := Int.emod_nonneg z (show (n : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos z hn
    have h3 : (z + 1) % n = (z % n + 1) % n := by rw [Int.emod_add_emod]
    by_cases h4 : z % n + 1 < n
    · have h5 : r (z + 1) = r z + 1 := by
        show ((z + 1) % n).toNat = (z % n).toNat + 1
        rw [h3, Int.emod_eq_of_lt (by omega) h4]; omega
      have h6 := hstep (r z) (by have := rlt (z + 1); omega)
      show ((d (r (z + 1)) - 2 : Nat) : Int) ≤ ((d (r z) - 2 : Nat) : Int) + 1
      rw [h5]; omega
    · have h5 : r (z + 1) = 0 := by
        show ((z + 1) % n).toNat = 0
        rw [h3, show z % n + 1 = n by omega, Int.emod_self]; rfl
      have h6 := hd 0 h0
      show ((d (r (z + 1)) - 2 : Nat) : Int) ≤ ((d (r z) - 2 : Nat) : Int) + 1
      rw [h5]; omega
  have h1 := seq_bound (S := 6 * m + n) hp hm hs (fun z => Int.natCast_nonneg _) (by omega)
  have h2 : sumZ n (fun i => x i) = (sumN n (fun i => d i - 2) : Int) := by
    rw [← sumZ_cast]
    exact sumZ_congr fun i hi => by show ((d (r i) - 2 : Nat) : Int) = _; rw [rnat i hi]
  have h3 : seqSum n (6 * m + n) x ≤ (sumN n (fun i => sumN (d i) fun j => d (i - (d i - j)) * (j - 2)) : Int) := by
    rw [← sumZ_cast]
    refine sumZ_le fun i hi => ?_
    have a1 := hd i hi
    have a2 : x i = ((d i - 2 : Nat) : Int) := by show ((d (r i) - 2 : Nat) : Int) = _; rw [rnat i hi]
    rw [a2, sumZ_tail _ (show d i ≤ 6 * m + n by omega) fun s h _ => by rw [pp_of_nonpos (by omega), Int.mul_zero], ← sumN_rev, ← sumZ_cast]
    refine sumZ_le fun s hs => ?_
    have a3 : x (i - (s + 1)) = ((d (i - (s + 1)) - 2 : Nat) : Int) := by
      rw [show (i : Int) - (s + 1) = ((i - (s + 1) : Nat) : Int) by omega]
      show ((d (r ((i - (s + 1) : Nat) : Int)) - 2 : Nat) : Int) = _; rw [rnat _ (by omega)]
    have a4 : pp (((d i - 2 : Nat) : Int) - (s + 1)) = ((d i - 1 - s - 2 : Nat) : Int) := by unfold pp; split <;> omega
    rw [a3, a4, show d i - (d i - 1 - s) = s + 1 by omega, ← Int.natCast_mul]
    exact Int.ofNat_le.2 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h5 : sumN n (fun i => sumN (d i) fun j => d (i - (d i - j)) * (j - 2)) ≤ val n d := by
    refine sumN_le fun v hv => ?_
    have a1 := hd v hv
    show _ ≤ sumN v fun u => hh (d u) (d v + u - v)
    have a2 := sumN_split (fun u => hh (d u) (d v + u - v)) (v - d v) (d v)
    rw [show v - d v + d v = v by omega] at a2
    rw [a2]
    refine Nat.le_trans (sumN_le fun j hj => ?_) (Nat.le_add_left _ _)
    show _ ≤ hh (d (v - d v + j)) (d v + (v - d v + j) - v)
    rw [show d v + (v - d v + j) - v = j by omega, show v - (d v - j) = v - d v + j by omega]
    exact hh_ge _ _
  rw [h2] at h1
  have h4 : 27 * ((m : Int) * m) * (sumN n (fun i => d i - 2) : Int) ≤ 2 * (val n d : Int) + 54 * (m * m * (m + 1)) * n := by omega
  exact_mod_cast h4
theorem arithmetic {e E n C : Nat} (hn : 0 < n) (h1 : e ≤ E + 2 * n) (h2 : ∀ m, 2 ≤ m → 27 * (m * m) * E ≤ 2 * C + 54 * (m * m * (m + 1)) * n) : e * e * e ≤ 2 * (n * n) * C + 12 * n * (e * e) := by
  rcases Nat.le_total e (12 * n) with h3 | h3
  · have := Nat.mul_le_mul_right (e * e) h3
    rw [Nat.mul_assoc e e e]; omega
  · have hd := Nat.div_add_mod E (3 * n)
    have hr := Nat.mod_lt E (show 0 < 3 * n by omega)
    generalize E / (3 * n) = m at *
    generalize E % (3 * n) = r at *
    have hm : 2 ≤ m := by
      apply Classical.byContradiction
      intro h
      have : 3 * n * m ≤ 3 * n * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have h4 := Nat.mul_le_mul_left (n * n) (h2 m hm)
    -- the same with integers
    have i1 : (E : Int) = 3 * (m * n) + r := by
      have : ((3 * n * m + r : Nat) : Int) = E := by rw [hd]
      rw [← this]; push_cast; grind
    have i4 : (n : Int) * n * (27 * (m * m) * E) ≤ n * n * (2 * C + 54 * (m * m * (m + 1)) * n) := by exact_mod_cast h4
    obtain ⟨X, hX⟩ : ∃ X : Int, X = E + 2 * n := ⟨_, rfl⟩
    have b1 : 0 ≤ (X - e) * (X * (X - 12 * n) + e * (e - 12 * n) + X * e) :=
      Int.mul_nonneg (by omega) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega)))
    obtain ⟨M, hM⟩ : ∃ M : Int, M = m * n := ⟨_, rfl⟩
    have b0 : 0 ≤ M := by rw [hM]; exact Int.mul_nonneg (by omega) (by omega)
    have b2 : 0 ≤ M * r * (3 * n - r) := Int.mul_nonneg (Int.mul_nonneg b0 (by omega)) (by omega)
    have b3 : 0 ≤ (r : Int) * r * (3 * n - r) := Int.mul_nonneg (square_nonneg _) (by omega)
    have b4 : 0 ≤ n * M * r := Int.mul_nonneg (Int.mul_nonneg (by omega) b0) (by omega)
    have b5 : (0 : Int) ≤ n * r * r := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have b6 : (0 : Int) ≤ n * n * M := Int.mul_nonneg (square_nonneg _) b0
    have b7 : (0 : Int) ≤ n * n * r := Int.mul_nonneg (square_nonneg _) (by omega)
    have b8 : (0 : Int) ≤ n * n * n := Int.mul_nonneg (square_nonneg _) (by omega)
    have key : 2 * ((n : Int) * n) * C + 12 * n * (e * e) - e * e * e = (n * n * (2 * C + 54 * (m * m * (m + 1)) * n) - n * n * (27 * (m * m) * E)) +
        (X - e) * (X * (X - 12 * n) + e * (e - 12 * n) + X * e) + (9 * (M * r * (3 * n - r)) + r * r * (3 * n - r) + 9 * (n * M * r) + 3 * (n * r * r) + 108 * (n * n * M) + 36 * (n * n * r) + 40 * (n * n * n)) := by
      rw [hX, i1, hM]
      clear b0 b1 b2 b3 b4 b5 b6 b7 b8 i4 h4 h2 hd hr h1 h3 i1 hX hM hm
      grind
    have : (e : Int) * e * e ≤ 2 * (n * n) * C + 12 * n * (e * e) := by omega
    exact_mod_cast this

/-! ## Pairs of edges with a given pair of last vertices -/
theorem pairs (f g : Nat → Nat) : ∀ r, t2 r (fun a b => f a * g b + g a * f b) + sumN r (fun a => f a * g a) = sumN r f * sumN r g
  | 0 => rfl
  | r + 1 => by
    have ih := pairs f g r
    have e1 : sumN r (fun a => f a * g r + g a * f r) = sumN r f * g r + sumN r g * f r := by rw [sumN_add, sumN_mul_right, sumN_mul_right]
    rw [t2_succ, e1]
    show _ + (sumN r (fun a => f a * g a) + f r * g r) = (sumN r f + f r) * (sumN r g + g r)
    have : (sumN r f + f r) * (sumN r g + g r) = sumN r f * sumN r g + sumN r f * g r + sumN r g * f r + f r * g r := by grind
    omega
theorem last_two {adj : Nat → Nat → Nat} (h01 : ∀ a b, adj a b ≤ 1) {u v : Nat} (huv : u < v) :
    hh (dg adj u) (dg adj v + u - v) ≤ t2 u fun a b => adj a u * adj b v + adj a v * adj b u := by
  have h1 := pairs (fun a => adj a u) (fun a => adj a v) u
  let M := sumN u fun a => adj a v
  have h2 : dg adj v ≤ M + (v - u) := by
    obtain ⟨t, rfl⟩ := Nat.le.dest (Nat.le_of_lt huv)
    unfold dg
    rw [sumN_split _ u t]
    have := sumN_le (n := t) (F := fun i => adj (u + i) (u + t)) (G := fun _ => 1) fun i _ => h01 _ _
    rw [sumN_const] at this
    show M + _ ≤ _; omega
  have h3 : sumN u (fun a => adj a u * adj a v) ≤ min (dg adj u) M := by
    refine Nat.le_min.2 ⟨sumN_le fun a _ => ?_, sumN_le fun a _ => ?_⟩
    · have := Nat.mul_le_mul_left (adj a u) (h01 a v); omega
    · have := Nat.mul_le_mul_right (adj a v) (h01 a u); omega
  refine Nat.le_trans (hh_mono _ (show dg adj v + u - v ≤ M by omega)) ?_
  have h4 : t2 u (fun a b => adj a u * adj b v + adj a v * adj b u) + sumN u (fun a => adj a u * adj a v) = dg adj u * M := h1
  unfold hh; omega

/-! ## The sums over four vertices in their order -/
theorem quad_sorted (n : Nat) (H : Nat → Nat → Nat → Nat → Nat) :
    quad n (fun a b c d => if a < b ∧ b < c ∧ c < d then H a b c d else 0) = t2 n fun c d => t2 c fun a b => H a b c d := by
  unfold quad
  -- the last vertex first
  have e1 : ∀ G : Nat → Nat → Nat → Nat → Nat, (sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => G a b c d) = sumN n fun d => sumN n fun c => sumN n fun b => sumN n fun a => G a b c d := by
    intro G
    have k1 : ∀ a, (sumN n fun b => sumN n fun c => sumN n fun d => G a b c d) = sumN n fun d => sumN n fun c => sumN n fun b => G a b c d := by
      intro a
      rw [sumN_congr (n := n) (F := fun b => sumN n fun c => sumN n fun d => G a b c d) (G := fun b => sumN n fun d => sumN n fun c => G a b c d) fun b _ => sumN_comm _ _ _, sumN_comm]
      exact sumN_congr fun d _ => sumN_comm _ _ _
    rw [sumN_congr fun a _ => k1 a, sumN_comm]
    refine sumN_congr fun d _ => ?_
    rw [sumN_comm]
    exact sumN_congr fun c _ => sumN_comm _ _ _
  rw [e1]
  refine sumN_congr fun d hd => ?_
  rw [← sumN_lt _ d n (Nat.le_of_lt hd)]
  refine sumN_congr fun c hc => ?_
  by_cases h1 : c < d
  · rw [ite_eq_left h1]
    show _ = sumN c fun b => sumN b fun a => H a b c d
    rw [← sumN_lt _ c n (Nat.le_of_lt hc)]
    refine sumN_congr fun b hb => ?_
    by_cases h2 : b < c
    · rw [ite_eq_left h2, ← sumN_lt _ b n (Nat.le_of_lt hb)]
      refine sumN_congr fun a _ => ?_
      by_cases h3 : a < b
      · rw [ite_eq_left ⟨h3, h2, h1⟩, ite_eq_left h3]
      · rw [ite_eq_right fun h => h3 h.1, ite_eq_right h3]
    · rw [ite_eq_right h2]
      rw [sumN_congr (G := fun _ => 0) fun a _ => ite_eq_right fun h => h2 h.2.1, sumN_zero]
  · rw [ite_eq_right h1]
    rw [sumN_congr (G := fun _ => 0) fun b _ => by rw [sumN_congr (G := fun _ => 0) fun a _ => ite_eq_right fun h => h1 h.2.2, sumN_zero], sumN_zero]
end KPageCrossing.Nest

namespace KPageCrossing
/-- number of nestings: pairs of edges on the same page, one of them between the ends of the other one -/
def GraphDrawing.nestings {n k : Nat} (D : GraphDrawing n k) : Nat :=
  sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
    if (D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d) ∧ D.page a d ≠ none ∧ D.page a d = D.page b c then 1 else 0
open Intervals in
/-- the nestings of a drawing on one page as a sum over all quadruples of vertices -/
theorem nestings_quad {n : Nat} (D : GraphDrawing n 1) (s : Nat → Fin n) (hs : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i)) :
    D.nestings = quad n fun a b c d => if D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d) then
      (if D.page (s a) (s d) ≠ none then 1 else 0) * (if D.page (s b) (s c) ≠ none then 1 else 0) else 0 := by
  unfold GraphDrawing.nestings quad
  simp only [hs]
  refine sumN_congr fun a _ => sumN_congr fun b _ => sumN_congr fun c _ => sumN_congr fun d _ => ?_
  by_cases c1 : D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)
  · rw [ite_eq_left (c := D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)) c1]
    generalize D.page (s a) (s d) = o
    generalize D.page (s b) (s c) = o'
    cases o with
    | none => simp
    | some z =>
      cases o' with
      | none => simp
      | some z' =>
        rw [ite_eq_left ⟨c1, by simp, congrArg some (Fin.ext (by omega))⟩]; simp
  · rw [ite_eq_right fun h' => c1 h'.1, ite_eq_right c1]
open Intervals Nest in
/-- Every drawing on one page with `n` vertices and `e` edges has together at least `e³ / (2 n²) - 6 e² / n` crossings and nestings. -/
theorem one_page_nestings {n : Nat} (D : GraphDrawing n 1) :
    D.edges * D.edges * D.edges ≤ 2 * (n * n) * (D.crossings + D.nestings) + 12 * n * (D.edges * D.edges) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [GraphDrawing.edges, sumFin]
  obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
  let adj : Nat → Nat → Nat := fun i j => if D.page (s i) (s j) ≠ none then 1 else 0
  have h01 : ∀ a b, adj a b ≤ 1 := fun a b => by show (if _ then 1 else 0) ≤ 1; split <;> omega
  have hsy : ∀ a b, adj a b = adj b a := fun a b => by show (if D.page (s a) (s b) ≠ none then 1 else 0) = _; rw [D.page_symm]
  -- the number of edges
  have he : D.edges = sumN n (dg adj) := by
    unfold GraphDrawing.edges
    simp only [h1]
    rw [sumN_comm]
    refine sumN_congr fun b hb => ?_
    unfold dg
    rw [← sumN_lt _ b n (Nat.le_of_lt hb)]
    refine sumN_congr fun a ha => ?_
    by_cases c1 : a < b
    · rw [ite_eq_left c1]
      by_cases c2 : D.page (s a) (s b) ≠ none
      · rw [ite_eq_left ⟨(h2 a b ha hb).2 c1, c2⟩]; exact (ite_eq_left c2).symm
      · rw [ite_eq_right fun h' => c2 h'.2]; exact (ite_eq_right c2).symm
    · rw [ite_eq_right c1, ite_eq_right fun h' => c1 ((h2 a b ha hb).1 h'.1)]
  -- the crossings and nestings
  have hc : D.crossings + D.nestings = t2 n fun c d => t2 c fun a b => adj a c * adj b d + adj a d * adj b c := by
    have e1 : ∀ H : Nat → Nat → Nat → Nat → Nat, (quad n fun a b c d => if D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d) then H a b c d else 0) =
        t2 n fun c d => t2 c fun a b => H a b c d := fun H => by
      rw [← quad_sorted]
      refine sumN_congr fun a ha => sumN_congr fun b hb => sumN_congr fun c hc => sumN_congr fun d hd => ?_
      show (if D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d) then H a b c d else 0) = if a < b ∧ b < c ∧ c < d then H a b c d else 0
      by_cases c1 : a < b ∧ b < c ∧ c < d
      · rw [ite_eq_left c1, ite_eq_left ⟨(h2 a b ha hb).2 c1.1, (h2 b c hb hc).2 c1.2.1, (h2 c d hc hd).2 c1.2.2⟩]
      · rw [ite_eq_right c1, ite_eq_right fun h' => c1 ⟨(h2 a b ha hb).1 h'.1, (h2 b c hb hc).1 h'.2.1, (h2 c d hc hd).1 h'.2.2⟩]
    rw [crossings_quad D s h1, nestings_quad D s h1, e1 fun a b c d => adj a c * adj b d, e1 fun a b c d => adj a d * adj b c]
    simp only [t2_add]
  have h3 : val n (dg adj) ≤ D.crossings + D.nestings := by
    rw [hc]
    exact t2_le fun u v huv _ => last_two h01 huv
  obtain ⟨d, k1, k2, k3, k4⟩ := exists_sorted n _ (dg adj) (Nat.le_refl _) fun i _ => dg_le h01 i
  have h4 : sumN n d ≤ sumN n (fun i => d i - 2) + 2 * n := by
    have := sumN_le (n := n) (F := d) (G := fun i => d i - 2 + 2) fun i _ => by omega
    rw [sumN_add, sumN_const] at this; omega
  rw [he, ← k3]
  refine arithmetic h0 h4 fun m hm => ?_
  have h5 := seq_ordered h0 k1 k2 hm
  omega
end KPageCrossing
