import KPageCrossing.ThreeSum
/-! Three pages: the number of the sorted drawings with the least possible number of crossings, second part. -/
namespace KPageCrossing

theorem sum_one : ∀ (M k : Nat), M ≤ k → (sumN k fun j => if j + 1 ≤ M then 2 ^ (M - 1 - j) else 0) + 1 = 2 ^ M
  | 0, k, _ => by rw [sumN_congr (G := fun _ => 0) fun j _ => ite_eq_right (by omega), sumN_zero]
  | M + 1, k, h => by
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have ih := sum_one M l (by omega)
    rw [sumN_first, ite_eq_left (by omega), sumN_congr (G := fun j => if j + 1 ≤ M then 2 ^ (M - 1 - j) else 0) fun j _ => ?_, Nat.pow_succ]
    · rw [show M + 1 - 1 - 0 = M by omega]; omega
    · by_cases h1 : j + 1 ≤ M
      · rw [ite_eq_left h1, ite_eq_left (by omega), show M + 1 - 1 - (j + 1) = M - 1 - j by omega]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
theorem sum_two : ∀ (M k l : Nat), M ≤ k + 1 → M ≤ l + 1 → (sumN k fun i => sumN l fun j => if i + j + 2 ≤ M then 2 ^ (M - 2 - i - j) else 0) + M + 1 = 2 ^ M
  | 0, k, l, _, _ => by rw [sumN_congr (G := fun _ => 0) fun i _ => (sumN_congr fun j _ => ite_eq_right (by omega)).trans (sumN_zero l), sumN_zero]
  | M + 1, k, l, h, h' => by
    rcases Nat.eq_zero_or_pos k with rfl | h2
    · rw [show M = 0 by omega]; rfl
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have ih := sum_two M k' l (by omega) (by omega)
    have e := sum_one M l (by omega)
    rw [sumN_first, sumN_congr (n := l) (G := fun j => if j + 1 ≤ M then 2 ^ (M - 1 - j) else 0) fun j _ => ?_, sumN_congr (n := k') (G := fun i => sumN l fun j => if i + j + 2 ≤ M then 2 ^ (M - 2 - i - j) else 0) fun i _ => sumN_congr fun j _ => ?_, Nat.pow_succ]
    · omega
    · by_cases h1 : i + j + 2 ≤ M
      · rw [ite_eq_left h1, ite_eq_left (by omega), show M + 1 - 2 - (i + 1) - j = M - 2 - i - j by omega]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    · by_cases h1 : j + 1 ≤ M
      · rw [ite_eq_left h1, ite_eq_left (by omega), show M + 1 - 2 - 0 - j = M - 1 - j by omega]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
section
variable {n δ : Nat} (h1 : 3 ≤ δ) (h3 : n = 3 * δ + 1 ∨ n + 1 = 3 * δ)
include h1 h3
/-- the number of diagonals of small length that are not crossed by a set of diagonals of small length -/
theorem count_small (t : Nat) {Y : List Nat} (hY : Y ∈ subl (lensA δ (t + δ))) : ((lensA δ t).filter (free n δ Y)).length = min (low δ t) ((δ - top Y - t % 2) / 2) := by
  obtain ⟨b1, b2⟩ := sub_small h1 h3 hY
  have := count_seg 0 (δ - top Y) (free n δ Y) (low δ t) (2 + t % 2) fun x hx => by
    have hx := (mem_lensA (n := n) h1 (by omega) (by omega) (e := t)).1 hx
    rcases ends (by omega) b1 with ⟨c1, c2, _⟩ | ⟨_, c1, _, c2, _, c3⟩
    · rw [c2, c1]; exact ⟨fun _ => by omega, fun _ => rfl⟩
    · rw [free_iff]
      constructor
      · intro h; have := h _ c1; unfold Cr at this; omega
      · intro h y hy hc; have := c3 y hy; unfold Cr at hc; omega
  unfold lensA; rw [this]; omega
/-- the same for large lengths -/
theorem count_large (t : Nat) {Y : List Nat} (hY : Y ∈ subl (lensC n δ (t + δ))) : ((lensC n δ t).filter (free n δ Y)).length = min (low δ (n + t)) ((δ + bot n Y - n - (n + t) % 2) / 2) := by
  obtain ⟨b1, b2⟩ := sub_large h1 h3 hY
  have a := (low_mid (n := n) h1 (by omega) (by omega) t).2.2.2
  have := count_seg (2 * n - δ - bot n Y) n (free n δ Y) (low δ (n + t)) (2 + t % 2 + 2 * low δ t + 2 * mid n δ t) fun x hx => by
    have hx := (mem_lensC h1 (by omega) (by omega) (e := t)).1 hx
    clear a
    rcases ends (by omega) b1 with ⟨c1, _, c2⟩ | ⟨_, _, c1, _, c2, c3⟩
    · rw [c2, c1]; exact ⟨fun _ => by omega, fun _ => rfl⟩
    · rw [free_iff]
      constructor
      · intro h; have := h _ c1; unfold Cr at this; omega
      · intro h y hy hc; have := c3 y hy; unfold Cr at hc; omega
  have b3 : bot n Y ≤ n := by rcases ends (by omega) b1 with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ <;> omega
  obtain ⟨g, hg⟩ : ∃ g, δ + bot n Y = n + g := ⟨δ + bot n Y - n, by omega⟩
  unfold lensC; rw [this]
  clear this h3 h1 hY b1 b2
  rw [show (n + 2 - (2 + t % 2 + 2 * low δ t + 2 * mid n δ t)) / 2 = low δ (n + t) + 1 by omega, show 2 * n - δ - bot n Y + 1 - (2 + t % 2 + 2 * low δ t + 2 * mid n δ t) = 2 * low δ (n + t) + (n + t) % 2 + 1 - g by omega, show δ + bot n Y - n = g by omega]
  have a5 : g ≤ 2 * low δ (n + t) + (n + t) % 2 + 1 := by omega
  have a6 := Nat.mod_lt (n + t) (show 0 < 2 by decide)
  clear a b3 hg
  generalize low δ (n + t) = b at *
  generalize (n + t) % 2 = f at *
  omega
/-- the pairs of sets in the outer parts -/
theorem pairs_count (t : Nat) : (Sm (subl (lensA δ (t + δ) ++ lensC n δ (t + δ))) fun Y => 2 ^ ((lensA δ t ++ lensC n δ t).filter (free n δ Y)).length) = 2 ^ (δ - 3) * ((low δ (t + δ) + 2) * (low δ (n + (t + δ)) + 2)) := by
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := low_mid' h1 h3 t
  have a := low_mid (n := n) h1 (by omega) (by omega) t
  rw [Sm_subl_append, Sm_congr fun Y₁ a1 => Sm_congr fun Y₂ a2 => show 2 ^ ((lensA δ t ++ lensC n δ t).filter (free n δ (Y₁ ++ Y₂))).length = 2 ^ min (low δ t) ((δ - top Y₁ - t % 2) / 2) * 2 ^ min (low δ (n + t)) ((δ + bot n Y₂ - n - (n + t) % 2) / 2) by
    have b1 := sub_small h1 h3 a1
    have b2 := sub_large h1 h3 a2
    rw [List.filter_append, List.length_append, Nat.pow_add, ← count_small h1 h3 t a1, ← count_large h1 h3 t a2]
    congr 3
    · refine List.filter_congr fun x hx => ?_
      have hx := (mem_lensA (n := n) h1 (by omega) (by omega) (e := t)).1 hx
      rw [free_append, (free_iff (Y := Y₂)).2 fun y hy hc => ?_, Bool.and_true]
      have hy := (mem_lensC h1 (by omega) (by omega) (e := t + δ)).1 ((mem_subl.1 a2).subset hy)
      unfold Cr at hc; omega
    · refine List.filter_congr fun x hx => ?_
      have hx := (mem_lensC h1 (by omega) (by omega) (e := t)).1 hx
      rw [free_append, (free_iff (Y := Y₁)).2 fun y hy hc => ?_, Bool.true_and]
      have hy := (mem_lensA (n := n) h1 (by omega) (by omega) (e := t + δ)).1 ((mem_subl.1 a1).subset hy)
      unfold Cr at hc; omega, Sm_ends h1 h3 _ fun y w => 2 ^ min (low δ t) ((δ - y - t % 2) / 2) * 2 ^ min (low δ (n + t)) ((δ + w - n - (n + t) % 2) / 2)]
  -- the exponents
  have p0 : min (low δ t) ((δ - 0 - t % 2) / 2) = low δ (t + δ) := by unfold low at F4 ⊢; omega
  have q0 : min (low δ (n + t)) ((δ + n - n - (n + t) % 2) / 2) = low δ (n + (t + δ)) := by rw [← F5]; unfold low; omega
  have p1 : ∀ i, i < low δ (t + δ) → min (low δ t) ((δ - (2 + (t + δ) % 2 + 2 * i) - t % 2) / 2) + i + 1 = low δ (t + δ) := fun i hi => by rw [← F4]; unfold low at hi ⊢; omega
  have q1 : ∀ j, j < low δ (n + (t + δ)) → min (low δ (n + t)) ((δ + (n - (2 + (n + (t + δ)) % 2 + 2 * j)) - n - (n + t) % 2) / 2) + j + 1 = low δ (n + (t + δ)) := fun j hj => by
    have e : δ + (n - (2 + (n + (t + δ)) % 2 + 2 * j)) - n = δ - (2 + (n + (t + δ)) % 2 + 2 * j) := by clear a F1 F2 F3 F4 F5 F6 F7 p0 q0 p1; unfold low at hj; omega
    rw [e, ← F5]; clear a F1 F2 F3 F4 F5 F6 F7 p0 q0 p1 e; unfold low at hj ⊢; omega
  have F8 : 1 ≤ low δ (t + δ) ∧ 1 ≤ low δ (n + (t + δ)) := by unfold low; omega
  simp only [p0, q0]
  clear a F2 F3 F4 F5 F6 F7 p0 q0
  generalize low δ (t + δ) = a at *
  generalize low δ (n + (t + δ)) = b at *
  have e1 : 2 ^ a * 2 ^ b = 2 ^ (δ - 3) * 4 := by rw [← Nat.pow_add, show a + b = δ - 3 + 2 by omega, Nat.pow_add]
  have e2 : ∀ j, j < b → 2 ^ j * (2 ^ a * 2 ^ min (low δ (n + t)) ((δ + (n - (2 + (n + (t + δ)) % 2 + 2 * j)) - n - (n + t) % 2) / 2)) = 2 ^ (δ - 3) * 2 := fun j hj => by
    have := q1 j hj
    rw [← Nat.pow_add, ← Nat.pow_add, show ∀ x, x + j + 1 = b → j + (a + x) = δ - 3 + 1 from fun x _ => by omega, Nat.pow_add]
    exact this
  have e3 : ∀ i, i < a → 2 ^ i * (2 ^ min (low δ t) ((δ - (2 + (t + δ) % 2 + 2 * i) - t % 2) / 2) * 2 ^ b) = 2 ^ (δ - 3) * 2 := fun i hi => by
    have := p1 i hi
    rw [← Nat.pow_add, ← Nat.pow_add, show ∀ x, x + i + 1 = a → i + (x + b) = δ - 3 + 1 from fun x _ => by omega, Nat.pow_add]
    exact this
  have e4 : ∀ i j, i < a → j < b → 2 ^ i * (2 ^ j * (2 ^ min (low δ t) ((δ - (2 + (t + δ) % 2 + 2 * i) - t % 2) / 2) * 2 ^ min (low δ (n + t)) ((δ + (n - (2 + (n + (t + δ)) % 2 + 2 * j)) - n - (n + t) % 2) / 2))) = 2 ^ (δ - 3) * 1 := fun i j hi hj => by
    have a1 := p1 i hi
    have a2 := q1 j hj
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, show ∀ x y, x + i + 1 = a → y + j + 1 = b → i + (j + (x + y)) = δ - 3 from fun x y _ _ => by omega, Nat.mul_one]
    · exact a1
    · exact a2
  rw [e1, sumN_congr e2, sumN_congr (n := a) (G := fun _ => 2 ^ (δ - 3) * 2 + b * (2 ^ (δ - 3) * 1)) fun i hi => by rw [e3 i hi, sumN_congr fun j hj => e4 i j hi hj, sumN_const], sumN_const, sumN_const]
  generalize 2 ^ (δ - 3) = c
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one]
  omega
/-- the codes with two sets that are not empty -/
theorem far_sum (t : Nat) : (Sm (subl (lens n (t + δ))) fun Y => Sm (subl (lens n (t + δ))) fun W => gfar n δ t (top Y) (bot n W)) + 2 ^ (δ - 2) * (mid n δ t + 1 - (t + δ) % 2 - (n + (t + δ)) % 2 + 1) =
    2 ^ (δ - 2) * 2 ^ (mid n δ t + 1 - (t + δ) % 2 - (n + (t + δ)) % 2) := by
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := low_mid' h1 h3 t
  have e1 : ∀ y, (Sm (subl (lens n (t + δ))) fun W => gfar n δ t y (bot n W)) = sumN ((n - 2 - (t + δ) % 2) / 2) fun j => 2 ^ j * gfar n δ t y (n - (2 + (n + (t + δ)) % 2 + 2 * j)) := fun y => by
    unfold lens
    rw [Sm_bot n (gfar n δ t y), gfar_n, Nat.zero_add]
    exact sumN_congr fun j hj => by congr 2; clear F1 F2 F3 F4 F5 F6 F7; omega
  rw [Sm_congr fun Y _ => e1 (top Y)]
  unfold lens
  rw [Sm_top fun y => sumN ((n - 2 - (t + δ) % 2) / 2) fun j => 2 ^ j * gfar n δ t y (n - (2 + (n + (t + δ)) % 2 + 2 * j)), sumN_congr (G := fun _ => 0) fun j _ => by rw [gfar_zero, Nat.mul_zero], sumN_zero, Nat.zero_add,
    sumN_congr (n := (n - 2 - (t + δ) % 2) / 2) (G := fun i => 2 ^ (δ - 2) * sumN ((n - 2 - (t + δ) % 2) / 2) fun j => if i + j + 2 ≤ mid n δ t + 1 - (t + δ) % 2 - (n + (t + δ)) % 2 then 2 ^ (mid n δ t + 1 - (t + δ) % 2 - (n + (t + δ)) % 2 - 2 - i - j) else 0) fun i hi => ?_,
    sumN_mul, ← Nat.mul_add, ← Nat.add_assoc, sum_two _ _ _ (by omega) (by omega)]
  rw [← sumN_mul, ← sumN_mul]
  refine sumN_congr fun j hj => ?_
  -- one pair of ends
  have k1 : 2 + (t + δ) % 2 + 2 * i + 2 ≤ n ∧ 2 + (n + (t + δ)) % 2 + 2 * j + 2 ≤ n := by clear F1 F2 F3 F4 F5 F6 F7; omega
  have k2 : (2 + (t + δ) % 2 + 2 * i + t + δ) % 2 = 0 := by clear F1 F2 F3 F4 F5 F6 F7; omega
  have k3 : (n - (2 + (n + (t + δ)) % 2 + 2 * j) + t + δ) % 2 = 0 := by clear F1 F2 F3 F4 F5 F6 F7; omega
  have g1 : 2 ≤ δ := by omega
  have g2 : 2 * δ + 2 ≤ n := by omega
  have v := fun a1 a2 a3 a4 a5 => fr_far g1 g2 t (y := 2 + (t + δ) % 2 + 2 * i) (w := n - (2 + (n + (t + δ)) % 2 + 2 * j)) a1 a2 k2 a3 a4 k3 a5
  clear hi hj F1 F3 F4 F5 F6 k2 k3 g1 e1
  generalize (n - 2 - t % 2) / 2 = K at *
  generalize mid n δ t = T at *
  generalize (t + δ) % 2 = e at *
  generalize (n + (t + δ)) % 2 = f at *
  unfold gfar
  by_cases h : i + j + 2 ≤ T + 1 - e - f
  · have v := v (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega, by omega⟩, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by omega), Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
omit h1 h3 in
theorem parts_congr {e e' : Nat} (h : e % 2 = e' % 2) : low δ e = low δ e' ∧ mid n δ e = mid n δ e' ∧ lensA δ e = lensA δ e' ∧ lensC n δ e = lensC n δ e' := by
  have h' : (n + e) % 2 = (n + e') % 2 := by omega
  have a1 : low δ e = low δ e' := by unfold low; rw [h]
  have a2 : low δ (n + e) = low δ (n + e') := by unfold low; rw [h']
  have a3 : mid n δ e = mid n δ e' := by unfold mid; rw [h, a1, a2]
  exact ⟨a1, a3, by unfold lensA; rw [h, a1], by unfold lensC; rw [h, a1, a2, a3]⟩
/-- the number of codes for one position -/
theorem tcodes_count (t : Nat) : (tcodes n δ t).length + 2 ^ (δ - 3) * (2 * 2 ^ (mid n δ t + 1) + 4 * (mid n δ t + 1 - (t + δ) % 2 - (n + (t + δ)) % 2 + 1) + (low δ (t + δ) + 2) * (low δ (n + (t + δ)) + 2)) =
    2 ^ (δ - 3) * (Phi (mid n δ t) ((t + δ) % 2) ((n + (t + δ)) % 2) (low δ (t + δ)) (low δ (n + (t + δ))) + Phi (mid n δ (t + δ)) (t % 2) ((n + t) % 2) (low δ t) (low δ (n + t)) + 4 * 2 ^ (mid n δ t + 1 - (t + δ) % 2 - (n + (t + δ)) % 2)) := by
  have a1 := length_split (n := n) (δ := δ) (by omega) (by omega) (by omega) (by omega) t
  have a2 := apart_split (n := n) h1 (by omega) (by omega) t
  have a3 := ends_sum h1 h3 t
  have a4 := ends_sum h1 h3 (t + δ)
  have a5 := pairs_count h1 h3 t
  have a6 := far_sum h1 h3 t
  have p := parts_congr (n := n) (δ := δ) (show (t + δ + δ) % 2 = t % 2 by omega)
  have p' := parts_congr (n := n) (δ := δ) (show (n + (t + δ + δ)) % 2 = (n + t) % 2 by omega)
  rw [p.2.2.1, p.2.2.2, p.1, p'.1, show (t + δ + δ) % 2 = t % 2 by omega, show (n + (t + δ + δ)) % 2 = (n + t) % 2 by omega] at a4
  rw [a3, a4, a5] at a2
  have F := low_mid' h1 h3 t
  rw [length_lens, show (n - 2 - t % 2) / 2 = δ - 3 + (mid n δ t + 1) + 1 by omega, Nat.pow_succ, Nat.pow_add] at a1
  rw [show δ - 2 = δ - 3 + 1 by omega, Nat.pow_succ] at a6
  clear F p p' a3 a4 a5 h1 h3
  generalize (Sm (subl (lens n (t + δ))) fun Y => Sm (subl (lens n (t + δ))) fun W => gfar n δ t (top Y) (bot n W)) = G at *
  generalize (Sm (subl (lens n (t + δ))) fun Y => 2 ^ ((lens n t).filter (free n δ Y)).length) = I at *
  generalize mid n δ t + 1 - (t + δ) % 2 - (n + (t + δ)) % 2 = M at *
  generalize Phi (mid n δ t) _ _ _ _ = P at *
  generalize Phi (mid n δ (t + δ)) _ _ _ _ = P' at *
  generalize (low δ (t + δ) + 2) * (low δ (n + (t + δ)) + 2) = R at *
  generalize 2 ^ (mid n δ t + 1) = x at *
  generalize 2 ^ M = y at *
  generalize 2 ^ (δ - 3) = c at *
  have b1 : ∀ z, c * 2 * z = 2 * (c * z) := fun z => by rw [Nat.mul_comm c 2, Nat.mul_assoc]
  rw [b1, b1] at a6
  have b2 : c * (2 * x + 4 * (M + 1) + R) = 2 * (c * x) + 4 * (c * (M + 1)) + c * R := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm c 2, Nat.mul_left_comm c 4]
  have b3 : c * (P + P' + 4 * y) = c * P + c * P' + 4 * (c * y) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm c 4]
  rw [b2, b3]
  omega
end
end KPageCrossing
