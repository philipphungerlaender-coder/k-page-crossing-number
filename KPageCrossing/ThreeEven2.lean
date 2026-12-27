import KPageCrossing.ThreeEven
import KPageCrossing.ThreeSum2
/-! Three pages: the number of the sorted drawings that are mapped to themselves by a rotation or by a reflection, for even `n`, second part. -/
namespace KPageCrossing

theorem pow_sum : ∀ c q : Nat, c ≤ q → (sumN q fun i => 2 ^ (c - i)) + c + 2 = 2 ^ (c + 1) + q
  | 0, q, _ => by rw [sumN_congr (G := fun _ => 1) fun i _ => by rw [Nat.zero_sub], sumN_const]; omega
  | c + 1, q, h => by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have ih := pow_sum c p (by omega)
    rw [sumN_first, sumN_congr (n := p) (G := fun i => 2 ^ (c - i)) fun i _ => by rw [show c + 1 - (i + 1) = c - i by omega], Nat.pow_succ 2 (c + 1), Nat.sub_zero]
    omega
theorem pow_sum' : ∀ c : Nat, (sumN c fun i => 2 ^ (c - i)) + 2 = 2 ^ (c + 1) := fun c => by have := pow_sum c c (Nat.le_refl _); omega
theorem Nc.comm {δ u v : Nat} : Nc δ u v ↔ Nc δ v u := by unfold Nc; omega
/-- the number of lengths `v ≤ h` in a class for which `Nc δ u v` holds -/
def nnc (h δ t u : Nat) : Nat := ((hl h t).filter fun v => decide (Nc δ u v)).length
theorem length_hl (h e : Nat) : (hl h e).length = (h - e % 2) / 2 := length_seg _ _
theorem nnc_zero (h δ t : Nat) : nnc h δ t 0 = (h - t % 2) / 2 := by
  unfold nnc
  rw [List.filter_eq_self.2 fun v _ => decide_eq_true (by unfold Nc; omega), length_hl]
theorem hl_congr {h e e' : Nat} (a : e % 2 = e' % 2) : hl h e = hl h e' := by unfold hl; rw [a]
theorem nnc_congr {h δ t t' u : Nat} (a : t % 2 = t' % 2) : nnc h δ t u = nnc h δ t' u := by unfold nnc; rw [hl_congr a]

section
variable {h δ q : Nat} (hδ : δ = 2 * q + 1) (hq : 1 ≤ q) (h2 : δ ≤ h) (h4 : h + 1 ≤ 2 * δ)
include hδ hq h2
/-- the lengths that are at most `δ` and the other ones -/
theorem hl_split (e : Nat) : hl h e = hl δ e ++ seg (2 + e % 2 + 2 * q) ((h - e % 2) / 2 - q) := by
  have a : (δ - e % 2) / 2 = q := by omega
  unfold hl
  rw [a, ← seg_append, show q + ((h - e % 2) / 2 - q) = (h - e % 2) / 2 by omega]
theorem nnc_pos (t : Nat) {i : Nat} (hi : i < q) : nnc h δ t (2 + (t + δ) % 2 + 2 * i) = q - 1 - i + ((h + t % 2) / 2 - q - 1 - i) := by
  have a : (δ - t % 2) / 2 = q := by omega
  unfold nnc
  rw [hl_split hδ hq h2, List.filter_append, List.length_append]
  unfold hl
  rw [a, count_seg 0 (δ - (2 + (t + δ) % 2 + 2 * i)) _ q (2 + t % 2) fun x hx => ?_, count_seg (δ + (2 + (t + δ) % 2 + 2 * i)) h _ _ (2 + t % 2 + 2 * q) fun x hx => ?_]
  · omega
  · have := mem_seg.1 hx
    rw [decide_eq_true_iff]; unfold Nc; omega
  · have := mem_seg.1 hx
    rw [decide_eq_true_iff]; unfold Nc; omega
omit hq h2 in
/-- all elements of `U` lead to the same condition as the largest one -/
theorem nca_top {e j : Nat} (hj : j ≤ q) {U : List Nat} (hU : U ∈ subl (seg (2 + e % 2) j)) {v : Nat} (hv : 2 ≤ v) : nca δ U v = decide (Nc δ (top U) v) := by
  rw [Bool.eq_iff_iff, nca_iff, decide_eq_true_iff]
  rcases top_max (by omega) hU with ⟨a, b⟩ | ⟨a, b⟩
  · rw [b, a]; exact ⟨fun _ => by unfold Nc; omega, fun _ u hu => absurd hu List.not_mem_nil⟩
  · constructor
    · exact fun c => c _ a
    · intro c u hu
      have c1 := b u hu
      have c2 := mem_seg.1 ((mem_subl.1 hU).subset a)
      unfold Nc at c ⊢; omega
theorem part_sum (t : Nat) {j : Nat} (hj : j ≤ q) : (Sm (subl (seg (2 + (t + δ) % 2) j)) fun U => if U = [] then 0 else 2 ^ ((hl h t).filter (nca δ U)).length) = 2 ^ (q - 1) * sumN j fun i => 2 ^ ((h + t % 2) / 2 - q - 1 - i) := by
  have e : ∀ U, U ∈ subl (seg (2 + (t + δ) % 2) j) → (if U = [] then 0 else 2 ^ ((hl h t).filter (nca δ U)).length) = (fun u => if u = 0 then 0 else 2 ^ nnc h δ t u) (top U) := by
    intro U hU
    show _ = if top U = 0 then 0 else 2 ^ nnc h δ t (top U)
    by_cases a : U = []
    · rw [ite_eq_left a, ite_eq_left (by rw [a]; rfl)]
    · rcases top_max (by omega) hU with ⟨b, _⟩ | ⟨b, _⟩
      · exact absurd b a
      have c := mem_seg.1 ((mem_subl.1 hU).subset b)
      rw [ite_eq_right a, ite_eq_right (by omega)]
      unfold nnc
      rw [List.filter_congr fun v hv => nca_top hδ hj hU ((mem_hl (by omega)).1 hv).1]
  rw [Sm_congr e, Sm_top (fun u => if u = 0 then 0 else 2 ^ nnc h δ t u), ite_eq_left rfl, Nat.zero_add, ← sumN_mul]
  refine sumN_congr fun i hi => ?_
  rw [ite_eq_right (by omega), nnc_pos hδ hq h2 t (by omega), ← Nat.pow_add, ← Nat.pow_add]
  congr 1; omega
theorem small_sum (t : Nat) : (Sm (subl (hl δ (t + δ))) fun U => 2 ^ ((hl h t).filter (nca δ U)).length) = 2 ^ ((h - t % 2) / 2) + 2 ^ (q - 1) * sumN q fun i => 2 ^ ((h + t % 2) / 2 - q - 1 - i) := by
  rw [Sm_subl_nil, show (hl h t).filter (nca δ []) = hl h t from List.filter_eq_self.2 fun _ _ => rfl, length_hl]
  unfold hl
  rw [show (δ - (t + δ) % 2) / 2 = q by omega]
  exact congrArg _ (part_sum hδ hq h2 t (Nat.le_refl q))
omit hδ hq h2 in
theorem all_comm (U V : List Nat) : V.all (nca δ U) = U.all (nca δ V) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun a u hu => nca_iff.2 fun v hv => Nc.comm.1 (nca_iff.1 (a v hv) u hu), fun a v hv => nca_iff.2 fun u hu => Nc.comm.1 (nca_iff.1 (a u hu) v hv)⟩
include h4 in
/-- Lengths greater than `δ` cannot be used on both sides. -/
theorem pairs_half (t : Nat) : (Sm (subl (hl h (t + δ))) fun U => 2 ^ ((hl h t).filter (nca δ U)).length) + (Sm (subl (hl δ (t + δ))) fun U => 2 ^ ((hl δ t).filter (nca δ U)).length) =
    (Sm (subl (hl δ (t + δ))) fun U => 2 ^ ((hl h t).filter (nca δ U)).length) + Sm (subl (hl δ t)) fun V => 2 ^ ((hl h (t + δ)).filter (nca δ V)).length := by
  simp only [pow_filter]
  have key := Sm_pairs (A := hl δ (t + δ)) (B := seg (2 + (t + δ) % 2 + 2 * q) ((h - (t + δ) % 2) / 2 - q)) (C := []) (A' := hl δ t) (B' := seg (2 + t % 2 + 2 * q) ((h - t % 2) / 2 - q)) (C' := [])
    (ψ := fun U V => if V.all (nca δ U) then 1 else 0) fun X₁ X₂ X₃ Y₁ Y₂ Y₃ a1 a2 a3 a4 => by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ a3
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ a4
    have b1 := mem_seg.1 ((mem_subl.1 a1).subset hu)
    have b2 := mem_seg.1 ((mem_subl.1 a2).subset hv)
    refine ite_eq_right fun c => ?_
    have := nca_iff.1 (List.all_eq_true.1 c v (by simp [hv])) u (by simp [hu])
    unfold Nc at this; omega
  rw [List.append_nil, List.append_nil, List.append_nil, List.append_nil, ← hl_split hδ hq h2, ← hl_split hδ hq h2] at key
  rw [key, Nat.add_comm]
  congr 1
  rw [Sm_comm]
  exact Sm_congr fun V _ => Sm_congr fun U _ => by rw [all_comm]
end

/-! ## The total number -/
section
variable {n h δ q : Nat} (hn : n = 2 * h) (hδ : δ = 2 * q + 1) (hq : 1 ≤ q) (h2 : δ + 2 ≤ h) (h4 : h ≤ 3 * q + 2)
include hn hδ hq h2 h4
theorem half_one (t : Nat) : (Sm (tcodes n δ t) fun k => if HalfC n k then 1 else 0) + 2 ^ q + 2 ^ (q - 1) * q = 2 ^ ((h - (t + δ) % 2) / 2) + 2 ^ (q - 1) * (sumN q fun i => 2 ^ ((h + t % 2) / 2 - q - 1 - i)) + 2 ^ (q - 1) * sumN q fun i => 2 ^ ((h + (t + δ) % 2) / 2 - q - 1 - i) := by
  have a1 := count_half hn (by omega) (by omega) (by omega) t (δ := δ)
  have a2 := pairs_half hδ hq (by omega) (by omega) t (h := h)
  have a3 := small_sum hδ hq (by omega) t (h := h)
  have a4 := small_sum hδ hq (by omega) (t + δ) (h := h)
  have a5 := small_sum hδ hq (Nat.le_refl δ) t
  rw [hl_congr (h := δ) (show (t + δ + δ) % 2 = t % 2 by omega)] at a4
  rw [show (δ - t % 2) / 2 = q by omega, sumN_congr (G := fun _ => 1) fun i _ => by rw [show (δ + t % 2) / 2 - q - 1 - i = 0 by omega], sumN_const, Nat.mul_one] at a5
  rw [length_hl] at a1
  omega
theorem mirrW_one (t : Nat) (ht : (t + h) % 2 = 1) : (Sm (tcodes n δ t) fun k => if MirrW n δ t k then 1 else 0) + 2 * 2 ^ q = 2 ^ (h / 2) := by
  rw [count_mirrW hn (by omega) (by omega) h2 (by omega) t ht]
  have e : ∀ U, U ∈ subl (hl (h - δ) (t + δ)) → (if U = [] then 0 else 2 ^ ((hl h t).filter (free n δ U)).length) = if U = [] then 0 else 2 ^ ((hl h t).filter (nca δ U)).length := by
    intro U hU
    by_cases a : U = []
    · rw [ite_eq_left a, ite_eq_left a]
    rw [ite_eq_right a, ite_eq_right a, List.filter_congr fun v hv => ?_]
    have hv := (mem_hl (by omega)).1 hv
    rw [Bool.eq_iff_iff, free_iff, nca_iff]
    refine forall_congr' fun u => forall_congr' fun hu => ?_
    have hu := (mem_hl (by omega)).1 ((mem_subl.1 hU).subset hu)
    unfold Nc Cr; omega
  have p := part_sum hδ hq (by omega) t (j := h / 2 - q - 1) (by omega) (h := h)
  rw [show (h + t % 2) / 2 - q - 1 = h / 2 - q - 1 by omega] at p
  rw [Sm_congr e]
  unfold hl at p ⊢
  rw [show (h - δ - (t + δ) % 2) / 2 = h / 2 - q - 1 by omega, p, ← Nat.mul_assoc, ← Nat.pow_succ', show (q - 1).succ = q by omega, Nat.mul_comm 2 (2 ^ q), ← Nat.mul_add, pow_sum', ← Nat.pow_add]
  congr 1; omega
theorem mirrY_one (t : Nat) (ht : (t + h) % 2 = 0) : (Sm (tcodes n δ t) fun k => if MirrY n δ t k then 1 else 0) = 2 ^ ((h - 1) / 2) := by
  rw [count_mirrY hn (by omega) (by omega) h2 t ht, length_hl]
  congr 1; omega
/-- the number of codes with symmetries, for two consecutive positions -/
theorem even_two (t : Nat) (h3 : 3 * q ≤ h) : ((Sm (tcodes n δ t) fun k => if HalfC n k then 1 else 0) + (Sm (tcodes n δ t) fun k => if MirrW n δ t k then 1 else 0) + Sm (tcodes n δ t) fun k => if MirrY n δ t k then 1 else 0) +
    ((Sm (tcodes n δ (t + 1)) fun k => if HalfC n k then 1 else 0) + (Sm (tcodes n δ (t + 1)) fun k => if MirrW n δ (t + 1) k then 1 else 0) + Sm (tcodes n δ (t + 1)) fun k => if MirrY n δ (t + 1) k then 1 else 0) + 2 ^ q * (h + 6 - 3 * q) = 3 * 2 ^ (h / 2) + 4 * 2 ^ ((h - 1) / 2) := by
  have a1 := half_one hn hδ hq h2 h4 t
  have a2 := half_one hn hδ hq h2 h4 (t + 1)
  -- the reflections
  have b : (Sm (tcodes n δ t) fun k => if MirrW n δ t k then 1 else 0) + (Sm (tcodes n δ t) fun k => if MirrY n δ t k then 1 else 0) + ((Sm (tcodes n δ (t + 1)) fun k => if MirrW n δ (t + 1) k then 1 else 0) + Sm (tcodes n δ (t + 1)) fun k => if MirrY n δ (t + 1) k then 1 else 0) + 2 * 2 ^ q = 2 ^ (h / 2) + 2 ^ ((h - 1) / 2) := by
    rcases Nat.mod_two_eq_zero_or_one (t + h) with c | c
    · have := mirrW_one hn hδ hq h2 h4 (t + 1) (by omega)
      rw [mirrY_one hn hδ hq h2 h4 t c, no_mirrW hn (by omega) h2 t c, no_mirrY hn (by omega) h2 (t + 1) (by omega)]
      omega
    · have := mirrW_one hn hδ hq h2 h4 t c
      rw [mirrY_one hn hδ hq h2 h4 (t + 1) (by omega), no_mirrW hn (by omega) h2 (t + 1) (by omega), no_mirrY hn (by omega) h2 t (by omega)]
      omega
  -- the half turns
  have c0 := pow_sum (h / 2 - q - 1) q (by omega)
  have c1 := pow_sum ((h + 1) / 2 - q - 1) q (by omega)
  have d0 : 2 ^ q * 2 ^ (h / 2 - q - 1 + 1) = 2 ^ (h / 2) := by rw [← Nat.pow_add]; congr 1; omega
  have d1 : 2 ^ q * 2 ^ ((h + 1) / 2 - q - 1 + 1) = 2 * 2 ^ ((h - 1) / 2) := by rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
  have a : (Sm (tcodes n δ t) fun k => if HalfC n k then 1 else 0) + (Sm (tcodes n δ (t + 1)) fun k => if HalfC n k then 1 else 0) + 2 * 2 ^ q + 2 * (2 ^ (q - 1) * q) =
      2 ^ (h / 2) + 2 ^ ((h - 1) / 2) + 2 * (2 ^ (q - 1) * sumN q fun i => 2 ^ (h / 2 - q - 1 - i)) + 2 * (2 ^ (q - 1) * sumN q fun i => 2 ^ ((h + 1) / 2 - q - 1 - i)) := by
    rcases Nat.mod_two_eq_zero_or_one t with c | c
    · rw [show (t + δ) % 2 = 1 by omega, c] at a1; simp only [Nat.add_zero] at a1
      rw [show (t + 1 + δ) % 2 = 0 by omega, show (t + 1) % 2 = 1 by omega] at a2; simp only [Nat.add_zero, Nat.sub_zero] at a2
      omega
    · rw [show (t + δ) % 2 = 0 by omega, c] at a1; simp only [Nat.add_zero, Nat.sub_zero] at a1
      rw [show (t + 1 + δ) % 2 = 1 by omega, show (t + 1) % 2 = 0 by omega] at a2; simp only [Nat.add_zero] at a2
      omega
  have dbl : ∀ x, 2 * (2 ^ (q - 1) * x) = 2 ^ q * x := fun x => by rw [← Nat.mul_assoc, ← Nat.pow_succ', show (q - 1).succ = q by omega]
  rw [dbl, dbl, dbl] at a
  generalize (sumN q fun i => 2 ^ (h / 2 - q - 1 - i)) = Y0 at *
  generalize (sumN q fun i => 2 ^ ((h + 1) / 2 - q - 1 - i)) = Y1 at *
  generalize 2 ^ (h / 2 - q - 1 + 1) = p0 at *
  generalize 2 ^ ((h + 1) / 2 - q - 1 + 1) = p1 at *
  have e0 : 2 ^ q * Y0 + 2 ^ q * (h / 2 - q - 1 + 2) = 2 ^ (h / 2) + 2 ^ q * q := by rw [← Nat.mul_add, ← d0, ← Nat.mul_add]; congr 1
  have e1 : 2 ^ q * Y1 + 2 ^ q * ((h + 1) / 2 - q - 1 + 2) = 2 * 2 ^ ((h - 1) / 2) + 2 ^ q * q := by rw [← Nat.mul_add, ← d1, ← Nat.mul_add]; congr 1
  have f : 2 ^ q * (h / 2 - q - 1 + 2) + 2 ^ q * ((h + 1) / 2 - q - 1 + 2) + 2 ^ q * (3 * q) = 2 ^ q * h + 2 * 2 ^ q + 2 ^ q * q := by
    rw [Nat.mul_comm 2 (2 ^ q), ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
  have g : 2 ^ q * (h + 6 - 3 * q) + 2 ^ q * (3 * q) = 2 ^ q * h + 6 * 2 ^ q := by
    rw [Nat.mul_comm 6 (2 ^ q), ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
  clear a1 a2 c0 c1 d0 d1 dbl
  omega
end
end KPageCrossing
