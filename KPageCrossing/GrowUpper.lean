import KPageCrossing.GrowSame
/-! The upper bound for the number of optimal drawings, for all `n`: it is at most `n * 2 ^ (r * n / 2)` up to a factor that depends only on `k`. -/
namespace KPageCrossing

theorem prodL_flat {ι : Type} (B : ι → Nat) (g : Nat → List ι) (J : Nat) : prodL B ((List.range (J + 1)).flatMap g) = prodL B ((List.range J).flatMap g) * prodL B (g J) := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, prodL_append]
/-- the pairs of sets in all windows -/
theorem prod_duo {n k m r : Nat} (hm : 7 ≤ m) (hn : 2 * m + 1 ≤ n) : ∀ J, prodL (slotB n k m k) ((List.range J).flatMap fun j => (List.range (2 * r)).map (Slot.duo j)) ^ 2 ≤ (1024 ^ (4 * r)) ^ J * 2 ^ (2 * r * (cutA n m J - 3))
  | 0 => by
    have := Nat.two_pow_pos (2 * r * (cutA n m 0 - 3))
    rw [Nat.pow_zero, Nat.one_mul]
    exact this
  | J + 1 => by
    have ih := prod_duo (n := n) (k := k) (r := r) hm hn J
    have h1 := cutA_le hm hn J
    have h2 := cutA_low hm hn J
    rw [prodL_flat, Nat.mul_pow, prodL_const _ (1024 * 2 ^ ((cutA n m (J + 1) - cutA n m J) / 2)) ((List.range (2 * r)).map (Slot.duo J)) fun j hj => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hj; rfl, List.length_map, List.length_range]
    have e1 : ((1024 * 2 ^ ((cutA n m (J + 1) - cutA n m J) / 2)) ^ (2 * r)) ^ 2 ≤ 1024 ^ (4 * r) * 2 ^ (2 * r * (cutA n m (J + 1) - cutA n m J)) := by
      rw [← Nat.pow_mul, show 2 * r * 2 = 4 * r by omega, Nat.mul_pow, ← Nat.pow_mul]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
      generalize cutA n m (J + 1) - cutA n m J = x
      have a1 : 2 * r * (2 * (x / 2)) ≤ 2 * r * x := Nat.mul_le_mul_left _ (by omega)
      have a2 : 2 * r * (2 * (x / 2)) = x / 2 * (4 * r) := by rw [← Nat.mul_assoc, Nat.mul_comm (x / 2)]; congr 1; omega
      omega
    refine Nat.le_trans (Nat.mul_le_mul ih e1) (Nat.le_of_eq ?_)
    rw [Nat.pow_succ, Nat.mul_mul_mul_comm, ← Nat.pow_add, ← Nat.mul_add]
    congr 3
    omega

/-- the constant for large `n` -/
def growC (k : Nat) : Nat := (6 * k + 2) ^ 2 * ((2 ^ (2 * k + 1)) ^ 2 * ((2 ^ (2 * k * (2 * k))) ^ 2 * ((1024 ^ (4 * k)) ^ (2 * k) * (k ^ (8 * k) ^ 4) ^ 2)))

section
variable {n k : Nat} (h0 : 0 < n) {L : List (BookDrawing n k)}
include h0
/-- a simple bound for small `n` -/
theorem list_small (h : L.Pairwise fun D D' => ¬ SamePages D D') : L.length ≤ k ^ (n * n) := by
  have h1 := count_digits (ι := Nat × Nat) (fun D D' : BookDrawing n k => SamePages D D') k ((List.range n).flatMap fun i => (List.range n).map fun j => (i, j)) (fun q D => D.col h0 q.1 q.2) L (fun D _ q _ => D.col_lt h0 _ _) h
    fun D D' _ _ h2 => by
      have h3 : ∀ i j : Fin n, D.page i j = D'.page i j := fun i j => by
        have := h2 (i.val, j.val) (List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, List.mem_map.2 ⟨j.val, List.mem_range.2 j.isLt, rfl⟩⟩)
        exact Fin.ext ((D.col_val h0 i j).symm.trans (this.trans (D'.col_val h0 i j)))
      intro i j x y _ _ _ _
      rw [h3, h3]
  rwa [length_flatMap_range _ n fun i => by rw [List.length_map, List.length_range]] at h1
/-- the bound for large `n` -/
theorem list_large {m s r : Nat} (hm : 7 ≤ m) (hk : 3 ≤ k) (hs : n = k * m + s) (hs1 : 1 ≤ s) (hsk : s ≤ k) (hr : r = min s (k - s)) (hL : ∀ D, D ∈ L → Colouring (D.col h0) (D.leaf h0) n k m) (h : L.Pairwise fun D D' => ¬ SamePages D D') :
    L.length ^ 2 ≤ growC k * (n ^ 2 * 2 ^ (r * n)) := by
  obtain ⟨hn, hkm, hkn⟩ := size_facts hm hk hs hs1 hsk
  obtain ⟨b, hb⟩ : ∃ b, (b = 1 ∧ r = s) ∨ (b = 0 ∧ r = k - s) := by
    rcases Nat.le_total s (k - s) with h1 | h1
    · exact ⟨1, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, by omega⟩⟩
  have h1 := count_maps (fun D D' : BookDrawing n k => SamePages D D') (slotB n k m k) (slots k r ((8 * k) ^ 4)) (fun j D => drawCode h0 m b D j) L
    (fun j _ V v1 v2 => drawCode_values h0 hm hk hs hs1 hsk hL b j v1 v2) h fun D D' hD hD' h2 => same_pages h0 hm hk hs hs1 hsk (hL D hD) (hL D' hD') hb (Nat.le_refl _) h2
  refine Nat.le_trans (Nat.pow_le_pow_left h1 2) ?_
  have p2 := prod_duo (n := n) (k := k) (r := r) hm (by omega) (2 * k)
  rw [cutA_last hm (by omega) hkm] at p2
  unfold slots
  rw [prodL_append, prodL_append, prodL_append, prodL_append, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  rw [prodL_const _ 2 ((List.range (2 * k + 1)).map Slot.gap) fun j hj => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hj; rfl, List.length_map, List.length_range]
  rw [prodL_const _ 2 ((List.range (2 * k)).flatMap fun j => (List.range (2 * k)).map (Slot.fst j)) fun j hj => by obtain ⟨p, _, hp⟩ := List.mem_flatMap.1 hj; obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp; rfl,
    length_flatMap_range _ (2 * k) fun j => by rw [List.length_map, List.length_range]]
  rw [prodL_const _ k ((List.range ((8 * k) ^ 4)).map Slot.short) fun j hj => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hj; rfl, List.length_map, List.length_range]
  have p1 : prodL (slotB n k m k) [Slot.pos] = n * (6 * k + 2) := Nat.mul_one _
  rw [p1]
  have p3 : prodL (slotB n k m k) ((List.range (2 * k)).flatMap fun j => (List.range (2 * r)).map (Slot.duo j)) ^ 2 ≤ (1024 ^ (4 * k)) ^ (2 * k) * 2 ^ (r * n) := by
    refine Nat.le_trans p2 (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega)) _) (Nat.pow_le_pow_right (by omega) ?_))
    rw [Nat.mul_comm 2 r, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p3)))) (Nat.le_of_eq ?_)
  unfold growC
  rw [Nat.mul_pow]
  ac_rfl
end

theorem residue_distance {n k m s : Nat} (hk : 2 ≤ k) (hs : n = k * m + s) (hsk : s ≤ k) : min (n % k) (k - n % k) = min s (k - s) := by
  rcases Nat.lt_or_ge s k with h | h
  · rw [hs, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · have : s = k := by omega
    subst this
    rw [hs, Nat.mul_add_mod, Nat.mod_self]; omega
theorem two_pow_self_le {n a : Nat} (hn : 2 ≤ n) : a ≤ n ^ a := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hn a)

/-- For fixed `k ≥ 3`, there are at most `C * n * 2 ^ (r * n / 2)` optimal drawings, where `r` is the distance from `n` to the nearest multiple of `k`. -/
theorem list_bound {n k : Nat} (hk : 3 ≤ k) (hn : 2 * k < n) {L : List (BookDrawing n k)} (hL : ∀ D, D ∈ L → (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n k (crossings D)) (h : L.Pairwise fun D D' => ¬ SamePages D D') :
    L.length ^ 2 ≤ (growC k + (k ^ (49 * k * k)) ^ 2) * (n ^ 2 * 2 ^ (min (n % k) (k - n % k) * n)) := by
  have h0 : 0 < n := by omega
  rw [Nat.add_mul]
  rcases Nat.lt_or_ge (7 * k) n with h1 | h1
  · -- large `n`
    have d1 := Nat.div_add_mod (n - 1) k
    have d2 := Nat.mod_lt (n - 1) (show 0 < k by omega)
    have hm : 7 ≤ (n - 1) / k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    obtain ⟨s, hs⟩ : ∃ s, s = (n - 1) % k + 1 := ⟨_, rfl⟩
    have hs' : n = k * ((n - 1) / k) + s := by omega
    obtain ⟨hmn, _, _⟩ := size_facts hm hk hs' (by omega) (by omega)
    rw [residue_distance (by omega) hs' (by omega)]
    exact Nat.le_trans (list_large h0 hm hk hs' (by omega) (by omega) rfl (fun D hD => (optimal_iff_colouring (by omega) (by omega) rfl (by omega) D (hL D hD).1 h0).1 (hL D hD).2) h) (Nat.le_add_right _ _)
  · -- small `n`
    have h2 := list_small h0 h
    have e1 : n * n ≤ 49 * k * k := by
      have := Nat.mul_le_mul h1 h1
      rw [show 7 * k * (7 * k) = 49 * k * k by rw [Nat.mul_mul_mul_comm, Nat.mul_assoc 49]] at this
      exact this
    refine Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans h2 (Nat.pow_le_pow_right (by omega) e1)) 2) (Nat.le_trans ?_ (Nat.le_add_left _ _))
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos h0) (Nat.two_pow_pos _))
end KPageCrossing
