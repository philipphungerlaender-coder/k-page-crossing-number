import KPageCrossing.ThreeAll
import KPageCrossing.ThreeSpots
/-! Three pages and `n ≥ 10` vertices, where `n` is not divisible by `3`: the number of all drawings with the least possible number of crossings. -/
namespace KPageCrossing

/-- a list of all drawings, without repetitions, as a function -/
theorem fun_of_list {n N : Nat} (L : List (BookDrawing n 3)) (hN : L.length = N) (h1 : ∀ D, D ∈ L → (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n 3 (crossings D)) (h2 : L.Pairwise fun D D' => ¬ SamePages D D')
    (h3 : ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ D', D' ∈ L ∧ SamePages D D') :
    ∃ f : Fin N → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, SamePages (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, SamePages D (f a) := by
  subst hN
  refine ⟨fun a => L[a.val], fun a => h1 _ (List.getElem_mem a.isLt), fun a b h => ?_, fun D d1 d2 => ?_⟩
  · have h4 := List.pairwise_iff_getElem.1 h2
    rcases Nat.lt_trichotomy a.val b.val with h5 | h5 | h5
    · exact absurd h (h4 _ _ a.isLt b.isLt h5)
    · exact Fin.ext h5
    · exact absurd h.symm (h4 _ _ b.isLt a.isLt h5)
  · obtain ⟨D', h4, h5⟩ := h3 D d1 d2
    obtain ⟨i, h6, h7⟩ := List.getElem_of_mem h4
    exact ⟨⟨i, h6⟩, by show SamePages D L[i]; rw [h7]; exact h5⟩

/-- all sorted drawings -/
def sortedList (n δ : Nat) (σ : Bool) : List (BookDrawing n 3) := (List.range n).flatMap fun t => (tcodes n δ t).map (tdraw n δ σ t)
/-- all other drawings, for `n = 3 m + 1` -/
def movedList (n m : Nat) (h0 : 0 < n) : List (BookDrawing n 3) := (List.range n).flatMap fun a => (List.range m).flatMap fun i =>
  ((tcodes n m (tpos n m a (i + 2))).filter (spotb n m (i + 2))).map fun k => shift h0 (tdraw n m true (tpos n m a (i + 2)) k) a (if k.Z n m (m + (i + 2)) then 0 else 1)
theorem length_range {β : Type} (f : Nat → List β) : ∀ K, ((List.range K).flatMap f).length = sumN K fun t => (f t).length
  | 0 => rfl
  | K + 1 => by rw [List.range_succ, List.flatMap_append, List.length_append, length_range f K, List.flatMap_singleton]; rfl
theorem length_sorted (n δ : Nat) (σ : Bool) : (sortedList n δ σ).length = sumN n fun t => (tcodes n δ t).length := by
  unfold sortedList
  rw [length_range]; exact sumN_congr fun t _ => List.length_map _
theorem length_moved {n m : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (h0 : 0 < n) : (movedList n m h0).length = n * (m * 2 ^ (m - 2)) := by
  unfold movedList
  rw [length_range, sumN_congr (G := fun _ => m * 2 ^ (m - 2)) fun a ha => ?_, sumN_const]
  rw [length_range, sumN_congr (G := fun _ => 2 ^ (m - 2)) fun i hi => ?_, sumN_const]
  rw [List.length_map]
  refine spots_count hm hn (by omega) (by omega) ?_
  obtain ⟨_, u, h⟩ := tpos_spec (n := n) (m := m) (a := a) (y := i + 2) (by omega) ha (by omega)
  rw [Nat.mul_assoc] at h; omega
theorem sum_parity (A B e : Nat) : ∀ K, (sumN (2 * K) fun t => if (t + e) % 2 = 1 then A else B) = K * (A + B)
  | 0 => by simp [sumN]
  | K + 1 => by
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega]
    simp only [sumN]
    rw [sum_parity A B e K, Nat.add_mul K 1, Nat.one_mul]
    rcases Nat.mod_two_eq_zero_or_one (2 * K + e) with h | h
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
/-- the number of all drawings -/
theorem total_length {n m N : Nat} (hm : 3 ≤ m) (h0 : 0 < n) (hN : (n = 3 * m + 1 ∧ N = 2 ^ (m - 2) * ((if m % 2 = 0 then 12 else 17) * 2 ^ (m / 2) - (2 * m + 13))) ∨ (n = 3 * m + 2 ∧ N = 2 ^ (m - 2) * ((if m % 2 = 0 then 17 else 24) * 2 ^ (m / 2) - (5 * m + 17)))) :
    (n = 3 * m + 1 → (sortedList n m true).length + (movedList n m h0).length = n * N) ∧ (n = 3 * m + 2 → (sortedList n (m + 1) false).length = n * N) := by
  have e3 : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by rw [show m - 2 = m - 3 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  obtain ⟨u, hu⟩ : ∃ u, m = 2 * u ∨ m = 2 * u + 1 := ⟨m / 2, by omega⟩
  have a1 : u < 2 ^ u := Nat.lt_two_pow_self
  constructor
  · intro hn
    have hN : N = 2 ^ (m - 2) * ((if m % 2 = 0 then 12 else 17) * 2 ^ (m / 2) - (2 * m + 13)) := hN.elim (fun h => h.2) fun h => by omega
    rw [length_sorted, length_moved hm hn, hN, e3]
    generalize hc : 2 ^ (m - 3) = c
    have e4 : n * (m * (2 * c)) = n * (c * (2 * m)) := by rw [Nat.mul_left_comm m 2 c, Nat.mul_comm m c, Nat.mul_left_comm 2 c m]
    rw [e4, Nat.mul_comm 2 c, Nat.mul_assoc c 2]
    rcases hu with hu | hu
    · rw [sumN_congr (G := fun _ => c * (24 * 2 ^ u - (12 * u + 26))) fun t _ => by rw [← hc]; exact (tcodes_odd (by omega) hu t).1 (by omega), sumN_const, ← Nat.mul_add, ← Nat.mul_add, ite_eq_left (by omega), show m / 2 = u by omega]
      congr 2; omega
    · rw [sumN_congr (G := fun t => c * if (t + m) % 2 = 1 then 30 * 2 ^ u - (12 * u + 30) else 38 * 2 ^ u - (12 * u + 34)) fun t _ => by rw [← hc]; exact (tcodes_even (by omega) hu t).1 (by omega), sumN_mul,
        show n = 2 * (3 * u + 2) by omega, sum_parity, ite_eq_right (by omega), show m / 2 = u by omega]
      generalize 3 * u + 2 = K
      have e5 : 30 * 2 ^ u - (12 * u + 30) + (38 * 2 ^ u - (12 * u + 34)) + 2 * (2 * m) = 2 * (2 * (17 * 2 ^ u - (2 * m + 13))) := by omega
      rw [Nat.mul_left_comm c K, Nat.mul_comm 2 K, Nat.mul_assoc K 2, Nat.mul_assoc K 2, ← Nat.mul_add, Nat.mul_left_comm 2 c, Nat.mul_left_comm 2 c, ← Nat.mul_add, e5]
  · intro hn
    have hN : N = 2 ^ (m - 2) * ((if m % 2 = 0 then 17 else 24) * 2 ^ (m / 2) - (5 * m + 17)) := hN.elim (fun h => by omega) fun h => h.2
    rw [length_sorted, hN]
    generalize hc : 2 ^ (m - 2) = c
    rcases hu with hu | hu
    · rw [sumN_congr (G := fun t => c * if (t + (m + 1)) % 2 = 1 then 15 * 2 ^ u - (10 * u + 15) else 19 * 2 ^ u - (10 * u + 19)) fun t _ => by rw [← hc]; exact (tcodes_even (u := u) (by omega) (by omega) t).2 (by omega), sumN_mul,
        show n = 2 * (3 * u + 1) by omega, sum_parity, ite_eq_left (by omega), show m / 2 = u by omega]
      generalize 3 * u + 1 = K
      have e5 : 15 * 2 ^ u - (10 * u + 15) + (19 * 2 ^ u - (10 * u + 19)) = 2 * (17 * 2 ^ u - (5 * m + 17)) := by omega
      rw [e5, Nat.mul_left_comm c K, Nat.mul_comm 2 K, Nat.mul_assoc K 2, Nat.mul_left_comm 2 c]
    · rw [sumN_congr (G := fun _ => c * (24 * 2 ^ u - (5 * m + 17))) fun t _ => by
          rw [← hc, (tcodes_odd (n := n) (u := u + 1) (by omega) (show m + 1 = 2 * (u + 1) by omega) t).2 (by omega), show m + 1 - 3 = m - 2 by omega, Nat.pow_succ 2 u]
          congr 1; omega, sumN_const, ite_eq_right (by omega), show m / 2 = u by omega]

/-! ## No drawing occurs twice -/
section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 2 ≤ m)
theorem mem_sorted {D : BookDrawing n 3} : D ∈ sortedList n δ σ ↔ ∃ t k, t < n ∧ k ∈ tcodes n δ t ∧ tdraw n δ σ t k = D := by
  unfold sortedList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, h1, h2⟩
    obtain ⟨k, h3, h4⟩ := List.mem_map.1 h2
    exact ⟨t, k, List.mem_range.1 h1, h3, h4⟩
  · rintro ⟨t, k, h1, h2, h3⟩
    exact ⟨t, List.mem_range.2 h1, List.mem_map.2 ⟨k, h2, h3⟩⟩
include hs hm
theorem sorted_pairwise : (sortedList n δ σ).Pairwise fun D D' => ¬ SamePages D D' := by
  refine List.pairwise_flatMap.2 ⟨fun t ht => ?_, ?_⟩
  · have ht := List.mem_range.1 ht
    exact List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun h1 h2 h3 h4 => h3 (tdraw_same hs hm ht ht h1 h2 h4).2) (nodup_tcodes t))
  · refine List.Pairwise.imp_of_mem (fun {t t'} h1 h2 h3 D h4 D' h5 h6 => ?_) (List.nodup_range (n := n))
    obtain ⟨k, k1, rfl⟩ := List.mem_map.1 h4
    obtain ⟨k', k2, rfl⟩ := List.mem_map.1 h5
    exact h3 (tdraw_same hs hm (List.mem_range.1 h1) (List.mem_range.1 h2) k1 k2 h6).1
end
section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1) (h0 : 0 < n)
theorem page_eq (b : Bool) : ∃ h : (if b then 0 else 1) < 3, (if b then (0 : Fin 3) else 1) = ⟨if b then 0 else 1, h⟩ := by cases b <;> exact ⟨by decide, rfl⟩
/-- the codes in the list and the conditions for the short diagonal -/
theorem moved_iff {a t u y : Nat} {k : TCode} (ha : a < n) (ht : t < 2 * n) (y1 : 2 ≤ y) (y2 : y ≤ m + 1) (h : 2 * (a + 2) + t = 2 * u * n + (m + y)) :
    k ∈ (tcodes n m t).filter (spotb n m y) ↔ Moved n m a t u k y (if k.Z n m (m + y) then 0 else 1) := by
  rw [List.mem_filter]
  unfold spotb
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨ha, ht, h1, h, ⟨y1, y2, decide_eq_true h2, fun h4 => ?_, fun h4 => ?_, rfl⟩⟩
    · rw [ite_eq_left h4] at h3
      show (!decide (2 * m + y ∈ k.W)) = false
      rw [h3]; rfl
    · rw [ite_eq_right (by omega)] at h3
      show (!k.X n m (m + y)) = false
      rw [h3]; rfl
  · intro M
    refine ⟨M.hk, of_decide_eq_true M.spot.right, ?_⟩
    by_cases h4 : y + 1 ≤ m
    · rw [ite_eq_left h4]
      have h5 : (!decide (2 * m + y ∈ k.W)) = false := M.spot.left h4
      simpa using h5
    · rw [ite_eq_right h4]
      have h5 : (!k.X n m (m + y)) = false := M.spot.zero (by omega)
      simpa using h5
include hm hn
theorem moved_data {a i : Nat} {k : TCode} (ha : a < n) (hi : i < m) (hk : k ∈ (tcodes n m (tpos n m a (i + 2))).filter (spotb n m (i + 2))) :
    ∃ u, ∃ hp : (if k.Z n m (m + (i + 2)) then 0 else 1) < 3, Moved n m a (tpos n m a (i + 2)) u k (i + 2) (if k.Z n m (m + (i + 2)) then 0 else 1) ∧
      shift h0 (tdraw n m true (tpos n m a (i + 2)) k) a (if k.Z n m (m + (i + 2)) then 0 else 1) = shift h0 (tdraw n m true (tpos n m a (i + 2)) k) a ⟨if k.Z n m (m + (i + 2)) then 0 else 1, hp⟩ := by
  obtain ⟨h1, u, h2⟩ := tpos_spec (n := n) (m := m) (a := a) (y := i + 2) (by omega) ha (by omega)
  obtain ⟨hp, h3⟩ := page_eq (k.Z n m (m + (i + 2)))
  exact ⟨u, hp, (moved_iff ha h1 (by omega) (by omega) h2).1 hk, by rw [h3]⟩
theorem moved_pairwise : (movedList n m h0).Pairwise fun D D' => ¬ SamePages D D' := by
  -- two elements of the list with the same pages
  have key : ∀ {a a' i i' k k'}, a < n → a' < n → i < m → i' < m → k ∈ (tcodes n m (tpos n m a (i + 2))).filter (spotb n m (i + 2)) → k' ∈ (tcodes n m (tpos n m a' (i' + 2))).filter (spotb n m (i' + 2)) →
      SamePages (shift h0 (tdraw n m true (tpos n m a (i + 2)) k) a (if k.Z n m (m + (i + 2)) then 0 else 1)) (shift h0 (tdraw n m true (tpos n m a' (i' + 2)) k') a' (if k'.Z n m (m + (i' + 2)) then 0 else 1)) → a = a' ∧ i = i' ∧ k = k' := by
    intro a a' i i' k k' h1 h2 h3 h4 h5 h6 h7
    obtain ⟨u, hp, M, e⟩ := moved_data hm hn h0 h1 h3 h5
    obtain ⟨u', hp', M', e'⟩ := moved_data hm hn h0 h2 h4 h6
    rw [e, e'] at h7
    have := M.same hm hn h0 hp M' hp' h7
    exact ⟨this.1, by omega, this.2.2.1⟩
  refine List.pairwise_flatMap.2 ⟨fun a ha => List.pairwise_flatMap.2 ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · exact List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun h1 h2 h3 h4 => h3 (key (List.mem_range.1 ha) (List.mem_range.1 ha) (List.mem_range.1 hi) (List.mem_range.1 hi) h1 h2 h4).2.2) ((nodup_tcodes _).filter _))
  · refine List.Pairwise.imp_of_mem (fun {i i'} h1 h2 h3 D h4 D' h5 h6 => ?_) (List.nodup_range (n := m))
    obtain ⟨k, k1, rfl⟩ := List.mem_map.1 h4
    obtain ⟨k', k2, rfl⟩ := List.mem_map.1 h5
    exact h3 (key (List.mem_range.1 ha) (List.mem_range.1 ha) (List.mem_range.1 h1) (List.mem_range.1 h2) k1 k2 h6).2.1
  · refine List.Pairwise.imp_of_mem (fun {a a'} h1 h2 h3 D h4 D' h5 h6 => ?_) (List.nodup_range (n := n))
    obtain ⟨i, i1, h4⟩ := List.mem_flatMap.1 h4
    obtain ⟨i', i2, h5⟩ := List.mem_flatMap.1 h5
    obtain ⟨k, k1, rfl⟩ := List.mem_map.1 h4
    obtain ⟨k', k2, rfl⟩ := List.mem_map.1 h5
    exact h3 (key (List.mem_range.1 h1) (List.mem_range.1 h2) (List.mem_range.1 i1) (List.mem_range.1 i2) k1 k2 h6).1
theorem mem_moved {D : BookDrawing n 3} : D ∈ movedList n m h0 ↔ ∃ a t u k y p, ∃ hp : p < 3, Moved n m a t u k y p ∧ shift h0 (tdraw n m true t k) a ⟨p, hp⟩ = D := by
  unfold movedList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, h1, h2⟩
    obtain ⟨i, h3, h4⟩ := List.mem_flatMap.1 h2
    obtain ⟨k, h5, h6⟩ := List.mem_map.1 h4
    obtain ⟨u, hp, M, e⟩ := moved_data hm hn h0 (List.mem_range.1 h1) (List.mem_range.1 h3) h5
    exact ⟨a, _, u, k, _, _, hp, M, e.symm.trans h6⟩
  · rintro ⟨a, t, u, k, y, p, hp, M, h⟩
    have y1 := M.spot.lo; have y2 := M.spot.hi
    obtain ⟨i, rfl⟩ : ∃ i, y = i + 2 := ⟨y - 2, by omega⟩
    have ht := tpos_unique (by omega) M.ha (by omega) M.ht M.pos
    have hp' := M.spot.page
    subst hp'
    refine ⟨a, List.mem_range.2 M.ha, List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_map.2 ⟨k, ?_, ?_⟩⟩⟩
    · rw [← ht]; exact (moved_iff M.ha M.ht (by omega) (by omega) M.pos).2 M
    · rw [← ht, ← h]
      obtain ⟨_, e⟩ := page_eq (k.Z n m (m + (i + 2)))
      rw [e]
end

/-- drawings with the same pages differ by a permutation of the pages, if all pages occur -/
theorem SamePages.exists_perm {n m : Nat} (h0 : 0 < n) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n) {D D' : BookDrawing n 3} (C : Colouring (D.col h0) (D.leaf h0) n 3 m) (h : SamePages D D') :
    ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j) := by
  -- all pages occur
  have ex : ∀ q : Fin 3, ∃ x : Nat × Nat, x.1 + 2 ≤ x.2 ∧ x.2 + 2 ≤ x.1 + n ∧ D.col h0 x.1 x.2 = q.val := by
    intro q
    obtain ⟨_, ge⟩ := poles h0 hm hn C Perm3.id (D.col_lt h0 (0 + 1) (0 + 3)) rfl (f := fun j => D.col h0 (0 + 2) (0 + 2 + j)) fun j _ _ => ⟨D.col_lt h0 _ _, rfl⟩
    by_cases e : q.val = D.col h0 (0 + 1) (0 + 3)
    · exact ⟨(0 + 1, 0 + 3), by omega, by omega, e.symm⟩
    · obtain ⟨j, j1, j2, j3⟩ := dg_pos (by omega) (show dg (fun j => D.col h0 (0 + 2) (0 + 2 + j)) n q.val ≠ 0 by have := ge q.val q.isLt e; omega)
      exact ⟨(0 + 2, 0 + 2 + j), by omega, by omega, j3⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice ex
  refine ⟨fun q => ⟨D'.col h0 (g q).1 (g q).2, D'.col_lt h0 _ _⟩, fun p q e => ?_, fun i j a1 a2 => Fin.ext ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hg p
    obtain ⟨q1, q2, q3⟩ := hg q
    have := (h.col h0 p1 p2 q1 q2).2 (congrArg Fin.val e)
    exact Fin.ext (by rw [← p3, ← q3]; exact this)
  · obtain ⟨p1, p2, p3⟩ := hg (D.page i j)
    show (D'.page i j).val = D'.col h0 (g (D.page i j)).1 (g (D.page i j)).2
    rw [← D'.col_val h0 i j]
    exact (h.col h0 a1 a2 p1 p2).1 (by rw [p3, D.col_val])

theorem three_pages_count {n m N : Nat} (hm : 3 ≤ m)
    (hN : (n = 3 * m + 1 ∧ N = 2 ^ (m - 2) * ((if m % 2 = 0 then 12 else 17) * 2 ^ (m / 2) - (2 * m + 13))) ∨ (n = 3 * m + 2 ∧ N = 2 ^ (m - 2) * ((if m % 2 = 0 then 17 else 24) * 2 ^ (m / 2) - (5 * m + 17))))
    (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j)) :
    ∃ f : Fin (n * N) → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := by
  have h0 : 0 < n := by omega
  have key : ∃ f : Fin (n * N) → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, SamePages (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, SamePages D (f a) := by
    have len := total_length hm h0 hN
    rcases hN with ⟨hn, _⟩ | ⟨hn, _⟩
    · have hs : (true = true ∧ n = 3 * m + 1 ∧ m = m) ∨ (true = false ∧ n = 3 * m + 2 ∧ m = m + 1) := Or.inl ⟨rfl, hn, rfl⟩
      refine fun_of_list (sortedList n m true ++ movedList n m h0) (by rw [List.length_append]; exact len.1 hn) (fun D hD => ?_) (List.pairwise_append.2 ⟨sorted_pairwise hs (by omega), moved_pairwise hm hn h0, fun D hD D' hD' h => ?_⟩) fun D d1 d2 => ?_
      · rcases List.mem_append.1 hD with hD | hD
        · obtain ⟨t, k, _, h2, rfl⟩ := mem_sorted.1 hD
          exact ⟨fun _ => rfl, tdraw_optimal hs (by omega) h2⟩
        · obtain ⟨a, t, u, k, y, p, hp, M, rfl⟩ := (mem_moved hm hn h0).1 hD
          exact ⟨fun _ => rfl, M.optimal hm hn h0 hp⟩
      · obtain ⟨t, k, _, h2, rfl⟩ := mem_sorted.1 hD
        obtain ⟨a, t, u, k, y, p, hp, M, rfl⟩ := (mem_moved hm hn h0).1 hD'
        exact M.loose hm hn h0 hp ((h.tidy h0 (by omega) a).1 (tdraw_tidy hm hn h0 _ h2 a))
      · rcases three_cases hs hm h0 d1 d2 with ⟨t, k, h1, h2, h3⟩ | ⟨_, a, t, u, k, y, p, hp, M, h3⟩
        · exact ⟨_, List.mem_append.2 (Or.inl (mem_sorted.2 ⟨t, k, h1, h2, rfl⟩)), h3⟩
        · exact ⟨_, List.mem_append.2 (Or.inr ((mem_moved hm hn h0).2 ⟨a, t, u, k, y, p, hp, M, rfl⟩)), h3⟩
    · have hs : (false = true ∧ n = 3 * m + 1 ∧ m + 1 = m) ∨ (false = false ∧ n = 3 * m + 2 ∧ m + 1 = m + 1) := Or.inr ⟨rfl, hn, rfl⟩
      refine fun_of_list (sortedList n (m + 1) false) (len.2 hn) (fun D hD => ?_) (sorted_pairwise hs (by omega)) fun D d1 d2 => ?_
      · obtain ⟨t, k, _, h2, rfl⟩ := mem_sorted.1 hD
        exact ⟨fun _ => rfl, tdraw_optimal hs (by omega) h2⟩
      · rcases three_cases hs hm h0 d1 d2 with ⟨t, k, h1, h2, h3⟩ | ⟨h, _⟩
        · exact ⟨_, mem_sorted.2 ⟨t, k, h1, h2, rfl⟩, h3⟩
        · exact absurd h (by decide)
  obtain ⟨f, f1, f2, f3⟩ := key
  refine ⟨f, f1, fun a b h => f2 a b ?_, fun D d1 d2 => ?_⟩
  · obtain ⟨π, h1, h2⟩ := (hS _ _).1 h
    intro i j x y a1 a2 a3 a4
    rw [h2 i j a1 a2, h2 x y a3 a4]
    exact ⟨fun e => by rw [e], fun e => h1 _ _ e⟩
  · obtain ⟨a, h⟩ := f3 D d1 d2
    refine ⟨a, (hS _ _).2 (h.symm.exists_perm (m := m) h0 hm (by omega) ?_)⟩
    exact (optimal_iff_colouring (k := 3) (by decide) (by omega) (by omega) (by omega) _ (f1 a).1 h0).1 (f1 a).2

/-- two forms of the number of drawings -/
theorem count_form {n m N : Nat} (hm : 3 ≤ m) (hn : n = 3 * m + 1 ∨ n = 3 * m + 2)
    (hN : N + (if n % 3 = 1 then 2 * m + 13 else 5 * m + 17) * 2 ^ (m - 2) = if n % 2 = 1 then 3 * 2 ^ ((n - 1) / 2) else 17 * 2 ^ ((n - 6) / 2)) :
    (n = 3 * m + 1 ∧ N = 2 ^ (m - 2) * ((if m % 2 = 0 then 12 else 17) * 2 ^ (m / 2) - (2 * m + 13))) ∨ (n = 3 * m + 2 ∧ N = 2 ^ (m - 2) * ((if m % 2 = 0 then 17 else 24) * 2 ^ (m / 2) - (5 * m + 17))) := by
  -- the power of `2` in the number `a`
  have pw : ∀ e, e = m - 2 + m / 2 → 2 ^ e = 2 ^ (m - 2) * 2 ^ (m / 2) := fun e he => by rw [he, Nat.pow_add]
  have fin : ∀ {a b : Nat}, N + b * 2 ^ (m - 2) = a * (2 ^ (m - 2) * 2 ^ (m / 2)) → N = 2 ^ (m - 2) * (a * 2 ^ (m / 2) - b) := fun {a b} h => by
    rw [Nat.mul_sub, Nat.mul_left_comm (2 ^ (m - 2)) a, Nat.mul_comm (2 ^ (m - 2)) b]; omega
  rcases hn with hn | hn
  · left; refine ⟨hn, fin ?_⟩
    rw [ite_eq_left (by omega)] at hN
    rw [hN]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [ite_eq_left (by omega), ite_eq_left h, show (n - 1) / 2 = m - 2 + m / 2 + 2 by omega, Nat.pow_add, pw _ rfl]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), pw _ (by omega)]
  · right; refine ⟨hn, fin ?_⟩
    rw [ite_eq_right (by omega)] at hN
    rw [hN]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, pw _ (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), show (n - 1) / 2 = m - 2 + m / 2 + 3 by omega, Nat.pow_add, pw _ rfl]; omega

/-- Three pages and `n ≥ 10` vertices, where `3` does not divide `n`. With `m = ⌊(n - 1) / 3⌋` and `a = 3 * 2 ^ ((n - 1) / 2)` for odd `n` and `a = 17 * 2 ^ ((n - 6) / 2)` for even `n`, let `N = a - (2 m + 13) 2 ^ (m - 2)` if `n = 3 m + 1` and `N = a - (5 m + 17) 2 ^ (m - 2)` if `n = 3 m + 2`.
Then there are exactly `n N` drawings of `K_n` with the vertices `0, …, n - 1` in this order and with the least possible number of crossings.
Here `S D D'` means that `D` and `D'` are the same drawing up to a permutation of the pages, if edges between consecutive vertices on the circle are not considered. -/
theorem optimal_drawings_three_pages_count {n m N : Nat} (hn : 10 ≤ n) (hd : ¬ 3 ∣ n) (hm : m = (n - 1) / 3)
    (hN : N + (if n % 3 = 1 then 2 * m + 13 else 5 * m + 17) * 2 ^ (m - 2) = if n % 2 = 1 then 3 * 2 ^ ((n - 1) / 2) else 17 * 2 ^ ((n - 6) / 2))
    (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j)) :
    ∃ f : Fin (n * N) → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D :=
  three_pages_count (by omega) (count_form (by omega) (by omega) hN) S hS

end KPageCrossing
