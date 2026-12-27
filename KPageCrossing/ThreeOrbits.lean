import KPageCrossing.ThreeCount
import KPageCrossing.ThreeEven2
/-! Three pages and `n ≥ 10` vertices, where `n` is not divisible by `3`: the number of all drawings with the least possible number of crossings, up to rotations, reflections and permutations of the pages. -/
namespace KPageCrossing

theorem Sm_flatMap {α β : Type} (f : α → List β) (F : β → Nat) : ∀ L : List α, Sm (L.flatMap f) F = Sm L fun x => Sm (f x) F
  | [] => rfl
  | x :: L => by rw [List.flatMap_cons, Sm_append, Sm_flatMap f F L, Sm_cons]
theorem Sm_range (f : Nat → Nat) : ∀ K, Sm (List.range K) f = sumN K f
  | 0 => rfl
  | K + 1 => by rw [List.range_succ, Sm_append, Sm_range f K, Sm_cons]; rfl
theorem sum_pairs {E : Nat → Nat} {T : Nat} (h : ∀ t, E t + E (t + 1) = T) : ∀ K, sumN (2 * K) E = K * T
  | 0 => by rw [Nat.zero_mul]; rfl
  | K + 1 => by
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega]
    simp only [sumN]
    rw [sum_pairs h K, Nat.add_mul, Nat.one_mul, ← h (2 * K)]; omega

/-- the number of codes at the position `t` that belong to drawings with a symmetry -/
def symc (n δ t : Nat) : Nat := if n % 2 = 1 then Sm (tcodes n δ t) (fun k => if MirrO n δ t k then 1 else 0) else
  (Sm (tcodes n δ t) fun k => if HalfC n k then 1 else 0) + (Sm (tcodes n δ t) fun k => if MirrW n δ t k then 1 else 0) + Sm (tcodes n δ t) fun k => if MirrY n δ t k then 1 else 0

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 3 ≤ m) (h0 : 0 < n)
include hs hm
theorem sorted_maps : (Sm (sortedList n δ σ) fun D => rots h0 D D + refs h0 D D) = (sortedList n δ σ).length + sumN n fun t => symc n δ t := by
  unfold sortedList
  rw [length_range, Sm_flatMap, Sm_range, ← sumN_add]
  refine sumN_congr fun t ht => ?_
  rw [Sm_map, List.length_map]
  have e : (tcodes n δ t).length = Sm (tcodes n δ t) fun _ => 1 := by rw [Sm_const, Nat.mul_one]
  rw [e]
  unfold symc
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_eq_right (by omega), ← Sm_add, ← Sm_add, ← Sm_add]
    refine Sm_congr fun k hk => ?_
    rw [rots_code hs (by omega) h0 ht hk, refs_code_even hs (by omega) h0 ht hk h]
    simp only [h, true_and]
    omega
  · rw [ite_eq_left h, ← Sm_add]
    refine Sm_congr fun k hk => ?_
    rw [rots_code hs (by omega) h0 ht hk, refs_code_odd hs (by omega) h0 ht hk h, ite_eq_right (by omega)]
/-- the number of codes with symmetries at all positions -/
theorem symc_odd (hn : n % 2 = 1) : (sumN n fun t => symc n δ t) = n * 2 ^ ((m - 1) / 2) := by
  rw [sumN_congr (G := fun _ => 2 ^ ((m - 1) / 2)) fun t _ => ?_, sumN_const]
  unfold symc
  rw [ite_eq_left hn, count_odd (by omega) (by omega) (by omega) hn t]
  congr 1; omega
theorem symc_even {h : Nat} (hn : n = 2 * h) : (sumN n fun t => symc n δ t) + h * ((if n % 3 = 1 then 8 else 7) * 2 ^ (m / 2)) = h * (3 * 2 ^ (n / 4) + 4 * 2 ^ ((n - 2) / 4)) := by
  obtain ⟨q, hq⟩ : ∃ q, m / 2 = q := ⟨_, rfl⟩
  have hδ : δ = 2 * q + 1 := by omega
  have key : ∀ t, symc n δ t + symc n δ (t + 1) + (if n % 3 = 1 then 8 else 7) * 2 ^ (m / 2) = 3 * 2 ^ (n / 4) + 4 * 2 ^ ((n - 2) / 4) := by
    intro t
    have e := even_two hn hδ (by omega) (by omega) (by omega) t (by omega)
    unfold symc
    have c : (if n % 3 = 1 then 8 else 7) = h + 6 - 3 * q := by
      by_cases c : n % 3 = 1
      · rw [ite_eq_left c]; omega
      · rw [ite_eq_right c]; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hq, Nat.mul_comm _ (2 ^ q), c, e, show n / 4 = h / 2 by omega, show (n - 2) / 4 = (h - 1) / 2 by omega]
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, symc n δ t + symc n δ (t + 1) = T := ⟨symc n δ 0 + symc n δ (0 + 1), fun t => by have := key t; have := key 0; omega⟩
  have := sum_pairs hT h
  rw [← hn] at this
  rw [this, ← Nat.mul_add, ← hT 0, key 0]
end

section
variable {n m : Nat} (hm : 3 ≤ m) (h0 : 0 < n) (hn : n = 3 * m + 1 ∨ n = 3 * m + 2)
include hm h0 hn
/-- a list of all drawings and the sum of the numbers of their symmetries -/
theorem three_list : ∃ L : List (BookDrawing n 3), (∀ D, D ∈ L → (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n 3 (crossings D)) ∧ (L.Pairwise fun D D' => ¬ SamePages D D') ∧
    (∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n 3 (crossings D) → ∃ D', D' ∈ L ∧ SamePages D D') ∧
    L.length = (if n = 3 * m + 1 then (sortedList n m true).length + (movedList n m h0).length else (sortedList n (m + 1) false).length) ∧
    (Sm L fun D => rots h0 D D + refs h0 D D) = L.length + sumN n fun t => symc n (if n = 3 * m + 1 then m else m + 1) t := by
  rcases hn with hn | hn
  · have hs : (true = true ∧ n = 3 * m + 1 ∧ m = m) ∨ (true = false ∧ n = 3 * m + 2 ∧ m = m + 1) := Or.inl ⟨rfl, hn, rfl⟩
    refine ⟨sortedList n m true ++ movedList n m h0, fun D hD => ?_, List.pairwise_append.2 ⟨sorted_pairwise hs (by omega), moved_pairwise hm hn h0, fun D hD D' hD' h => ?_⟩, fun D ⟨d1, d2⟩ => ?_, by rw [ite_eq_left hn, List.length_append], ?_⟩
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
    · rw [Sm_append, List.length_append, sorted_maps hs hm h0, ite_eq_left hn, Sm_congr (L := movedList n m h0) (g := fun _ => 1) fun D hD => ?_, Sm_const, Nat.mul_one]
      · omega
      · obtain ⟨a, t, u, k, y, p, hp, M, rfl⟩ := (mem_moved hm hn h0).1 hD
        rw [rots_moved hm hn h0 M hp, refs_moved hm hn h0 M hp]
  · have hs : (false = true ∧ n = 3 * m + 1 ∧ m + 1 = m) ∨ (false = false ∧ n = 3 * m + 2 ∧ m + 1 = m + 1) := Or.inr ⟨rfl, hn, rfl⟩
    refine ⟨sortedList n (m + 1) false, fun D hD => ?_, sorted_pairwise hs (by omega), fun D ⟨d1, d2⟩ => ?_, by rw [ite_eq_right (by omega)], by rw [ite_eq_right (by omega)]; exact sorted_maps hs hm h0⟩
    · obtain ⟨t, k, _, h2, rfl⟩ := mem_sorted.1 hD
      exact ⟨fun _ => rfl, tdraw_optimal hs (by omega) h2⟩
    · rcases three_cases hs hm h0 d1 d2 with ⟨t, k, h1, h2, h3⟩ | ⟨h, _⟩
      · exact ⟨_, mem_sorted.2 ⟨t, k, h1, h2, rfl⟩, h3⟩
      · exact absurd h (by decide)
end
theorem maps_symm {n k : Nat} (h0 : 0 < n) {D D' : BookDrawing n k} (h : rots h0 D D' + refs h0 D D' ≠ 0) : rots h0 D' D + refs h0 D' D ≠ 0 := by
  rcases (by omega : rots h0 D D' ≠ 0 ∨ refs h0 D D' ≠ 0) with h1 | h1
  · obtain ⟨a, ha, h2⟩ := cntN_pos.1 h1
    have : rots h0 D' D ≠ 0 := cntN_pos.2 ⟨(n - a) % n, Nat.mod_lt _ h0, by
      have e : turn h0 ((n - a) % n) = turn h0 (n - a) := funext fun i => Fin.ext (Nat.add_mod_mod _ _ _)
      rw [e]; exact symm_turn h0 ha h2⟩
    omega
  · obtain ⟨s, hs, h2⟩ := cntN_pos.1 h1
    have : refs h0 D' D ≠ 0 := cntN_pos.2 ⟨s, hs, symm_mirr h0 hs h2⟩
    omega

/-- One drawing for every orbit, as a function. Here `L` is a list of all drawings, and drawings with the same pages differ by a permutation of the pages. -/
theorem fun_of_orbits {n M : Nat} (h0 : 0 < n) {L R : List (BookDrawing n 3)} (l1 : ∀ D, D ∈ L → (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n 3 (crossings D))
    (l3 : ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ D', D' ∈ L ∧ SamePages D D')
    (r1 : ∀ D, D ∈ R → D ∈ L) (r2 : R.Pairwise fun D D' => rots h0 D D' + refs h0 D D' = 0) (r3 : ∀ D, D ∈ L → ∃ D', D' ∈ R ∧ rots h0 D' D + refs h0 D' D ≠ 0) (len : R.length = M)
    (perm : ∀ {D D' : BookDrawing n 3}, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → SamePages D D' →
      ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j))
    (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 3 → Fin 3), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin M → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := by
  have s1 : ∀ {D D' : BookDrawing n 3}, S D D' → rots h0 D D' + refs h0 D D' ≠ 0 := by
    intro D D' h
    obtain ⟨σ, π, g1, g2, g3⟩ := (hS D D').1 h
    have same : SamePages D (D'.pull σ) := fun i j x y a1 a2 a3 a4 => by
      show _ ↔ D'.page (σ i) (σ j) = D'.page (σ x) (σ y)
      rw [g3 i j a1 a2, g3 x y a3 a4]
      exact ⟨fun e => by rw [e], fun e => g2 _ _ e⟩
    rcases g1 with ⟨s, hs⟩ | ⟨s, hs⟩
    · have : σ = turn h0 (s % n) := funext fun i => Fin.ext (by rw [hs i]; exact (Nat.add_mod_mod _ _ _).symm)
      have : rots h0 D D' ≠ 0 := cntN_pos.2 ⟨s % n, Nat.mod_lt _ h0, by rw [← this]; exact same⟩
      omega
    · have lt : s < n := by rw [← hs ⟨0, h0⟩]; exact Nat.mod_lt _ h0
      have : σ = mirr h0 s := funext fun i => Fin.ext (by
        show _ = (s + (n - i.val)) % n
        rw [← Nat.mod_eq_of_lt (σ i).isLt]
        refine cancel_mod (s := i.val) ?_
        have := i.isLt
        rw [hs i, show s + (n - i.val) + i.val = s + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt lt])
      have : refs h0 D D' ≠ 0 := cntN_pos.2 ⟨s, lt, by rw [← this]; exact same⟩
      omega
  have s2 : ∀ {D D' : BookDrawing n 3} {σ : Fin n → Fin n}, (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n 3 (crossings D) → ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) → SamePages D (D'.pull σ) → S D D' := by
    intro D D' σ h1 h2 h4
    obtain ⟨π, g1, g2⟩ := perm h1.1 h1.2 h4
    exact (hS D D').2 ⟨σ, π, h2, g1, g2⟩
  subst len
  refine ⟨fun a => R[a.val], fun a => l1 _ (r1 _ (List.getElem_mem a.isLt)), fun a b h => ?_, fun D d1 d2 => ?_⟩
  · have h4 := List.pairwise_iff_getElem.1 r2
    rcases Nat.lt_trichotomy a.val b.val with h5 | h5 | h5
    · exact absurd (h4 _ _ a.isLt b.isLt h5) (s1 h)
    · exact Fin.ext h5
    · exact absurd (h4 _ _ b.isLt a.isLt h5) (maps_symm h0 (s1 h))
  · obtain ⟨D', e1, e2⟩ := l3 D d1 d2
    obtain ⟨D'', e3, e4⟩ := r3 D' e1
    obtain ⟨i, h6, h7⟩ := List.getElem_of_mem e3
    refine ⟨⟨i, h6⟩, ?_⟩
    show S R[i] D
    rw [h7]
    have g := l1 _ (r1 _ e3)
    rcases (by omega : rots h0 D'' D' ≠ 0 ∨ refs h0 D'' D' ≠ 0) with e5 | e5
    · obtain ⟨a, _, e6⟩ := cntN_pos.1 e5
      exact s2 g (Or.inl ⟨a, fun _ => rfl⟩) (e6.trans (e2.symm.pull (turn_dih h0 a)))
    · obtain ⟨a, ha, e6⟩ := cntN_pos.1 e5
      refine s2 g (Or.inr ⟨a, fun i => ?_⟩) (e6.trans (e2.symm.pull (mirr_dih h0 a)))
      show ((a + (n - i.val)) % n + i.val) % n = a
      have := i.isLt
      rw [Nat.mod_add_mod, show a + (n - i.val) + i.val = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- `optimal_drawings_three_pages_count_symmetry` for `n ≥ 10` -/
theorem three_pages_count_symmetry {n m N N' M : Nat} (hn : 10 ≤ n) (hd : ¬ 3 ∣ n) (hm : m = (n - 1) / 3)
    (hN : N + (if n % 3 = 1 then 2 * m + 13 else 5 * m + 17) * 2 ^ (m - 2) = if n % 2 = 1 then 3 * 2 ^ ((n - 1) / 2) else 17 * 2 ^ ((n - 6) / 2))
    (hN' : if n % 2 = 1 then N' = 2 ^ ((m - 1) / 2) else 2 * N' + (if n % 3 = 1 then 8 else 7) * 2 ^ (m / 2) = 3 * 2 ^ (n / 4) + 4 * 2 ^ ((n - 2) / 4))
    (hM : 2 * M = N + N') (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 3 → Fin 3), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin M → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := by
  have h0 : 0 < n := by omega
  have h3 : 3 ≤ m := by omega
  have hc : n = 3 * m + 1 ∨ n = 3 * m + 2 := by omega
  have col : ∀ {D : BookDrawing n 3}, (∀ i, D.pos i = i.val) → (IsCrossingNumber n 3 (crossings D) ↔ Colouring (D.col h0) (D.leaf h0) n 3 m) := fun hD =>
    optimal_iff_colouring (k := 3) (by decide) (by omega) hm (by omega) _ hD h0
  obtain ⟨L, l1, l2, l3, l4, l5⟩ := three_list h3 h0 hc
  obtain ⟨R, r1, r2, r3, r4⟩ := drawing_orbits h0 (G := fun D => (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n 3 (crossings D)) (L := L)
    (fun D a h => ⟨fun _ => rfl, (col fun _ => rfl).2 (pull_turn_colouring D h0 ((col h.1).1 h.2))⟩) (fun D s h => ⟨fun _ => rfl, (col fun _ => rfl).2 (pull_mirr_colouring D h0 ((col h.1).1 h.2))⟩) l1 l2 l3
  -- the number of orbits
  have len : R.length = M := by
    have t := total_length h3 h0 (count_form h3 hc hN)
    have l6 : L.length = n * N := by
      rw [l4]
      rcases hc with hc | hc
      · rw [ite_eq_left hc]; exact t.1 hc
      · rw [ite_eq_right (by omega)]; exact t.2 hc
    rw [l5, l6] at r4
    have hs : ∃ δ σ, (if n = 3 * m + 1 then m else m + 1) = δ ∧ ((σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) := by
      rcases hc with hc | hc
      · exact ⟨m, true, ite_eq_left hc, Or.inl ⟨rfl, hc, rfl⟩⟩
      · exact ⟨m + 1, false, ite_eq_right (by omega), Or.inr ⟨rfl, hc, rfl⟩⟩
    obtain ⟨δ, σ, e, hs⟩ := hs
    rw [e] at r4
    generalize R.length = r at r4 ⊢
    rcases Nat.mod_two_eq_zero_or_one n with c | c
    · rw [ite_eq_right (by omega)] at hN'
      obtain ⟨h, hh⟩ : ∃ h, n = 2 * h := ⟨n / 2, by omega⟩
      have x := symc_even hs h3 hh
      rw [← hN', Nat.mul_add] at x
      have x : (sumN n fun t => symc n δ t) = h * (2 * N') := by omega
      rw [x, hh, Nat.mul_comm 2 h, Nat.mul_assoc h 2 N, ← Nat.mul_add, ← Nat.mul_add, ← hM, Nat.mul_comm 2 (h * 2), Nat.mul_assoc, Nat.mul_assoc] at r4
      have := Nat.eq_of_mul_eq_mul_left (by omega) r4
      omega
    · rw [ite_eq_left c] at hN'
      rw [symc_odd hs h3 c, ← hN', ← Nat.mul_add, ← hM, Nat.mul_comm 2 n, Nat.mul_assoc] at r4
      have := Nat.eq_of_mul_eq_mul_left h0 r4
      omega
  exact fun_of_orbits h0 l1 (fun D d1 d2 => l3 D ⟨d1, d2⟩) (fun D h => r1.subset h) r2 r3 len (fun h1 h2 h => h.exists_perm h0 h3 (by omega) ((col h1).1 h2)) S hS
end KPageCrossing
