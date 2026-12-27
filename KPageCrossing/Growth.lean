import KPageCrossing.SplitMany
/-! For fixed `k ≥ 3`, the number of drawings of `K_n` with the least possible number of crossings is `n * 2 ^ (r * n / 2)` up to a factor that is bounded in terms of `k`, where `r` is the distance from `n` to the nearest multiple of `k`. -/
namespace KPageCrossing

section
variable {n k m r δ : Nat} (hS : stt m r δ k = n) (hk : 1 ≤ k) (hr : 2 * r ≤ k) (hm : 1 ≤ m) (hn : 5 ≤ n) (h0 : 0 < n)
omit hm hn hS hk hr in
include h0 in
/-- a class before the shift -/
theorem unshift (τ : Nat) {c : Nat} (hc : c < n) : ∃ c', c' < n ∧ ∀ y, y % n = c' → (y + τ) % n = c := by
  refine ⟨(c + (n - τ % n)) % n, Nat.mod_lt _ h0, fun y hy => ?_⟩
  have h1 := Nat.mod_lt τ h0
  rw [← Nat.mod_add_mod, hy, Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.add_assoc, show n - τ % n + τ % n = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
include hm hn
/-- different numbers belong to different drawings with the same first class -/
theorem split_inj {τ x x' : Nat} (hx : x < 2 ^ (r * ((n - 3) / 2))) (hx' : x' < 2 ^ (r * ((n - 3) / 2))) (h : SamePages (split hS hk hr h0 τ x) (split hS hk hr h0 τ x')) : x = x' := by
  generalize hu : (n - 3) / 2 = u at *
  have hu0 : 0 < u := by omega
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases Nat.lt_or_ge i (r * u) with h1 | h1
  · -- the divided class and the length for the bit `i`
    have q1 : i / u < r := (Nat.div_lt_iff_lt_mul hu0).2 h1
    have q2 := Nat.mod_lt i hu0
    have q3 := Nat.div_add_mod i u
    have s1 : stt m r δ (2 * (i / u) + 1) = stt m r δ (2 * (i / u)) + m + ept r δ (2 * (i / u)) := rfl
    have s2 : ept r δ (2 * (i / u)) = 1 := by unfold ept; rw [ite_eq_left (by omega)]; omega
    have s3 : stt m r δ (2 * (i / u) + 1) ≤ n := by rw [← hS]; exact stt_mono m r δ (by omega)
    generalize hp : 2 * (i / u) = p at *
    obtain ⟨c, c1, c2⟩ := unshift (n := n) h0 τ (c := stt m r δ p + m) (by omega)
    obtain ⟨c', c1', c2'⟩ := unshift (n := n) h0 τ (c := stt m r δ p) (by omega)
    obtain ⟨a, b, a1, a2, a3, a4, a5⟩ := exists_lenc (n := n) (c := c) (l := 2 + 2 * (i % u) + c % 2) c1 (by omega) (by omega) (by omega)
    obtain ⟨y, z, b1, b2, b3, b4, b5⟩ := exists_lenc (n := n) (c := c') (l := 2 + c' % 2) c1' (by omega) (by omega) (by omega)
    -- the bits
    have bit : ∀ x, bitx n x p (2 + 2 * (i % u) + c % 2) = x.testBit i := fun x => by
      unfold bitx
      rw [hu, show (2 + 2 * (i % u) + c % 2 - 2) / 2 = i % u by omega, decide_eq_true q2, Bool.true_and, show p / 2 = i / u by omega, Nat.mul_comm, q3]
    have pab : ∀ x, ((split hS hk hr h0 τ x).page ⟨a, by omega⟩ ⟨b, a2⟩).val = if x.testBit i = true then p + 1 else p := fun x => by
      show pgx n k m r δ x ((a + b + τ) % n) (lenc n a b) = _
      rw [c2 _ a4, a5, pgx_divided hS hk x hr (by omega) (by omega), bit]
    have pyz : ∀ x, ((split hS hk hr h0 τ x).page ⟨y, by omega⟩ ⟨z, b2⟩).val = p := fun x => by
      show pgx n k m r δ x ((y + z + τ) % n) (lenc n y z) = _
      rw [c2' _ b4, pgx_whole hS hk x (p := p) (by omega) (Nat.le_refl _) (by omega)]
    have eq : ∀ x, (split hS hk hr h0 τ x).page ⟨a, by omega⟩ ⟨b, a2⟩ = (split hS hk hr h0 τ x).page ⟨y, by omega⟩ ⟨z, b2⟩ ↔ x.testBit i = false := fun x => by
      have c1 := pab x
      have c2 := pyz x
      constructor
      · intro e
        rw [e, c2] at c1
        cases hb : x.testBit i
        · rfl
        · rw [hb, ite_eq_left rfl] at c1; omega
      · intro e
        rw [e, ite_eq_right (by decide)] at c1
        exact Fin.ext (c1.trans c2.symm)
    have c := h ⟨a, by omega⟩ ⟨b, a2⟩ ⟨y, by omega⟩ ⟨z, b2⟩ a1 a3 b1 b3
    rw [eq, eq] at c
    cases hx1 : x.testBit i <;> cases hx2 : x'.testBit i <;> simp [hx1, hx2] at c ⊢
  · have h2 : 2 ^ (r * u) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx h2), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx' h2)]
end

section
variable {n k m r δ : Nat} (hS : stt m r δ k = n) (hk : 1 ≤ k) (hr : 2 * r ≤ k) (hm : 2 ≤ m) (hδ : δ ≤ 1) (hn : 2 * m + 1 ≤ n) (h0 : 0 < n)
/-- the class with the position `t` behind the first class, for the shift `τ` -/
def clsAt (n τ t : Nat) : Nat := (t + (n - τ % n)) % n
include h0 in
theorem clsAt_spec (τ : Nat) {t y : Nat} (ht : t < n) (h : y % n = clsAt n τ t) : (y + τ) % n = t := by
  have h1 := Nat.mod_lt τ h0
  unfold clsAt at h
  rw [← Nat.mod_add_mod, h, Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.add_assoc, show n - τ % n + τ % n = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
include hS hk hr hm hδ
/-- If a class that is a class of the first page for the shift `τ'` lies on the page of the first class for the shift `τ`, then it is one of the first `m + 1` classes for this shift. -/
theorem shift_near {D : BookDrawing n k} {τ τ' x x' : Nat} (h : SamePages (split hS hk hr h0 τ x) D) (h' : SamePages (split hS hk hr h0 τ' x') D) {i j i' j' : Fin n} (g1 : i.val + 2 ≤ j.val) (g2 : j.val + 2 ≤ i.val + n) (g1' : i'.val + 2 ≤ j'.val) (g2' : j'.val + 2 ≤ i'.val + n)
    (e : (i.val + j.val + τ) % n = 0) (e' : (i'.val + j'.val + τ') % n = 0) (p : D.page i j = D.page i' j') {a b : Fin n} (f1 : a.val + 2 ≤ b.val) (f2 : b.val + 2 ≤ a.val + n) (f : (a.val + b.val + τ') % n < m) : (a.val + b.val + τ) % n ≤ m := by
  have zero : ∀ τ x (i j : Fin n), (i.val + j.val + τ) % n < m → ((split hS hk hr h0 τ x).page i j).val = 0 := fun τ x i j h => pgx_whole hS hk x (p := 0) (by omega) (Nat.zero_le _) (by show _ < 0 + m; omega)
  have q1 : (split hS hk hr h0 τ' x').page a b = (split hS hk hr h0 τ' x').page i' j' := Fin.ext ((zero τ' x' a b f).trans (zero τ' x' i' j' (by omega)).symm)
  have q2 : D.page a b = D.page i j := ((h' a b i' j' f1 f2 g1' g2').1 q1).trans p.symm
  have q3 : (split hS hk hr h0 τ x).page a b = (split hS hk hr h0 τ x).page i j := (h a b i j f1 f2 g1 g2).2 q2
  have q4 : pgx n k m r δ x ((a.val + b.val + τ) % n) (lenc n a.val b.val) = 0 := (congrArg Fin.val q3).trans (zero τ x i j (by omega))
  rcases pgx_eq hS hk x (Nat.mod_lt _ h0) q4 with h1 | h1
  · have h2 : stt m r δ (0 + 1) = 0 + m + ept r δ 0 := rfl
    have h3 : ept r δ 0 ≤ 1 := by unfold ept; split <;> omega
    omega
  · omega
include hn
/-- The page of the first class determines the shift. -/
theorem shift_inj {D : BookDrawing n k} {τ τ' x x' : Nat} (hτ : τ < n) (hτ' : τ' < n) (h : SamePages (split hS hk hr h0 τ x) D) (h' : SamePages (split hS hk hr h0 τ' x') D) {i j i' j' : Fin n} (g1 : i.val + 2 ≤ j.val) (g2 : j.val + 2 ≤ i.val + n) (g1' : i'.val + 2 ≤ j'.val) (g2' : j'.val + 2 ≤ i'.val + n)
    (e : (i.val + j.val + τ) % n = 0) (e' : (i'.val + j'.val + τ') % n = 0) (p : D.page i j = D.page i' j') : τ = τ' := by
  -- a diagonal of a given class
  have ex : ∀ τ t, t < n → ∃ a b : Fin n, a.val + 2 ≤ b.val ∧ b.val + 2 ≤ a.val + n ∧ (a.val + b.val) % n = clsAt n τ t := fun τ t ht => by
    obtain ⟨a, b, a1, a2, a3, a4, _⟩ := exists_lenc (n := n) (c := clsAt n τ t) (l := 2 + clsAt n τ t % 2) (Nat.mod_lt _ h0) (by omega) (by omega) (by omega)
    exact ⟨⟨a, by omega⟩, ⟨b, a2⟩, a1, a3, a4⟩
  -- the distance between the two shifts
  have key : ∀ {τ τ' x x'} {i j i' j' : Fin n}, τ < n → τ' < n → SamePages (split hS hk hr h0 τ x) D → SamePages (split hS hk hr h0 τ' x') D → i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
      (i.val + j.val + τ) % n = 0 → (i'.val + j'.val + τ') % n = 0 → D.page i j = D.page i' j' → (n - τ' + τ) % n ≤ 1 := by
    intro τ τ' x x' i j i' j' hτ hτ' h h' g1 g2 g1' g2' e e' p
    have st : ∀ t, t < m → (t + (n - τ' + τ)) % n ≤ m := fun t ht => by
      obtain ⟨a, b, a1, a2, a3⟩ := ex τ' t (by omega)
      have := shift_near hS hk hr hm hδ h0 h h' g1 g2 g1' g2' e e' p a1 a2 (by rw [clsAt_spec h0 τ' (by omega) a3]; exact ht)
      rwa [← Nat.mod_add_mod, a3, clsAt, Nat.mod_add_mod, Nat.mod_eq_of_lt hτ', Nat.add_assoc] at this
    have s0 := st 0 (by omega)
    have s1 := st (m - 1) (by omega)
    rw [Nat.zero_add] at s0
    rw [← Nat.add_mod_mod] at s1
    generalize (n - τ' + τ) % n = y at *
    rw [Nat.mod_eq_of_lt (by omega)] at s1
    omega
  have k1 := key hτ hτ' h h' g1 g2 g1' g2' e e' p
  have k2 := key hτ' hτ h' h g1' g2' g1 g2 e' e p.symm
  rcases Nat.lt_trichotomy τ τ' with h1 | h1 | h1
  · rw [show n - τ + τ' = τ' - τ + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at k2
    rw [Nat.mod_eq_of_lt (by omega)] at k1
    omega
  · exact h1
  · rw [show n - τ' + τ = τ - τ' + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at k1
    rw [Nat.mod_eq_of_lt (by omega)] at k2
    omega
end

/-- drawings with the same pages differ by a permutation of the pages -/
theorem SamePages.perm_pages {n k m : Nat} (h0 : 0 < n) (hm : 2 ≤ m) (hn : 2 * m + 1 ≤ n) {D D' : BookDrawing n k} (C : Colouring (D.col h0) (D.leaf h0) n k m) (h : SamePages D D') :
    ∃ π : Fin k → Fin k, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j) := by
  have ex : ∀ q : Fin k, ∃ x : Nat × Nat, x.1 + 2 ≤ x.2 ∧ x.2 + 2 ≤ x.1 + n ∧ D.col h0 x.1 x.2 = q.val := fun q => by
    obtain ⟨a, b, a1, a2, a3⟩ := C.exists_diagonal hm hn q.isLt
    exact ⟨(a, b), a1, a2, a3⟩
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

/-- a longest list -/
theorem exists_longest {P : Nat → Prop} {B : Nat} (h : ∀ N, P N → N ≤ B) : ∀ (d N : Nat), B ≤ N + d → P N → ∃ N', N ≤ N' ∧ P N' ∧ ∀ N'', P N'' → N'' ≤ N'
  | 0, N, h1, h2 => ⟨N, Nat.le_refl _, h2, fun N'' h3 => by have := h N'' h3; omega⟩
  | d + 1, N, h1, h2 => by
    by_cases h3 : ∃ N'', P N'' ∧ N < N''
    · obtain ⟨N'', h4, h5⟩ := h3
      obtain ⟨N', h6, h7, h8⟩ := exists_longest h d N'' (by omega) h4
      exact ⟨N', by omega, h7, h8⟩
    · exact ⟨N, Nat.le_refl _, h2, fun N'' h4 => Nat.not_lt.1 fun h5 => h3 ⟨N'', h4, h5⟩⟩

open Classical in
/-- Every drawing in a complete list belongs to at most `k` pairs of a shift and a number `x`. -/
theorem many_drawings {n k m r δ : Nat} (hS : stt m r δ k = n) (hk : 1 ≤ k) (hr : 2 * r ≤ k) (hm : 2 ≤ m) (hδ : δ ≤ 1) (hn : 2 * m + 1 ≤ n) (h0 : 0 < n) {L : List (BookDrawing n k)} (hL : ∀ τ x, ∃ D, D ∈ L ∧ SamePages (split hS hk hr h0 τ x) D) :
    n * 2 ^ (r * ((n - 3) / 2)) ≤ L.length * k := by
  -- the drawing in the list
  have h1 : ∀ q : Nat × Nat, ∃ a : Fin L.length, SamePages (split hS hk hr h0 q.1 q.2) L[a.val] := fun q => by
    obtain ⟨D, hD, h⟩ := hL q.1 q.2
    obtain ⟨a, a1, rfl⟩ := List.getElem_of_mem hD
    exact ⟨⟨a, a1⟩, h⟩
  obtain ⟨ix, hix⟩ := Classical.axiomOfChoice h1
  -- a diagonal of the first class
  have h2 : ∀ τ, ∃ g : Fin n × Fin n, g.1.val + 2 ≤ g.2.val ∧ g.2.val + 2 ≤ g.1.val + n ∧ (g.1.val + g.2.val + τ) % n = 0 := fun τ => by
    obtain ⟨a, b, a1, a2, a3, a4, _⟩ := exists_lenc (n := n) (c := clsAt n τ 0) (l := 2 + clsAt n τ 0 % 2) (Nat.mod_lt _ h0) (by omega) (by omega) (by omega)
    exact ⟨(⟨a, by omega⟩, ⟨b, a2⟩), a1, a3, clsAt_spec h0 τ h0 a4⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h2
  have h3 := count_maps (fun q q' : Nat × Nat => q = q') (fun j : Bool => if j = true then L.length else k) [true, false] (fun j q => if j = true then (ix q).val else (L[(ix q).val].page (g q.1).1 (g q.1).2).val)
    ((List.range n).flatMap fun τ => (List.range (2 ^ (r * ((n - 3) / 2)))).map fun x => (τ, x)) (fun j _ V v1 v2 => ?_) ?_ fun q q' hq hq' h => ?_
  · rw [length_flatMap_range _ (2 ^ (r * ((n - 3) / 2))) fun τ => by rw [List.length_map, List.length_range]] at h3
    have e : prodL (fun j : Bool => if j = true then L.length else k) [true, false] = L.length * k := by show L.length * (k * 1) = _; rw [Nat.mul_one]
    rwa [e] at h3
  · refine nodup_below v1 fun v hv => ?_
    obtain ⟨q, _, rfl⟩ := v2 v hv
    cases j
    · exact (L[(ix q).val].page (g q.1).1 (g q.1).2).isLt
    · exact (ix q).isLt
  · refine List.pairwise_flatMap.2 ⟨fun τ _ => ?_, List.Pairwise.imp (fun {τ τ'} h x hx y hy e => ?_) List.nodup_range⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun {x x'} h e => h (congrArg Prod.snd e)) List.nodup_range
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hy
      exact h (congrArg Prod.fst e)
  · obtain ⟨τ, t1, t2⟩ := List.mem_flatMap.1 hq
    obtain ⟨x, x1, rfl⟩ := List.mem_map.1 t2
    obtain ⟨τ', t1', t2'⟩ := List.mem_flatMap.1 hq'
    obtain ⟨x', x1', rfl⟩ := List.mem_map.1 t2'
    have e1 : ix (τ, x) = ix (τ', x') := Fin.ext (h true (by simp))
    have e2 := h false (by simp)
    have a1 := hix (τ, x)
    have a2 := hix (τ', x')
    rw [← e1] at a2
    have e2 : L[(ix (τ, x)).val].page (g τ).1 (g τ).2 = L[(ix (τ, x)).val].page (g τ').1 (g τ').2 := Fin.ext (by
      have e2 : (L[(ix (τ, x)).val].page (g τ).1 (g τ).2).val = (L[(ix (τ', x')).val].page (g τ').1 (g τ').2).val := e2
      rw [e2]; congr 3; rw [e1])
    obtain ⟨g1, g2, g3⟩ := hg τ
    obtain ⟨g1', g2', g3'⟩ := hg τ'
    have e3 : τ = τ' := shift_inj hS hk hr hm hδ hn h0 (List.mem_range.1 t1) (List.mem_range.1 t1') a1 a2 g1 g2 g1' g2' g3 g3' e2
    subst e3
    rw [split_inj hS hk hr (by omega) (by omega) h0 (List.mem_range.1 x1) (List.mem_range.1 x1') (a1.trans a2.symm)]

/-- For every `k ≥ 3` there is a number `C` such that the following holds for all `n > 2 k`. Let `r` be the distance from `n` to the nearest multiple of `k`, and let `N` be the number of drawings of `K_n` on `k` pages with the vertices `0, …, n - 1` in this order and with the least possible number of crossings.
Then `n ^ 2 * 2 ^ (r n) ≤ C * N ^ 2` and `N ^ 2 ≤ C * (n ^ 2 * 2 ^ (r n))`. So `N` is `n * 2 ^ (r n / 2)` up to a factor that is bounded in terms of `k`.
Here `S D D'` means that `D` and `D'` are the same drawing up to a permutation of the pages, if edges between consecutive vertices on the circle are not considered, and such drawings are counted only once. -/
theorem optimal_drawings_growth {k : Nat} (hk : 3 ≤ k) : ∃ C : Nat, ∀ n r : Nat, 2 * k < n → r = min (n % k) (k - n % k) →
    ∀ S : BookDrawing n k → BookDrawing n k → Prop, (∀ D D', S D D' ↔ ∃ π : Fin k → Fin k, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j)) →
    ∃ (N : Nat) (f : Fin N → BookDrawing n k), (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n k (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      (∀ D : BookDrawing n k, (∀ i, D.pos i = i.val) → IsCrossingNumber n k (crossings D) → ∃ a, S (f a) D) ∧ n ^ 2 * 2 ^ (r * n) ≤ C * N ^ 2 ∧ N ^ 2 ≤ C * (n ^ 2 * 2 ^ (r * n)) := by
  refine ⟨growC k + (k ^ (49 * k * k)) ^ 2 + 2 ^ (4 * k) * k ^ 2, fun n r hn hr S hS => ?_⟩
  have h0 : 0 < n := by omega
  have d1 := Nat.div_add_mod (n - 1) k
  have d2 := Nat.mod_lt (n - 1) (show 0 < k by omega)
  have hm : 2 ≤ (n - 1) / k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  generalize hmn : (n - 1) / k = m at *
  obtain ⟨s, hs⟩ : ∃ s, s = (n - 1) % k + 1 := ⟨_, rfl⟩
  have hs' : n = k * m + s := by omega
  have h2m : 2 * m + 1 ≤ n := by have : 2 * m ≤ k * m := Nat.mul_le_mul_right _ (by omega); omega
  have hr' : r = min s (k - s) := hr.trans (residue_distance (by omega) hs' (by omega))
  -- the lists of different optimal drawings
  let Good := fun L : List (BookDrawing n k) => (∀ D, D ∈ L → (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n k (crossings D)) ∧ L.Pairwise fun D D' => ¬ SamePages D D'
  have upper : ∀ L, Good L → L.length ^ 2 ≤ (growC k + (k ^ (49 * k * k)) ^ 2) * (n ^ 2 * 2 ^ (r * n)) := fun L hL => by
    rw [hr]; exact list_bound hk hn hL.1 hL.2
  obtain ⟨N, _, ⟨L, l1, l2⟩, n2⟩ := exists_longest (P := fun N => ∃ L, L.length = N ∧ Good L) (B := (growC k + (k ^ (49 * k * k)) ^ 2) * (n ^ 2 * 2 ^ (r * n)))
    (fun N ⟨L, l1, l2⟩ => by
      have := upper L l2
      rw [l1] at this
      rcases Nat.eq_zero_or_pos N with h | h
      · omega
      · exact Nat.le_trans (Nat.le_self_pow (by omega) N) this) _ 0 (Nat.le_add_left _ _) ⟨[], rfl, fun D hD => absurd hD List.not_mem_nil, List.Pairwise.nil⟩
  subst l1
  -- the list is complete
  have complete : ∀ D : BookDrawing n k, (∀ i, D.pos i = i.val) → IsCrossingNumber n k (crossings D) → ∃ D', D' ∈ L ∧ SamePages D D' := fun D e1 e2 => Classical.byContradiction fun h1 => by
    have := n2 (L.length + 1) ⟨D :: L, List.length_cons, fun D' h2 => ?_, List.pairwise_cons.2 ⟨fun D' h2 h3 => h1 ⟨D', h2, h3⟩, l2.2⟩⟩
    · omega
    · rcases List.mem_cons.1 h2 with rfl | h2
      · exact ⟨e1, e2⟩
      · exact l2.1 D' h2
  refine ⟨L.length, fun a => L[a.val], fun a => l2.1 _ (List.getElem_mem a.isLt), fun a b h => ?_, fun D e1 e2 => ?_, ?_, Nat.le_trans (upper L l2) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  · have h1 : SamePages L[a.val] L[b.val] := by
      obtain ⟨π, h1, h2⟩ := (hS _ _).1 h
      intro i j x y a1 a2 a3 a4
      rw [h2 i j a1 a2, h2 x y a3 a4]
      exact ⟨fun e => by rw [e], fun e => h1 _ _ e⟩
    have h4 := List.pairwise_iff_getElem.1 l2.2
    rcases Nat.lt_trichotomy a.val b.val with h5 | h5 | h5
    · exact absurd h1 (h4 _ _ a.isLt b.isLt h5)
    · exact Fin.ext h5
    · exact absurd h1.symm (h4 _ _ b.isLt a.isLt h5)
  · obtain ⟨D', h2, h3⟩ := complete D e1 e2
    obtain ⟨i, h4, h5⟩ := List.getElem_of_mem h2
    refine ⟨⟨i, h4⟩, (hS _ _).2 ?_⟩
    show ∃ π : Fin k → Fin k, (∀ p q, π p = π q → p = q) ∧ ∀ x y, x.val + 2 ≤ y.val → y.val + 2 ≤ x.val + n → D.page x y = π (L[i].page x y)
    rw [h5]
    exact h3.symm.perm_pages (m := m) h0 hm h2m ((optimal_iff_colouring (by omega) (by omega) hmn.symm h2m D' (l2.1 D' h2).1 h0).1 (l2.1 D' h2).2)
  · -- the drawings with divided classes
    have hSt : stt m r (if r < s then 1 else 0) k = n := by
      rw [stt_eq, hs']
      by_cases h1 : k ≤ 2 * r
      · rw [ite_eq_left h1]; omega
      · rw [ite_eq_right h1]
        by_cases h2 : r < s
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2]; omega
    have hδ : (if r < s then 1 else 0) ≤ 1 := by split <;> omega
    have h1 := many_drawings hSt (by omega) (by omega) hm hδ h2m h0 (L := L) fun τ x => complete _ (fun _ => rfl) (split_optimal hSt (by omega) (by omega) hδ hm hmn.symm (by omega) h0 τ x)
    have h2 := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h2
    have h3 : 2 ^ (r * n) ≤ 2 ^ (4 * k) * 2 ^ (r * ((n - 3) / 2) * 2) := by
      rw [← Nat.pow_add]
      refine Nat.pow_le_pow_right (by omega) ?_
      have a1 : r * n ≤ r * (2 * ((n - 3) / 2) + 4) := Nat.mul_le_mul_left _ (by omega)
      have a2 : r * (2 * ((n - 3) / 2) + 4) = r * ((n - 3) / 2) * 2 + r * 4 := by rw [Nat.mul_add, Nat.mul_comm 2, Nat.mul_assoc]
      omega
    refine Nat.le_trans (Nat.mul_le_mul_left _ h3) ?_
    rw [Nat.mul_left_comm]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h2) ?_
    rw [Nat.add_mul, Nat.mul_assoc (2 ^ (4 * k)), Nat.mul_comm (k ^ 2)]
    exact Nat.le_add_left _ _
end KPageCrossing
