import KPageCrossing.Chain
/-! All drawings of `K_n` on `k ≥ 2` pages with the least possible number of crossings, for `n ≥ 3 k`. -/
namespace KPageCrossing

/-- Sorted drawings. We write the diagonals of the circle with the vertices `0, …, n - 1` as pairs of numbers `a, b` with `a + 2 ≤ b` and `b + 2 ≤ a + n`, where `a` and `a + n` are the same vertex, so that `b, a + n` is the same diagonal as `a, b`.
Let `P` be a numbering of the diagonals (`h1`, `h2`): `P b (a + n) = P a b + k`, and `P a b` does not decrease if `a` or `b` increases. Let two diagonals lie on the same page if and only if their numbers are congruent modulo `k` (`h3`).
For `n > 2 k` this drawing of `K_n` has the least possible number of crossings if and only if the following holds with `m = ⌊(n - 1) / k⌋` for any two diagonals `a, b` and `a', b'` that cross, where `a < a' < b < b' < a + n`.
If the classes `a + b` and `a' + b'` differ by at most `m`, then `P a' b' ≤ P a b + 1`, and if they differ by more than `m`, then `P a' b' ≥ P a b + 1`. -/
theorem sorted_drawings {n k : Nat} (hk : 2 ≤ k) (hn : 2 * k < n) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val) (P : Nat → Nat → Nat)
    (h1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + k)
    (h2 : ∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → b ≤ b' → P a b ≤ P a' b')
    (h3 : ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
      (D.page i j = D.page i' j' ↔ P i.val j.val % k = P i'.val j'.val % k)) :
    IsCrossingNumber n k (crossings D) ↔ ∀ a a' b b', a < a' → a' < b → b < b' → b' < a + n →
      (a' - a + (b' - b) ≤ (n - 1) / k → P a' b' ≤ P a b + 1) ∧ ((n - 1) / k < a' - a + (b' - b) → P a b + 1 ≤ P a' b') := by
  have h0 : 0 < n := by omega
  have hm : 2 ≤ (n - 1) / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hmn : 2 * ((n - 1) / k) + 1 ≤ n := by
    have a1 := Nat.div_mul_le_self (n - 1) k
    have a2 : (n - 1) / k * 2 ≤ (n - 1) / k * k := Nat.mul_le_mul_left _ hk
    omega
  have S := D.sorted h0 h1 (fun a b _ _ => h2 a b a (b + 1) (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _) (by omega))
    (fun a b _ _ => h2 a b (a + 1) b (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)) h3
  rw [optimal_iff_colouring hk (by omega) rfl hmn D hpos h0]
  constructor
  · intro C
    exact C.width hm hmn S (by omega)
  · intro W
    exact Sorted.colouring S W hm (by omega) (by omega) (D.circle h0) (D.col_lt h0) (fun p _ => D.leaf_cyc h0 p) fun p a b _ a1 a2 => D.leaf_one h0 a1 a2

/-- The other optimal drawings. A move (`M D D'`) takes three consecutive vertices `u`, `v`, `w` on the circle, where `v` has the same number of diagonals on two pages, and moves the diagonal between `u` and `w` from one of these pages to the other.
Here `deg D v p` is the number of diagonals at the vertex `v` on the page `p`, and edges between consecutive vertices on the circle are not considered.
* For `n > 2 k`, a move leads from a drawing of `K_n` with the least possible number of crossings to another one.
* For `n ≥ 3 k`, at most `n` moves lead from every drawing with the least possible number of crossings to a sorted drawing. The numbering `P` of the sorted drawing is as in `sorted_drawings`. -/
theorem optimal_drawings_moves {n k : Nat} (hk : 2 ≤ k) (hn : 2 * k < n)
    (deg : BookDrawing n k → Fin n → Fin k → Nat)
    (hdeg : ∀ D v p, deg D v p = sumFin n fun x => if x ≠ v ∧ (v.val + 1) % n ≠ x.val ∧ (x.val + 1) % n ≠ v.val ∧ D.page v x = p then 1 else 0)
    (M : BookDrawing n k → BookDrawing n k → Prop)
    (hM : ∀ D D', M D D' ↔ ∃ u v w : Fin n, (u.val + 1) % n = v.val ∧ (v.val + 1) % n = w.val ∧ D'.page u w ≠ D.page u w ∧ deg D v (D.page u w) = deg D v (D'.page u w) ∧
      ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ¬ (i = u ∧ j = w) → ¬ (i = w ∧ j = u) → D'.page i j = D.page i j) :
    (∀ D D', (∀ i, D.pos i = i.val) → (∀ i, D'.pos i = i.val) → M D D' → IsCrossingNumber n k (crossings D) → IsCrossingNumber n k (crossings D')) ∧
    (3 * k ≤ n → ∀ D, (∀ i, D.pos i = i.val) → IsCrossingNumber n k (crossings D) → ∃ (N : Nat) (E : Nat → BookDrawing n k) (P : Nat → Nat → Nat),
      N ≤ n ∧ E 0 = D ∧ (∀ t i, (E t).pos i = i.val) ∧ (∀ t, t < N → M (E t) (E (t + 1))) ∧
      (∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + k) ∧
      (∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → b ≤ b' → P a b ≤ P a' b') ∧
      ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
        ((E N).page i j = (E N).page i' j' ↔ P i.val j.val % k = P i'.val j'.val % k)) := by
  have h0 : 0 < n := by omega
  have hm : 2 ≤ (n - 1) / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have a1 := Nat.div_mul_le_self (n - 1) k
  have hmn : 2 * ((n - 1) / k) + 1 ≤ n := by
    have a2 : (n - 1) / k * 2 ≤ (n - 1) / k * k := Nat.mul_le_mul_left _ hk
    omega
  have hdeg' : ∀ D v p, deg D v p = D.deg v p := hdeg
  have hM' : ∀ D D', M D D' ↔ Move D D' := fun D D' => by
    rw [hM]; unfold Move; simp only [hdeg']
  constructor
  · intro D D' p1 p2 h1 h2
    rw [optimal_iff_colouring hk (by omega) rfl hmn D p1 h0] at h2
    rw [optimal_iff_colouring hk (by omega) rfl hmn D' p2 h0]
    exact ((hM' _ _).1 h1).colouring h0 (by omega) hmn (by omega) h2
  · intro hn3 D hpos h1
    rcases Nat.eq_or_lt_of_le hn3 with hn3 | hn3
    · -- `n = 3 k`: every page consists of three consecutive classes
      subst hn3
      obtain ⟨t, π, h2, h3⟩ := (optimal_drawings hk ⟨3, Nat.mul_comm _ _⟩ (Nat.le_refl _) D id fun i j => by rw [hpos, hpos]; exact Iff.rfl).1 h1
      have e1 : 3 * k / k = 3 := Nat.mul_div_cancel _ (by omega)
      rw [e1] at h3
      have key : ∀ i j : Fin (3 * k), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + 3 * k → D.page i j = π ⟨(i.val + j.val + t) / 3 % k, Nat.mod_lt _ (by omega)⟩ := fun i j a1 a2 =>
        h3 i j _ a1 a2 (Nat.mod_mul_right_div_self _ _ _)
      refine ⟨0, fun _ => D, fun a b => (a + b + t) / 3, Nat.zero_le _, rfl, fun _ => hpos, fun t ht => absurd ht (Nat.not_lt_zero _), fun a b _ _ => by show (b + (a + 3 * k) + t) / 3 = (a + b + t) / 3 + k; omega,
        fun a b a' b' _ _ _ _ _ _ => by show (a + b + t) / 3 ≤ (a' + b' + t) / 3; omega, fun i j x y a1 a2 a3 a4 => ?_⟩
      rw [key i j a1 a2, key x y a3 a4]
      exact ⟨fun e => congrArg Fin.val (h2 _ _ e), fun e => congrArg π (Fin.ext e)⟩
    have hm3 : 3 ≤ (n - 1) / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have hmn3 : 2 * ((n - 1) / k) + 1 ≤ n ∧ (9 ≤ n ∨ k = 2) := ⟨hmn, by omega⟩
    rw [optimal_iff_colouring hk (by omega) rfl hmn D hpos h0] at h1
    obtain ⟨N, E, e1, e2, e3, e4, e5, e6⟩ := exists_chain h0 hm3 hmn3 hk h1 n (Nat.le_refl _)
    -- the drawing at the end is sorted
    have tidy : ∀ a, (E N).col h0 (a + 1) (a + 3) = (E N).col h0 a (a + 3) ∨ (E N).col h0 (a + 1) (a + 3) = (E N).col h0 (a + 1) (a + 4) := by
      intro a
      have c1 := e6 (a % n) (Nat.mod_lt _ h0)
      unfold Tidy at c1
      have c2 : ∀ i j, (E N).col h0 (a % n + i) (a % n + j) = (E N).col h0 (a + i) (a + j) := fun i j => by
        unfold BookDrawing.col; simp only [Nat.mod_add_mod]
      have c3 : ∀ j, (E N).col h0 (a % n) (a % n + j) = (E N).col h0 a (a + j) := fun j => c2 0 j
      rw [c2, c2, c3] at c1; exact c1
    have S := e5.sorted_two hm3 hmn3 hk tidy
    refine ⟨N, E, lift ((E N).col h0) 2, e1, e2, fun t i => by rw [e3]; exact hpos i, fun t ht => (hM' _ _).2 (e4 t ht), S.flip,
      fun a b a' b' a1 a2 a3 a4 a5 a6 => S.le (by omega) a5 a6 a1 a2 a3 a4, fun i j x y a1 a2 a3 a4 => ?_⟩
    rw [← S.same i.val j.val x.val y.val a1 a2 a3 a4, (E N).col_val, (E N).col_val]
    exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
end KPageCrossing
