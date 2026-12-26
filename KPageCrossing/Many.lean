import KPageCrossing.Split
/-! For `n > 2 k` the drawing of `K_n` on `k` pages with `Z_k(n)` crossings is unique if and only if `k` divides `n`, except for `n = 5` and `k = 2`. -/
namespace KPageCrossing

/-- a drawing with the vertices in their natural order -/
theorem natural_order {n k : Nat} (h0 : 0 < n) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val) : crossings D = T (fun a b => (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val) n := by
  refine ordered D (fun i => ⟨i % n, Nat.mod_lt _ h0⟩) (fun F => ?_) fun i j hi hj => ?_
  · unfold sumFin
    rw [sum_list ⟨0, h0⟩, List.length_finRange]
    refine sumN_congr fun i hi => congrArg F (Fin.ext ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
    simp [Nat.mod_eq_of_lt hi]
  · rw [hpos, hpos]
    show i % n < j % n ↔ _
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- If `k` does not divide `n`, then the edges of one class of parallel edges can be divided arbitrarily between two pages: every edge outside the class `c` lies on the page `π` of its class,
every edge of the class `c` lies on one of the pages `p` and `q`, and all these drawings of `K_n` have the least possible number of crossings. -/
theorem optimal_drawings_split {n k : Nat} (hk : 1 ≤ k) (hn : k < n) (hd : ¬ k ∣ n) :
    ∃ (c : Nat) (p q : Fin k) (π : Nat → Fin k), c < n ∧ p ≠ q ∧ ∀ D : BookDrawing n k, (∀ i, D.pos i = i.val) →
      (∀ i j, i ≠ j → (i.val + j.val) % n ≠ c → D.page i j = π ((i.val + j.val) % n)) → (∀ i j, i ≠ j → (i.val + j.val) % n = c → D.page i j = p ∨ D.page i j = q) →
      IsCrossingNumber n k (crossings D) := by
  have h0 : 0 < n := by omega
  have hs0 : n % k ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  have hs1 := Nat.mod_lt n (show 0 < k by omega)
  have hdm := Nat.div_add_mod n k
  have hc : n % k * (n / k + 1) - 1 < n := by
    have h1 := start_mono k n (show n % k ≤ k by omega)
    rw [start_last k n (by omega)] at h1
    unfold start at h1
    rw [Nat.min_self] at h1
    rw [Nat.mul_succ]
    omega
  refine ⟨n % k * (n / k + 1) - 1, ⟨n % k - 1, by omega⟩, ⟨n % k, hs1⟩, fun x => ⟨blk k n (x % n), blk_lt k n (by rw [start_last k n (by omega)]; exact Nat.mod_lt _ h0)⟩, hc,
    fun h => ?_, fun D hpos h1 h2 => ?_⟩
  · have := congrArg Fin.val h
    show False
    have h' : n % k - 1 = n % k := this
    omega
  · rw [isCrossingNumber_iff hk, natural_order h0 D hpos]
    have ne : ∀ a b, a < b → b < n → (⟨a % n, Nat.mod_lt _ h0⟩ : Fin n) ≠ ⟨b % n, Nat.mod_lt _ h0⟩ := fun a b hab hb h => by
      have h3 : a % n = b % n := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h3; omega
    refine split_ordered hk hn hd _ (fun a b => (D.page _ _).isLt) (fun a b hab hb h3 => ?_) fun a b hab hb h3 => ?_
    · have h4 := h1 _ _ (ne a b hab hb) (by show (a % n + b % n) % n ≠ _; rw [← Nat.add_mod]; exact h3)
      have h5 : (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val = blk k n ((a % n + b % n) % n % n) := congrArg Fin.val h4
      rw [Nat.mod_mod, ← Nat.add_mod] at h5
      exact h5
    · rcases h2 _ _ (ne a b hab hb) (by show (a % n + b % n) % n = _; rw [← Nat.add_mod]; exact h3) with h4 | h4
      · exact Or.inl (congrArg Fin.val h4)
      · exact Or.inr (congrArg Fin.val h4)

/-- For `n ≥ 7` every class contains two edges between vertices that are not consecutive on the circle. -/
theorem two_edges {n c : Nat} (hn : 7 ≤ n) (hc : c < n) : ∃ u v u' v', u + 2 ≤ v ∧ v + 2 ≤ u + n ∧ v < n ∧ u' + 2 ≤ v' ∧ v' + 2 ≤ u' + n ∧ v' < n ∧ u < u' ∧ (u + v) % n = c ∧ (u' + v') % n = c := by
  have big : ∀ x, x = c + n → x % n = c := fun x h => by rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have small : ∀ x, x = c → x % n = c := fun x h => by rw [h, Nat.mod_eq_of_lt hc]
  rcases (by omega : c ≤ 1 ∨ (2 ≤ c ∧ c ≤ 3) ∨ (4 ≤ c ∧ c + 2 ≤ n) ∨ c = n - 1) with h | h | h | h
  · exact ⟨c + 1, n - 1, c + 2, n - 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, big _ (by omega), big _ (by omega)⟩
  · exact ⟨0, c, c + 1, n - 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, small _ (by omega), big _ (by omega)⟩
  · exact ⟨0, c, 1, c - 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, small _ (by omega), small _ (by omega)⟩
  · exact ⟨1, n - 2, 2, n - 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, small _ (by omega), small _ (by omega)⟩

/-- For `n > 2 k`, except for `n = 5` and `k = 2`: `k` divides `n` if and only if in every drawing of `K_n` on `k` pages with the least possible number of crossings, parallel edges lie on the same page.
Edges between consecutive vertices on the circle are not considered. -/
theorem parallel_edges_iff {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k < n) (h5 : ¬ (n = 5 ∧ k = 2)) :
    k ∣ n ↔ ∀ D : BookDrawing n k, (∀ i, D.pos i = i.val) → IsCrossingNumber n k (crossings D) →
      ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n → (i.val + j.val) % n = (i'.val + j'.val) % n → D.page i j = D.page i' j' := by
  constructor
  · intro hd D hpos h i j i' j' h1 h2 h3 h4 e
    rcases (by omega : k = 1 ∨ 2 ≤ k) with h6 | h6
    · subst h6; exact Fin.ext (by have := (D.page i j).isLt; have := (D.page i' j').isLt; omega)
    · have h7 : 3 * k ≤ n := by
        obtain ⟨q, rfl⟩ := hd
        rcases Nat.lt_or_ge q 3 with h8 | h8
        · have : k * q ≤ k * 2 := Nat.mul_le_mul_left k (by omega)
          omega
        · have := Nat.mul_le_mul_left k h8
          omega
      obtain ⟨t, π, _, h8⟩ := (optimal_drawings h6 hd h7 D id fun i j => by rw [hpos, hpos]; exact Iff.rfl).1 h
      have hq : (i.val + j.val + t) % n / (n / k) < k := by
        rw [Nat.div_lt_iff_lt_mul (Nat.div_pos (by omega) (by omega)), Nat.mul_div_cancel' hd]
        exact Nat.mod_lt _ (by omega)
      have e' : (i'.val + j'.val + t) % n = (i.val + j.val + t) % n := by rw [Nat.add_mod, ← e, ← Nat.add_mod]
      rw [h8 i j ⟨_, hq⟩ h1 h2 rfl, h8 i' j' ⟨_, hq⟩ h3 h4 (by show (i'.val + j'.val + t) % n / (n / k) = _; rw [e'])]
  · intro h
    refine Classical.byContradiction fun hd => ?_
    have hk2 : k ≠ 1 := fun h => hd (h ▸ Nat.one_dvd n)
    have hn7 : 7 ≤ n := by
      rcases (by omega : k = 2 ∨ 3 ≤ k) with h1 | h1
      · subst h1
        have : n % 2 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        omega
      · omega
    obtain ⟨c, p, q, π, hc, hpq, hD⟩ := optimal_drawings_split hk (by omega) hd
    obtain ⟨u, v, u', v', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := two_edges hn7 hc
    -- one edge of the class `c` lies on the page `q`, all others on the page `p`
    let D : BookDrawing n k :=
      { pos := fun i => i.val
        pos_inj := fun _ _ h => Fin.ext h
        page := fun i j => if (i.val + j.val) % n = c then (if (i.val = u ∧ j.val = v) ∨ (i.val = v ∧ j.val = u) then q else p) else π ((i.val + j.val) % n)
        page_symm := fun i j => by
          have e : (i.val = u ∧ j.val = v) ∨ (i.val = v ∧ j.val = u) ↔ (j.val = u ∧ i.val = v) ∨ (j.val = v ∧ i.val = u) := by omega
          simp only [Nat.add_comm i.val j.val, e] }
    have h1 := h D (fun _ => rfl) (hD D (fun _ => rfl) (fun i j _ h => ite_eq_right h) fun i j _ h => ?_) ⟨u, by omega⟩ ⟨v, a3⟩ ⟨u', by omega⟩ ⟨v', a6⟩ a1 a2 a4 a5 (by rw [a8, a9])
    · have e1 : D.page ⟨u, by omega⟩ ⟨v, a3⟩ = q := (ite_eq_left a8).trans (ite_eq_left (Or.inl ⟨rfl, rfl⟩))
      have e2 : D.page ⟨u', by omega⟩ ⟨v', a6⟩ = p := (ite_eq_left a9).trans (ite_eq_right (by show ¬ ((u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)); omega))
      rw [e1, e2] at h1
      exact hpq h1.symm
    · have e : D.page i j = if (i.val = u ∧ j.val = v) ∨ (i.val = v ∧ j.val = u) then q else p := ite_eq_left h
      rw [e]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
end KPageCrossing
