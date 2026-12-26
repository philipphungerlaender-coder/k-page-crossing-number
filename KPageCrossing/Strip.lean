import KPageCrossing.Classes
/-! The weight on level `m` shows that a page with equality has no other edges. -/
namespace KPageCrossing

/-! ## Consecutive classes of parallel edges -/
theorem cls_le (n r t a b : Nat) : cls n r t a b ≤ 1 := by unfold cls; split <;> omega
theorem cls_mod (n r t a b : Nat) : cls n r (t % n) a b = cls n r t a b := by unfold cls; rw [Nat.add_mod_mod]
/-- equality in `one_page` for `m` or `m + 1` consecutive classes -/
theorem cls_sharp {n m r : Nat} (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) (hr : r = m ∨ r = m + 1) (t : Nat) :
    sumN m (fun i => Y (cls n r t) n i + 2 * SQ n i) = X (cls n r t) n + sumN m (SP n) := by
  have h3 := cls_equal h1 h2 hr (Nat.mod_lt t (show 0 < n by omega))
  have h4 := constants n m (by omega)
  have e : cls n r (t % n) = cls n r t := funext fun a => funext fun b => cls_mod n r t a b
  rw [e] at h3
  rw [sumN_add, sumN_mul]
  have e' : (sumN m fun i => Y (cls n r t) n i) = sumN m (Y (cls n r t) n) := rfl
  omega
/-- the weight of all edges on level `m` -/
theorem level_weight (n m : Nat) (hn : 2 * m + 2 ≤ n) : (m + 1) * t2 n (lev n m) + n * (2 * SQ n m) = n * SP n m := by
  have a1 := SP_closed n m (by omega)
  have a2 := SQ_closed n m (by omega)
  have a3 := lev_sum n m hn
  have a4 := edge_count m n
  generalize t2 n (lev n m) = l at *
  generalize (t2 n fun _ _ => m) = c at *
  generalize SP n m = p at *
  generalize SQ n m = q at *
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at a4
  grind
/-- On level `m` every `m + 1` consecutive classes have the least possible weight. -/
theorem cls_level {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) (t : Nat) : Y (cls n (m + 1) t) n m + 2 * SQ n m = SP n m := by
  have e : cls n (m + 1) (t % n) = cls n (m + 1) t := funext fun a => funext fun b => cls_mod n (m + 1) t a b
  rw [← e]
  refine eq_of_sum_eq (F := fun t => Y (cls n (m + 1) t) n m + 2 * SQ n m) (G := fun _ => SP n m) n (fun t _ => ?_) ?_ (t % n) (Nat.mod_lt t (by omega))
  · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h1 := (levels_eq (cls_le n (q + 1 + 1) t) (n := n) (q := q) (by omega) (cls_sharp (by omega) (by omega) (Or.inr rfl) t)).2
    have h2 := levels_low (cls_le n (q + 1 + 1) t) (n := n) (i := q + 1) (by omega)
    show Y (cls n (q + 1 + 1) t) n (q + 1) + 2 * SQ n (q + 1) ≤ SP n (q + 1)
    omega
  · rw [sumN_add, sumN_const, sumN_const, cls_weight_sum n (m + 1) m (by omega)]
    exact level_weight n m hn
theorem lev_edge {n i a b : Nat} (hb : b < n) (h : ¬ (a + 2 ≤ b ∧ b + 2 ≤ a + n)) : lev n i a b = 0 := by unfold lev out; omega

/-- A page with equality for `m` and on level `m` consists of `m + 1` consecutive classes, up to edges between consecutive vertices on the circle. -/
theorem exists_strip {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight h n m) :
    ∃ t, ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → (h u v = 1 ↔ (u + v + t) % n < m + 1) := by
  obtain ⟨t, ht⟩ := exists_classes H hm hn T
  refine ⟨t, fun u v h1 h2 h3 => ⟨fun h4 => ?_, ht u v h1 h2 h3⟩⟩
  have e : cls n (m + 1) t u v * lev n m u v = h u v * lev n m u v := by
    refine eq_of_t2_eq (F := fun a b => cls n (m + 1) t a b * lev n m a b) (G := fun a b => h a b * lev n m a b) (fun a b hab hb => ?_) ?_ (by omega) h3
    · rcases Classical.em (a + 2 ≤ b ∧ b + 2 ≤ a + n) with h5 | h5
      · refine Nat.mul_le_mul_right _ ?_
        show cls n (m + 1) t a b ≤ h a b
        by_cases h6 : (a + b + t) % n < m + 1
        · rw [ht a b h5.1 h5.2 hb h6]; exact cls_le _ _ _ _ _
        · unfold cls; rw [ite_eq_right h6]; exact Nat.zero_le _
      · rw [lev_edge hb h5]; exact Nat.le_refl _
    · have h5 := T.weight
      have h6 := cls_level (n := n) (m := m) (by omega) hn t
      unfold Y at h5 h6
      omega
  have h5 : 1 ≤ lev n m u v := by unfold lev out; omega
  rw [h4, Nat.one_mul] at e
  by_cases h6 : (u + v + t) % n < m + 1
  · exact h6
  · unfold cls at e
    rw [ite_eq_right h6, Nat.zero_mul] at e; omega

/-! ## From the line to the circle -/
/-- the page `g`, without edges between consecutive vertices, as a function on the circle -/
def onCircle (g : Nat → Nat → Nat) (n a b : Nat) : Nat :=
  if min (a % n) (b % n) + 2 ≤ max (a % n) (b % n) ∧ max (a % n) (b % n) + 2 ≤ min (a % n) (b % n) + n then g (min (a % n) (b % n)) (max (a % n) (b % n)) else 0
theorem onCircle_cyc {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n : Nat) : Cyc (onCircle g n) n where
  le a b := by unfold onCircle; split; exact hg _ _; omega
  symm a b := by unfold onCircle; rw [Nat.min_comm, Nat.max_comm]
  per a b := by unfold onCircle; rw [Nat.add_mod_right]
  next a := by
    unfold onCircle
    refine ite_eq_right fun h => ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp only [Nat.mod_zero] at h; omega
    · have h1 := Nat.mod_lt a h0
      rw [show (a + 1) % n = (a % n + 1) % n by rw [Nat.mod_add_mod]] at h
      rcases (by omega : a % n + 1 < n ∨ a % n + 1 = n) with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at h; omega
      · rw [h2, Nat.mod_self] at h; omega
theorem onCircle_eq (g : Nat → Nat → Nat) {n a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : b < n) : onCircle g n a b = g a b := by
  unfold onCircle
  rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (show a < n by omega), show min a b = a by omega, show max a b = b by omega, ite_eq_left ⟨h1, h2⟩]
theorem onCircle_X (g : Nat → Nat → Nat) (n : Nat) : X (onCircle g n) n = X g n :=
  t4_congr fun a b c d _ _ _ _ => by rw [onCircle_eq g (by omega) (by omega) (by omega), onCircle_eq g (by omega) (by omega) (by omega)]
theorem onCircle_Y (g : Nat → Nat → Nat) (n i : Nat) : Y (onCircle g n) n i = Y g n i :=
  t2_congr fun a b _ hb => by
    rcases Classical.em (a + 2 ≤ b ∧ b + 2 ≤ a + n) with h | h
    · rw [onCircle_eq g h.1 h.2 hb]
    · rw [lev_edge hb h, Nat.mul_zero, Nat.mul_zero]
theorem onCircle_tight {g : Nat → Nat → Nat} {n m : Nat} (T : Tight g n m) : Tight (onCircle g n) n m where
  low := by rw [onCircle_X, ← T.low]; exact sumN_congr fun i _ => by rw [onCircle_Y]
  weight := by rw [onCircle_Y]; exact T.weight

/-- One page, with the vertices `0, …, n - 1` in this order: the bound is attained for `m` and on level `m` only by `m + 1` consecutive classes of parallel edges. -/
theorem page_strip {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n m : Nat} (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) (T : Tight g n m) :
    ∃ t, ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → (g u v = 1 ↔ (u + v + t) % n < m + 1) := by
  obtain ⟨t, ht⟩ := exists_strip (onCircle_cyc hg n) hm hn (onCircle_tight T)
  exact ⟨t, fun u v h1 h2 h3 => by rw [← ht u v h1 h2 h3, onCircle_eq g h1 h2 h3]⟩
end KPageCrossing
