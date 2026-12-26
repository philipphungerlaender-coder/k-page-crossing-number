import KPageCrossing.Count
/-! Two pages and `n = 2 m + 1` vertices: rotations and reflections of the drawings that are given by a code. -/
namespace KPageCrossing

/-! ## Rotations and reflections -/
section
variable {n m : Nat}
theorem level_rotate {i j s : Nat} (hi : i < n) (hj : j < n) : level n ((i + s) % n) ((j + s) % n) = level n i j := by
  have h0 : 0 < n := by omega
  have h1 : ∀ x, x < n → (x + s) % n = x + s % n ∨ (x + s) % n + n = x + s % n := by
    intro x hx
    have h2 := Nat.mod_lt s h0
    rw [← Nat.add_mod_mod]
    rcases Nat.lt_or_ge (x + s % n) n with h3 | h3
    · exact Or.inl (Nat.mod_eq_of_lt h3)
    · right
      rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 := h1 i hi
  have h3 := h1 j hj
  have h4 := Nat.mod_lt s h0
  have h5 := Nat.mod_lt (i + s) h0
  have h6 := Nat.mod_lt (j + s) h0
  generalize (i + s) % n = i' at *
  generalize (j + s) % n = j' at *
  unfold level
  omega
theorem level_reflect {i j i' j' s : Nat} (hi : i < n) (hj : j < n) (hi' : i' < n) (hj' : j' < n) (h1 : (i' + i) % n = s) (h2 : (j' + j) % n = s) : level n i' j' = level n i j := by
  have h3 := diff_cases (by omega) h1 h2 (by omega) (by omega)
  unfold level
  omega

theorem level_le (hn : n = 2 * m + 1) (i j : Nat) : level n i j + 1 ≤ m ∨ level n i j = 0 := by unfold level; omega

theorem draw_rotate {t s : Nat} {k : Code} {i j i' j' : Fin n} (hi : i'.val = (i.val + s) % n) (hj : j'.val = (j.val + s) % n) :
    (draw n m t k).page i' j' = 0 ↔ (draw n m ((t + 2 * s) % n) k).page i j = 0 := by
  have h1 : ((i.val + s) % n + (j.val + s) % n + t) % n = (i.val + j.val + (t + 2 * s) % n) % n := by
    rw [← Nat.mod_add_mod ((i.val + s) % n + (j.val + s) % n) n t, ← Nat.add_mod, Nat.mod_add_mod, Nat.add_mod_mod, show i.val + s + (j.val + s) + t = i.val + j.val + (t + 2 * s) by omega]
  rw [draw_page, draw_page, hi, hj, level_rotate i.isLt j.isLt, h1]

/-- the code of the reflected drawing -/
def mirror (m : Nat) (k : Code) : Code := if k.B = 0 then k else if k.A = 0 then ⟨0, 2 ^ (m - 1) - (k.B + 1), 0⟩ else ⟨k.B, k.A, if k.E = 0 then 0 else m + 1 - k.E⟩
theorem mirror_zero {k : Code} (h : k.B = 0) : mirror m k = k := ite_eq_left h
theorem mirror_one {k : Code} (h : k.B ≠ 0) (h' : k.A = 0) : mirror m k = ⟨0, 2 ^ (m - 1) - (k.B + 1), 0⟩ := (ite_eq_right h).trans (ite_eq_left h')
theorem mirror_two {k : Code} (h : k.B ≠ 0) (h' : k.A ≠ 0) : mirror m k = ⟨k.B, k.A, if k.E = 0 then 0 else m + 1 - k.E⟩ := (ite_eq_right h).trans (ite_eq_right h')

namespace Good
variable {k : Code} (G : Good m k)
include G
theorem B_lt (h : k.A = 0) : k.B + 1 < 2 ^ (m - 1) := by
  rcases G with ⟨_, _, h1⟩ | ⟨L, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact h1
  · omega
  · have := Nat.two_pow_pos (m - 2 - L); omega
/-- the largest levels in the two divided classes -/
theorem tops (h : k.A ≠ 0) : ∃ a b, k.A.testBit a = true ∧ k.B.testBit b = true ∧ 2 ^ a ≤ k.A ∧ k.A < 2 ^ (a + 1) ∧ 2 ^ b ≤ k.B ∧ k.B < 2 ^ (b + 1) ∧ a + b + 3 ≤ m ∧
    (k.E = 0 ∨ (a + b + 3 = m ∧ k.E = a + 2)) := by
  have hB : k.B ≠ 0 := fun h1 => h (G.B_zero h1).1
  obtain ⟨a, h1, h2⟩ := exists_top h
  obtain ⟨b, h3, h4⟩ := exists_top hB
  have h5 := G.levels (top_bit h1 h2) (top_bit h3 h4)
  refine ⟨a, b, top_bit h1 h2, top_bit h3 h4, h1, h2, h3, h4, h5, ?_⟩
  rcases Nat.eq_zero_or_pos k.E with h6 | h6
  · exact Or.inl h6
  · obtain ⟨h7, h8, h9, h10⟩ := G.exception (by omega)
    have h11 := bit_lt h2 h9
    have h12 := bit_lt h4 h10
    exact Or.inr (by omega)
end Good
theorem good_of_tops {A B E a b : Nat} (h1 : 2 ^ a ≤ A) (h2 : A < 2 ^ (a + 1)) (h3 : 2 ^ b ≤ B) (h4 : B < 2 ^ (b + 1)) (h5 : a + b + 3 ≤ m) (h6 : E = 0 ∨ (a + b + 3 = m ∧ E = a + 2)) : Good m ⟨A, B, E⟩ := by
  refine Or.inr ⟨b + 1, by omega, by omega, h3, h4, ?_⟩
  have h7 : A < 2 ^ (m - 1 - (b + 1)) := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
  rcases h6 with h6 | ⟨h6, h8⟩
  · exact Or.inl ⟨by have := Nat.two_pow_pos a; show 1 ≤ A; omega, h7, h6⟩
  · exact Or.inr ⟨by rw [show m - 2 - (b + 1) = a by omega]; exact h1, h7, by show E = _; omega⟩

theorem mirror_good {k : Code} (G : Good m k) : Good m (mirror m k) := by
  rcases Classical.em (k.B = 0) with h1 | h1
  · rw [mirror_zero h1]; exact G
  · rcases Classical.em (k.A = 0) with h2 | h2
    · rw [mirror_one h1 h2]
      have := G.B_lt h2
      exact Or.inl ⟨rfl, rfl, by show 2 ^ (m - 1) - (k.B + 1) + 1 < _; omega⟩
    · rw [mirror_two h1 h2]
      obtain ⟨a, b, _, _, h3, h4, h5, h6, h7, h8⟩ := G.tops h2
      refine good_of_tops h5 h6 h3 h4 (by omega) ?_
      rcases h8 with h8 | h8
      · exact Or.inl (ite_eq_left h8)
      · exact Or.inr ⟨by omega, by rw [ite_eq_right (by omega : ¬ k.E = 0)]; omega⟩

theorem mirror_mirror {k : Code} (G : Good m k) : mirror m (mirror m k) = k := by
  rcases Classical.em (k.B = 0) with h1 | h1
  · rw [mirror_zero h1, mirror_zero h1]
  · rcases Classical.em (k.A = 0) with h2 | h2
    · have h3 := G.B_lt h2
      have h4 := G.A_zero h2
      rw [mirror_one h1 h2, mirror_one (by show 2 ^ (m - 1) - (k.B + 1) ≠ 0; omega) rfl]
      show (⟨0, 2 ^ (m - 1) - (2 ^ (m - 1) - (k.B + 1) + 1), 0⟩ : Code) = k
      rw [show 2 ^ (m - 1) - (2 ^ (m - 1) - (k.B + 1) + 1) = k.B by omega]
      cases k; simp only at h2 h4; rw [h2, h4]
    · rw [mirror_two h1 h2, mirror_two h2 h1]
      show (⟨k.A, k.B, if (if k.E = 0 then 0 else m + 1 - k.E) = 0 then 0 else m + 1 - (if k.E = 0 then 0 else m + 1 - k.E)⟩ : Code) = k
      have h3 : (if (if k.E = 0 then 0 else m + 1 - k.E) = 0 then 0 else m + 1 - (if k.E = 0 then 0 else m + 1 - k.E)) = k.E := by
        rcases Classical.em (k.E = 0) with h4 | h4
        · rw [ite_eq_left h4, ite_eq_left rfl, h4]
        · have := G.exception h4
          rw [ite_eq_right h4, ite_eq_right (by omega)]; omega
      rw [h3]
end

section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include hm hn
theorem mirror_first {k : Code} (G : Good m k) : (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m ((m + 1 + n - r) % n) l = (mirror m k).first m r l) ∨
    (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m ((m + 1 + n - r) % n) l = !(mirror m k).first m ((r + (m + 1)) % n) l) := by
  have md : ∀ x c, x = c ∨ x = c + n → c < n → x % n = c := by
    intro x c h1 h2
    rcases h1 with h1 | h1
    · rw [h1]; exact Nat.mod_eq_of_lt h2
    · rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt h2
  rcases Classical.em (k.B = 0) with h1 | h1
  · -- the code of the drawing in which the pages consist of complete classes
    left
    intro r l x1 x2 x3
    obtain ⟨h2, h3⟩ := G.B_zero h1
    rw [mirror_zero h1]
    rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4
    · rw [md _ (m + 1) (by omega) (by omega), h4, k.first_last, k.first_zero, h1, h2]
    · rw [md _ (m + 1 - r) (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega)]
    · rw [md _ 0 (by omega) (by omega), h4, k.first_last, k.first_zero, h1, h2]
    · rw [md _ (m + 1 + n - r) (by omega) (by omega), k.first_big _ (by omega), k.first_big _ (by omega)]
  · rcases Classical.em (k.A = 0) with h2 | h2
    · right
      intro r l x1 x2 x3
      have h3 := G.A_zero h2
      have h4 := G.B_lt h2
      have ext : ∀ {k k' : Code}, k = k' → ∀ r l, k.first m r l = k'.first m r l := fun h _ _ => by rw [h]
      rw [ext (mirror_one h1 h2)]
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r + 1 ≤ m) ∨ r = m ∨ r = m + 1 ∨ m + 2 ≤ r) with h5 | h5 | h5 | h5 | h5
      · rw [md _ (m + 1) (by omega) (by omega), md _ (m + 1) (by omega) (by omega), k.first_last, Code.first_last, Nat.testBit_two_pow_sub_succ (by omega), decide_eq_true (by omega : l - 1 < m - 1), Bool.true_and, Bool.not_not]
      · rw [md _ (m + 1 - r) (by omega) (by omega), md _ (r + (m + 1)) (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega), Code.first_big _ _ (by omega)]; rfl
      · rw [md _ 1 (by omega) (by omega), md _ 0 (by omega) (by omega), k.first_true _ (by omega) (by omega) (by omega), Code.first_zero, Nat.zero_testBit]; rfl
      · rw [md _ 0 (by omega) (by omega), md _ 1 (by omega) (by omega), k.first_zero, h2, Nat.zero_testBit, Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ 1 = 0); omega)]; rfl
      · rw [md _ (m + 1 + n - r) (by omega) (by omega), md _ (r - m) (by omega) (by omega), k.first_big _ (by omega), Code.first_true _ _ (by omega) (by omega) (by show ¬ (l = 1 ∧ r - m = 0); omega)]; rfl
    · left
      intro r l x1 x2 x3
      rw [mirror_two h1 h2]
      rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ m) ∨ r = m + 1 ∨ m + 2 ≤ r) with h4 | h4 | h4 | h4
      · rw [md _ (m + 1) (by omega) (by omega), h4, k.first_last, Code.first_zero]
      · rw [md _ (m + 1 - r) (by omega) (by omega), k.first_mid _ (by omega) (by omega), Code.first_mid _ _ (by omega) (by omega)]
        have h5 : (l = 1 ∧ m + 1 - r = k.E) ↔ (l = 1 ∧ r = if k.E = 0 then 0 else m + 1 - k.E) := by
          rcases Classical.em (k.E = 0) with h5 | h5
          · rw [ite_eq_left h5]; omega
          · have := G.exception h5
            rw [ite_eq_right h5]; omega
        rw [decide_eq_decide.2 h5]
      · rw [md _ 0 (by omega) (by omega), h4, k.first_zero, Code.first_last]
      · rw [md _ (m + 1 + n - r) (by omega) (by omega), k.first_big _ (by omega), Code.first_big _ _ (by omega)]

/-- the reflected drawing -/
theorem draw_mirror {t s : Nat} (ht : t < n) (hs : s < n) {k : Code} (G : Good m k) {σ : Fin n → Fin n} (hσ : ∀ i, ((σ i).val + i.val) % n = s) :
    ∃ t', t' < n ∧ ((∀ i j : Fin n, 1 ≤ level n i.val j.val → ((draw n m t k).page (σ i) (σ j) = 0 ↔ (draw n m t' (mirror m k)).page i j = 0)) ∨
      (∀ i j : Fin n, 1 ≤ level n i.val j.val → ((draw n m t k).page (σ i) (σ j) = 0 ↔ ¬ (draw n m t' (mirror m k)).page i j = 0))) := by
  have h0 : 0 < n := by omega
  let u := m + 1 + 3 * n - 2 * s - t
  have key : ∀ i j : Fin n, ((σ i).val + (σ j).val + t) % n = (m + 1 + n - (i.val + j.val + u) % n) % n := by
    intro i j
    have h1 : (((σ i).val + (σ j).val + t) % n + (i.val + j.val + u) % n) % n = m + 1 := by
      rw [← Nat.add_mod, show (σ i).val + (σ j).val + t + (i.val + j.val + u) = ((σ i).val + i.val) + ((σ j).val + j.val) + (t + u) by omega, ← Nat.mod_add_mod, Nat.add_mod ((σ i).val + i.val), hσ, hσ, Nat.mod_add_mod,
        show s + s + (t + u) = m + 1 + n * 3 by show s + s + (t + (m + 1 + 3 * n - 2 * s - t)) = _; omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 := Nat.mod_lt ((σ i).val + (σ j).val + t) h0
    have h3 := Nat.mod_lt (i.val + j.val + u) h0
    generalize ((σ i).val + (σ j).val + t) % n = x at *
    generalize (i.val + j.val + u) % n = y at *
    have h4 : x + y = m + 1 ∨ x + y = m + 1 + n := by
      rcases Nat.lt_or_ge (x + y) n with h4 | h4
      · rw [Nat.mod_eq_of_lt h4] at h1; exact Or.inl h1
      · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h1; exact Or.inr (by omega)
    rcases h4 with h4 | h4
    · rw [show m + 1 + n - y = x + n by omega, Nat.add_mod_right]; exact (Nat.mod_eq_of_lt h2).symm
    · rw [show m + 1 + n - y = x by omega]; exact (Nat.mod_eq_of_lt h2).symm
  have lev : ∀ i j : Fin n, level n (σ i).val (σ j).val = level n i.val j.val := fun i j => level_reflect i.isLt j.isLt (σ i).isLt (σ j).isLt (hσ i) (hσ j)
  rcases mirror_first hm hn G with h1 | h1
  · refine ⟨u % n, Nat.mod_lt _ h0, Or.inl fun i j x1 => ?_⟩
    rw [draw_page, draw_page, key, lev, h1 _ _ (Nat.mod_lt _ h0) x1 (by have := level_le hn i.val j.val; omega), Nat.add_mod_mod]
  · refine ⟨(u + (m + 1)) % n, Nat.mod_lt _ h0, Or.inr fun i j x1 => ?_⟩
    rw [draw_page, draw_page, key, lev, h1 _ _ (Nat.mod_lt _ h0) x1 (by have := level_le hn i.val j.val; omega), Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc (i.val + j.val) u (m + 1)]
    exact (by decide : ∀ b : Bool, (!b) = true ↔ ¬ b = true) _
end
end KPageCrossing
