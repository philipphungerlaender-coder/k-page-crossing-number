import KPageCrossing.Level
/-! Two pages and `n = 2 m + 1` vertices: a list of drawings with the least possible number of crossings. No two of them agree, not even after an exchange of the pages. -/
namespace KPageCrossing

/-- A code for a drawing, for a given rotation. On the first page lie the edges of the class `0` whose levels are given by the binary digits of `A`, all classes `1, …, m`, except possibly the edge of the class `E`
that cuts off one vertex, and the edges of the class `m + 1` whose levels are given by the binary digits of `B`. -/
structure Code where
  A : Nat
  B : Nat
  E : Nat

/-- the edge with the class `r` and the level `l` lies on the first page -/
def Code.first (m : Nat) (k : Code) (r l : Nat) : Bool :=
  if r = 0 then k.A.testBit (l - 1) else if r ≤ m then !decide (l = 1 ∧ r = k.E) else if r = m + 1 then k.B.testBit (l - 1) else false

section
variable {m : Nat} (k : Code) (l : Nat)
theorem Code.first_zero : k.first m 0 l = k.A.testBit (l - 1) := ite_eq_left rfl
theorem Code.first_mid {r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ m) : k.first m r l = !decide (l = 1 ∧ r = k.E) := (ite_eq_right (by omega)).trans (ite_eq_left h2)
theorem Code.first_last : k.first m (m + 1) l = k.B.testBit (l - 1) := (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))
theorem Code.first_big {r : Nat} (h1 : m + 2 ≤ r) : k.first m r l = false := (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
theorem Code.first_true {r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ m) (h3 : ¬ (l = 1 ∧ r = k.E)) : k.first m r l = true := by rw [k.first_mid l h1 h2, decide_eq_false h3]; rfl
end

/-- the drawing with a given code and rotation -/
def draw (n m t : Nat) (k : Code) : BookDrawing n 2 where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := if k.first m ((i.val + j.val + t) % n) (level n i.val j.val) = true then 0 else 1
  page_symm i j := by rw [Nat.add_comm i.val j.val, level_symm]

theorem draw_page {n m t : Nat} {k : Code} (i j : Fin n) : (draw n m t k).page i j = 0 ↔ k.first m ((i.val + j.val + t) % n) (level n i.val j.val) = true := by
  show (if _ then (0 : Fin 2) else 1) = 0 ↔ _
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-! ## Binary digits -/
theorem bit_lt {x k j : Nat} (h1 : x < 2 ^ k) (h2 : x.testBit j = true) : j < k := by
  refine Classical.byContradiction fun h3 => ?_
  have h4 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (show k ≤ j by omega)))
  rw [h4] at h2; exact absurd h2 (by decide)
theorem top_bit {x k : Nat} (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ (k + 1)) : x.testBit k = true := by
  obtain ⟨i, h3, h4⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h1
  have h5 := bit_lt h2 h4
  rw [show k = i by omega]; exact h4

/-- the codes that we use -/
def Good (m : Nat) (k : Code) : Prop :=
  (k.A = 0 ∧ k.E = 0 ∧ k.B + 1 < 2 ^ (m - 1)) ∨
  ∃ L, 1 ≤ L ∧ L + 2 ≤ m ∧ 2 ^ (L - 1) ≤ k.B ∧ k.B < 2 ^ L ∧ ((1 ≤ k.A ∧ k.A < 2 ^ (m - 1 - L) ∧ k.E = 0) ∨ (2 ^ (m - 2 - L) ≤ k.A ∧ k.A < 2 ^ (m - 1 - L) ∧ k.E = m - L))

namespace Good
variable {m : Nat} {k : Code} (G : Good m k)
include G
theorem levels {i j : Nat} (h1 : k.A.testBit i = true) (h2 : k.B.testBit j = true) : i + j + 3 ≤ m := by
  rcases G with ⟨h3, _⟩ | ⟨L, h3, h4, _, h5, h6⟩
  · rw [h3, Nat.zero_testBit] at h1; exact absurd h1 (by decide)
  · have h7 := bit_lt h5 h2
    have h8 : k.A < 2 ^ (m - 1 - L) := by rcases h6 with h6 | h6; exact h6.2.1; exact h6.2.1
    have h9 := bit_lt h8 h1
    omega
theorem exception (h : k.E ≠ 0) : 2 ≤ k.E ∧ k.E + 1 ≤ m ∧ k.A.testBit (k.E - 2) = true ∧ k.B.testBit (m - k.E - 1) = true := by
  rcases G with ⟨_, h1, _⟩ | ⟨L, h1, h2, h3, h4, ⟨_, _, h5⟩ | ⟨h5, h6, h7⟩⟩
  · exact absurd h1 h
  · exact absurd h5 h
  · rw [h7]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [show m - L - 2 = m - 2 - L by omega]
      exact top_bit h5 (by rw [show m - 2 - L + 1 = m - 1 - L by omega]; exact h6)
    · rw [show m - (m - L) - 1 = L - 1 by omega]
      exact top_bit h3 (by rw [show L - 1 + 1 = L by omega]; exact h4)
theorem A_top (hm : 3 ≤ m) : k.A.testBit (m - 2) = false := by
  rcases Bool.eq_false_or_eq_true (k.A.testBit (m - 2)) with h1 | h1
  · rcases G with ⟨h2, _⟩ | ⟨L, h2, h3, _, _, h4⟩
    · rw [h2, Nat.zero_testBit] at h1; exact absurd h1 (by decide)
    · have h5 : k.A < 2 ^ (m - 1 - L) := by rcases h4 with h4 | h4; exact h4.2.1; exact h4.2.1
      have := bit_lt h5 h1
      omega
  · exact h1
theorem B_not_full : ¬ ∀ i, i + 2 ≤ m → k.B.testBit i = true := by
  intro h1
  rcases G with ⟨_, _, h2⟩ | ⟨L, h2, h3, _, h4, _⟩
  · have h3 : 2 ^ (m - 1) - 1 ≤ k.B := Nat.le_of_testBit fun i hi => by
      rw [Nat.testBit_two_pow_sub_one] at hi
      exact h1 i (by have := of_decide_eq_true hi; omega)
    omega
  · have := bit_lt h4 (h1 L h3); omega
theorem B_zero (h : k.B = 0) : k.A = 0 ∧ k.E = 0 := by
  rcases G with ⟨h1, h2, _⟩ | ⟨L, _, _, h1, _⟩
  · exact ⟨h1, h2⟩
  · have := Nat.two_pow_pos (L - 1); omega
theorem A_zero (h : k.A = 0) : k.E = 0 := by
  rcases G with ⟨_, h2, _⟩ | ⟨L, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact h2
  · omega
  · have := Nat.two_pow_pos (m - 2 - L); omega
theorem bounds : k.A < 2 ^ (m - 1) ∧ k.B < 2 ^ (m - 1) := by
  rcases G with ⟨h1, _, h2⟩ | ⟨L, h1, h2, _, h3, h4⟩
  · have := Nat.two_pow_pos (m - 1); omega
  · have h5 : k.A < 2 ^ (m - 1 - L) := by rcases h4 with h4 | h4; exact h4.2.1; exact h4.2.1
    exact ⟨Nat.lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by omega) (by omega)), Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) (by omega))⟩
end Good

section
variable {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include hm hn
/-- All these drawings have the least possible number of crossings. -/
theorem draw_optimal (t : Nat) {k : Code} (G : Good m k) : IsCrossingNumber n 2 (crossings (draw n m t k)) := by
  have h0 : 0 < n := by omega
  refine (optimal_drawings_two_pages hm hn (draw n m t k) fun _ => rfl).2 ⟨t, 0, fun i j h1 h2 h3 h4 => ?_, fun i j h1 h2 h3 h4 => ?_, fun i i' j j' h1 h2 h3 h4 => ?_⟩
  · rw [draw_page, k.first_big _ h3] at h4; exact absurd h4 (by decide)
  · rcases Classical.em (level n i.val j.val = 1 ∧ (i.val + j.val + t) % n = k.E) with h5 | h5
    · right
      obtain ⟨x1, x2, x3, x4⟩ := G.exception (by omega)
      rw [← h5.2] at x1 x2 x3 x4
      have x5 := level_cases n (show i.val < j.val by omega)
      have hj := j.isLt
      -- the vertex between `i` and `j`
      obtain ⟨v, hv, x6, x7⟩ : ∃ v, v < n ∧ (((i.val + 1) % n = v ∧ (v + 1) % n = j.val) ∨ ((j.val + 1) % n = v ∧ (v + 1) % n = i.val)) ∧ (v + v + t) % n = (i.val + j.val + t) % n := by
        rcases (by omega : i.val + 2 = j.val ∨ (j.val + 2 = i.val + n ∧ i.val = 0) ∨ (j.val + 2 = i.val + n ∧ i.val = 1)) with x6 | x6 | x6
        · refine ⟨i.val + 1, by omega, Or.inl ⟨Nat.mod_eq_of_lt (by omega), ?_⟩, by rw [show i.val + 1 + (i.val + 1) + t = i.val + j.val + t by omega]⟩
          rw [show i.val + 1 + 1 = j.val by omega]; exact Nat.mod_eq_of_lt hj
        · refine ⟨j.val + 1, by omega, Or.inr ⟨Nat.mod_eq_of_lt (by omega), ?_⟩, by rw [show j.val + 1 + (j.val + 1) + t = i.val + j.val + t + n by omega, Nat.add_mod_right]⟩
          rw [show j.val + 1 + 1 = n by omega, Nat.mod_self]; exact x6.2.symm
        · refine ⟨0, h0, Or.inr ⟨by rw [show j.val + 1 = n by omega]; exact Nat.mod_self n, ?_⟩, by rw [show i.val + j.val + t = 0 + 0 + t + n by omega, Nat.add_mod_right]⟩
          rw [Nat.mod_eq_of_lt (by omega)]; exact x6.2.symm
      generalize hr : (i.val + j.val + t) % n = r at *
      have x8 := Nat.div_add_mod (v + v + t) n
      rw [x7] at x8
      have x9 : ∀ c, c < n → c + n - r < 2 * n → (v + (v + (c + n - r)) % n + t) % n = c := by
        intro c hc _
        rw [Nat.add_right_comm, Nat.add_mod_mod, show v + t + (v + (c + n - r)) = c + n * ((v + v + t) / n + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hc
      have y1 := x9 0 h0 (by omega)
      have y2 := x9 (m + 1) (by omega) (by omega)
      refine ⟨x1, x2, ⟨v, hv⟩, ⟨_, Nat.mod_lt (v + (0 + n - r)) h0⟩, ⟨_, Nat.mod_lt (v + (m + 1 + n - r)) h0⟩, x6, y1, y2, ?_, ?_⟩
      · rw [draw_page]
        show k.first m ((v + (v + (0 + n - r)) % n + t) % n) (level n v ((v + (0 + n - r)) % n)) = true
        rw [(level_exception hn hv (Nat.mod_lt _ h0) x1 x2 x7).1 y1, y1, k.first_zero, show r - 1 - 1 = r - 2 by omega]; exact x3
      · rw [draw_page]
        show k.first m ((v + (v + (m + 1 + n - r)) % n + t) % n) (level n v ((v + (m + 1 + n - r)) % n)) = true
        rw [(level_exception hn hv (Nat.mod_lt _ h0) x1 x2 x7).2 y2, y2, k.first_last]; exact x4
    · left
      rw [draw_page]
      exact k.first_true _ h3 h4 h5
  · refine Classical.byContradiction fun h5 => ?_
    have h6 : (draw n m t k).page i j = 0 := Classical.byContradiction fun h7 => h5 (Or.inl h7)
    have h7 : (draw n m t k).page i' j' = 0 := Classical.byContradiction fun h7 => h5 (Or.inr h7)
    rw [draw_page] at h6 h7
    have h8 := cross_level hn h1 h2 h3 j'.isLt h4
    rcases h4 with h4 | h4
    · rw [h4.1, k.first_zero] at h6
      rw [h4.2, k.first_last] at h7
      have := G.levels h6 h7
      omega
    · rw [h4.1, k.first_last] at h6
      rw [h4.2, k.first_zero] at h7
      have := G.levels h7 h6
      omega

/-- Two different codes or rotations give two different drawings, even if the pages are exchanged. -/
theorem draw_inj {t t' : Nat} (ht : t < n) (ht' : t' < n) {k k' : Code} (G : Good m k) (G' : Good m k')
    (h : (∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (draw n m t k).page i j = (draw n m t' k').page i j) ∨
      (∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (draw n m t k).page i j ≠ (draw n m t' k').page i j)) : t = t' ∧ k = k' := by
  have h0 : 0 < n := by omega
  -- the difference of the rotations
  obtain ⟨d, hd, hd'⟩ : ∃ d, d < n ∧ ∀ x, (x + t') % n = ((x + t) % n + d) % n := by
    refine ⟨(t' + n - t) % n, Nat.mod_lt _ h0, fun x => ?_⟩
    rw [← Nat.add_mod, show x + t + (t' + n - t) = x + t' + n by omega, Nat.add_mod_right]
  have key : (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = k'.first m ((r + d) % n) l) ∨ (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = !k'.first m ((r + d) % n) l) := by
    rcases h with h | h
    · left
      intro r l h1 h2 h3
      obtain ⟨i, j, h4, h5, h6, h7, h8⟩ := edge_exists hn t h1 h2 h3
      have h9 := h ⟨i, by omega⟩ ⟨j, h6⟩ h4 h5
      have e1 := draw_page (m := m) (t := t) (k := k) ⟨i, by omega⟩ ⟨j, h6⟩
      have e2 := draw_page (m := m) (t := t') (k := k') ⟨i, by omega⟩ ⟨j, h6⟩
      rw [← h9] at e2
      have e3 : k.first m ((i + j + t) % n) (level n i j) = true ↔ k'.first m ((i + j + t') % n) (level n i j) = true := e1.symm.trans e2
      rw [hd' (i + j), h7, h8] at e3
      exact Bool.eq_iff_iff.2 e3
    · right
      intro r l h1 h2 h3
      obtain ⟨i, j, h4, h5, h6, h7, h8⟩ := edge_exists hn t h1 h2 h3
      have h9 := h ⟨i, by omega⟩ ⟨j, h6⟩ h4 h5
      have two : ∀ x y : Fin 2, x ≠ y → (x = 0 ↔ ¬ y = 0) := by decide
      have e1 := draw_page (m := m) (t := t) (k := k) ⟨i, by omega⟩ ⟨j, h6⟩
      have e2 := draw_page (m := m) (t := t') (k := k') ⟨i, by omega⟩ ⟨j, h6⟩
      rw [two _ _ h9, e2] at e1
      have e3 : ¬ k'.first m ((i + j + t') % n) (level n i j) = true ↔ k.first m ((i + j + t) % n) (level n i j) = true := e1
      rw [hd' (i + j), h7, h8] at e3
      rcases Bool.eq_false_or_eq_true (k'.first m ((r + d) % n) l) with h10 | h10
      · rw [h10] at e3 ⊢
        exact Bool.eq_false_iff.2 fun h11 => e3.2 h11 rfl
      · rw [h10] at e3 ⊢
        exact e3.1 (by decide)
  have md : ∀ r c, r + d = c ∨ r + d = c + n → c < n → (r + d) % n = c := by
    intro r c h1 h2
    rcases h1 with h1 | h1
    · rw [h1]; exact Nat.mod_eq_of_lt h2
    · rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt h2
  -- the edges between opposite vertices
  have a0 : k.first m 0 (m - 1) = false := by rw [k.first_zero]; exact G.A_top hm
  have a1 : k.first m 1 (m - 1) = true := k.first_true _ (by omega) (by omega) (by omega)
  have a0' : k'.first m 0 (m - 1) = false := by rw [k'.first_zero]; exact G'.A_top hm
  have a1' : ∀ r, 1 ≤ r → r ≤ m → k'.first m r (m - 1) = true := fun r h1 h2 => k'.first_true _ h1 h2 (by omega)
  have a2' : ∀ r, m + 2 ≤ r → k'.first m r (m - 1) = false := fun r h1 => k'.first_big _ h1
  have E1 : ∀ {k : Code}, Good m k → k.E ≠ 1 ∧ k.E ≠ m := fun {k} G => by
    rcases Nat.eq_zero_or_pos k.E with h1 | h1
    · omega
    · have := G.exception (by omega); omega
  have ext : ∀ {x y : Nat}, x < 2 ^ (m - 1) → y < 2 ^ (m - 1) → (∀ l, 1 ≤ l → l + 1 ≤ m → x.testBit (l - 1) = y.testBit (l - 1)) → x = y := by
    intro x y h1 h2 h3
    refine Nat.eq_of_testBit_eq fun i => ?_
    rcases Nat.lt_or_ge i (m - 1) with h4 | h4
    · exact h3 (i + 1) (by omega) (by omega)
    · have h5 : 2 ^ (m - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h4
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 h5), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 h5)]
  rcases key with key | key
  · have b0 := key 0 (m - 1) h0 (by omega) (by omega)
    have b1 := key 1 (m - 1) (by omega) (by omega) (by omega)
    rw [a0, md 0 d (by omega) hd] at b0
    rw [a1] at b1
    have h1 : d = 0 := by
      refine Classical.byContradiction fun h1 => ?_
      rcases (by omega : d ≤ m ∨ d = m + 1 ∨ (m + 2 ≤ d ∧ d + 1 < n) ∨ d + 1 = n) with h2 | h2 | h2 | h2
      · rw [a1' d (by omega) h2] at b0; exact absurd b0 (by decide)
      · rw [md 1 (m + 2) (by omega) (by omega), a2' _ (by omega)] at b1; exact absurd b1 (by decide)
      · rw [md 1 (d + 1) (by omega) (by omega), a2' _ (by omega)] at b1; exact absurd b1 (by decide)
      · rw [md 1 0 (by omega) (by omega), a0'] at b1; exact absurd b1 (by decide)
    subst h1
    have key' : ∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = k'.first m r l := fun r l h1 h2 h3 => by
      have := key r l h1 h2 h3
      rwa [md r r (by omega) h1] at this
    refine ⟨?_, ?_⟩
    · have h2 := hd' 0
      rw [Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h2
      exact h2.symm
    · have hA : k.A = k'.A := ext G.bounds.1 G'.bounds.1 fun l h2 h3 => by
        have := key' 0 l h0 h2 h3
        rwa [k.first_zero, k'.first_zero] at this
      have hB : k.B = k'.B := ext G.bounds.2 G'.bounds.2 fun l h2 h3 => by
        have := key' (m + 1) l (by omega) h2 h3
        rwa [k.first_last, k'.first_last] at this
      have hE : ∀ {k k' : Code}, Good m k → (∀ r l, r < n → 1 ≤ l → l + 1 ≤ m → k.first m r l = k'.first m r l) → k.E ≠ 0 → k.E = k'.E := by
        intro k k' G key h2
        have h3 := G.exception h2
        have h4 := key k.E 1 (by omega) (by omega) (by omega)
        rw [k.first_mid _ (by omega) (by omega), k'.first_mid _ (by omega) (by omega), decide_eq_true ⟨rfl, rfl⟩] at h4
        refine Classical.byContradiction fun h5 => ?_
        rw [decide_eq_false fun h6 => h5 h6.2] at h4
        exact absurd h4 (by decide)
      have hE' : k.E = k'.E := by
        rcases Nat.eq_zero_or_pos k.E with h2 | h2
        · rcases Nat.eq_zero_or_pos k'.E with h3 | h3
          · rw [h2, h3]
          · exact (hE G' (fun r l h4 h5 h6 => (key' r l h4 h5 h6).symm) (by omega)).symm
        · exact hE G key' (by omega)
      cases k; cases k'
      simp only at hA hB hE'
      rw [hA, hB, hE']
  · exfalso
    have b0 := key 0 (m - 1) h0 (by omega) (by omega)
    have b1 := key 1 (m - 1) (by omega) (by omega) (by omega)
    rw [a0, md 0 d (by omega) hd] at b0
    rw [a1] at b1
    have c0 : k'.first m d (m - 1) = true := by revert b0; cases k'.first m d (m - 1) <;> decide
    have c1 : k'.first m ((1 + d) % n) (m - 1) = false := by revert b1; cases k'.first m ((1 + d) % n) (m - 1) <;> decide
    have h1 : d = m ∨ d = m + 1 := by
      refine Classical.byContradiction fun h1 => ?_
      rcases (by omega : d = 0 ∨ (1 ≤ d ∧ d + 1 ≤ m) ∨ m + 2 ≤ d) with h2 | h2 | h2
      · rw [h2, a0'] at c0; exact absurd c0 (by decide)
      · rw [md 1 (d + 1) (by omega) (by omega), a1' _ (by omega) (by omega)] at c1; exact absurd c1 (by decide)
      · rw [a2' d h2] at c0; exact absurd c0 (by decide)
    have all : ∀ {x y : Bool}, x = !y → (x = true ↔ y = false) := by decide
    have zero : ∀ {x : Nat}, x < 2 ^ (m - 1) → (∀ l, 1 ≤ l → l + 1 ≤ m → x.testBit (l - 1) = false) → x = 0 := fun h1 h2 =>
      ext h1 (Nat.two_pow_pos _) fun l h3 h4 => by rw [h2 l h3 h4, Nat.zero_testBit]
    rcases h1 with h1 | h1
    · have hB : k'.B = 0 := zero G'.bounds.2 fun l h2 h3 => by
        have h4 := key 1 l (by omega) h2 h3
        rw [md 1 (m + 1) (by omega) (by omega), k'.first_last] at h4
        exact (all h4).1 (k.first_true _ (by omega) (by omega) (by have := (E1 G).1; omega))
      have hA := (G'.B_zero hB).1
      refine G.B_not_full fun i hi => ?_
      have h4 := key (m + 1) (i + 1) (by omega) (by omega) (by omega)
      rw [md (m + 1) 0 (by omega) h0, k'.first_zero, hA, Nat.zero_testBit, k.first_last] at h4
      exact h4
    · have hB : k.B = 0 := zero G.bounds.2 fun l h2 h3 => by
        have h4 := key (m + 1) l (by omega) h2 h3
        rw [md (m + 1) 1 (by omega) (by omega), k'.first_true l (by omega) (by omega) (by have := (E1 G').1; omega), k.first_last] at h4
        exact h4
      have hA := (G.B_zero hB).1
      refine G'.B_not_full fun i hi => ?_
      have h4 := key 0 (i + 1) h0 (by omega) (by omega)
      rw [md 0 (m + 1) (by omega) (by omega), k'.first_last, k.first_zero, hA, Nat.zero_testBit] at h4
      revert h4
      show false = !k'.B.testBit i → _
      cases k'.B.testBit i <;> decide
end
end KPageCrossing
