import KPageCrossing.OuterBound
/-! The upper bound for the number of edges of outer `q`-planar graphs, for arbitrary positions of the vertices. -/
namespace KPageCrossing.OuterPlanar

theorem sumN_part (F : Nat → Nat) {a k n : Nat} (h : a + k ≤ n) : sumN k (fun i => F (a + i)) ≤ sumN n F := by
  have h1 := sumN_split F a k
  have h2 := sumN_split F (a + k) (n - (a + k))
  rw [show a + k + (n - (a + k)) = n by omega] at h2
  omega
theorem sumN_parts (F : Nat → Nat) {x a k n : Nat} (hx : x ≤ a) (h : a + k ≤ n) : sumN x F + sumN k (fun i => F (a + i)) ≤ sumN n F := by
  have h1 := sumN_split F a k
  have h2 := sumN_split F (a + k) (n - (a + k))
  have h3 := sumN_split F x (a - x)
  rw [show a + k + (n - (a + k)) = n by omega] at h2
  rw [show x + (a - x) = a by omega] at h3
  omega

end KPageCrossing.OuterPlanar

namespace KPageCrossing
open OuterPlanar

/-- An upper bound for the number of edges of outer `q`-planar graphs: if every edge is crossed at most `q` times and `q ≤ (20 s)²`, then there are at most `(28 s + 3) n` edges. -/
theorem outer_planar_edges {n q s : Nat} (hs : 1 ≤ s) (hq : q ≤ (20 * s) * (20 * s)) (D : GraphDrawing n 1)
    (h : ∀ u v, D.pos u < D.pos v → D.page u v ≠ none → D.edgeCrossings u v ≤ q) : D.edges ≤ (28 * s + 3) * n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact Nat.zero_le _
  · obtain ⟨r, e1, e2⟩ := sorted h0 D.pos D.pos_inj
    let g : Nat → Nat → Nat := fun a b => if D.page (r a) (r b) ≠ none then 1 else 0
    have hg : ∀ a b, g a b ≤ 1 := fun a b => by show (if _ then 1 else 0) ≤ 1; split <;> omega
    have e3 : D.edges = initial g n n := by
      rw [initial_edges, ordered_edges D r e1 e2]
      refine t2_congr fun a b _ _ => ?_
      have h1 := code_lt (D.page (r a) (r b))
      by_cases h2 : D.page (r a) (r b) ≠ none
      · rw [ite_eq_left (h1.2 h2)]; exact (ite_eq_left h2).symm
      · rw [ite_eq_right fun h3 => h2 (h1.1 h3)]; exact (ite_eq_right h2).symm
    rw [e3]
    refine outer_ordered s hs n g ⟨hg, fun x y hxy hy h1 => ?_⟩
    have h2 : D.page (r x) (r y) ≠ none := Classical.byContradiction fun h3 => h1 (ite_eq_right h3)
    have h3 := h (r x) (r y) ((e2 x y (by omega) hy).2 hxy) h2
    have h4 : q ≤ 400 * (s * s) := by
      have : (20 * s) * (20 * s) = 400 * (s * s) := by grind
      omega
    refine Nat.le_trans ?_ (Nat.le_trans h3 h4)
    let F : Nat → Nat → Nat := fun a b => if (D.pos (r x) < D.pos (r a) ∧ D.pos (r a) < D.pos (r y)) ∧ (D.pos (r b) < D.pos (r x) ∨ D.pos (r y) < D.pos (r b)) ∧
      D.page (r x) (r y) ≠ none ∧ D.page (r a) (r b) = D.page (r x) (r y) then 1 else 0
    have h5 : D.edgeCrossings (r x) (r y) = sumN n fun a => sumN n fun b => F a b := by
      unfold GraphDrawing.edgeCrossings
      rw [e1]
      exact sumN_congr fun a _ => e1 _
    have one : ∀ a b, D.page a b ≠ none → D.page a b = D.page (r x) (r y) := by
      intro a b h6
      generalize D.page a b = o at *
      generalize D.page (r x) (r y) = o' at *
      cases o with
      | none => exact absurd rfl h6
      | some z =>
        cases o' with
        | none => exact absurd rfl h2
        | some z' => exact congrArg some (Fin.ext (by omega))
    have h6 : ∀ a b, x < a → a < y → b < n → (b < x ∨ y < b) → g a b ≤ F a b := by
      intro a b k1 k2 k3 k4
      by_cases k5 : D.page (r a) (r b) ≠ none
      · have : F a b = 1 := ite_eq_left ⟨⟨(e2 x a (by omega) (by omega)).2 k1, (e2 a y (by omega) hy).2 k2⟩, k4.imp (fun k => (e2 b x k3 (by omega)).2 k) (fun k => (e2 y b hy k3).2 k), h2, one _ _ k5⟩
        rw [this]; exact hg a b
      · have : g a b = 0 := ite_eq_right k5
        omega
    have h7 : ∀ a b, g a b = g b a := fun a b => by
      show (if D.page (r a) (r b) ≠ none then 1 else 0) = if D.page (r b) (r a) ≠ none then 1 else 0
      rw [D.page_symm]
    rw [h5]
    refine Nat.le_trans ?_ (sumN_part (fun a => sumN n fun b => F a b) (a := x + 1) (k := y - (x + 1)) (by omega))
    have h8 : box g 0 x (x + 1) y = sumN (y - (x + 1)) fun a => sumN x fun b => above g (0 + b) (x + 1 + a) := by
      unfold box; rw [Nat.sub_zero]; exact sumN_comm _ _ _
    unfold crossed
    rw [h8, box, ← sumN_add]
    refine sumN_le fun a ha => ?_
    refine Nat.le_trans (Nat.add_le_add ?_ ?_) (sumN_parts (fun b => F (x + 1 + a) b) (x := x) (a := y + 1) (k := n - (y + 1)) (by omega) (by omega))
    · refine sumN_le fun b hb => ?_
      have k1 := h6 (x + 1 + a) b (by omega) (by omega) (by omega) (Or.inl hb)
      rw [Nat.zero_add, above, ite_eq_left (by omega), h7]
      exact k1
    · refine sumN_le fun b hb => ?_
      have k1 := h6 (x + 1 + a) (y + 1 + b) (by omega) (by omega) (by omega) (Or.inr (by omega))
      rw [above, ite_eq_left (by omega)]
      exact k1
end KPageCrossing
