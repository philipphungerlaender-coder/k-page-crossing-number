import KPageCrossing.ThreeMovedSym
import KPageCrossing.ThreeSum
import KPageCrossing.Pairs
/-! Three pages: the number of the sorted drawings that are mapped to themselves by a reflection, for odd `n`. -/
namespace KPageCrossing

section
variable {n δ : Nat} (h1 : 3 ≤ δ) (h2 : 2 * δ + 2 ≤ n)
include h1 h2
/-- the lengths that do not cross themselves -/
theorem count_self (hδ : δ % 2 = 0) (hn : n % 2 = 1) (t : Nat) : ((lens n t).filter fun x => decide (2 * x ≤ δ ∨ 2 * n ≤ 2 * x + δ)).length = δ / 2 - 1 := by
  have e := length_filter_not (fun x => decide (2 * x ≤ δ ∨ 2 * n ≤ 2 * x + δ)) (lens n t)
  rw [length_lens] at e
  obtain ⟨u, hu⟩ : ∃ u, δ = 2 * u := ⟨δ / 2, by omega⟩
  have key := count_lens (n := n) (δ := δ) (by omega) (by omega) t (lo := u + 1 + (u + 1 + t) % 2) (hi := n - u - 1 - (n - u - 1 + t) % 2) (q := fun x => !decide (2 * x ≤ δ ∨ 2 * n ≤ 2 * x + δ)) (fun x x1 x2 x3 => by
    rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
/-- the number of codes that belong to drawings with a reflection, for odd `n` -/
theorem count_odd (hδ : δ % 2 = 0) (hn : n % 2 = 1) (t : Nat) : (Sm (tcodes n δ t) fun k => if MirrO n δ t k then 1 else 0) = 2 ^ (δ / 2 - 1) := by
  have hl : lens n (t + δ) = lens n t := lens_congr (by omega)
  have ne : lens n t ≠ [] := List.ne_nil_of_mem ((mem_lens (x := 2 + t % 2) (by omega)).2 (by omega))
  let g : List Nat → TCode := fun U => if U = [] then ⟨lens n t, [], []⟩ else ⟨U, [], U⟩
  have g0 : g [] = ⟨lens n t, [], []⟩ := ite_eq_left rfl
  have g1 : ∀ U, U ≠ [] → g U = ⟨U, [], U⟩ := fun U h => ite_eq_right h
  rw [← count_self h1 h2 hδ hn t, ← length_subl, ← List.length_map g]
  have inj : ∀ U U', g U = g U' → U = U' := fun U U' h => by
    by_cases a : U = [] <;> by_cases b : U' = []
    · rw [a, b]
    · rw [a, g0, g1 _ b] at h; exact absurd (congrArg TCode.S h).symm b
    · rw [b, g0, g1 _ a] at h; exact absurd (congrArg TCode.S h) a
    · rw [g1 _ a, g1 _ b] at h; exact congrArg TCode.S h
  refine count_by (nodup_tcodes t) (List.Pairwise.map _ (fun U U' h h' => h (inj U U' h')) (nodup_subl ((nodup_lens n t).filter _))) fun k => ?_
  rw [List.mem_map]
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hU := mem_subl.1 hU
    by_cases a : U = []
    · subst a
      rw [g0]
      exact ⟨mem_tcodes.2 ⟨ne, by rw [hl]; exact List.Sublist.refl _, List.nil_sublist _, List.nil_sublist _⟩, rfl, Or.inr ⟨rfl, hl.symm⟩⟩
    · rw [g1 _ a]
      refine ⟨mem_tcodes.2 ⟨a, by rw [hl]; exact hU.trans List.filter_sublist, List.nil_sublist _, sublist_filter (hU.trans List.filter_sublist) fun x hx => ?_⟩, rfl, Or.inl rfl⟩
      rw [Bool.and_eq_true]
      refine ⟨free_iff.2 fun y hy c => ?_, rfl⟩
      have a1 := List.mem_filter.1 (hU.subset hx)
      have a2 := List.mem_filter.1 (hU.subset hy)
      have a3 := (mem_lens (by omega)).1 a1.1
      have a4 := (mem_lens (by omega)).1 a2.1
      have a5 := of_decide_eq_true a1.2
      have a6 := of_decide_eq_true a2.2
      unfold Cr at c; omega
  · rintro ⟨hk, h3, h4⟩
    obtain ⟨b1, b2, b3, b4⟩ := mem_tcodes.1 hk
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tcode_mem (by omega) (by omega) hk
    rcases k with ⟨Y, W, S⟩
    have h3 : W = [] := h3
    subst h3
    rcases h4 with h4 | ⟨h4, h5⟩
    · have h4 : S = Y := h4
      subst h4
      refine ⟨S, mem_subl.2 (sublist_filter (b4.trans List.filter_sublist) fun x hx => decide_eq_true ?_), g1 _ b1⟩
      have c1 := a5 x x hx hx
      have c2 := a3 x hx
      unfold Cr at c1; omega
    · have h4 : S = [] := h4
      have h5 : Y = lens n (t + δ) := h5
      subst h4 h5
      exact ⟨[], mem_subl.2 (List.nil_sublist _), by rw [g0, hl]⟩
end
end KPageCrossing
