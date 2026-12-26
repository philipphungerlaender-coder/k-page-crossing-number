import KPageCrossing.Degree
/-! One page, all graphs: lower bounds for the products `x y` by functions of one variable give a lower bound for the number of crossings. -/
namespace KPageCrossing

theorem near_ge (w L : Nat) (f : Nat → Nat) (hf : ∀ j, L ≤ j → f j = 0) : sumN w f ≤ sumN L fun j => if j < w then f j else 0 := by
  rw [← sumN_lt f w (L + w) (by omega), sumN_split, sumN_congr (n := w) (G := fun _ => 0) fun i _ => ?_, sumN_zero]
  · exact Nat.le_refl _
  · rw [hf _ (by omega)]; split <;> rfl
theorem near_le (w L : Nat) (f : Nat → Nat) : (sumN L fun j => if j < w then f j else 0) ≤ sumN w f := by
  rw [← sumN_lt f w (L + w) (by omega)]
  exact sumN_mono (fun j => if j < w then f j else 0) (by omega)

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n : Nat)
include hg
/-- The functions `H` (for the edges) and `V j` (for the pairs of vertices with `j` vertices between them) give lower bounds for the products `i k`. If the sum `hG` that belongs to a vertex is large enough, then
the graph has at least `(α - h0) e - (β + ∑ V0 j) n` crossings. -/
theorem points_ordered (H : Nat → Nat) (V : Nat → Nat → Nat) (V0 : Nat → Nat) (h0 α β J : Nat) (hV : ∀ j, V j 0 = 0) (hm : ∀ j i k, i ≤ k → V j i ≤ V j k)
    (hA : ∀ i k, H i + H k ≤ i * k + h0) (hB : ∀ j i k, V j i + V j k ≤ i * k + V0 j) (hC : ∀ j i k, H i + H k + (V j i + V j k) ≤ i * k + h0 + V0 j)
    (hG : ∀ p, α * p ≤ 2 * (sumN p H + sumN J fun j => V j (p - j - 1)) + β) : α * t2 n g ≤ X g n + h0 * t2 n g + (β + sumN J V0) * n := by
  let N : Nat → Nat → Nat := fun p j => V j (p - j - 1)
  -- one pair
  have h1 : ∀ a b, a < b → b < n → g a b * H (R g n a b) + g a b * H (U g a b) + ((if b - a - 1 < J then N (rp g n a) (b - a - 1) else 0) + if b - a - 1 < J then N (lp g b) (b - a - 1) else 0) ≤
      U g a b * R g n a b + (h0 * g a b + if b - a - 1 < J then V0 (b - a - 1) else 0) := by
    intro a b hab hb
    have a1 := rp_near n hg hab hb
    have a2 := lp_near hg hab
    have b1 := hm (b - a - 1) (rp g n a - (b - a - 1) - 1) (R g n a b) (by omega)
    have b2 := hm (b - a - 1) (lp g b - (b - a - 1) - 1) (U g a b) (by omega)
    have c1 := hA (R g n a b) (U g a b)
    have c2 := hB (b - a - 1) (R g n a b) (U g a b)
    have c3 := hC (b - a - 1) (R g n a b) (U g a b)
    rw [Nat.mul_comm (R g n a b)] at c1 c2 c3
    show _ + ((if _ then V (b - a - 1) (rp g n a - (b - a - 1) - 1) else 0) + if _ then V (b - a - 1) (lp g b - (b - a - 1) - 1) else 0) ≤ _
    by_cases hj : b - a - 1 < J
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
      rcases bit_cases (hg a b) with h | h
      · rw [h, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]; omega
      · rw [h, Nat.one_mul, Nat.one_mul, Nat.mul_one]; omega
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
      rcases bit_cases (hg a b) with h | h
      · rw [h, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]; omega
      · rw [h, Nat.one_mul, Nat.one_mul, Nat.mul_one]; omega
  have h2 := t2_le (n := n) h1
  rw [t2_add, t2_add, t2_add, t2_add, t2_add, t2_mul, ← X_middle, row_ranks n hg H, col_ranks n hg H] at h2
  -- the pairs with a small distance
  have e1 : (sumN n fun a => sumN J (N (rp g n a))) ≤ t2 n fun a b => if b - a - 1 < J then N (rp g n a) (b - a - 1) else 0 := by
    rw [t2_rows]
    refine sumN_le fun a _ => ?_
    refine Nat.le_trans (near_ge J (n - 1 - a) (N (rp g n a)) fun j hj => ?_) (Nat.le_of_eq (sumN_congr fun j _ => ?_))
    · have := R_le hg n a a
      show V j (rp g n a - j - 1) = 0
      rw [show rp g n a - j - 1 = 0 by unfold rp; omega, hV]
    · rw [show a + 1 + j - a - 1 = j by omega]
  have e2 : (sumN n fun b => sumN J (N (lp g b))) ≤ t2 n fun a b => if b - a - 1 < J then N (lp g b) (b - a - 1) else 0 := by
    refine sumN_le fun b _ => ?_
    rw [← sumN_rev fun a => if b - a - 1 < J then N (lp g b) (b - a - 1) else 0]
    refine Nat.le_trans (near_ge J b (N (lp g b)) fun j hj => ?_) (Nat.le_of_eq (sumN_congr fun j hj => ?_))
    · have := U_le hg b b
      show V j (lp g b - j - 1) = 0
      rw [show lp g b - j - 1 = 0 by unfold lp; omega, hV]
    · rw [show b - (b - 1 - j) - 1 = j by omega]
  have e3 : t2 n (fun a b => if b - a - 1 < J then V0 (b - a - 1) else 0) ≤ sumN J V0 * n := by
    rw [t2_rows, Nat.mul_comm, ← sumN_const]
    refine sumN_le fun a _ => Nat.le_trans (Nat.le_of_eq (sumN_congr fun j _ => ?_)) (near_le J (n - 1 - a) V0)
    rw [show a + 1 + j - a - 1 = j by omega]
  -- the terms of the vertices
  have e4 : ∀ d : Nat → Nat, α * sumN n d ≤ 2 * ((sumN n fun a => sumN (d a) H) + sumN n fun a => sumN J (N (d a))) + n * β := by
    intro d
    rw [← sumN_mul, ← sumN_add, ← sumN_mul, ← sumN_const, ← sumN_add]
    exact sumN_le fun a _ => hG (d a)
  have e5 := e4 (rp g n)
  have e6 := e4 (lp g)
  rw [← edges_right] at e5
  rw [← edges_left] at e6
  rw [Nat.add_mul, Nat.mul_comm β]
  omega
end
end KPageCrossing
