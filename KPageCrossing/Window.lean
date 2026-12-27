import KPageCrossing.Zigzag
import KPageCrossing.Jumps
/-! A window of lengths `α, …, β` that are similar to the lengths `γ` and `γ + 1`. For these lengths, the boundary between the numbers `i - 1` and `i` divides at most one class. If it divides a class, then the distance between the next boundaries on both sides is `2 m + 1`. -/
namespace KPageCrossing

structure Win (n m α β γ : Nat) : Prop where
  low : 3 ≤ α
  le : α ≤ β
  ref : m ≤ γ + 1
  sum : m + 2 ≤ α + γ
  above : γ + 2 ≤ α + m
  below : β + 1 ≤ γ + m
  half : 2 * β ≤ n
  half' : 2 * γ + 2 ≤ n
  hn : 9 ≤ n
  hm : 5 ≤ m
  hmn : 2 * m + 1 ≤ n

namespace Numb
variable {P : Nat → Nat → Nat} {n k m α β γ : Nat} (Q : Numb P n k m) (w : Win n m α β γ)
include Q w
theorem cut_gap {i d d' : Nat} (h : Cut P n γ i d) (h' : Cut P n γ (i + 1) d') : d + m ≤ d' ∧ d' ≤ d + m + 1 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := w
  have h1 := h.pos
  constructor
  · have h2 := (h.iff (d - 1) (by omega)).2 (by omega)
    have h3 := Q.cel_near (c := d - 1) (l := γ + (d - 1 + γ) % 2) (l' := γ + (d - 1 + m + γ) % 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4 := (h'.iff (d - 1 + m) (by omega)).1 (Nat.lt_of_le_of_lt h3 (Nat.succ_lt_succ h2))
    omega
  · refine Classical.byContradiction fun h2 => ?_
    have h3 := (h'.iff (d + (m + 1)) (by omega)).2 (by omega)
    have h4 := Q.cel_far (c := d) (l := γ + (d + γ) % 2) (l' := γ + (d + (m + 1) + γ) % 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5 : zig P γ d < i := Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt h4 h3)
    have := (h.iff d (by omega)).1 h5
    omega
/-- the classes behind the divided class -/
theorem row_ge {i d' c l : Nat} (h' : Cut P n γ (i + 1) d') (h1 : α ≤ l) (h2 : l ≤ β) (h3 : n ≤ c) (h4 : (c + l) % 2 = 0) (h5 : d' ≤ c + m) : i ≤ cel P c l := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := w
  have h6 := Q.cel_near (c := c) (l := l) (l' := γ + (c + m + γ) % 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h7 : ¬ zig P γ (c + m) < i + 1 := fun h => by have := (h'.iff (c + m) (by omega)).1 h; omega
  have h8 : zig P γ (c + m) = cel P (c + m) (γ + (c + m + γ) % 2) := rfl
  omega
/-- the classes before the divided class -/
theorem row_lt {i d' c l : Nat} (h' : Cut P n γ (i + 1) d') (h1 : α ≤ l) (h2 : l ≤ β) (h3 : n ≤ c) (h4 : (c + l) % 2 = 0) (h5 : c + (m + 1) < d') : cel P c l < i := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := w
  have h6 := Q.cel_far (c := c) (l := l) (l' := γ + (c + (m + 1) + γ) % 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h7 : zig P γ (c + (m + 1)) < i + 1 := (h'.iff (c + (m + 1)) (by omega)).2 h5
  have h8 : zig P γ (c + (m + 1)) = cel P (c + (m + 1)) (γ + (c + (m + 1) + γ) % 2) := rfl
  omega
/-- If the boundary before the number `j + 1` divides the class `e`, then the distance between the next boundaries on both sides is `2 m + 1`. -/
theorem free_gap {j d d' e l₁ l₂ : Nat} (h : Cut P n γ j d) (he : e + (m + 1) = d') (a1 : α ≤ l₁) (a2 : l₁ ≤ β) (a3 : α ≤ l₂) (a4 : l₂ ≤ β)
    (a5 : (e + l₁) % 2 = 0) (a6 : (e + l₂) % 2 = 0) (h1 : cel P e l₁ < j + 1) (h2 : j + 1 ≤ cel P e l₂) (h3 : d + 2 * m ≤ d') (h4 : d' ≤ d + 2 * m + 2) : d' = d + 2 * m + 1 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := w
  have h5 := h.pos
  have h6 : d ≤ e - m := by
    refine Classical.byContradiction fun h6 => ?_
    have h7 : zig P γ (e - m) < j := (h.iff (e - m) (by omega)).2 (by omega)
    have h8 := Q.cel_near (c := e - m) (l := γ + (e - m + γ) % 2) (l' := l₂) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show e - m + m = e by omega] at h8
    have h9 : zig P γ (e - m) = cel P (e - m) (γ + (e - m + γ) % 2) := rfl
    omega
  have h7 : e - (m + 1) < d := by
    refine Classical.byContradiction fun h7 => ?_
    have h8 := Q.cel_far (c := e - (m + 1)) (l := γ + (e - (m + 1) + γ) % 2) (l' := l₁) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show e - (m + 1) + (m + 1) = e by omega] at h8
    have h9 : zig P γ (e - (m + 1)) = cel P (e - (m + 1)) (γ + (e - (m + 1) + γ) % 2) := rfl
    have := (h.iff (e - (m + 1)) (by omega)).1 (by omega)
    omega
  omega
theorem win_near {e u v : Nat} (hen : n ≤ e) (a1 : α ≤ u) (a2 : u ≤ β) (a3 : (e + u) % 2 = 0) (b1 : α ≤ v) (b2 : v ≤ β) (b3 : (e + m + v) % 2 = 0) (h : m + 2 ≤ u + v) (c1 : u < v + m) (c2 : v < u + m) : cel P (e + m) v ≤ cel P e u + 1 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := w
  exact Q.cel_near (by omega) (by omega) (by omega) (by omega) (by omega) a3 b3 c1 c2 (by omega) (by omega)
theorem win_far {e u v : Nat} (hen : n ≤ e) (a1 : α ≤ u) (a2 : u ≤ β) (a3 : (e + u) % 2 = 0) (b1 : α ≤ v) (b2 : v ≤ β) (b3 : (e + (m + 1) + v) % 2 = 0) (h : m + 2 ≤ u + v) (c1 : u < v + m) (c2 : v < u + m) : cel P e u + 1 ≤ cel P (e + (m + 1)) v := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := w
  exact Q.cel_far (by omega) (by omega) (by omega) (by omega) (by omega) a3 b3 (by omega) (by omega) (by omega) (by omega)
/-- If two consecutive boundaries divide the diagonals of the lengths `u₁`, `u₂` in the class `e` and the diagonals of the lengths `v₁`, `v₂` in the class `e'`, then not all of these diagonals cross. -/
theorem free_two {i e e' u₁ u₂ v₁ v₂ : Nat} (hen : n ≤ e) (h1 : e' = e + m ∨ e' = e + (m + 1)) (a1 : α ≤ u₁) (a2 : u₁ ≤ β) (a3 : α ≤ u₂) (a4 : u₂ ≤ β) (a5 : (e + u₁) % 2 = 0) (a6 : (e + u₂) % 2 = 0)
    (b1 : α ≤ v₁) (b2 : v₁ ≤ β) (b3 : α ≤ v₂) (b4 : v₂ ≤ β) (b5 : (e' + v₁) % 2 = 0) (b6 : (e' + v₂) % 2 = 0) (h2 : cel P e u₁ < i) (h3 : i ≤ cel P e u₂) (h4 : cel P e' v₁ < i + 1) (h5 : i + 1 ≤ cel P e' v₂)
    (h6 : m + 2 ≤ u₁ + v₂) (h7 : m + 2 ≤ u₂ + v₁) (c1 : u₁ < v₂ + m) (c2 : v₂ < u₁ + m) (c3 : u₂ < v₁ + m) (c4 : v₁ < u₂ + m) : False := by
  rcases h1 with rfl | rfl
  · exact absurd (Nat.lt_of_lt_of_le h5 (Q.win_near w hen a1 a2 a5 b3 b4 b6 h6 c1 c2)) (Nat.not_lt.2 h2)
  · exact absurd (Nat.lt_of_le_of_lt (Q.win_far w hen a3 a4 a6 b1 b2 b5 h7 c3 c4) h4) (Nat.not_lt.2 (Nat.succ_le_succ h3))
end Numb
end KPageCrossing
