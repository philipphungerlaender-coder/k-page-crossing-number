import KPageCrossing.Equality
/-! The conditions for equality on the circle. The vertices are the natural numbers modulo `n`, and arcs are intervals of natural numbers. -/
namespace KPageCrossing

/-- number of neighbours of `a` among the vertices `p, …, p + l - 1` -/
def cnt (h : Nat → Nat → Nat) (a p l : Nat) : Nat := sumN l fun t => h a (p + t)

section
variable {h : Nat → Nat → Nat}
theorem cnt_add (a p l l' : Nat) : cnt h a p (l + l') = cnt h a p l + cnt h a (p + l) l' := by
  unfold cnt
  rw [sumN_split]
  congr 1
  exact sumN_congr fun t _ => by rw [Nat.add_assoc]
theorem cnt_one (a p : Nat) : cnt h a p 1 = h a p := by simp [cnt, sumN]
theorem cnt_zero_of {a p l : Nat} (H : ∀ t, p ≤ t → t < p + l → h a t = 0) : cnt h a p l = 0 := by
  unfold cnt
  rw [sumN_congr (G := fun _ => 0) fun t ht => H (p + t) (by omega) (by omega), sumN_zero]
theorem cnt_full_of {a p l : Nat} (H : ∀ t, p ≤ t → t < p + l → h a t = 1) : cnt h a p l = l := by
  unfold cnt
  rw [sumN_congr (G := fun _ => 1) fun t ht => H (p + t) (by omega) (by omega), sumN_const, Nat.mul_one]
/-- one summand -/
theorem cnt_split (a p l t : Nat) (h1 : p ≤ t) (h2 : t < p + l) : cnt h a p l = cnt h a p (t - p) + h a t + cnt h a (t + 1) (p + l - t - 1) := by
  have e : l = (t - p) + (1 + (p + l - t - 1)) := by omega
  have e1 := cnt_add (h := h) a p (t - p) (1 + (p + l - t - 1))
  rw [← e, cnt_add, cnt_one, show p + (t - p) = t by omega] at e1
  omega
end

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n)
include H
theorem cnt_le (a p l : Nat) : cnt h a p l ≤ l := by
  have h1 := sumN_le (n := l) (F := fun t => h a (p + t)) (G := fun _ => 1) fun t _ => H.le _ _
  rw [sumN_const, Nat.mul_one] at h1
  exact h1
theorem cnt_lt {a p l t : Nat} (h1 : p ≤ t) (h2 : t < p + l) (h3 : h a t = 0) : cnt h a p l < l := by
  have e1 := cnt_le H a p (t - p)
  have e2 := cnt_le H a (t + 1) (p + l - t - 1)
  rw [cnt_split a p l t h1 h2]; omega
theorem of_cnt_full {a p l t : Nat} (h0 : l ≤ cnt h a p l) (h1 : p ≤ t) (h2 : t < p + l) : h a t = 1 := by
  rcases bit_cases (H.le a t) with h3 | h3
  · have := cnt_lt H h1 h2 h3; omega
  · exact h3
theorem cnt_per (a p l : Nat) : cnt h (a + n) p l = cnt h a p l := sumN_congr fun _ _ => H.per _ _
theorem cnt_per' (a p l : Nat) : cnt h a (p + n) l = cnt h a p l := sumN_congr fun t _ => by rw [Nat.add_right_comm]; exact H.per' _ _

variable {m : Nat} (T : Tight h n m)
include T
theorem Tight.shift (s : Nat) : Tight (fun a b => h (a + s) (b + s)) n m where
  low := by
    rw [X_shift H, ← T.low]
    exact sumN_congr fun i _ => by rw [Y_shift H]
  weight := by rw [Y_shift H]; exact T.weight
/-- The conditions for the vertices `a < b < a + n`. The arc from `b` to `a + n` is cut into a part with `s` vertices next to `b` and a part with `t` vertices next to `a`.
The first number counts the neighbours of `a` in the first part, the second number counts the neighbours of `b` in the second part. -/
theorem cut (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) {a b s t : Nat} (hab : a < b) (e : b + 1 + s + t = a + n) :
    (cnt h a (b + 1) s = s ∨ cnt h b (b + 1 + s) t = t ∨ m ≤ cnt h a (b + 1) s + cnt h b (b + 1 + s) t + (1 - h a b) * (b - a - 1)) ∧
    (cnt h a (b + 1) s = 0 ∨ cnt h b (b + 1 + s) t = 0 ∨ m ≤ (1 - h a b) * (b - a - 1) ∨ cnt h a (b + 1) s + cnt h b (b + 1 + s) t + (1 - h a b) * (b - a - 1) ≤ m) := by
  have T' := T.shift H (b + 1 + s)
  have hg : ∀ x y, (fun x y => h (x + (b + 1 + s)) (y + (b + 1 + s))) x y ≤ 1 := fun x y => H.le _ _
  have h1 := tight_lower hg hm hn T' (a := t) (b := n - 1 - s) (by omega) (by omega)
  have h2 := tight_upper hg hm hn T' (a := t) (b := n - 1 - s) (by omega) (by omega)
  have e1 : R (fun x y => h (x + (b + 1 + s)) (y + (b + 1 + s))) n t (n - 1 - s) = cnt h a (b + 1) s := by
    unfold R cnt
    rw [show n - 1 - (n - 1 - s) = s by omega]
    refine sumN_congr fun j _ => ?_
    show h (t + (b + 1 + s)) (n - 1 - s + 1 + j + (b + 1 + s)) = h a (b + 1 + j)
    rw [show t + (b + 1 + s) = a + n by omega, show n - 1 - s + 1 + j + (b + 1 + s) = b + 1 + j + n by omega, H.per, H.per']
  have e2 : U (fun x y => h (x + (b + 1 + s)) (y + (b + 1 + s))) t (n - 1 - s) = cnt h b (b + 1 + s) t := by
    unfold U cnt
    refine sumN_congr fun j _ => ?_
    show h (j + (b + 1 + s)) (n - 1 - s + (b + 1 + s)) = h b (b + 1 + s + j)
    rw [show n - 1 - s + (b + 1 + s) = b + n by omega, H.per', H.symm, Nat.add_comm j]
  have e3 : h (t + (b + 1 + s)) (n - 1 - s + (b + 1 + s)) = h a b := by
    rw [show t + (b + 1 + s) = a + n by omega, show n - 1 - s + (b + 1 + s) = b + n by omega, H.per, H.per']
  unfold L at h1 h2
  rw [e1, e2] at h1 h2
  simp only [e3] at h1 h2
  rw [show n - 1 - s - t - 1 = b - a - 1 by omega] at h1 h2
  constructor
  · rcases h1 with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr h1)
  · rcases h2 with h2 | h2 | h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))
end
end KPageCrossing
