import KPageCrossing.Sides
/-! One page of a drawing of `K_n` with the least possible number of crossings, on the circle: two inequalities for every pair of vertices and every way to cut the circle. -/
namespace KPageCrossing

/-- The conditions for equality in the one-page inequality for `m`. The arc from `b` to `a + n` is cut before the vertex `p`. The conditions compare the number of neighbours of `a` in the first part,
the number of neighbours of `b` in the second part and the number of vertices between `a` and `b` if `a` and `b` are not joined by an edge. -/
structure Page (h : Nat → Nat → Nat) (n m : Nat) : Prop where
  H : Cyc h n
  le : ∀ a b p, a < b → b < p → p ≤ a + n → nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) ≤ m
  ge : ∀ a b p, a < b → b < p → p ≤ a + n → nb h a (b + 1) p = p - b - 1 ∨ nb h b p (a + n) = a + n - p ∨ m ≤ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) + 1

section
variable {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n)
include H
/-- the numbers for the page after a rotation -/
theorem cut_values {a b p : Nat} (h1 : a < b) (h2 : b < p) (h3 : p ≤ a + n) :
    R (fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) = nb h a (b + 1) p ∧ U (fun x y => h (x + p) (y + p)) (a + n - p) (b + n - p) = nb h b p (a + n) ∧
    L (fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) = nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) := by
  have e1 : R (fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) = nb h a (b + 1) p := by
    unfold R nb cnt
    rw [show n - 1 - (b + n - p) = p - (b + 1) by omega]
    refine sumN_congr fun j _ => ?_
    show h (a + n - p + p) (b + n - p + 1 + j + p) = h a (b + 1 + j)
    rw [show a + n - p + p = a + n by omega, show b + n - p + 1 + j + p = b + 1 + j + n by omega, H.per, H.per']
  have e2 : U (fun x y => h (x + p) (y + p)) (a + n - p) (b + n - p) = nb h b p (a + n) := by
    unfold U nb cnt
    refine sumN_congr fun j _ => ?_
    show h (j + p) (b + n - p + p) = h b (p + j)
    rw [show b + n - p + p = b + n by omega, H.per', H.symm, Nat.add_comm j]
  have e3 : h (a + n - p + p) (b + n - p + p) = h a b := by
    rw [show a + n - p + p = a + n by omega, show b + n - p + p = b + n by omega, H.per, H.per']
  refine ⟨e1, e2, ?_⟩
  unfold L
  rw [e1, e2]
  show _ + (1 - h (a + n - p + p) (b + n - p + p)) * _ = _
  rw [e3, show b + n - p - (a + n - p) - 1 = b - a - 1 by omega]
theorem sharp_shift {m : Nat} (p : Nat) : Sharp (fun x y => h (x + p) (y + p)) n m ↔ Sharp h n m := by
  unfold Sharp
  rw [X_shift H, sumN_congr fun i _ => by rw [Y_shift H]]

/-- equality in the one-page inequality, on the circle -/
theorem page_iff {m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) : Page h n m ↔ Sharp h n m := by
  constructor
  · intro P
    refine (sharp_pairs H.le hm hn).2 fun a b hab hb => ?_
    obtain ⟨e1, e2, e3⟩ := cut_values H (a := a) (b := b) (p := n) hab hb (by omega)
    have e : Sharp (fun x y => h (x + n) (y + n)) n m ↔ Sharp h n m := sharp_shift H n
    have f1 := P.le a b n hab hb (by omega)
    have f2 := P.ge a b n hab hb (by omega)
    have g1 : (fun x y => h (x + n) (y + n)) = h := funext fun x => funext fun y => by rw [H.per, H.per']
    rw [g1, show a + n - n = a by omega, show b + n - n = b by omega] at e1 e2 e3
    rw [e1, e2, e3]
    omega
  · intro S
    refine ⟨H, fun a b p h1 h2 h3 => ?_, fun a b p h1 h2 h3 => ?_⟩
    all_goals
      obtain ⟨e1, e2, e3⟩ := cut_values H h1 h2 h3
      have f := (sharp_pairs (g := fun x y => h (x + p) (y + p)) (fun x y => H.le _ _) hm hn).1 ((sharp_shift H p).2 S) (a + n - p) (b + n - p) (by omega) (by omega)
      rw [e1, e2, e3] at f
      omega
end

/-! ## Simple consequences -/
namespace Page
variable {h : Nat → Nat → Nat} {n m : Nat} (P : Page h n m)
include P
/-- the conditions for an edge, or for two consecutive vertices -/
theorem le_edge {a b p : Nat} (hab : a < b) (hb : h a b = 1 ∨ b = a + 1) (h1 : b < p) (h2 : p ≤ a + n) :
    nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) ≤ m := by
  have h3 := P.le a b p hab h1 h2
  have e : (1 - h a b) * (b - a - 1) = 0 := by
    rcases hb with hb | hb
    · rw [hb, Nat.sub_self, Nat.zero_mul]
    · rw [show b - a - 1 = 0 by omega, Nat.mul_zero]
  rw [e] at h3; exact h3
theorem ge_edge {a b p : Nat} (hab : a < b) (hb : h a b = 1 ∨ b = a + 1) (h1 : b < p) (h2 : p ≤ a + n) :
    nb h a (b + 1) p = p - b - 1 ∨ nb h b p (a + n) = a + n - p ∨ m ≤ nb h a (b + 1) p + nb h b p (a + n) + 1 := by
  have h3 := P.ge a b p hab h1 h2
  have e : (1 - h a b) * (b - a - 1) = 0 := by
    rcases hb with hb | hb
    · rw [hb, Nat.sub_self, Nat.zero_mul]
    · rw [show b - a - 1 = 0 by omega, Nat.mul_zero]
  rw [e] at h3; exact h3
/-- the conditions for a missing edge -/
theorem le_miss {a b p : Nat} (hab : a < b) (hb : h a b = 0) (h1 : b < p) (h2 : p ≤ a + n) :
    nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) + (b - a - 1) ≤ m := by
  have h3 := P.le a b p hab h1 h2
  rw [hb, Nat.sub_zero, Nat.one_mul] at h3; exact h3
theorem ge_miss {a b p : Nat} (hab : a < b) (hb : h a b = 0) (h1 : b < p) (h2 : p ≤ a + n) :
    nb h a (b + 1) p = p - b - 1 ∨ nb h b p (a + n) = a + n - p ∨ m ≤ nb h a (b + 1) p + nb h b p (a + n) + (b - a - 1) + 1 := by
  have h3 := P.ge a b p hab h1 h2
  rw [hb, Nat.sub_zero, Nat.one_mul] at h3; exact h3

/-- the number of diagonals at `v + 1`, if the two neighbours of this vertex on the circle are joined by an edge -/
theorem pole_le {v : Nat} (hn : 4 ≤ n) (hv : h v (v + 2) = 1) (hm : 1 ≤ m) : nb h (v + 1) (v + 3) (v + n) + 1 ≤ m := by
  have h1 := P.le_edge (a := v) (b := v + 1) (p := v + 3) (by omega) (Or.inr rfl) (by omega) (by omega)
  have e : nb h v (v + 1 + 1) (v + 3) = 1 := (nb_one v (v + 2)).trans hv
  rw [e] at h1; omega
/-- the number of diagonals at `v + 1`, if the two neighbours of this vertex on the circle are not joined by an edge -/
theorem pole_ge {v : Nat} (hn : m + 2 ≤ n) (hn' : 4 ≤ n) (hv : h v (v + 2) = 0) : m ≤ nb h (v + 1) (v + 3) (v + n) + 1 := by
  have h1 := P.ge_edge (a := v) (b := v + 1) (p := v + 3) (by omega) (Or.inr rfl) (by omega) (by omega)
  have e : nb h v (v + 1 + 1) (v + 3) = 0 := (nb_one v (v + 2)).trans hv
  rw [e] at h1; omega

/-- If the neighbours of `a` have a gap between `b` and `c`, then the other vertices are close to `a`, or `b` or `c` is as close to `a` as possible. -/
theorem gap (hm : 4 ≤ m) {a b c : Nat} (h1 : a < b) (h2 : b + 2 ≤ c) (h3 : c < a + n) (hb : h a b = 1) (hc : h a c = 1) (h0 : ∀ t, b < t → t < c → h a t = 0) :
    (b - a - 1) + (a + n - c - 1) + 1 ≤ m ∨ b = a + 2 ∨ c + 2 = a + n := by
  have H := P.H
  have hb2 : b ≠ a + 1 := by rintro rfl; have := H.next a; omega
  have hc2 : c + 1 ≠ a + n := fun e => by have := H.prev e; omega
  have hc' : h c (a + n) = 1 := by rw [H.per', H.symm]; exact hc
  -- the vertices `a` and `b`
  have p1 := P.ge_edge (a := a) (b := b) (p := c) h1 (Or.inl hb) (by omega) (by omega)
  have p2 := P.ge_edge (a := a) (b := b) (p := c + 1) h1 (Or.inl hb) (by omega) (by omega)
  have e1 : nb h a (b + 1) c = 0 := nb_zero fun t h4 h5 => h0 t (by omega) h5
  have e2 : nb h a (b + 1) (c + 1) = 1 := by rw [nb_add (r := c) (by omega) (by omega), e1, nb_one, hc]
  have e3 : nb h b c (a + n) = h b c + nb h b (c + 1) (a + n) := by rw [nb_add (r := c + 1) (by omega) (by omega), nb_one]
  have e4 := nb_le H b (c + 1) (a + n)
  have e5 := H.le b c
  -- the vertices `c` and `a`
  have p3 := P.ge_edge (a := c) (b := a + n) (p := b + n + 1) h3 (Or.inl hc') (by omega) (by omega)
  have p4 := P.ge_edge (a := c) (b := a + n) (p := b + n) h3 (Or.inl hc') (by omega) (by omega)
  have f1 : nb h (a + n) (b + n + 1) (c + n) = 0 := by rw [nb_per H, show b + n + 1 = b + 1 + n by omega, nb_per' H]; exact e1
  have f2 : nb h (a + n) (b + n) (c + n) = 1 := by rw [nb_per H, nb_per' H, nb_add (r := b + 1) (by omega) (by omega), nb_one, e1, hb]
  have f3 : nb h c (a + n + 1) (b + n + 1) = nb h c (a + n + 1) (b + n) + h c b := by rw [nb_add (r := b + n) (by omega) (by omega), nb_one, H.per']
  have f4 := nb_le H c (a + n + 1) (b + n)
  have f5 : h c b = h b c := H.symm _ _
  -- the vertices `b` and `c`
  have g1 : nb h b (c + 1) (a + n + 1) = nb h b (c + 1) (a + n) + 1 := by rw [nb_add (r := a + n) (by omega) (by omega), nb_one, H.per', H.symm b a, hb]
  have hbc : h b c = 1 := by
    refine Classical.byContradiction fun h4 => ?_
    have h5 : h b c = 0 := by omega
    have p5 := P.le_miss (a := b) (b := c) (p := a + n + 1) (by omega) h5 (by omega) (by omega)
    omega
  have p5 := P.le_edge (a := b) (b := c) (p := a + n + 1) (by omega) (Or.inl hbc) (by omega) (by omega)
  omega

end Page
end KPageCrossing
