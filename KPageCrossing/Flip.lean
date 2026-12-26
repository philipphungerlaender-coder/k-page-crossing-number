import KPageCrossing.Form
import KPageCrossing.Divided
/-! Two pages and `n = 2 m + 1` vertices: all drawings of the shape in `Form` have the least possible number of crossings. -/
namespace KPageCrossing

/-! ## Moving an edge that cuts off one vertex -/
/-- the edge between `0` and `2` -/
def tip (a b : Nat) : Nat := if a = 0 ∧ b = 2 then 1 else 0
theorem tip_zero {a b : Nat} (h : ¬ (a = 0 ∧ b = 2)) : tip a b = 0 := ite_eq_right h
theorem sumN_all_zero {n : Nat} {F : Nat → Nat} (h : ∀ i, i < n → F i = 0) : sumN n F = 0 := sumN_eq_zero.2 h
theorem between_tip (f : Nat → Nat → Nat) (k : Nat) : between f tip (k + 3) = nb f 1 3 (k + 3) := by
  have e1 : between f tip (k + 3) = t4 (k + 2 + 1) fun a b c d => tip a c * f b d := t4_congr fun a b c d h1 _ _ _ => by rw [tip_zero (a := b) (by omega), Nat.mul_zero, Nat.zero_add]
  have z1 : t4 (k + 2) (fun a b c d => tip (a + 1) (c + 1) * f (b + 1) (d + 1)) = 0 := t4_eq_zero.2 fun a b c d _ _ _ _ => by rw [tip_zero (by omega), Nat.zero_mul]
  have z2 : t3 (k + 1) (fun b c d => tip 0 (c + 1 + 1) * f (b + 1 + 1) (d + 1 + 1)) = 0 := by
    unfold t3 t2
    exact sumN_all_zero fun d _ => sumN_all_zero fun c hc => sumN_all_zero fun b hb => Nat.mul_eq_zero.2 (Or.inl (tip_zero (by omega)))
  have z3 : t2 k (fun c d => tip 0 (c + 1 + 1 + 1) * f (0 + 1) (d + 1 + 1 + 1)) = 0 := by
    unfold t2
    exact sumN_all_zero fun d _ => sumN_all_zero fun c hc => Nat.mul_eq_zero.2 (Or.inl (tip_zero (by omega)))
  rw [e1, t4_first, z1, Nat.zero_add, t3_first (fun b c d => tip 0 (c + 1) * f (b + 1) (d + 1)) (k + 1), z2, Nat.zero_add, t2_first (fun c d => tip 0 (c + 1 + 1) * f (0 + 1) (d + 1 + 1)) k, z3, Nat.zero_add]
  unfold nb cnt
  rw [show k + 3 - 3 = k by omega]
  refine sumN_congr fun d _ => ?_
  rw [show tip 0 (0 + 1 + 1) = 1 from ite_eq_left ⟨rfl, rfl⟩, Nat.one_mul, show d + 1 + 1 + 1 = 3 + d by omega]
theorem weight_tip (k : Nat) : ∀ m, sumN (m + 1) (Y tip (k + 4)) = m
  | 0 => by
    show 0 + Y tip (k + 4) 0 = 0
    rw [Nat.zero_add]
    unfold Y t2
    exact sumN_all_zero fun b _ => sumN_all_zero fun a _ => Nat.mul_eq_zero.2 (Or.inr (by unfold lev; omega))
  | m + 1 => by
    show sumN (m + 1) (Y tip (k + 4)) + Y tip (k + 4) (m + 1) = m + 1
    rw [weight_tip k m]
    congr 1
    have z1 : t2 (k + 3) (fun a b => tip (a + 1) (b + 1) * lev (k + 4) (m + 1) (a + 1) (b + 1)) = 0 := by
      unfold t2
      exact sumN_all_zero fun b _ => sumN_all_zero fun a _ => Nat.mul_eq_zero.2 (Or.inl (tip_zero (by omega)))
    have e : Y tip (k + 4) (m + 1) = t2 (k + 3 + 1) fun a b => tip a b * lev (k + 4) (m + 1) a b := rfl
    rw [e, t2_first, z1, Nat.zero_add, sumN_first, sumN_first, sumN_all_zero fun i _ => by rw [tip_zero (by omega), Nat.zero_mul]]
    rw [show tip 0 (0 + 1) = 0 from tip_zero (by omega), show tip 0 (0 + 1 + 1) = 1 from ite_eq_left ⟨rfl, rfl⟩]
    unfold lev out; omega
/-- An edge that cuts off one vertex can be added to a page or deleted if this vertex has `m - 1` other neighbours on this page. -/
theorem flip_sharp {f g : Nat → Nat → Nat} {n m : Nat} (hn : 4 ≤ n) (H : ∀ a b, a < b → b < n → g a b = f a b + tip a b) (hd : nb f 1 3 n + 1 = m) : Sharp f n m ↔ Sharp g n m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h1 : Sharp g (k + 4) m ↔ Sharp (fun a b => f a b + tip a b) (k + 4) m := ⟨Sharp.congr H, Sharp.congr fun a b h1 h2 => (H a b h1 h2).symm⟩
  have h2 := between_tip f (k + 1)
  have h3 := weight_tip k (nb f 1 3 (k + 4))
  rw [hd] at h3
  have h4 : X tip (k + 4) = 0 := t4_eq_zero.2 fun a b c d h _ _ _ => by rw [tip_zero (a := b) (by omega), Nat.mul_zero]
  rw [h1, sharp_iff, sharp_iff, X_add, sumY_add, h4, show between f tip (k + 4) = nb f 1 3 (k + 4) from h2]
  omega

theorem Sharp.shift {h : Nat → Nat → Nat} {n m : Nat} (H : Cyc h n) (s : Nat) : Sharp (fun x y => h (x + s) (y + s)) n m ↔ Sharp h n m := by
  have e : Y (fun x y => h (x + s) (y + s)) n = Y h n := funext fun i => Y_shift H i s
  rw [sharp_iff, sharp_iff, X_shift H, e]
/-- edges from `v` in the same class -/
theorem Cyc.same {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {v u z t : Nat} (e : (v + u + t) % n = (v + z + t) % n) : h v u = h v z := by
  have main : ∀ {x y : Nat}, x ≤ y → (v + x + t) % n = (v + y + t) % n → h v x = h v y := by
    intro x y h1 h2
    have h3 : (y - x) % n = 0 := by
      have h4 := Nat.sub_mod_eq_zero_of_mod_eq h2.symm
      rwa [show v + y + t - (v + x + t) = y - x by omega] at h4
    have h4 := H.mul ((y - x) / n) x v
    have h5 := Nat.div_add_mod (y - x) n
    rw [h3, Nat.mul_comm] at h5
    rw [show x + (y - x) / n * n = y by omega] at h4
    rw [H.symm v x, H.symm v y]; exact h4.symm
  rcases Nat.le_total u z with h1 | h1
  · exact main h1 e
  · exact (main h1 e.symm).symm

/-! ## Drawings without exceptions -/
section
variable {h h' : Nat → Nat → Nat} {n m t : Nat} (hm : 1 ≤ m) (hn : n = 2 * m + 1) (hh : ∀ a b, h a b ≤ 1) (hh' : ∀ a b, h' a b ≤ 1)
  (hs : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → h a b + h' a b = 1)
  (b1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → m + 2 ≤ (a + b + t) % n → h' a b = 1)
  (b2 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1)
  (b3 : ∀ a a' b b', a < a' → a' < b → b < b' → b' < n → (((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) → h a b = 0 ∨ h a' b' = 0)
include hm hn hh hh' hs b1 b2 b3
theorem sharp_of_classes : Sharp h n m ∧ Sharp h' n m := by
  constructor
  · refine (page_large (r := m) (t := t) b2 (fun a b h1 h2 h3 h4 => ?_) hh hm (by omega) rfl).2 fun a b x y h1 h2 h3 h4 h5 => b3 a b x y h1 h2 h3 h4 h5
    have := hs a b h1 h2 h3
    have := b1 a b h1 h2 h3 (by omega)
    omega
  · have cl : ∀ x, x % n < n ∧ ((m + 2 ≤ x % n ∧ (x + m) % n = x % n - m - 1) ∨ (x % n = m + 1 ∧ (x + m) % n = 0) ∨ (x % n ≤ m ∧ (x + m) % n = x % n + m)) := by
      intro x
      have h1 := Nat.mod_lt x (show 0 < n by omega)
      have h2 : (x + m) % n = (x % n + m) % n := by rw [Nat.mod_add_mod]
      refine ⟨h1, ?_⟩
      rcases (by omega : m + 2 ≤ x % n ∨ x % n = m + 1 ∨ x % n ≤ m) with h3 | h3 | h3
      · left; exact ⟨h3, by rw [h2, mod_sub (by omega) (by omega)]; omega⟩
      · right; left; exact ⟨h3, by rw [h2, mod_sub (by omega) (by omega)]; omega⟩
      · right; right; exact ⟨h3, by rw [h2, Nat.mod_eq_of_lt (by omega)]⟩
    have e : ∀ a b, a + b + (t + m) = a + b + t + m := fun a b => by omega
    refine (page_small (r := m - 1) (t := t + m) (fun a b h1 h2 h3 h4 h5 => ?_) (fun a b h1 h2 h3 h4 => ?_) hh' hm (by omega) (by omega)).2 fun a b x y h1 h2 h3 h4 h5 => ?_
    · rw [e] at h4 h5
      have := cl (a + b + t)
      exact b1 a b h1 h2 h3 (by omega)
    · rw [e] at h4
      have := cl (a + b + t)
      have := hs a b h1 h2 h3
      have := b2 a b h1 h2 h3 (by omega) (by omega)
      omega
    · rw [e, e] at h5
      have h6 := cl (a + x + t)
      have h7 := cl (b + y + t)
      have h8 := hs a x (by omega) (by omega) (by omega)
      have h9 := hs b y (by omega) (by omega) (by omega)
      have h10 := b3 a b x y h1 h2 h3 h4 (by omega)
      omega
end

/-! ## The exception -/
section
variable {h h' : Nat → Nat → Nat} {n m t : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1) (H : Cyc h n) (H' : Cyc h' n) (hs : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h a b + h' a b = 1) (F : Form h h' n m t)
include hm hn H H' hs F
/-- The edge between `0` and `2` is an exception. Then there are no others, and the vertex `1` has `m - 1` neighbours on both pages. -/
theorem sharp_of_tip (h1 : 1 ≤ (0 + 2 + t) % n) (h2 : (0 + 2 + t) % n ≤ m) (h3 : h 0 2 ≠ 1) : Sharp h n m ∧ Sharp h' n m := by
  rcases F.red 0 2 (by omega) (by omega) h1 h2 with h4 | ⟨h4, h5, v, u, w, h6, h7, h8, h9, h10⟩
  · exact absurd h4 h3
  obtain rfl : v = 1 := by omega
  -- the class of the edge between `x` and `y` is `x + y + d - 2`
  have hq := Nat.div_add_mod (0 + 2 + t) n
  generalize hd : (0 + 2 + t) % n = d at *
  generalize (0 + 2 + t) / n = q at *
  have cl : ∀ X c k, c < n → X + d = c + 2 + n * k → (X + t) % n = c := by
    intro X c k h11 h12
    rw [show X + t = c + n * (k + q) by rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h11]
  have hu : h 1 (n + 1 - d) = 1 := by rw [← H.same (h7.trans (cl (1 + (n + 1 - d)) 0 1 (by omega) (by omega)).symm)]; exact h9
  have hw : h 1 (m + 2 - d) = 1 := by rw [← H.same (h8.trans (cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega)).symm)]; exact h10
  -- the neighbours of `1`
  have c1 : ∀ z, 3 ≤ z → z < m + 3 - d → h 1 z = 1 := by
    intro z z1 z2
    rcases Nat.eq_or_lt_of_le (show z ≤ m + 2 - d by omega) with z3 | z3
    · rw [z3]; exact hw
    have z4 := cl (1 + z) (z + d - 1) 0 (by omega) (by omega)
    rcases F.red 1 z (by omega) (by omega) (by omega) (by omega) with z5 | ⟨_, _, v, u', w', z6, z7, z8, z9, z10⟩
    · exact z5
    · exfalso
      obtain rfl : v = 2 := by omega
      have z11 : h 2 (n - d) = 1 := by rw [← H.same (z7.trans (cl (2 + (n - d)) 0 1 (by omega) (by omega)).symm)]; exact z9
      have z12 := F.cross 1 2 (m + 2 - d) (n - d) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega), cl (2 + (n - d)) 0 1 (by omega) (by omega)⟩)
      omega
  have c2 : ∀ z, m + 3 - d ≤ z → z < n + 1 - d → h 1 z = 0 := by
    intro z z1 z2
    have z3 := cl (1 + z) (z + d - 1) 0 (by omega) (by omega)
    have z4 := F.blue 1 z (by omega) (by omega) (by omega)
    have z5 := hs 1 z (by omega) (by omega)
    omega
  have c3 : ∀ z, n + 1 - d ≤ z → z < n → h 1 z = 1 := by
    intro z z1 z2
    rcases Nat.eq_or_lt_of_le z1 with z3 | z3
    · rw [← z3]; exact hu
    have z4 := cl (1 + z) (z + d - 1 - n) 1 (by omega) (by omega)
    rcases F.red 1 z (by omega) (by omega) (by omega) (by omega) with z5 | ⟨_, _, v, u', w', z6, z7, z8, z9, z10⟩
    · exact z5
    · exfalso
      obtain rfl : v = n := by omega
      have z11 : h 0 (m + 3 - d) = 1 := by
        have := H.same (z8.trans (cl (v + (m + 3 - d)) (m + 1) 1 (by omega) (by omega)).symm)
        have e := H.per 0 (m + 3 - d)
        rw [Nat.zero_add] at e
        rw [← e, ← this]; exact z10
      have z12 := F.cross 0 1 (m + 3 - d) (v + 1 - d) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨cl (0 + (m + 3 - d)) (m + 1) 0 (by omega) (by omega), cl (1 + (v + 1 - d)) 0 1 (by omega) (by omega)⟩)
      omega
  have deg : nb h 1 3 n + 1 = m := by
    rw [nb_add (r := m + 3 - d) (by omega) (by omega), nb_add (p := m + 3 - d) (r := n + 1 - d) (by omega) (by omega), nb_full c1, nb_zero c2, nb_full c3]; omega
  have deg' : nb h' 1 3 n + 1 = m := by
    have e : nb h 1 3 n + nb h' 1 3 n = n - 3 := by
      unfold nb cnt
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun x hx => hs _ _ (by omega) (by omega), sumN_const, Nat.mul_one]
    omega
  -- there is no other exception
  have only : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → ¬ (a = 0 ∧ b = 2) → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ m → h a b = 1 := by
    intro a b y1 y2 y3 y4 y5 y6
    rcases F.red a b y1 y2 y5 y6 with y7 | ⟨y7, y8, v, u', w', y9, y10, y11, y12, y13⟩
    · exact y7
    exfalso
    have hv : 2 ≤ v ∧ v ≤ n := by omega
    -- the class of the exception
    have y14 : ∃ j, j ≤ 2 ∧ 2 * v + d = (a + b + t) % n + 2 + n * j := by
      have x1 := Nat.div_add_mod (a + b + t) n
      generalize (a + b + t) % n = c at *
      generalize (a + b + t) / n = q' at *
      have x2 : ∃ i, i ≤ 1 ∧ 2 * v + d + n * q = c + 2 + n * (q' + i) := by
        rcases y9 with y9 | y9
        · exact ⟨0, by omega, by rw [Nat.add_zero q']; omega⟩
        · exact ⟨1, by omega, by rw [Nat.mul_add]; omega⟩
      obtain ⟨i, _, x3⟩ := x2
      rcases Nat.lt_or_ge (q' + i) q with x4 | x4
      · have := Nat.mul_le_mul_left n x4
        rw [Nat.mul_succ] at this
        omega
      · refine ⟨q' + i - q, ?_, ?_⟩
        · refine Classical.byContradiction fun x5 => ?_
          have := Nat.mul_le_mul_left n (show q + 3 ≤ q' + i by omega)
          rw [Nat.mul_add] at this
          omega
        · rw [Nat.mul_sub]
          have := Nat.mul_le_mul_left n x4
          omega
    generalize (a + b + t) % n = c at *
    have w1 : ∀ z k, v + z + d = 2 + n * k → h v z = 1 := fun z k x1 => by rw [← H.same (y10.trans (cl (v + z) 0 k (by omega) (by omega)).symm)]; exact y12
    have w2 : ∀ z k, v + z + d = m + 1 + 2 + n * k → h v z = 1 := fun z k x1 => by rw [← H.same (y11.trans (cl (v + z) (m + 1) k (by omega) (by omega)).symm)]; exact y13
    obtain ⟨j, x1, x2⟩ := y14
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · have x3 := F.cross 1 v (m + 2 - d) (n + 2 - d - v) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega), cl (v + (n + 2 - d - v)) 0 1 (by omega) (by omega)⟩)
      have := w1 (n + 2 - d - v) 1 (by omega)
      omega
    · rcases Nat.lt_or_ge (m + 1) v with x3 | x3
      · have x4 := F.cross 1 (n + 2 - d - v) (m + 2 - d) v (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨cl (1 + (m + 2 - d)) (m + 1) 0 (by omega) (by omega), cl (n + 2 - d - v + v) 0 1 (by omega) (by omega)⟩)
        have := w1 (n + 2 - d - v) 1 (by omega)
        rw [H.symm (n + 2 - d - v) v] at x4
        omega
      · have x4 := F.cross 1 v (n + 1 - d) (m + 3 + n - d - v) (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨cl (1 + (n + 1 - d)) 0 1 (by omega) (by omega), cl (v + (m + 3 + n - d - v)) (m + 1) 1 (by omega) (by omega)⟩)
        have := w2 (m + 3 + n - d - v) 1 (by omega)
        omega
    · have x4 := F.cross v (n + 1) (m + 3 + 2 * n - d - v) (2 * n + 1 - d) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨cl (v + (m + 3 + 2 * n - d - v)) (m + 1) 2 (by omega) (by omega), cl (n + 1 + (2 * n + 1 - d)) 0 3 (by omega) (by omega)⟩)
      have x5 := w2 (m + 3 + 2 * n - d - v) 2 (by omega)
      have x6 : h (n + 1) (2 * n + 1 - d) = 1 := (H.move (a := 1) (b := n + 1 - d) (Or.inr (by omega)) (Or.inr (by omega))).trans hu
      omega
  -- move the edge back
  have z0 : h 0 2 = 0 := by have := H.le 0 2; omega
  have z0' : h' 0 2 = 1 := by have := hs 0 2 (by omega) (by omega); omega
  have key := sharp_of_classes (h := fun a b => if a = 0 ∧ b = 2 then 1 else h a b) (h' := fun a b => if a = 0 ∧ b = 2 then 0 else h' a b) (t := t) (by omega) hn
    (fun a b => by split; exact Nat.le_refl 1; exact H.le _ _) (fun a b => by split; exact Nat.zero_le 1; exact H'.le _ _)
    (fun a b y1 y2 _ => by split; rfl; exact hs a b y1 y2)
    (fun a b y1 y2 y3 y4 => by
      split
      · next y5 => rw [y5.1, y5.2] at y4; omega
      · exact F.blue a b y1 y2 y4)
    (fun a b y1 y2 y3 y4 y5 => by
      split
      · rfl
      · next y6 => exact only a b y1 y2 y3 y6 y4 y5)
    (fun a a' b b' y1 y2 y3 y4 y5 => by
      have y6 := F.cross a a' b b' y1 y2 y3 (by omega) y5
      rw [ite_eq_right (c := a = 0 ∧ b = 2) fun y7 => by rw [y7.1, y7.2] at y5; omega, ite_eq_right (c := a' = 0 ∧ b' = 2) fun y7 => by omega]
      exact y6)
  constructor
  · refine (flip_sharp (by omega) (fun a b y1 y2 => ?_) deg).2 key.1
    unfold tip
    split
    · next y5 => rw [y5.1, y5.2, z0]
    · rfl
  · refine (flip_sharp (f := fun a b => if a = 0 ∧ b = 2 then 0 else h' a b) (by omega) (fun a b y1 y2 => ?_) ?_).1 key.2
    · unfold tip
      split
      · next y5 => rw [y5.1, y5.2, z0']
      · rfl
    · rw [← deg']
      congr 1

/-- All drawings of this shape satisfy the one-page inequality with equality on both pages. -/
theorem Form.sharp : Sharp h n m ∧ Sharp h' n m := by
  rcases Classical.em (∀ a, 1 ≤ (a + (a + 2) + t) % n → (a + (a + 2) + t) % n ≤ m → h a (a + 2) = 1) with h1 | h1
  · refine sharp_of_classes (t := t) (by omega) hn H.le H'.le (fun a b h2 h3 _ => hs a b h2 h3) (fun a b h2 h3 _ => F.blue a b h2 h3) (fun a b h2 h3 h4 h5 h6 => ?_)
      fun a a' b b' h2 h3 h4 h5 => F.cross a a' b b' h2 h3 h4 (by omega)
    rcases F.red a b h2 h3 h5 h6 with h7 | ⟨_, _, v, u, w, h7 | h7, _⟩
    · exact h7
    · rw [← h7.1] at h5 h6 ⊢
      exact h1 a h5 h6
    · have e : (b + (b + 2) + t) % n = (a + b + t) % n := by rw [show b + (b + 2) + t = a + b + t + n by omega, Nat.add_mod_right]
      have h8 := h1 b (by rw [e]; exact h5) (by rw [e]; exact h6)
      rw [h7.1, H.per', H.symm] at h8
      exact h8
  · obtain ⟨a, h2⟩ := Classical.not_forall.1 h1
    have h3 : 1 ≤ (a + (a + 2) + t) % n ∧ (a + (a + 2) + t) % n ≤ m ∧ h a (a + 2) ≠ 1 := by
      refine ⟨Classical.byContradiction fun h3 => h2 fun h4 => absurd h4 h3, Classical.byContradiction fun h3 => h2 fun _ h4 => absurd h4 h3, fun h3 => h2 fun _ _ => h3⟩
    have e : ∀ x y, x + y + (t + 2 * a) = x + a + (y + a) + t := fun x y => by omega
    have F' : Form (fun x y => h (x + a) (y + a)) (fun x y => h' (x + a) (y + a)) n m (t + 2 * a) := by
      refine ⟨fun x y h4 h5 h6 => F.blue _ _ (by omega) (by omega) (by rw [← e]; exact h6), fun x y h4 h5 h6 h7 => ?_, fun x x' y y' h4 h5 h6 h7 h8 => F.cross _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by rw [← e, ← e]; exact h8)⟩
      rw [e] at h6 h7 ⊢
      rcases F.red _ _ (by omega) (by omega) h6 h7 with h8 | ⟨h8, h9, v, u, w, h10, h11, h12, h13, h14⟩
      · exact Or.inl h8
      · have e2 : ∀ f, a + (f + a * (n - 1)) = f + a * n := fun f => by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
        have e3 : ∀ f, h v (f + a * n) = h v f := fun f => by rw [H.symm, H.mul, H.symm]
        have e4 : ∀ f, f + a * (n - 1) + a = f + a * n := fun f => by rw [Nat.add_comm, e2]
        refine Or.inr ⟨h8, h9, v - a, u + a * (n - 1), w + a * (n - 1), by omega, ?_, ?_, ?_, ?_⟩
        · rw [e, e4, show v - a + a + (u + a * n) + t = v + u + t + a * n by omega, Nat.add_mul_mod_self_right]; exact h11
        · rw [e, e4, show v - a + a + (w + a * n) + t = v + w + t + a * n by omega, Nat.add_mul_mod_self_right]; exact h12
        · show h (v - a + a) _ = 1
          rw [e4, show v - a + a = v by omega, e3]; exact h13
        · show h (v - a + a) _ = 1
          rw [e4, show v - a + a = v by omega, e3]; exact h14
    have h4 := sharp_of_tip hm hn (H.shift a) (H'.shift a) (fun x y h4 h5 => hs _ _ (by omega) (by omega)) F'
      (by rw [e, show 0 + a + (2 + a) + t = a + (a + 2) + t by omega]; exact h3.1) (by rw [e, show 0 + a + (2 + a) + t = a + (a + 2) + t by omega]; exact h3.2.1)
      (by show h (0 + a) (2 + a) ≠ 1; rw [Nat.zero_add, Nat.add_comm]; exact h3.2.2)
    exact ⟨(Sharp.shift H a).1 h4.1, (Sharp.shift H' a).1 h4.2⟩
end
end KPageCrossing
