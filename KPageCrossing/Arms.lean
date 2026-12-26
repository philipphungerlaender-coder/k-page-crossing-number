import KPageCrossing.Strip
import KPageCrossing.Split
/-! Two pages and an odd number `n = 2 m + 1` of vertices: the conditions for equality for every pair of vertices and every way to cut the circle, for both pages. -/
namespace KPageCrossing

section
variable {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) {n : Nat}
include hg
/-- equality in `one_page` gives equality on every level below `m` -/
theorem levels_eq_low {q : Nat} (hq : 2 * q + 3 ≤ n) (h : Sharp g n (q + 1)) {j : Nat} (hj : j ≤ q) : 3 * SQ n j = SL g n j + SL (co g) n j := by
  unfold Sharp at h
  have hid := crossing_identity hg n
  let A : Nat → Nat := fun j => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) j
  let B : Nat → Nat := fun j => t2 n fun a b => lev n j a b
  have e1 : t2 n (fun a b => L g n a b * L (co g) n a b) = sumN (n - 2 + 1) fun i => A (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (L g n a b) (L (co g) n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, L_co hg n a b hab hb]
  have hs : ∀ a b, a < b → b < n → (b - a - 1) + out n a b = n - 2 := fun a b _ _ => by unfold out; omega
  have e2 : t2 n (fun a b => (b - a - 1) * out n a b) = sumN (n - 2 + 1) fun i => B (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [← prod_min, hs a b hab hb]
  have e3 : t2 n (fun a b => g a b * ((b - a - 1) * out n a b)) = sumN (n - 2 + 1) fun i => Y g n (min i (n - 2 - i)) := by
    show _ = sumN (n - 2 + 1) fun i => t2 n fun a b => g a b * min (min (b - a - 1) (out n a b)) (min i (n - 2 - i))
    rw [← t2_sumN]
    refine t2_congr fun a b hab hb => ?_
    rw [sumN_mul, ← prod_min (b - a - 1), hs a b hab hb]
  rw [e1, e2, e3, sym_split A (n - 2) q (by omega), sym_split B (n - 2) q (by omega), sym_split (Y g n) (n - 2) q (by omega)] at hid
  have hA : ∀ j, 2 * j + 2 ≤ n → A j + (SL g n j + SL (co g) n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := L_co hg n a b hab hb
    omega
  have hB : ∀ j, 2 * j + 2 ≤ n → B j + (SP n j + SQ n j) = t2 n fun _ _ => j := by
    intro j hj
    show t2 n _ + (t2 n _ + t2 n _) = _
    rw [← t2_add, ← t2_add]
    refine t2_congr fun a b hab hb => ?_
    have := hs a b hab hb
    unfold lev; omega
  have h1 := sumN_le (n := n - 2 - 1 - 2 * q) (F := fun t => A (min (q + 1 + t) (n - 2 - (q + 1 + t))))
    (G := fun t => B (min (q + 1 + t) (n - 2 - (q + 1 + t))) + Y g n (min (q + 1 + t) (n - 2 - (q + 1 + t)))) fun t ht => by
      have a1 := hA (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
      have a2 := hB (min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
      have a3 := levels_middle hg (n := n) (i := min (q + 1 + t) (n - 2 - (q + 1 + t))) (by omega)
      show A _ ≤ _
      omega
  have h2' : ∀ j, j < q + 1 → A j + 2 * SQ n j ≤ B j + SP n j := by
    intro j hj
    have a1 := hA j (by omega)
    have a2 := hB j (by omega)
    have a3 := levels_low hg (n := n) (i := j) (by omega)
    omega
  have h2 := sumN_le h2'
  have c2 : sumN (q + 1) (fun j => A j + 2 * SQ n j) = sumN (q + 1) fun j => B j + SP n j := by
    rw [sumN_add] at h1 h2 h ⊢
    rw [sumN_add, sumN_mul] at h2 ⊢
    rw [sumN_mul] at h
    omega
  have a0 := eq_of_sum_eq _ h2' c2 j (by omega)
  have a1 := hA j (by omega)
  have a2 := hB j (by omega)
  omega
/-- The condition for an edge: it has at least `m - 1` vertices on its left side, or one of the two arms is full. It holds for the page and for its complement. -/
theorem arms_full {q : Nat} (hq : 2 * q + 3 ≤ n) (h : Sharp g n (q + 1)) {a b : Nat} (hab : a < b) (hb : b < n) :
    (U g a b = a ∨ R g n a b = n - 1 - b ∨ q ≤ L g n a b) ∧ (U (co g) a b = a ∨ R (co g) n a b = n - 1 - b ∨ q ≤ L (co g) n a b) := by
  have main : ∀ {f : Nat → Nat → Nat}, (∀ a b, f a b ≤ 1) → (∀ j, j ≤ q → 3 * SQ n j = SL f n j + SL (co f) n j) → U f a b = a ∨ R f n a b = n - 1 - b ∨ q ≤ L f n a b := by
    intro f hf hl
    rcases Nat.lt_or_ge (L f n a b) q with h1 | h1
    · have h2 := hl (L f n a b + 1) (by omega)
      have h3 := second_bound hf n (L f n a b + 1) (by omega)
      have h4 := second_bound (co_le f) n (L f n a b + 1) (by omega)
      have h5 : t2 n (fun x y => (1 - f x y) * (L f n a b + 1 - out n x y)) + t2 n (fun x y => (1 - co f x y) * (L f n a b + 1 - out n x y)) = t2 n fun x y => L f n a b + 1 - out n x y := by
        rw [← t2_add]
        refine t2_congr fun a b _ _ => ?_
        rcases bit_cases (hf a b) with h | h <;> unfold co <;> rw [h] <;> simp
      have h6 := second_eq hf (n := n) (i := L f n a b + 1) (by omega) (by unfold SQ SL at *; omega) hab hb
      have hR := R_le hf n a b
      have hU := U_le hf a b
      have e : L f n a b = R f n a b + U f a b + (1 - f a b) * (b - a - 1) := rfl
      omega
    · exact Or.inr (Or.inr h1)
  refine ⟨main hg fun j hj => levels_eq_low hg hq h hj, main (co_le g) fun j hj => ?_⟩
  rw [levels_eq_low hg hq h hj, show co (co g) = g from funext fun a => funext fun b => by have := hg a b; unfold co; omega, Nat.add_comm]
end

/-- the two pages of a drawing of `K_n` on two pages, as functions on the circle, together with the conditions for equality -/
structure Pair (h h' : Nat → Nat → Nat) (n m : Nat) : Prop where
  H : Cyc h n
  H' : Cyc h' n
  sum : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h a b + h' a b = 1
  arms : ∀ a b p, a < b → b < p → p ≤ a + n → nb h a (b + 1) p = 0 ∨ nb h b p (a + n) = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) + h' a b * (b - a - 1) ≤ m
  arms' : ∀ a b p, a < b → b < p → p ≤ a + n → nb h' a (b + 1) p = 0 ∨ nb h' b p (a + n) = 0 ∨ nb h' a (b + 1) p + nb h' b p (a + n) + h a b * (b - a - 1) ≤ m

theorem nb_sum_le {h h' : Nat → Nat → Nat} (hs : ∀ a b, h a b + h' a b ≤ 1) (a p q : Nat) : nb h a p q + nb h' a p q ≤ q - p := by
  unfold nb cnt
  rw [← sumN_add]
  have h1 := sumN_le (n := q - p) (F := fun t => h a (p + t) + h' a (p + t)) (G := fun _ => 1) fun t _ => hs _ _
  rw [sumN_const, Nat.mul_one] at h1
  exact h1

/-- A page with equality for `m`, where `n = 2 m + 1`, and its complement -/
theorem pair_of_sharp {h h' : Nat → Nat → Nat} {n m : Nat} (hm : 1 ≤ m) (hn : n = 2 * m + 1) (H : Cyc h n) (H' : Cyc h' n) (hs : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h a b + h' a b = 1)
    (hs' : ∀ a b, h a b + h' a b ≤ 1) (S : Sharp h n m) : Pair h h' n m := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have key : ∀ a b p, a < b → b < p → p ≤ a + n → (nb h b p (a + n) = a + n - p ∨ nb h a (b + 1) p = p - b - 1 ∨ q ≤ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1)) ∧
      (nb h b p (a + n) = 0 ∨ nb h a (b + 1) p = 0 ∨ nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) ≤ q + 1) := by
    intro a b p hab hbp hp
    have S' : Sharp (fun x y => h (x + p) (y + p)) n (q + 1) := by
      unfold Sharp at S ⊢
      rw [X_shift H, ← S]
      exact sumN_congr fun i _ => by rw [Y_shift H]
    have hg : ∀ x y, (fun x y => h (x + p) (y + p)) x y ≤ 1 := fun x y => H.le _ _
    obtain ⟨h1, h2⟩ := arms_full hg (by omega) S' (a := a + n - p) (b := b + n - p) (by omega) (by omega)
    have h3 := L_co hg n (a + n - p) (b + n - p) (by omega) (by omega)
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
    have e4 : L (fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) = nb h a (b + 1) p + nb h b p (a + n) + (1 - h a b) * (b - a - 1) := by
      unfold L
      rw [e1, e2]
      show _ + (1 - h (a + n - p + p) (b + n - p + p)) * _ = _
      rw [e3, show b + n - p - (a + n - p) - 1 = b - a - 1 by omega]
    have e5 : U (co fun x y => h (x + p) (y + p)) (a + n - p) (b + n - p) + nb h b p (a + n) = a + n - p := by
      rw [← e2]
      unfold U
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg r (b + n - p); unfold co; omega, sumN_const, Nat.mul_one]
    have e6 : R (co fun x y => h (x + p) (y + p)) n (a + n - p) (b + n - p) + nb h a (b + 1) p = p - b - 1 := by
      rw [← e1]
      unfold R
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun r _ => by have := hg (a + n - p) (b + n - p + 1 + r); unfold co; omega, sumN_const, Nat.mul_one]
      omega
    rw [e1, e2, e4] at h1
    rw [e4] at h3
    constructor
    · rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr h1)
    · rcases h2 with h2 | h2 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
  refine ⟨H, H', hs, fun a b p h1 h2 h3 => ?_, fun a b p h1 h2 h3 => ?_⟩
  · have h4 := (key a b p h1 h2 h3).2
    have h5 : h' a b * (b - a - 1) ≤ (1 - h a b) * (b - a - 1) := Nat.mul_le_mul_right _ (by have := hs' a b; omega)
    omega
  · have h4 := (key a b p h1 h2 h3).1
    have h5 := nb_sum_le hs' a (b + 1) p
    have h6 := nb_sum_le hs' b p (a + n)
    have h7 : h a b * (b - a - 1) + (1 - h a b) * (b - a - 1) = b - a - 1 := by rw [← Nat.add_mul, show h a b + (1 - h a b) = 1 by have := H.le a b; omega, Nat.one_mul]
    omega

namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m)
include P
/-- the two pages can be exchanged -/
theorem swap : Pair h' h n m := ⟨P.H', P.H, fun a b h1 h2 => by have := P.sum a b h1 h2; omega, P.arms', P.arms⟩
/-- a rotation -/
theorem shift (s : Nat) : Pair (fun a b => h (a + s) (b + s)) (fun a b => h' (a + s) (b + s)) n m where
  H := P.H.shift s
  H' := P.H'.shift s
  sum a b h1 h2 := P.sum _ _ (by omega) (by omega)
  arms a b p h1 h2 h3 := by
    have h4 := P.arms (a + s) (b + s) (p + s) (by omega) (by omega) (by omega)
    have e : ∀ x y z, nb (fun a b => h (a + s) (b + s)) x y z = nb h (x + s) (y + s) (z + s) := fun x y z => by
      unfold nb cnt
      rw [show z + s - (y + s) = z - y by omega]
      exact sumN_congr fun t _ => by show h (x + s) (y + t + s) = _; rw [Nat.add_right_comm]
    rw [e, e, show b + 1 + s = b + s + 1 by omega, show a + n + s = a + s + n by omega, show b - a - 1 = b + s - (a + s) - 1 by omega]
    exact h4
  arms' a b p h1 h2 h3 := by
    have h4 := P.arms' (a + s) (b + s) (p + s) (by omega) (by omega) (by omega)
    have e : ∀ x y z, nb (fun a b => h' (a + s) (b + s)) x y z = nb h' (x + s) (y + s) (z + s) := fun x y z => by
      unfold nb cnt
      rw [show z + s - (y + s) = z - y by omega]
      exact sumN_congr fun t _ => by show h' (x + s) (y + t + s) = _; rw [Nat.add_right_comm]
    rw [e, e, show b + 1 + s = b + s + 1 by omega, show a + n + s = a + s + n by omega, show b - a - 1 = b + s - (a + s) - 1 by omega]
    exact h4
end Pair
end KPageCrossing
