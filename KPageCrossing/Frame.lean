import KPageCrossing.Change
/-! Two pages and `n = 2 m + 1` vertices. There is an axis for each of the two pages, and the two axes are almost orthogonal. Together they determine the pages of all edges
except for two classes of parallel edges and for the edges inside the four arcs between the axes. -/
namespace KPageCrossing

theorem Cyc.move {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) {a b a' b' : Nat} (h1 : a' = a ∨ a' = a + n) (h2 : b' = b ∨ b' = b + n) : h a' b' = h a b := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
  · exact H.per' _ _
  · exact H.per _ _
  · rw [H.per, H.per']
theorem Cyc.mul {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) (k a b : Nat) : h (a + k * n) b = h a b := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, H.per, ih]
theorem Cyc.mod {h : Nat → Nat → Nat} {n : Nat} (H : Cyc h n) (a d : Nat) : h (a % n) (a % n + d) = h a (a + d) := by
  have e : a = a % n + a / n * n := by have := Nat.div_add_mod a n; rw [Nat.mul_comm]; omega
  have h1 := H.mul (a / n) (a % n) (a + d)
  rw [← e] at h1
  have h2 := H.mul (a / n) (a % n + d) (a % n)
  rw [show a % n + d + a / n * n = a + d by omega] at h2
  rw [h1, H.symm (a % n) (a + d), h2, H.symm]

/-- The pages of the edges outside the four arcs. The edges between two vertices in `0, …, m` have the classes `1, …, 2 m - 1`, and those between two vertices `-p` and `-q` have the class `-(p + q)`.
The classes `1, …, m` belong to the page `h`, and `m + 2, …, 2 m` to the page `h'`. -/
structure Frame (h h' : Nat → Nat → Nat) (n m : Nat) : Prop where
  axis : Axis h h' n m
  posRed : ∀ x y, 2 * x ≤ m → m + 1 ≤ 2 * y → x + 2 ≤ y → x + y ≤ m → (2 * y = m + 1 → y ≠ x + 2) → h x y = 1
  posBlue : ∀ x y, 2 * x ≤ m → y ≤ m → m + 2 ≤ x + y → h' x y = 1
  negRed : ∀ p q, 2 * p + 1 ≤ m → q ≤ m → m + 1 ≤ p + q → h (n - q) (n - p) = 1
  negBlue : ∀ p q, 2 * p + 1 ≤ m → m ≤ 2 * q → p + 2 ≤ q → p + q + 1 ≤ m → (2 * q = m → q ≠ p + 2) → h' (n - q) (n - p) = 1

namespace Pair
variable {h h' : Nat → Nat → Nat} {n m : Nat} (P : Pair h h' n m) (hm : 3 ≤ m) (hn : n = 2 * m + 1)
include P hm hn
theorem frame_of {b : Nat} (h1 : h 0 m = 1) (h2 : h' 0 (m + 1) = 1) (h3 : h' b (b + m) = 1) (h4 : h b (b + m + 1) = 1) (hb : 2 * b = m + 1 ∨ (b < n ∧ 2 * (n - b) = m)) : Frame h h' n m := by
  have H := P.H
  have H' := P.H'
  have B := (P.swap.shift b).axis hm hn (by show h' (0 + b) (m + b) = 1; rw [Nat.zero_add, Nat.add_comm]; exact h3)
    (by show h (0 + b) (m + 1 + b) = 1; rw [Nat.zero_add, show m + 1 + b = b + m + 1 by omega]; exact h4)
  have B1 : ∀ i t, 1 ≤ t → t < i → i ≤ m → h' (i + b) (n - t + b) = 1 := B.red
  have B2 : ∀ i t, 1 ≤ i → i < t → t ≤ m → h (i + b) (n - t + b) = 1 := B.blue
  have B3 : ∀ i, 3 ≤ i → i ≤ m → h' (0 + b) (i + b) = 1 := B.red0
  have B4 : ∀ t, 3 ≤ t → t ≤ m → h (0 + b) (n - t + b) = 1 := B.blue0
  refine ⟨P.axis hm hn h1 h2, fun x y a1 a2 a3 a4 a5 => ?_, fun x y a1 a2 a3 => ?_, fun p q a1 a2 a3 => ?_, fun p q a1 a2 a3 a4 a5 => ?_⟩
  · rcases hb with hb | hb
    · rw [H.symm]
      rcases Nat.lt_or_ge b y with h5 | h5
      · exact (H.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B2 (y - b) (b - x) (by omega) (by omega) (by omega))
      · exact (H.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B4 (b - x) (by omega) (by omega))
    · exact (H.move (Or.inr (by omega)) (Or.inr (by omega))).symm.trans (B2 (x + (n - b)) (b - y) (by omega) (by omega) (by omega))
  · rcases hb with hb | hb
    · rw [H'.symm]
      exact (H'.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B1 (y - b) (b - x) (by omega) (by omega) (by omega))
    · exact (H'.move (Or.inr (by omega)) (Or.inr (by omega))).symm.trans (B1 (x + (n - b)) (b - y) (by omega) (by omega) (by omega))
  · rcases hb with hb | hb
    · exact (H.move (Or.inl (by omega)) (Or.inl (by omega))).symm.trans (B2 (n - q - b) (b + p) (by omega) (by omega) (by omega))
    · rw [H.symm]
      exact (H.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B2 (n - b - p) (q - (n - b)) (by omega) (by omega) (by omega))
  · rcases hb with hb | hb
    · exact (H'.move (Or.inl (by omega)) (Or.inl (by omega))).symm.trans (B1 (n - q - b) (b + p) (by omega) (by omega) (by omega))
    · rcases Nat.lt_or_ge (n - b) q with h5 | h5
      · rw [H'.symm]
        exact (H'.move (Or.inl (by omega)) (Or.inr (by omega))).symm.trans (B1 (n - b - p) (q - (n - b)) (by omega) (by omega) (by omega))
      · exact (H'.move (Or.inl (by omega)) (Or.inl (by omega))).symm.trans (B3 (n - b - p) (by omega) (by omega))
/-- After a rotation and an exchange of the pages, both axes are in the standard position. -/
theorem exists_frame : ∃ s, Frame (fun a b => h (a + s) (b + s)) (fun a b => h' (a + s) (b + s)) n m ∨ Frame (fun a b => h' (a + s) (b + s)) (fun a b => h (a + s) (b + s)) n m := by
  obtain ⟨a, a1, a2⟩ := P.exists_change hm hn
  obtain ⟨a', a3, a4⟩ := P.swap.exists_change hm hn
  -- the second vertex relative to the first
  let b := (a' + a * (n - 1)) % n
  have hb : b < n := Nat.mod_lt _ (by omega)
  have e : a' + a * (n - 1) + a = a' + a * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]; omega
  have P0 := P.shift a
  have b0 : ∀ (f : Nat → Nat → Nat), Cyc f n → ∀ d, f (b + a) (b + d + a) = f a' (a' + d) := by
    intro f F d
    have h1 := (F.shift a).mod (a' + a * (n - 1)) d
    have h2 : f (b + a) (b + d + a) = f (a' + a * (n - 1) + a) (a' + a * (n - 1) + d + a) := h1
    rw [h2, e, show a' + a * (n - 1) + d + a = a' + d + a * n by omega, F.mul, F.symm, F.mul, F.symm]
  have b1 : h' (b + a) (b + m + a) = 1 := by rw [b0 h' P.H']; exact a3
  have b2 : h (b + a) (b + m + 1 + a) = 1 := by rw [show b + m + 1 = b + (m + 1) by omega, b0 h P.H]; exact a4
  have c1 : (fun x y => h (x + a) (y + a)) 0 m = 1 := by show h (0 + a) (m + a) = 1; rw [Nat.zero_add, Nat.add_comm]; exact a1
  have c2 : (fun x y => h' (x + a) (y + a)) 0 (m + 1) = 1 := by show h' (0 + a) (m + 1 + a) = 1; rw [Nat.zero_add, show m + 1 + a = a + m + 1 by omega]; exact a2
  have A := P0.axis hm hn c1 c2
  have hpos : 2 * b = m ∨ 2 * b = m + 1 ∨ 2 * (n - b) = m ∨ 2 * (n - b) = m + 1 := by
    have clash : ∀ x y, h (x + a) (y + a) = 1 → h' (x + a) (y + a) = 1 → x + 2 ≤ y → y + 2 ≤ x + n → False := fun x y h1 h2 h3 h4 => by have := P.sum (x + a) (y + a) (by omega) (by omega); omega
    rcases (by omega : b = 0 ∨ (1 ≤ b ∧ b ≤ m) ∨ m + 1 ≤ b) with h1 | h1 | h1
    · exfalso
      rw [h1, Nat.zero_add m] at b1
      exact clash 0 m c1 b1 (by omega) (by omega)
    · have d1 : 2 * b ≤ m + 1 := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.red b (m + 1 - b) (by omega) (by omega) h1.2
        rw [show n - (m + 1 - b) = b + m by omega] at h3
        exact clash _ _ h3 b1 (by omega) (by omega)
      have d2 : m ≤ 2 * b := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.blue b (m - b) h1.1 (by omega) (by omega)
        rw [show n - (m - b) = b + m + 1 by omega] at h3
        exact clash _ _ b2 h3 (by omega) (by omega)
      omega
    · have d1 : m ≤ 2 * (n - b) := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.red (m - (n - b)) (n - b) (by omega) (by omega) (by omega)
        rw [show n - (n - b) = b by omega] at h3
        have h4 : h' (m - (n - b) + a) (b + a) = 1 := by rw [P.H'.symm, ← P.H'.per', show m - (n - b) + a + n = b + m + a by omega]; exact b1
        exact clash _ _ h3 h4 (by omega) (by omega)
      have d2 : 2 * (n - b) ≤ m + 1 := by
        refine Classical.byContradiction fun h2 => ?_
        have h3 := A.blue (m + 1 - (n - b)) (n - b) (by omega) (by omega) (by omega)
        rw [show n - (n - b) = b by omega] at h3
        have h4 : h (m + 1 - (n - b) + a) (b + a) = 1 := by rw [P.H.symm, ← P.H.per', show m + 1 - (n - b) + a + n = b + m + 1 + a by omega]; exact b2
        exact clash _ _ h4 h3 (by omega) (by omega)
      omega
  rcases (by omega : (2 * b = m + 1 ∨ (b < n ∧ 2 * (n - b) = m)) ∨ (2 * (n - b) = m + 1 ∨ (n - b < n ∧ 2 * (n - (n - b)) = m))) with h1 | h1
  · exact ⟨a, Or.inl (P0.frame_of hm hn c1 c2 b1 b2 h1)⟩
  · refine ⟨b + a, Or.inr ((P.swap.shift (b + a)).frame_of hm hn (b := n - b) ?_ ?_ ?_ ?_ h1)⟩
    · show h' (0 + (b + a)) (m + (b + a)) = 1
      rw [Nat.zero_add, show m + (b + a) = b + m + a by omega]; exact b1
    · show h (0 + (b + a)) (m + 1 + (b + a)) = 1
      rw [Nat.zero_add, show m + 1 + (b + a) = b + m + 1 + a by omega]; exact b2
    · show h (n - b + (b + a)) (n - b + m + (b + a)) = 1
      rw [show n - b + (b + a) = a + n by omega, show n - b + m + (b + a) = a + m + n by omega, P.H.per, P.H.per']; exact a1
    · show h' (n - b + (b + a)) (n - b + m + 1 + (b + a)) = 1
      rw [show n - b + (b + a) = a + n by omega, show n - b + m + 1 + (b + a) = a + m + 1 + n by omega, P.H'.per, P.H'.per']; exact a2
end Pair
end KPageCrossing
