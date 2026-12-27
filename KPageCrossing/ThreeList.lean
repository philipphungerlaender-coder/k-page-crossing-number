import KPageCrossing.ThreeCover
import KPageCrossing.Sublists
/-! Three pages: a list of all sorted drawings with the least possible number of crossings. -/
namespace KPageCrossing

/-- the lengths of the diagonals in a class -/
def lens (n e : Nat) : List Nat := seg (2 + e % 2) ((n - 2 - e % 2) / 2)
theorem mem_lens {n e x : Nat} (h : 4 ≤ n) : x ∈ lens n e ↔ 2 ≤ x ∧ x + 2 ≤ n ∧ (x + e) % 2 = 0 := by
  unfold lens; rw [mem_seg]; omega
theorem nodup_lens (n e : Nat) : (lens n e).Nodup := nodup_seg _ _
theorem lens_congr {n e e' : Nat} (h : e % 2 = e' % 2) : lens n e = lens n e' := by unfold lens; rw [h]

/-- three sets of lengths -/
structure TCode where
  Y : List Nat
  W : List Nat
  S : List Nat

section
variable (n δ : Nat)
/-- the diagonal of the length `x` crosses no diagonal of the set `Y` in the next class -/
def free (Y : List Nat) (x : Nat) : Bool := Y.all fun y => !decide (Cr n δ x y)
/-- the length `w` differs from all elements of `Y` by at least `2 δ` -/
def far (Y : List Nat) (w : Nat) : Bool := Y.all fun y => decide (y + 2 * δ ≤ w ∨ w + 2 * δ ≤ y)
/-- all codes for the position `t` -/
def tcodes (t : Nat) : List TCode :=
  (subl (lens n (t + δ))).flatMap fun Y => if Y = [] then [] else
    (subl ((lens n (t + δ)).filter (far δ Y))).flatMap fun W => (subl ((lens n t).filter fun x => free n δ Y x && free n δ W x)).map fun S => ⟨Y, W, S⟩
/-- the diagonals of the class `0` on the last page -/
def TCode.X (k : TCode) (x : Nat) : Bool := decide (x ∈ k.S) || !free n δ k.W x
def TCode.Z (k : TCode) (x : Nat) : Bool := !k.X n δ x
end
def TCode.B (σ : Bool) (k : TCode) (y : Nat) : Bool := if σ then decide (y ∈ k.Y) else !decide (y ∈ k.W)
def TCode.A (σ : Bool) (k : TCode) (w : Nat) : Bool := if σ then !decide (w ∈ k.W) else decide (w ∈ k.Y)

section
variable {n δ : Nat}
theorem free_iff {Y : List Nat} {x : Nat} : free n δ Y x = true ↔ ∀ y, y ∈ Y → ¬ Cr n δ x y := by simp [free]
theorem free_not {Y : List Nat} {x : Nat} : free n δ Y x = false ↔ ∃ y, y ∈ Y ∧ Cr n δ x y := by simp [free]
theorem far_iff {Y : List Nat} {w : Nat} : far δ Y w = true ↔ ∀ y, y ∈ Y → y + 2 * δ ≤ w ∨ w + 2 * δ ≤ y := by simp [far]
theorem mem_tcodes {t : Nat} {k : TCode} : k ∈ tcodes n δ t ↔ k.Y ≠ [] ∧ k.Y.Sublist (lens n (t + δ)) ∧ k.W.Sublist ((lens n (t + δ)).filter (far δ k.Y)) ∧ k.S.Sublist ((lens n t).filter fun x => free n δ k.Y x && free n δ k.W x) := by
  unfold tcodes
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨Y, h1, h2⟩
    by_cases h3 : Y = []
    · rw [ite_eq_left h3] at h2; exact absurd h2 List.not_mem_nil
    · rw [ite_eq_right h3, List.mem_flatMap] at h2
      obtain ⟨W, h4, h5⟩ := h2
      obtain ⟨S, h6, rfl⟩ := List.mem_map.1 h5
      exact ⟨h3, mem_subl.1 h1, mem_subl.1 h4, mem_subl.1 h6⟩
  · rcases k with ⟨Y, W, S⟩
    rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Y, mem_subl.2 h2, ?_⟩
    rw [ite_eq_right h1, List.mem_flatMap]
    exact ⟨W, mem_subl.2 h3, List.mem_map.2 ⟨S, mem_subl.2 h4, rfl⟩⟩
theorem nodup_tcodes (t : Nat) : (tcodes n δ t).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun Y _ => ?_, List.Pairwise.imp (fun {Y Y'} h k h1 k' h2 h3 => h ?_) (nodup_subl (nodup_lens _ _))⟩
  · by_cases h3 : Y = []
    · rw [ite_eq_left h3]; exact List.nodup_nil
    · rw [ite_eq_right h3]
      refine List.pairwise_flatMap.2 ⟨fun W _ => List.Pairwise.map _ (fun S S' h1 h2 => h1 (congrArg TCode.S h2)) (nodup_subl ((nodup_lens _ _).filter _)),
        List.Pairwise.imp (fun {W W'} h k h1 k' h2 h3 => h ?_) (nodup_subl ((nodup_lens _ _).filter _))⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2
      exact congrArg TCode.W h3
  · have key : ∀ {Y : List Nat} {k : TCode}, k ∈ (if Y = [] then [] else (subl ((lens n (t + δ)).filter (far δ Y))).flatMap fun W => (subl ((lens n t).filter fun x => free n δ Y x && free n δ W x)).map fun S => (⟨Y, W, S⟩ : TCode)) → k.Y = Y := by
      intro Y k h4
      by_cases h5 : Y = []
      · rw [ite_eq_left h5] at h4; exact absurd h4 List.not_mem_nil
      · rw [ite_eq_right h5, List.mem_flatMap] at h4
        obtain ⟨W, _, h6⟩ := h4
        obtain ⟨S, _, rfl⟩ := List.mem_map.1 h6; rfl
    rw [← key h1, ← key h2, h3]
theorem length_tcodes (t : Nat) : (tcodes n δ t).length = Sm (subl (lens n (t + δ))) fun Y => if Y = [] then 0 else
    Sm (subl ((lens n (t + δ)).filter (far δ Y))) fun W => 2 ^ ((lens n t).filter fun x => free n δ Y x && free n δ W x).length := by
  unfold tcodes
  rw [length_flatMap_Sm]
  refine Sm_congr fun Y _ => ?_
  by_cases h3 : Y = []
  · rw [ite_eq_left h3, ite_eq_left h3]; rfl
  · rw [ite_eq_right h3, ite_eq_right h3, length_flatMap_Sm]
    exact Sm_congr fun W _ => by rw [List.length_map, length_subl]

/-- two lengths that differ by less than `2 δ` cross each other or are crossed by the same diagonal -/
theorem near (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {y w : Nat} (y1 : 2 ≤ y) (y2 : y + 2 ≤ n) (w1 : 2 ≤ w) (w2 : w + 2 ≤ n) (h3 : (y + w) % 2 = 0) (h4 : ¬ (y + 2 * δ ≤ w ∨ w + 2 * δ ≤ y)) :
    Cr n (2 * δ) y w ∨ ∃ x, Cr n δ x y ∧ Cr n δ x w := by
  rcases (by omega : y + w ≤ 2 * δ ∨ (2 * δ < y + w ∧ y + w + 2 * δ < 2 * n) ∨ 2 * n ≤ y + w + 2 * δ) with h5 | h5 | h5
  · right
    rcases Nat.le_total y w with h6 | h6
    · exact ⟨δ + 2 - y, by unfold Cr; omega, by unfold Cr; omega⟩
    · exact ⟨δ + 2 - w, by unfold Cr; omega, by unfold Cr; omega⟩
  · left; unfold Cr; omega
  · right
    rcases Nat.le_total y w with h6 | h6
    · exact ⟨n + n - w - δ - 2, by unfold Cr; omega, by unfold Cr; omega⟩
    · exact ⟨n + n - y - δ - 2, by unfold Cr; omega, by unfold Cr; omega⟩
/-- every diagonal is crossed by a diagonal of the next class -/
theorem exists_cross (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {y : Nat} (y1 : 2 ≤ y) (y2 : y + 2 ≤ n) : ∃ x, Cr n δ x y := by
  rcases Nat.le_total y δ with h3 | h3
  · exact ⟨δ + 2 - y, by unfold Cr; omega⟩
  · exact ⟨y + 2 - δ, by unfold Cr; omega⟩
/-- diagonals that are crossed by the same diagonal -/
theorem not_far {x y w : Nat} (h1 : Cr n δ x y) (h2 : Cr n δ x w) : ¬ (y + 2 * δ ≤ w ∨ w + 2 * δ ≤ y) := by unfold Cr at h1 h2; omega

section
variable {t : Nat} {k : TCode} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) (hk : k ∈ tcodes n δ t)
include h1 h2 hk
theorem tcode_mem : (∀ y, y ∈ k.Y → 2 ≤ y ∧ y + 2 ≤ n ∧ (y + t + δ) % 2 = 0) ∧ (∀ w, w ∈ k.W → 2 ≤ w ∧ w + 2 ≤ n ∧ (w + t + δ) % 2 = 0) ∧ (∀ x, x ∈ k.S → 2 ≤ x ∧ x + 2 ≤ n ∧ (x + t) % 2 = 0) ∧
    (∀ y w, y ∈ k.Y → w ∈ k.W → y + 2 * δ ≤ w ∨ w + 2 * δ ≤ y) ∧ (∀ x y, x ∈ k.S → y ∈ k.Y → ¬ Cr n δ x y) ∧ ∀ x w, x ∈ k.S → w ∈ k.W → ¬ Cr n δ x w := by
  obtain ⟨_, a2, a3, a4⟩ := mem_tcodes.1 hk
  refine ⟨fun y hy => ?_, fun w hw => ?_, fun x hx => ?_, fun y w hy hw => ?_, fun x y hx hy => ?_, fun x w hx hw => ?_⟩
  · have := (mem_lens (by omega)).1 (a2.subset hy); omega
  · have := (mem_lens (by omega)).1 (List.mem_filter.1 (a3.subset hw)).1; omega
  · exact (mem_lens (by omega)).1 (List.mem_filter.1 (a4.subset hx)).1
  · exact far_iff.1 (List.mem_filter.1 (a3.subset hw)).2 y hy
  · have := (List.mem_filter.1 (a4.subset hx)).2
    rw [Bool.and_eq_true] at this
    exact free_iff.1 this.1 y hy
  · have := (List.mem_filter.1 (a4.subset hx)).2
    rw [Bool.and_eq_true] at this
    exact free_iff.1 this.2 w hw
theorem tcode_valid (σ : Bool) : Valid n δ σ (k.Z n δ) (k.B σ) (k.A σ) := by
  obtain ⟨_, _, _, a4, a5, a6⟩ := tcode_mem h1 h2 hk
  -- the three conditions
  have b1 : ∀ x y, Cr n δ x y → k.X n δ x = true → y ∈ k.Y → False := fun x y c1 c2 c3 => by
    unfold TCode.X at c2
    rw [Bool.or_eq_true, decide_eq_true_iff, Bool.not_eq_true'] at c2
    rcases c2 with c2 | c2
    · exact a5 x y c2 c3 c1
    · obtain ⟨w, c4, c5⟩ := free_not.1 c2
      exact not_far c1 c5 (a4 y w c3 c4)
  have b2 : ∀ y w, (Cr n (2 * δ) y w ∨ Cr n (2 * δ) w y) → y ∈ k.Y → w ∈ k.W → False := fun y w c1 c2 c3 => by
    have := a4 y w c2 c3
    unfold Cr at c1; omega
  have b3 : ∀ x w, Cr n δ x w → k.X n δ x = false → w ∈ k.W → False := fun x w c1 c2 c3 => by
    unfold TCode.X at c2
    rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at c2
    exact free_iff.1 c2.2 w c3 c1
  refine ⟨fun x y c1 c2 => ?_, fun y w c1 c2 => ?_, fun x w c1 c2 => ?_⟩ <;> cases σ <;> simp [TCode.Z, TCode.B, TCode.A] at c2
  · exact b3 x y c1 c2.1 c2.2
  · exact b1 x y c1 c2.1 c2.2
  · exact b2 w y (Or.inr c1) c2.2 c2.1
  · exact b2 y w (Or.inl c1) c2.1 c2.2
  · exact b1 x w c1 c2.2 c2.1
  · exact b3 x w c1 c2.2 c2.1
theorem tcode_begins (σ : Bool) : Begins n δ t (k.Z n δ) (k.B σ) (k.A σ) := by
  obtain ⟨a0, _⟩ := mem_tcodes.1 hk
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tcode_mem h1 h2 hk
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ a0
  have y1 := a1 y hy
  have y2 : y ∉ k.W := fun h => by have := a4 y y hy h; omega
  obtain ⟨x, hx⟩ := exists_cross h1 h2 y1.1 y1.2.1
  refine ⟨⟨x, by unfold Cr at hx; omega, by unfold Cr at hx; omega, by unfold Cr at hx; omega, ?_⟩, ⟨y, y1.1, y1.2.1, y1.2.2, ?_⟩, ⟨y, y1.1, y1.2.1, y1.2.2, ?_⟩⟩
  · unfold TCode.Z TCode.X
    rw [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', free_iff]
    exact ⟨fun h => a5 x y h hy hx, fun w hw h => not_far hx h (a4 y w hy hw)⟩
  · unfold TCode.B; cases σ <;> simp [hy, y2]
  · unfold TCode.A; cases σ <;> simp [hy, y2]
end

/-! ## The sets and the drawings -/
/-- the numbers depend only on the lengths that are possible in the three classes -/
theorem Num_congr (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {t : Nat} {Z B A Z' B' A' : Nat → Bool} (hZ : ∀ z, 2 ≤ z → z + 2 ≤ n → (z + t) % 2 = 0 → Z z = Z' z) (hB : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → B y = B' y)
    (hA : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → A w = A' w) {a b : Nat} (h3 : a + 2 ≤ b) (h4 : b + 2 ≤ a + n) : Num n δ t Z B A a b = Num n δ t Z' B' A' a b := by
  obtain ⟨q, r, h5, h6⟩ := class_pos (n := n) t (by omega) a b
  rw [Num_eq t Z B A h5 h6, Num_eq t Z' B' A' h5 h6]
  congr 1
  obtain ⟨u, hu⟩ : ∃ u, q = 2 * u ∨ q = 2 * u + 1 := ⟨q / 2, by omega⟩
  have e : q * n = 2 * (u * n) ∧ lam n q (b - a) = b - a ∨ q * n = 2 * (u * n) + n ∧ lam n q (b - a) = n - (b - a) := by
    rcases hu with hu | hu
    · exact Or.inl ⟨by rw [hu, Nat.mul_assoc], ite_eq_left (by omega)⟩
    · exact Or.inr ⟨by rw [hu, Nat.succ_mul, Nat.mul_assoc], ite_eq_right (by omega)⟩
  generalize lam n q (b - a) = l at *
  generalize q * n = N at *
  generalize u * n = N' at *
  rcases (by omega : r = 0 ∨ (0 < r ∧ r < δ) ∨ r = δ ∨ (δ < r ∧ r < n - δ) ∨ r = n - δ ∨ n - δ < r) with h | h | h | h | h | h
  · rw [h, fnum_zero, fnum_zero, hZ l (by omega) (by omega) (by omega)]
  · rw [fnum_plus _ h.1 h.2, fnum_plus _ h.1 h.2]
  · rw [h, fnum_right h1, fnum_right h1, hB l (by omega) (by omega) (by omega)]
  · rw [fnum_mid h1 _ h.1 h.2, fnum_mid h1 _ h.1 h.2]
  · rw [h, fnum_left h1 h2, fnum_left h1 h2, hA (n - l) (by omega) (by omega) (by omega)]
  · rw [fnum_minus h1 h2 _ h, fnum_minus h1 h2 _ h]
theorem decide_mem {p R : Prop} [Decidable p] {c : Bool} (h : p ↔ R ∧ c = true) (hR : R) : decide p = c := by
  cases c <;> simp [h, hR]
/-- every triple of sets comes from a code -/
theorem exists_tcode (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {t : Nat} {σ : Bool} {Z B A : Nat → Bool} (V : Valid n δ σ Z B A) (I : Begins n δ t Z B A) :
    ∃ k, k ∈ tcodes n δ t ∧ (∀ z, 2 ≤ z → z + 2 ≤ n → (z + t) % 2 = 0 → Z z = k.Z n δ z) ∧ (∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → B y = k.B σ y) ∧ ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → A w = k.A σ w := by
  let Y := (lens n (t + δ)).filter fun y => if σ then B y else A y
  let W := (lens n (t + δ)).filter fun w => if σ then !A w else !B w
  let F := (lens n t).filter fun x => free n δ Y x && free n δ W x
  have mY : ∀ y, y ∈ Y ↔ (2 ≤ y ∧ y + 2 ≤ n ∧ (y + (t + δ)) % 2 = 0) ∧ (if σ then B y else A y) = true := fun y => by rw [List.mem_filter, mem_lens (by omega)]
  have mW : ∀ w, w ∈ W ↔ (2 ≤ w ∧ w + 2 ≤ n ∧ (w + (t + δ)) % 2 = 0) ∧ (if σ then !A w else !B w) = true := fun w => by rw [List.mem_filter, mem_lens (by omega)]
  -- crossing diagonals
  have b1 : ∀ x y, Cr n δ x y → y ∈ Y → Z x = true := fun x y c1 c2 => by
    have c3 := ((mY y).1 c2).2
    cases σ
    · have := V.left x y c1
      cases h : Z x
      · exact absurd ⟨c3, h⟩ this
      · rfl
    · have := V.right x y c1
      cases h : Z x
      · exact absurd ⟨h, c3⟩ this
      · rfl
  have b3 : ∀ x w, Cr n δ x w → w ∈ W → Z x = false := fun x w c1 c2 => by
    have c3 := ((mW w).1 c2).2
    cases σ
    · have := V.right x w c1
      cases h : Z x
      · rfl
      · exact absurd ⟨h, by simpa using c3⟩ this
    · have := V.left x w c1
      cases h : Z x
      · rfl
      · exact absurd ⟨by simpa using c3, h⟩ this
  have b2 : ∀ y w, y ∈ Y → w ∈ W → y + 2 * δ ≤ w ∨ w + 2 * δ ≤ y := fun y w c1 c2 => by
    refine Classical.byContradiction fun h => ?_
    have d1 := (mY y).1 c1
    have d2 := (mW w).1 c2
    rcases near h1 h2 d1.1.1 d1.1.2.1 d2.1.1 d2.1.2.1 (by omega) h with h3 | ⟨x, h3, h4⟩
    · have d3 := d1.2
      have d4 := d2.2
      cases σ
      · exact V.opposite w y (by unfold Cr at h3 ⊢; omega) ⟨by simpa using d4, d3⟩
      · exact V.opposite y w h3 ⟨d3, by simpa using d4⟩
    · have := b1 x y h3 c1
      rw [b3 x w h4 c2] at this; exact absurd this (by decide)
  have agree : ∀ z, 2 ≤ z → z + 2 ≤ n → (z + t) % 2 = 0 → Z z = TCode.Z n δ ⟨Y, W, F.filter fun x => !Z x⟩ z := by
    intro z z1 z2 z3
    unfold TCode.Z TCode.X
    show Z z = !(decide (z ∈ F.filter fun x => !Z x) || !free n δ W z)
    cases h : free n δ W z
    · obtain ⟨w, h3, h4⟩ := free_not.1 h
      rw [b3 z w h4 h3]; simp
    · cases h3 : Z z
      · have h4 : z ∈ F.filter fun x => !Z x := by
          refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨(mem_lens (by omega)).2 ⟨z1, z2, z3⟩, ?_⟩, by simp [h3]⟩
          rw [Bool.and_eq_true]
          exact ⟨free_iff.2 fun y hy hc => by have := b1 z y hc hy; rw [h3] at this; exact absurd this (by decide), h⟩
        simp [h4]
      · have h4 : z ∉ F.filter fun x => !Z x := fun h5 => by have := (List.mem_filter.1 h5).2; rw [h3] at this; exact absurd this (by decide)
        simp [h4]
  refine ⟨⟨Y, W, F.filter fun x => !Z x⟩, mem_tcodes.2 ⟨?_, List.filter_sublist, ?_, List.filter_sublist⟩, agree, fun y y1 y2 y3 => ?_, fun w w1 w2 w3 => ?_⟩
  · show Y ≠ []
    cases σ
    · obtain ⟨y, y1, y2, y3, y4⟩ := I.left
      exact List.ne_nil_of_mem ((mY y).2 ⟨⟨y1, y2, by omega⟩, y4⟩)
    · obtain ⟨y, y1, y2, y3, y4⟩ := I.right
      exact List.ne_nil_of_mem ((mY y).2 ⟨⟨y1, y2, by omega⟩, y4⟩)
  · show W.Sublist ((lens n (t + δ)).filter (far δ Y))
    have e : W = (((lens n (t + δ)).filter (far δ Y)).filter fun w => if σ then !A w else !B w) := by
      rw [List.filter_filter]
      refine List.filter_congr fun w hw => ?_
      cases h : (if σ then !A w else !B w)
      · rfl
      · exact (far_iff.2 fun y hy => b2 y w hy ((mW w).2 ⟨(mem_lens (by omega)).1 hw, h⟩)).symm
    rw [e]; exact List.filter_sublist
  · unfold TCode.B
    cases σ
    · show B y = !decide (y ∈ W)
      rw [decide_mem (mW y) ⟨y1, y2, by omega⟩]; exact (Bool.not_not _).symm
    · exact (decide_mem (mY y) ⟨y1, y2, by omega⟩).symm
  · unfold TCode.A
    cases σ
    · exact (decide_mem (mY w) ⟨w1, w2, by omega⟩).symm
    · show A w = !decide (w ∈ W)
      rw [decide_mem (mW w) ⟨w1, w2, by omega⟩]; exact (Bool.not_not _).symm
/-- the code is determined by the three sets -/
theorem tcode_ext (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {t : Nat} {σ : Bool} {k k' : TCode} (hk : k ∈ tcodes n δ t) (hk' : k' ∈ tcodes n δ t) (hZ : ∀ z, 2 ≤ z → z + 2 ≤ n → (z + t) % 2 = 0 → k.Z n δ z = k'.Z n δ z)
    (hB : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → k.B σ y = k'.B σ y) (hA : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → k.A σ w = k'.A σ w) : k = k' := by
  obtain ⟨_, a2, a3, a4⟩ := mem_tcodes.1 hk
  obtain ⟨_, b2, b3, b4⟩ := mem_tcodes.1 hk'
  rcases k with ⟨Y, W, S⟩
  rcases k' with ⟨Y', W', S'⟩
  have eY : Y = Y' := subl_ext (nodup_lens n (t + δ)) (mem_subl.2 a2) (mem_subl.2 b2) fun y hy => by
    have c := (mem_lens (by omega)).1 hy
    cases σ
    · have := hA y c.1 c.2.1 (by omega); simpa [TCode.A] using this
    · have := hB y c.1 c.2.1 (by omega); simpa [TCode.B] using this
  have eW : W = W' := subl_ext (nodup_lens n (t + δ)) (mem_subl.2 (a3.trans List.filter_sublist)) (mem_subl.2 (b3.trans List.filter_sublist)) fun y hy => by
    have c := (mem_lens (by omega)).1 hy
    cases σ
    · have := hB y c.1 c.2.1 (by omega); simpa [TCode.B] using this
    · have := hA y c.1 c.2.1 (by omega); simpa [TCode.A] using this
  subst eY eW
  have eS : S = S' := subl_ext ((nodup_lens n t).filter _) (mem_subl.2 a4) (mem_subl.2 b4) fun x hx => by
    have c := List.mem_filter.1 hx
    have c1 := (mem_lens (by omega)).1 c.1
    have c2 := (Bool.and_eq_true _ _ ▸ c.2 : _ ∧ _).2
    have := hZ x c1.1 c1.2.1 c1.2.2
    unfold TCode.Z TCode.X at this
    simp only [c2] at this
    simpa using this
  rw [eS]
end

/-- the drawing for a position and a code -/
def tdraw (n δ : Nat) (σ : Bool) (t : Nat) (k : TCode) : BookDrawing n 3 := draw3 n δ t (k.Z n δ) (k.B σ) (k.A σ)
section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 2 ≤ m)
include hs hm
theorem tdraw_optimal {t : Nat} {k : TCode} (hk : k ∈ tcodes n δ t) : IsCrossingNumber n 3 (crossings (tdraw n δ σ t k)) :=
  (tcode_valid (by omega) (by omega) hk σ).optimal hs hm t
theorem tdraw_same {t t' : Nat} (ht : t < n) (ht' : t' < n) {k k' : TCode} (hk : k ∈ tcodes n δ t) (hk' : k' ∈ tcodes n δ t') (h : SamePages (tdraw n δ σ t k) (tdraw n δ σ t' k')) : t = t' ∧ k = k' := by
  have g1 : 2 ≤ δ := by omega
  have g2 : 2 * δ + 2 ≤ n := by omega
  obtain ⟨q, q', h1, h2, h3, h4⟩ := draw3_same hs hm (by omega) (by omega) (tcode_valid g1 g2 hk σ) (tcode_valid g1 g2 hk' σ) (tcode_begins g1 g2 hk σ) (tcode_begins g1 g2 hk' σ) h
  have e : t = t' ∧ q = q' := by
    rcases Nat.lt_trichotomy q q' with h5 | h5 | h5
    · have : (q + 1) * n ≤ q' * n := Nat.mul_le_mul_right n h5
      rw [Nat.succ_mul] at this; omega
    · subst h5; omega
    · have : (q' + 1) * n ≤ q * n := Nat.mul_le_mul_right n h5
      rw [Nat.succ_mul] at this; omega
  obtain ⟨rfl, rfl⟩ := e
  have e : ∀ z, lam n (q + q) z = z := fun z => ite_eq_left (by omega)
  simp only [e] at h2 h3 h4
  exact ⟨rfl, tcode_ext g1 g2 hk hk' h2 h3 h4⟩
theorem tdraw_congr {t : Nat} {Z B A : Nat → Bool} {k : TCode} (hZ : ∀ z, 2 ≤ z → z + 2 ≤ n → (z + t) % 2 = 0 → Z z = k.Z n δ z) (hB : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → B y = k.B σ y)
    (hA : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → A w = k.A σ w) : SamePages (draw3 n δ t Z B A) (tdraw n δ σ t k) := by
  intro i j x y a1 a2 a3 a4
  have key : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (draw3 n δ t Z B A).page i j = (tdraw n δ σ t k).page i j := fun i j a1 a2 => Fin.ext (by
    unfold tdraw
    rw [draw3_page t _ _ _ (by omega), draw3_page t _ _ _ (by omega), Num_congr (by omega) (by omega) hZ hB hA a1 a2])
  rw [key i j a1 a2, key x y a3 a4]
theorem tdraw_complete (h0 : 0 < n) {D : BookDrawing n 3} {P : Nat → Nat → Nat} (S : Sorted (D.col h0) P n 3) (W : Width P n m) :
    ∃ t₀, t₀ < n ∧ ∀ t, t = t₀ ∨ t = t₀ + n → ∃ k, k ∈ tcodes n δ t ∧ SamePages D (tdraw n δ σ t k) := by
  obtain ⟨t₀, h1, h2⟩ := cover_sorted hs hm h0 S W
  refine ⟨t₀, h1, fun t ht => ?_⟩
  obtain ⟨Z, B, A, V, I, h3⟩ := h2 t ht
  obtain ⟨k, h4, h5, h6, h7⟩ := exists_tcode (by omega) (by omega) V I
  exact ⟨k, h4, h3.trans (tdraw_congr hs hm h5 h6 h7)⟩
end
end KPageCrossing
