import KPageCrossing.ThreeDegree
/-! Three pages: a diagonal between the two neighbours of a vertex that does not lie on the page of one of the two next longer diagonals. -/
namespace KPageCrossing

section
variable {n δ : Nat} (Z B A : Nat → Bool)
/-- the page of the diagonal with the length `j` at a vertex; the diagonal with the length `0` would belong to the class `r` -/
def loc (n δ : Nat) (Z B A : Nat → Bool) (r j : Nat) : Nat := (if r + j < n then fnum n δ Z B A (r + j) j else fnum n δ Z B A (r + j - n) (n - j)) % 3
/-- the pages of the two diagonals of the length `3` that contain a diagonal of the length `2` in the class `r` -/
def nbl (n δ : Nat) (Z B A : Nat → Bool) (r : Nat) : Nat := if r = 0 then 0 else fnum n δ Z B A (r - 1) 3 % 3
def nbr (n δ : Nat) (Z B A : Nat → Bool) (r : Nat) : Nat := if r + 1 < n then fnum n δ Z B A (r + 1) 3 % 3 else fnum n δ Z B A 0 (n - 3) % 3
theorem Num_even {t u a b c : Nat} (hc : c < n) (h : a + b + t = 2 * u * n + c) : Num n δ t Z B A a b % 3 = fnum n δ Z B A c (b - a) % 3 := by
  rw [Num_eq t Z B A hc h, Nat.mul_add_mod]; unfold lam; rw [ite_eq_left (by omega)]
theorem Num_odd {t u a b c : Nat} (hc : c < n) (h : a + b + t = 2 * u * n + n + c) : Num n δ t Z B A a b % 3 = fnum n δ Z B A c (n - (b - a)) % 3 := by
  rw [Num_eq t Z B A (q := 2 * u + 1) hc (by rw [h, Nat.add_mul (2 * u) 1 n, Nat.one_mul]), Nat.mul_add_mod]; unfold lam; rw [ite_eq_right (by omega)]
theorem Num_loc {t u v r j : Nat} (h : 2 * v + t = 2 * u * n + r) (hr : r < n) (h2 : j + 2 ≤ n) : Num n δ t Z B A v (v + j) % 3 = loc n δ Z B A r j := by
  unfold loc
  by_cases h3 : r + j < n
  · rw [ite_eq_left h3, Num_even Z B A (u := u) h3 (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right h3, Num_odd Z B A (u := u) (c := r + j - n) (by omega) (by omega), Nat.add_sub_cancel_left]
theorem Num_nbl (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {t u a r : Nat} (h : 2 * (a + 2) + t = 2 * u * n + r) (hr : r < n) : Num n δ t Z B A a (a + 3) % 3 = nbl n δ Z B A r := by
  unfold nbl
  by_cases h3 : r = 0
  · rw [ite_eq_left h3]
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by
      rcases Nat.eq_zero_or_pos u with h4 | h4
      · subst h4; rw [Nat.mul_zero, Nat.zero_mul] at h; omega
      · omega⟩
    rw [Num_odd Z B A (u := u') (c := n - 1) (by omega) (by rw [Nat.mul_add 2 u' 1, Nat.add_mul (2 * u')] at h; omega), fnum_minus h1 h2 _ (by omega)]
  · rw [ite_eq_right h3, Num_even Z B A (u := u) (c := r - 1) (by omega) (by omega), Nat.add_sub_cancel_left]
theorem Num_nbr {t u a r : Nat} (hn : 4 ≤ n) (h : 2 * (a + 2) + t = 2 * u * n + r) (hr : r < n) : Num n δ t Z B A (a + 1) (a + 4) % 3 = nbr n δ Z B A r := by
  unfold nbr
  by_cases h3 : r + 1 < n
  · rw [ite_eq_left h3, Num_even Z B A (u := u) (c := r + 1) h3 (by omega), show a + 4 - (a + 1) = 3 by omega]
  · rw [ite_eq_right h3, Num_odd Z B A (u := u) (c := 0) (by omega) (by omega), show a + 4 - (a + 1) = 3 by omega]
end

section
variable {n δ : Nat} {Z B A : Nat → Bool} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {r j : Nat}
include h1 h2
/-- the pages at a vertex -/
theorem loc_cases (a1 : 2 ≤ j) (a2 : j + 2 ≤ n) (a3 : r < n) : (r + j < δ ∧ loc n δ Z B A r j = 1) ∨ (r + j = δ ∧ 1 ≤ loc n δ Z B A r j ∧ loc n δ Z B A r j ≤ 2) ∨ (δ < r + j ∧ r + j + δ < n ∧ loc n δ Z B A r j = 2) ∨ (r + j + δ = n ∧ (loc n δ Z B A r j = 2 ∨ loc n δ Z B A r j = 0)) ∨
    (n < r + j + δ ∧ r + j < n ∧ loc n δ Z B A r j = 0) ∨ (r + j = n ∧ loc n δ Z B A r j ≤ 1) ∨ (n < r + j ∧ r + j < n + δ ∧ loc n δ Z B A r j = 1) ∨ (r + j = n + δ ∧ 1 ≤ loc n δ Z B A r j ∧ loc n δ Z B A r j ≤ 2) ∨
    (n + δ < r + j ∧ r + j + δ < 2 * n ∧ loc n δ Z B A r j = 2) ∨ (r + j + δ = 2 * n ∧ (loc n δ Z B A r j = 2 ∨ loc n δ Z B A r j = 0)) ∨ (2 * n < r + j + δ ∧ loc n δ Z B A r j = 0) := by
  unfold loc
  by_cases h3 : r + j < n
  · rw [ite_eq_left h3]
    have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 (r + j) j
    omega
  · rw [ite_eq_right h3]
    have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 (r + j - n) (n - j)
    omega
theorem loc_right (h : r + j = δ) : loc n δ Z B A r j = if B j then 2 else 1 := by
  unfold loc; rw [ite_eq_left (by omega), h, fnum_right h1]; split <;> rfl
theorem loc_left (h : r + j + δ = n) : loc n δ Z B A r j = if A (n - j) then 0 else 2 := by
  unfold loc; rw [ite_eq_left (by omega), show r + j = n - δ by omega, fnum_left h1 h2]; split <;> rfl
omit h1 h2 in
theorem loc_zero (h : r + j = n) : loc n δ Z B A r j = if Z (n - j) then 1 else 0 := by
  unfold loc; rw [ite_eq_right (by omega), h, Nat.sub_self, fnum_zero]; split <;> rfl
omit h2 in
theorem loc_right' (h : r + j = n + δ) : loc n δ Z B A r j = if B (n - j) then 2 else 1 := by
  unfold loc; rw [ite_eq_right (by omega), h, Nat.add_sub_cancel_left, fnum_right h1]; split <;> rfl
theorem loc_left' (a2 : j + 2 ≤ n) (h : r + j + δ = 2 * n) : loc n δ Z B A r j = if A j then 0 else 2 := by
  unfold loc; rw [ite_eq_right (by omega), show r + j - n = n - δ by omega, fnum_left h1 h2, show n - (n - j) = j by omega]; split <;> rfl
/-- the pages of the two next longer diagonals -/
theorem nbl_cases (a3 : r < n) : (r = 0 ∧ nbl n δ Z B A r = 0) ∨ (r = 1 ∧ nbl n δ Z B A r ≤ 1) ∨ (1 < r ∧ r ≤ δ ∧ nbl n δ Z B A r = 1) ∨ (r = δ + 1 ∧ 1 ≤ nbl n δ Z B A r ∧ nbl n δ Z B A r ≤ 2) ∨ (δ + 1 < r ∧ r + δ ≤ n ∧ nbl n δ Z B A r = 2) ∨
    (r + δ = n + 1 ∧ (nbl n δ Z B A r = 2 ∨ nbl n δ Z B A r = 0)) ∨ (n + 1 < r + δ ∧ nbl n δ Z B A r = 0) := by
  unfold nbl
  by_cases h3 : r = 0
  · rw [ite_eq_left h3]; exact Or.inl ⟨h3, rfl⟩
  · rw [ite_eq_right h3]
    have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 (r - 1) 3
    omega
theorem nbr_cases (a3 : r < n) : (r + 1 < δ ∧ nbr n δ Z B A r = 1) ∨ (r + 1 = δ ∧ 1 ≤ nbr n δ Z B A r ∧ nbr n δ Z B A r ≤ 2) ∨ (δ ≤ r ∧ r + 1 + δ < n ∧ nbr n δ Z B A r = 2) ∨
    (r + 1 + δ = n ∧ (nbr n δ Z B A r = 2 ∨ nbr n δ Z B A r = 0)) ∨ (n ≤ r + δ ∧ r + 1 < n ∧ nbr n δ Z B A r = 0) ∨ (r + 1 = n ∧ nbr n δ Z B A r ≤ 1) := by
  unfold nbr
  by_cases h3 : r + 1 < n
  · rw [ite_eq_left h3]
    have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 (r + 1) 3
    omega
  · rw [ite_eq_right h3]
    have := fnum_cases (Z := Z) (B := B) (A := A) h1 h2 0 (n - 3)
    omega
omit h2 in
theorem nbl_right (h : r = δ + 1) : nbl n δ Z B A r = if B 3 then 2 else 1 := by
  unfold nbl; rw [ite_eq_right (by omega), h, Nat.add_sub_cancel, fnum_right h1]; split <;> rfl
theorem nbl_left (h : r + δ = n + 1) : nbl n δ Z B A r = if A (n - 3) then 0 else 2 := by
  unfold nbl; rw [ite_eq_right (by omega), show r - 1 = n - δ by omega, fnum_left h1 h2]; split <;> rfl
theorem nbr_right (h : r + 1 = δ) : nbr n δ Z B A r = if B 3 then 2 else 1 := by
  unfold nbr; rw [ite_eq_left (by omega), h, fnum_right h1]; split <;> rfl
theorem nbr_left (h : r + 1 + δ = n) : nbr n δ Z B A r = if A (n - 3) then 0 else 2 := by
  unfold nbr; rw [ite_eq_left (by omega), show r + 1 = n - δ by omega, fnum_left h1 h2]; split <;> rfl
/-- two lengths in the two outer divided classes -/
theorem Valid.far {σ : Bool} (V : Valid n δ σ Z B A) {y w : Nat} (y1 : 2 ≤ y) (y2 : y + 2 ≤ n) (w1 : 2 ≤ w) (w2 : w + 2 ≤ n) (e : (y + w) % 2 = 0) (hB : B y = σ) (hA : A w = !σ) : y + 2 * δ ≤ w ∨ w + 2 * δ ≤ y := by
  refine Classical.byContradiction fun h => ?_
  rcases near h1 h2 y1 y2 w1 w2 e h with h3 | ⟨x, h3, h4⟩
  · exact V.opposite y w h3 ⟨hB, hA⟩
  · have a1 := V.right x y h3
    have a2 := V.left x w h4
    cases h5 : Z x <;> cases σ
    · exact a2 ⟨hA, h5⟩
    · exact a1 ⟨h5, hB⟩
    · exact a1 ⟨h5, hB⟩
    · exact a2 ⟨hA, h5⟩
end
end KPageCrossing
