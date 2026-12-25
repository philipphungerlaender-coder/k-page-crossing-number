import KPageCrossing.Lower
/-! The formula `Z k n` of de Klerk, Pasechnik and Salazar, and the lower bound for every `k`. -/
namespace KPageCrossing

/-- 24 times the average number of crossings of `r` consecutive classes of parallel edges -/
def strip (n r : Nat) : Nat := r * (r - 1) * (r - 2) * (2 * n - 3 - r)
def Z24 (k n : Nat) : Nat := (n % k) * strip n (n / k + 1) + (k - n % k) * strip n (n / k)

theorem strip_int (n r : Nat) (h : r ≤ n) : (strip n r : Int) = r * (r - 1) * (r - 2) * (2 * n - 3 - r) := by
  unfold strip
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with h1 | h1 | h1 | h1
  · subst h1; simp
  · subst h1; simp
  · subst h1; simp
  · simp only [Int.natCast_mul]
    rw [show ((r - 1 : Nat) : Int) = (r : Int) - 1 by omega, show ((r - 2 : Nat) : Int) = (r : Int) - 2 by omega, show ((2 * n - 3 - r : Nat) : Int) = 2 * (n : Int) - 3 - r by omega]

/-! ## One page -/
theorem count3 : ∀ n, 6 * t3 n (fun _ _ _ => 1) = n * (n - 1) * (n - 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h := edge_count 1 (n + 1)
    rw [t3_succ, Nat.mul_add, count3 (n + 1)]
    rw [show n + 1 - 1 = n from rfl] at h ⊢
    rw [show n + 2 - 1 = n + 1 from rfl, show n + 2 - 2 = n from rfl]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
      rw [show x + 1 + 1 - 2 = x by omega]
      grind
theorem count4 : ∀ n, 24 * t4 n (fun _ _ _ _ => 1) = n * (n - 1) * (n - 2) * (n - 3)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h := count3 (n + 1)
    rw [t4_succ, Nat.mul_add, count4 (n + 1)]
    rw [show n + 1 - 1 = n from rfl] at h ⊢
    rw [show n + 2 - 1 = n + 1 from rfl, show n + 2 - 2 = n from rfl]
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with h0 | h0 | h0
    · subst h0; rfl
    · subst h0; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, n = x + 2 := ⟨n - 2, by omega⟩
      rw [show x + 2 + 1 - 2 = x + 1 by omega] at h ⊢
      rw [show x + 2 + 1 - 3 = x by omega, show x + 2 + 2 - 3 = x + 1 by omega]
      grind

/-! ## The lower bound -/
/-- Every drawing of `K_n` on `k` pages has at least `Z24 k n / 24` crossings. -/
theorem lower_ordered {k : Nat} (hk : 1 ≤ k) (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) (n : Nat) : Z24 k n ≤ 24 * T col n := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with h1 | h2
  · subst h1
    have e : T col n = t4 n fun _ _ _ _ => 1 := t4_congr fun a b c d _ _ _ _ => by
      have h1 := hcol a c
      have h2 := hcol b d
      exact ite_eq_left (by omega)
    rw [e, count4]
    unfold Z24 strip
    rw [Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul, show 2 * n - 3 - n = n - 3 by omega]
    exact Nat.le_refl _
  · have hdiv := Nat.div_add_mod n k
    have hr := Nat.mod_lt n (show 0 < k by omega)
    unfold Z24
    generalize n / k = m at *
    generalize n % k = r at *
    have hmn : m ≤ n := by
      have : 1 * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hN : (n : Int) = k * m + r := by rw [← hdiv]; simp only [Int.natCast_add, Int.natCast_mul]
    rcases (by omega : m = 0 ∨ 1 ≤ m) with h0 | h0
    · subst h0; simp [strip]
    · rcases Nat.eq_zero_or_pos r with h3 | h3
      · subst h3
        rcases (by omega : m = 1 ∨ 2 ≤ m) with h4 | h4
        · subst h4; simp [strip]
        · obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
          have h5 : 2 * (q + 2) ≤ k * (q + 2) := Nat.mul_le_mul_right _ h2
          have h := poly_bound col hcol n q (by omega)
          have hs := strip_int n (q + 2) hmn
          apply Int.ofNat_le.1
          rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Int.natCast_mul, Int.natCast_mul, hs]
          refine Int.le_trans (Int.le_of_eq ?_) h
          rw [hN]
          simp only [Int.natCast_add]
          show (k : Int) * (((q : Int) + 2) * ((q : Int) + 2 - 1) * ((q : Int) + 2 - 2) * (2 * ((k : Int) * ((q : Int) + 2) + 0) - 3 - ((q : Int) + 2))) = _
          show _ = 6 * ((k : Int) * ((q : Int) + 2) + 0) * ((k : Int) * ((q : Int) + 2) + 0 - 1) * (q + 1) * q - 4 * (k + 1) * ((k : Int) * ((q : Int) + 2) + 0) * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q
          grind
      · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
        have h5 : 2 * (q + 1) ≤ k * (q + 1) := Nat.mul_le_mul_right _ h2
        have h := poly_bound col hcol n q (by omega)
        have hs := strip_int n (q + 1) hmn
        have hs' := strip_int n (q + 1 + 1) (by omega)
        apply Int.ofNat_le.1
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hs, hs', show ((k - r : Nat) : Int) = (k : Int) - r by omega]
        refine Int.le_trans (Int.le_of_eq ?_) h
        rw [hN]
        simp only [Int.natCast_add]
        show (r : Int) * (((q : Int) + 1 + 1) * ((q : Int) + 1 + 1 - 1) * ((q : Int) + 1 + 1 - 2) * (2 * ((k : Int) * ((q : Int) + 1) + r) - 3 - ((q : Int) + 1 + 1))) +
          ((k : Int) - r) * (((q : Int) + 1) * ((q : Int) + 1 - 1) * ((q : Int) + 1 - 2) * (2 * ((k : Int) * ((q : Int) + 1) + r) - 3 - ((q : Int) + 1))) = _
        show _ = 6 * ((k : Int) * ((q : Int) + 1) + r) * ((k : Int) * ((q : Int) + 1) + r - 1) * (q + 1) * q - 4 * (k + 1) * ((k : Int) * ((q : Int) + 1) + r) * (q + 2) * (q + 1) * q + 3 * k * (q + 3) * (q + 2) * (q + 1) * q
        grind
end KPageCrossing
