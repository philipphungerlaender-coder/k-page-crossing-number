import KPageCrossing.Order
import KPageCrossing.Upper
/-! The `k`-page crossing number of the complete graph `K_n`, for all `k ≥ 1` and all `n`. -/
namespace KPageCrossing

/-- Every `k`-page drawing of `K_n` has at least `Z24 k n / 24` crossings. -/
theorem lower_bound {n k : Nat} (hk : 1 ≤ k) (D : BookDrawing n k) : Z24 k n ≤ 24 * crossings D := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [Z24, strip, Nat.zero_div, Nat.zero_mod]
  · obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
    rw [ordered D s h1 h2]
    exact lower_ordered hk _ (fun a b => (D.page (s a) (s b)).isLt) n

/-- The drawing of Damiani, D'Antona and Salemi: the page of the edge between `i` and `j` is the block that contains `(i + j) mod n`. -/
def blockDrawing (n k : Nat) (hk : 1 ≤ k) : BookDrawing n k where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := ⟨blk k n ((i.val + j.val) % n), blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩
  page_symm i j := Fin.ext (by dsimp only; rw [Nat.add_comm])

theorem upper_bound (n k : Nat) (hk : 1 ≤ k) : 24 * crossings (blockDrawing n k hk) = Z24 k n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [crossings, sumFin, Z24, strip, Nat.zero_div, Nat.zero_mod]
  · have h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F ⟨i % n, Nat.mod_lt _ h0⟩ := by
      intro F
      unfold sumFin
      rw [sum_list ⟨0, h0⟩, List.length_finRange]
      refine sumN_congr fun i hi => congrArg F (Fin.ext ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
      simp [Nat.mod_eq_of_lt hi]
    rw [ordered (blockDrawing n k hk) (fun i => ⟨i % n, Nat.mod_lt _ h0⟩) h1 (fun i j hi hj => by
      show i % n < j % n ↔ _
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]), ← upper_ordered k n hk]
    congr 1
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    show (if blk k n ((a % n + c % n) % n) = blk k n ((b % n + d % n) % n) then 1 else 0) = if rotd (blk k n) n 0 a c = rotd (blk k n) n 0 b d then 1 else 0
    unfold rotd
    rw [← Nat.add_mod, ← Nat.add_mod, Nat.add_zero, Nat.add_zero]

/-! ## The formula of de Klerk, Pasechnik and Salazar -/
theorem strip_rat (n r : Nat) (h : r ≤ n) : ((strip n r : Nat) : Rat) = 24 * F r n := by
  have h1 : (((strip n r : Nat) : Int) : Rat) = (((r : Int) * (r - 1) * (r - 2) * (2 * n - 3 - r) : Int) : Rat) := congrArg _ (strip_int n r h)
  simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast] at h1
  rw [h1]
  unfold F
  show (r : Rat) * (r - 1) * (r - 2) * (2 * n - 3 - r) = _
  grind
theorem Z_nat (n k : Nat) (hk : 1 ≤ k) : ((Z24 k n : Nat) : Rat) = 24 * Z k n := by
  have hr := Nat.mod_lt n hk
  have hd := Nat.div_add_mod n k
  have h1 : n / k ≤ n := Nat.div_le_self n k
  have e1 : ((n % k * strip n (n / k + 1) : Nat) : Rat) = 24 * (((n % k : Nat) : Rat) * F (((n / k : Nat) : Rat) + 1) n) := by
    rcases Nat.eq_zero_or_pos (n % k) with h0 | h0
    · rw [h0]; grind
    · have h2 : n / k + 1 ≤ n := by
        have : 1 * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ hk
        omega
      have h3 := strip_rat n (n / k + 1) h2
      rw [Rat.natCast_add] at h3
      rw [Rat.natCast_mul, h3]
      show _ * (24 * F (((n / k : Nat) : Rat) + 1) n) = _
      grind
  have e2 : (((k - n % k) * strip n (n / k) : Nat) : Rat) = 24 * (((k : Rat) - ((n % k : Nat) : Rat)) * F ((n / k : Nat) : Rat) n) := by
    have h4 : (((k - n % k : Nat) : Nat) : Rat) + ((n % k : Nat) : Rat) = k := by
      rw [← Rat.natCast_add]; congr 1; omega
    rw [Rat.natCast_mul, strip_rat n _ h1, ← h4]
    grind
  unfold Z24 Z
  rw [Rat.natCast_add, e1, e2]
  grind

/-- The `k`-page crossing number of the complete graph `K_n` is `Z_k(n)`, for all `k ≥ 1` and all `n`. -/
theorem crossing_number (n k c : Nat) (hk : 1 ≤ k) : IsCrossingNumber n k c ↔ (c : Rat) = Z k n := by
  have h1 := upper_bound n k hk
  have h0 : (c : Rat) = Z k n ↔ 24 * c = Z24 k n := by
    have h := Z_nat n k hk
    constructor
    · intro hc
      have : ((24 * c : Nat) : Rat) = ((Z24 k n : Nat) : Rat) := by rw [h, Rat.natCast_mul, hc]; rfl
      exact Rat.natCast_inj.1 this
    · intro hc
      rw [← hc, Rat.natCast_mul] at h
      have h' : (24 : Rat) * c = 24 * Z k n := h
      grind
  rw [h0]
  constructor
  · intro ⟨⟨D, hD⟩, h⟩
    have h2 := lower_bound hk D
    have h3 := h (blockDrawing n k hk)
    omega
  · intro h
    refine ⟨⟨blockDrawing n k hk, by omega⟩, fun D => ?_⟩
    have h2 := lower_bound hk D
    omega
/-- The crossing number exists. -/
theorem exists_crossing_number (n k : Nat) (hk : 1 ≤ k) : ∃ c, IsCrossingNumber n k c := by
  have h1 := upper_bound n k hk
  exact ⟨crossings (blockDrawing n k hk), ⟨blockDrawing n k hk, rfl⟩, fun D => by have := lower_bound hk D; omega⟩

/-! ## Two pages -/
theorem Z24_two (n : Nat) : Z24 2 n = 6 * (n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2)) := by
  unfold Z24 strip
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rcases hm with h | h
  · subst h
    rw [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega, show (2 * m - 1) / 2 = m - 1 by omega, show (2 * m - 2) / 2 = m - 1 by omega, show (2 * m - 3) / 2 = m - 2 by omega]
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h1 | h1 | h1
    · subst h1; rfl
    · subst h1; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 2 := ⟨m - 2, by omega⟩
      rw [show 2 * (2 * (x + 2)) - 3 - (x + 2) = 3 * x + 3 by omega, show x + 2 - 1 = x + 1 by omega, show x + 2 - 2 = x by omega]
      grind
  · subst h
    rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1 - 2) / 2 = m - 1 by omega, show (2 * m + 1 - 3) / 2 = m - 1 by omega]
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h1 | h1 | h1
    · subst h1; rfl
    · subst h1; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 2 := ⟨m - 2, by omega⟩
      rw [show 2 * (2 * (x + 2) + 1) - 3 - (x + 2 + 1) = 3 * x + 4 by omega, show 2 * (2 * (x + 2) + 1) - 3 - (x + 2) = 3 * x + 5 by omega,
        show x + 2 + 1 - 1 = x + 2 by omega, show x + 2 + 1 - 2 = x + 1 by omega, show x + 2 - 1 = x + 1 by omega, show x + 2 - 2 = x by omega]
      grind
/-- For two pages the formula is the number `Z(n)` of the Harary–Hill conjecture. This case was proved by Ábrego, Aichholzer, Fernández-Merchant, Ramos and Salazar. -/
theorem crossing_number_two (n c : Nat) : IsCrossingNumber n 2 c ↔ 4 * c = n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) := by
  have h1 := Z24_two n
  have h2 := upper_bound n 2 (by omega)
  constructor
  · intro ⟨⟨D, hD⟩, h⟩
    have h3 := lower_bound (by omega) D
    have h4 := h (blockDrawing n 2 (by omega))
    omega
  · intro h
    refine ⟨⟨blockDrawing n 2 (by omega), by omega⟩, fun D => ?_⟩
    have h3 := lower_bound (by omega) D
    omega
end KPageCrossing
