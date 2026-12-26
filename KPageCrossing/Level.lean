import KPageCrossing.TwoPages
/-! Two pages and `n = 2 m + 1` vertices: every edge is determined by its class and its level, that is, the number of vertices that it cuts off. -/
namespace KPageCrossing

/-- the number of vertices on the smaller side of the edge between `i` and `j` -/
def level (n i j : Nat) : Nat := min (max i j - min i j) (n - (max i j - min i j)) - 1
theorem level_symm (n i j : Nat) : level n i j = level n j i := by unfold level; rw [Nat.max_comm, Nat.min_comm i j]
theorem level_cases (n : Nat) {i j : Nat} (h : i < j) : (2 * (j - i) ≤ n ∧ level n i j = j - i - 1) ∨ (n < 2 * (j - i) ∧ level n i j = n - (j - i) - 1) := by
  unfold level
  rw [Nat.max_eq_right (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_of_lt h)]
  rcases Nat.le_total (j - i) (n - (j - i)) with h1 | h1
  · rw [Nat.min_eq_left h1]; omega
  · rw [Nat.min_eq_right h1]; omega
theorem level_cases' (n v u : Nat) : (v < u ∧ ((2 * (u - v) ≤ n ∧ level n v u = u - v - 1) ∨ (n < 2 * (u - v) ∧ level n v u = n - (u - v) - 1))) ∨ v = u ∨
    (u < v ∧ ((2 * (v - u) ≤ n ∧ level n v u = v - u - 1) ∨ (n < 2 * (v - u) ∧ level n v u = n - (v - u) - 1))) := by
  rcases (by omega : v < u ∨ v = u ∨ u < v) with h | h | h
  · exact Or.inl ⟨h, level_cases n h⟩
  · exact Or.inr (Or.inl h)
  · rw [level_symm]; exact Or.inr (Or.inr ⟨h, level_cases n h⟩)

/-- two numbers with given remainders -/
theorem diff_cases {X Y a b n : Nat} (h0 : 0 < n) (ha : X % n = a) (hb : Y % n = b) (h1 : X < Y + 2 * n) (h2 : Y < X + 2 * n) :
    X + b = Y + a ∨ X + b + n = Y + a ∨ X + b = Y + a + n ∨ X + b + 2 * n = Y + a ∨ X + b = Y + a + 2 * n := by
  have x1 := Nat.div_add_mod X n
  have x2 := Nat.div_add_mod Y n
  have x3 := Nat.mod_lt X h0
  have x4 := Nat.mod_lt Y h0
  rw [ha] at x1 x3
  rw [hb] at x2 x4
  generalize X / n = q at *
  generalize Y / n = q' at *
  have big : ∀ k, 3 ≤ k → 3 * n ≤ n * k := fun k hk => by rw [Nat.mul_comm 3 n]; exact Nat.mul_le_mul_left n hk
  rcases Nat.le_total q q' with h3 | h3
  · obtain ⟨k, rfl⟩ : ∃ k, q' = q + k := ⟨q' - q, by omega⟩
    rw [Nat.mul_add] at x2
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | h4
    · omega
    · omega
    · omega
    · have := big k h4; omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = q' + k := ⟨q - q', by omega⟩
    rw [Nat.mul_add] at x1
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | h4
    · omega
    · omega
    · omega
    · have := big k h4; omega

section
variable {n m t : Nat} (hn : n = 2 * m + 1)
include hn
/-- An edge is determined by its class and its level. -/
theorem edge_unique {i j i' j' : Nat} (h1 : i + 2 ≤ j) (h2 : j + 2 ≤ i + n) (h3 : j < n) (h1' : i' + 2 ≤ j') (h2' : j' + 2 ≤ i' + n) (h3' : j' < n)
    (h4 : (i + j + t) % n = (i' + j' + t) % n) (h5 : level n i j = level n i' j') : i = i' ∧ j = j' := by
  have h6 := diff_cases (X := i + j + t) (Y := i' + j' + t) (by omega) h4 rfl (by omega) (by omega)
  have h7 := level_cases n (show i < j by omega)
  have h8 := level_cases n (show i' < j' by omega)
  omega
/-- There is an edge for every class and every level. -/
theorem edge_exists (t : Nat) {r l : Nat} (hr : r < n) (h1 : 1 ≤ l) (h2 : l + 1 ≤ m) : ∃ i j, i + 2 ≤ j ∧ j + 2 ≤ i + n ∧ j < n ∧ (i + j + t) % n = r ∧ level n i j = l := by
  have h0 : 0 < n := by omega
  -- the first vertex
  let N := r + (l + 1 + t) * (n - 1)
  let x := (N * (m + 1)) % n
  have hx : x < n := Nat.mod_lt _ h0
  have e1 : (x + (x + (l + 1)) + t) % n = r := by
    have x1 := Nat.div_add_mod (N * (m + 1)) n
    generalize hq : N * (m + 1) / n = q at x1
    have x1 : n * q + x = N * (m + 1) := x1
    have x2 : (l + 1 + t) * (n - 1) + (l + 1 + t) = n * (l + 1 + t) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm]
    have x3 : ∀ N : Nat, 2 * (N * (m + 1)) = n * N + N := fun N => by rw [hn]; grind
    have x3 := x3 N
    have x4 : x + (x + (l + 1)) + t + n * (2 * q) = r + n * (N + (l + 1 + t)) := by
      rw [Nat.mul_add, ← x2, Nat.mul_left_comm]
      have : N = r + (l + 1 + t) * (n - 1) := rfl
      omega
    rw [← Nat.add_mul_mod_self_left _ n (2 * q), x4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rcases Nat.lt_or_ge (x + (l + 1)) n with h3 | h3
  · refine ⟨x, x + (l + 1), by omega, by omega, h3, e1, ?_⟩
    have h4 := level_cases n (show x < x + (l + 1) by omega)
    omega
  · refine ⟨x + (l + 1) - n, x, by omega, by omega, hx, ?_, ?_⟩
    · rw [← Nat.add_mod_right, show x + (l + 1) - n + x + t + n = x + (x + (l + 1)) + t by omega]; exact e1
    · have h4 := level_cases n (show x + (l + 1) - n < x by omega)
      omega
theorem level_bounds {i j : Nat} (h1 : i + 2 ≤ j) (h2 : j + 2 ≤ i + n) : 1 ≤ level n i j ∧ level n i j + 1 ≤ m := by
  have h4 := level_cases n (show i < j by omega)
  omega

/-- Crossing edges in the classes `0` and `m + 1` -/
theorem cross_level {a a' b b' : Nat} (h1 : a < a') (h2 : a' < b) (h3 : b < b') (h4 : b' < n)
    (h5 : ((a + b + t) % n = 0 ∧ (a' + b' + t) % n = m + 1) ∨ ((a + b + t) % n = m + 1 ∧ (a' + b' + t) % n = 0)) : m ≤ level n a b + level n a' b' := by
  have x1 := level_cases n (show a < b by omega)
  have x2 := level_cases n (show a' < b' by omega)
  rcases h5 with h5 | h5
  · have h6 := diff_cases (by omega) h5.1 h5.2 (by omega) (by omega)
    omega
  · have h6 := diff_cases (by omega) h5.1 h5.2 (by omega) (by omega)
    omega
/-- Two edges in the classes `0` and `m + 1` cross if the sum of their levels is at least `m`. -/
theorem level_cross {x y x' y' : Nat} (h1 : x + 2 ≤ y) (h2 : y + 2 ≤ x + n) (h3 : y < n) (h1' : x' + 2 ≤ y') (h2' : y' + 2 ≤ x' + n) (h3' : y' < n)
    (h5 : (x + y + t) % n = 0) (h5' : (x' + y' + t) % n = m + 1) (h6 : m ≤ level n x y + level n x' y') : (x < x' ∧ x' < y ∧ y < y') ∨ (x' < x ∧ x < y' ∧ y' < y) := by
  have x1 := level_cases n (show x < y by omega)
  have x2 := level_cases n (show x' < y' by omega)
  have h7 := diff_cases (by omega) h5 h5' (by omega) (by omega)
  omega
/-- the levels of the two edges at an exception -/
theorem level_exception {v u r : Nat} (hv : v < n) (hu : u < n) (h1 : 2 ≤ r) (h2 : r + 1 ≤ m) (h3 : (v + v + t) % n = r) :
    ((v + u + t) % n = 0 → level n v u = r - 1) ∧ ((v + u + t) % n = m + 1 → level n v u = m - r) := by
  have x1 := level_cases' n v u
  constructor
  · intro h4
    have h7 := diff_cases (by omega) h3 h4 (by omega) (by omega)
    omega
  · intro h4
    have h7 := diff_cases (by omega) h3 h4 (by omega) (by omega)
    omega
end
end KPageCrossing
