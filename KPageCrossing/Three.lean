import KPageCrossing.AllDrawings
import KPageCrossing.Divided
/-! Three pages: in a sorted drawing with the least possible number of crossings, the numbers of the diagonals do not decrease if the class increases. So at most three classes are divided between two pages. -/
namespace KPageCrossing

section
variable {c P : Nat → Nat → Nat} {n m : Nat} (S : Sorted c P n 3) (W : Width P n m) (hm : 2 ≤ m) (h1 : 3 * m + 1 ≤ n) (h2 : n ≤ 3 * m + 3)
include S W hm h1 h2
/-- Three steps with crossing diagonals lead from one diagonal to the other. -/
theorem Sorted.three_step {a b a' b' : Nat} (h3 : a' < a) (h4 : a + 2 ≤ b) (h5 : b' + 2 ≤ a' + n) (h6 : a + b + 1 = a' + b') : P a b ≤ P a' b' := by
  rcases (by omega : n = 3 * m + 1 ∨ 3 * m + 2 ≤ n) with h7 | h7
  · -- from `a', b'` to `b, a + n`, the class increases by `m` in every step
    have key : ∀ u v w x : Nat, a' < u → u < v → v < b → b' < w → w < x → x < a + n → w < a' + n → x < u + n → a < v → u - a' + (w - b') ≤ m → v - u + (x - w) ≤ m → b - v + (a + n - x) ≤ m → P a b ≤ P a' b' := by
      intro u v w x a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3
      have c1 := (W a' u b' w a1 (by omega) a4 a7).1 b1
      have c2 := (W u v w x a2 (by omega) a5 a8).1 b2
      have c3 := (W v b x (a + n) a3 (by omega) a6 (by omega)).1 b3
      rw [S.flip a b h4 (by omega)] at c3
      omega
    rcases (by omega : b - a' ≤ m + 1 ∨ (m + 2 ≤ b - a' ∧ b - a' + 1 ≤ 2 * m) ∨ 2 * m ≤ b - a') with h8 | h8 | h8
    · refine key (b - 2) (b - 1) (b' + m - (b - a' - 2)) (b' + 2 * m - (b - a' - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    · refine key (a' + (m - 1)) (b - 1) (b' + 1) (b' + 2 * m - (b - a' - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    · refine key (a' + (m - 1)) (a' + 2 * (m - 1)) (b' + 1) (b' + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · -- from `a, b` to `b', a' + n`, the class increases by at least `m + 1` in every step
    have key : ∀ u v w x : Nat, a < u → u < v → v < b' → b < w → w < x → x < a' + n → u < b → v < w → b' < x → m < u - a + (w - b) → m < v - u + (x - w) → m < b' - v + (a' + n - x) → P a b ≤ P a' b' := by
      intro u v w x a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3
      have c1 := (W a u b w a1 a7 a4 (by omega)).2 b1
      have c2 := (W u v w x a2 a8 a5 (by omega)).2 b2
      have c3 := (W v b' x (a' + n) a3 a9 a6 (by omega)).2 b3
      rw [S.flip a' b' (by omega) h5] at c3
      omega
    rcases (by omega : b' - a ≤ m + 2 ∨ (m + 3 ≤ b' - a ∧ b' - a ≤ 2 * m) ∨ 2 * m + 1 ≤ b' - a) with h8 | h8 | h8
    · refine key (a + 1) (a + 2) (b + m) (a' + n - (m + 1 - (b' - a - 2))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    · refine key (a + 1) (b' - m) (b + m) (a' + n - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    · refine key (b' - 2 * m) (b' - m) (b + m + 1 - (b' - 2 * m - a)) (a' + n - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
/-- the numbers do not decrease if the class increases -/
theorem Sorted.three_mono {a b a' b' : Nat} (h3 : a + 2 ≤ b) (h4 : b + 2 ≤ a + n) (h5 : a' + 2 ≤ b') (h6 : b' + 2 ≤ a' + n) (h7 : a + b < a' + b') : P a b ≤ P a' b' := by
  have inner : ∀ {a b a' b' : Nat}, a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a + b < a' + b' → a' < a → P a b ≤ P a' b' := by
    intro a b a' b' h3 h4 h5 h6 h7 h8
    exact Nat.le_trans (S.three_step W hm h1 h2 (b' := b + (a - a') + 1) h8 h3 (by omega) (by omega)) (S.le (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) h5 h6)
  rcases Nat.lt_or_ge a' a with h8 | h8
  · exact inner h3 h4 h5 h6 h7 h8
  · rcases Nat.lt_or_ge b' b with h9 | h9
    · have := inner (a := b) (b := a + n) (a' := b') (b' := a' + n) h4 (by omega) h6 (by omega) (by omega) h9
      rw [S.flip a b h3 h4, S.flip a' b' h5 h6] at this
      omega
    · exact S.le (by omega) h8 h9 h3 h4 h5 h6
end

/-! ## The first class with a given number -/
section
variable {c P : Nat → Nat → Nat} {n m : Nat} (S : Sorted c P n 3) (W : Width P n m) (hm : 2 ≤ m) (h1 : 3 * m + 1 ≤ n) (h2 : n ≤ 3 * m + 3)
/-- `s` is the first class that contains a diagonal with a number of at least `i` -/
def First (P : Nat → Nat → Nat) (n i s : Nat) : Prop :=
  (∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = s ∧ i ≤ P a b) ∧ ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → i ≤ P a b → s ≤ a + b
include S in
theorem Sorted.exists_first (h0 : 5 ≤ n) (i : Nat) : ∃ s, First P n i s := by
  have h3 : ∀ q, q ≤ P (0 + q * n) (2 + q * n) := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      have h2 := S.flip (0 + q * n) (2 + q * n) (by omega) (by omega)
      have h3 := S.flip (2 + q * n) (0 + q * n + n) (by omega) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]; omega
  obtain ⟨s, _, _, s3, s4⟩ := first_true (Q := fun s => ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = s ∧ i ≤ P a b) (q := 0 + i * n + (2 + i * n) + 1) _ 0 (Nat.zero_add _)
    ⟨0 + i * n + (2 + i * n), Nat.zero_le _, Nat.lt_succ_self _, _, _, by omega, by omega, rfl, h3 i⟩
  refine ⟨s, s3, fun a b a1 a2 a3 => ?_⟩
  exact Classical.byContradiction fun h => s4 (a + b) (Nat.zero_le _) (by omega) ⟨a, b, a1, a2, rfl, a3⟩
include S W hm h1 h2
/-- all diagonals of the later classes have a number of at least `i` -/
theorem First.after {i s : Nat} (F : First P n i s) {a b : Nat} (h3 : a + 2 ≤ b) (h4 : b + 2 ≤ a + n) (h5 : s < a + b) : i ≤ P a b := by
  obtain ⟨⟨x, y, x1, x2, x3, x4⟩, _⟩ := F
  exact Nat.le_trans x4 (S.three_mono W hm h1 h2 x1 x2 h3 h4 (by omega))
omit S W hm h1 h2 in
/-- the diagonals of the earlier classes have a smaller number -/
theorem First.before {i s : Nat} (F : First P n i s) {a b : Nat} (h3 : a + 2 ≤ b) (h4 : b + 2 ≤ a + n) (h5 : a + b < s) : P a b < i :=
  Classical.byContradiction fun h => by have := F.2 a b h3 h4 (by omega); omega
omit S in
/-- the first class with the number `i + 1` is at most `m + 1` classes behind the first class with the number `i` -/
theorem First.next_le {i s s' : Nat} (F : First P n i s) (F' : First P n (i + 1) s') : s' ≤ s + m + 1 := by
  obtain ⟨⟨a, b, x1, x2, x3, x4⟩, _⟩ := F
  have key : ∀ u v, 1 ≤ u → 1 ≤ v → u + v = m + 1 → a + u < b → b + v < a + n → s' ≤ s + m + 1 := by
    intro u v u1 u2 u3 u4 u5
    have w := (W a (a + u) b (b + v) (by omega) u4 (by omega) u5).2 (by omega)
    have := F'.2 (a + u) (b + v) (by omega) (by omega) (by omega)
    omega
  rcases (by omega : m + 1 ≤ b - a ∨ b - a ≤ m) with h3 | h3
  · exact key m 1 (by omega) (by omega) rfl (by omega) (by omega)
  · exact key (b - a - 1) (m + 2 - (b - a)) (by omega) (by omega) (by omega) (by omega) (by omega)
omit S in
/-- the first class with the number `i + 1` is at least `m` classes behind the first class with the number `i` -/
theorem First.next_ge {i s s' : Nat} (F : First P n i s) (F' : First P n (i + 1) s') (h3 : 2 * n ≤ s') : s + m ≤ s' := by
  obtain ⟨⟨a, b, x1, x2, x3, x4⟩, _⟩ := F'
  have key : ∀ u v, 1 ≤ u → 1 ≤ v → u + v = m → a + v < b → b + u < a + n → s + m ≤ s' := by
    intro u v u1 u2 u3 u4 u5
    have w := (W (a - u) a (b - v) b (by omega) (by omega) (by omega) (by omega)).1 (by omega)
    have := F.2 (a - u) (b - v) (by omega) (by omega) (by omega)
    omega
  rcases (by omega : m ≤ b - a ∨ b - a < m) with h3 | h3
  · exact key 1 (m - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (m + 1 - (b - a)) (b - a - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
omit W hm h1 h2 in
/-- after a full turn, the class increases by `n` and the number by `3` -/
theorem First.turn {i s s' : Nat} (F : First P n i s) (F' : First P n (i + 3) s') (h3 : 2 * n ≤ s') : s' = s + n := by
  obtain ⟨⟨a, b, x1, x2, x3, x4⟩, f⟩ := F
  obtain ⟨⟨a', b', y1, y2, y3, y4⟩, f'⟩ := F'
  have e1 := S.flip a b x1 x2
  have e2 := S.flip (b' - n) a' (by omega) (by omega)
  rw [show b' - n + n = b' by omega] at e2
  have g1 := f' b (a + n) x2 (by omega) (by omega)
  have g2 := f (b' - n) a' (by omega) (by omega) (by omega)
  omega
end

section
variable {c P : Nat → Nat → Nat} {n m : Nat} (S : Sorted c P n 3) (W : Width P n m) (hm : 2 ≤ m) (h1 : 3 * m + 1 ≤ n) (h2 : n ≤ 3 * m + 3)
include S W hm h1 h2
/-- the first classes with the numbers `i`, `i + 1`, `i + 2`, … -/
theorem Sorted.exists_cuts : ∃ (i : Nat) (T : Nat → Nat), (∀ l, First P n (i + l) (T l)) ∧ (∀ l, 2 * n ≤ T l) ∧ (∀ l, T l + m ≤ T (l + 1) ∧ T (l + 1) ≤ T l + m + 1) ∧ ∀ l, T (l + 3) = T l + n := by
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice fun l => S.exists_first (by omega) (P n (n + 2) + 1 + l)
  have large : ∀ l, 2 * n ≤ T l := by
    intro l
    obtain ⟨a, b, x1, x2, x3, x4⟩ := (hT l).1
    refine Classical.byContradiction fun h => ?_
    have := S.three_mono W hm h1 h2 x1 x2 (a' := n) (b' := n + 2) (by omega) (by omega) (by omega)
    omega
  exact ⟨_, T, hT, large, fun l => ⟨(hT l).next_ge W hm h1 h2 (hT (l + 1)) (large _), (hT l).next_le W hm h1 h2 (hT (l + 1))⟩, fun l => (hT l).turn S (hT (l + 3)) (large _)⟩
end

section
variable {c : Nat → Nat → Nat} {n : Nat}
/-- some full turns, for two crossing diagonals -/
theorem Circle.turn (C : Circle c n) {a a' b b' : Nat} (h1 : a < a') (h2 : a' < b) (h3 : b < b') (h4 : b' < a + n) :
    ∀ q, ∃ x x' y y', x < x' ∧ x' < y ∧ y < y' ∧ y' < x + n ∧ x + y = a + b + q * n ∧ x' + y' = a' + b' + q * n ∧ c x y = c a b ∧ c x' y' = c a' b'
  | 0 => ⟨a, a', b, b', h1, h2, h3, h4, by omega, by omega, rfl, rfl⟩
  | q + 1 => by
    obtain ⟨x, x', y, y', a1, a2, a3, a4, a5, a6, a7, a8⟩ := C.turn h1 h2 h3 h4 q
    exact ⟨y, y', x + n, x' + n, a3, a4, by omega, by omega, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, (C.flip _ _).trans a7, (C.flip _ _).trans a8⟩
/-- some full turns, for one diagonal -/
theorem Circle.turn_one (C : Circle c n) {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : ∀ q, ∃ x y, x + 2 ≤ y ∧ y + 2 ≤ x + n ∧ x + y = a + b + q * n ∧ c x y = c a b
  | 0 => ⟨a, b, h1, h2, by omega, rfl⟩
  | q + 1 => by
    obtain ⟨x, y, a1, a2, a3, a4⟩ := C.turn_one h1 h2 q
    exact ⟨y, x + n, a2, by omega, by rw [Nat.succ_mul]; omega, (C.flip _ _).trans a4⟩
/-- the number of full turns to a given place -/
theorem exists_turns {t q T s : Nat} (h0 : 0 < n) (h1 : T + t = n * q) (h2 : s ≤ T) : ∃ Q, s + Q * n = T + (s + t) % n := by
  have h3 := Nat.div_add_mod (s + t) n
  have h4 : (s + t) / n ≤ q := Nat.le_of_mul_le_mul_left (show n * ((s + t) / n) ≤ n * q by omega) h0
  refine ⟨q - (s + t) / n, ?_⟩
  have h5 : (q - (s + t) / n) * n = n * q - n * ((s + t) / n) := by rw [Nat.mul_comm, Nat.mul_sub]
  have h6 := Nat.mul_le_mul_left n h4
  rw [h5]; omega
/-- The difference of two classes is determined by the difference modulo `n`. -/
theorem class_diff {s s' t u v : Nat} (h1 : s ≤ s') (h2 : s' < s + n) (h3 : (s + t) % n = u) (h4 : (s' + t) % n = v % n) (h5 : u ≤ v) (h6 : v < u + n) : s' + u = s + v := by
  have e1 : (s' - s + (s + t)) % n = (v - u + (s + t)) % n := by
    rw [show s' - s + (s + t) = s' + t by omega, h4, Nat.add_mod (v - u) (s + t), h3]
    have h7 : (v - u) % n = v - u := Nat.mod_eq_of_lt (by omega)
    rw [h7, show v - u + u = v by omega]
  have e2 := cancel_mod e1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
  omega
end

/-- a sorted drawing with the condition of `Width`: the three classes and the three pages -/
theorem BookDrawing.three_shape {n m : Nat} (h0 : 0 < n) (hm : 2 ≤ m) (h1 : 3 * m + 1 ≤ n) (h2 : n ≤ 3 * m + 3) (D : BookDrawing n 3) {P : Nat → Nat → Nat} (S : Sorted (D.col h0) P n 3) (W : Width P n m) :
    ∃ (t : Nat) (c : Nat → Nat) (p : Fin 3 → Fin 3), c 0 = 0 ∧ c 3 = n ∧ (∀ l, l < 3 → c l + m ≤ c (l + 1) ∧ c (l + 1) ≤ c l + m + 1) ∧ (∀ l l', p l = p l' → l = l') ∧
      (∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → c l.val < (i.val + j.val + t) % n → (i.val + j.val + t) % n < c (l.val + 1) → D.page i j = p l) ∧
      (∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (i.val + j.val + t) % n = c l.val → D.page i j = p l ∨ D.page i j = p (l + 2)) ∧
      ∀ (l : Fin 3) (i i' j j' : Fin n), i < i' → i' < j → j < j' →
        (((i.val + j.val + t) % n = c l.val ∧ (i'.val + j'.val + t) % n = c (l.val + 1) % n) ∨ ((i.val + j.val + t) % n = c (l.val + 1) % n ∧ (i'.val + j'.val + t) % n = c l.val)) →
        (c (l.val + 1) = c l.val + m + 1 → D.page i j ≠ p l ∨ D.page i' j' ≠ p l) ∧ (c (l.val + 1) = c l.val + m → D.page i j = p l ∨ D.page i' j' = p l) := by
  obtain ⟨i₀, T, F, big, step, full⟩ := S.exists_cuts W hm h1 h2
  have C := D.circle h0
  -- a diagonal in the class behind `T (l + 1)`
  have key : ∀ l : Nat, ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ P a b % 3 = (i₀ + 1 + l) % 3 := by
    intro l
    have s1 := step (l + 1)
    have s2 := big (l + 1)
    have d1 : (T (l + 1) - 1) / 2 + 2 ≤ T (l + 1) + 1 - (T (l + 1) - 1) / 2 := by omega
    have d2 : T (l + 1) + 1 - (T (l + 1) - 1) / 2 + 2 ≤ (T (l + 1) - 1) / 2 + n := by omega
    have d3 := (F (l + 1)).after S W hm h1 h2 d1 d2 (by omega)
    have d4 := (F (l + 2)).before d1 d2 (by have : T (l + 1 + 1) = T (l + 2) := rfl; omega)
    exact ⟨_, _, d1, d2, by congr 1; omega⟩
  -- the pages
  have ex : ∀ l, ∃ q : Fin 3, ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → (D.col h0 a b = q.val ↔ P a b % 3 = (i₀ + 1 + l) % 3) := by
    intro l
    obtain ⟨x, y, x1, x2, x3⟩ := key l
    exact ⟨⟨_, D.col_lt h0 x y⟩, fun a b a1 a2 => by rw [← x3]; exact S.same a b x y a1 a2 x1 x2⟩
  obtain ⟨p', hp'⟩ := Classical.axiomOfChoice ex
  have r1 := Nat.div_add_mod (T 1) n
  have r2 := Nat.mod_lt (T 1) h0
  have ht : T 1 + (n - T 1 % n) = n * (T 1 / n + 1) := by rw [Nat.mul_add]; omega
  have f0 := full 1
  have s0 := step 1
  have s1 := step 2
  have s2 := step 3
  have g0 := big 1
  have e3 : T (1 + 3) = T 4 := rfl
  have e4 : T (1 + 1) = T 2 := rfl
  have e5 : T (2 + 1) = T 3 := rfl
  have e6 : T (3 + 1) = T 4 := rfl
  -- one diagonal
  have one : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T 1 + (i.val + j.val + (n - T 1 % n)) % n ∧ D.col h0 a b = (D.page i j).val := by
    intro i j a1 a2
    obtain ⟨Q, hQ⟩ := exists_turns h0 ht (s := i.val + j.val) (by omega)
    obtain ⟨x, y, x1, x2, x3, x4⟩ := C.turn_one a1 a2 Q
    exact ⟨x, y, x1, x2, by rw [x3, hQ], x4.trans (D.col_val h0 i j)⟩
  -- the numbers in a divided class
  have cut : ∀ (l a b : Nat), a + 2 ≤ b → b + 2 ≤ a + n → a + b = T (l + 1) → i₀ + l ≤ P a b ∧ P a b ≤ i₀ + l + 1 := by
    intro l a b a1 a2 a3
    have b1 := step l
    have b2 := step (l + 1)
    have b3 := (F l).after S W hm h1 h2 a1 a2 (by omega)
    have b4 := (F (l + 2)).before a1 a2 (by have : T (l + 1 + 1) = T (l + 2) := rfl; omega)
    omega
  have two : ∀ l : Fin 3, ((l + 2 : Fin 3)).val = (l.val + 2) % 3 := fun l => Fin.val_add l 2
  have le : ∀ l, T 1 ≤ T (l + 1) := by
    intro l
    induction l with
    | zero => exact Nat.le_refl _
    | succ l ih => have := step (l + 1); omega
  refine ⟨n - T 1 % n, fun l => T (l + 1) - T 1, fun l => p' l.val, by show T 1 - T 1 = 0; omega, by show T 4 - T 1 = n; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    have b1 := step (l + 1)
    have b2 := le l
    show T (l + 1) - T 1 + m ≤ T (l + 1 + 1) - T 1 ∧ T (l + 1 + 1) - T 1 ≤ T (l + 1) - T 1 + m + 1
    omega
  · -- different pages
    intro l l' h3
    have h3 : p' l.val = p' l'.val := h3
    obtain ⟨a, b, a1, a2, a3⟩ := key l.val
    obtain ⟨x, y, x1, x2, x3⟩ := key l'.val
    have b1 := (hp' l.val a b a1 a2).2 a3
    have b2 := (hp' l'.val x y x1 x2).2 x3
    rw [← h3, ← b1] at b2
    have b3 := (S.same x y a b x1 x2 a1 a2).1 b2
    exact Fin.ext (by have := l.isLt; have := l'.isLt; omega)
  · -- whole classes
    intro l i j a1 a2 a3 a4
    have a3 : T (l.val + 1) - T 1 < (i.val + j.val + (n - T 1 % n)) % n := a3
    have a4 : (i.val + j.val + (n - T 1 % n)) % n < T (l.val + 1 + 1) - T 1 := a4
    obtain ⟨a, b, b1, b2, b3, b4⟩ := one i j a1 a2
    have b5 := (F (l.val + 1)).after S W hm h1 h2 b1 b2 (by omega)
    have b6 := (F (l.val + 1 + 1)).before b1 b2 (by omega)
    exact Fin.ext (b4.symm.trans ((hp' l.val a b b1 b2).2 (by congr 1; omega)))
  · -- divided classes
    intro l i j a1 a2 a3
    have a3 : (i.val + j.val + (n - T 1 % n)) % n = T (l.val + 1) - T 1 := a3
    obtain ⟨a, b, b1, b2, b3, b4⟩ := one i j a1 a2
    have b5 := le l.val
    have b6 := cut l.val a b b1 b2 (by omega)
    rcases (by omega : P a b = i₀ + 1 + l.val ∨ P a b = i₀ + l.val) with b7 | b7
    · exact Or.inl (Fin.ext (b4.symm.trans ((hp' l.val a b b1 b2).2 (by rw [b7]))))
    · refine Or.inr (Fin.ext (b4.symm.trans ((hp' (l + 2 : Fin 3).val a b b1 b2).2 ?_)))
      rw [two, b7]; omega
  · -- crossing diagonals of two divided classes
    intro l i i' j j' a1 a2 a3 a4
    have a1 : i.val < i'.val := a1
    have a2 : i'.val < j.val := a2
    have a3 : j.val < j'.val := a3
    have a4 : ((i.val + j.val + (n - T 1 % n)) % n = T (l.val + 1) - T 1 ∧ (i'.val + j'.val + (n - T 1 % n)) % n = (T (l.val + 1 + 1) - T 1) % n) ∨
      ((i.val + j.val + (n - T 1 % n)) % n = (T (l.val + 1 + 1) - T 1) % n ∧ (i'.val + j'.val + (n - T 1 % n)) % n = T (l.val + 1) - T 1) := a4
    have b5 := le l.val
    have b6 := step (l.val + 1)
    have pair : ∀ a a' b b', a < a' → a' < b → b < b' → b' < a + n → a + b ≤ 2 * n → (a + b + (n - T 1 % n)) % n = T (l.val + 1) - T 1 → (a' + b' + (n - T 1 % n)) % n = (T (l.val + 1 + 1) - T 1) % n →
        (T (l.val + 1 + 1) = T (l.val + 1) + m + 1 → D.col h0 a b ≠ (p' l.val).val ∨ D.col h0 a' b' ≠ (p' l.val).val) ∧ (T (l.val + 1 + 1) = T (l.val + 1) + m → D.col h0 a b = (p' l.val).val ∨ D.col h0 a' b' = (p' l.val).val) := by
      intro a a' b b' c1 c2 c3 c4 c5 c6 c7
      obtain ⟨Q, hQ⟩ := exists_turns h0 ht (s := a + b) (by omega)
      have d := class_diff (n := n) (s := a + b) (s' := a' + b') (t := n - T 1 % n) (by omega) (by omega) c6 c7 (by omega) (by omega)
      obtain ⟨x, x', y, y', x1, x2, x3, x4, x5, x6, x7, x8⟩ := C.turn c1 c2 c3 c4 Q
      have e1 := cut l.val x y (by omega) (by omega) (by omega)
      have e2 := cut (l.val + 1) x' y' (by omega) (by omega) (by omega)
      have w := W x x' y y' x1 x2 x3 x4
      rw [← x7, ← x8]
      constructor
      · intro h3
        have w1 := w.2 (by omega)
        rcases (by omega : P x y = i₀ + l.val ∨ P x' y' = i₀ + l.val + 2) with h4 | h4
        · exact Or.inl fun h5 => by
            have h6 := (hp' l.val x y (by omega) (by omega)).1 h5
            omega
        · exact Or.inr fun h5 => by
            have h6 := (hp' l.val x' y' (by omega) (by omega)).1 h5
            omega
      · intro h3
        have w1 := w.1 (by omega)
        rcases (by omega : P x y = i₀ + 1 + l.val ∨ P x' y' = i₀ + 1 + l.val) with h4 | h4
        · exact Or.inl ((hp' l.val x y (by omega) (by omega)).2 (by rw [h4]))
        · exact Or.inr ((hp' l.val x' y' (by omega) (by omega)).2 (by rw [h4]))
    have fin : ∀ u v : Fin n, D.page u v = p' l.val ↔ D.col h0 u.val v.val = (p' l.val).val := fun u v => by
      rw [D.col_val]; exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
    show (T (l.val + 1 + 1) - T 1 = T (l.val + 1) - T 1 + m + 1 → ¬ (D.page i j = p' l.val) ∨ ¬ (D.page i' j' = p' l.val)) ∧ (T (l.val + 1 + 1) - T 1 = T (l.val + 1) - T 1 + m → D.page i j = p' l.val ∨ D.page i' j' = p' l.val)
    rw [fin i j, fin i' j']
    have q1 := i.isLt
    have q2 := j'.isLt
    rcases a4 with ⟨a4, a5⟩ | ⟨a4, a5⟩
    · have h3 := pair i.val i'.val j.val j'.val a1 a2 a3 (by omega) (by omega) a4 a5
      exact ⟨fun h => h3.1 (by omega), fun h => h3.2 (by omega)⟩
    · have h3 := pair i'.val j.val j'.val (i.val + n) a2 a3 (by omega) (by omega) (by omega) a5
        (by rw [show j.val + (i.val + n) + (n - T 1 % n) = i.val + j.val + (n - T 1 % n) + n by omega, Nat.add_mod_right]; exact a4)
      rw [C.flip] at h3
      exact ⟨fun h => (h3.1 (by omega)).symm, fun h => (h3.2 (by omega)).symm⟩

/-- the class of a diagonal after a rotation -/
theorem shift_class {n u : Nat} (hu : u < n) (s t : Nat) : (u ≤ (s + t) % n ∧ (s + (t + (n - u))) % n = (s + t) % n - u) ∨ ((s + t) % n < u ∧ (s + (t + (n - u))) % n = (s + t) % n + n - u) := by
  have h1 := Nat.mod_lt (s + t) (show 0 < n by omega)
  have h2 : (s + (t + (n - u))) % n = ((s + t) % n + (n - u)) % n := by rw [Nat.mod_add_mod, Nat.add_assoc]
  rcases Nat.lt_or_ge ((s + t) % n) u with h3 | h3
  · exact Or.inr ⟨h3, by rw [h2, Nat.mod_eq_of_lt (by omega)]; omega⟩
  · exact Or.inl ⟨h3, by rw [h2, show (s + t) % n + (n - u) = (s + t) % n - u + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩

section
variable {n m t : Nat} {D : BookDrawing n 3} {c : Nat → Nat} {p : Fin 3 → Fin 3} (hm : 2 ≤ m) (c0 : c 0 = 0) (c3 : c 3 = n) (hc : ∀ l, l < 3 → c l + m ≤ c (l + 1) ∧ c (l + 1) ≤ c l + m + 1) (hp : ∀ l l', p l = p l' → l = l')
  (a1 : ∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → c l.val < (i.val + j.val + t) % n → (i.val + j.val + t) % n < c (l.val + 1) → D.page i j = p l)
  (a2 : ∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (i.val + j.val + t) % n = c l.val → D.page i j = p l ∨ D.page i j = p (l + 2))
include hm c0 c3 hc
omit hm in
theorem cut_facts : m ≤ c 1 ∧ c 1 ≤ m + 1 ∧ c 1 + m ≤ c 2 ∧ c 2 ≤ c 1 + m + 1 ∧ c 2 + m ≤ n ∧ n ≤ c 2 + m + 1 := by
  have h1 : c 0 + m ≤ c 1 ∧ c 1 ≤ c 0 + m + 1 := hc 0 (by omega)
  have h2 : c 1 + m ≤ c 2 ∧ c 2 ≤ c 1 + m + 1 := hc 1 (by omega)
  have h3 : c 2 + m ≤ c 3 ∧ c 3 ≤ c 2 + m + 1 := hc 2 (by omega)
  omega
include hp a1 a2
/-- The three classes and the three pages: such a drawing has the least possible number of crossings. -/
theorem three_optimal (hn : 6 < n) (hmn : m = (n - 1) / 3) (hpos : ∀ i, D.pos i = i.val)
    (a3 : ∀ (l : Fin 3) (i i' j j' : Fin n), i < i' → i' < j → j < j' →
      (((i.val + j.val + t) % n = c l.val ∧ (i'.val + j'.val + t) % n = c (l.val + 1) % n) ∨ ((i.val + j.val + t) % n = c (l.val + 1) % n ∧ (i'.val + j'.val + t) % n = c l.val)) →
      (c (l.val + 1) = c l.val + m + 1 → D.page i j ≠ p l ∨ D.page i' j' ≠ p l) ∧ (c (l.val + 1) = c l.val + m → D.page i j = p l ∨ D.page i' j' = p l)) :
    IsCrossingNumber n 3 (crossings D) := by
  have f := cut_facts c0 c3 hc
  have h0 : 0 < n := by omega
  have cs : ∀ l : Fin 3, (l.val = 0 ∧ c l.val = 0 ∧ c (l.val + 1) = c 1) ∨ (l.val = 1 ∧ c l.val = c 1 ∧ c (l.val + 1) = c 2) ∨ (l.val = 2 ∧ c l.val = c 2 ∧ c (l.val + 1) = n) := by
    intro l
    match l with
    | ⟨0, _⟩ => exact Or.inl ⟨rfl, c0, rfl⟩
    | ⟨1, _⟩ => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | ⟨2, _⟩ => exact Or.inr (Or.inr ⟨rfl, rfl, c3⟩)
  have surj : ∀ q : Fin 3, ∃ l, p l = q := by
    intro q
    have e1 : (p 0).val ≠ (p 1).val := fun h => by have := hp 0 1 (Fin.ext h); exact absurd this (by decide)
    have e2 : (p 0).val ≠ (p 2).val := fun h => by have := hp 0 2 (Fin.ext h); exact absurd this (by decide)
    have e3 : (p 1).val ≠ (p 2).val := fun h => by have := hp 1 2 (Fin.ext h); exact absurd this (by decide)
    have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt; have := q.isLt
    rcases (by omega : (p 0).val = q.val ∨ (p 1).val = q.val ∨ (p 2).val = q.val) with h | h | h
    · exact ⟨0, Fin.ext h⟩
    · exact ⟨1, Fin.ext h⟩
    · exact ⟨2, Fin.ext h⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice surj
  have two : ∀ l : Fin 3, ((l + 2 : Fin 3)).val = (l.val + 2) % 3 := fun l => Fin.val_add l 2
  refine (optimal_drawings_divided (k := 3) (by omega) (by omega) hmn D hpos (fun q => t + (n - c (g q).val)) (fun q => c ((g q).val + 1) - c (g q).val - 1) ?_ ?_ ?_).2 ?_
  · intro q
    have := cs (g q)
    show c ((g q).val + 1) - c (g q).val - 1 = m ∨ c ((g q).val + 1) - c (g q).val - 1 + 1 = m
    omega
  · intro i j q h1 h2 h3 h4
    have h3 : 1 ≤ (i.val + j.val + (t + (n - c (g q).val))) % n := h3
    have h4 : (i.val + j.val + (t + (n - c (g q).val))) % n ≤ c ((g q).val + 1) - c (g q).val - 1 := h4
    have h5 := cs (g q)
    have h6 := shift_class (n := n) (u := c (g q).val) (by omega) (i.val + j.val) t
    rw [a1 (g q) i j h1 h2 (by omega) (by omega), hg]
  · intro i j q h1 h2 h3 h4
    have h3 : c ((g q).val + 1) - c (g q).val - 1 + 1 < (i.val + j.val + (t + (n - c (g q).val))) % n := h3
    have h5 := cs (g q)
    have h6 := shift_class (n := n) (u := c (g q).val) (by omega) (i.val + j.val) t
    have h7 := Nat.mod_lt (i.val + j.val + t) h0
    have pos : ∃ l : Fin 3, c l.val = (i.val + j.val + t) % n ∨ (c l.val < (i.val + j.val + t) % n ∧ (i.val + j.val + t) % n < c (l.val + 1)) := by
      rcases (by omega : (i.val + j.val + t) % n < c 1 ∨ (c 1 ≤ (i.val + j.val + t) % n ∧ (i.val + j.val + t) % n < c 2) ∨ c 2 ≤ (i.val + j.val + t) % n) with h | h | h
      · exact ⟨0, by show c 0 = _ ∨ (c 0 < _ ∧ _ < c 1); omega⟩
      · exact ⟨1, by show c 1 = _ ∨ (c 1 < _ ∧ _ < c 2); omega⟩
      · exact ⟨2, by show c 2 = _ ∨ (c 2 < _ ∧ _ < c 3); omega⟩
    obtain ⟨l, h8⟩ := pos
    have h9 := cs l
    rw [← hg q] at h4
    rcases h8 with h8 | ⟨h8, h8'⟩
    · rcases a2 l i j h1 h2 h8.symm with h10 | h10
      · have := hp _ _ (h10.symm.trans h4)
        rw [this] at h8; omega
      · have := congrArg Fin.val (hp _ _ (h10.symm.trans h4))
        rw [two] at this; omega
    · have := hp _ _ ((a1 l i j h1 h2 h8 h8').symm.trans h4)
      rw [this] at h8 h8'; omega
  · intro q i i' j j' h1 h2 h3 h4
    have h4 : ((i.val + j.val + (t + (n - c (g q).val))) % n = 0 ∧ (i'.val + j'.val + (t + (n - c (g q).val))) % n = c ((g q).val + 1) - c (g q).val - 1 + 1) ∨
      ((i.val + j.val + (t + (n - c (g q).val))) % n = c ((g q).val + 1) - c (g q).val - 1 + 1 ∧ (i'.val + j'.val + (t + (n - c (g q).val))) % n = 0) := h4
    have h5 := cs (g q)
    have h6 := shift_class (n := n) (u := c (g q).val) (by omega) (i.val + j.val) t
    have h7 := shift_class (n := n) (u := c (g q).val) (by omega) (i'.val + j'.val) t
    have l1 := Nat.mod_lt (i.val + j.val + t) h0
    have l2 := Nat.mod_lt (i'.val + j'.val + t) h0
    have h8 : c ((g q).val + 1) % n = if c ((g q).val + 1) = n then 0 else c ((g q).val + 1) := by
      split
      · next h => rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have h9 := a3 (g q) i i' j j' h1 h2 h3 (by split at h8 <;> omega)
    rw [hg] at h9
    exact ⟨fun h => h9.1 (by have h : c ((g q).val + 1) - c (g q).val - 1 = m := h; omega), fun h => h9.2 (by have h : c ((g q).val + 1) - c (g q).val - 1 + 1 = m := h; omega)⟩
omit hm in
/-- The three classes and the three pages: such a drawing is sorted. -/
theorem three_sorted (h0 : 0 < n) (hm : 1 ≤ m) : ∃ P : Nat → Nat → Nat,
    (∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + 3) ∧
    (∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → b ≤ b' → P a b ≤ P a' b') ∧
    ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
      (D.page i j = D.page i' j' ↔ P i.val j.val % 3 = P i'.val j'.val % 3) := by
  have f := cut_facts c0 c3 hc
  have C := D.circle h0
  -- `1` if the diagonal lies behind the boundary `l`
  let e : Fin 3 → Nat → Nat → Nat := fun l a b => if c l.val < (a + b + t) % n ∨ ((a + b + t) % n = c l.val ∧ D.col h0 a b = (p l).val) then 1 else 0
  have e_le : ∀ l a b, e l a b ≤ 1 := fun l a b => by show (if _ then 1 else 0) ≤ 1; split <;> omega
  have e_one : ∀ l a b, c l.val < (a + b + t) % n ∨ ((a + b + t) % n = c l.val ∧ D.col h0 a b = (p l).val) → e l a b = 1 := fun l a b h => ite_eq_left h
  have e_zero : ∀ l a b, ¬ (c l.val < (a + b + t) % n ∨ ((a + b + t) % n = c l.val ∧ D.col h0 a b = (p l).val)) → e l a b = 0 := fun l a b h => ite_eq_right h
  have two : ∀ l : Fin 3, ((l + 2 : Fin 3)).val = (l.val + 2) % 3 := fun l => Fin.val_add l 2
  refine ⟨fun a b => 3 * ((a + b + t) / n) + (e 0 a b + e 1 a b + e 2 a b), ?_, ?_, ?_⟩
  · intro a b h1 h2
    have g1 : b + (a + n) + t = a + b + t + n := by omega
    have g2 : ∀ l, e l b (a + n) = e l a b := fun l => by
      show (if _ then 1 else 0) = (if _ then 1 else 0)
      rw [g1, Nat.add_mod_right, C.flip]
    show 3 * ((b + (a + n) + t) / n) + (e 0 b (a + n) + e 1 b (a + n) + e 2 b (a + n)) = 3 * ((a + b + t) / n) + (e 0 a b + e 1 a b + e 2 a b) + 3
    rw [g2, g2, g2, g1, Nat.add_div_right _ h0]; omega
  · intro a b a' b' h1 h2 h3 h4 h5 h6
    show 3 * ((a + b + t) / n) + (e 0 a b + e 1 a b + e 2 a b) ≤ 3 * ((a' + b' + t) / n) + (e 0 a' b' + e 1 a' b' + e 2 a' b')
    rcases (by omega : (a = a' ∧ b = b') ∨ a + b < a' + b') with ⟨rfl, rfl⟩ | h7
    · exact Nat.le_refl _
    have g1 := Nat.div_add_mod (a + b + t) n
    have g2 := Nat.div_add_mod (a' + b' + t) n
    have g3 : (a + b + t) / n ≤ (a' + b' + t) / n := Nat.div_le_div_right (by omega)
    rcases Nat.lt_or_ge ((a + b + t) / n) ((a' + b' + t) / n) with h8 | h8
    · have := e_le 0 a b; have := e_le 1 a b; have := e_le 2 a b
      omega
    · have h9 : (a + b + t) / n = (a' + b' + t) / n := by omega
      rw [h9] at g1 ⊢
      have mono : ∀ l, e l a b ≤ e l a' b' := by
        intro l
        by_cases h : c l.val < (a' + b' + t) % n
        · rw [e_one l a' b' (Or.inl h)]; exact e_le l a b
        · rw [e_zero l a b (by omega)]; exact Nat.zero_le _
      have := mono 0; have := mono 1; have := mono 2
      omega
  · -- the page is determined by the number modulo 3
    have key : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → ∃ l : Fin 3, D.page i j = p l ∧ (3 * ((i.val + j.val + t) / n) + (e 0 i.val j.val + e 1 i.val j.val + e 2 i.val j.val)) % 3 = (l.val + 1) % 3 := by
      intro i j h1 h2
      have x1 := Nat.mod_lt (i.val + j.val + t) h0
      have q0 : c (0 : Fin 3).val = 0 := c0
      have q1 : c (1 : Fin 3).val = c 1 := rfl
      have q2 : c (2 : Fin 3).val = c 2 := rfl
      have w : ∀ l : Fin 3, D.col h0 i.val j.val = (p l).val ↔ D.page i j = p l := fun l => by
        rw [D.col_val]; exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have big : ∀ l : Fin 3, c l.val < (i.val + j.val + t) % n → e l i.val j.val = 1 := fun l h => e_one l _ _ (Or.inl h)
      have small : ∀ l : Fin 3, (i.val + j.val + t) % n < c l.val → e l i.val j.val = 0 := fun l h => e_zero l _ _ (by omega)
      have on : ∀ l : Fin 3, (i.val + j.val + t) % n = c l.val → D.page i j = p l → e l i.val j.val = 1 := fun l h h' => e_one l _ _ (Or.inr ⟨h, (w l).2 h'⟩)
      have off : ∀ l : Fin 3, (i.val + j.val + t) % n = c l.val → D.page i j = p (l + 2) → e l i.val j.val = 0 := fun l h h' => e_zero l _ _ (by
        rintro (h3 | ⟨_, h3⟩)
        · omega
        · have h4 := congrArg Fin.val (hp _ _ (((w l).1 h3).symm.trans h'))
          rw [two] at h4; have := l.isLt; omega)
      rcases (by omega : (i.val + j.val + t) % n = 0 ∨ (0 < (i.val + j.val + t) % n ∧ (i.val + j.val + t) % n < c 1) ∨ (i.val + j.val + t) % n = c 1 ∨ (c 1 < (i.val + j.val + t) % n ∧ (i.val + j.val + t) % n < c 2) ∨
        (i.val + j.val + t) % n = c 2 ∨ c 2 < (i.val + j.val + t) % n) with h | h | h | h | h | h
      · have s1 := small 1 (by omega); have s2 := small 2 (by omega)
        rcases a2 0 i j h1 h2 (by omega) with h3 | h3
        · have s0 := on 0 (by omega) h3
          exact ⟨0, h3, by rw [s0, s1, s2]; show _ = 1; omega⟩
        · have s0 := off 0 (by omega) h3
          exact ⟨0 + 2, h3, by rw [s0, s1, s2]; show _ = 0; omega⟩
      · have s0 := big 0 (by omega); have s1 := small 1 (by omega); have s2 := small 2 (by omega)
        exact ⟨0, a1 0 i j h1 h2 (by omega) h.2, by rw [s0, s1, s2]; show _ = 1; omega⟩
      · have s0 := big 0 (by omega); have s2 := small 2 (by omega)
        rcases a2 1 i j h1 h2 (by omega) with h3 | h3
        · have s1 := on 1 (by omega) h3
          exact ⟨1, h3, by rw [s0, s1, s2]; show _ = 2; omega⟩
        · have s1 := off 1 (by omega) h3
          exact ⟨1 + 2, h3, by rw [s0, s1, s2]; show _ = 1; omega⟩
      · have s0 := big 0 (by omega); have s1 := big 1 (by omega); have s2 := small 2 (by omega)
        exact ⟨1, a1 1 i j h1 h2 h.1 h.2, by rw [s0, s1, s2]; show _ = 2; omega⟩
      · have s0 := big 0 (by omega); have s1 := big 1 (by omega)
        rcases a2 2 i j h1 h2 (by omega) with h3 | h3
        · have s2 := on 2 (by omega) h3
          exact ⟨2, h3, by rw [s0, s1, s2]; show _ = 0; omega⟩
        · have s2 := off 2 (by omega) h3
          exact ⟨2 + 2, h3, by rw [s0, s1, s2]; show _ = 2; omega⟩
      · have s0 := big 0 (by omega); have s1 := big 1 (by omega); have s2 := big 2 (by omega)
        exact ⟨2, a1 2 i j h1 h2 (by omega) (by show _ < c 3; omega), by rw [s0, s1, s2]; show _ = 0; omega⟩
    intro i j i' j' h1 h2 h3 h4
    obtain ⟨l, l1, l2⟩ := key i j h1 h2
    obtain ⟨l', l1', l2'⟩ := key i' j' h3 h4
    show D.page i j = D.page i' j' ↔ (3 * ((i.val + j.val + t) / n) + (e 0 i.val j.val + e 1 i.val j.val + e 2 i.val j.val)) % 3 = (3 * ((i'.val + j'.val + t) / n) + (e 0 i'.val j'.val + e 1 i'.val j'.val + e 2 i'.val j'.val)) % 3
    rw [l1, l1', l2, l2']
    have := l.isLt; have := l'.isLt
    constructor
    · intro h; rw [hp _ _ h]
    · intro h; rw [Fin.ext (show l.val = l'.val by omega)]
end

/-- Three pages: the sorted drawings of `K_n` with the least possible number of crossings, for `n > 6`. Let `m = ⌊(n - 1) / 3⌋`, and let the numbering `P` of a sorted drawing be as in `sorted_drawings`.
A drawing is sorted and has the least possible number of crossings if and only if it has the following shape for some rotation `t`, where `(i + j + t) mod n` is the number of the class of parallel edges that contains the diagonal between `i` and `j`.
There are three classes with the numbers `0 = c 0 < c 1 < c 2 < n = c 3` such that each of the three intervals between them consists of `m - 1` or `m` classes, and there are three different pages `p 0`, `p 1`, `p 2`, where `p (l + 2)` is the page before `p l`.
* The classes between `c l` and `c (l + 1)` lie on the page `p l`.
* Every diagonal of the class `c l` lies on one of the two pages `p l` and `p (l + 2)`.
* If there are `m` classes between `c l` and `c (l + 1)`, then of two crossing diagonals of the classes `c l` and `c (l + 1)` at most one lies on `p l`. If there are `m - 1` classes, then at least one of them lies on `p l`. Here the class `c 3 = n` is the class `0`. -/
theorem sorted_drawings_three {n m : Nat} (hn : 6 < n) (hm : m = (n - 1) / 3) (D : BookDrawing n 3) (hpos : ∀ i, D.pos i = i.val) :
    (IsCrossingNumber n 3 (crossings D) ∧ ∃ P : Nat → Nat → Nat,
      (∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + 3) ∧
      (∀ a b a' b', a + 2 ≤ b → b + 2 ≤ a + n → a' + 2 ≤ b' → b' + 2 ≤ a' + n → a ≤ a' → b ≤ b' → P a b ≤ P a' b') ∧
      ∀ i j i' j' : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → i'.val + 2 ≤ j'.val → j'.val + 2 ≤ i'.val + n →
        (D.page i j = D.page i' j' ↔ P i.val j.val % 3 = P i'.val j'.val % 3)) ↔
    ∃ (t : Nat) (c : Nat → Nat) (p : Fin 3 → Fin 3), c 0 = 0 ∧ c 3 = n ∧ (∀ l, l < 3 → c l + m ≤ c (l + 1) ∧ c (l + 1) ≤ c l + m + 1) ∧ (∀ l l', p l = p l' → l = l') ∧
      (∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → c l.val < (i.val + j.val + t) % n → (i.val + j.val + t) % n < c (l.val + 1) → D.page i j = p l) ∧
      (∀ (l : Fin 3) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (i.val + j.val + t) % n = c l.val → D.page i j = p l ∨ D.page i j = p (l + 2)) ∧
      ∀ (l : Fin 3) (i i' j j' : Fin n), i < i' → i' < j → j < j' →
        (((i.val + j.val + t) % n = c l.val ∧ (i'.val + j'.val + t) % n = c (l.val + 1) % n) ∨ ((i.val + j.val + t) % n = c (l.val + 1) % n ∧ (i'.val + j'.val + t) % n = c l.val)) →
        (c (l.val + 1) = c l.val + m + 1 → D.page i j ≠ p l ∨ D.page i' j' ≠ p l) ∧ (c (l.val + 1) = c l.val + m → D.page i j = p l ∨ D.page i' j' = p l) := by
  have h0 : 0 < n := by omega
  constructor
  · rintro ⟨h4, P, h1, h2, h3⟩
    have S := D.sorted h0 h1 (fun a b _ _ => h2 a b a (b + 1) (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _) (by omega))
      (fun a b _ _ => h2 a b (a + 1) b (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)) h3
    have W := (sorted_drawings (by omega) (by omega) D hpos P h1 h2 h3).1 h4
    rw [← hm] at W
    exact D.three_shape h0 (by omega) (by omega) (by omega) S W
  · rintro ⟨t, c, p, c0, c3, hc, hp, a1, a2, a3⟩
    exact ⟨three_optimal (by omega) c0 c3 hc hp a1 a2 hn hm hpos a3, three_sorted c0 c3 hc hp a1 a2 h0 (by omega)⟩
end KPageCrossing
