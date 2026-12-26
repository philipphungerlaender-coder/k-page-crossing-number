import KPageCrossing.Gap
/-! Colourings of the diagonals of a circle in which the colour of a diagonal is always the colour of one of two neighbouring diagonals. The diagonals are pairs `a, b` with `a + e ≤ b` and `b + e ≤ a + n`,
where `b, a + n` is the same diagonal as `a, b`. We count the changes of the colour from the diagonal `0, e` to `a, b`. -/
namespace KPageCrossing

theorem le_induction {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m)) (succ : ∀ n (h : m ≤ n), P n h → P (n + 1) (Nat.le_succ_of_le h)) : ∀ n h, P n h := by
  intro n h
  induction h with
  | refl => exact base
  | step h ih => exact succ _ h ih

/-- the vertices are the natural numbers modulo `n` -/
structure Circle (c : Nat → Nat → Nat) (n : Nat) : Prop where
  symm : ∀ a b, c a b = c b a
  per : ∀ a b, c (a + n) b = c a b
theorem Circle.per' {c : Nat → Nat → Nat} {n : Nat} (C : Circle c n) (a b : Nat) : c a (b + n) = c a b := by rw [C.symm, C.per, C.symm]
theorem Circle.flip {c : Nat → Nat → Nat} {n : Nat} (C : Circle c n) (a b : Nat) : c b (a + n) = c a b := by rw [C.per', C.symm]

/-- the colour of a diagonal is the colour of one of the two next longer diagonals -/
structure Local (c : Nat → Nat → Nat) (n e : Nat) : Prop where
  C : Circle c n
  size : 2 * e + 1 ≤ n
  up : ∀ a b, a + 1 + e ≤ b → b + e ≤ a + n → c (a + 1) b = c a b ∨ c (a + 1) b = c (a + 1) (b + 1)

/-- `1` if two colours are different -/
def chg (x y : Nat) : Nat := if x = y then 0 else 1
theorem chg_self (x : Nat) : chg x x = 0 := ite_eq_left rfl
theorem chg_eq {x y : Nat} (h : x = y) : chg x y = 0 := ite_eq_left h
theorem chg_le (x y : Nat) : chg x y ≤ 1 := by unfold chg; split <;> omega
theorem of_chg {x y : Nat} (h : chg x y = 0) : x = y := by
  unfold chg at h
  split at h
  · assumption
  · omega
theorem chg_mid {x y z : Nat} (h : y = x ∨ y = z) : chg x z = chg x y + chg y z := by
  rcases h with h | h
  · rw [h, chg_self, Nat.zero_add]
  · rw [h, chg_self, Nat.add_zero]

/-- the number of changes of the colour -/
def lift (c : Nat → Nat → Nat) (e a b : Nat) : Nat := sumN a (fun i => chg (c i (i + e)) (c (i + 1) (i + 1 + e))) + sumN (b - a - e) fun t => chg (c a (a + e + t)) (c a (a + e + t + 1))

namespace Local
variable {c : Nat → Nat → Nat} {n e : Nat} (Q : Local c n e)
include Q
/-- the colour of a diagonal is the colour of one of the two next shorter diagonals -/
theorem down {a b : Nat} (h1 : a + e ≤ b) (h2 : b + 1 + e ≤ a + n) : c a (b + 1) = c a b ∨ c a (b + 1) = c (a + 1) (b + 1) := by
  have h := Q.up b (a + n) (by omega) (by omega)
  rw [Q.C.flip, Q.C.flip, show a + n + 1 = a + 1 + n by omega, Q.C.flip] at h
  exact h
omit Q in
theorem lift_right {a b : Nat} (h : a + e ≤ b) : lift c e a (b + 1) = lift c e a b + chg (c a b) (c a (b + 1)) := by
  unfold lift
  rw [show b + 1 - a - e = (b - a - e) + 1 by omega]
  simp only [sumN]
  rw [show a + e + (b - a - e) = b by omega, Nat.add_assoc]
omit Q in
theorem lift_base (a : Nat) : lift c e (a + 1) (a + 1 + e) = lift c e a (a + e) + chg (c a (a + e)) (c (a + 1) (a + 1 + e)) := by
  unfold lift
  rw [show a + 1 + e - (a + 1) - e = 0 by omega, show a + e - a - e = 0 by omega]
  simp only [sumN]; omega
theorem lift_up {a : Nat} : ∀ {b : Nat}, a + 1 + e ≤ b → b + e ≤ a + n → lift c e (a + 1) b = lift c e a b + chg (c a b) (c (a + 1) b) := by
  intro b h1
  induction b, h1 using le_induction with
  | base =>
    intro h2
    have h3 := lift_right (c := c) (e := e) (a := a) (b := a + e) (Nat.le_refl _)
    have h4 := lift_base (c := c) (e := e) a
    have h5 := chg_mid (Q.down (a := a) (b := a + e) (Nat.le_refl _) (by omega))
    rw [show a + e + 1 = a + 1 + e by omega] at h3 h5
    omega
  | succ b h1 ih =>
    intro h2
    have h3 := ih (by omega)
    have h4 := lift_right (c := c) (e := e) (a := a) (b := b) (by omega)
    have h5 := lift_right (c := c) (e := e) (a := a + 1) (b := b) (by omega)
    have h6 := chg_mid (Q.up a b h1 (by omega))
    have h7 := chg_mid (Q.down (a := a) (b := b) (by omega) (by omega))
    omega
/-- one step to the right on a level -/
theorem lift_level {a b : Nat} (h1 : a + e ≤ b) (h2 : b + e ≤ a + n) : lift c e (a + 1) (b + 1) = lift c e a b + chg (c a b) (c (a + 1) (b + 1)) := by
  rcases Nat.lt_or_ge (b + e) (a + n) with h3 | h3
  · have h4 := lift_right (c := c) (e := e) (a := a) (b := b) h1
    have h5 := Q.lift_up (a := a) (b := b + 1) (by omega) (by omega)
    have h6 := chg_mid (Q.down (a := a) (b := b) h1 (by omega))
    omega
  · have := Q.size
    have h4 := lift_right (c := c) (e := e) (a := a + 1) (b := b) (by omega)
    have h5 := Q.lift_up (a := a) (b := b) (by omega) h2
    have h6 := chg_mid (Q.up a b (by omega) h2)
    omega
/-- the same diagonal, written with the other vertex first -/
theorem lift_flip {a : Nat} : ∀ {b : Nat}, a + e ≤ b → b + e ≤ a + n → lift c e b (a + n) = lift c e a b + lift c e e n := by
  have hs := Q.size
  have base : ∀ a, lift c e (a + e) (a + n) = lift c e a (a + e) + lift c e e n := by
    intro a
    induction a with
    | zero =>
      have : lift c e 0 (0 + e) = 0 := by unfold lift; rw [show 0 + e - 0 - e = 0 by omega]; rfl
      rw [this, Nat.zero_add, Nat.zero_add, Nat.zero_add]
    | succ a ih =>
      have h1 := Q.lift_up (a := a + e) (b := a + n) (by omega) (by omega)
      have h2 := lift_right (c := c) (e := e) (a := a + e + 1) (b := a + n) (by omega)
      have h3 := lift_base (c := c) (e := e) a
      have h4 := chg_mid (Q.down (a := a) (b := a + e) (Nat.le_refl _) (by omega))
      rw [Q.C.flip, Q.C.flip] at h1
      rw [Q.C.flip, show a + n + 1 = a + 1 + n by omega, Q.C.flip] at h2
      rw [show a + 1 + e = a + e + 1 by omega] at h3 ⊢
      omega
  intro b h1
  induction b, h1 using le_induction with
  | base => intro _; exact base a
  | succ b h1 ih =>
    intro h2
    have h3 := ih (by omega)
    have h4 := Q.lift_up (a := b) (b := a + n) (by omega) (by omega)
    have h5 := lift_right (c := c) (e := e) (a := a) (b := b) h1
    rw [Q.C.flip, Q.C.flip] at h4
    omega
theorem lift_period {a b : Nat} (h1 : a + e ≤ b) (h2 : b + e ≤ a + n) : lift c e (a + n) (b + n) = lift c e a b + 2 * lift c e e n := by
  have h3 := Q.lift_flip h1 h2
  have h4 := Q.lift_flip (a := b) (b := a + n) h2 (by omega)
  omega
omit Q in
theorem mono_right {a b b' : Nat} (h1 : a + e ≤ b) (h2 : b ≤ b') : lift c e a b ≤ lift c e a b' := by
  induction b', h2 using le_induction with
  | base => exact Nat.le_refl _
  | succ b' h2 ih => have := lift_right (c := c) (e := e) (a := a) (b := b') (by omega); omega
theorem mono_up {a a' b : Nat} (h1 : a ≤ a') (h2 : a' + e ≤ b) (h3 : b + e ≤ a + n) : lift c e a b ≤ lift c e a' b := by
  induction a', h1 using le_induction with
  | base => exact Nat.le_refl _
  | succ a' h1 ih =>
    have h4 := ih (by omega)
    have h5 := Q.lift_up (a := a') (b := b) h2 (by omega)
    omega
omit Q in
theorem mono_base {a a' : Nat} (h1 : a ≤ a') : lift c e a (a + e) ≤ lift c e a' (a' + e) := by
  induction a', h1 using le_induction with
  | base => exact Nat.le_refl _
  | succ a' h1 ih => have := lift_base (c := c) (e := e) a'; omega
/-- a diagonal of the shortest kind with the same number and the same colour -/
theorem to_base : ∀ (l a b : Nat), b = a + e + l → b + e ≤ a + n → ∃ a', lift c e a' (a' + e) = lift c e a b ∧ c a' (a' + e) = c a b
  | 0, a, b, h1, _ => by subst h1; exact ⟨a, rfl, rfl⟩
  | l + 1, a, b, h1, h2 => by
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
    rcases Q.down (a := a) (b := d) (by omega) (by omega) with h3 | h3
    · obtain ⟨a', h4, h5⟩ := to_base l a d (by omega) (by omega)
      have h6 := lift_right (c := c) (e := e) (a := a) (b := d) (by omega)
      rw [chg_eq h3.symm] at h6
      exact ⟨a', by omega, h5.trans h3.symm⟩
    · obtain ⟨a', h4, h5⟩ := to_base l (a + 1) (d + 1) (by omega) (by omega)
      have h6 := Q.lift_up (a := a) (b := d + 1) (by omega) (by omega)
      rw [chg_eq h3] at h6
      exact ⟨a', by omega, h5.trans h3.symm⟩
/-- diagonals with the same number have the same colour -/
theorem same_color {a b a' b' : Nat} (h1 : a + e ≤ b) (h2 : b + e ≤ a + n) (h1' : a' + e ≤ b') (h2' : b' + e ≤ a' + n) (h : lift c e a b = lift c e a' b') : c a b = c a' b' := by
  have base : ∀ (l x : Nat), lift c e x (x + e) = lift c e (x + l) (x + l + e) → c x (x + e) = c (x + l) (x + l + e) := by
    intro l
    induction l with
    | zero => intro x _; rfl
    | succ l ih =>
      intro x h3
      have h4 := lift_base (c := c) (e := e) (x + l)
      have h5 := mono_base (c := c) (e := e) (a := x) (a' := x + l) (by omega)
      rw [show x + (l + 1) = x + l + 1 by omega] at h3 ⊢
      exact (ih x (by omega)).trans (of_chg (by omega))
  obtain ⟨x, h3, h4⟩ := Q.to_base (b - a - e) a b (by omega) h2
  obtain ⟨y, h5, h6⟩ := Q.to_base (b' - a' - e) a' b' (by omega) h2'
  rw [← h4, ← h6]
  rcases Nat.le_total x y with h7 | h7
  · have := base (y - x) x (by rw [show x + (y - x) = y by omega]; omega)
    rw [show x + (y - x) = y by omega] at this
    exact this
  · have := base (x - y) y (by rw [show y + (x - y) = x by omega]; omega)
    rw [show y + (x - y) = x by omega] at this
    exact this.symm
/-- all large numbers appear on every level -/
theorem exists_level (h0 : 0 < lift c e e n) {l i : Nat} (h1 : e ≤ l) (h2 : l + e ≤ n) (h3 : lift c e 0 l ≤ i) : ∃ a, lift c e a (a + l) = i := by
  -- the numbers on a level increase in steps of at most one, and they are not bounded
  have h4 : ∀ q, q ≤ lift c e (0 + q * n) (l + q * n) := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      have h5 := Q.lift_period (a := 0 + q * n) (b := l + q * n) (by omega) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]; omega
  have h5 : ∀ d, i ≤ lift c e d (d + l) → ∃ a, lift c e a (a + l) = i := by
    intro d
    induction d with
    | zero => intro h6; exact ⟨0, by rw [Nat.zero_add] at h6 ⊢; omega⟩
    | succ d ih =>
      intro h6
      have h7 := Q.lift_level (a := d) (b := d + l) (by omega) (by omega)
      have h8 := chg_le (c d (d + l)) (c (d + 1) (d + l + 1))
      rcases Nat.lt_or_ge (lift c e d (d + l)) i with h9 | h9
      · exact ⟨d + 1, by rw [show d + 1 + l = d + l + 1 by omega] at h6 ⊢; omega⟩
      · exact ih h9
  exact h5 (0 + i * n) (by have := h4 i; rw [show 0 + i * n + l = l + i * n by omega]; exact this)
omit Q in
/-- all numbers between two numbers in a row appear in this row -/
theorem exists_right {a b i : Nat} (h1 : a + e ≤ b) : ∀ {b' : Nat}, b ≤ b' → lift c e a b ≤ i → i ≤ lift c e a b' → ∃ d, b ≤ d ∧ d ≤ b' ∧ lift c e a d = i := by
  intro b' h2
  induction b', h2 using le_induction with
  | base => intro h3 h4; exact ⟨b, Nat.le_refl _, Nat.le_refl _, by omega⟩
  | succ b' h2 ih =>
    intro h3 h4
    rcases Nat.lt_or_ge (lift c e a b') i with h5 | h5
    · have h6 := lift_right (c := c) (e := e) (a := a) (b := b') (by omega)
      have h7 := chg_le (c a b') (c a (b' + 1))
      exact ⟨b' + 1, by omega, Nat.le_refl _, by omega⟩
    · obtain ⟨d, h6, h7, h8⟩ := ih h3 h5
      exact ⟨d, h6, by omega, h8⟩
omit Q in
/-- the first diagonal in a row with a given number -/
theorem first_right {a b i : Nat} (h1 : a + e ≤ b) : ∀ {b' : Nat}, b ≤ b' → lift c e a b ≤ i → i ≤ lift c e a b' → ∃ d, b ≤ d ∧ d ≤ b' ∧ lift c e a d = i ∧ ∀ s, b ≤ s → s < d → lift c e a s < i := by
  intro b' h2
  induction b', h2 using le_induction with
  | base => intro h3 h4; exact ⟨b, Nat.le_refl _, Nat.le_refl _, by omega, fun s h5 h6 => by omega⟩
  | succ b' h2 ih =>
    intro h3 h4
    rcases Nat.lt_or_ge (lift c e a b') i with h5 | h5
    · have h6 := lift_right (c := c) (e := e) (a := a) (b := b') (by omega)
      have h7 := chg_le (c a b') (c a (b' + 1))
      exact ⟨b' + 1, by omega, Nat.le_refl _, by omega, fun s h8 h9 => by have := mono_right (c := c) (e := e) (a := a) (b := s) (b' := b') (by omega) (by omega); omega⟩
    · obtain ⟨d, h6, h7, h8, h9⟩ := ih h3 h5
      exact ⟨d, h6, by omega, h8, h9⟩
omit Q in
/-- a constant row -/
theorem const_right {a b b' : Nat} (h1 : a + e ≤ b) (h2 : b ≤ b') (h3 : ∀ d, b ≤ d → d ≤ b' → c a d = c a b) : lift c e a b' = lift c e a b := by
  induction b', h2 using le_induction with
  | base => rfl
  | succ b' h2 ih =>
    have h4 := lift_right (c := c) (e := e) (a := a) (b := b') (by omega)
    rw [chg_eq ((h3 b' h2 (by omega)).trans (h3 (b' + 1) (by omega) (Nat.le_refl _)).symm)] at h4
    exact h4.trans (ih fun d h5 h6 => h3 d h5 (by omega))
end Local
end KPageCrossing
