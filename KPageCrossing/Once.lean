import KPageCrossing.Lift
/-! In a drawing with equality on all pages, the long diagonals are sorted: at every vertex the pages follow each other in the same cyclic order. -/
namespace KPageCrossing

theorem upper (a b c d : Nat) : ∃ M, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M := ⟨a + b + c + d, by omega, by omega, by omega, by omega⟩

open Classical in
/-- two sets of the same size -/
theorem same_size {K k : Nat} (R : Nat → Nat → Prop) (h1 : ∀ r, r < K → ∃ p, p < k ∧ R r p) (h2 : ∀ p, p < k → ∃ r, r < K ∧ R r p) (u1 : ∀ r p p', R r p → R r p' → p = p') (u2 : ∀ r r' p, R r p → R r' p → r = r') : K = k := by
  have a1 : sumN K (fun r => sumN k fun p => if R r p then 1 else 0) = K := by
    rw [sumN_congr (G := fun _ => 1) fun r hr => ?_, sumN_const, Nat.mul_one]
    obtain ⟨p, hp, h3⟩ := h1 r hr
    rw [sumN_congr (G := fun q => if p = q then 1 else 0) fun q _ => ?_, sum_single (fun _ => 1), ite_eq_left hp]
    by_cases h4 : p = q
    · rw [ite_eq_left h4, ite_eq_left (h4 ▸ h3)]
    · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (u1 r p q h3 h5)]
  have a2 : sumN k (fun p => sumN K fun r => if R r p then 1 else 0) = k := by
    rw [sumN_congr (G := fun _ => 1) fun p hp => ?_, sumN_const, Nat.mul_one]
    obtain ⟨r, hr, h3⟩ := h2 p hp
    rw [sumN_congr (G := fun q => if r = q then 1 else 0) fun q _ => ?_, sum_single (fun _ => 1), ite_eq_left hr]
    by_cases h4 : r = q
    · rw [ite_eq_left h4, ite_eq_left (h4 ▸ h3)]
    · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (u2 r q p h3 h5)]
  rw [← a1, sumN_comm, a2]

/-- A drawing on `k` pages on the circle: `c a b` is the page of the diagonal between `a` and `b`, and all pages satisfy the conditions for equality. -/
structure Colouring (c : Nat → Nat → Nat) (h : Nat → Nat → Nat → Nat) (n k m : Nat) : Prop where
  C : Circle c n
  lt : ∀ a b, c a b < k
  page : ∀ p, p < k → Page (h p) n m
  one : ∀ p a b, p < k → a + 2 ≤ b → b + 2 ≤ a + n → (h p a b = 1 ↔ c a b = p)

namespace Colouring
variable {c : Nat → Nat → Nat} {h : Nat → Nat → Nat → Nat} {n k m : Nat} (D : Colouring c h n k m)
include D
theorem zero {p a b : Nat} (hp : p < k) (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) (h3 : c a b ≠ p) : h p a b = 0 := by
  have h4 := (D.page p hp).H.le a b
  have h5 := D.one p a b hp h1 h2
  rcases bit_cases h4 with h6 | h6
  · exact h6
  · exact absurd (h5.1 h6) h3
/-- the colour of a long diagonal is the colour of one of the two next longer diagonals -/
theorem isLocal (hm : 3 ≤ m) (hn : 7 ≤ n) : Local c n 3 where
  C := D.C
  size := hn
  up a b h1 h2 := by
    have h3 := (D.page _ (D.lt (a + 1) b)).next_edge hm (u := a) (w := b) (by omega) (by omega) ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).2 rfl)
    rcases h3 with h3 | h3
    · exact Or.inl ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).1 h3).symm
    · exact Or.inr ((D.one _ _ _ (D.lt _ _) (by omega) (by omega)).1 h3).symm
/-- every page contains a long diagonal -/
theorem exists_long (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n) {p : Nat} (hp : p < k) : ∃ a b, a + 3 ≤ b ∧ b + 3 ≤ a + n ∧ c a b = p := by
  refine Classical.byContradiction fun h0 => ?_
  have P := D.page p hp
  have h1 : ∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → h p a b = 0 := fun a b h1 h2 => D.zero hp (by omega) (by omega) fun h3 => h0 ⟨a, b, h1, h2, h3⟩
  have H := P.H
  -- the vertices `0` and `2` are joined
  have p1 := P.ge_edge (a := 0) (b := 1) (p := 4) (by omega) (Or.inr rfl) (by omega) (by omega)
  have e1 : nb (h p) 0 (1 + 1) 4 = h p 0 2 + h p 0 3 := by
    rw [← nb_one (h := h p) 0 2, ← nb_one (h := h p) 0 3, ← nb_add (by omega) (by omega)]
  have e2 := h1 0 3 (by omega) (by omega)
  have e3 : nb (h p) 1 4 (0 + n) = nb (h p) 1 4 (n - 1) + nb (h p) 1 (n - 1) (0 + n) := nb_add (by omega) (by omega)
  have e4 : nb (h p) 1 4 (n - 1) = 0 := nb_zero fun t h5 h6 => h1 _ _ (by omega) (by omega)
  have e5 := nb_le H 1 (n - 1) (0 + n)
  have e6 := H.le 0 2
  have h2 : h p 0 2 = 1 := by omega
  -- this diagonal is too short
  have p2 := P.ge_edge (a := 0) (b := 2) (p := 5) (by omega) (Or.inl h2) (by omega) (by omega)
  have e7 : nb (h p) 0 (2 + 1) 5 = 0 := nb_zero fun t h5 h6 => h1 _ _ (by omega) (by omega)
  have e8 : nb (h p) 2 5 (0 + n) = 0 := nb_zero fun t h5 h6 => h1 _ _ (by omega) (by omega)
  omega

variable (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2))
include hm hn
/-- the number of strips -/
theorem strips_pos (hk : 2 ≤ k) : 0 < lift c 3 3 n := by
  have Q := D.isLocal hm (by omega)
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h1 : ∀ x y, lift c 3 x (x + 3) = lift c 3 y (y + 3) := by
    have h2 : ∀ q x, lift c 3 (x + q * n) (x + 3 + q * n) = lift c 3 x (x + 3) := by
      intro q
      induction q with
      | zero => intro x; simp
      | succ q ih =>
        intro x
        have h3 := Q.lift_period (a := x + q * n) (b := x + 3 + q * n) (by omega) (by omega)
        rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc, h3, h0, ih, Nat.mul_zero, Nat.add_zero]
    have h4 : ∀ x y, lift c 3 x (x + 3) ≤ lift c 3 y (y + 3) := by
      intro x y
      have h5 := h2 x y
      have h6 : x ≤ x * n := Nat.le_mul_of_pos_right _ (by omega)
      have h7 := Local.mono_base (c := c) (e := 3) (a := x) (a' := y + x * n) (by omega)
      rw [show y + x * n + 3 = y + 3 + x * n by omega, h5] at h7; exact h7
    exact fun x y => Nat.le_antisymm (h4 x y) (h4 y x)
  obtain ⟨a, b, a1, a2, a3⟩ := D.exists_long hm (by omega) (p := 0) (by omega)
  obtain ⟨a', b', b1, b2, b3⟩ := D.exists_long hm (by omega) (p := 1) (by omega)
  obtain ⟨x, x1, x2⟩ := Q.to_base (b - a - 3) a b (by omega) a2
  obtain ⟨y, y1, y2⟩ := Q.to_base (b' - a' - 3) a' b' (by omega) b2
  have h5 := Q.same_color a1 a2 b1 b2 (by rw [← x1, ← y1]; exact h1 x y)
  omega
omit hn in
/-- Let the long diagonal `v w` have at least `m - 2` vertices on both sides. Then all long diagonals at `v` on the same page have the same number. -/
theorem row_unique {v w s : Nat} (h0 : v + 3 ≤ w) (h0' : w + 3 ≤ v + n) (h1 : v + m ≤ w + 1) (h2 : w + m ≤ v + n + 1) (h3 : v + 3 ≤ s) (h4 : s + 3 ≤ v + n) (h5 : c v s = c v w) : lift c 3 v s = lift c 3 v w := by
  have hp := D.lt v w
  have P := D.page _ hp
  have hw : h (c v w) v w = 1 := (D.one _ _ _ hp (by omega) (by omega)).2 rfl
  have hs : h (c v w) v s = 1 := (D.one _ _ _ hp (by omega) (by omega)).2 h5
  rcases Nat.le_total s w with h6 | h6
  · refine (Local.const_right (c := c) (e := 3) h3 h6 fun d h7 h8 => ?_).symm
    rw [h5]
    exact (D.one _ _ _ hp (by omega) (by omega)).1 (P.interval hm h3 (by omega) hs hw (by omega) h7 h8)
  · exact Local.const_right (c := c) (e := 3) (by omega) h6 fun d h7 h8 => (D.one _ _ _ hp (by omega) (by omega)).1 (P.interval hm (by omega) h4 hw hs (by omega) h7 h8)
/-- Let `j` be the number of diagonals on the page of `v w`, where the number of `v w` lies between `j` and the next number of this kind. Then the shortest diagonals with the number `j` are close to `v`. -/
theorem close {v w j : Nat} (hv : n ≤ v) (h0 : v + 3 ≤ w) (h0' : w + 3 ≤ v + n) (h1 : v + m ≤ w + 1) (h2 : w + m ≤ v + n + 1) (h3 : j < lift c 3 v w) (h4 : lift c 3 v w < j + lift c 3 3 n)
    (h5 : ∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → lift c 3 a b = j → c a b = c v w) : lift c 3 (v - 3) v < j ∧ j < lift c 3 v (v + 3) := by
  have Q := D.isLocal hm (by omega)
  constructor
  · refine Classical.byContradiction fun h6 => ?_
    have h7 := Q.lift_flip (a := v - 3) (b := v) (by omega) (by omega)
    obtain ⟨d, d1, d2, d3⟩ := Local.exists_right (c := c) (e := 3) (a := v) (b := w) (b' := v - 3 + n) (i := j + lift c 3 3 n) (by omega) (by omega) (by omega) (by omega)
    -- the diagonal `v d` also has the number `j`, up to a full turn
    have h8 : c v d = c v w := by
      have h10 := Q.lift_flip (a := d - n) (b := v) (by omega) (by omega)
      rw [show d - n + n = d by omega] at h10
      have h11 := h5 (d - n) v (by omega) (by omega) (by omega)
      have h12 := Q.C.flip (d - n) v
      rw [show d - n + n = d by omega] at h12
      exact h12.trans h11
    have h9 := D.row_unique hm h0 h0' h1 h2 (s := d) (by omega) (by omega) h8
    omega
  · refine Classical.byContradiction fun h6 => ?_
    obtain ⟨d, d1, d2, d3⟩ := Local.exists_right (c := c) (e := 3) (a := v) (b := v + 3) (b' := w) (i := j) (Nat.le_refl _) (by omega) (by omega) (by omega)
    have h9 := D.row_unique hm h0 h0' h1 h2 (s := d) (by omega) (by omega) (h5 v d (by omega) (by omega) d3)
    omega
/-- the value of a number after some full turns -/
theorem turns {a b : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) : ∀ q, ∃ a' b', a' + 3 ≤ b' ∧ b' + 3 ≤ a' + n ∧ lift c 3 a' b' = lift c 3 a b + q * lift c 3 3 n ∧ c a' b' = c a b
  | 0 => ⟨a, b, h1, h2, by omega, rfl⟩
  | q + 1 => by
    have Q := D.isLocal hm (by omega)
    obtain ⟨a', b', h3, h4, h5, h6⟩ := turns h1 h2 q
    exact ⟨b', a' + n, h4, by omega, by rw [Q.lift_flip h3 h4, h5, Nat.succ_mul]; omega, (Q.C.flip _ _).trans h6⟩
/-- Two long diagonals with the same number, up to full turns, lie on the same page. -/
theorem color_of_mod {a b x y : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) (h3 : x + 3 ≤ y) (h4 : y + 3 ≤ x + n) (h5 : lift c 3 a b % lift c 3 3 n = lift c 3 x y % lift c 3 3 n) : c a b = c x y := by
  have Q := D.isLocal hm (by omega)
  obtain ⟨a', b', u1, u2, u3, u4⟩ := D.turns hm hn h1 h2 (lift c 3 x y / lift c 3 3 n)
  obtain ⟨x', y', v1, v2, v3, v4⟩ := D.turns hm hn h3 h4 (lift c 3 a b / lift c 3 3 n)
  rw [← u4, ← v4]
  refine Q.same_color u1 u2 v1 v2 ?_
  have f1 := Nat.div_add_mod (lift c 3 a b) (lift c 3 3 n)
  have f2 := Nat.div_add_mod (lift c 3 x y) (lift c 3 3 n)
  rw [Nat.mul_comm] at f1 f2
  omega
/-- Two long diagonals on the same page have the same number, up to full turns: the case `n ≥ 9`. -/
theorem once_large (h9 : 9 ≤ n) {a b x y : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) (h3 : x + 3 ≤ y) (h4 : y + 3 ≤ x + n) (h5 : c a b = c x y) (hk : 2 ≤ k) :
    lift c 3 a b % lift c 3 3 n = lift c 3 x y % lift c 3 3 n := by
  have Q := D.isLocal hm (by omega)
  have h0 := D.strips_pos hm hn hk
  -- we use the levels `l` and `l + 3`
  obtain ⟨l, l1, l2, l3⟩ : ∃ l, 3 ≤ l ∧ m ≤ l + 1 ∧ 2 * l + 3 ≤ n := by
    rcases (by omega : m = 3 ∨ 4 ≤ m) with e | e
    · exact ⟨3, by omega, by omega, by omega⟩
    · exact ⟨m - 1, by omega, by omega, by omega⟩
  -- it is enough to exclude one of the two inequalities
  have key : ∀ {a b x y : Nat}, a + 3 ≤ b → b + 3 ≤ a + n → x + 3 ≤ y → y + 3 ≤ x + n → c a b = c x y → ¬ lift c 3 a b % lift c 3 3 n < lift c 3 x y % lift c 3 3 n := by
    intro a b x y h1 h2 h3 h4 h5 h6
    generalize hK : lift c 3 3 n = K at *
    have f1 := Nat.div_add_mod (lift c 3 a b) K
    have f2 := Nat.div_add_mod (lift c 3 x y) K
    have f3 := Nat.mod_lt (lift c 3 x y) h0
    -- the numbers `j < i < j + K` of the same page
    obtain ⟨M, hM1, hM2, hM3, hM4⟩ := upper (lift c 3 a b / K) (lift c 3 x y / K) (lift c 3 0 l) (lift c 3 0 (l + 3))
    have hMK : M ≤ M * K := Nat.le_mul_of_pos_right _ h0
    have num : ∀ {a b : Nat}, a + 3 ≤ b → b + 3 ≤ a + n → lift c 3 a b / K ≤ M → ∀ t a' b', a' + 3 ≤ b' → b' + 3 ≤ a' + n → lift c 3 a' b' = lift c 3 a b % K + M * K + t * K → c a' b' = c a b := by
      intro a b u1 u2 u3 t a' b' u4 u5 u6
      obtain ⟨a2, b2, v1, v2, v3, v4⟩ := D.turns hm hn u1 u2 (M - lift c 3 a b / K + t)
      have f4 := Nat.div_add_mod (lift c 3 a b) K
      have f5 : K * (lift c 3 a b / K) + (M - lift c 3 a b / K + t) * K = M * K + t * K := by
        rw [Nat.mul_comm K, ← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      rw [hK] at v3
      rw [← v4]
      exact Q.same_color u4 u5 v1 v2 (by omega)
    -- a diagonal with the number `i` on a given level
    have dia : ∀ l, 3 ≤ l → m ≤ l + 1 → l + m ≤ n + 1 → l + 3 ≤ n → lift c 3 0 l ≤ M → ∃ v, n ≤ v ∧ lift c 3 v (v + l) = lift c 3 x y % K + M * K + 2 * K := by
      intro l u0 u1 u2 u2' u3
      obtain ⟨v, u4⟩ := Q.exists_level (by rw [hK]; exact h0) (l := l) (i := lift c 3 x y % K + M * K) (by omega) (by omega) (by omega)
      have u5 := Q.lift_period (a := v) (b := v + l) (by omega) (by omega)
      exact ⟨v + n, by omega, by rw [show v + n + l = v + l + n by omega, u5, u4, hK]⟩
    have pos : ∀ l v, 3 ≤ l → m ≤ l + 1 → l + m ≤ n + 1 → l + 3 ≤ n → n ≤ v → lift c 3 v (v + l) = lift c 3 x y % K + M * K + 2 * K →
        (lift c 3 (v - 3) v < lift c 3 a b % K + M * K + 2 * K ∧ lift c 3 a b % K + M * K + 2 * K < lift c 3 v (v + 3)) ∧
        lift c 3 (v + l - 3) (v + l) < lift c 3 a b % K + M * K + 3 * K ∧ lift c 3 a b % K + M * K + 3 * K < lift c 3 (v + l) (v + l + 3) := by
      intro l v u0 u1 u2 u2' u3 u4
      have u5 := num h3 h4 hM2 2 v (v + l) (by omega) (by omega) u4
      have u6 := Q.lift_flip (a := v) (b := v + l) (by omega) (by omega)
      constructor
      · refine D.close hm hn (v := v) (w := v + l) u3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) fun a' b' u7 u8 u9 => ?_
        exact ((num h1 h2 hM1 2 a' b' u7 u8 u9).trans h5).trans u5.symm
      · refine D.close hm hn (v := v + l) (w := v + n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) fun a' b' u7 u8 u9 => ?_
        exact ((num h1 h2 hM1 3 a' b' u7 u8 u9).trans h5).trans ((Q.C.flip _ _).trans u5).symm
    have near : ∀ j v v', n ≤ v → n ≤ v' → j < lift c 3 v (v + 3) → lift c 3 (v' - 3) v' < j → v' ≤ v + 1 := by
      intro j v v' u1 u2 u3 u4
      refine Classical.byContradiction fun u5 => ?_
      have u6 := Local.lift_base (c := c) (e := 3) (v - 1)
      have u7 := chg_le (c (v - 1) (v - 1 + 3)) (c (v - 1 + 1) (v - 1 + 1 + 3))
      have u8 := Local.mono_base (c := c) (e := 3) (a := v - 1) (a' := v' - 3) (by omega)
      rw [show v - 1 + 1 = v by omega] at u6 u7
      rw [show v' - 3 + 3 = v' by omega] at u8
      omega
    obtain ⟨v1, u1, u2⟩ := dia l l1 l2 (by omega) (by omega) hM3
    obtain ⟨v2, u3, u4⟩ := dia (l + 3) (by omega) (by omega) (by omega) (by omega) hM4
    obtain ⟨p1, p2⟩ := pos l v1 l1 l2 (by omega) (by omega) u1 u2
    obtain ⟨p3, p4⟩ := pos (l + 3) v2 (by omega) (by omega) (by omega) (by omega) u3 u4
    have g1 := near _ v2 v1 u3 u1 p3.2 p1.1
    have g2 := near _ (v1 + l) (v2 + (l + 3)) (by omega) (by omega) p2.2 p4.1
    omega
  exact Nat.le_antisymm (Nat.not_lt.1 (key h3 h4 h1 h2 h5.symm)) (Nat.not_lt.1 (key h1 h2 h3 h4 h5))
omit hm hn in
/-- two pages: the number and the page have the same parity, up to a constant -/
theorem parity (hk2 : k = 2) {a : Nat} : ∀ {b : Nat}, a + 3 ≤ b → (lift c 3 a b + c a b) % 2 = c 0 3 % 2 := by
  have step : ∀ x y, x < 2 → y < 2 → (chg x y + y) % 2 = x % 2 := fun x y hx hy => by unfold chg; split <;> omega
  have base : ∀ a, (lift c 3 a (a + 3) + c a (a + 3)) % 2 = c 0 3 % 2 := by
    intro a
    induction a with
    | zero => have : lift c 3 0 (0 + 3) = 0 := by simp [lift, sumN]
              rw [this, Nat.zero_add, Nat.zero_add]
    | succ a ih =>
      have h1 := Local.lift_base (c := c) (e := 3) a
      have h2 := step _ _ (hk2 ▸ D.lt a (a + 3)) (hk2 ▸ D.lt (a + 1) (a + 1 + 3))
      omega
  intro b h1
  induction b, h1 using le_induction with
  | base => exact base a
  | succ b h1 ih =>
    have h2 := Local.lift_right (c := c) (e := 3) (a := a) (b := b) h1
    have h3 := step _ _ (hk2 ▸ D.lt a b) (hk2 ▸ D.lt a (b + 1))
    omega
/-- two pages and `n ≤ 8` -/
theorem strips_small (hk2 : k = 2) (h8 : n ≤ 8) : lift c 3 3 n = 2 := by
  have Q := D.isLocal hm (by omega)
  have h0 := D.strips_pos hm hn (by omega)
  have h1 := Q.lift_flip (a := 0) (b := 3) (by omega) (by omega)
  have h2 := Q.C.flip 0 3
  have h3 := D.parity hk2 (a := 0) (b := 3) (by omega)
  have h4 := D.parity hk2 (a := 3) (b := 0 + n) (by omega)
  -- the numbers of the shortest long diagonals
  have h5 := Q.lift_period (a := 0) (b := 3) (by omega) (by omega)
  have h6 : ∀ v, lift c 3 v (v + 3) ≤ lift c 3 0 (0 + 3) + v := by
    intro v
    induction v with
    | zero => omega
    | succ v ih => have := Local.lift_base (c := c) (e := 3) v; have := chg_le (c v (v + 3)) (c (v + 1) (v + 1 + 3)); omega
  have h7 := h6 (0 + n)
  rw [show 0 + n + 3 = 3 + n by omega] at h7
  simp only [Nat.zero_add] at h1 h2 h4 h5 h6 h7
  refine Classical.byContradiction fun h8' => ?_
  have hn8 : n = 8 := by omega
  subst hn8
  have h9 : m = 3 := by omega
  subst h9
  -- now the page changes in every step
  have h10 : ∀ v, v < 8 → c v (v + 3) ≠ c (v + 1) (v + 4) := by
    intro v hv e
    have a1 := Local.lift_base (c := c) (e := 3) v
    rw [chg_eq e] at a1
    have a2 : ∀ d, lift c 3 (v + 1 + d) (v + 1 + d + 3) ≤ lift c 3 (v + 1) (v + 1 + 3) + d := by
      intro d
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        have := Local.lift_base (c := c) (e := 3) (v + 1 + d)
        have := chg_le (c (v + 1 + d) (v + 1 + d + 3)) (c (v + 1 + d + 1) (v + 1 + d + 1 + 3))
        rw [show v + 1 + (d + 1) = v + 1 + d + 1 by omega]; omega
    have a3 := a2 (7 - v)
    have a4 := h6 v
    rw [show v + 1 + (7 - v) = 8 by omega, show 8 + 3 = 3 + 8 from rfl] at a3
    omega
  -- two diagonals on the page of `v, v + 3`
  have h11 : ∀ v, v ≤ 1 → c v (v + 4) = c v (v + 3) ∧ c (v + 3) (v + 7) = c v (v + 3) := by
    intro v hv
    have hp := D.lt v (v + 3)
    have b1 := h10 v (by omega)
    have b2 := h10 (v + 1) (by omega)
    have b3 := h10 (v + 2) (by omega)
    have b4 := h10 (v + 3) (by omega)
    have b5 := h10 (v + 4) (by omega)
    have b0 := fun a b => D.lt a b
    have b6 := b0 (v + 1) (v + 4)
    have b7 := b0 (v + 2) (v + 5)
    have b8 := b0 (v + 3) (v + 6)
    have b9 := b0 (v + 4) (v + 7)
    have b10 := b0 (v + 5) (v + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at b1 b2 b3 b4 b5
    generalize hq : c v (v + 3) = p at *
    have P := D.page p hp
    have c1 := P.ge_edge (a := v) (b := v + 3) (p := v + 6) (by omega) (Or.inl ((D.one p _ _ hp (by omega) (by omega)).2 hq)) (by omega) (by omega)
    have c2 : nb (h p) v (v + 3 + 1) (v + 6) = h p v (v + 4) + h p v (v + 5) := by
      rw [← nb_one (h := h p) v (v + 4), ← nb_one (h := h p) v (v + 5), ← nb_add (by omega) (by omega)]
    have c3 : nb (h p) (v + 3) (v + 6) (v + 8) = h p (v + 3) (v + 6) + h p (v + 3) (v + 7) := by
      rw [← nb_one (h := h p) (v + 3) (v + 6), ← nb_one (h := h p) (v + 3) (v + 7), ← nb_add (by omega) (by omega)]
    have c4 : h p v (v + 5) = 0 := D.zero hp (by omega) (by omega) (by rw [← D.C.flip]; omega)
    have c5 : h p (v + 3) (v + 6) = 0 := D.zero hp (by omega) (by omega) (by omega)
    have c6 := P.H.le v (v + 4)
    have c7 := P.H.le (v + 3) (v + 7)
    exact ⟨(D.one p _ _ hp (by omega) (by omega)).1 (by omega), (D.one p _ _ hp (by omega) (by omega)).1 (by omega)⟩
  have d1 := (h11 0 (by omega)).1
  have d2 := (h11 1 (by omega)).2
  have d3 := D.C.flip 0 4
  have d4 := h10 0 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at d1 d2 d3 d4
  exact d4 (d1.symm.trans (d3.symm.trans d2))
/-- Two long diagonals on the same page have the same number, up to full turns. -/
theorem once {a b x y : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) (h3 : x + 3 ≤ y) (h4 : y + 3 ≤ x + n) (h5 : c a b = c x y) (hk : 2 ≤ k) :
    lift c 3 a b % lift c 3 3 n = lift c 3 x y % lift c 3 3 n := by
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · have hk2 : k = 2 := by omega
    rw [D.strips_small hm hn hk2 (by omega)]
    have a1 := D.parity hk2 h1
    have a2 := D.parity hk2 h3
    omega
  · exact D.once_large hm hn h9 h1 h2 h3 h4 h5 hk
/-- Every page has exactly one strip. -/
theorem strips_eq (hk : 2 ≤ k) : lift c 3 3 n = k := by
  have Q := D.isLocal hm (by omega)
  have h0 := D.strips_pos hm hn hk
  refine same_size (fun r p => ∃ a b, a + 3 ≤ b ∧ b + 3 ≤ a + n ∧ lift c 3 a b % lift c 3 3 n = r ∧ c a b = p) ?_ ?_ ?_ ?_
  · intro r hr
    have h1 : lift c 3 0 3 = 0 := by unfold lift; simp [sumN]
    obtain ⟨a, h2⟩ := Q.exists_level h0 (l := 3) (i := r) (Nat.le_refl _) (by omega) (by omega)
    exact ⟨_, D.lt a (a + 3), a, a + 3, Nat.le_refl _, by omega, by rw [h2]; exact Nat.mod_eq_of_lt hr, rfl⟩
  · intro p hp
    obtain ⟨a, b, h1, h2, h3⟩ := D.exists_long hm (by omega) hp
    exact ⟨_, Nat.mod_lt _ h0, a, b, h1, h2, rfl, h3⟩
  · rintro r p p' ⟨a, b, h1, h2, h3, h4⟩ ⟨a', b', h1', h2', h3', h4'⟩
    rw [← h4, ← h4']
    exact D.color_of_mod hm hn h1 h2 h1' h2' (h3.trans h3'.symm)
  · rintro r r' p ⟨a, b, h1, h2, h3, h4⟩ ⟨a', b', h1', h2', h3', h4'⟩
    rw [← h3, ← h3']
    exact D.once hm hn h1 h2 h1' h2' (h4.trans h4'.symm) hk
/-- Two long diagonals lie on the same page if and only if their numbers are congruent modulo `k`. -/
theorem same_page (hk : 2 ≤ k) {a b x y : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) (h3 : x + 3 ≤ y) (h4 : y + 3 ≤ x + n) : c a b = c x y ↔ lift c 3 a b % k = lift c 3 x y % k := by
  have h5 := D.strips_eq hm hn hk
  have h6 := D.once hm hn (hk := hk) h1 h2 h3 h4
  have h7 := D.color_of_mod hm hn h1 h2 h3 h4
  rw [h5] at h6 h7
  exact ⟨h6, h7⟩
end Colouring
end KPageCrossing
