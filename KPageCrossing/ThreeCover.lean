import KPageCrossing.ThreeSame
/-! Three pages: every sorted drawing with the least possible number of crossings is one of the drawings that are described by three sets. -/
namespace KPageCrossing

/-- the numbers after some half turns -/
theorem Sorted.half_turns {c P : Nat → Nat → Nat} {n : Nat} (S : Sorted c P n 3) {a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : ∀ q, ∃ x y, x + 2 ≤ y ∧ y + 2 ≤ x + n ∧ x + y = a + b + q * n ∧ y - x = lam n q (b - a) ∧ P x y = P a b + 3 * q
  | 0 => ⟨a, b, h1, h2, by omega, rfl, rfl⟩
  | q + 1 => by
    obtain ⟨x, y, a1, a2, a3, a4, a5⟩ := S.half_turns h1 h2 q
    refine ⟨y, x + n, a2, by omega, by rw [Nat.succ_mul]; omega, ?_, by rw [S.flip x y a1 a2]; omega⟩
    unfold lam at a4 ⊢; split at a4 <;> split <;> omega

/-- a diagonal of the class `T` with the length `x` -/
theorem class_diag {n T x : Nat} (h1 : 2 * n ≤ T) (h2 : 2 ≤ x) (h3 : x + 2 ≤ n) (h4 : (T + x) % 2 = 0) : ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T ∧ b - a = x :=
  ⟨(T - x) / 2, (T - x) / 2 + x, by omega, by omega, by omega, by omega⟩

/-- The pages of a drawing are determined by the numbers of the diagonals in one turn. -/
theorem cover_pages {n δ : Nat} (d1 : 2 ≤ δ) (d2 : 2 * δ + 2 ≤ n) (h0 : 0 < n) {D : BookDrawing n 3} {P : Nat → Nat → Nat} (S : Sorted (D.col h0) P n 3) {t u T e : Nat} (big : 2 * n ≤ T) (hu : T + t = 2 * u * n)
    {Z B A : Nat → Bool} (num : ∀ {x y r}, x + 2 ≤ y → y + 2 ≤ x + n → x + y = T + r → r < n → P x y + 1 = e + fnum n δ Z B A r (y - x)) : SamePages D (draw3 n δ t Z B A) := by
  have S' := draw3_sorted t Z B A h0 d1 d2
  have shift : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → Num n δ t Z B A a b + e = P a b + 6 * u + 1 := by
    intro a b a1 a2 a3
    obtain ⟨q, r, c1, c2⟩ := class_pos t h0 a b
    have hq : q < 2 * u := by
      refine Classical.byContradiction fun h => ?_
      have : 2 * u * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
      omega
    obtain ⟨x, y, b1, b2, b3, b4, b5⟩ := S.half_turns a1 a2 (2 * u - q)
    have e3 : (2 * u - q) * n + q * n = 2 * u * n := by rw [← Nat.add_mul]; congr 1; omega
    have e4 : lam n (2 * u - q) (b - a) = lam n q (b - a) := by unfold lam; split <;> split <;> omega
    have b6 := num (x := x) (y := y) (r := r) b1 b2 (by omega) c1
    rw [Num_eq t Z B A c1 c2, ← e4, ← b4]
    clear num S S'
    omega
  intro a b x y a1 a2 a3 a4
  have s1 := shift a.val b.val a1 a2 b.isLt
  have s2 := shift x.val y.val a3 a4 y.isLt
  have p1 := S.same a.val b.val x.val y.val a1 a2 a3 a4
  have p2 := S'.same a.val b.val x.val y.val a1 a2 a3 a4
  rw [BookDrawing.col_val, BookDrawing.col_val] at p1 p2
  have p3 : D.page a b = D.page x y ↔ P a.val b.val % 3 = P x.val y.val % 3 := ⟨fun e => p1.1 (congrArg Fin.val e), fun e => Fin.ext (p1.2 e)⟩
  have p4 : (draw3 n δ t Z B A).page a b = (draw3 n δ t Z B A).page x y ↔ Num n δ t Z B A a.val b.val % 3 = Num n δ t Z B A x.val y.val % 3 := ⟨fun e => p2.1 (congrArg Fin.val e), fun e => Fin.ext (p2.2 e)⟩
  rw [p3, p4]
  clear p1 p2 p3 p4 num shift S S'
  omega

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 2 ≤ m) {c P : Nat → Nat → Nat} (S : Sorted c P n 3) (W : Width P n m)
  {T0 T1 T2 e : Nat} (g0 : 2 * n ≤ T0) (g1 : T1 = T0 + δ) (g2 : T2 + δ = T0 + n) {Z B A : Nat → Bool}
  (hZ : ∀ z, Z z = true ↔ ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T0 ∧ b - a = z ∧ e ≤ P a b)
  (hB : ∀ y, B y = true ↔ ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T1 ∧ b - a = y ∧ e + 1 ≤ P a b)
  (hA : ∀ w, A w = true ↔ ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T2 ∧ b - a = n - w ∧ w ≤ n ∧ e + 2 ≤ P a b)
include hs hm S W g0 g1 g2 hZ hB hA
theorem cover_valid : Valid n δ σ Z B A := by
  refine ⟨fun x y h h1 => ?_, fun y w h h1 => ?_, fun x w h h1 => ?_⟩
  · -- the classes `0` and `δ`
    clear hA S
    unfold Cr at h
    rcases hs with ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
    · obtain ⟨a', b', b1, b2, b3, b4, b5⟩ := (hB y).1 h1.2
      obtain ⟨a, b, a1, a2, a3, a4⟩ := class_diag (T := T0) (x := x) g0 (by omega) (by omega) (by omega)
      have w := (W a a' b b' (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      rw [(hZ x).2 ⟨a, b, a1, a2, a3, a4, by omega⟩] at h1; exact absurd h1.1 (by decide)
    · obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := (hZ x).1 h1.1
      obtain ⟨a', b', a1, a2, a3, a4⟩ := class_diag (n := n) (T := T1) (x := y) (by omega) (by omega) (by omega) (by omega)
      have w := (W a a' b b' (by omega) (by omega) (by omega) (by omega)).2 (by omega)
      rw [(hB y).2 ⟨a', b', a1, a2, a3, a4, by omega⟩] at h1; exact absurd h1.2 (by decide)
  · -- the classes `δ` and `n - δ`
    clear hZ S
    unfold Cr at h
    rcases hs with ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
    · obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := (hB y).1 h1.1
      obtain ⟨a', b', a1, a2, a3, a4⟩ := class_diag (n := n) (T := T2) (x := n - w) (by omega) (by omega) (by omega) (by omega)
      have w' := (W a a' b b' (by omega) (by omega) (by omega) (by omega)).2 (by omega)
      rw [(hA w).2 ⟨a', b', a1, a2, a3, a4, by omega, by omega⟩] at h1; exact absurd h1.2 (by decide)
    · obtain ⟨a', b', b1, b2, b3, b4, _, b5⟩ := (hA w).1 h1.2
      obtain ⟨a, b, a1, a2, a3, a4⟩ := class_diag (n := n) (T := T1) (x := y) (by omega) (by omega) (by omega) (by omega)
      have w' := (W a a' b b' (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      rw [(hB y).2 ⟨a, b, a1, a2, a3, a4, by omega⟩] at h1; exact absurd h1.1 (by decide)
  · -- the classes `n - δ` and `n`
    clear hB
    unfold Cr at h
    rcases hs with ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
    · obtain ⟨a', b', b1, b2, b3, b4, b5⟩ := (hZ x).1 h1.2
      obtain ⟨a, b, a1, a2, a3, a4⟩ := class_diag (n := n) (T := T2) (x := n - w) (by omega) (by omega) (by omega) (by omega)
      have f := S.flip a' b' b1 b2
      have w' := (W a b' b (a' + n) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      rw [(hA w).2 ⟨a, b, a1, a2, a3, a4, by omega, by omega⟩] at h1; exact absurd h1.1 (by decide)
    · obtain ⟨a, b, b1, b2, b3, b4, _, b5⟩ := (hA w).1 h1.1
      obtain ⟨a', b', a1, a2, a3, a4⟩ := class_diag (T := T0) (x := x) g0 (by omega) (by omega) (by omega)
      have f := S.flip a' b' a1 a2
      have w' := (W a b' b (a' + n) (by omega) (by omega) (by omega) (by omega)).2 (by omega)
      rw [(hZ x).2 ⟨a', b', a1, a2, a3, a4, by omega⟩] at h1; exact absurd h1.2 (by decide)
omit S W hs hm g0 in
/-- the numbers of the diagonals in one turn -/
theorem cover_num (d1 : 2 ≤ δ) (d2 : 2 * δ + 2 ≤ n) (f0 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → T0 ≤ a + b → a + b < T0 + n → e ≤ P a b + 1 ∧ P a b ≤ e + 2)
    (f1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → (T0 < a + b → e ≤ P a b) ∧ (a + b < T1 → P a b < e + 1))
    (f2 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → (T1 < a + b → e + 1 ≤ P a b) ∧ (a + b < T2 → P a b < e + 2))
    (f3 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → T2 < a + b → e + 2 ≤ P a b)
    {x y r : Nat} (a1 : x + 2 ≤ y) (a2 : y + 2 ≤ x + n) (a3 : x + y = T0 + r) (a4 : r < n) : P x y + 1 = e + fnum n δ Z B A r (y - x) := by
  have uniq : ∀ {a b x y : Nat}, a + 2 ≤ b → x + 2 ≤ y → a + b = x + y → b - a = y - x → a = x ∧ b = y := fun _ _ _ _ => by omega
  have c0 := f0 x y a1 a2 (by omega) (by omega)
  have c1 := f1 x y a1 a2
  have c2 := f2 x y a1 a2
  have c3 := f3 x y a1 a2
  clear f0 f1 f2 f3
  rcases (by omega : r = 0 ∨ (0 < r ∧ r < δ) ∨ r = δ ∨ (δ < r ∧ r < n - δ) ∨ r = n - δ ∨ n - δ < r) with h | h | h | h | h | h
  · rw [h, fnum_zero]
    by_cases h5 : e ≤ P x y
    · rw [ite_eq_left ((hZ _).2 ⟨x, y, a1, a2, by omega, rfl, h5⟩)]; omega
    · rw [ite_eq_right fun h6 => h5 ?_]
      · omega
      · obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := (hZ _).1 h6
        obtain ⟨rfl, rfl⟩ := uniq b1 a1 (by omega) b4; exact b5
  · rw [fnum_plus _ h.1 h.2]; omega
  · rw [h, fnum_right d1]
    by_cases h5 : e + 1 ≤ P x y
    · rw [ite_eq_left ((hB _).2 ⟨x, y, a1, a2, by omega, rfl, h5⟩)]; omega
    · rw [ite_eq_right fun h6 => h5 ?_]
      · omega
      · obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := (hB _).1 h6
        obtain ⟨rfl, rfl⟩ := uniq b1 a1 (by omega) b4; exact b5
  · rw [fnum_mid d1 _ h.1 h.2]; omega
  · rw [h, fnum_left d1 d2]
    by_cases h5 : e + 2 ≤ P x y
    · rw [ite_eq_left ((hA _).2 ⟨x, y, a1, a2, by omega, by omega, by omega, h5⟩)]; omega
    · rw [ite_eq_right fun h6 => h5 ?_]
      · omega
      · obtain ⟨a, b, b1, b2, b3, b4, _, b5⟩ := (hA _).1 h6
        obtain ⟨rfl, rfl⟩ := uniq b1 a1 (by omega) (by omega); exact b5
  · rw [fnum_minus d1 d2 _ h]; omega
end

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 2 ≤ m) (h0 : 0 < n) {D : BookDrawing n 3} {P : Nat → Nat → Nat}
  (S : Sorted (D.col h0) P n 3) (W : Width P n m)
include hs hm S W
open Classical in
/-- one position of the class that is divided arbitrarily -/
theorem cover_one {i k t u : Nat} {T : Nat → Nat} (F : ∀ l, First P n (i + l) (T l)) (big : ∀ l, 2 * n ≤ T l) (gaps : ∀ l, T l + m ≤ T (l + 1) ∧ T (l + 1) ≤ T l + m + 1) (turn : ∀ l, T (l + 3) = T l + n) (hk : 1 ≤ k)
    (g1 : T (k + 1) = T k + δ) (g2 : T (k + 2) + δ = T k + n) (hu : T k + t = 2 * u * n) :
    ∃ Z B A : Nat → Bool, Valid n δ σ Z B A ∧ Begins n δ t Z B A ∧ SamePages D (draw3 n δ t Z B A) := by
  have d1 : 2 ≤ δ := by omega
  have d2 : 2 * δ + 2 ≤ n := by omega
  have e2 : 2 * u * n = 2 * (u * n) := Nat.mul_assoc _ _ _
  let Z : Nat → Bool := fun z => decide (∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T k ∧ b - a = z ∧ i + k ≤ P a b)
  let B : Nat → Bool := fun y => decide (∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T (k + 1) ∧ b - a = y ∧ i + k + 1 ≤ P a b)
  let A : Nat → Bool := fun w => decide (∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T (k + 2) ∧ b - a = n - w ∧ w ≤ n ∧ i + k + 2 ≤ P a b)
  have hZ : ∀ z, Z z = true ↔ ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T k ∧ b - a = z ∧ i + k ≤ P a b := fun z => decide_eq_true_iff
  have hB : ∀ y, B y = true ↔ ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T (k + 1) ∧ b - a = y ∧ i + k + 1 ≤ P a b := fun y => decide_eq_true_iff
  have hA : ∀ w, A w = true ↔ ∃ a b, a + 2 ≤ b ∧ b + 2 ≤ a + n ∧ a + b = T (k + 2) ∧ b - a = n - w ∧ w ≤ n ∧ i + k + 2 ≤ P a b := fun w => decide_eq_true_iff
  have before : ∀ j a b, a + 2 ≤ b → b + 2 ≤ a + n → a + b < T j → P a b < i + j := fun j _ _ a1 a2 a3 => (F j).before a1 a2 a3
  have after : ∀ j a b, a + 2 ≤ b → b + 2 ≤ a + n → T j < a + b → i + j ≤ P a b := fun j _ _ a1 a2 a3 => (F j).after S W hm (by omega) (by omega) a1 a2 a3
  have g3 := gaps (k - 1)
  rw [show k - 1 + 1 = k by omega] at g3
  have g4 := turn k
  have b0 := big k
  have num := fun {x y r : Nat} => cover_num (n := n) (e := i + k) (T0 := T k) (T1 := T (k + 1)) (T2 := T (k + 2)) (P := P) g1 g2 hZ hB hA d1 d2
    (fun a b a1 a2 a3 a4 => ⟨by have := after (k - 1) a b a1 a2 (by omega); omega, by have := before (k + 3) a b a1 a2 (by omega); omega⟩) (fun a b a1 a2 => ⟨after k a b a1 a2, before (k + 1) a b a1 a2⟩)
    (fun a b a1 a2 => ⟨after (k + 1) a b a1 a2, before (k + 2) a b a1 a2⟩) (after (k + 2)) (x := x) (y := y) (r := r)
  refine ⟨Z, B, A, cover_valid hs hm S W b0 g1 g2 hZ hB hA, ⟨?_, ?_, ?_⟩, cover_pages d1 d2 h0 S b0 hu num⟩
  · obtain ⟨⟨a, b, a1, a2, a3, a4⟩, _⟩ := F k
    exact ⟨b - a, by omega, by omega, by omega, (hZ _).2 ⟨a, b, a1, a2, a3, rfl, a4⟩⟩
  · obtain ⟨⟨a, b, a1, a2, a3, a4⟩, _⟩ := F (k + 1)
    exact ⟨b - a, by omega, by omega, by omega, (hB _).2 ⟨a, b, a1, a2, a3, rfl, a4⟩⟩
  · obtain ⟨⟨a, b, a1, a2, a3, a4⟩, _⟩ := F (k + 2)
    exact ⟨n - (b - a), by omega, by omega, by omega, (hA _).2 ⟨a, b, a1, a2, a3, by omega, by omega, a4⟩⟩
/-- Every sorted drawing with the least possible number of crossings is described by three sets, for two positions that differ by a half turn. -/
theorem cover_sorted : ∃ t₀, t₀ < n ∧ ∀ t, t = t₀ ∨ t = t₀ + n → ∃ Z B A : Nat → Bool, Valid n δ σ Z B A ∧ Begins n δ t Z B A ∧ SamePages D (draw3 n δ t Z B A) := by
  obtain ⟨i, T, F, big, gaps, turn⟩ := S.exists_cuts W hm (by omega) (by omega)
  obtain ⟨k, k1, k2, k3⟩ : ∃ k, 1 ≤ k ∧ T (k + 1) = T k + δ ∧ T (k + 2) + δ = T k + n := by
    have a1 := gaps 1; have a2 := gaps 2; have a3 := gaps 3; have a4 := gaps 4; have a5 := gaps 5
    have b1 := turn 1; have b2 := turn 2; have b3 := turn 3
    simp only [Nat.reduceAdd] at a1 a2 a3 a4 a5 b1 b2 b3
    clear F big gaps turn S W
    rcases (by omega : (T 2 = T 1 + δ ∧ T 3 + δ = T 1 + n) ∨ (T 3 = T 2 + δ ∧ T 4 + δ = T 2 + n) ∨ (T 4 = T 3 + δ ∧ T 5 + δ = T 3 + n)) with h | h | h
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  have t1 := turn k
  have t2 := turn (k + 1)
  have t3 := turn (k + 2)
  have e := Nat.div_add_mod (T k + (2 * n - T k % (2 * n)) % (2 * n)) (2 * n)
  have e0 : (T k + (2 * n - T k % (2 * n)) % (2 * n)) % (2 * n) = 0 := by
    have h1 := Nat.mod_lt (T k) (show 0 < 2 * n by omega)
    have h2 := Nat.div_add_mod (T k) (2 * n)
    rcases Nat.eq_zero_or_pos (T k % (2 * n)) with h3 | h3
    · rw [h3, Nat.sub_zero, Nat.mod_self, Nat.add_zero, h3]
    · rw [Nat.mod_eq_of_lt (a := 2 * n - T k % (2 * n)) (by omega), show T k + (2 * n - T k % (2 * n)) = 2 * n * (T k / (2 * n) + 1) by rw [Nat.mul_succ]; omega, Nat.mul_mod_right]
  have lt := Nat.mod_lt (2 * n - T k % (2 * n)) (show 0 < 2 * n by omega)
  rw [e0, Nat.add_zero] at e
  generalize (2 * n - T k % (2 * n)) % (2 * n) = t at *
  generalize (T k + t) / (2 * n) = u at *
  have e1 : 2 * u * n = 2 * n * u := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm u n]
  have e2 : 2 * (u + 1) * n = 2 * n * u + 2 * n := by rw [Nat.mul_assoc, Nat.add_mul u 1 n, Nat.one_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm u n]
  have at0 := fun t (h : T k + t = 2 * n * u) => cover_one hs hm h0 S W (t := t) (u := u) F big gaps turn k1 k2 k3 (by rw [e1]; exact h)
  have at3 := fun t u (h : T k + n + t = 2 * u * n) => cover_one hs hm h0 S W (t := t) (u := u) (k := k + 3) F big gaps turn (by omega) (by rw [show k + 3 + 1 = k + 1 + 3 by omega, t2, t1]; omega) (by rw [show k + 3 + 2 = k + 2 + 3 by omega, t3, t1]; omega) (by rw [t1]; exact h)
  rcases Nat.lt_or_ge t n with h | h
  · refine ⟨t, h, fun t' h' => ?_⟩
    rcases h' with rfl | rfl
    · exact at0 _ e.symm
    · exact at3 _ (u + 1) (by rw [e2]; omega)
  · refine ⟨t - n, by omega, fun t' h' => ?_⟩
    rcases h' with rfl | rfl
    · exact at3 _ u (by rw [e1]; omega)
    · exact at0 _ (by omega)
end
end KPageCrossing
