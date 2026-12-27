import KPageCrossing.ThreeLoose
/-! Three pages: the drawings with the least possible number of crossings that are not sorted. -/
namespace KPageCrossing

/-- a permutation of the three pages -/
structure Perm3 (π : Nat → Nat) : Prop where
  lt : ∀ i, i < 3 → π i < 3
  inj : ∀ i j, i < 3 → j < 3 → π i = π j → i = j
theorem Perm3.surj {π : Nat → Nat} (h : Perm3 π) {q : Nat} (hq : q < 3) : ∃ i, i < 3 ∧ π i = q := surj_of_inj π h.lt h.inj q hq

section
variable {n δ : Nat} (h0 : 0 < n) (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {t : Nat} {Z B A : Nat → Bool}
include h1 h2
theorem draw3_col {a b : Nat} (a1 : a + 2 ≤ b) (a2 : b + 2 ≤ a + n) : (draw3 n δ t Z B A).col h0 a b = Num n δ t Z B A a b % 3 := by
  have S := draw3_sorted t Z B A h0 h1 h2
  obtain ⟨i, j, i1, i2, i3⟩ := fin_diagonal h0 a1 a2
  have e1 := i3 (draw3 n δ t Z B A)
  have e2 := (S.same a b i.val j.val a1 a2 i1 i2).1 (e1.trans (BookDrawing.col_val _ h0 i j).symm)
  rw [e1, e2, draw3_page t Z B A (by omega)]
/-- the pages of a drawing with the same pages -/
theorem SamePages.perm (ht : t < 2 * n) {D : BookDrawing n 3} (h : SamePages D (draw3 n δ t Z B A)) : ∃ π, Perm3 π ∧ ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → D.col h0 a b = π (Num n δ t Z B A a b % 3) := by
  have key : ∀ i, ∃ p : Nat × Nat, i < 3 → p.1 + 2 ≤ p.2 ∧ p.2 + 2 ≤ p.1 + n ∧ Num n δ t Z B A p.1 p.2 % 3 = i := by
    intro i
    by_cases hi : i < 3
    · have big : ∀ r, t + n ≤ 3 * n + r := fun r => by omega
      have len : ∀ r, ∃ l, 2 ≤ l ∧ l + 2 ≤ n ∧ (l + t + r) % 2 = 0 := fun r => ⟨2 + (t + r) % 2, by omega, by omega, by omega⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · obtain ⟨l, l1, l2, l3⟩ := len (n - δ + 1)
        obtain ⟨a, b, a1, a2, a3, _⟩ := exists_diag (n := n) (t := t) (q := 3) (r := n - δ + 1) (big _) l1 l2 l3
        exact ⟨(a, b), fun _ => ⟨a1, a2, by show Num n δ t Z B A a b % 3 = 0; rw [Num_eq t Z B A (by omega) a3, fnum_minus h1 h2 _ (by omega)]⟩⟩
      · obtain ⟨l, l1, l2, l3⟩ := len 1
        obtain ⟨a, b, a1, a2, a3, _⟩ := exists_diag (n := n) (t := t) (q := 3) (r := 1) (big _) l1 l2 l3
        exact ⟨(a, b), fun _ => ⟨a1, a2, by show Num n δ t Z B A a b % 3 = 1; rw [Num_eq t Z B A (by omega) a3, fnum_plus _ (by omega) (by omega)]⟩⟩
      · obtain ⟨l, l1, l2, l3⟩ := len (δ + 1)
        obtain ⟨a, b, a1, a2, a3, _⟩ := exists_diag (n := n) (t := t) (q := 3) (r := δ + 1) (big _) l1 l2 l3
        exact ⟨(a, b), fun _ => ⟨a1, a2, by show Num n δ t Z B A a b % 3 = 2; rw [Num_eq t Z B A (by omega) a3, fnum_mid h1 _ (by omega) (by omega)]⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hi⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice key
  have same : ∀ a b x y, a + 2 ≤ b → b + 2 ≤ a + n → x + 2 ≤ y → y + 2 ≤ x + n → (D.col h0 a b = D.col h0 x y ↔ Num n δ t Z B A a b % 3 = Num n δ t Z B A x y % 3) := fun a b x y a1 a2 a3 a4 => by
    rw [h.col h0 a1 a2 a3 a4, draw3_col h0 h1 h2 a1 a2, draw3_col h0 h1 h2 a3 a4]
  refine ⟨fun i => D.col h0 (f i).1 (f i).2, ⟨fun i _ => D.col_lt h0 _ _, fun i j hi hj e => ?_⟩, fun a b a1 a2 => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := hf i hi
    obtain ⟨c1, c2, c3⟩ := hf j hj
    have := (same _ _ _ _ b1 b2 c1 c2).1 e
    omega
  · obtain ⟨b1, b2, b3⟩ := hf _ (Nat.mod_lt (Num n δ t Z B A a b) (show 0 < 3 by decide))
    exact (same _ _ _ _ a1 a2 b1 b2).2 b3.symm
end

/-- the numbers of diagonals at a vertex for a diagonal between its two neighbours -/
theorem poles {n m : Nat} (h0 : 0 < n) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n) {D : BookDrawing n 3} (C : Colouring (D.col h0) (D.leaf h0) n 3 m) {π : Nat → Nat} (hπ : Perm3 π) {a p : Nat} (hp : p < 3) (h : D.col h0 (a + 1) (a + 3) = π p)
    {f : Nat → Nat} (hf : ∀ j, 2 ≤ j → j + 2 ≤ n → f j < 3 ∧ D.col h0 (a + 2) (a + 2 + j) = π (f j)) : dg f n p + 1 ≤ m ∧ ∀ i, i < 3 → i ≠ p → m ≤ dg f n i + 1 := by
  have key : ∀ i, i < 3 → nb (D.leaf h0 (π i)) (a + 2) (a + 2 + 2) (a + 2 + n - 1) = dg f n i := fun i hi => nb_dg C (by omega) (hπ.lt i hi) fun j j1 j2 => by
    rw [(hf j j1 j2).2]
    exact ⟨fun e => hπ.inj _ _ (hf j j1 j2).1 hi e, fun e => by rw [e]⟩
  constructor
  · have := (C.page _ (hπ.lt p hp)).pole_le (v := a + 1) (by omega) ((C.one _ _ _ (hπ.lt p hp) (by omega) (by omega)).2 h) (by omega)
    rw [← key p hp, show a + 2 + n - 1 = a + 1 + n by omega]; exact this
  · intro i hi hip
    have := (C.page _ (hπ.lt i hi)).pole_ge (v := a + 1) (by omega) (by omega) (C.zero (hπ.lt i hi) (by omega) (by omega) fun e => hip (hπ.inj _ _ hi hp (e.symm.trans h)))
    rw [← key i hi, show a + 2 + n - 1 = a + 1 + n by omega]; exact this
theorem loc_lt (n δ : Nat) (Z B A : Nat → Bool) (r j : Nat) : loc n δ Z B A r j < 3 := Nat.mod_lt _ (by decide)
theorem nbl_lt (n δ : Nat) (Z B A : Nat → Bool) (r : Nat) : nbl n δ Z B A r < 3 := by unfold nbl; split; · decide
                                                                                      · exact Nat.mod_lt _ (by decide)
theorem nbr_lt (n δ : Nat) (Z B A : Nat → Bool) (r : Nat) : nbr n δ Z B A r < 3 := by unfold nbr; split <;> exact Nat.mod_lt _ (by decide)

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 3 ≤ m) (h0 : 0 < n)
include hs hm
/-- one short diagonal that does not lie on the page of one of the two next longer diagonals -/
theorem stray_local {D D₀ : BookDrawing n 3} {P : Nat → Nat → Nat} (S : Sorted (D₀.col h0) P n 3) (W : Width P n m) (C : Colouring (D.col h0) (D.leaf h0) n 3 m) {a : Nat}
    (g1 : ∀ j, 2 ≤ j → j + 2 ≤ n → D.col h0 (a + 2) (a + 2 + j) = D₀.col h0 (a + 2) (a + 2 + j)) (g2 : D.col h0 a (a + 3) = D₀.col h0 a (a + 3)) (g3 : D.col h0 (a + 1) (a + 4) = D₀.col h0 (a + 1) (a + 4)) (h : ¬ Tidy (D.col h0) a) :
    σ = true ∧ ∃ t u k y p π, t < 2 * n ∧ k ∈ tcodes n δ t ∧ SamePages D₀ (tdraw n δ σ t k) ∧ 2 * (a + 2) + t = 2 * u * n + (m + y) ∧ Spot m (k.Z n δ) (k.B σ) (k.A σ) y p ∧ Perm3 π ∧
      (∀ x y, x + 2 ≤ y → y + 2 ≤ x + n → D₀.col h0 x y = π (Num n δ t (k.Z n δ) (k.B σ) (k.A σ) x y % 3)) ∧ D.col h0 (a + 1) (a + 3) = π p := by
  have d1 : 2 ≤ δ := by omega
  have d2 : 2 * δ + 2 ≤ n := by omega
  obtain ⟨t₀, ht₀, hk⟩ := tdraw_complete hs (by omega) h0 S W
  -- the position with an even number of half turns
  obtain ⟨t, u, r, ht, hr, hu⟩ : ∃ t u r, (t = t₀ ∨ t = t₀ + n) ∧ r < n ∧ 2 * (a + 2) + t = 2 * u * n + r := by
    have e := Nat.div_add_mod (2 * (a + 2) + t₀) n
    have hr := Nat.mod_lt (2 * (a + 2) + t₀) h0
    generalize (2 * (a + 2) + t₀) / n = q at e
    generalize (2 * (a + 2) + t₀) % n = r at e hr
    obtain ⟨u, hu⟩ : ∃ u, q = 2 * u ∨ q = 2 * u + 1 := ⟨q / 2, by omega⟩
    rcases hu with rfl | rfl
    · exact ⟨t₀, u, r, Or.inl rfl, hr, by rw [Nat.mul_comm (2 * u) n]; omega⟩
    · exact ⟨t₀ + n, u + 1, r, Or.inr rfl, hr, by rw [Nat.mul_comm (2 * (u + 1)) n, Nat.mul_add 2 u 1, Nat.mul_add n]; rw [Nat.mul_add n] at e; omega⟩
  obtain ⟨k, k1, k2⟩ := hk t ht
  have ht' : t < 2 * n := by omega
  obtain ⟨π, hπ, H⟩ := SamePages.perm h0 d1 d2 ht' k2
  obtain ⟨p, hp, hp2⟩ := hπ.surj (D.col_lt h0 (a + 1) (a + 3))
  have V := tcode_valid d1 d2 k1 σ
  have I := tcode_begins d1 d2 k1 σ
  have col : ∀ j, 2 ≤ j → j + 2 ≤ n → loc n δ (k.Z n δ) (k.B σ) (k.A σ) r j < 3 ∧ D.col h0 (a + 2) (a + 2 + j) = π (loc n δ (k.Z n δ) (k.B σ) (k.A σ) r j) := fun j j1 j2 =>
    ⟨loc_lt _ _ _ _ _ _ _, by rw [g1 j j1 j2, H _ _ (by omega) (by omega), Num_loc _ _ _ hu hr j2]⟩
  obtain ⟨le, ge⟩ := poles h0 hm (by omega) C hπ hp hp2.symm col
  have t1 : p ≠ nbl n δ (k.Z n δ) (k.B σ) (k.A σ) r := fun e => h (Or.inl (by rw [g2, H _ _ (by omega) (by omega), Num_nbl _ _ _ d1 d2 hu hr, ← e, hp2]))
  have t2 : p ≠ nbr n δ (k.Z n δ) (k.B σ) (k.A σ) r := fun e => h (Or.inr (by rw [g3, H _ _ (by omega) (by omega), Num_nbr _ _ _ (by omega) hu hr, ← e, hp2]))
  rcases hs with ⟨rfl, hn, rfl⟩ | ⟨rfl, hn, rfl⟩
  · obtain ⟨y, y1, y2⟩ := stray_true hm hn V hr (by
      obtain ⟨y, y1, y2, y3, y4⟩ := I.right
      exact ⟨y, y1, y2, by rw [Nat.mul_assoc] at hu; omega, y4⟩) (fun _ _ _ => rfl) hp le ge t1 t2
    exact ⟨rfl, t, u, k, y, p, π, ht', k1, k2, by rw [hu, y1], y2, hπ, H, hp2.symm⟩
  · exact absurd (stray_false hm hn V hr (fun _ _ _ => rfl) hp le t1 t2) id
end
end KPageCrossing
