import KPageCrossing.ThreeSets
/-! Three pages: when two drawings that are given by three sets of lengths have the same pages. -/
namespace KPageCrossing

/-- the sets contain the same lengths that are possible in the three classes -/
structure Agree (n δ t : Nat) (X Y W X' Y' W' : Nat → Bool) : Prop where
  x : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → X x = X' x
  y : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → Y y = Y' y
  w : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → W w = W' w

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 3 ≤ m)
include hs hm
omit hm in
theorem Good3.valid {t : Nat} {X Y W : Nat → Bool} (G : Good3 n δ t X Y W) : Valid n δ σ (fun x => !X x) (eB σ Y W) (eA σ Y W) := by
  refine ⟨fun x y c h => ?_, fun y w c h => ?_, fun x w c h => ?_⟩ <;> cases σ <;> simp [eA, eB] at h
  · exact G.xw x y c h.1 h.2
  · exact G.xy x y c h.1 h.2
  · exact G.yw w y c.comm h.2 h.1
  · exact G.yw y w c h.1 h.2
  · exact G.xy x w c h.2 h.1
  · exact G.xw x w c h.2 h.1
theorem Good3.begins {t : Nat} {X Y W : Nat → Bool} (G : Good3 n δ t X Y W) : Begins n δ t (fun x => !X x) (eB σ Y W) (eA σ Y W) := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  obtain ⟨y, y1, y2, y3, y4⟩ := G.ne
  have hW : W y = false := by
    cases h : W y
    · rfl
    · exfalso
      rcases near h1 h2 y1 y2 y1 y2 (by omega) (by omega) with c | ⟨x, c, _⟩
      · exact G.yw y y c y4 h
      · cases h3 : X x
        · exact G.xw x y c h3 h
        · exact G.xy x y c h3 y4
  obtain ⟨x, c⟩ := exists_cross h1 h2 y1 y2
  refine ⟨⟨x, by unfold Cr at c; omega, by unfold Cr at c; omega, by unfold Cr at c; omega, ?_⟩, ⟨y, y1, y2, y3, ?_⟩, ⟨y, y1, y2, y3, ?_⟩⟩
  · cases h : X x
    · rfl
    · exact absurd (G.xy x y c h y4) id
  · cases σ <;> simp [eB, y4, hW]
  · cases σ <;> simp [eA, y4, hW]
/-- two drawings with the same pages -/
theorem draw4_same {t t' : Nat} (ht : t < 2 * n) (ht' : t' < 2 * n) {X Y W X' Y' W' : Nat → Bool} (G : Good3 n δ t X Y W) (G' : Good3 n δ t' X' Y' W') :
    SamePages (draw4 n δ σ t X Y W) (draw4 n δ σ t' X' Y' W') ↔ (t = t' ∧ Agree n δ t X Y W X' Y' W') ∨ ((t' = t + n ∨ t = t' + n) ∧ Agree n δ t X Y W (fun x => X' (n - x)) (fun y => Y' (n - y)) fun w => W' (n - w)) := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  constructor
  · intro h
    obtain ⟨q, q', h3, h4, h5, h6⟩ := draw3_same hs (by omega) ht ht' (G.valid hs) (G'.valid hs) (G.begins hs hm) (G'.begins hs hm) h
    -- the three sets
    have key : ∀ f : Nat → Nat, (∀ z, z ≤ n → lam n (q + q') z = f z) → Agree n δ t X Y W (fun x => X' (f x)) (fun y => Y' (f y)) fun w => W' (f w) := by
      intro f hf
      refine ⟨fun x x1 x2 x3 => ?_, fun y y1 y2 y3 => ?_, fun w w1 w2 w3 => ?_⟩
      · have := h4 x x1 x2 x3
        rw [hf x (by omega)] at this
        exact Bool.not_inj this
      · have a1 := h5 y y1 y2 y3
        have a2 := h6 y y1 y2 y3
        rw [hf y (by omega)] at a1 a2
        cases σ
        · exact a2
        · exact a1
      · have a1 := h5 w w1 w2 w3
        have a2 := h6 w w1 w2 w3
        rw [hf w (by omega)] at a1 a2
        cases σ
        · exact Bool.not_inj a1
        · exact Bool.not_inj a2
    have c := mul_tri q q' n
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ | c | ⟨c1, c2⟩ | c
    · exact Or.inl ⟨by omega, key id fun z _ => ite_eq_left (by omega)⟩
    · exact Or.inr ⟨Or.inl (by omega), key (fun z => n - z) fun z _ => ite_eq_right (by omega)⟩
    · omega
    · exact Or.inr ⟨Or.inr (by omega), key (fun z => n - z) fun z _ => ite_eq_right (by omega)⟩
    · omega
  · rintro (⟨rfl, A⟩ | ⟨rfl | rfl, A⟩)
    · exact draw4_ext h1 h2 σ A.x A.y A.w
    · exact (draw4_ext h1 h2 σ A.x A.y A.w).trans (draw4_half h1 h2 σ t X' Y' W').symm
    · refine (draw4_half h1 h2 σ t' X Y W).trans (draw4_ext h1 h2 σ (fun x a b c => ?_) (fun x a b c => ?_) fun x a b c => ?_)
      · have := A.x (n - x) (by omega) (by omega) (by omega)
        rwa [show n - (n - x) = x by omega] at this
      · have := A.y (n - x) (by omega) (by omega) (by omega)
        rwa [show n - (n - x) = x by omega] at this
      · have := A.w (n - x) (by omega) (by omega) (by omega)
        rwa [show n - (n - x) = x by omega] at this
/-- the change of the position in the following theorem -/
def jump (n δ : Nat) (σ : Bool) : Nat := if σ then δ else 2 * n - δ
/-- another choice of the three classes, if `Y` is empty -/
theorem draw4_next {t : Nat} (ht : t < 2 * n) (X W : Nat → Bool) : ∃ t', t' < 2 * n ∧ (t' = t + jump n δ σ ∨ t' + 2 * n = t + jump n δ σ) ∧ SamePages (draw4 n δ σ t X none3 W) (draw4 n δ σ t' W (fun x => !X x) none3) := by
  have h0 : 0 < n := by omega
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  rcases hs with ⟨rfl, hn, hd⟩ | ⟨rfl, hn, hd⟩
  · have key : ∀ t, SamePages (draw4 n δ true t X none3 W) (draw4 n δ true (t + δ) W (fun x => !X x) none3) := fun t => by
      refine same_shift h0 2 fun x y a1 a2 => ?_
      have e : ∀ a b : Nat, b = a + 1 → a % 3 = (b % 3 + 2) % 3 := fun a b h => by omega
      unfold draw4
      rw [draw3_col h0 h1 h2 a1 a2, draw3_col h0 h1 h2 a1 a2]
      exact e _ _ (Num_next_true h1 h2 (Z := fun x => !X x) (A := fun w => !W w) (by omega) t a1 a2)
    show ∃ t', t' < 2 * n ∧ (t' = t + δ ∨ t' + 2 * n = t + δ) ∧ _
    rcases Nat.lt_or_ge (t + δ) (2 * n) with h | h
    · exact ⟨t + δ, h, Or.inl rfl, key t⟩
    · refine ⟨t + δ - 2 * n, by omega, Or.inr (by omega), (key t).trans ?_⟩
      have := draw4_full (n := n) h1 h2 true (t + δ - 2 * n) W (fun x => !X x) none3
      rwa [show t + δ - 2 * n + 2 * n = t + δ by omega] at this
  · have key : ∀ t, SamePages (draw4 n δ false (t + δ) X none3 W) (draw4 n δ false t W (fun x => !X x) none3) := fun t => by
      refine same_shift h0 1 fun x y a1 a2 => ?_
      have e : ∀ a b : Nat, a = b + 1 → a % 3 = (b % 3 + 1) % 3 := fun a b h => by omega
      unfold draw4
      rw [draw3_col h0 h1 h2 a1 a2, draw3_col h0 h1 h2 a1 a2]
      exact e _ _ (Num_next_false h1 h2 (Z := fun x => !X x) (B := fun w => !W w) (by omega) t a1 a2)
    show ∃ t', t' < 2 * n ∧ (t' = t + (2 * n - δ) ∨ t' + 2 * n = t + (2 * n - δ)) ∧ _
    rcases Nat.lt_or_ge t δ with h | h
    · refine ⟨t + 2 * n - δ, by omega, Or.inl (by omega), ?_⟩
      have := key (t + 2 * n - δ)
      rw [show t + 2 * n - δ + δ = t + 2 * n by omega] at this
      exact (draw4_full h1 h2 false t X none3 W).symm.trans this
    · refine ⟨t - δ, by omega, Or.inr (by omega), ?_⟩
      have := key (t - δ)
      rwa [show t - δ + δ = t by omega] at this
end
end KPageCrossing
