import KPageCrossing.ThreeSets2
/-! Three pages: the rotations and reflections that do not change a sorted drawing. -/
namespace KPageCrossing

theorem jump_cases {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) : (n = 3 * δ + 1 ∧ jump n δ σ = δ) ∨ (n + 1 = 3 * δ ∧ jump n δ σ = 2 * n - δ) := by
  rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩
/-- the position after three changes -/
theorem turns_three {n δ J s t t₁ t₂ t₃ t' : Nat} (hJ : (n = 3 * δ + 1 ∧ J = δ) ∨ (n + 1 = 3 * δ ∧ J = 2 * n - δ)) (h1 : s < n) (h2 : t < 2 * n) (h3 : t₃ < 2 * n) (h4 : t' < 2 * n)
    (h5 : 2 * s + t + t₁ = 0 ∨ 2 * s + t + t₁ = 2 * n ∨ 2 * s + t + t₁ = 4 * n) (h6 : t₂ = t₁ + J ∨ t₂ + 2 * n = t₁ + J) (h7 : t₃ = t₂ + J ∨ t₃ + 2 * n = t₂ + J) (h8 : t' = t₃ + J ∨ t' + 2 * n = t₃ + J) :
    (t = t' ∨ (t' = t + n ∨ t = t' + n)) ↔ 2 * s + 2 * t + 1 = n ∨ 2 * s + 2 * t + 1 = 2 * n ∨ 2 * s + 2 * t + 1 = 3 * n ∨ 2 * s + 2 * t + 1 = 4 * n ∨ 2 * s + 2 * t + 1 = 5 * n := by
  -- all changes together
  have h9 : t' = t₁ + 3 * J ∨ t' + 2 * n = t₁ + 3 * J ∨ t' + 4 * n = t₁ + 3 * J ∨ t' + 6 * n = t₁ + 3 * J := by omega
  clear h6 h7 h8 h3
  rcases hJ with ⟨h10, rfl⟩ | ⟨h10, rfl⟩ <;> rcases h5 with h5 | h5 | h5 <;> rcases h9 with h9 | h9 | h9 | h9 <;> constructor <;> intro h <;> omega
section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 3 ≤ m) (h0 : 0 < n) {t : Nat} (ht : t < 2 * n) {X Y W : Nat → Bool} (G : Good3 n δ t X Y W)
include hs hm ht G
theorem turn_sym {a : Nat} (ha : a < n) : SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (turn h0 a)) ↔ a = 0 ∨ (2 * a = n ∧ Agree n δ t X Y W (fun x => X (n - x)) (fun y => Y (n - y)) fun w => W (n - w)) := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  obtain ⟨T, T1, T2, T3⟩ : ∃ T, T < 2 * n ∧ (T = t + 2 * a ∨ T + 2 * n = t + 2 * a) ∧ SamePages ((draw4 n δ σ t X Y W).pull (turn h0 a)) (draw4 n δ σ T X Y W) := by
    have key := draw4_turn h0 h1 h2 σ t a X Y W
    rcases Nat.lt_or_ge (t + 2 * a) (2 * n) with h | h
    · exact ⟨_, h, Or.inl rfl, key⟩
    · refine ⟨t + 2 * a - 2 * n, by omega, Or.inr (by omega), key.trans ?_⟩
      have := draw4_full (n := n) h1 h2 σ (t + 2 * a - 2 * n) X Y W
      rwa [show t + 2 * a - 2 * n + 2 * n = t + 2 * a by omega] at this
  have G' : Good3 n δ T X Y W := ⟨G.xy, G.yw, G.xw, by obtain ⟨y, y1, y2, y3, y4⟩ := G.ne; exact ⟨y, y1, y2, by omega, y4⟩⟩
  have e : SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (turn h0 a)) ↔ SamePages (draw4 n δ σ t X Y W) (draw4 n δ σ T X Y W) := ⟨fun h => h.trans T3, fun h => h.trans T3.symm⟩
  rw [e, draw4_same hs hm ht T1 G G']
  constructor
  · rintro (⟨h, _⟩ | ⟨h, A⟩)
    · left; omega
    · right; exact ⟨by omega, A⟩
  · rintro (h | ⟨h, A⟩)
    · left; exact ⟨by omega, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
    · right; exact ⟨by omega, A⟩
omit ht G hs hm in
theorem mirr_pos (ht : t < 2 * n) {s : Nat} (hs : s < n) : ∃ t' j, t' < 2 * n ∧ 2 * s + t + t' = 2 * j * n ∧ (2 * s + t + t' = 0 ∨ 2 * s + t + t' = 2 * n ∨ 2 * s + t + t' = 4 * n) := by
  rcases (by omega : 2 * s + t = 0 ∨ (0 < 2 * s + t ∧ 2 * s + t ≤ 2 * n) ∨ 2 * n < 2 * s + t) with h | h | h
  · exact ⟨0, 0, by omega, by omega, by omega⟩
  · exact ⟨2 * n - (2 * s + t), 1, by omega, by omega, by omega⟩
  · exact ⟨4 * n - (2 * s + t), 2, by omega, by omega, by omega⟩
/-- reflections, if all three classes are divided -/
theorem mirr_sym_W (hW : ∃ w, 2 ≤ w ∧ w + 2 ≤ n ∧ (w + t + δ) % 2 = 0 ∧ W w = true) {s : Nat} (hs' : s < n) : SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔
    (2 * s + 2 * t = n ∨ 2 * s + 2 * t = 3 * n ∨ 2 * s + 2 * t = 5 * n) ∧ Agree n δ t X Y W (fun x => !X (n - x)) (fun y => W (n - y)) fun w => Y (n - w) := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  obtain ⟨t', j, t1, t2, t3⟩ := mirr_pos (t := t) ht hs'
  have T := draw4_mirr h0 h1 h2 σ t2 X Y W
  have G' : Good3 n δ t' (fun x => !X x) W Y := by
    refine ⟨fun x y c a b => ?_, fun y w c a b => G.yw w y c.comm b a, fun x w c a b => ?_, ?_⟩
    · exact G.xw x y c (by simpa using a) b
    · exact G.xy x w c (by simpa using a) b
    · obtain ⟨w, w1, w2, w3, w4⟩ := hW
      exact ⟨w, w1, w2, by omega, w4⟩
  have e : SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔ SamePages (draw4 n δ σ t X Y W) (draw4 n δ σ t' (fun x => !X x) W Y) := ⟨fun h => h.trans T, fun h => h.trans T.symm⟩
  rw [e, draw4_same hs hm ht t1 G G']
  constructor
  · rintro (⟨h, A⟩ | ⟨h, A⟩)
    · have := A.x (2 + t % 2) (by omega) (by omega) (by omega)
      cases h3 : X (2 + t % 2) <;> rw [h3] at this <;> exact absurd this (by decide)
    · exact ⟨by omega, A⟩
  · rintro ⟨h, A⟩
    exact Or.inr ⟨by omega, A⟩
omit G in
/-- the first step for reflections, if the set `W` is empty -/
theorem mirr_step (hW : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → W w = false) {s : Nat} (hs' : s < n) :
    ∃ t', t' < 2 * n ∧ (∃ t₁, (2 * s + t + t₁ = 0 ∨ 2 * s + t + t₁ = 2 * n ∨ 2 * s + t + t₁ = 4 * n) ∧ (t' = t₁ + jump n δ σ ∨ t' + 2 * n = t₁ + jump n δ σ)) ∧ SamePages ((draw4 n δ σ t X Y W).pull (mirr h0 s)) (draw4 n δ σ t' Y X none3) := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  obtain ⟨t₁, j, t1, t2, t3⟩ := mirr_pos (t := t) ht hs'
  have T := draw4_mirr h0 h1 h2 σ t2 X Y W
  obtain ⟨t', t4, t5, t6⟩ := draw4_next hs hm t1 (fun x => !X x) Y
  refine ⟨t', t4, ⟨t₁, t3, t5⟩, T.trans ((draw4_ext h1 h2 σ (fun _ _ _ _ => rfl) (fun y y1 y2 y3 => hW y y1 y2 (by omega)) fun _ _ _ _ => rfl).trans (t6.trans ?_))⟩
  exact draw4_ext h1 h2 σ (fun _ _ _ _ => rfl) (fun y _ _ _ => Bool.not_not _) fun _ _ _ _ => rfl
/-- reflections, if two classes are divided -/
theorem mirr_sym_X (hW : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → W w = false) (hX : ∃ x, 2 ≤ x ∧ x + 2 ≤ n ∧ (x + t) % 2 = 0 ∧ X x = true) {s : Nat} (hs' : s < n) :
    SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔
    (2 * s + 2 * t = jump n δ σ ∨ 2 * s + 2 * t = jump n δ σ + 2 * n ∨ 2 * s + 2 * t = jump n δ σ + 4 * n) ∧ ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → X x = Y x := by
  have J := jump_cases hs
  obtain ⟨t', t1, ⟨t₁, t2, t3⟩, T⟩ := mirr_step hs hm h0 ht (X := X) (Y := Y) hW hs'
  have G' : Good3 n δ t' Y X none3 := by
    refine ⟨fun x y c a b => G.xy y x c.comm b a, fun y w c a b => absurd b Bool.false_ne_true, fun x w c a b => absurd b Bool.false_ne_true, ?_⟩
    obtain ⟨x, x1, x2, x3, x4⟩ := hX
    exact ⟨x, x1, x2, by omega, x4⟩
  have e : SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔ SamePages (draw4 n δ σ t X Y W) (draw4 n δ σ t' Y X none3) := ⟨fun h => h.trans T, fun h => h.trans T.symm⟩
  rw [e, draw4_same hs hm ht t1 G G']
  constructor
  · rintro (⟨h, A⟩ | ⟨h, A⟩)
    · exact ⟨by omega, A.x⟩
    · omega
  · rintro ⟨h, A⟩
    refine Or.inl ⟨by omega, A, fun y y1 y2 y3 => (A y y1 y2 (by omega)).symm, hW⟩
omit G in
/-- the second step for reflections, if the sets `W` and `X` are empty -/
theorem mirr_step2 (hW : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → W w = false) (hX : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → X x = false) {s : Nat} (hs' : s < n) :
    ∃ t', t' < 2 * n ∧ (∃ t₁ t₂, (2 * s + t + t₁ = 0 ∨ 2 * s + t + t₁ = 2 * n ∨ 2 * s + t + t₁ = 4 * n) ∧ (t₂ = t₁ + jump n δ σ ∨ t₂ + 2 * n = t₁ + jump n δ σ) ∧ (t' = t₂ + jump n δ σ ∨ t' + 2 * n = t₂ + jump n δ σ)) ∧
      SamePages ((draw4 n δ σ t X Y W).pull (mirr h0 s)) (draw4 n δ σ t' none3 (fun y => !Y y) none3) := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  have J := jump_cases hs
  obtain ⟨t₂, t1, ⟨t₁, t2, t3⟩, T⟩ := mirr_step hs hm h0 ht (X := X) (Y := Y) hW hs'
  obtain ⟨t', t4, t5, t6⟩ := draw4_next hs hm t1 Y none3
  exact ⟨t', t4, ⟨t₁, t₂, t2, t3, t5⟩, T.trans ((draw4_ext h1 h2 σ (fun _ _ _ _ => rfl) (fun y y1 y2 y3 => hX y y1 y2 (by omega)) fun _ _ _ _ => rfl).trans t6)⟩
/-- reflections, if one class is divided -/
theorem mirr_sym_Y (hW : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → W w = false) (hX : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → X x = false) (hY : ∃ y, 2 ≤ y ∧ y + 2 ≤ n ∧ (y + t + δ) % 2 = 0 ∧ Y y = false) {s : Nat} (hs' : s < n) :
    SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔
    (∃ c, (c = 2 * s + 2 * t + n ∨ c = 2 * s + 2 * t + 3 * n) ∧ (c = 2 * jump n δ σ ∨ c = 2 * jump n δ σ + 2 * n ∨ c = 2 * jump n δ σ + 4 * n ∨ c = 2 * jump n δ σ + 6 * n)) ∧ ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → Y y = !Y (n - y) := by
  have J := jump_cases hs
  obtain ⟨t', t1, ⟨t₁, t₂, t2, t3, t4⟩, T⟩ := mirr_step2 hs hm h0 ht (Y := Y) hW hX hs'
  have G' : Good3 n δ t' none3 (fun y => !Y y) none3 := by
    refine ⟨fun x y c a b => absurd a Bool.false_ne_true, fun y w c a b => absurd b Bool.false_ne_true, fun x w c a b => absurd b Bool.false_ne_true, ?_⟩
    obtain ⟨y, y1, y2, y3, y4⟩ := hY
    exact ⟨y, y1, y2, by omega, by rw [y4]; rfl⟩
  have e : SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔ SamePages (draw4 n δ σ t X Y W) (draw4 n δ σ t' none3 (fun y => !Y y) none3) := ⟨fun h => h.trans T, fun h => h.trans T.symm⟩
  rw [e, draw4_same hs hm ht t1 G G']
  constructor
  · rintro (⟨h, A⟩ | ⟨h, A⟩)
    · obtain ⟨y, y1, y2, y3, y4⟩ := hY
      have := A.y y y1 y2 y3
      rw [y4] at this; exact absurd this (by decide)
    · refine ⟨?_, A.y⟩
      rcases (by omega : 2 * n ≤ 2 * s + 2 * t + 3 * n ∧ (2 * s + 2 * t + n = 2 * jump n δ σ ∨ 2 * s + 2 * t + n = 2 * jump n δ σ + 2 * n ∨ 2 * s + 2 * t + n = 2 * jump n δ σ + 4 * n ∨ 2 * s + 2 * t + n = 2 * jump n δ σ + 6 * n ∨ 2 * s + 2 * t + 3 * n = 2 * jump n δ σ)) with ⟨_, h | h | h | h | h⟩
      · exact ⟨_, Or.inl rfl, Or.inl h⟩
      · exact ⟨_, Or.inl rfl, Or.inr (Or.inl h)⟩
      · exact ⟨_, Or.inl rfl, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨_, Or.inl rfl, Or.inr (Or.inr (Or.inr h))⟩
      · exact ⟨_, Or.inr rfl, Or.inl h⟩
  · rintro ⟨⟨c, h, h'⟩, A⟩
    exact Or.inr ⟨by omega, hX, A, hW⟩
/-- reflections, if no class is divided -/
theorem mirr_sym_none (hW : ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → W w = false) (hX : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → X x = false) (hY : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → Y y = true) {s : Nat} (hs' : s < n) :
    SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔ 2 * s + 2 * t + 1 = n ∨ 2 * s + 2 * t + 1 = 2 * n ∨ 2 * s + 2 * t + 1 = 3 * n ∨ 2 * s + 2 * t + 1 = 4 * n ∨ 2 * s + 2 * t + 1 = 5 * n := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  have J := jump_cases hs
  obtain ⟨t₃, t1, ⟨t₁, t₂, t2, t3, t4⟩, T⟩ := mirr_step2 hs hm h0 ht (Y := Y) hW hX hs'
  obtain ⟨t', t5, t6, t7⟩ := draw4_next hs hm t1 none3 none3
  have T := T.trans ((draw4_ext h1 h2 σ (fun _ _ _ _ => rfl) (fun y y1 y2 y3 => by rw [hY y y1 y2 (by omega)]; rfl) fun _ _ _ _ => rfl).trans t7)
  have G' : Good3 n δ t' none3 (fun x => !none3 x) none3 :=
    ⟨fun x y c a b => absurd a Bool.false_ne_true, fun y w c a b => absurd b Bool.false_ne_true, fun x w c a b => absurd b Bool.false_ne_true, ⟨2 + (t' + δ) % 2, by omega, by omega, by omega, rfl⟩⟩
  have e : SamePages (draw4 n δ σ t X Y W) ((draw4 n δ σ t X Y W).pull (mirr h0 s)) ↔ SamePages (draw4 n δ σ t X Y W) (draw4 n δ σ t' none3 (fun x => !none3 x) none3) := ⟨fun h => h.trans T, fun h => h.trans T.symm⟩
  rw [e, draw4_same hs hm ht t5 G G']
  have key := turns_three J hs' ht t1 t5 t2 t3 t4 t6
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact key.1 (Or.inl h)
    · exact key.1 (Or.inr h)
  · intro h
    rcases key.2 h with h' | h'
    · exact Or.inl ⟨h', hX, hY, hW⟩
    · exact Or.inr ⟨h', hX, hY, hW⟩
end
end KPageCrossing
