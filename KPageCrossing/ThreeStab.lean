import KPageCrossing.ThreeSym
/-! Three pages: the number of the rotations and reflections that do not change a sorted drawing. -/
namespace KPageCrossing

/-- exactly one solution of an equation modulo `n` -/
theorem cntN_unique {n : Nat} {Q : Nat → Prop} (h : ∃ a, a < n ∧ ∀ b, b < n → (Q b ↔ b = a)) : cntN n Q = 1 := by
  obtain ⟨a, h1, h2⟩ := h
  exact cntN_one h1 h2
def inY (k : TCode) (y : Nat) : Bool := decide (y ∈ k.Y)
def inW (k : TCode) (w : Nat) : Bool := decide (w ∈ k.W)
theorem tdraw_eq (n δ : Nat) (σ : Bool) (t : Nat) (k : TCode) : tdraw n δ σ t k = draw4 n δ σ t (k.X n δ) (inY k) (inW k) := rfl
section
variable {n δ : Nat} (h1 : 2 ≤ δ) (h2 : 2 * δ + 2 ≤ n) {t : Nat} {k : TCode} (hk : k ∈ tcodes n δ t)
include h1 h2 hk
theorem code_good : Good3 n δ t (k.X n δ) (inY k) (inW k) := by
  have V := tcode_valid h1 h2 hk true
  obtain ⟨a0, _⟩ := mem_tcodes.1 hk
  obtain ⟨a1, _⟩ := tcode_mem h1 h2 hk
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ a0
  have y1 := a1 y hy
  refine ⟨fun x y c a b => V.right x y c ⟨?_, b⟩, fun y w c a b => V.opposite y w c ⟨a, ?_⟩, fun x w c a b => V.left x w c ⟨?_, ?_⟩, ⟨y, y1.1, y1.2.1, y1.2.2, decide_eq_true hy⟩⟩
  · show (!k.X n δ x) = false; rw [a]; rfl
  · show (!inW k w) = false; rw [b]; rfl
  · show (!inW k w) = false; rw [b]; rfl
  · show (!k.X n δ x) = true; rw [a]; rfl
omit h1 h2 hk in
theorem X_nil {k : TCode} (h : k.W = []) (x : Nat) : k.X n δ x = decide (x ∈ k.S) := by
  unfold TCode.X; rw [h]
  show (_ || !true) = _
  simp
omit h1 h2 hk in
theorem inW_nil {k : TCode} (h : k.W = []) (w : Nat) : inW k w = false := by unfold inW; rw [h]; exact decide_eq_false List.not_mem_nil
theorem code_nil : k.W = [] ↔ ∀ w, 2 ≤ w → w + 2 ≤ n → (w + t + δ) % 2 = 0 → inW k w = false := by
  obtain ⟨_, a2, _⟩ := tcode_mem h1 h2 hk
  constructor
  · exact fun h w _ _ _ => inW_nil h w
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
    have b := a2 w hw
    have := h w b.1 b.2.1 b.2.2
    exact absurd hw (of_decide_eq_false this)
theorem code_cons (h : k.W ≠ []) : ∃ w, 2 ≤ w ∧ w + 2 ≤ n ∧ (w + t + δ) % 2 = 0 ∧ inW k w = true := by
  obtain ⟨_, a2, _⟩ := tcode_mem h1 h2 hk
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ h
  have b := a2 w hw
  exact ⟨w, b.1, b.2.1, b.2.2, decide_eq_true hw⟩
end

/-- the code does not change if we replace all lengths `l` by `n - l` -/
def HalfC (n : Nat) (k : TCode) : Prop := k.W = [] ∧ (∀ x, x ∈ k.S → n - x ∈ k.S) ∧ ∀ y, y ∈ k.Y → n - y ∈ k.Y
instance (n : Nat) (k : TCode) : Decidable (HalfC n k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- reflections, three divided classes -/
def MirrW (n δ t : Nat) (k : TCode) : Prop := k.W ≠ [] ∧ (∀ y, y ∈ lens n (t + δ) → (y ∈ k.Y ↔ n - y ∈ k.W)) ∧ ∀ x, x ∈ lens n t → k.X n δ x = !k.X n δ (n - x)
instance (n δ t : Nat) (k : TCode) : Decidable (MirrW n δ t k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- reflections, one divided class -/
def MirrY (n δ t : Nat) (k : TCode) : Prop := k.W = [] ∧ k.S = [] ∧ ∀ y, y ∈ lens n (t + δ) → (y ∈ k.Y ↔ ¬ n - y ∈ k.Y)
instance (n δ t : Nat) (k : TCode) : Decidable (MirrY n δ t k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- reflections for odd `n` -/
def MirrO (n δ t : Nat) (k : TCode) : Prop := k.W = [] ∧ (k.S = k.Y ∨ (k.S = [] ∧ k.Y = lens n (t + δ)))
instance (n δ t : Nat) (k : TCode) : Decidable (MirrO n δ t k) := inferInstanceAs (Decidable (_ ∧ (_ ∨ (_ ∧ _))))

section
variable {n δ m : Nat} {σ : Bool} (hs : (σ = true ∧ n = 3 * m + 1 ∧ δ = m) ∨ (σ = false ∧ n = 3 * m + 2 ∧ δ = m + 1)) (hm : 3 ≤ m) (h0 : 0 < n) {t : Nat} (ht : t < n) {k : TCode} (hk : k ∈ tcodes n δ t)
include hs hm ht hk
theorem rots_code : rots h0 (tdraw n δ σ t k) (tdraw n δ σ t k) = 1 + if n % 2 = 0 ∧ HalfC n k then 1 else 0 := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  have G := code_good h1 h2 hk
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tcode_mem h1 h2 hk
  obtain ⟨a0, _⟩ := mem_tcodes.1 hk
  have half : 2 * (n / 2) = n → (Agree n δ t (k.X n δ) (inY k) (inW k) (fun x => k.X n δ (n - x)) (fun y => inY k (n - y)) (fun w => inW k (n - w)) ↔ HalfC n k) := by
    intro hn
    constructor
    · intro A
      have hW : k.W = [] := by
        refine Classical.byContradiction fun h => ?_
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ h
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ a0
        have w1 := a2 w hw
        have y1 := a1 y hy
        have e := A.y y y1.1 y1.2.1 y1.2.2
        have hy' : n - y ∈ k.Y := of_decide_eq_true (e.symm.trans (decide_eq_true hy))
        have := a4 y w hy hw
        have := a4 (n - y) w hy' hw
        omega
      refine ⟨hW, fun x hx => ?_, fun y hy => ?_⟩
      · have b := a3 x hx
        have := A.x x b.1 b.2.1 b.2.2
        simp only [X_nil hW] at this
        exact of_decide_eq_true (this.symm.trans (decide_eq_true hx))
      · have b := a1 y hy
        exact of_decide_eq_true ((A.y y b.1 b.2.1 b.2.2).symm.trans (decide_eq_true hy))
    · rintro ⟨b1, b2, b3⟩
      refine ⟨fun x x1 x2 _ => ?_, fun y y1 y2 _ => ?_, fun w _ _ _ => ?_⟩
      · simp only [X_nil b1]
        refine decide_eq_decide.2 ⟨b2 x, fun h => ?_⟩
        have := b2 _ h
        rwa [show n - (n - x) = x by omega] at this
      · refine decide_eq_decide.2 ⟨b3 y, fun h => ?_⟩
        have := b3 _ h
        rwa [show n - (n - y) = y by omega] at this
      · rw [inW_nil b1, inW_nil b1]
  unfold rots
  rw [tdraw_eq, cntN_congr fun a ha => turn_sym hs hm h0 (show t < 2 * n by omega) G ha, cntN_or fun a _ h => by omega, cntN_one (a₀ := 0) h0 fun a _ => Iff.rfl]
  congr 1
  by_cases h : n % 2 = 0 ∧ HalfC n k
  · rw [ite_eq_left h]
    refine cntN_one (a₀ := n / 2) (by omega) fun a _ => ⟨fun h3 => by omega, fun h3 => ⟨by omega, (half (by omega)).2 h.2⟩⟩
  · rw [ite_eq_right h]
    refine cntN_zero fun a _ h3 => h ⟨by omega, (half (by omega)).1 h3.2⟩
theorem refs_code_odd (hn : n % 2 = 1) : refs h0 (tdraw n δ σ t k) (tdraw n δ σ t k) = if MirrO n δ t k then 1 else 0 := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  have ht' : t < 2 * n := by omega
  have G := code_good h1 h2 hk
  have J := jump_cases hs
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tcode_mem h1 h2 hk
  obtain ⟨b1, b2, b3, b4⟩ := mem_tcodes.1 hk
  have hl : lens n (t + δ) = lens n t := lens_congr (by omega)
  have mY : ∀ y, y ∈ k.Y → y ∈ lens n t := fun y hy => hl ▸ b2.subset hy
  unfold refs
  rw [tdraw_eq]
  by_cases hW : k.W = []
  · have hW' := (code_nil h1 h2 hk).1 hW
    have hX : ∀ x, k.X n δ x = decide (x ∈ k.S) := X_nil hW
    by_cases hS : k.S = []
    · have hX' : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → k.X n δ x = false := fun x _ _ _ => by rw [hX, hS]; exact decide_eq_false List.not_mem_nil
      by_cases hY : k.Y = lens n (t + δ)
      · have hY' : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → inY k y = true := fun y y1 y2 y3 => decide_eq_true (hY ▸ (mem_lens (by omega)).2 ⟨y1, y2, by omega⟩)
        rw [ite_eq_left ⟨hW, Or.inr ⟨hS, hY⟩⟩, cntN_congr fun s hs' => mirr_sym_none hs hm h0 ht' G hW' hX' hY' hs']
        refine cntN_unique ?_
        rcases (by omega : 2 * t + 1 ≤ n ∨ n < 2 * t + 1) with h | h
        · exact ⟨(n - 1) / 2 - t, by omega, fun s _ => by omega⟩
        · exact ⟨(3 * n - 1) / 2 - t, by omega, fun s _ => by omega⟩
      · rw [ite_eq_right fun h => h.2.elim (fun h => b1 (h.symm.trans hS)) fun h => hY h.2]
        have hY' : ∃ y, 2 ≤ y ∧ y + 2 ≤ n ∧ (y + t + δ) % 2 = 0 ∧ inY k y = false := by
          refine Classical.byContradiction fun h => hY (subl_ext (nodup_lens _ _) (mem_subl.2 b2) (mem_subl.2 (List.Sublist.refl _)) fun y hy => ⟨fun _ => hy, fun _ => ?_⟩)
          have c := (mem_lens (by omega)).1 hy
          cases h3 : inY k y
          · exact absurd ⟨y, c.1, c.2.1, by omega, h3⟩ h
          · exact of_decide_eq_true h3
        exact cntN_zero fun s hs' h => by
          obtain ⟨⟨c, c1, c2⟩, _⟩ := (mirr_sym_Y hs hm h0 ht' G hW' hX' hY' hs').1 h
          omega
    · have hX' : ∃ x, 2 ≤ x ∧ x + 2 ≤ n ∧ (x + t) % 2 = 0 ∧ k.X n δ x = true := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hS
        have c := a3 x hx
        exact ⟨x, c.1, c.2.1, c.2.2, by rw [hX]; exact decide_eq_true hx⟩
      rw [cntN_congr fun s hs' => mirr_sym_X hs hm h0 ht' G hW' hX' hs']
      by_cases hY : k.S = k.Y
      · rw [ite_eq_left ⟨hW, Or.inl hY⟩]
        have e : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → k.X n δ x = inY k x := fun x _ _ _ => by rw [hX, hY]; rfl
        refine cntN_unique ?_
        rcases J with ⟨J1, J2⟩ | ⟨J1, J2⟩
        · rcases (by omega : 2 * t ≤ δ ∨ (δ < 2 * t)) with h | h
          · exact ⟨δ / 2 - t, by omega, fun s _ => ⟨fun h => by omega, fun h => ⟨by omega, e⟩⟩⟩
          · exact ⟨δ / 2 + n - t, by omega, fun s _ => ⟨fun h => by omega, fun h => ⟨by omega, e⟩⟩⟩
        · rcases (by omega : 2 * t + δ ≤ 2 * n ∨ 2 * n < 2 * t + δ) with h | h
          · rcases (by omega : 0 < 2 * t + δ ∨ 2 * t + δ = 0) with h' | h'
            · exact ⟨n - δ / 2 - t, by omega, fun s _ => ⟨fun h => by omega, fun h => ⟨by omega, e⟩⟩⟩
            · omega
          · exact ⟨2 * n - δ / 2 - t, by omega, fun s _ => ⟨fun h => by omega, fun h => ⟨by omega, e⟩⟩⟩
      · rw [ite_eq_right fun h => h.2.elim hY fun h => hS h.1]
        refine cntN_zero fun s _ h => hY (subl_ext (nodup_lens n t) (mem_subl.2 (b4.trans List.filter_sublist)) (mem_subl.2 (hl ▸ b2)) fun x hx => ?_)
        have c := (mem_lens (by omega)).1 hx
        have := h.2 x c.1 c.2.1 c.2.2
        rw [hX] at this
        exact decide_eq_decide.1 this
  · rw [ite_eq_right fun h => hW h.1]
    exact cntN_zero fun s hs' h => by
      have := ((mirr_sym_W hs hm h0 ht' G (code_cons h1 h2 hk hW) hs').1 h).1
      omega
theorem refs_code_even (hn : n % 2 = 0) : refs h0 (tdraw n δ σ t k) (tdraw n δ σ t k) = (if MirrW n δ t k then 1 else 0) + if MirrY n δ t k then 1 else 0 := by
  have h1 : 2 ≤ δ := by omega
  have h2 : 2 * δ + 2 ≤ n := by omega
  have ht' : t < 2 * n := by omega
  have G := code_good h1 h2 hk
  have J := jump_cases hs
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tcode_mem h1 h2 hk
  obtain ⟨b1, b2, b3, b4⟩ := mem_tcodes.1 hk
  unfold refs
  rw [tdraw_eq]
  by_cases hW : k.W = []
  · have hW' := (code_nil h1 h2 hk).1 hW
    have hX : ∀ x, k.X n δ x = decide (x ∈ k.S) := X_nil hW
    rw [ite_eq_right (show ¬ MirrW n δ t k from fun h => h.1 hW), Nat.zero_add]
    by_cases hS : k.S = []
    · have hX' : ∀ x, 2 ≤ x → x + 2 ≤ n → (x + t) % 2 = 0 → k.X n δ x = false := fun x _ _ _ => by rw [hX, hS]; exact decide_eq_false List.not_mem_nil
      by_cases hY' : ∃ y, 2 ≤ y ∧ y + 2 ≤ n ∧ (y + t + δ) % 2 = 0 ∧ inY k y = false
      · rw [cntN_congr fun s hs' => mirr_sym_Y hs hm h0 ht' G hW' hX' hY' hs']
        have e : (∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → inY k y = !inY k (n - y)) ↔ ∀ y, y ∈ lens n (t + δ) → (y ∈ k.Y ↔ ¬ n - y ∈ k.Y) := by
          have e1 : ∀ y, (inY k y = !inY k (n - y)) ↔ (y ∈ k.Y ↔ ¬ n - y ∈ k.Y) := fun y => by
            unfold inY
            by_cases c1 : y ∈ k.Y <;> by_cases c2 : n - y ∈ k.Y <;> simp [c1, c2]
          constructor
          · intro h y hy
            have c := (mem_lens (by omega)).1 hy
            exact (e1 y).1 (h y c.1 c.2.1 (by omega))
          · intro h y y1 y2 y3
            exact (e1 y).2 (h y ((mem_lens (by omega)).2 ⟨y1, y2, by omega⟩))
        by_cases hY : ∀ y, y ∈ lens n (t + δ) → (y ∈ k.Y ↔ ¬ n - y ∈ k.Y)
        · rw [ite_eq_left (show MirrY n δ t k from ⟨hW, hS, hY⟩)]
          refine cntN_unique ?_
          have key : ∃ a, a < n ∧ ∀ s, s < n → ((∃ c, (c = 2 * s + 2 * t + n ∨ c = 2 * s + 2 * t + 3 * n) ∧ (c = 2 * jump n δ σ ∨ c = 2 * jump n δ σ + 2 * n ∨ c = 2 * jump n δ σ + 4 * n ∨ c = 2 * jump n δ σ + 6 * n)) ↔ s = a) := by
            generalize jump n δ σ = i at *
            obtain ⟨u, hu⟩ : ∃ u, n = 2 * u := ⟨n / 2, by omega⟩
            have red : ∀ s, (∃ c, (c = 2 * s + 2 * t + n ∨ c = 2 * s + 2 * t + 3 * n) ∧ (c = 2 * i ∨ c = 2 * i + 2 * n ∨ c = 2 * i + 4 * n ∨ c = 2 * i + 6 * n)) ↔
                (s + t + u = i ∨ s + t + u = i + n ∨ s + t + u = i + 2 * n ∨ s + t + u = i + 3 * n ∨ s + t + u + n = i) := fun s => by
              constructor
              · rintro ⟨c, c1, c2⟩; omega
              · rintro (h | h | h | h | h)
                · exact ⟨_, Or.inl rfl, by omega⟩
                · exact ⟨_, Or.inl rfl, by omega⟩
                · exact ⟨_, Or.inl rfl, by omega⟩
                · exact ⟨_, Or.inl rfl, by omega⟩
                · exact ⟨_, Or.inr rfl, by omega⟩
            simp only [red]
            clear red e hY hY' hX' hS hX hW' hW a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 G hk
            rcases (by omega : t + u ≤ i ∧ i < t + u + n ∨ t + u + n ≤ i ∨ i < t + u ∧ t + u ≤ i + n ∨ i + n < t + u) with h | h | h | h
            · exact ⟨i - t - u, by omega, fun s _ => by omega⟩
            · exact ⟨i - t - u - n, by omega, fun s _ => by omega⟩
            · exact ⟨i + n - t - u, by omega, fun s _ => by omega⟩
            · exact ⟨i + 2 * n - t - u, by omega, fun s _ => by omega⟩
          obtain ⟨a, h3, h4⟩ := key
          exact ⟨a, h3, fun s hs' => ⟨fun h => (h4 s hs').1 h.1, fun h => ⟨(h4 s hs').2 h, e.2 hY⟩⟩⟩
        · rw [ite_eq_right (show ¬ MirrY n δ t k from fun h => hY h.2.2)]
          exact cntN_zero fun s _ h => hY (e.1 h.2)
      · have hY'' : ∀ y, 2 ≤ y → y + 2 ≤ n → (y + t + δ) % 2 = 0 → inY k y = true := fun y y1 y2 y3 => by
          cases h3 : inY k y
          · exact absurd ⟨y, y1, y2, y3, h3⟩ hY'
          · rfl
        rw [ite_eq_right (show ¬ MirrY n δ t k from fun h => by
          have c := (mem_lens (n := n) (e := t + δ) (x := 2 + (t + δ) % 2) (by omega)).2 (by omega)
          have c1 := of_decide_eq_true (hY'' (2 + (t + δ) % 2) (by omega) (by omega) (by omega))
          exact (h.2.2 _ c).1 c1 (of_decide_eq_true (hY'' (n - (2 + (t + δ) % 2)) (by omega) (by omega) (by omega))))]
        exact cntN_zero fun s hs' h => by
          have := (mirr_sym_none hs hm h0 ht' G hW' hX' hY'' hs').1 h
          omega
    · have hX' : ∃ x, 2 ≤ x ∧ x + 2 ≤ n ∧ (x + t) % 2 = 0 ∧ k.X n δ x = true := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hS
        have c := a3 x hx
        exact ⟨x, c.1, c.2.1, c.2.2, by rw [hX]; exact decide_eq_true hx⟩
      rw [ite_eq_right (show ¬ MirrY n δ t k from fun h => hS h.2.1)]
      exact cntN_zero fun s hs' h => by
        have := ((mirr_sym_X hs hm h0 ht' G hW' hX' hs').1 h).1
        omega
  · rw [ite_eq_right (show ¬ MirrY n δ t k from fun h => hW h.1), Nat.add_zero, cntN_congr fun s hs' => mirr_sym_W hs hm h0 ht' G (code_cons h1 h2 hk hW) hs']
    have e : Agree n δ t (k.X n δ) (inY k) (inW k) (fun x => !k.X n δ (n - x)) (fun y => inW k (n - y)) (fun w => inY k (n - w)) ↔ MirrW n δ t k := by
      constructor
      · intro A
        refine ⟨hW, fun y hy => ?_, fun x hx => ?_⟩
        · have c := (mem_lens (by omega)).1 hy
          exact decide_eq_decide.1 (A.y y c.1 c.2.1 (by omega))
        · have c := (mem_lens (by omega)).1 hx
          exact A.x x c.1 c.2.1 c.2.2
      · rintro ⟨_, c1, c2⟩
        refine ⟨fun x x1 x2 x3 => c2 x ((mem_lens (by omega)).2 ⟨x1, x2, x3⟩), fun y y1 y2 y3 => decide_eq_decide.2 (c1 y ((mem_lens (by omega)).2 ⟨y1, y2, by omega⟩)), fun w w1 w2 w3 => decide_eq_decide.2 ?_⟩
        have := c1 (n - w) ((mem_lens (by omega)).2 ⟨by omega, by omega, by omega⟩)
        rw [show n - (n - w) = w by omega] at this
        exact this.symm
    simp only [e]
    by_cases h : MirrW n δ t k
    · rw [ite_eq_left h]
      refine cntN_unique ?_
      rcases (by omega : 2 * t ≤ n ∨ n < 2 * t) with h' | h'
      · exact ⟨n / 2 - t, by omega, fun s _ => ⟨fun h3 => by omega, fun h3 => ⟨by omega, h⟩⟩⟩
      · exact ⟨3 * n / 2 - t, by omega, fun s _ => ⟨fun h3 => by omega, fun h3 => ⟨by omega, h⟩⟩⟩
    · rw [ite_eq_right h]
      exact cntN_zero fun s _ h' => h h'.2
end
end KPageCrossing
