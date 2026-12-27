import KPageCrossing.Turn
/-! Drawings up to rotations and reflections: the number of orbits in a list of all drawings. -/
namespace KPageCrossing

/-- a map of the vertices that maps diagonals to diagonals -/
structure Dih (n : Nat) (σ : Fin n → Fin n) : Prop where
  diag : ∀ i j, 1 ≤ level n (σ i).val (σ j).val ↔ 1 ≤ level n i.val j.val
  surj : ∀ i, ∃ j, σ j = i

section
variable {n : Nat} (h0 : 0 < n)
theorem turn_turn (a b : Nat) (i : Fin n) : turn h0 b (turn h0 a i) = turn h0 (a + b) i := Fin.ext (by
  show ((i.val + a) % n + b) % n = (i.val + (a + b)) % n
  rw [Nat.mod_add_mod, Nat.add_assoc])
theorem turn_mirr (s b : Nat) (i : Fin n) : turn h0 b (mirr h0 s i) = mirr h0 (s + b) i := Fin.ext (by
  show ((s + (n - i.val)) % n + b) % n = (s + b + (n - i.val)) % n
  rw [Nat.mod_add_mod]; congr 1; omega)
theorem mirr_turn (s a : Nat) (i : Fin n) : mirr h0 s (turn h0 a i) = mirr h0 (s + (n - a % n)) i := Fin.ext (by
  show (s + (n - (i.val + a) % n)) % n = (s + (n - a % n) + (n - i.val)) % n
  refine cancel_mod (s := i.val + a % n) ?_
  have h1 := Nat.mod_lt (i.val + a) h0
  have h2 := Nat.mod_lt a h0
  have h3 := i.isLt
  rw [show s + (n - a % n) + (n - i.val) + (i.val + a % n) = s + n + n by omega, Nat.add_mod_right, Nat.add_mod_right, ← Nat.add_mod_mod, Nat.add_mod_mod i.val a n, Nat.add_assoc,
    show n - (i.val + a) % n + (i.val + a) % n = n by omega, Nat.add_mod_right])
theorem mirr_mirr (s s' : Nat) (i : Fin n) : mirr h0 s (mirr h0 s' i) = turn h0 (s + (n - s' % n)) i := Fin.ext (by
  show (s + (n - (s' + (n - i.val)) % n)) % n = (i.val + (s + (n - s' % n))) % n
  refine cancel_mod (s := s' % n + (n - i.val)) ?_
  have h1 := Nat.mod_lt (s' + (n - i.val)) h0
  have h2 := Nat.mod_lt s' h0
  have h3 := i.isLt
  rw [show i.val + (s + (n - s' % n)) + (s' % n + (n - i.val)) = s + n + n by omega, Nat.add_mod_right, Nat.add_mod_right, ← Nat.add_mod_mod, Nat.mod_add_mod s' n, Nat.add_assoc,
    show n - (s' + (n - i.val)) % n + (s' + (n - i.val)) % n = n by omega, Nat.add_mod_right])
theorem turn_per (a : Nat) : turn h0 (a + n) = turn h0 a := funext fun i => Fin.ext (by
  show (i.val + (a + n)) % n = (i.val + a) % n
  rw [← Nat.add_assoc, Nat.add_mod_right])
theorem mirr_per (s : Nat) : mirr h0 (s + n) = mirr h0 s := funext fun i => Fin.ext (by
  show (s + n + (n - i.val)) % n = (s + (n - i.val)) % n
  rw [Nat.add_right_comm, Nat.add_mod_right])
theorem turn_zero (i : Fin n) : turn h0 0 i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem turn_n (i : Fin n) : turn h0 n i = i := by
  have := congrFun (turn_per h0 0) i
  rw [Nat.zero_add] at this
  exact this.trans (turn_zero h0 i)
/-- the inverse maps -/
theorem turn_inv {a : Nat} (ha : a < n) (i : Fin n) : turn h0 a (turn h0 (n - a) i) = i := by rw [turn_turn, Nat.sub_add_cancel (Nat.le_of_lt ha), turn_n]
theorem turn_inv' {a : Nat} (ha : a < n) (i : Fin n) : turn h0 (n - a) (turn h0 a i) = i := by rw [turn_turn, Nat.add_sub_cancel' (Nat.le_of_lt ha), turn_n]
theorem mirr_inv (s : Nat) (i : Fin n) : mirr h0 (s % n) (mirr h0 (s % n) i) = i := by
  have := Nat.mod_lt s h0
  rw [mirr_mirr, Nat.mod_mod, show s % n + (n - s % n) = n by omega, turn_n]
theorem mirr_res (s : Nat) : mirr h0 s = mirr h0 (s % n) := funext fun i => Fin.ext (by
  show (s + (n - i.val)) % n = (s % n + (n - i.val)) % n
  rw [Nat.mod_add_mod])
theorem turn_dih (a : Nat) : Dih n (turn h0 a) where
  diag i j := by rw [show level n (turn h0 a i).val (turn h0 a j).val = level n i.val j.val from level_rotate i.isLt j.isLt]
  surj i := ⟨turn h0 (n - a % n) i, by
    have := Nat.mod_lt a h0
    refine Fin.ext ?_
    show ((i.val + (n - a % n)) % n + a) % n = i.val
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod, show i.val + (n - a % n) + a % n = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]⟩
theorem mirr_dih (s : Nat) : Dih n (mirr h0 s) where
  diag i j := by
    have e : ∀ i : Fin n, ((mirr h0 s i).val + i.val) % n = s % n := fun i => by
      show ((s + (n - i.val)) % n + i.val) % n = s % n
      rw [Nat.mod_add_mod, show s + (n - i.val) + i.val = s + n by have := i.isLt; omega, Nat.add_mod_right]
    rw [level_reflect i.isLt j.isLt (mirr h0 s i).isLt (mirr h0 s j).isLt (e i) (e j)]
  surj i := ⟨mirr h0 (s % n) i, by rw [mirr_res]; exact mirr_inv h0 s i⟩
end

/-! ## Drawings with the same pages -/
section
variable {n k : Nat} {D D' D'' : BookDrawing n k}
theorem SamePages.refl (D : BookDrawing n k) : SamePages D D := fun _ _ _ _ _ _ _ _ => Iff.rfl
theorem level_diag {i j : Nat} (hi : i < n) (hj : j < n) : 1 ≤ level n i j ↔ (i + 2 ≤ j ∧ j + 2 ≤ i + n) ∨ (j + 2 ≤ i ∧ i + 2 ≤ j + n) := by unfold level; omega
theorem samePages_iff : SamePages D D' ↔ ∀ i j x y : Fin n, 1 ≤ level n i.val j.val → 1 ≤ level n x.val y.val → (D.page i j = D.page x y ↔ D'.page i j = D'.page x y) := by
  constructor
  · intro h i j x y h1 h2
    rcases (level_diag i.isLt j.isLt).1 h1 with h1 | h1 <;> rcases (level_diag x.isLt y.isLt).1 h2 with h2 | h2
    · exact h i j x y h1.1 h1.2 h2.1 h2.2
    · rw [D.page_symm x y, D'.page_symm x y]; exact h i j y x h1.1 h1.2 h2.1 h2.2
    · rw [D.page_symm i j, D'.page_symm i j]; exact h j i x y h1.1 h1.2 h2.1 h2.2
    · rw [D.page_symm i j, D'.page_symm i j, D.page_symm x y, D'.page_symm x y]; exact h j i y x h1.1 h1.2 h2.1 h2.2
  · intro h i j x y h1 h2 h3 h4
    exact h i j x y ((level_diag i.isLt j.isLt).2 (Or.inl ⟨h1, h2⟩)) ((level_diag x.isLt y.isLt).2 (Or.inl ⟨h3, h4⟩))
theorem SamePages.pull {σ : Fin n → Fin n} (hσ : Dih n σ) (h : SamePages D D') : SamePages (D.pull σ) (D'.pull σ) :=
  samePages_iff.2 fun i j x y h1 h2 => samePages_iff.1 h (σ i) (σ j) (σ x) (σ y) ((hσ.diag i j).2 h1) ((hσ.diag x y).2 h2)
theorem SamePages.cancel {σ : Fin n → Fin n} (hσ : Dih n σ) (h : SamePages (D.pull σ) (D'.pull σ)) : SamePages D D' := by
  refine samePages_iff.2 fun i j x y h1 h2 => ?_
  obtain ⟨i, rfl⟩ := hσ.surj i
  obtain ⟨j, rfl⟩ := hσ.surj j
  obtain ⟨x, rfl⟩ := hσ.surj x
  obtain ⟨y, rfl⟩ := hσ.surj y
  exact samePages_iff.1 h i j x y ((hσ.diag i j).1 h1) ((hσ.diag x y).1 h2)
/-- symmetries of a drawing and maps to this drawing -/
theorem same_comp {σ τ : Fin n → Fin n} (hτ : Dih n τ) (h : SamePages D (D'.pull τ)) : SamePages D' (D'.pull σ) ↔ SamePages D (D'.pull fun i => σ (τ i)) :=
  ⟨fun h1 => h.trans (h1.pull hτ), fun h1 => SamePages.cancel hτ (h.symm.trans h1)⟩
theorem pull_id {σ τ : Fin n → Fin n} (h : ∀ i, σ (τ i) = i) : SamePages ((D.pull σ).pull τ) D := fun i j x y _ _ _ _ => by
  show D.page (σ (τ i)) (σ (τ j)) = D.page (σ (τ x)) (σ (τ y)) ↔ _
  rw [h, h, h, h]
end

/-! ## The number of maps from one drawing to another one -/
section
variable {n k : Nat} (h0 : 0 < n)
noncomputable def rots (D D' : BookDrawing n k) : Nat := cntN n fun a => SamePages D (D'.pull (turn h0 a))
noncomputable def refs (D D' : BookDrawing n k) : Nat := cntN n fun s => SamePages D (D'.pull (mirr h0 s))
theorem symm_turn {D D' : BookDrawing n k} {a : Nat} (ha : a < n) (h : SamePages D (D'.pull (turn h0 a))) : SamePages D' (D.pull (turn h0 (n - a))) :=
  (pull_id (turn_inv h0 ha)).symm.trans (h.pull (turn_dih h0 (n - a))).symm
theorem symm_mirr {D D' : BookDrawing n k} {s : Nat} (hs : s < n) (h : SamePages D (D'.pull (mirr h0 s))) : SamePages D' (D.pull (mirr h0 s)) := by
  refine (pull_id (σ := mirr h0 s) (τ := mirr h0 s) fun i => ?_).symm.trans (h.pull (mirr_dih h0 s)).symm
  have := mirr_inv h0 s i
  rwa [Nat.mod_eq_of_lt hs] at this
theorem maps_eq {D D' : BookDrawing n k} (h : rots h0 D D' + refs h0 D D' ≠ 0) : rots h0 D D' + refs h0 D D' = rots h0 D' D' + refs h0 D' D' := by
  have p1 : ∀ a, SamePages D (D'.pull (turn h0 (a + n))) ↔ SamePages D (D'.pull (turn h0 a)) := fun a => by rw [turn_per]
  have p2 : ∀ a, SamePages D (D'.pull (mirr h0 (a + n))) ↔ SamePages D (D'.pull (mirr h0 a)) := fun a => by rw [mirr_per]
  rcases (by omega : rots h0 D D' ≠ 0 ∨ refs h0 D D' ≠ 0) with h1 | h1
  · obtain ⟨a, ha, h2⟩ := cntN_pos.1 h1
    have e1 : rots h0 D' D' = rots h0 D D' := by
      unfold rots
      refine Eq.trans ?_ (cntN_turn p1 a)
      refine cntN_congr fun b _ => (same_comp (turn_dih h0 a) h2).trans ?_
      rw [show (fun i => turn h0 b (turn h0 a i)) = turn h0 (b + a) from funext fun i => by rw [turn_turn, Nat.add_comm]]
    have e2 : refs h0 D' D' = refs h0 D D' := by
      unfold refs
      refine Eq.trans ?_ (cntN_turn p2 (n - a % n))
      refine cntN_congr fun b _ => (same_comp (turn_dih h0 a) h2).trans ?_
      rw [show (fun i => mirr h0 b (turn h0 a i)) = mirr h0 (b + (n - a % n)) from funext fun i => mirr_turn h0 _ _ _]
    rw [e1, e2]
  · obtain ⟨s, hs, h2⟩ := cntN_pos.1 h1
    have e1 : rots h0 D' D' = refs h0 D D' := by
      unfold rots refs
      refine Eq.trans ?_ (cntN_turn p2 s)
      refine cntN_congr fun b _ => (same_comp (mirr_dih h0 s) h2).trans ?_
      rw [show (fun i => turn h0 b (mirr h0 s i)) = mirr h0 (b + s) from funext fun i => by rw [turn_mirr, Nat.add_comm]]
    have e2 : refs h0 D' D' = rots h0 D D' := by
      unfold rots refs
      refine Eq.trans ?_ (cntN_turn p1 (n - s % n))
      refine cntN_congr fun b _ => (same_comp (mirr_dih h0 s) h2).trans ?_
      rw [show (fun i => mirr h0 b (mirr h0 s i)) = turn h0 (b + (n - s % n)) from funext fun i => mirr_mirr h0 _ _ _]
    rw [e1, e2, Nat.add_comm]
end

/-! ## Orbits in a list of all drawings -/
section
variable {n k : Nat} (h0 : 0 < n) {G : BookDrawing n k → Prop} {L : List (BookDrawing n k)}
/-- `G` is a property of drawings that does not change under rotations and reflections, and `L` is a list of all drawings with this property. -/
theorem maps_total (g1 : ∀ D a, G D → G (D.pull (turn h0 a))) (g2 : ∀ D s, G D → G (D.pull (mirr h0 s))) (l1 : ∀ D, D ∈ L → G D) (l2 : L.Pairwise fun D D' => ¬ SamePages D D')
    (l3 : ∀ D, G D → ∃ D', D' ∈ L ∧ SamePages D D') {D : BookDrawing n k} (hD : D ∈ L) : (Sm L fun D' => rots h0 D D' + refs h0 D D') = 2 * n := by
  classical
  have one : ∀ {σ τ : Fin n → Fin n}, Dih n σ → (∀ i, τ (σ i) = i) → G (D.pull τ) → (Sm L fun D' => if SamePages D (D'.pull σ) then 1 else 0) = 1 := by
    intro σ τ h1 h2 h3
    obtain ⟨D', d1, d2⟩ := l3 _ h3
    have d3 : SamePages D (D'.pull σ) := (pull_id h2).symm.trans (d2.pull h1)
    rw [Sm_single (f := fun D' => if SamePages D (D'.pull σ) then 1 else 0) d1 ?_ (fun D'' _ h => ?_) (by rw [ite_eq_left d3]; decide), ite_eq_left d3]
    · refine l2.imp fun {A B} h => ?_
      by_cases h4 : SamePages D (A.pull σ)
      · right; exact ite_eq_right fun h5 => h (SamePages.cancel h1 (h4.symm.trans h5))
      · left; exact ite_eq_right h4
    · by_cases h4 : SamePages D (D''.pull σ)
      · rw [ite_eq_left h4, ite_eq_left d3]
      · exact absurd (ite_eq_right h4) h
  have e : ∀ Q : BookDrawing n k → Nat → Prop, (∀ a, a < n → (Sm L fun D' => if Q D' a then 1 else 0) = 1) → (Sm L fun D' => cntN n (Q D')) = n := by
    intro Q hQ
    have e1 : ∀ K, (Sm L fun D' => sumN K fun a => if Q D' a then 1 else 0) = sumN K fun a => Sm L fun D' => if Q D' a then 1 else 0 := by
      intro K
      induction K with
      | zero => exact Sm_zero L
      | succ K ih =>
        show (Sm L fun D' => (sumN K fun a => if Q D' a then 1 else 0) + if Q D' K then 1 else 0) = _
        rw [Sm_add, ih]; rfl
    show (Sm L fun D' => sumN n fun a => if Q D' a then 1 else 0) = n
    rw [e1, sumN_congr (G := fun _ => 1) hQ, sumN_const, Nat.mul_one]
  rw [Sm_add]
  unfold rots refs
  rw [e _ fun a ha => one (turn_dih h0 a) (turn_inv' h0 ha) (g1 D _ (l1 D hD)), e _ fun s hs => one (mirr_dih h0 s) (τ := mirr h0 s) (fun i => by
    have := mirr_inv h0 s i
    rwa [Nat.mod_eq_of_lt hs] at this) (g2 D _ (l1 D hD))]
  omega
theorem drawing_orbits (g1 : ∀ D a, G D → G (D.pull (turn h0 a))) (g2 : ∀ D s, G D → G (D.pull (mirr h0 s))) (l1 : ∀ D, D ∈ L → G D) (l2 : L.Pairwise fun D D' => ¬ SamePages D D')
    (l3 : ∀ D, G D → ∃ D', D' ∈ L ∧ SamePages D D') :
    ∃ R : List (BookDrawing n k), R.Sublist L ∧ R.Pairwise (fun D D' => rots h0 D D' + refs h0 D D' = 0) ∧ (∀ D, D ∈ L → ∃ D', D' ∈ R ∧ rots h0 D' D + refs h0 D' D ≠ 0) ∧ 2 * n * R.length = Sm L fun D => rots h0 D D + refs h0 D D := by
  have to : ∀ {D D' : BookDrawing n k}, rots h0 D D' + refs h0 D D' ≠ 0 ↔ (∃ a, a < n ∧ SamePages D (D'.pull (turn h0 a))) ∨ ∃ s, s < n ∧ SamePages D (D'.pull (mirr h0 s)) := by
    intro D D'
    have h1 : rots h0 D D' ≠ 0 ↔ _ := cntN_pos
    have h2 : refs h0 D D' ≠ 0 ↔ _ := cntN_pos
    rw [← h1, ← h2]; omega
  have id : ∀ D : BookDrawing n k, SamePages D (D.pull (turn h0 0)) := fun D i j x y _ _ _ _ => by
    show _ ↔ D.page (turn h0 0 i) (turn h0 0 j) = D.page (turn h0 0 x) (turn h0 0 y)
    rw [turn_zero, turn_zero, turn_zero, turn_zero]
  refine orbits (fun D hD => maps_total h0 g1 g2 l1 l2 l3 hD) (fun D D' _ _ h => maps_eq h0 h) (fun D _ => to.2 (Or.inl ⟨0, h0, id D⟩)) (fun D D' _ _ h => to.2 ?_) fun D D' D'' _ _ _ h h' => to.2 ?_
  · rcases to.1 h with ⟨a, ha, h1⟩ | ⟨s, hs, h1⟩
    · refine Or.inl ⟨(n - a) % n, Nat.mod_lt _ h0, ?_⟩
      have e : turn h0 ((n - a) % n) = turn h0 (n - a) := funext fun i => Fin.ext (Nat.add_mod_mod _ _ _)
      rw [e]; exact symm_turn h0 ha h1
    · exact Or.inr ⟨s, hs, symm_mirr h0 hs h1⟩
  · have m1 : ∀ a, turn h0 (a % n) = turn h0 a := fun a => funext fun i => Fin.ext (Nat.add_mod_mod _ _ _)
    rcases to.1 h with ⟨a, ha, h1⟩ | ⟨s, hs, h1⟩ <;> rcases to.1 h' with ⟨b, hb, h2⟩ | ⟨u, hu, h2⟩
    · refine Or.inl ⟨(a + b) % n, Nat.mod_lt _ h0, ?_⟩
      rw [m1, ← funext (turn_turn h0 a b)]; exact h1.trans (h2.pull (turn_dih h0 a))
    · refine Or.inr ⟨(u + (n - a % n)) % n, Nat.mod_lt _ h0, ?_⟩
      rw [← mirr_res, ← funext (mirr_turn h0 u a)]; exact h1.trans (h2.pull (turn_dih h0 a))
    · refine Or.inr ⟨(s + b) % n, Nat.mod_lt _ h0, ?_⟩
      rw [← mirr_res, ← funext (turn_mirr h0 s b)]; exact h1.trans (h2.pull (mirr_dih h0 s))
    · refine Or.inl ⟨(u + (n - s % n)) % n, Nat.mod_lt _ h0, ?_⟩
      rw [m1, ← funext (mirr_mirr h0 u s)]; exact h1.trans (h2.pull (mirr_dih h0 s))
end
end KPageCrossing
