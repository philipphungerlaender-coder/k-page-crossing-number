import KPageCrossing.Sublists
/-! The number of orbits of a finite group, counted with the stabilizers. -/
namespace KPageCrossing

section
variable {β : Type}
/-- a sum with only one summand that is not zero -/
theorem Sm_single {f : β → Nat} {x : β} : ∀ {L : List β}, x ∈ L → L.Pairwise (fun y z => f y = 0 ∨ f z = 0) → (∀ y, y ∈ L → f y ≠ 0 → f y = f x) → f x ≠ 0 → Sm L f = f x
  | [], h, _, _, _ => absurd h List.not_mem_nil
  | y :: L, h, h1, h2, h3 => by
    rw [Sm_cons]
    obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h1
    by_cases h6 : f y = 0
    · rcases List.mem_cons.1 h with rfl | h7
      · exact absurd h6 h3
      · rw [h6, Nat.zero_add]; exact Sm_single h7 h5 (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) h3
    · rw [h2 y List.mem_cons_self h6, Sm_congr (g := fun _ => 0) fun z hz => (h4 z hz).elim (fun h => absurd h h6) id, Sm_zero, Nat.add_zero]
/-- one element of every class -/
theorem exists_representatives (E : β → β → Prop) : ∀ L : List β, (∀ x, x ∈ L → E x x) → ∃ R : List β, R.Sublist L ∧ R.Pairwise (fun x y => ¬ E x y ∧ ¬ E y x) ∧ ∀ x, x ∈ L → ∃ y, y ∈ R ∧ (E x y ∨ E y x)
  | [], _ => ⟨[], List.Sublist.slnil, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | x :: L, h => by
    obtain ⟨R, r1, r2, r3⟩ := exists_representatives E L fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases h1 : ∃ y, y ∈ R ∧ (E x y ∨ E y x)
    · exact ⟨R, r1.cons _, r2, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h1) (r3 y)⟩
    · refine ⟨x :: R, r1.cons_cons _, List.pairwise_cons.2 ⟨fun y hy => ⟨fun e => h1 ⟨y, hy, Or.inl e⟩, fun e => h1 ⟨y, hy, Or.inr e⟩⟩, r2⟩, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨y, List.mem_cons_self, Or.inl (h y List.mem_cons_self)⟩
      · obtain ⟨z, z1, z2⟩ := r3 y hy
        exact ⟨z, List.mem_cons_of_mem _ z1, z2⟩
/-- Let `c x y` be the number of elements of a group of order `K` that map `x` to `y`. Then `K` times the number of orbits is the sum of the orders of the stabilizers. -/
theorem orbits {c : β → β → Nat} {K : Nat} {L : List β} (h1 : ∀ x, x ∈ L → Sm L (c x) = K) (h2 : ∀ x y, x ∈ L → y ∈ L → c x y ≠ 0 → c x y = c y y) (h3 : ∀ x, x ∈ L → c x x ≠ 0)
    (h4 : ∀ x y, x ∈ L → y ∈ L → c x y ≠ 0 → c y x ≠ 0) (h5 : ∀ x y z, x ∈ L → y ∈ L → z ∈ L → c x y ≠ 0 → c y z ≠ 0 → c x z ≠ 0) :
    ∃ R : List β, R.Sublist L ∧ R.Pairwise (fun x y => c x y = 0) ∧ (∀ x, x ∈ L → ∃ y, y ∈ R ∧ c y x ≠ 0) ∧ K * R.length = Sm L fun x => c x x := by
  obtain ⟨R, r1, r2, r3⟩ := exists_representatives (fun x y => c x y ≠ 0) L h3
  have r4 : ∀ x, x ∈ L → ∃ y, y ∈ R ∧ c y x ≠ 0 := fun x hx => by
    obtain ⟨y, y1, y2⟩ := r3 x hx
    exact ⟨y, y1, y2.elim (fun h => h4 x y hx (r1.subset y1) h) id⟩
  refine ⟨R, r1, r2.imp fun h => Classical.byContradiction h.1, r4, ?_⟩
  have e1 : Sm R (fun x => Sm L (c x)) = K * R.length := by
    rw [Sm_congr (g := fun _ => K) fun x hx => h1 x (r1.subset hx), Sm_const, Nat.mul_comm]
  rw [← e1, Sm_comm]
  refine Sm_congr fun x hx => ?_
  obtain ⟨y, y1, y2⟩ := r4 x hx
  refine (Sm_single (f := fun y => c y x) y1 ?_ (fun z hz h => (h2 z x (r1.subset hz) hx h).trans (h2 y x (r1.subset y1) hx y2).symm) y2).trans (h2 y x (r1.subset y1) hx y2)
  refine List.Pairwise.imp_of_mem (fun {u v} hu hv h => ?_) r2
  by_cases h6 : c u x = 0
  · exact Or.inl h6
  · by_cases h7 : c v x = 0
    · exact Or.inr h7
    · exact absurd (h5 u x v (r1.subset hu) hx (r1.subset hv) h6 (h4 v x (r1.subset hv) hx h7)) h.1
end

/-! ## Counting -/
/-- the number of `a < n` with a property -/
noncomputable def cntN (n : Nat) (Q : Nat → Prop) : Nat := open Classical in sumN n fun a => if Q a then 1 else 0
theorem cntN_congr {n : Nat} {Q Q' : Nat → Prop} (h : ∀ a, a < n → (Q a ↔ Q' a)) : cntN n Q = cntN n Q' := by
  classical
  unfold cntN
  refine sumN_congr fun a ha => ?_
  by_cases h1 : Q a
  · rw [ite_eq_left h1, ite_eq_left ((h a ha).1 h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((h a ha).2 h2)]
theorem cntN_zero {n : Nat} {Q : Nat → Prop} (h : ∀ a, a < n → ¬ Q a) : cntN n Q = 0 := by
  classical
  unfold cntN
  rw [sumN_congr (G := fun _ => 0) fun a ha => ite_eq_right (h a ha), sumN_zero]
theorem cntN_succ (n : Nat) (Q : Nat → Prop) [Decidable (Q n)] : cntN (n + 1) Q = cntN n Q + if Q n then 1 else 0 := by
  unfold cntN; simp only [sumN]
  congr 1
  by_cases h : Q n
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
theorem cntN_pos {Q : Nat → Prop} : ∀ {n : Nat}, cntN n Q ≠ 0 ↔ ∃ a, a < n ∧ Q a
  | 0 => ⟨fun h => absurd rfl h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    classical
    rw [cntN_succ]
    by_cases h : Q n
    · rw [ite_eq_left h]; exact ⟨fun _ => ⟨n, Nat.lt_succ_self n, h⟩, fun _ => by omega⟩
    · rw [ite_eq_right h, Nat.add_zero, cntN_pos]
      constructor
      · rintro ⟨a, h1, h2⟩; exact ⟨a, by omega, h2⟩
      · rintro ⟨a, h1, h2⟩
        refine ⟨a, ?_, h2⟩
        have : a ≠ n := fun e => h (e ▸ h2)
        omega
/-- a property with exactly one solution -/
theorem cntN_one {Q : Nat → Prop} : ∀ {n a₀ : Nat}, a₀ < n → (∀ a, a < n → (Q a ↔ a = a₀)) → cntN n Q = 1
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, a₀, h, h1 => by
    classical
    rw [cntN_succ]
    by_cases h2 : a₀ = n
    · subst h2
      rw [ite_eq_left ((h1 a₀ h).2 rfl), cntN_zero fun a ha h3 => by have := (h1 a (by omega)).1 h3; omega]
    · rw [ite_eq_right fun h3 => h2 ((h1 n (by omega)).1 h3).symm, cntN_one (n := n) (a₀ := a₀) (by omega) fun a ha => h1 a (by omega)]
theorem cntN_or {Q Q' : Nat → Prop} {n : Nat} (h : ∀ a, a < n → ¬ (Q a ∧ Q' a)) : cntN n (fun a => Q a ∨ Q' a) = cntN n Q + cntN n Q' := by
  classical
  unfold cntN
  rw [← sumN_add]
  refine sumN_congr fun a ha => ?_
  have h1 := h a ha
  by_cases h2 : Q a
  · rw [ite_eq_left (Or.inl h2), ite_eq_left h2, ite_eq_right fun h3 => h1 ⟨h2, h3⟩]
  · by_cases h3 : Q' a
    · rw [ite_eq_left (Or.inr h3), ite_eq_right h2, ite_eq_left h3]
    · rw [ite_eq_right (fun h => h.elim h2 h3), ite_eq_right h2, ite_eq_right h3]
theorem sumN_turn_one (F : Nat → Nat) (n : Nat) (h : F n = F 0) : sumN n (fun a => F (a + 1)) = sumN n F := by
  have h1 := sumN_first F n
  have h2 : sumN (n + 1) F = sumN n F + F n := rfl
  omega
/-- rotations do not change the number -/
theorem cntN_turn {n : Nat} {Q : Nat → Prop} (h : ∀ a, Q (a + n) ↔ Q a) : ∀ s, cntN n (fun a => Q (a + s)) = cntN n Q
  | 0 => rfl
  | s + 1 => by
    classical
    rw [← cntN_turn h s]
    unfold cntN
    rw [← sumN_turn_one (fun a => if Q (a + s) then 1 else 0) n]
    · exact sumN_congr fun a _ => by rw [show a + 1 + s = a + (s + 1) by omega]
    · show (if Q (n + s) then 1 else 0) = if Q (0 + s) then 1 else 0
      have := h s
      by_cases h1 : Q s
      · rw [ite_eq_left (by rw [Nat.add_comm]; exact this.2 h1), ite_eq_left (by rwa [Nat.zero_add])]
      · rw [ite_eq_right (by rw [Nat.add_comm]; exact fun h2 => h1 (this.1 h2)), ite_eq_right (by rwa [Nat.zero_add])]
end KPageCrossing
