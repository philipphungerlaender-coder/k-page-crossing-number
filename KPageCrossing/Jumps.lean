import KPageCrossing.Digits
/-! Two sets of lengths such that the places where they change are not close to each other: how many such pairs are there? -/
namespace KPageCrossing

/-- one more than the largest number below `N` with the property `p`, or `0` if there is no such number -/
def lastN (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => if p N = true then N + 1 else lastN p N
theorem lastN_le (p : Nat → Bool) : ∀ N, lastN p N ≤ N
  | 0 => Nat.le_refl _
  | N + 1 => by unfold lastN; have := lastN_le p N; split <;> omega
theorem lastN_spec {p : Nat → Bool} : ∀ {N : Nat}, lastN p N ≠ 0 → p (lastN p N - 1) = true
  | 0, h => absurd rfl h
  | N + 1, h => by
    by_cases h1 : p N = true
    · rw [show lastN p (N + 1) = N + 1 from ite_eq_left h1]; exact h1
    · rw [show lastN p (N + 1) = lastN p N from ite_eq_right h1] at h ⊢
      exact lastN_spec h
theorem lastN_after {p : Nat → Bool} : ∀ {N j : Nat}, lastN p N ≤ j → j < N → p j = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, j, h1, h2 => by
    by_cases h3 : p N = true
    · rw [show lastN p (N + 1) = N + 1 from ite_eq_left h3] at h1; omega
    · rw [show lastN p (N + 1) = lastN p N from ite_eq_right h3] at h1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h2) with h4 | h4
      · rw [h4]; exact Bool.eq_false_iff.2 h3
      · exact lastN_after h1 h4

/-- the numbers `l` with `α ≤ l < L` of the same parity as `e` -/
def evens (α L e : Nat) : List Nat := (List.range L).filter fun l => decide (α ≤ l ∧ (e + l) % 2 = 0)
theorem mem_evens {α L e l : Nat} : l ∈ evens α L e ↔ l < L ∧ α ≤ l ∧ (e + l) % 2 = 0 := by simp [evens]
theorem length_evens (α e : Nat) : ∀ L, 2 * (evens α L e).length ≤ L - α + if (e + L) % 2 = 1 then 1 else 0
  | 0 => by simp [evens]
  | L + 1 => by
    have ih := length_evens α e L
    have h1 : (evens α (L + 1) e).length = (evens α L e).length + if α ≤ L ∧ (e + L) % 2 = 0 then 1 else 0 := by
      unfold evens
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases h : α ≤ L ∧ (e + L) % 2 = 0
      · rw [ite_eq_left h, List.filter_cons_of_pos (p := fun l => decide (α ≤ l ∧ (e + l) % 2 = 0)) (decide_eq_true h)]; rfl
      · rw [ite_eq_right h, List.filter_cons_of_neg (p := fun l => decide (α ≤ l ∧ (e + l) % 2 = 0)) (by simpa using h)]; rfl
    have h2 : L < α → (evens α L e).length = 0 := fun h => by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro l hl
      have := mem_evens.1 hl; omega
    rw [h1]
    split at ih <;> split <;> split <;> omega

/-- Two sets `f` and `g` of lengths between `α` and `β`, each of them with lengths of the same parity. If exactly one of the lengths `l` and `l + 2` belongs to `f` and exactly one of the lengths `l'` and `l' + 2` belongs to `g`, then `l + l' ≤ m + 1` or `l` and `l'` differ by at least `m - 2`. -/
structure Duo (m α β : Nat) (q : (Nat → Bool) × (Nat → Bool)) : Prop where
  inl : ∀ l, q.1 l = true → α ≤ l ∧ l ≤ β
  inr : ∀ l, q.2 l = true → α ≤ l ∧ l ≤ β
  parl : ∃ e, e < 2 ∧ ∀ l, q.1 l = true → (e + l) % 2 = 0
  parr : ∃ e, e < 2 ∧ ∀ l, q.2 l = true → (e + l) % 2 = 0
  cross : ∀ l l', α ≤ l → l + 2 ≤ β → α ≤ l' → l' + 2 ≤ β → q.1 l ≠ q.1 (l + 2) → q.2 l' ≠ q.2 (l' + 2) → l + l' ≤ m + 1 ∨ l + m ≤ l' + 2 ∨ l' + m ≤ l + 2
theorem Duo.swap {m α β : Nat} {q : (Nat → Bool) × (Nat → Bool)} (h : Duo m α β q) : Duo m α β (q.2, q.1) :=
  ⟨h.inr, h.inl, h.parr, h.parl, fun l l' h1 h2 h3 h4 h5 h6 => by have := h.cross l' l h3 h4 h1 h2 h6 h5; omega⟩

/-- one more than the largest length `l` such that exactly one of the lengths `l` and `l + 2` belongs to `f` -/
def lastJump (α β : Nat) (f : Nat → Bool) : Nat := lastN (fun l => decide (α ≤ l) && (f l != f (l + 2))) (β - 1)
theorem lastJump_le (α β : Nat) (f : Nat → Bool) : lastJump α β f ≤ β - 1 := lastN_le _ _
theorem lastJump_spec {α β : Nat} {f : Nat → Bool} (h : lastJump α β f ≠ 0) : ∃ l, lastJump α β f = l + 1 ∧ α ≤ l ∧ l + 2 ≤ β ∧ f l ≠ f (l + 2) := by
  have h1 := lastN_spec h
  have h2 := lastJump_le α β f
  refine ⟨lastJump α β f - 1, by omega, ?_⟩
  change (decide (α ≤ lastJump α β f - 1) && (f (lastJump α β f - 1) != f (lastJump α β f - 1 + 2))) = true at h1
  rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
  exact ⟨h1.1, by omega, h1.2⟩
theorem lastJump_after {α β l : Nat} {f : Nat → Bool} (h1 : lastJump α β f ≤ l) (h2 : α ≤ l) (h3 : l + 2 ≤ β) : f (l + 2) = f l := by
  have h4 := lastN_after h1 (show l < β - 1 by omega)
  change (decide (α ≤ l) && (f l != f (l + 2))) = false at h4
  rw [decide_eq_true h2, Bool.true_and] at h4
  exact (by simpa using h4 : f l = f (l + 2)).symm

/-- sets without changes in a certain interval are equal if they are equal outside -/
theorem same_between {f f' : Nat → Bool} {u v : Nat} (h : ∀ l, u ≤ l + 2 → l + 2 < v → f (l + 2) = f l ∧ f' (l + 2) = f' l) (hu : 2 ≤ u) (h0 : ∀ l, u ≤ l + 2 → l < u → f l = f' l) : ∀ l, u ≤ l + 2 → l < v → f l = f' l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro h1 h2
    rcases Nat.lt_or_ge l u with h3 | h3
    · exact h0 l h1 h3
    · obtain ⟨x, rfl⟩ : ∃ x, l = x + 2 := ⟨l - 2, by omega⟩
      rw [(h x h3 h2).1, (h x h3 h2).2]
      exact ih x (by omega) (by omega) (by omega)

section
variable {m α β : Nat} {e₁ e₂ t : Nat}
/-- the lengths that determine a pair -/
def spots (m α β e₁ e₂ t : Nat) : List (Bool × Nat) :=
  (evens α (max t α + 2) e₁).map (fun l => (true, l)) ++ (if t = 0 then evens α (β + 1) e₂ else evens α (m + 5 - t) e₂ ++ evens (m + t - 1) (β + 1) e₂).map fun l => (false, l)
theorem spots_left {l : Nat} (h1 : α ≤ l) (h2 : l < max t α + 2) (h3 : (e₁ + l) % 2 = 0) : (true, l) ∈ spots m α β e₁ e₂ t :=
  List.mem_append_left _ (List.mem_map.2 ⟨l, mem_evens.2 ⟨h2, h1, h3⟩, rfl⟩)
theorem spots_right {l : Nat} (h : l ∈ if t = 0 then evens α (β + 1) e₂ else evens α (m + 5 - t) e₂ ++ evens (m + t - 1) (β + 1) e₂) : (false, l) ∈ spots m α β e₁ e₂ t :=
  List.mem_append_right _ (List.mem_map.2 ⟨l, h, rfl⟩)

/-- the pairs with given parities and a given last change `t` of the first set, if the last change of the second set is not smaller -/
theorem duo_fibre (hm : 5 ≤ m) (hα : 3 ≤ α) (hβ : t ≠ 0 → α = 3 ∧ β + 4 ≤ 2 * m) {V : List ((Nat → Bool) × (Nat → Bool))} (h1 : V.Nodup)
    (h2 : ∀ q, q ∈ V → Duo m α β q ∧ lastJump α β q.1 = t ∧ lastJump α β q.1 ≤ lastJump α β q.2 ∧ (∀ l, q.1 l = true → (e₁ + l) % 2 = 0) ∧ ∀ l, q.2 l = true → (e₂ + l) % 2 = 0) :
    V.length ≤ 2 ^ (spots m α β e₁ e₂ t).length := by
  have small : ∀ b : Bool, (if b = true then 1 else 0) < 2 := fun b => by cases b <;> simp
  refine count_digits (fun q q' => q = q') 2 (spots m α β e₁ e₂ t) (fun s q => if (if s.1 = true then q.1 s.2 else q.2 s.2) = true then 1 else 0) V (fun q _ s _ => small _) h1 fun q q' hq hq' h => ?_
  obtain ⟨D, t1, t2, p1, p2⟩ := h2 q hq
  obtain ⟨D', t1', t2', p1', p2'⟩ := h2 q' hq'
  have bool : ∀ {a b : Bool}, ((if a = true then 1 else 0) = if b = true then 1 else 0) → a = b := fun {a b} h => by cases a <;> cases b <;> simp at h ⊢
  have left : ∀ {l}, α ≤ l → l < max t α + 2 → (e₁ + l) % 2 = 0 → q.1 l = q'.1 l := fun h3 h4 h5 => bool (h (true, _) (spots_left h3 h4 h5))
  have right : ∀ {l}, (l ∈ if t = 0 then evens α (β + 1) e₂ else evens α (m + 5 - t) e₂ ++ evens (m + t - 1) (β + 1) e₂) → q.2 l = q'.2 l := fun h3 => bool (h (false, _) (spots_right h3))
  -- lengths that do not belong to the sets
  have out : ∀ {a b : Bool} {p : Prop}, (a = true → p) → (b = true → p) → ¬ p → a = b := fun {a b p} h3 h4 h5 => by
    cases a <;> cases b <;> first | rfl | exact absurd (h3 rfl) h5 | exact absurd (h4 rfl) h5
  have wrong1 : ∀ {l}, ¬ (α ≤ l ∧ l ≤ β ∧ (e₁ + l) % 2 = 0) → q.1 l = q'.1 l := fun {l} h3 =>
    out (p := α ≤ l ∧ l ≤ β ∧ (e₁ + l) % 2 = 0) (fun h4 => ⟨(D.inl l h4).1, (D.inl l h4).2, p1 l h4⟩) (fun h4 => ⟨(D'.inl l h4).1, (D'.inl l h4).2, p1' l h4⟩) h3
  have wrong2 : ∀ {l}, ¬ (α ≤ l ∧ l ≤ β ∧ (e₂ + l) % 2 = 0) → q.2 l = q'.2 l := fun {l} h3 =>
    out (p := α ≤ l ∧ l ≤ β ∧ (e₂ + l) % 2 = 0) (fun h4 => ⟨(D.inr l h4).1, (D.inr l h4).2, p2 l h4⟩) (fun h4 => ⟨(D'.inr l h4).1, (D'.inr l h4).2, p2' l h4⟩) h3
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
  · -- the first set
    by_cases h3 : α ≤ l ∧ l ≤ β ∧ (e₁ + l) % 2 = 0
    · rcases Nat.lt_or_ge l (max t α + 2) with h4 | h4
      · exact left h3.1 h4 h3.2.2
      · refine same_between (u := max t α + 2) (v := β + 1) (fun x x1 x2 => ⟨lastJump_after (α := α) (β := β) (by omega) (by omega) (by omega), lastJump_after (α := α) (β := β) (by omega) (by omega) (by omega)⟩) (by omega) (fun x x1 x2 => ?_) l (by omega) (by omega)
        by_cases h5 : (e₁ + x) % 2 = 0
        · exact left (by omega) x2 h5
        · exact wrong1 fun h6 => h5 h6.2.2
    · exact wrong1 h3
  · -- the second set
    by_cases h3 : α ≤ l ∧ l ≤ β ∧ (e₂ + l) % 2 = 0
    · by_cases ht : t = 0
      · exact right (by rw [ite_eq_left ht]; exact mem_evens.2 ⟨by omega, h3.1, h3.2.2⟩)
      · have hβ := hβ ht
        have places : ∀ x, α ≤ x → x ≤ β → (e₂ + x) % 2 = 0 → x < m + 5 - t ∨ m + t - 1 ≤ x → q.2 x = q'.2 x := fun x x1 x2 x3 x4 =>
          right (by
            rw [ite_eq_right ht]
            rcases x4 with x4 | x4
            · exact List.mem_append_left _ (mem_evens.2 ⟨x4, x1, x3⟩)
            · exact List.mem_append_right _ (mem_evens.2 ⟨by omega, x4, x3⟩))
        rcases (by omega : l < m + 5 - t ∨ m + t - 1 ≤ l ∨ (m + 5 - t ≤ l ∧ l < m + t - 1)) with h4 | h4 | h4
        · exact places l h3.1 h3.2.1 h3.2.2 (Or.inl h4)
        · exact places l h3.1 h3.2.1 h3.2.2 (Or.inr h4)
        · -- there are no changes in the middle
          have key : ∀ {q : (Nat → Bool) × (Nat → Bool)}, Duo m α β q → lastJump α β q.1 = t → lastJump α β q.1 ≤ lastJump α β q.2 → t + 1 ≤ m ∧ ∀ x, m + 5 - t ≤ x + 2 → x + 2 < m + t - 1 → x + 2 ≤ β → q.2 (x + 2) = q.2 x := by
            intro q D t1 t2
            obtain ⟨T, T1, T2, T3, T4⟩ := lastJump_spec (α := α) (β := β) (f := q.1) (by omega)
            obtain ⟨U, U1, U2, U3, U4⟩ := lastJump_spec (α := α) (β := β) (f := q.2) (by omega)
            have c1 := D.cross T U T2 T3 U2 U3 T4 U4
            refine ⟨by omega, fun x x1 x2 x3 => Classical.byContradiction fun x4 => ?_⟩
            have := D.cross T x T2 T3 (by omega) x3 T4 fun e => x4 e.symm
            omega
          have k1 := key D t1 t2
          have k2 := key D' t1' t2'
          refine same_between (u := m + 5 - t) (v := min (m + t - 1) (β + 1)) (fun x x1 x2 => ⟨k1.2 x x1 (by omega) (by omega), k2.2 x x1 (by omega) (by omega)⟩) (by omega) (fun x x1 x2 => ?_) l (by omega) (by omega)
          by_cases h5 : α ≤ x ∧ x ≤ β ∧ (e₂ + x) % 2 = 0
          · exact places x h5.1 h5.2.1 h5.2.2 (Or.inl x2)
          · exact wrong2 h5
    · exact wrong2 h3

/-- the number of these lengths if the first set has no changes -/
theorem length_spots_zero (h : α ≤ β + 1) : 2 * (spots m α β e₁ e₂ 0).length ≤ β + 5 - α := by
  unfold spots
  rw [List.length_append, List.length_map, List.length_map, ite_eq_left rfl]
  have h1 := length_evens α e₁ (max 0 α + 2)
  have h2 := length_evens α e₂ (β + 1)
  split at h1 <;> split at h2 <;> omega
/-- the number of these lengths otherwise -/
theorem length_spots (h1 : 4 ≤ t) (h2 : t + 1 ≤ m) (h3 : t + 1 ≤ β) : 2 * (spots m 3 β e₁ e₂ t).length ≤ β + 6 - t ∨ 2 * (spots m 3 β e₁ e₂ t).length ≤ m + 3 := by
  unfold spots
  rw [List.length_append, List.length_map, List.length_map, ite_eq_right (by omega), List.length_append]
  have a1 := length_evens 3 e₁ (max t 3 + 2)
  have a2 := length_evens 3 e₂ (m + 5 - t)
  have a3 := length_evens (m + t - 1) e₂ (β + 1)
  split at a1 <;> split at a2 <;> split at a3 <;> omega
end

theorem sum_half_powers : ∀ (N x : Nat), N ≤ x + 1 → sumN N (fun v => 2 ^ ((x - v) / 2)) ≤ 4 * 2 ^ (x / 2)
  | 0, _, _ => Nat.zero_le _
  | 1, x, _ => by
    have := Nat.two_pow_pos (x / 2)
    simp only [sumN, Nat.sub_zero, Nat.zero_add]; omega
  | N + 2, x, h => by
    rw [sumN_first, sumN_first]
    rcases Nat.lt_or_ge x 2 with h0 | h0
    · obtain rfl : x = 1 := by omega
      obtain rfl : N = 0 := by omega
      decide
    have ih := sum_half_powers N (x - 2) (by omega)
    have e : sumN N (fun i => 2 ^ ((x - (i + 1 + 1)) / 2)) = sumN N fun v => 2 ^ ((x - 2 - v) / 2) := sumN_congr fun i _ => by rw [show x - (i + 1 + 1) = x - 2 - i by omega]
    rw [e]
    have h1 : 2 ^ (x / 2) = 2 * 2 ^ ((x - 2) / 2) := by rw [show x / 2 = (x - 2) / 2 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ ((x - (0 + 1)) / 2) ≤ 2 ^ (x / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.sub_zero]
    omega
theorem le_four_pow (m : Nat) : m ≤ 4 * 2 ^ (m / 4) := by
  have := Nat.lt_two_pow_self (n := m / 4)
  omega

/-- the lengths in a window: the first window begins with the length `3`, and the other windows consist of large lengths -/
def Range (m α β : Nat) : Prop := (α = 3 ∧ 3 * m ≤ 2 * β + 1 ∧ β + 4 ≤ 2 * m) ∨ (m ≤ α ∧ β + 3 ≤ α + m ∧ α ≤ β + 1)

section
variable {m α β : Nat} (hm : 5 ≤ m) (hw : Range m α β)
include hm hw
theorem Duo.jump {q : (Nat → Bool) × (Nat → Bool)} (D : Duo m α β q) (h : lastJump α β q.1 ≤ lastJump α β q.2) (h0 : lastJump α β q.1 ≠ 0) : α = 3 ∧ 4 ≤ lastJump α β q.1 ∧ lastJump α β q.1 + 1 ≤ m ∧ lastJump α β q.1 + 1 ≤ β := by
  obtain ⟨T, T1, T2, T3, T4⟩ := lastJump_spec (α := α) (β := β) (f := q.1) (by omega)
  obtain ⟨U, U1, U2, U3, U4⟩ := lastJump_spec (α := α) (β := β) (f := q.2) (by omega)
  have c1 := D.cross T U T2 T3 U2 U3 T4 U4
  unfold Range at hw
  omega
/-- the pairs with given parities, if the last change of the second set is not smaller than the last change of the first one -/
theorem duo_parity {e₁ e₂ : Nat} {V : List ((Nat → Bool) × (Nat → Bool))} (h1 : V.Nodup)
    (h2 : ∀ q, q ∈ V → Duo m α β q ∧ lastJump α β q.1 ≤ lastJump α β q.2 ∧ (∀ l, q.1 l = true → (e₁ + l) % 2 = 0) ∧ ∀ l, q.2 l = true → (e₂ + l) % 2 = 0) : V.length ≤ 128 * 2 ^ ((β + 1 - α) / 2) := by
  have hw' := hw
  unfold Range at hw'
  -- the pairs for which the first set has no changes
  have zero : ∀ W : List ((Nat → Bool) × (Nat → Bool)), W.Nodup → (∀ q, q ∈ W → q ∈ V ∧ lastJump α β q.1 = 0) → W.length ≤ 2 ^ ((β + 5 - α) / 2) := fun W w1 w2 => by
    refine Nat.le_trans (duo_fibre (m := m) (α := α) (β := β) (e₁ := e₁) (e₂ := e₂) (t := 0) hm (by omega) (fun h => absurd rfl h) w1 fun q hq => ?_) ?_
    · obtain ⟨w3, w4⟩ := w2 q hq
      obtain ⟨a1, a2, a3, a4⟩ := h2 q w3
      exact ⟨a1, w4, a2, a3, a4⟩
    · have := length_spots_zero (m := m) (α := α) (β := β) (e₁ := e₁) (e₂ := e₂) (by omega)
      exact Nat.pow_le_pow_right (by omega) (by omega)
  rcases hw' with hw' | hw'
  · -- the first window
    obtain ⟨rfl, w1, w2⟩ := hw'
    have h3 := length_parts (fun q : (Nat → Bool) × (Nat → Bool) => lastJump 3 β q.1) (β + 1) V fun q _ => by have := lastJump_le 3 β q.1; show lastJump 3 β q.1 < _; omega
    have h4 : ∀ v, v < β + 1 → (V.filter fun q => decide (lastJump 3 β q.1 = v)).length ≤ 2 ^ ((β + 6 - v) / 2) + 2 ^ ((m + 3) / 2) := by
      intro v hv
      rcases Nat.eq_zero_or_pos v with rfl | hv0
      · refine Nat.le_trans (zero _ (h1.filter _) fun q hq => ⟨(List.mem_filter.1 hq).1, of_decide_eq_true (List.mem_filter.1 hq).2⟩) (Nat.le_trans ?_ (Nat.le_add_right _ _))
        exact Nat.pow_le_pow_right (by omega) (by omega)
      · by_cases h5 : 4 ≤ v ∧ v + 1 ≤ m ∧ v + 1 ≤ β
        · refine Nat.le_trans (duo_fibre (m := m) (α := 3) (β := β) (e₁ := e₁) (e₂ := e₂) (t := v) hm (Nat.le_refl _) (fun _ => ⟨rfl, w2⟩) (h1.filter _) fun q hq => ?_) ?_
          · obtain ⟨a1, a2, a3, a4⟩ := h2 q (List.mem_filter.1 hq).1
            exact ⟨a1, of_decide_eq_true (List.mem_filter.1 hq).2, a2, a3, a4⟩
          · rcases length_spots (m := m) (β := β) (e₁ := e₁) (e₂ := e₂) h5.1 h5.2.1 h5.2.2 with h6 | h6
            · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_add_right _ _)
            · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_add_left _ _)
        · have : (V.filter fun q => decide (lastJump 3 β q.1 = v)) = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => by
            obtain ⟨q1, q2⟩ := List.mem_filter.1 hq
            have q2 : lastJump 3 β q.1 = v := of_decide_eq_true q2
            have := (h2 q q1).1.jump hm hw (h2 q q1).2.1 (by omega)
            omega
          rw [this]; exact Nat.zero_le _
    rw [h3]
    refine Nat.le_trans (sumN_le h4) ?_
    rw [sumN_add, sumN_const]
    have a1 := sum_half_powers (β + 1) (β + 6) (by omega)
    have a2 : 2 ^ ((β + 6) / 2) = 16 * 2 ^ ((β + 1 - 3) / 2) := by rw [show (β + 6) / 2 = 4 + (β + 1 - 3) / 2 by omega, Nat.pow_add]
    have a3 : (β + 1) * 2 ^ ((m + 3) / 2) ≤ 64 * 2 ^ ((β + 1 - 3) / 2) := by
      have b1 : β + 1 ≤ 8 * 2 ^ (m / 4) := by have := le_four_pow m; omega
      refine Nat.le_trans (Nat.mul_le_mul_right _ b1) ?_
      rw [Nat.mul_assoc, ← Nat.pow_add, show 64 * 2 ^ ((β + 1 - 3) / 2) = 8 * 2 ^ (3 + (β + 1 - 3) / 2) by rw [Nat.pow_add, ← Nat.mul_assoc]]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  · -- the other windows
    refine Nat.le_trans (zero V h1 fun q hq => ⟨hq, Classical.byContradiction fun h3 => ?_⟩) ?_
    · have := (h2 q hq).1.jump hm hw (h2 q hq).2.1 h3
      omega
    · rw [show (β + 5 - α) / 2 = 2 + (β + 1 - α) / 2 by omega, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (by decide)
end

open Classical in
/-- the parity of the lengths that belong to a set -/
noncomputable def par (f : Nat → Bool) : Nat := if ∃ l, f l = true ∧ l % 2 = 1 then 1 else 0
theorem par_lt (f : Nat → Bool) : par f < 2 := by unfold par; split <;> omega
theorem par_spec {f : Nat → Bool} (h : ∃ e, e < 2 ∧ ∀ l, f l = true → (e + l) % 2 = 0) {l : Nat} (hl : f l = true) : (par f + l) % 2 = 0 := by
  obtain ⟨e, _, e2⟩ := h
  have h1 := e2 l hl
  unfold par
  split
  · rename_i h2
    obtain ⟨x, x1, x2⟩ := h2
    have := e2 x x1; omega
  · rename_i h2
    have : ¬ l % 2 = 1 := fun h3 => h2 ⟨l, hl, h3⟩
    omega

/-- There are at most `1024 * 2 ^ ((β + 1 - α) / 2)` such pairs. -/
theorem duo_count {m α β : Nat} (hm : 5 ≤ m) (hw : Range m α β) {V : List ((Nat → Bool) × (Nat → Bool))} (h1 : V.Nodup) (h2 : ∀ q, q ∈ V → Duo m α β q) : V.length ≤ 1024 * 2 ^ ((β + 1 - α) / 2) := by
  generalize hX : 2 ^ ((β + 1 - α) / 2) = X
  have half : ∀ W : List ((Nat → Bool) × (Nat → Bool)), W.Nodup → (∀ q, q ∈ W → Duo m α β q ∧ lastJump α β q.1 ≤ lastJump α β q.2) → W.length ≤ 512 * X := fun W w1 w2 => by
    rw [length_parts (fun q => par q.1) 2 W fun q _ => par_lt q.1]
    refine Nat.le_trans (sumN_le (G := fun _ => 256 * X) fun u _ => ?_) (by rw [sumN_const]; omega)
    rw [length_parts (fun q => par q.2) 2 (W.filter _) fun q _ => par_lt q.2]
    refine Nat.le_trans (sumN_le (G := fun _ => 128 * X) fun v _ => ?_) (by rw [sumN_const]; omega)
    rw [← hX]
    refine duo_parity hm hw (e₁ := u) (e₂ := v) ((w1.filter _).filter _) fun q hq => ?_
    obtain ⟨hq, q1⟩ := List.mem_filter.1 hq
    obtain ⟨hq, q2⟩ := List.mem_filter.1 hq
    obtain ⟨D, q3⟩ := w2 q hq
    have q1 : par q.2 = v := of_decide_eq_true q1
    have q2 : par q.1 = u := of_decide_eq_true q2
    exact ⟨D, q3, fun l hl => by rw [← q2]; exact par_spec D.parl hl, fun l hl => by rw [← q1]; exact par_spec D.parr hl⟩
  have e := List.length_eq_countP_add_countP (l := V) (fun q => decide (lastJump α β q.1 ≤ lastJump α β q.2))
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at e
  have a1 := half _ (h1.filter fun q => decide (lastJump α β q.1 ≤ lastJump α β q.2)) fun q hq => ⟨h2 q (List.mem_filter.1 hq).1, of_decide_eq_true (List.mem_filter.1 hq).2⟩
  have a2 := half ((V.filter fun q => decide (¬ decide (lastJump α β q.1 ≤ lastJump α β q.2) = true)).map fun q => (q.2, q.1)) ?_ ?_
  · rw [List.length_map] at a2
    omega
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {q q'} h h' => h ?_) (h1.filter _)
    injection h' with h3 h4
    exact Prod.ext h4 h3
  · intro q hq
    obtain ⟨p, p1, rfl⟩ := List.mem_map.1 hq
    obtain ⟨p1, p2⟩ := List.mem_filter.1 p1
    refine ⟨(h2 p p1).swap, ?_⟩
    have : ¬ lastJump α β p.1 ≤ lastJump α β p.2 := by simpa using p2
    show lastJump α β p.2 ≤ lastJump α β p.1
    omega
end KPageCrossing
