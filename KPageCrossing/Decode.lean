import KPageCrossing.Answers
/-! The numbers of the long diagonals can be recovered step by step from the boundaries for the lengths `m - 1` and `m` and from the answers for the divided classes. -/
namespace KPageCrossing

open Classical in
/-- the first class in which a diagonal of the length `β` or `β + 1` has at least the number `i` -/
noncomputable def cutf (P : Nat → Nat → Nat) (n β i : Nat) : Nat := if h : ∃ d, Cut P n β i d then Classical.choose h else 0
theorem cutf_spec {P : Nat → Nat → Nat} {n β i : Nat} (h : ∃ d, Cut P n β i d) : Cut P n β i (cutf P n β i) := by
  unfold cutf; rw [dite_eq_left h]; exact Classical.choose_spec h

/-- `2 k` consecutive boundaries are the same for the diagonals of the length `l` -/
def Same (P P' : Nat → Nat → Nat) (n k i₀ l : Nat) : Prop := ∀ t c, t < 2 * k → n ≤ c → (c + l) % 2 = 0 → (i₀ + (t + 1) ≤ cel P c l ↔ i₀ + (t + 1) ≤ cel P' c l)

namespace Numb
section
variable {P P' : Nat → Nat → Nat} {n k m α β γ i₀ : Nat} (Q : Numb P n k m) (Q' : Numb P' n k m) (w : Win n m α β γ) {d d' : Nat → Nat} (hd : ∀ t, Cut P n γ (i₀ + t) (d t)) (hd' : ∀ t, Cut P' n γ (i₀ + t) (d' t))
include Q Q' w hd hd'
/-- the boundaries for the lengths `γ` and `γ + 1` -/
theorem ref_same (h1 : Same P P' n k i₀ γ) (h2 : Same P P' n k i₀ (γ + 1)) (hk : 1 ≤ k) : ∀ t, t ≤ 2 * k + 1 → d t = d' t := by
  have key : ∀ u, u < 2 * k → d (u + 1) = d' (u + 1) := fun u hu => by
    have c := hd (u + 1)
    refine Cut.unique (P := P') ⟨c.pos, fun x hx => Iff.trans ?_ (c.iff x hx)⟩ (hd' (u + 1))
    have : i₀ + (u + 1) ≤ zig P γ x ↔ i₀ + (u + 1) ≤ zig P' γ x := by
      unfold zig
      rcases Nat.mod_two_eq_zero_or_one (x + γ) with h | h
      · rw [h]; exact h1 u x hu hx h
      · rw [h]; exact h2 u x hu hx (by omega)
    omega
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · have a1 := Q.cut_period w hd 0
    have a2 := Q'.cut_period w hd' 0
    have a3 := key (2 * k - 1) (by omega)
    rw [show 2 * k - 1 + 1 = 0 + 2 * k by omega] at a3
    omega
  · rcases Nat.lt_or_ge t (2 * k + 1) with h3 | h3
    · have := key (t - 1) (by omega)
      rwa [show t - 1 + 1 = t by omega] at this
    · have a1 := Q.cut_period w hd 1
      have a2 := Q'.cut_period w hd' 1
      have a3 := key 0 (by omega)
      rw [show t = 1 + 2 * k by omega, a1, a2]
      rw [Nat.zero_add] at a3
      omega

variable (e : ∀ t, t ≤ 2 * k + 1 → d t = d' t)
include e
omit Q Q' w hd hd' in
theorem dcl_congr {t : Nat} (ht : t ≤ 2 * k) : dcl m d t = dcl m d' t := by unfold dcl; rw [e (t + 1) (by omega)]
omit Q Q' w hd hd' in
theorem pick_congr (b : Nat) : pick m d k b = pick m d' k b := by
  unfold pick
  refine List.filter_congr fun t ht => ?_
  have := List.mem_range.1 ht
  rw [e t (by omega), e (t + 1) (by omega)]
omit e in
/-- the answers for one boundary, if both answers occur -/
theorem ans_same_free {b : Nat} (hb : b < 2) (h2 : ∀ t, t ∈ pick m d k b → ∀ l, ans P m α β i₀ d t l = ans P' m α β i₀ d' t l ∧ ans P m α β i₀ d (t + 1) l = ans P' m α β i₀ d' (t + 1) l)
    {t : Nat} (ht : t < 2 * k) {u₁ u₂ : Nat} (a1 : α ≤ u₁) (a2 : u₁ ≤ β) (a3 : (dcl m d (t + 1) + u₁) % 2 = 0) (a4 : ans P m α β i₀ d (t + 1) u₁ = false) (a5 : ans P m α β i₀ d (t + 1) u₂ = true) (l : Nat) :
    ans P m α β i₀ d (t + 1) l = ans P' m α β i₀ d' (t + 1) l := by
  have g := Q.ans_gap w hd a1 a2 a3 a4 a5
  have c1 := Q.cut_gap w (hd t) (hd (t + 1))
  have c2 := Q.cut_gap w (hd (t + 1)) (hd (t + 1 + 1))
  rw [show t + 2 = t + 1 + 1 from rfl] at g
  rcases (by omega : d (t + 1) = d t + m + b ∨ d (t + 1 + 1) = d (t + 1) + m + b) with h | h
  · exact (h2 t (mem_pick.2 ⟨ht, h⟩) l).2
  · rcases Nat.lt_or_ge (t + 1) (2 * k) with h3 | h3
    · exact (h2 (t + 1) (mem_pick.2 ⟨h3, h⟩) l).1
    · have p1 := Q.cut_period w hd 0
      have p2 := Q.cut_period w hd 1
      rw [show t + 1 + 1 = 1 + 2 * k by omega, show t + 1 = 0 + 2 * k by omega] at h
      have := (h2 0 (mem_pick.2 ⟨by omega, by rw [Nat.zero_add]; omega⟩) l).1
      rw [show t + 1 = 0 + 2 * k by omega, Q.ans_period w hd, Q'.ans_period w hd']
      exact this
end

section
variable {P P' : Nat → Nat → Nat} {n k m α β γ i₀ : Nat} (Q : Numb P n k m) (Q' : Numb P' n k m) (w : Win n m α β γ) {d d' : Nat → Nat} (hd : ∀ t, Cut P n γ (i₀ + t) (d t)) (hd' : ∀ t, Cut P' n γ (i₀ + t) (d' t))
  (e : ∀ t, t ≤ 2 * k + 1 → d t = d' t) {b : Nat} (hb : b < 2) (h1 : ∀ t, t < 2 * k → fst1 P m α β i₀ d (t + 1) = fst1 P' m α β i₀ d' (t + 1))
  (h2 : ∀ t, t ∈ pick m d k b → ∀ l, ans P m α β i₀ d t l = ans P' m α β i₀ d' t l ∧ ans P m α β i₀ d (t + 1) l = ans P' m α β i₀ d' (t + 1) l)
include Q Q' w hd hd' e hb h1 h2
theorem ans_same_one {t : Nat} (ht : t < 2 * k) {l : Nat} (h : ans P m α β i₀ d (t + 1) l = true) : ans P' m α β i₀ d' (t + 1) l = true := by
  have ee : dcl m d (t + 1) = dcl m d' (t + 1) := dcl_congr e (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := (ans_true P m α β i₀ d).1 h
  -- the first diagonal of the class
  obtain ⟨x, x1, x2, x3⟩ : ∃ x, (x = α ∨ x = α + 1) ∧ x ≤ l ∧ (dcl m d (t + 1) + x) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (dcl m d (t + 1) + α) with y | y
    · exact ⟨α, Or.inl rfl, a1, y⟩
    · exact ⟨α + 1, Or.inr rfl, by omega, by omega⟩
  cases c1 : ans P m α β i₀ d (t + 1) x with
  | false => rw [← Q.ans_same_free Q' w hd hd' hb h2 ht (by omega) (by omega) x3 c1 h l]; exact h
  | true =>
    have f : fst1 P m α β i₀ d (t + 1) = true := by
      unfold fst1
      rcases x1 with rfl | rfl
      · rw [c1, Bool.true_or]
      · rw [c1, Bool.or_true]
    rw [h1 t ht] at f
    unfold fst1 at f
    cases c2 : ans P' m α β i₀ d' (t + 1) l with
    | true => rfl
    | false =>
      have k2 : ∀ t, t ∈ pick m d' k b → ∀ l, ans P' m α β i₀ d' t l = ans P m α β i₀ d t l ∧ ans P' m α β i₀ d' (t + 1) l = ans P m α β i₀ d (t + 1) l := fun t ht l => by
        rw [← pick_congr (m := m) e b] at ht
        exact ⟨(h2 t ht l).1.symm, (h2 t ht l).2.symm⟩
      have k3 : ∀ y, ans P' m α β i₀ d' (t + 1) y = true → ans P' m α β i₀ d' (t + 1) l = ans P m α β i₀ d (t + 1) l := fun y hy =>
        Q'.ans_same_free Q w hd' hd hb k2 ht a1 a2 (ee ▸ a3) c2 hy l
      rcases Bool.or_eq_true_iff.1 f with f | f
      · exact c2.symm.trans ((k3 _ f).trans h)
      · exact c2.symm.trans ((k3 _ f).trans h)
/-- the diagonals of all lengths in the window -/
theorem window_same (k2 : ∀ t, t < 2 * k → fst1 P' m α β i₀ d' (t + 1) = fst1 P m α β i₀ d (t + 1)) {l : Nat} (hl : α ≤ l) (hl' : l ≤ β) : Same P P' n k i₀ l := by
  intro t c ht hc hcl
  have ee : dcl m d (t + 1) = dcl m d' (t + 1) := dcl_congr e (by omega)
  have s1 : dcl m d (t + 1) + (m + 1) = d (t + 2) := (Q.dcl_spec w hd (t + 1)).1
  have c1 : Cut P n γ (i₀ + (t + 1) + 1) (d (t + 2)) := hd (t + 2)
  have c2 : Cut P' n γ (i₀ + (t + 1) + 1) (d (t + 2)) := e (t + 2) (by omega) ▸ hd' (t + 2)
  rcases Nat.lt_trichotomy c (dcl m d (t + 1)) with h5 | h5 | h5
  · have a1 := Q.row_lt w c1 hl hl' hc hcl (by omega)
    have a2 := Q'.row_lt w c2 hl hl' hc hcl (by omega)
    omega
  · subst h5
    constructor
    · intro h
      have := Q.ans_same_one Q' w hd hd' e hb h1 h2 ht ((ans_true P m α β i₀ d).2 ⟨hl, hl', hcl, h⟩)
      rw [ee]; exact ((ans_true P' m α β i₀ d').1 this).2.2.2
    · intro h
      rw [ee] at h hcl
      have := Q'.ans_same_one Q w hd' hd (fun t ht => (e t ht).symm) hb k2 (fun t ht l => by
        rw [← pick_congr (m := m) e b] at ht
        exact ⟨(h2 t ht l).1.symm, (h2 t ht l).2.symm⟩) ht ((ans_true P' m α β i₀ d').2 ⟨hl, hl', hcl, h⟩)
      exact ((ans_true P m α β i₀ d).1 this).2.2.2
  · have a1 := Q.row_ge w c1 hl hl' hc hcl (by omega)
    have a2 := Q'.row_ge w c2 hl hl' hc hcl (by omega)
    exact ⟨fun _ => a2, fun _ => a1⟩
end

section
variable {P P' : Nat → Nat → Nat} {n k m : Nat} (Q : Numb P n k m) (Q' : Numb P' n k m) (hk : 1 ≤ k) (z : P 0 3 = 0) (z' : P' 0 3 = 0)
include Q z
/-- the numbers of the first classes -/
theorem cel_first {c l : Nat} (h1 : 3 ≤ l) (h2 : l + 3 ≤ n) (h3 : l ≤ c) (h4 : (c + l) % 2 = 0) (h5 : c + l ≤ 2 * n) : cel P c l ≤ 2 * k := by
  have a1 : P (0 + n) (3 + n) = P 0 3 + 2 * k := Q.full_turn (by omega) (by omega)
  have a2 : cel P c l ≤ P (0 + n) (3 + n) := by
    unfold cel
    exact Q.le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
include Q' hk z'
/-- If the numbers of two drawings have the same boundaries at the length `l`, then they are equal. -/
theorem same_row {l : Nat} (h1 : 3 ≤ l) (h2 : 2 * l ≤ n) (hn : 9 ≤ n) (h : Same P P' n k (6 * k) l)
    {c : Nat} (h3 : l ≤ c) (h4 : (c + l) % 2 = 0) (h5 : c + l ≤ 4 * n) : cel P c l = cel P' c l := by
  -- it suffices to compare the numbers after some turns
  have a1 : ∀ {P : Nat → Nat → Nat}, Numb P n k m → P 0 3 = 0 → cel P c l ≤ 4 * k := by
    intro P Q z
    have b3 := Q.cel_first z (c := l) h1 (by omega) (Nat.le_refl l) (by omega) (by omega)
    rcases Nat.lt_or_ge c (l + 2 * n) with h6 | h6
    · have b2 : cel P c l ≤ cel P (l + 2 * n) l := by unfold cel; exact Q.le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [Q.cel_turn h1 (by omega) (Nat.le_refl l) (by omega)] at b2
      omega
    · obtain ⟨x, rfl⟩ : ∃ x, c = x + 2 * n := ⟨c - 2 * n, by omega⟩
      rw [Q.cel_turn h1 (by omega) (by omega) (by omega)]
      have := Q.cel_first z (c := x) h1 (by omega) (by omega) (by omega) (by omega); omega
  have b1 := a1 Q z
  have key : ∀ {P P' : Nat → Nat → Nat}, Numb P n k m → Numb P' n k m → cel P c l ≤ 4 * k → (∀ t c, t < 2 * k → n ≤ c → (c + l) % 2 = 0 → (6 * k + (t + 1) ≤ cel P c l ↔ 6 * k + (t + 1) ≤ cel P' c l)) → cel P c l ≤ cel P' c l := by
    intro P P' Q Q' b1 h
    obtain ⟨q, q1, q2, q3⟩ : ∃ q, 1 ≤ q ∧ 6 * k + 1 ≤ cel P c l + 2 * k * q ∧ cel P c l + 2 * k * q ≤ 8 * k := by
      rcases (by omega : cel P c l = 0 ∨ (1 ≤ cel P c l ∧ cel P c l ≤ 2 * k) ∨ (2 * k + 1 ≤ cel P c l)) with h6 | h6 | h6
      · exact ⟨4, by omega, by omega, by omega⟩
      · exact ⟨3, by omega, by omega, by omega⟩
      · exact ⟨2, by omega, by omega, by omega⟩
    have e : 2 * n ≤ 2 * n * q := Nat.le_mul_of_pos_right _ q1
    have e' : (2 * n * q) % 2 = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right _ _
    have c1 := h (cel P c l + 2 * k * q - (6 * k + 1)) (c + 2 * n * q) (by omega) (by omega) (by omega)
    rw [Q.cel_turns h1 (by omega) h3 h4, Q'.cel_turns h1 (by omega) h3 h4] at c1
    have := c1.1 (by omega)
    omega
  exact Nat.le_antisymm (key Q Q' b1 h) (key Q' Q (a1 Q' z') fun t c h6 h7 h8 => (h t c h6 h7 h8).symm)
end
end Numb
end KPageCrossing
