import KPageCrossing.Numb
/-! The boundaries between consecutive numbers. We write a diagonal `a, b` with its class `c = a + b` and its length `l = b - a`. -/
namespace KPageCrossing

/-- the number of the diagonal with the class `c` and the length `l` -/
def cel (P : Nat → Nat → Nat) (c l : Nat) : Nat := P ((c - l) / 2) ((c + l) / 2)
/-- the numbers of the diagonals with the lengths `β` and `β + 1`, sorted by classes -/
def zig (P : Nat → Nat → Nat) (β c : Nat) : Nat := cel P c (β + (c + β) % 2)

/-- a function that does not decrease passes a number exactly once -/
theorem exists_threshold {f : Nat → Nat} {c₀ i : Nat} (mono : ∀ c, c₀ ≤ c → f c ≤ f (c + 1)) (h1 : f c₀ < i) : ∀ t, i ≤ f (c₀ + t) → ∃ d, c₀ < d ∧ d ≤ c₀ + t ∧ ∀ c, c₀ ≤ c → (f c < i ↔ c < d)
  | 0, h2 => absurd h1 (Nat.not_lt.2 h2)
  | t + 1, h2 => by
    have mono' : ∀ {c c'}, c₀ ≤ c → c ≤ c' → f c ≤ f c' := by
      intro c c' h3 h4
      induction c', h4 using le_induction with
      | base => exact Nat.le_refl _
      | succ c' h4 ih => exact Nat.le_trans ih (mono c' (by omega))
    rcases Nat.lt_or_ge (f (c₀ + t)) i with h3 | h3
    · refine ⟨c₀ + t + 1, by omega, Nat.le_refl _, fun c h4 => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩
      · refine Classical.byContradiction fun h6 => ?_
        have := mono' (c := c₀ + (t + 1)) (c' := c) (by omega) (by omega)
        omega
      · have := mono' (c := c) (c' := c₀ + t) h4 (by omega)
        omega
    · obtain ⟨d, d1, d2, d3⟩ := exists_threshold mono h1 t h3
      exact ⟨d, d1, by omega, d3⟩

/-- `d` is the first class in which a diagonal of the length `β` or `β + 1` has at least the number `i` -/
structure Cut (P : Nat → Nat → Nat) (n β i d : Nat) : Prop where
  pos : n < d
  iff : ∀ c, n ≤ c → (zig P β c < i ↔ c < d)
theorem Cut.unique {P : Nat → Nat → Nat} {n β i d d' : Nat} (h : Cut P n β i d) (h' : Cut P n β i d') : d = d' := by
  have h1 := h.pos
  have h2 := h'.pos
  have h3 := (h.iff d (by omega)).symm.trans (h'.iff d (by omega))
  have h4 := (h.iff d' (by omega)).symm.trans (h'.iff d' (by omega))
  omega

namespace Numb
variable {P : Nat → Nat → Nat} {n k m : Nat} (Q : Numb P n k m)
include Q
/-- the numbers after a full turn -/
theorem full_turn {a b : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) : P (a + n) (b + n) = P a b + 2 * k := by
  rw [Q.flip b (a + n) (by omega) (by omega), Q.flip a b h1 h2]; omega
theorem cel_turn {c l : Nat} (h1 : 3 ≤ l) (h2 : l + 3 ≤ n) (h3 : l ≤ c) (h4 : (c + l) % 2 = 0) : cel P (c + 2 * n) l = cel P c l + 2 * k := by
  unfold cel
  rw [show (c + 2 * n - l) / 2 = (c - l) / 2 + n by omega, show (c + 2 * n + l) / 2 = (c + l) / 2 + n by omega]
  exact Q.full_turn (by omega) (by omega)
theorem cel_turns {c l : Nat} (h1 : 3 ≤ l) (h2 : l + 3 ≤ n) (h3 : l ≤ c) (h4 : (c + l) % 2 = 0) : ∀ q, cel P (c + 2 * n * q) l = cel P c l + 2 * k * q
  | 0 => rfl
  | q + 1 => by
    have e : c + 2 * n * (q + 1) = c + 2 * n * q + 2 * n := by rw [Nat.mul_succ, Nat.add_assoc]
    have e' : 2 * k * (q + 1) = 2 * k * q + 2 * k := Nat.mul_succ _ _
    have h5 : (2 * n * q) % 2 = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right _ _
    rw [e, Q.cel_turn h1 h2 (by omega) (by omega), cel_turns h1 h2 h3 h4 q, e', Nat.add_assoc]
/-- two crossing diagonals whose classes differ by `m` -/
theorem cel_near {c l l' : Nat} (h1 : 3 ≤ l) (h1' : 3 ≤ l') (h2 : l + 3 ≤ n) (h2' : l' + 3 ≤ n) (h3 : l ≤ c) (h4 : (c + l) % 2 = 0) (h4' : (c + m + l') % 2 = 0)
    (h5 : l < l' + m) (h6 : l' < l + m) (h7 : m < l + l') (h8 : l + l' + m < 2 * n) : cel P (c + m) l' ≤ cel P c l + 1 := by
  unfold cel
  exact Q.near (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
/-- two crossing diagonals whose classes differ by `m + 1` -/
theorem cel_far {c l l' : Nat} (h1 : 3 ≤ l) (h1' : 3 ≤ l') (h2 : l + 3 ≤ n) (h2' : l' + 3 ≤ n) (h3 : l ≤ c) (h4 : (c + l) % 2 = 0) (h4' : (c + (m + 1) + l') % 2 = 0)
    (h5 : l < l' + (m + 1)) (h6 : l' < l + (m + 1)) (h7 : m + 1 < l + l') (h8 : l + l' + (m + 1) < 2 * n) : cel P c l + 1 ≤ cel P (c + (m + 1)) l' := by
  unfold cel
  exact Q.far (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

variable {β : Nat} (hβ : 3 ≤ β) (hβn : 2 * β ≤ n) (hn : 9 ≤ n)
include hβ hβn hn
theorem zig_mono {c : Nat} (h : n ≤ c) : zig P β c ≤ zig P β (c + 1) := by
  unfold zig cel
  exact Q.le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem zig_turn {c : Nat} (h : n ≤ c) : zig P β (c + 2 * n) = zig P β c + 2 * k := by
  unfold zig
  rw [show (c + 2 * n + β) % 2 = (c + β) % 2 by omega]
  exact Q.cel_turn (by omega) (by omega) (by omega) (by omega)
/-- the first classes in which certain numbers appear -/
theorem exists_cut (hk : 1 ≤ k) {i q : Nat} (h1 : zig P β n < i) (h2 : i ≤ 2 * q) : ∃ d, Cut P n β i d ∧ d ≤ n + 2 * n * q := by
  have h3 : ∀ q, 2 * q ≤ zig P β (n + 2 * n * q) := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      have e : n + 2 * n * (q + 1) = n + 2 * n * q + 2 * n := by rw [Nat.mul_succ, Nat.add_assoc]
      have := Q.zig_turn hβ hβn hn (c := n + 2 * n * q) (by omega)
      rw [e]; omega
  obtain ⟨d, d1, d2, d3⟩ := exists_threshold (f := zig P β) (c₀ := n) (i := i) (fun c h => Q.zig_mono hβ hβn hn h) h1 (2 * n * q) (Nat.le_trans h2 (h3 q))
  exact ⟨d, ⟨d1, d3⟩, d2⟩
theorem cut_turn {i d : Nat} (h : Cut P n β i d) : Cut P n β (i + 2 * k) (d + 2 * n) := by
  have h1 := h.pos
  refine ⟨by omega, fun c h2 => ?_⟩
  rcases Nat.lt_or_ge c (3 * n) with h3 | h3
  · have h4 : zig P β c ≤ zig P β (n + 2 * n) := by
      have : ∀ c', c ≤ c' → zig P β c ≤ zig P β c' := by
        intro c' h5
        induction c', h5 using le_induction with
        | base => exact Nat.le_refl _
        | succ c' h5 ih => exact Nat.le_trans ih (Q.zig_mono hβ hβn hn (by omega))
      exact this _ (by omega)
    rw [Q.zig_turn hβ hβn hn (Nat.le_refl n)] at h4
    have h5 := (h.iff n (Nat.le_refl n)).2 h1
    constructor
    · intro _; omega
    · intro _; omega
  · obtain ⟨x, rfl⟩ : ∃ x, c = x + 2 * n := ⟨c - 2 * n, by omega⟩
    rw [Q.zig_turn hβ hβn hn (c := x) (by omega)]
    have := h.iff x (by omega)
    omega
end Numb
end KPageCrossing
