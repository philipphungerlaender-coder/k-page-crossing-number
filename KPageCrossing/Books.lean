import KPageCrossing.Converse
import KPageCrossing.Many
import KPageCrossing.TwoPages
/-! Sorted drawings of `K_n`: a drawing whose pages come from a numbering has the least possible number of crossings if and only if the numbers of crossing diagonals satisfy the condition of `Width`. -/
namespace KPageCrossing

/-- the page of the edge between two vertices on the circle -/
def BookDrawing.col {n k : Nat} (D : BookDrawing n k) (h0 : 0 < n) (a b : Nat) : Nat := (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val
/-- the pages on the circle -/
def BookDrawing.leaf {n k : Nat} (D : BookDrawing n k) (h0 : 0 < n) (p : Nat) : Nat → Nat → Nat := onCircle (pg (D.col h0) p) n

section
variable {n k : Nat} (D : BookDrawing n k) (h0 : 0 < n)
theorem BookDrawing.circle : Circle (D.col h0) n where
  symm a b := congrArg Fin.val (D.page_symm _ _)
  per a b := by unfold BookDrawing.col; simp only [Nat.add_mod_right]
theorem BookDrawing.col_lt (a b : Nat) : D.col h0 a b < k := (D.page _ _).isLt
theorem BookDrawing.col_val (i j : Fin n) : D.col h0 i.val j.val = (D.page i j).val := by
  unfold BookDrawing.col
  congr 2
  · exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  · exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
theorem BookDrawing.leaf_cyc (p : Nat) : Cyc (D.leaf h0 p) n := onCircle_cyc (pg_le _ _) n
theorem BookDrawing.leaf_one {p a b : Nat} (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : D.leaf h0 p a b = 1 ↔ D.col h0 a b = p := by
  have key : ∀ x y, x < n → y < n → x + 2 ≤ y → y + 2 ≤ x + n → (onCircle (pg (D.col h0) p) n x y = 1 ↔ D.col h0 x y = p) := by
    intro x y h3 h4 h5 h6
    rw [onCircle_eq _ h5 h6 h4]
    unfold pg
    by_cases h7 : D.col h0 x y = p
    · rw [ite_eq_left h7]; exact ⟨fun _ => h7, fun _ => rfl⟩
    · rw [ite_eq_right h7]; exact ⟨fun h => by omega, fun h => absurd h h7⟩
  have H := D.leaf_cyc h0 p
  have C := D.circle h0
  have h3 := Nat.mod_lt a h0
  have e1 : D.leaf h0 p a b = D.leaf h0 p (a % n) (a % n + (b - a)) := by rw [H.mod, show a + (b - a) = b by omega]
  have e2 : D.col h0 a b = D.col h0 (a % n) (a % n + (b - a)) := by
    unfold BookDrawing.col
    congr 2
    · exact Fin.ext (Nat.mod_mod _ _).symm
    · exact Fin.ext (by show b % n = (a % n + (b - a)) % n; rw [Nat.mod_add_mod, show a + (b - a) = b by omega])
  rw [e1, e2]
  rcases Nat.lt_or_ge (a % n + (b - a)) n with h4 | h4
  · exact key _ _ h3 h4 (by omega) (by omega)
  · obtain ⟨d, hd⟩ : ∃ d, a % n + (b - a) = d + n := ⟨a % n + (b - a) - n, by omega⟩
    rw [hd, H.per', C.per', H.symm, C.symm]
    exact key _ _ (by omega) h3 (by omega) (by omega)
end

/-- A drawing has the least possible number of crossings if and only if all pages satisfy the conditions for equality. -/
theorem optimal_iff_colouring {n k m : Nat} (hk : 2 ≤ k) (hm : 1 ≤ m) (hmn : m = (n - 1) / k) (hn : 2 * m + 1 ≤ n) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val) (h0 : 0 < n) :
    IsCrossingNumber n k (crossings D) ↔ Colouring (D.col h0) (D.leaf h0) n k m := by
  have hkn : k < n := by
    refine Classical.byContradiction fun h1 => ?_
    have : (n - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rw [isCrossingNumber_iff (by omega), natural_order h0 D hpos]
  have e : (fun a b => (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val) = D.col h0 := rfl
  rw [e, optimal_iff (k := k) (m := m) (by omega) (by omega) (by omega) (size_values (by omega) (by omega) (by omega)) (D.col h0) (D.col_lt h0)]
  constructor
  · intro h1
    exact ⟨D.circle h0, D.col_lt h0, fun p hp => (page_iff (D.leaf_cyc h0 p) hm hn).2 (onCircle_sharp.2 (h1 p hp)), fun p a b _ h2 h3 => D.leaf_one h0 h2 h3⟩
  · intro C p hp
    exact onCircle_sharp.1 ((page_iff (D.leaf_cyc h0 p) hm hn).1 (C.page p hp))

section
variable {c P : Nat → Nat → Nat} {n k m : Nat} (S : Sorted c P n k) (W : Width P n m) (hm : 2 ≤ m) (hn : 5 ≤ n) (hk : 1 ≤ k) (C : Circle c n) (lt : ∀ a b, c a b < k)
include S W hm hn hk lt
omit lt in
/-- all numbers appear -/
theorem Sorted.exists_number {r : Nat} (hr : r < k) : ∃ a, P a (a + 2) % k = r := by
  obtain ⟨j, j1, _, j3⟩ := exists_res (P 0 2) hr
  -- the numbers of the shortest diagonals increase in steps of at most one, and they are not bounded
  have h1 : ∀ q, q ≤ P (0 + q * n) (2 + q * n) := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      have h2 := S.flip (0 + q * n) (2 + q * n) (by omega) (by omega)
      have h3 := S.flip (2 + q * n) (0 + q * n + n) (by omega) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]; omega
  have h2 : ∀ d, j ≤ P d (d + 2) → ∃ a, P a (a + 2) = j := by
    intro d
    induction d with
    | zero => intro h3; exact ⟨0, by rw [Nat.zero_add] at h3 ⊢; omega⟩
    | succ d ih =>
      intro h3
      have h4 := (W d (d + 1) (d + 2) (d + 3) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      rcases Nat.lt_or_ge (P d (d + 2)) j with h5 | h5
      · exact ⟨d + 1, by show P (d + 1) (d + 3) = j; have h3 : j ≤ P (d + 1) (d + 3) := h3; omega⟩
      · exact ih h5
  obtain ⟨a, ha⟩ := h2 (0 + j * n) (by have := h1 j; rw [show 0 + j * n + 2 = 2 + j * n by omega]; exact this)
  exact ⟨a, by rw [ha]; exact j3⟩
/-- every page contains a diagonal -/
theorem Sorted.exists_diagonal {p : Nat} (hp : p < k) : ∃ a, c a (a + 2) = p := by
  have h1 : ∀ r, ∃ a, r < k → P a (a + 2) % k = r := fun r => by
    rcases Nat.lt_or_ge r k with hr | hr
    · obtain ⟨a, ha⟩ := S.exists_number W hm hn hk hr
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => by omega⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h1
  obtain ⟨r, _, h2⟩ := surj_of_inj (fun r => c (f r) (f r + 2)) (fun r _ => lt _ _) (fun r s hr hs e => by
    rw [← hf r hr, ← hf s hs]
    exact (S.same _ _ _ _ (by omega) (by omega) (by omega) (by omega)).1 e) p hp
  exact ⟨_, h2⟩
include C
/-- the pages of a sorted drawing with the condition of `Width` -/
theorem Sorted.colouring {h : Nat → Nat → Nat → Nat} (H : ∀ p, p < k → Cyc (h p) n) (one : ∀ p a b, p < k → a + 2 ≤ b → b + 2 ≤ a + n → (h p a b = 1 ↔ c a b = p)) : Colouring c h n k m := by
  refine ⟨C, lt, fun p hp => ?_, one⟩
  obtain ⟨x, hx⟩ := S.exists_diagonal W hm hn hk lt hp
  refine S.page W (H p hp) hn (Nat.mod_lt (P x (x + 2)) hk) fun a b h1 h2 => ?_
  rw [one p a b hp h1 h2, ← hx]
  exact S.same _ _ _ _ h1 h2 (by omega) (by omega)
end

/-- A numbering for the pages of a drawing: a function on the diagonals, that is on the pairs `a, b` with `a + 2 ≤ b` and `b + 2 ≤ a + n`, where `b, a + n` is the same diagonal as `a, b`. -/
theorem BookDrawing.sorted {n k : Nat} (D : BookDrawing n k) (h0 : 0 < n) {P : Nat → Nat → Nat} (flip : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → P b (a + n) = P a b + k)
    (right : ∀ a b, a + 2 ≤ b → b + 3 ≤ a + n → P a b ≤ P a (b + 1)) (up : ∀ a b, a + 3 ≤ b → b + 2 ≤ a + n → P a b ≤ P (a + 1) b)
    (same : ∀ i j x y : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → x.val + 2 ≤ y.val → y.val + 2 ≤ x.val + n → (D.page i j = D.page x y ↔ P i.val j.val % k = P x.val y.val % k)) :
    Sorted (D.col h0) P n k := by
  refine ⟨flip, right, up, ?_⟩
  have C := D.circle h0
  -- every diagonal is a diagonal between two of the vertices `0, …, n - 1`
  have per : ∀ q a b, a + 2 ≤ b → b + 2 ≤ a + n → P (a + q * n) (b + q * n) % k = P a b % k := by
    intro q a b h1 h2
    induction q with
    | zero => simp
    | succ q ih =>
      have h3 := flip (a + q * n) (b + q * n) (by omega) (by omega)
      have h4 := flip (b + q * n) (a + q * n + n) (by omega) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc, h4, h3, Nat.add_mod_right, Nat.add_mod_right, ih]
  have base : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → ∃ i j : Fin n, i.val + 2 ≤ j.val ∧ j.val + 2 ≤ i.val + n ∧ D.col h0 a b = (D.page i j).val ∧ P a b % k = P i.val j.val % k := by
    intro a b h1 h2
    have h3 := Nat.mod_lt a h0
    have h4 := Nat.div_add_mod a n
    have h5 := per (a / n) (a % n) (a % n + (b - a)) (by omega) (by omega)
    rw [Nat.mul_comm] at h4
    rw [show a % n + a / n * n = a by omega, show a % n + (b - a) + a / n * n = b by omega] at h5
    have h6 : D.col h0 a b = D.col h0 (a % n) (a % n + (b - a)) := by
      unfold BookDrawing.col
      congr 2
      · exact Fin.ext (Nat.mod_mod _ _).symm
      · exact Fin.ext (by show b % n = (a % n + (b - a)) % n; rw [Nat.mod_add_mod, show a + (b - a) = b by omega])
    rcases Nat.lt_or_ge (a % n + (b - a)) n with h7 | h7
    · exact ⟨⟨a % n, h3⟩, ⟨a % n + (b - a), h7⟩, by show a % n + 2 ≤ a % n + (b - a); omega, by show a % n + (b - a) + 2 ≤ a % n + n; omega, h6.trans (D.col_val h0 ⟨a % n, h3⟩ ⟨a % n + (b - a), h7⟩), h5⟩
    · obtain ⟨d, hd⟩ : ∃ d, a % n + (b - a) = d + n := ⟨a % n + (b - a) - n, by omega⟩
      rw [hd] at h5 h6
      have h8 := flip d (a % n) (by omega) (by omega)
      rw [h8, Nat.add_mod_right] at h5
      rw [C.flip] at h6
      exact ⟨⟨d, by omega⟩, ⟨a % n, h3⟩, by show d + 2 ≤ a % n; omega, by show a % n + 2 ≤ d + n; omega, h6.trans (D.col_val h0 ⟨d, by omega⟩ ⟨a % n, h3⟩), h5⟩
  intro a b x y h1 h2 h3 h4
  obtain ⟨i, j, i1, i2, i3, i4⟩ := base a b h1 h2
  obtain ⟨u, v, u1, u2, u3, u4⟩ := base x y h3 h4
  rw [i3, i4, u3, u4, ← same i j u v i1 i2 u1 u2]
  exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
end KPageCrossing
