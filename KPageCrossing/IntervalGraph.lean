import KPageCrossing.Interval
import KPageCrossing.Triangle
/-! Interval graphs on one page: the constant in the crossing lemma is `1 / 4`. -/
namespace KPageCrossing.Intervals

/-! ## Quadruples of vertices, sorted by their last vertex -/
/-- a sum over all quadruples -/
def quad (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : Nat := sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => F a b c d
theorem quad_rotate (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : quad n (fun a b c d => F b c d a) = quad n F := by
  unfold quad
  rw [sumN_comm]
  refine sumN_congr fun b _ => ?_
  rw [sumN_comm]
  refine sumN_congr fun c _ => ?_
  exact sumN_comm _ _ _
theorem quad_cube (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) :
    quad n (fun i u y z => if u < i ∧ y < i ∧ z < i then F i u y z else 0) = sumN n fun i => sumN i fun u => sumN i fun y => sumN i fun z => F i u y z := by
  refine sumN_congr fun i hi => ?_
  rw [← sumN_lt _ i n (by omega)]
  refine sumN_congr fun u _ => ?_
  by_cases h1 : u < i
  · rw [ite_eq_left h1, ← sumN_lt _ i n (by omega)]
    refine sumN_congr fun y _ => ?_
    by_cases h2 : y < i
    · rw [ite_eq_left h2, ← sumN_lt _ i n (by omega)]
      refine sumN_congr fun z _ => ?_
      show (if u < i ∧ y < i ∧ z < i then F i u y z else 0) = if z < i then F i u y z else 0
      by_cases h3 : z < i
      · rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left h3]
      · rw [ite_eq_right fun h => h3 h.2.2, ite_eq_right h3]
    · rw [ite_eq_right h2]
      exact (sumN_congr fun z _ => ite_eq_right fun (h : u < i ∧ y < i ∧ z < i) => h2 h.2.1).trans (sumN_zero n)
  · rw [ite_eq_right h1]
    refine (sumN_congr fun y _ => ?_).trans (sumN_zero n)
    exact (sumN_congr fun z _ => ite_eq_right fun (h : u < i ∧ y < i ∧ z < i) => h1 h.1).trans (sumN_zero n)
/-- the quadruples in which one of the four numbers is larger than the three others -/
theorem quad_corners (n : Nat) (G : Nat → Nat → Nat → Nat → Nat) :
    quad n (fun a b c d => (if b < a ∧ c < a ∧ d < a then G a b c d else 0) + (if c < b ∧ d < b ∧ a < b then G a b c d else 0) + (if d < c ∧ a < c ∧ b < c then G a b c d else 0) +
      if a < d ∧ b < d ∧ c < d then G a b c d else 0) = sumN n fun i => sumN i fun u => sumN i fun y => sumN i fun z => G i u y z + G z i u y + G y z i u + G u y z i := by
  let C : (Nat → Nat → Nat → Nat → Nat) → Nat → Nat → Nat → Nat → Nat := fun F i u y z => if u < i ∧ y < i ∧ z < i then F i u y z else 0
  let F2 : Nat → Nat → Nat → Nat → Nat := fun i u y z => G z i u y
  let F3 : Nat → Nat → Nat → Nat → Nat := fun i u y z => G y z i u
  let F4 : Nat → Nat → Nat → Nat → Nat := fun i u y z => G u y z i
  have h2 : quad n (fun a b c d => C F2 b c d a) = quad n (C F2) := quad_rotate n _
  have h3 : quad n (fun a b c d => C F3 c d a b) = quad n (C F3) := (quad_rotate n fun a b c d => C F3 b c d a).trans (quad_rotate n _)
  have h4 : quad n (fun a b c d => C F4 d a b c) = quad n (C F4) := (quad_rotate n fun a b c d => C F4 c d a b).trans ((quad_rotate n fun a b c d => C F4 b c d a).trans (quad_rotate n _))
  have h5 : quad n (fun a b c d => C G a b c d + C F2 b c d a + C F3 c d a b + C F4 d a b c) = quad n (C G) + quad n (fun a b c d => C F2 b c d a) + quad n (fun a b c d => C F3 c d a b) + quad n fun a b c d => C F4 d a b c := by
    simp only [quad, sumN_add]
  refine Eq.trans h5 ?_
  rw [h2, h3, h4, quad_cube, quad_cube, quad_cube, quad_cube, ← sumN_add, ← sumN_add, ← sumN_add]
  refine sumN_congr fun i _ => ?_
  simp only [sumN_add]; rfl
theorem quad_split (n : Nat) (G : Nat → Nat → Nat → Nat → Nat) :
    sumN n (fun i => sumN i fun u => sumN i fun y => sumN i fun z => G i u y z + G z i u y + G y z i u + G u y z i) ≤ quad n G := by
  rw [← quad_corners]
  refine sumN_le fun a _ => sumN_le fun b _ => sumN_le fun c _ => sumN_le fun d _ => ?_
  show (if b < a ∧ c < a ∧ d < a then G a b c d else 0) + (if c < b ∧ d < b ∧ a < b then G a b c d else 0) + (if d < c ∧ a < c ∧ b < c then G a b c d else 0) + (if a < d ∧ b < d ∧ c < d then G a b c d else 0) ≤ G a b c d
  split <;> split <;> split <;> split <;> omega
/-- If only quadruples of different numbers count, then these are all quadruples. -/
theorem quad_split_ge (n : Nat) (G : Nat → Nat → Nat → Nat → Nat) (hG : ∀ a b c d, G a b c d ≠ 0 → a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    quad n G ≤ sumN n fun i => sumN i fun u => sumN i fun y => sumN i fun z => G i u y z + G z i u y + G y z i u + G u y z i := by
  rw [← quad_corners]
  refine sumN_le fun a _ => sumN_le fun b _ => sumN_le fun c _ => sumN_le fun d _ => ?_
  show G a b c d ≤ (if b < a ∧ c < a ∧ d < a then G a b c d else 0) + (if c < b ∧ d < b ∧ a < b then G a b c d else 0) + (if d < c ∧ a < c ∧ b < c then G a b c d else 0) + (if a < d ∧ b < d ∧ c < d then G a b c d else 0)
  by_cases h : G a b c d = 0
  · rw [h]; exact Nat.zero_le _
  · have := hG a b c d h
    split <;> split <;> split <;> split <;> omega

/-! ## The crossings of a drawing -/
section
variable {n : Nat} {adj : Nat → Nat → Nat} (h01 : ∀ a b, adj a b ≤ 1) (hsy : ∀ a b, adj a b = adj b a) (hint : ∀ h i j, h < i → i < j → j < n → adj h j = 1 → adj h i = 1)
include hsy
/-- A sum of lower bounds for the numbers of crossings with a given last vertex. Here `P i` is the position of the vertex `i` in the drawing. -/
theorem crossings_by_last (P : Nat → Nat) (hP : ∀ a b, a < n → b < n → P a = P b → a = b) (B : Nat → Nat)
    (hB : ∀ i, i < n → ∀ K : Nat → Nat, (∀ y z, y < i → z < i → K y = K z → y = z) → B i ≤ 2 * sumN i fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then adj y i * adj u z else 0) :
    sumN n B ≤ 2 * quad n fun a b c d => if P a < P b ∧ P b < P c ∧ P c < P d then adj a c * adj b d else 0 := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 (quad_split n _))
  rw [← sumN_mul]
  refine sumN_le fun i hi => ?_
  have hM : ∀ v, v < n → P v ≤ sumN n P := fun v hv => Nat.le_trans (Nat.le_add_left _ _) (sumN_mono P (show v + 1 ≤ n by omega))
  let K : Nat → Nat := fun v => if P i < P v then P v else P v + (sumN n P + 1)
  refine Nat.le_trans (hB i hi K fun y z hy hz h => ?_) (Nat.mul_le_mul_left 2 (sumN_le fun u hu => sumN_le fun y hy => sumN_le fun z hz => ?_))
  · have a1 := hM y (by omega)
    have a2 := hM z (by omega)
    refine hP y z (by omega) (by omega) ?_
    simp only [K] at h
    split at h <;> split at h <;> omega
  · have a1 := hM u (by omega)
    have a2 := hM y (by omega)
    have a3 := hM z (by omega)
    have b1 : P u ≠ P i := fun h => by have := hP u i (by omega) hi h; omega
    have b2 : P y ≠ P i := fun h => by have := hP y i (by omega) hi h; omega
    have b3 : P z ≠ P i := fun h => by have := hP z i (by omega) hi h; omega
    by_cases ho : K u < K y ∧ K y < K z
    · rw [ite_eq_left ho]
      rw [hsy z u, hsy i y, Nat.mul_comm (adj u z)]
      have : (P i < P u ∧ P u < P y ∧ P y < P z) ∨ (P z < P i ∧ P i < P u ∧ P u < P y) ∨ (P y < P z ∧ P z < P i ∧ P i < P u) ∨ (P u < P y ∧ P y < P z ∧ P z < P i) := by
        simp only [K] at ho
        split at ho <;> split at ho <;> split at ho <;> omega
      rcases this with h | h | h | h
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_left h]; omega
    · rw [ite_eq_right ho]; exact Nat.zero_le _
include h01 hint
/-- A lower bound for the number of crossings that depends only on the numbers `dg adj i`. -/
theorem crossings_ordered (P : Nat → Nat) (hP : ∀ a b, a < n → b < n → P a = P b → a = b) :
    sumN n (fun i => sumN (dg adj i) fun j => dg adj (i - (dg adj i - j)) * (j - 2)) ≤ 2 * quad n fun a b c d => if P a < P b ∧ P b < P c ∧ P c < P d then adj a c * adj b d else 0 :=
  crossings_by_last hsy P hP _ fun _ hi K hK => last_vertex h01 hsy hint hi K hK
omit hsy in
/-- the lower bound for a graph whose vertices are sorted by the left ends of the intervals -/
theorem interval_ordered (h0 : 0 < n) {c : Nat} (hc : sumN n (fun i => sumN (dg adj i) fun j => dg adj (i - (dg adj i - j)) * (j - 2)) ≤ 2 * c) {m : Nat} (hm : 2 ≤ m) :
    27 * (m * m) * sumN n (fun i => dg adj i - 2) ≤ 4 * c + 54 * (m * m * (m + 1)) * n := by
  let r : Int → Nat := fun z => (z % n).toNat
  let x : Int → Int := fun z => ((dg adj (r z) - 2 : Nat) : Int)
  have hn : (0 : Int) < n := by omega
  have rlt : ∀ z, r z < n := fun z => by
    have h1 := Int.emod_nonneg z (show (n : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos z hn
    show (z % n).toNat < n; omega
  have rnat : ∀ i : Nat, i < n → r i = i := fun i hi => by
    show ((i : Int) % n).toNat = i
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hp : ∀ z, x (z + n) = x z := fun z => by
    show ((dg adj ((z + n) % n).toNat - 2 : Nat) : Int) = _
    rw [Int.add_emod_right]
  have hs : ∀ z, x (z + 1) ≤ x z + 1 := fun z => by
    have h1 := Int.emod_nonneg z (show (n : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos z hn
    have h3 : (z + 1) % n = (z % n + 1) % n := by rw [Int.emod_add_emod]
    by_cases h4 : z % n + 1 < n
    · have h5 : r (z + 1) = r z + 1 := by
        show ((z + 1) % n).toNat = (z % n).toNat + 1
        rw [h3, Int.emod_eq_of_lt (by omega) h4]; omega
      have h6 := dg_step h01 hint (i := r z) (by have := rlt (z + 1); omega)
      show ((dg adj (r (z + 1)) - 2 : Nat) : Int) ≤ ((dg adj (r z) - 2 : Nat) : Int) + 1
      rw [h5]; omega
    · have h5 : r (z + 1) = 0 := by
        show ((z + 1) % n).toNat = 0
        rw [h3, show z % n + 1 = n by omega, Int.emod_self]; rfl
      show ((dg adj (r (z + 1)) - 2 : Nat) : Int) ≤ ((dg adj (r z) - 2 : Nat) : Int) + 1
      rw [h5, show dg adj 0 = 0 from rfl]; omega
  have h1 := seq_bound (S := 6 * m + n) hp hm hs (fun z => Int.natCast_nonneg _) (by omega)
  have h2 : sumZ n (fun i => x i) = (sumN n (fun i => dg adj i - 2) : Int) := by
    rw [← sumZ_cast]
    exact sumZ_congr fun i hi => by show ((dg adj (r i) - 2 : Nat) : Int) = _; rw [rnat i hi]
  have h3 : seqSum n (6 * m + n) x ≤ (sumN n (fun i => sumN (dg adj i) fun j => dg adj (i - (dg adj i - j)) * (j - 2)) : Int) := by
    rw [← sumZ_cast]
    refine sumZ_le fun i hi => ?_
    have a1 := dg_le h01 i
    have a2 : x i = ((dg adj i - 2 : Nat) : Int) := by show ((dg adj (r i) - 2 : Nat) : Int) = _; rw [rnat i hi]
    rw [a2, sumZ_tail _ (show dg adj i ≤ 6 * m + n by omega) fun s h _ => by rw [pp_of_nonpos (by omega), Int.mul_zero], ← sumN_rev, ← sumZ_cast]
    refine sumZ_le fun s hs => ?_
    have a3 : x (i - (s + 1)) = ((dg adj (i - (s + 1)) - 2 : Nat) : Int) := by
      rw [show (i : Int) - (s + 1) = ((i - (s + 1) : Nat) : Int) by omega]
      show ((dg adj (r ((i - (s + 1) : Nat) : Int)) - 2 : Nat) : Int) = _; rw [rnat _ (by omega)]
    have a4 : pp (((dg adj i - 2 : Nat) : Int) - (s + 1)) = ((dg adj i - 1 - s - 2 : Nat) : Int) := by unfold pp; split <;> omega
    rw [a3, a4, show dg adj i - (dg adj i - 1 - s) = s + 1 by omega, ← Int.natCast_mul]
    exact Int.ofNat_le.2 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  rw [h2] at h1
  have h4 : 27 * ((m : Int) * m) * (sumN n (fun i => dg adj i - 2) : Int) ≤ 4 * (c : Int) + 54 * (m * m * (m + 1)) * n := by omega
  exact_mod_cast h4
end

/-! ## The bound for all interval graphs -/
theorem interval_arithmetic {e E n c : Nat} (hn : 0 < n) (h1 : e ≤ E + 2 * n) (h2 : ∀ m, 2 ≤ m → 27 * (m * m) * E ≤ 4 * c + 54 * (m * m * (m + 1)) * n) : e * e * e ≤ 4 * (n * n) * c + 12 * n * (e * e) := by
  rcases Nat.le_total e (12 * n) with h3 | h3
  · have := Nat.mul_le_mul_right (e * e) h3
    rw [Nat.mul_assoc e e e]; omega
  · have hd := Nat.div_add_mod E (3 * n)
    have hr := Nat.mod_lt E (show 0 < 3 * n by omega)
    generalize E / (3 * n) = m at *
    generalize E % (3 * n) = r at *
    have hm : 2 ≤ m := by
      apply Classical.byContradiction
      intro h
      have : 3 * n * m ≤ 3 * n * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have h4 := Nat.mul_le_mul_left (n * n) (h2 m hm)
    -- the same with integers
    have i1 : (E : Int) = 3 * (m * n) + r := by
      have : ((3 * n * m + r : Nat) : Int) = E := by rw [hd]
      rw [← this]; push_cast; grind
    have i4 : (n : Int) * n * (27 * (m * m) * E) ≤ n * n * (4 * c + 54 * (m * m * (m + 1)) * n) := by exact_mod_cast h4
    obtain ⟨X, hX⟩ : ∃ X : Int, X = E + 2 * n := ⟨_, rfl⟩
    have b1 : 0 ≤ (X - e) * (X * (X - 12 * n) + e * (e - 12 * n) + X * e) :=
      Int.mul_nonneg (by omega) (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega)))
    obtain ⟨M, hM⟩ : ∃ M : Int, M = m * n := ⟨_, rfl⟩
    have b0 : 0 ≤ M := by rw [hM]; exact Int.mul_nonneg (by omega) (by omega)
    have b2 : 0 ≤ M * r * (3 * n - r) := Int.mul_nonneg (Int.mul_nonneg b0 (by omega)) (by omega)
    have b3 : 0 ≤ (r : Int) * r * (3 * n - r) := Int.mul_nonneg (square_nonneg _) (by omega)
    have b4 : 0 ≤ n * M * r := Int.mul_nonneg (Int.mul_nonneg (by omega) b0) (by omega)
    have b5 : (0 : Int) ≤ n * r * r := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have b6 : (0 : Int) ≤ n * n * M := Int.mul_nonneg (square_nonneg _) b0
    have b7 : (0 : Int) ≤ n * n * r := Int.mul_nonneg (square_nonneg _) (by omega)
    have b8 : (0 : Int) ≤ n * n * n := Int.mul_nonneg (square_nonneg _) (by omega)
    have key : 4 * ((n : Int) * n) * c + 12 * n * (e * e) - e * e * e = (n * n * (4 * c + 54 * (m * m * (m + 1)) * n) - n * n * (27 * (m * m) * E)) +
        (X - e) * (X * (X - 12 * n) + e * (e - 12 * n) + X * e) + (9 * (M * r * (3 * n - r)) + r * r * (3 * n - r) + 9 * (n * M * r) + 3 * (n * r * r) + 108 * (n * n * M) + 36 * (n * n * r) + 40 * (n * n * n)) := by
      rw [hX, i1, hM]
      clear b0 b1 b2 b3 b4 b5 b6 b7 b8 i4 h4 h2 hd hr h1 h3 i1 hX hM hm
      grind
    have : (e : Int) * e * e ≤ 4 * (n * n) * c + 12 * n * (e * e) := by omega
    exact_mod_cast this
end KPageCrossing.Intervals

namespace KPageCrossing
open Intervals in
/-- the crossings of a drawing on one page as a sum over all quadruples of vertices -/
theorem crossings_quad {n : Nat} (D : GraphDrawing n 1) (s : Nat → Fin n) (hs : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i)) :
    D.crossings = quad n fun a b c d => if D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d) then
      (if D.page (s a) (s c) ≠ none then 1 else 0) * (if D.page (s b) (s d) ≠ none then 1 else 0) else 0 := by
  unfold GraphDrawing.crossings quad
  simp only [hs]
  refine sumN_congr fun a _ => sumN_congr fun b _ => sumN_congr fun c _ => sumN_congr fun d _ => ?_
  by_cases c1 : D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)
  · rw [ite_eq_left (c := D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)) c1]
    generalize D.page (s a) (s c) = o
    generalize D.page (s b) (s d) = o'
    cases o with
    | none => simp
    | some z =>
      cases o' with
      | none => simp
      | some z' =>
        rw [ite_eq_left ⟨c1, by simp, congrArg some (Fin.ext (by omega))⟩]; simp
  · rw [ite_eq_right fun h' => c1 h'.1, ite_eq_right c1]
open Intervals in
/-- Interval graphs: let two different vertices `u` and `v` be adjacent if and only if the intervals from `l u` to `r u` and from `l v` to `r v` have a common point. Then every drawing on one page has at least
`e³ / (4 n²) - 3 e² / n` crossings. The ladders are interval graphs, so the constant `1 / 4` is best possible. -/
theorem one_page_interval {n : Nat} (D : GraphDrawing n 1) (l r : Fin n → Nat) (hlr : ∀ v, l v ≤ r v) (h : ∀ u v, u ≠ v → (D.page u v ≠ none ↔ l u ≤ r v ∧ l v ≤ r u)) :
    D.edges * D.edges * D.edges ≤ 4 * (n * n) * D.crossings + 12 * n * (D.edges * D.edges) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [GraphDrawing.edges, sumFin]
  -- the vertices in the order of the left ends
  let key : Fin n → Nat := fun v => l v * n + v.val
  have key_le : ∀ u v, key u ≤ key v → l u ≤ l v := fun u v hk => by
    apply Classical.byContradiction
    intro h'
    have h1 : (l v + 1) * n ≤ l u * n := Nat.mul_le_mul_right n (by omega)
    have h2 := v.isLt
    rw [Nat.add_mul] at h1
    change l u * n + u.val ≤ l v * n + v.val at hk
    omega
  have key_inj : ∀ u v, key u = key v → u = v := fun u v hk => by
    have h1 : l u = l v := Nat.le_antisymm (key_le u v (Nat.le_of_eq hk)) (key_le v u (Nat.le_of_eq hk.symm))
    change l u * n + u.val = l v * n + v.val at hk
    rw [h1] at hk
    exact Fin.ext (by omega)
  obtain ⟨s, h1, h2⟩ := sorted h0 key key_inj
  have s_ne : ∀ i j, i < n → j < n → i ≠ j → s i ≠ s j := fun i j hi hj hij h' => by
    have a1 := h2 i j hi hj
    have a2 := h2 j i hj hi
    rw [h'] at a1 a2; omega
  have s_le : ∀ i j, i < j → j < n → l (s i) ≤ l (s j) := fun i j hij hj => key_le _ _ (Nat.le_of_lt ((h2 i j (by omega) hj).2 hij))
  let adj : Nat → Nat → Nat := fun i j => if D.page (s i) (s j) ≠ none then 1 else 0
  let P : Nat → Nat := fun i => D.pos (s i)
  have h01 : ∀ a b, adj a b ≤ 1 := fun a b => by show (if _ then 1 else 0) ≤ 1; split <;> omega
  have hsy : ∀ a b, adj a b = adj b a := fun a b => by show (if D.page (s a) (s b) ≠ none then 1 else 0) = _; rw [D.page_symm]
  have hint : ∀ h i j, h < i → i < j → j < n → adj h j = 1 → adj h i = 1 := by
    intro a i j hai hij hj h3
    have h4 : D.page (s a) (s j) ≠ none := Classical.byContradiction fun h' => by
      have : adj a j = 0 := ite_eq_right h'
      omega
    have h5 := (h _ _ (s_ne a j (by omega) hj (by omega))).1 h4
    have h6 := s_le a i hai (by omega)
    have h7 := s_le i j hij hj
    have h8 := hlr (s i)
    exact ite_eq_left ((h _ _ (s_ne a i (by omega) (by omega) (by omega))).2 ⟨by omega, by omega⟩)
  have hP : ∀ a b, a < n → b < n → P a = P b → a = b := fun a b ha hb h' => Classical.byContradiction fun h3 => s_ne a b ha hb h3 (D.pos_inj _ _ h')
  -- the number of edges
  have he : D.edges = sumN n (dg adj) := by
    let F : Nat → Nat → Nat := fun a b => if P a < P b then adj a b else 0
    have e1 : D.edges = sumN n fun a => sumN n fun b => F a b := by
      unfold GraphDrawing.edges
      simp only [h1]
      refine sumN_congr fun a _ => sumN_congr fun b _ => ?_
      show _ = if D.pos (s a) < D.pos (s b) then (if D.page (s a) (s b) ≠ none then 1 else 0) else 0
      by_cases c1 : D.pos (s a) < D.pos (s b)
      · by_cases c2 : D.page (s a) (s b) ≠ none
        · rw [ite_eq_left ⟨c1, c2⟩, ite_eq_left c1, ite_eq_left c2]
        · rw [ite_eq_right fun h' => c2 h'.2, ite_eq_left c1, ite_eq_right c2]
      · rw [ite_eq_right fun h' => c1 h'.1, ite_eq_right c1]
    have e2 : sumN n (fun a => sumN n fun b => F b a) = sumN n fun a => sumN n fun b => F a b := sumN_comm _ _ _
    have e3 := sum_symm (fun a b => F a b + F b a) (fun a b => Nat.add_comm _ _) (fun a => by show (if P a < P a then _ else 0) + (if P a < P a then _ else 0) = 0; rw [ite_eq_right (Nat.lt_irrefl _)]) n
    simp only [sumN_add] at e3
    have e4 : t2 n (fun a b => F a b + F b a) = sumN n (dg adj) := by
      refine sumN_congr fun b hb => sumN_congr fun a ha => ?_
      show (if P a < P b then adj a b else 0) + (if P b < P a then adj b a else 0) = adj a b
      have c1 : P a ≠ P b := fun h' => by have := hP a b (by omega) hb h'; omega
      rw [hsy b a]
      rcases Nat.lt_or_gt_of_ne c1 with c | c
      · rw [ite_eq_left c, ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right (by omega), ite_eq_left c]; omega
    rw [e4, ← e1] at e3
    have e5 : sumN n (fun a => sumN n fun b => F b a) = D.edges := by rw [e2, e1]
    rw [e5] at e3
    omega
  have hc := crossings_quad D s h1
  have h3 := crossings_ordered h01 hsy hint P hP
  rw [← hc] at h3
  have h4 : sumN n (dg adj) ≤ sumN n (fun i => dg adj i - 2) + 2 * n := by
    have := sumN_le (n := n) (F := dg adj) (G := fun i => dg adj i - 2 + 2) fun i _ => by omega
    rw [sumN_add, sumN_const] at this; omega
  rw [he]
  exact interval_arithmetic h0 h4 fun m hm => interval_ordered h01 hint h0 h3 hm
end KPageCrossing
