import KPageCrossing.Upper
import KPageCrossing.Graphs
/-! Graphs without triangles: few edges are short, and this gives a better lower bound. -/
namespace KPageCrossing

/-! ## Mantel's theorem -/
/-- the Cauchy-Schwarz inequality -/
theorem square_sum (f : Nat → Nat) (r : Nat) : sumN r f * sumN r f ≤ r * sumN r fun a => f a * f a := by
  have h1 : (sumN r fun a => sumN r fun b => 2 * (f a * f b)) = 2 * (sumN r f * sumN r f) := by
    simp only [sumN_mul, sumN_mul_right]
  have h2 : (sumN r fun a => sumN r fun b => (f a * f a + f b * f b)) = 2 * (r * sumN r fun a => f a * f a) := by
    simp only [sumN_add, sumN_const, sumN_mul]
    omega
  have h3 : (sumN r fun a => sumN r fun b => 2 * (f a * f b)) ≤ sumN r fun a => sumN r fun b => (f a * f a + f b * f b) := by
    refine sumN_le fun a _ => sumN_le fun b _ => ?_
    rcases Nat.le_total (f a) (f b) with h | h
    · obtain ⟨x, hx⟩ := Nat.le.dest h
      rw [← hx]; grind
    · obtain ⟨x, hx⟩ := Nat.le.dest h
      rw [← hx]; grind
  omega
/-- the sum over all ordered pairs is twice the sum over `a < b` -/
theorem sum_symm (g : Nat → Nat → Nat) (hs : ∀ a b, g a b = g b a) (h0 : ∀ a, g a a = 0) : ∀ r, (sumN r fun a => sumN r fun b => g a b) = 2 * t2 r g
  | 0 => rfl
  | r + 1 => by
    have ih := sum_symm g hs h0 r
    have e : (sumN (r + 1) fun a => sumN (r + 1) fun b => g a b) = (sumN r fun a => sumN r fun b => g a b) + (sumN r fun a => g a r) + ((sumN r fun b => g r b) + g r r) := by
      show (sumN r fun a => sumN (r + 1) fun b => g a b) + sumN (r + 1) (fun b => g r b) = _
      rw [show (sumN r fun a => sumN (r + 1) fun b => g a b) = sumN r fun a => (sumN r fun b => g a b) + g a r from rfl, sumN_add]; rfl
    rw [e, ih, t2_succ, h0, sumN_congr (F := fun b => g r b) (G := fun a => g a r) fun b _ => hs r b]
    omega
/-- A graph on `r` vertices without triangles has at most `r² / 4` edges. -/
theorem mantel (g : Nat → Nat → Nat) (hg : ∀ a b, g a b ≤ 1) (hs : ∀ a b, g a b = g b a) (h0 : ∀ a, g a a = 0) (r : Nat)
    (ht : ∀ a b c, a < r → b < r → c < r → g a b = 1 → g a c + g b c ≤ 1) : 4 * t2 r g ≤ r * r := by
  let deg : Nat → Nat := fun a => sumN r fun b => g a b
  have e1 : sumN r deg = 2 * t2 r g := sum_symm g hs h0 r
  -- the degrees of two adjacent vertices add up to at most `r`
  have h1 : (sumN r fun a => sumN r fun b => g a b * (deg a + deg b)) ≤ sumN r fun a => sumN r fun b => g a b * r := by
    refine sumN_le fun a ha => sumN_le fun b hb => ?_
    rcases bit_cases (hg a b) with h | h
    · rw [h]; omega
    · rw [h, Nat.one_mul, Nat.one_mul]
      show (sumN r fun c => g a c) + (sumN r fun c => g b c) ≤ r
      rw [← sumN_add]
      have := sumN_le (n := r) (F := fun c => g a c + g b c) (G := fun _ => 1) fun c hc => ht a b c ha hb hc h
      rwa [sumN_const, Nat.mul_one] at this
  have h2 : (sumN r fun a => sumN r fun b => g a b * r) = 2 * t2 r g * r := by
    rw [← e1, ← sumN_mul_right]
    exact sumN_congr fun a _ => sumN_mul_right r r _
  have h3 : (sumN r fun a => sumN r fun b => g a b * (deg a + deg b)) = 2 * sumN r fun a => deg a * deg a := by
    have a1 : (sumN r fun a => sumN r fun b => g a b * deg a) = sumN r fun a => deg a * deg a := sumN_congr fun a _ => sumN_mul_right r (deg a) _
    have a2 : (sumN r fun a => sumN r fun b => g a b * deg b) = sumN r fun a => deg a * deg a := by
      rw [sumN_comm]
      refine sumN_congr fun b _ => ?_
      rw [sumN_mul_right, sumN_congr (F := fun a => g a b) (G := fun a => g b a) fun a _ => hs a b]
    simp only [Nat.mul_add, sumN_add]
    rw [a1, a2]; omega
  have h4 := square_sum deg r
  rw [e1] at h4
  rw [h2, h3] at h1
  generalize sumN r (fun a => deg a * deg a) = q at *
  generalize t2 r g = e at *
  rcases Nat.eq_zero_or_pos e with h | h
  · subst h; omega
  · have h5 : r * (2 * q) ≤ r * (2 * e * r) := Nat.mul_le_mul_left r h1
    have h6 : e * (8 * e) ≤ e * (2 * (r * r)) := by
      have a1 : e * (8 * e) = 2 * (2 * e * (2 * e)) := by grind
      have a2 : e * (2 * (r * r)) = r * (2 * e * r) := by grind
      have a3 : r * (2 * q) = 2 * (r * q) := by grind
      omega
    have := Nat.le_of_mul_le_mul_left h6 h
    omega

/-! ## Short edges: windows of consecutive vertices on the circle -/
theorem t2_t2 (m n : Nat) (F : Nat → Nat → Nat → Nat → Nat) : t2 m (fun j j' => t2 n fun u v => F j j' u v) = t2 n fun u v => t2 m fun j j' => F j j' u v := by
  show t2 m (fun j j' => sumN n fun v => sumN v fun u => F j j' u v) = sumN n fun v => sumN v fun u => t2 m fun j j' => F j j' u v
  rw [t2_sumN]
  exact sumN_congr fun v _ => t2_sumN v m _
/-- the edges between vertices at distance `e` on the circle -/
theorem circle_pairs (g : Nat → Nat → Nat) (hs : ∀ a b, g a b = g b a) (n e : Nat) (h0 : 0 < e) (h1 : e < n) :
    sumN n (fun u => g u ((u + e) % n)) = t2 n fun u v => g u v * ((if v = u + e then 1 else 0) + if v = u + (n - e) then 1 else 0) := by
  have e1 : t2 n (fun u v => g u v * ((if v = u + e then 1 else 0) + if v = u + (n - e) then 1 else 0)) =
      t2 n (fun u v => if v = u + e then g u v else 0) + t2 n fun u v => if v = u + (n - e) then g u v else 0 := by
    rw [← t2_add]
    exact t2_congr fun u v _ _ => mul_ite_add _ _ _
  rw [e1, diag _ _ _ h0, diag _ _ _ (by omega), show n - (n - e) = e by omega]
  have h2 := sumN_split (fun u => g u ((u + e) % n)) (n - e) e
  rw [show n - e + e = n by omega] at h2
  rw [h2]
  congr 1
  · exact sumN_congr fun u hu => by rw [Nat.mod_eq_of_lt (by omega)]
  · refine sumN_congr fun u hu => ?_
    rw [show n - e + u + e = u + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hs, show n - e + u = u + (n - e) by omega]
/-- number of pairs with a given difference -/
theorem diff_count (m x : Nat) (hx : 1 ≤ x) : t2 m (fun j j' => if j' = j + x then 1 else 0) = m - x := by
  rw [diag (fun _ _ => 1) m x hx, sumN_const, Nat.mul_one]
/-- The edges in all windows of `i + 1` consecutive vertices on the circle. An edge of length `ℓ` lies in `i - ℓ` windows. -/
theorem window_sum (g : Nat → Nat → Nat) (hs : ∀ a b, g a b = g b a) (n i : Nat) (hi : i + 1 ≤ n) :
    sumN n (fun s => t2 (i + 1) fun j j' => g ((s + j) % n) ((s + j') % n)) = t2 n fun a b => g a b * ((i - (b - a - 1)) + (i - out n a b)) := by
  have h1 : ∀ j j', j < j' → j' < i + 1 → sumN n (fun s => g ((s + j) % n) ((s + j') % n)) =
      t2 n fun u v => g u v * ((if v = u + (j' - j) then 1 else 0) + if v = u + (n - (j' - j)) then 1 else 0) := by
    intro j j' h h'
    rw [← circle_pairs g hs n (j' - j) (by omega) (by omega), ← sumN_shift (fun u => g u ((u + (j' - j)) % n)) n (by omega) j]
    refine sumN_congr fun s _ => ?_
    show _ = g ((j + s) % n) (((j + s) % n + (j' - j)) % n)
    rw [Nat.mod_add_mod, Nat.add_comm s j, show j + s + (j' - j) = s + j' by omega]
  rw [← t2_sumN, t2_congr h1, t2_t2]
  refine t2_congr fun a b hab hb => ?_
  have h2 : t2 (i + 1) (fun j j' => g a b * ((if b = a + (j' - j) then 1 else 0) + if b = a + (n - (j' - j)) then 1 else 0)) =
      t2 (i + 1) fun j j' => g a b * ((if j' = j + (b - a) then 1 else 0) + if j' = j + (n - (b - a)) then 1 else 0) := by
    refine t2_congr fun j j' h h' => ?_
    congr 2
    · by_cases h3 : b = a + (j' - j)
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
    · by_cases h3 : b = a + (n - (j' - j))
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
  rw [h2, t2_mul, t2_add, diff_count _ _ (by omega), diff_count _ _ (by omega)]
  congr 1
  unfold out; omega
/-- In a graph without triangles, few edges are short. -/
theorem short_edges (g : Nat → Nat → Nat) (hg : ∀ a b, g a b ≤ 1) (hs : ∀ a b, g a b = g b a) (h0 : ∀ a, g a a = 0) (n i : Nat) (hi : i + 1 ≤ n)
    (ht : ∀ a b c, a < n → b < n → c < n → g a b = 1 → g a c + g b c ≤ 1) :
    4 * t2 n (fun a b => g a b * ((i - (b - a - 1)) + (i - out n a b))) ≤ n * ((i + 1) * (i + 1)) := by
  rw [← window_sum g hs n i hi, ← sumN_mul, ← sumN_const]
  refine sumN_le fun s _ => ?_
  have hn : 0 < n := by omega
  exact mantel (fun j j' => g ((s + j) % n) ((s + j') % n)) (fun _ _ => hg _ _) (fun _ _ => hs _ _) (fun _ => h0 _) (i + 1)
    fun a b c _ _ _ h => ht _ _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h

/-! ## Summation over the pages -/
section
variable (col : Nat → Nat → Nat) (k : Nat)
/-- the edges of the graph -/
def isEdge (a b : Nat) : Nat := if col a b < k then 1 else 0
theorem isEdge_le (a b : Nat) : isEdge col k a b ≤ 1 := by unfold isEdge; split <;> omega
theorem lev_edges_short (n i : Nat) : i * E col k n ≤ (t2 n fun a b => if col a b < k then lev n i a b else 0) + t2 n fun a b => isEdge col k a b * ((i - (b - a - 1)) + (i - out n a b)) := by
  unfold E
  rw [← t2_mul, ← t2_add]
  refine t2_le fun a b hab hb => ?_
  unfold lev out isEdge
  split <;> omega
variable (hs : ∀ a b, col a b = col b a) (h0 : ∀ a, k ≤ col a a) (n : Nat)
  (ht : ∀ a b c, a < n → b < n → c < n → col a b < k → col a c < k → col b c < k → False)
include hs h0 ht
theorem short_edges_col (i : Nat) (hi : i + 1 ≤ n) : 4 * t2 n (fun a b => isEdge col k a b * ((i - (b - a - 1)) + (i - out n a b))) ≤ n * ((i + 1) * (i + 1)) := by
  refine short_edges (isEdge col k) (isEdge_le col k) (fun a b => by unfold isEdge; rw [hs]) (fun a => by unfold isEdge; exact ite_eq_right (by have := h0 a; omega)) n i hi ?_
  intro a b c ha hb hc h
  unfold isEdge at *
  have h1 := ht a b c ha hb hc
  split at h
  · split <;> split <;> first | omega | exact absurd (h1 (by assumption) (by assumption) (by assumption)) id
  · omega
/-- the one-page inequality, summed over the pages, for a graph without triangles -/
theorem all_pages_triangle (q : Nat) (hq : 2 * q + 3 ≤ n) :
    sumN (q + 1) (fun i => 4 * (i * E col k n) + 8 * k * SQ n i) ≤ 4 * TG col k n + 4 * k * sumN (q + 1) (SP n) + n * sumN (q + 1) fun i => (i + 1) * (i + 1) := by
  have h := sumN_le (n := k) fun p _ => one_page (pg_le col p) n q hq
  rw [sumN_add, sumN_const, ← TG_pages, sumN_comm] at h
  have h1 : sumN (q + 1) (fun i => 4 * (i * E col k n) + 8 * k * SQ n i) ≤ sumN (q + 1) fun i => 4 * (sumN k fun p => Y (pg col p) n i + 2 * SQ n i) + n * ((i + 1) * (i + 1)) := by
    refine sumN_le fun i hi => ?_
    have h2 := lev_edges_short col k n i
    have h3 := short_edges_col col k hs h0 n ht i (by omega)
    rw [sumN_add, sumN_const, Y_pages_graph, show 8 * k * SQ n i = 4 * (k * (2 * SQ n i)) by grind]
    omega
  have h2 : (sumN (q + 1) fun i => 4 * (sumN k fun p => Y (pg col p) n i + 2 * SQ n i) + n * ((i + 1) * (i + 1))) =
      4 * (sumN (q + 1) fun i => sumN k fun p => Y (pg col p) n i + 2 * SQ n i) + n * sumN (q + 1) fun i => (i + 1) * (i + 1) := by
    rw [sumN_add, sumN_mul, sumN_mul]
  rw [show 4 * k * sumN (q + 1) (SP n) = 4 * (k * sumN (q + 1) (SP n)) by grind]
  omega
/-- the bound for `m = q + 1` -/
theorem triangle_bound (q : Nat) (hq : 2 * q + 3 ≤ n) :
    12 * ((q + 1) * q * E col k n) + 3 * k * ((q + 3) * (q + 2) * (q + 1) * q) ≤
      24 * TG col k n + n * ((q + 1) * (q + 2) * (2 * q + 3)) + 4 * k * n * ((q + 2) * (q + 1) * q) := by
  have h := all_pages_triangle col k hs h0 n ht q hq
  have key : ∀ m, m ≤ q + 1 → 6 * sumN m (fun i => 4 * (i * E col k n) + 8 * k * SQ n i) + 4 * k * n * ((m + 1) * m * (m - 1)) + n * (m * (m + 1) * (2 * m + 1)) =
      12 * (m * (m - 1) * E col k n) + 3 * k * ((m + 2) * (m + 1) * m * (m - 1)) + 24 * (k * sumN m (SP n)) + 6 * (n * sumN m fun i => (i + 1) * (i + 1)) := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      have ih := ih (by omega)
      have a1 := SP_closed n m (by omega)
      have a2 := SQ_closed n m (by omega)
      simp only [sumN, Nat.add_sub_cancel]
      generalize sumN m (fun i => 4 * (i * E col k n) + 8 * k * SQ n i) = s1 at *
      generalize sumN m (SP n) = s2 at *
      generalize (sumN m fun i => (i + 1) * (i + 1)) = s3 at *
      generalize SP n m = p at *
      generalize SQ n m = r at *
      generalize E col k n = e at *
      have c1 : k * (6 * p + m * (m + 1) * (m + 2)) = k * (3 * (n * (m * (m + 1)))) := by rw [a1]
      have c2 : k * (6 * r) = k * (m * (m + 1) * (m + 2)) := by rw [a2]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; grind
      · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel] at ih
        grind
  have h1 := key (q + 1) (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at h1
  rw [show 4 * k * sumN (q + 1) (SP n) = 4 * (k * sumN (q + 1) (SP n)) by grind] at h
  have e1 : (q + 1 + 1) * (q + 1) * q = (q + 2) * (q + 1) * q := rfl
  have e2 : (q + 1) * (q + 1 + 1) * (2 * (q + 1) + 1) = (q + 1) * (q + 2) * (2 * q + 3) := rfl
  have e3 : (q + 1 + 2) * (q + 1 + 1) * (q + 1) * q = (q + 3) * (q + 2) * (q + 1) * q := rfl
  rw [e1, e2, e3] at h1
  omega
end

/-! ## Arbitrary positions of the vertices -/
/-- the pages without the diagonal -/
def offDiag (col : Nat → Nat → Nat) (k a b : Nat) : Nat := if a = b then k else col a b
theorem offDiag_E (col : Nat → Nat → Nat) (k n : Nat) : E (offDiag col k) k n = E col k n := by
  refine t2_congr fun a b hab _ => ?_
  have h : offDiag col k a b = col a b := ite_eq_right (by omega)
  rw [h]
theorem offDiag_TG (col : Nat → Nat → Nat) (k n : Nat) : TG (offDiag col k) k n = TG col k n := by
  refine t4_congr fun a b c d hab hbc hcd _ => ?_
  have h : offDiag col k a c = col a c := ite_eq_right (by omega)
  have h' : offDiag col k b d = col b d := ite_eq_right (by omega)
  rw [h, h']
/-- A lower bound for `k`-page drawings of graphs without triangles: with `n` vertices and `e` edges, there are at least
`m (m - 1) e / 2 - n m (m + 1) (2 m + 1) / 24 - k n (m + 1) m (m - 1) / 6 + k (m + 2) (m + 1) m (m - 1) / 8` crossings, for every `m` with `1 ≤ m ≤ (n - 1) / 2`. -/
theorem triangle_free {n k m : Nat} (D : GraphDrawing n k) (h : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → D.page u v = none ∨ D.page v w = none ∨ D.page u w = none)
    (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) : 12 * (m * (m - 1)) * D.edges + 3 * k * ((m + 2) * (m + 1) * m * (m - 1)) ≤
      24 * D.crossings + n * (m * (m + 1) * (2 * m + 1)) + 4 * k * n * ((m + 1) * m * (m - 1)) := by
  obtain ⟨s, a1, a2⟩ := sorted (by omega) D.pos D.pos_inj
  rw [ordered_edges D s a1 a2, ordered_crossings D s a1 a2, ← offDiag_E, ← offDiag_TG]
  have inj : ∀ i j, i < n → j < n → i ≠ j → s i ≠ s j := by
    intro i j hi hj hij he
    rcases Nat.lt_or_gt_of_ne hij with h3 | h3
    · have := (a2 i j hi hj).2 h3; rw [he] at this; exact Nat.lt_irrefl _ this
    · have := (a2 j i hj hi).2 h3; rw [he] at this; exact Nat.lt_irrefl _ this
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have b := triangle_bound (offDiag (fun a b => code (D.page (s a) (s b))) k) k
    (fun a b => by
      unfold offDiag
      by_cases h3 : a = b
      · rw [ite_eq_left h3, ite_eq_left h3.symm]
      · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 h4.symm]
        exact congrArg code (D.page_symm _ _))
    (fun a => by unfold offDiag; rw [ite_eq_left rfl]; exact Nat.le_refl _) n
    (fun a b c ha hb hc c1 c2 c3 => by
      have d1 : a ≠ b := fun h3 => by unfold offDiag at c1; rw [ite_eq_left h3] at c1; exact Nat.lt_irrefl _ c1
      have d2 : a ≠ c := fun h3 => by unfold offDiag at c2; rw [ite_eq_left h3] at c2; exact Nat.lt_irrefl _ c2
      have d3 : b ≠ c := fun h3 => by unfold offDiag at c3; rw [ite_eq_left h3] at c3; exact Nat.lt_irrefl _ c3
      unfold offDiag at c1 c2 c3
      rw [ite_eq_right d1] at c1; rw [ite_eq_right d2] at c2; rw [ite_eq_right d3] at c3
      rcases h (s a) (s b) (s c) (inj a b ha hb d1) (inj b c hb hc d3) (inj a c ha hc d2) with h3 | h3 | h3
      · exact (code_lt _).1 c1 h3
      · exact (code_lt _).1 c3 h3
      · exact (code_lt _).1 c2 h3)
    q (by omega)
  rw [Nat.add_sub_cancel]
  have e1 : (q + 1) * (q + 1 + 1) * (2 * (q + 1) + 1) = (q + 1) * (q + 2) * (2 * q + 3) := rfl
  have e2 : (q + 1 + 2) * (q + 1 + 1) * (q + 1) * q = (q + 3) * (q + 2) * (q + 1) * q := rfl
  have e3 : (q + 1 + 1) * (q + 1) * q = (q + 2) * (q + 1) * q := rfl
  rw [e1, e2, e3, Nat.mul_assoc]
  exact b
end KPageCrossing
