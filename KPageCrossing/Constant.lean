import KPageCrossing.Degree
/-! `k` pages: drawings with few crossings. Pairs of vertices at distance at most `S` on the spine are distributed over the pages by the residue of their distance.
In addition, every page gets `f` consecutive classes of parallel edges `a + b = s`. -/
namespace KPageCrossing

/-! ## A drawing for every colouring of the pairs `a < b` -/
/-- the drawing with the vertices `0, …, n - 1` in this order and the edge `a b`, `a < b`, on the page `col a b`; there is no edge if `col a b ≥ k` -/
def drawingOf (col : Nat → Nat → Nat) (n k : Nat) : GraphDrawing n k where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := if h : col (min i.val j.val) (max i.val j.val) < k then some ⟨_, h⟩ else none
  page_symm i j := by
    have h1 : min i.val j.val = min j.val i.val := by omega
    have h2 : max i.val j.val = max j.val i.val := by omega
    rw [h1, h2]
theorem drawingOf_spec (col : Nat → Nat → Nat) (n k : Nat) (h0 : 0 < n) : (drawingOf col n k).edges = E col k n ∧ (drawingOf col n k).crossings = TG col k n := by
  obtain ⟨s, h1, h2⟩ := sorted h0 (drawingOf col n k).pos (drawingOf col n k).pos_inj
  have hs : ∀ i, i < n → (s i).val = i := by
    -- `s` is increasing
    have a1 : ∀ i j, i < n → j < n → ((s i).val < (s j).val ↔ i < j) := h2
    have low : ∀ i, i < n → i ≤ (s i).val := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have := (a1 i (i + 1) (by omega) hi).2 (by omega)
        omega
    have high : ∀ t i, i + t + 1 = n → (s i).val ≤ i := by
      intro t
      induction t with
      | zero => intro i hi; have := (s i).isLt; omega
      | succ t ih =>
        intro i hi
        have := ih (i + 1) (by omega)
        have := (a1 i (i + 1) (by omega) (by omega)).2 (by omega)
        omega
    intro i hi
    have := low i hi
    have := high (n - 1 - i) i (by omega)
    omega
  have hc : ∀ a b, a < b → b < n → code ((drawingOf col n k).page (s a) (s b)) = if col a b < k then col a b else k := by
    intro a b hab hb
    show code (if h : col (min (s a).val (s b).val) (max (s a).val (s b).val) < k then some ⟨_, h⟩ else none) = _
    rw [hs a (by omega), hs b hb, show min a b = a by omega, show max a b = b by omega]
    by_cases h : col a b < k
    · rw [dite_eq_left h, ite_eq_left h]; rfl
    · rw [dite_eq_right h, ite_eq_right h]; rfl
  rw [ordered_edges _ s h1 h2, ordered_crossings _ s h1 h2]
  constructor
  · unfold E
    refine t2_congr fun a b hab hb => ?_
    show (if code ((drawingOf col n k).page (s a) (s b)) < k then 1 else 0) = _
    rw [hc a b hab hb]
    by_cases h : col a b < k
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (Nat.lt_irrefl k), ite_eq_right h]
  · unfold TG
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    show (if code ((drawingOf col n k).page (s a) (s c)) < k ∧ code ((drawingOf col n k).page (s a) (s c)) = code ((drawingOf col n k).page (s b) (s d)) then 1 else 0) = _
    rw [hc a c (by omega) (by omega), hc b d (by omega) hd]
    by_cases h : col a c < k <;> by_cases h' : col b d < k
    · rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_left h, ite_eq_right h', ite_eq_right fun x => by omega, ite_eq_right fun x => by omega]
    · rw [ite_eq_right h, ite_eq_right fun x => absurd x.1 (Nat.lt_irrefl k), ite_eq_right fun x => h x.1]
    · rw [ite_eq_right h, ite_eq_right fun x => absurd x.1 (Nat.lt_irrefl k), ite_eq_right fun x => h x.1]

/-! ## Residues -/
/-- If two ones of a sequence of zeros and ones have distance at least `k`, there are at most `(L + k - 1) / k` ones among the first `L` elements. -/
theorem sparse (k : Nat) (F : Nat → Nat) (h1 : ∀ i, F i ≤ 1) (h2 : ∀ i j, i < j → F i ≠ 0 → F j ≠ 0 → i + k ≤ j) (L : Nat) : k * sumN L F ≤ L + (k - 1) := by
  have key : ∀ L, sumN L F = 0 ∨ ∃ l, l < L ∧ F l ≠ 0 ∧ k * sumN L F ≤ l + k := by
    intro L
    induction L with
    | zero => exact Or.inl rfl
    | succ L ih =>
      have h3 := h1 L
      simp only [sumN]
      by_cases h : F L = 0
      · rw [h, Nat.add_zero]
        rcases ih with h4 | ⟨l, h4, h5, h6⟩
        · exact Or.inl h4
        · exact Or.inr ⟨l, by omega, h5, h6⟩
      · refine Or.inr ⟨L, by omega, h, ?_⟩
        rw [show F L = 1 by omega, Nat.mul_add, Nat.mul_one]
        rcases ih with h4 | ⟨l, h4, h5, h6⟩
        · rw [h4]; omega
        · have := h2 l L h4 h5 h; omega
  rcases key L with h | ⟨l, h3, _, h4⟩
  · rw [h]; omega
  · omega
theorem mod_gap {k x y : Nat} (hxy : x < y) (h : x % k = y % k) : x + k ≤ y := by
  have h1 := Nat.div_add_mod x k
  have h2 := Nat.div_add_mod y k
  have h3 : x / k < y / k := by
    rcases Nat.lt_or_ge (x / k) (y / k) with h4 | h4
    · exact h4
    · have := Nat.mul_le_mul_left k h4; omega
  have h4 := Nat.mul_le_mul_left k h3
  rw [Nat.mul_succ] at h4
  omega

/-- number of distances `d` with `j < d ≤ S` and residue `p` -/
def nr (k S p j : Nat) : Nat := sumN (S - j) fun i => if (j + 1 + i) % k = p then 1 else 0
theorem nr_le (k S p j : Nat) : k * nr k S p j ≤ (S - j) + (k - 1) := by
  refine sparse k _ (fun i => by split <;> omega) (fun i i' hi h1 h2 => ?_) (S - j)
  have e1 : (j + 1 + i) % k = p := by
    by_cases h : (j + 1 + i) % k = p
    · exact h
    · rw [ite_eq_right h] at h1; exact absurd rfl h1
  have e2 : (j + 1 + i') % k = p := by
    by_cases h : (j + 1 + i') % k = p
    · exact h
    · rw [ite_eq_right h] at h2; exact absurd rfl h2
  have := mod_gap (show j + 1 + i < j + 1 + i' by omega) (e1.trans e2.symm)
  omega
theorem nr_sum (k S j : Nat) (hk : 1 ≤ k) : (sumN k fun p => nr k S p j) = S - j := by
  unfold nr
  rw [sumN_comm, sumN_congr (G := fun _ => 1) fun i _ => ?_, sumN_const, Nat.mul_one]
  have h := sum_single (fun _ => 1) ((j + 1 + i) % k) k
  rw [ite_eq_left (Nat.mod_lt _ (by omega))] at h
  exact h
/-- the sum of the squares over the pages -/
theorem nr_sq (k S j : Nat) (hk : 1 ≤ k) : k * (sumN k fun p => nr k S p j * nr k S p j) ≤ (S - j + (k - 1)) * (S - j) := by
  rw [← sumN_mul]
  have h : ∀ p, p < k → k * (nr k S p j * nr k S p j) ≤ (S - j + (k - 1)) * nr k S p j := by
    intro p _
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (nr_le k S p j)
  refine Nat.le_trans (sumN_le h) ?_
  rw [sumN_mul, nr_sum k S j hk]
  exact Nat.le_refl _

/-! ## The colouring -/
/-- the page of `a b` for `a < b` -/
def bk (k S f n a b : Nat) : Nat := if b - a ≤ S then (b - a) % k else if n ≤ a + b ∧ a + b < n + k * f then (a + b - n) / f else k

theorem sumN_cut (G H : Nat → Nat) (b m : Nat) (h : ∀ i, i < b → G i ≤ if i < m then H i else 0) : sumN b G ≤ sumN m H := by
  refine Nat.le_trans (sumN_le h) (Nat.le_trans (sumN_mono (fun i => if i < m then H i else 0) (show b ≤ b + m by omega)) ?_)
  rw [sumN_lt H m (b + m) (by omega)]
  exact Nat.le_refl _

section
variable (k S f n : Nat) (hf : 1 ≤ f)
include hf
/-- an edge on page `p` is short and has the residue `p`, or it belongs to the classes of page `p` -/
theorem bk_page {p a b : Nat} (hp : p < k) (h : bk k S f n a b = p) : (b - a ≤ S ∧ (b - a) % k = p) ∨ (n + p * f ≤ a + b ∧ a + b < n + p * f + f) := by
  unfold bk at h
  by_cases h1 : b - a ≤ S
  · rw [ite_eq_left h1] at h; exact Or.inl ⟨h1, h⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : n ≤ a + b ∧ a + b < n + k * f
    · rw [ite_eq_left h2] at h
      have h3 := Nat.div_add_mod (a + b - n) f
      have h4 := Nat.mod_lt (a + b - n) hf
      rw [h, Nat.mul_comm] at h3
      exact Or.inr ⟨by omega, by omega⟩
    · rw [ite_eq_right h2] at h; omega
theorem pg_split {p a b : Nat} (hp : p < k) : pg (bk k S f n) p a b ≤ (if b - a ≤ S ∧ (b - a) % k = p then 1 else 0) + (if n + p * f ≤ a + b ∧ a + b < n + p * f + f then 1 else 0) := by
  unfold pg
  by_cases h : bk k S f n a b = p
  · rw [ite_eq_left h]
    rcases bk_page k S f n hf hp h with h1 | h1
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h]; exact Nat.zero_le _
/-- neighbours of `c` before `b` on page `p` -/
theorem U_page {p b c : Nat} (hp : p < k) (hbc : b < c) (_ : c < n) : U (pg (bk k S f n) p) b c ≤ nr k S p (c - b) + min f (b + c - (n + p * f)) := by
  unfold U
  refine Nat.le_trans (sumN_le fun a _ => pg_split k S f n hf hp) ?_
  rw [sumN_add]
  refine Nat.add_le_add ?_ ?_
  · rw [← sumN_rev]
    refine sumN_cut _ _ b (S - (c - b)) fun i hi => ?_
    rw [show c - (b - 1 - i) = c - b + 1 + i by omega]
    by_cases h : i < S - (c - b)
    · rw [ite_eq_left h]
      by_cases h1 : (c - b + 1 + i) % k = p
      · rw [ite_eq_left h1]; split <;> omega
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 h2.2]; exact Nat.le_refl 0
    · rw [ite_eq_right h, ite_eq_right fun h2 => by omega]; exact Nat.le_refl 0
  · have h0 : ∀ i, (if n + p * f ≤ i + c ∧ i + c < n + p * f + f then 1 else 0) ≤ 1 := fun i => by split <;> omega
    have h1 : ∀ i, (if n + p * f ≤ i + c ∧ i + c < n + p * f + f then 1 else 0) ≠ 0 → n + p * f ≤ i + c ∧ i + c < n + p * f + f := by
      intro i h
      by_cases h2 : n + p * f ≤ i + c ∧ i + c < n + p * f + f
      · exact h2
      · rw [ite_eq_right h2] at h; exact absurd rfl h
    have a1 := sumN_interval (fun i => if n + p * f ≤ i + c ∧ i + c < n + p * f + f then 1 else 0) h0 b (n + p * f - c) b fun i hi h => by have := h1 i h; omega
    have a2 := sumN_interval (fun i => if n + p * f ≤ i + c ∧ i + c < n + p * f + f then 1 else 0) h0 b (n + p * f - c) (n + p * f - c + f) fun i hi h => by have := h1 i h; omega
    omega
/-- neighbours of `b` behind `c` on page `p` -/
theorem R_page {p b c : Nat} (hp : p < k) (hbc : b < c) (_ : c < n) : R (pg (bk k S f n) p) n b c ≤ nr k S p (c - b) + min f (n + p * f + f - 1 - (b + c)) := by
  unfold R
  refine Nat.le_trans (sumN_le fun j _ => pg_split k S f n hf hp) ?_
  rw [sumN_add]
  refine Nat.add_le_add ?_ ?_
  · refine sumN_cut _ _ (n - 1 - c) (S - (c - b)) fun i hi => ?_
    rw [show c + 1 + i - b = c - b + 1 + i by omega]
    by_cases h : i < S - (c - b)
    · rw [ite_eq_left h]
      by_cases h1 : (c - b + 1 + i) % k = p
      · rw [ite_eq_left h1]; split <;> omega
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 h2.2]; exact Nat.le_refl 0
    · rw [ite_eq_right h, ite_eq_right fun h2 => by omega]; exact Nat.le_refl 0
  · have h0 : ∀ i, (if n + p * f ≤ b + (c + 1 + i) ∧ b + (c + 1 + i) < n + p * f + f then 1 else 0) ≤ 1 := fun i => by split <;> omega
    have h1 : ∀ i, (if n + p * f ≤ b + (c + 1 + i) ∧ b + (c + 1 + i) < n + p * f + f then 1 else 0) ≠ 0 → n + p * f ≤ b + (c + 1 + i) ∧ b + (c + 1 + i) < n + p * f + f := by
      intro i h
      by_cases h2 : n + p * f ≤ b + (c + 1 + i) ∧ b + (c + 1 + i) < n + p * f + f
      · exact h2
      · rw [ite_eq_right h2] at h; exact absurd rfl h
    have a1 := sumN_interval (fun i => if n + p * f ≤ b + (c + 1 + i) ∧ b + (c + 1 + i) < n + p * f + f then 1 else 0) h0 (n - 1 - c) 0 (n + p * f + f - 1 - (b + c)) fun i hi h => by have := h1 i h; omega
    have a2 := sumN_interval (fun i => if n + p * f ≤ b + (c + 1 + i) ∧ b + (c + 1 + i) < n + p * f + f then 1 else 0) h0 (n - 1 - c) (n + p * f - (b + c + 1)) (n + p * f - (b + c + 1) + f) fun i hi h => by have := h1 i h; omega
    omega
/-- the long edges of page `p` that cross at the pair with the sum `s` -/
def hump (B f s : Nat) : Nat := min f (s - B) * min f (B + f - 1 - s)
omit hf in
theorem product_le (m x y f : Nat) (h : x + y ≤ f) : (m + x) * (m + y) ≤ m * m + f * m + x * y := by
  have h1 := Nat.mul_le_mul_right m h
  have h2 : (m + x) * (m + y) = m * m + (x + y) * m + x * y := by grind
  omega
theorem pair_page {p b c : Nat} (hp : p < k) (hbc : b < c) (hc : c < n) :
    U (pg (bk k S f n) p) b c * R (pg (bk k S f n) p) n b c ≤ nr k S p (c - b) * nr k S p (c - b) + f * nr k S p (c - b) + hump (n + p * f) f (b + c) := by
  refine Nat.le_trans (Nat.mul_le_mul (U_page k S f n hf hp hbc hc) (R_page k S f n hf hp hbc hc)) ?_
  exact product_le _ _ _ _ (by omega)
end

/-! ## Sums -/
theorem pairs_sum (H : Nat → Nat) (n : Nat) : 2 * t2 n (fun a b => H (a + b)) ≤ sumN n fun a => sumN n fun b => H (a + b) := by
  have h1 := full2 n fun a b => H (a + b)
  have h2 : (sumN n fun a => sumN n fun b => if b < a then H (a + b) else 0) = t2 n fun a b => H (a + b) := by
    rw [sumN_comm, ← h1]
    exact sumN_congr fun a _ => sumN_congr fun b _ => by rw [Nat.add_comm b a]
  have h3 : 2 * t2 n (fun a b => H (a + b)) = (sumN n fun a => sumN n fun b => if a < b then H (a + b) else 0) + sumN n fun a => sumN n fun b => if b < a then H (a + b) else 0 := by
    rw [h1, h2, Nat.two_mul]
  rw [h3, ← sumN_add]
  refine sumN_le fun a _ => ?_
  rw [← sumN_add]
  refine sumN_le fun b _ => ?_
  by_cases h3 : a < b
  · rw [ite_eq_left h3, ite_eq_right (by omega)]; exact Nat.le_refl _
  · rw [ite_eq_right h3]; split <;> omega
theorem hump_sum (B x L : Nat) : 6 * sumN L (hump B (x + 3)) ≤ (x + 3) * (x + 2) * (x + 1) := by
  refine Nat.le_trans (Nat.mul_le_mul_left 6 (sumN_mono (hump B (x + 3)) (show L ≤ B + (x + 3 + L) by omega))) ?_
  rw [sumN_split, sumN_split]
  have h1 : sumN B (hump B (x + 3)) = 0 := by
    rw [sumN_congr (G := fun _ => 0) fun i hi => ?_, sumN_zero]
    unfold hump; rw [show min (x + 3) (i - B) = 0 by omega, Nat.zero_mul]
  have h2 : (sumN L fun i => hump B (x + 3) (B + (x + 3 + i))) = 0 := by
    rw [sumN_congr (G := fun _ => 0) fun i hi => ?_, sumN_zero]
    unfold hump; rw [show min (x + 3) (B + (x + 3) - 1 - (B + (x + 3 + i))) = 0 by omega, Nat.mul_zero]
  have h3 : (sumN (x + 3) fun i => hump B (x + 3) (B + i)) = sumN (x + 2 + 1) fun s => s * (x + 2 - s) := by
    refine sumN_congr fun i hi => ?_
    unfold hump
    congr 1 <;> omega
  have h4 := sum_parabola (x + 2) (by omega) (x + 2) (Nat.le_refl _)
  rw [show 3 * (x + 2) - 2 * (x + 2 + 1) + 1 = x + 1 by omega, show x + 2 + 1 = x + 3 from rfl] at h4
  rw [show x + 2 + 1 = x + 3 from rfl] at h3
  rw [h1, h2, h3]
  omega
theorem hump_pairs (B x n : Nat) : 12 * t2 n (fun a b => hump B (x + 3) (a + b)) ≤ n * ((x + 3) * (x + 2) * (x + 1)) := by
  have h1 := pairs_sum (hump B (x + 3)) n
  have h2 : 6 * (sumN n fun a => sumN n fun b => hump B (x + 3) (a + b)) ≤ n * ((x + 3) * (x + 2) * (x + 1)) := by
    rw [← sumN_mul, ← sumN_const]
    refine sumN_le fun a _ => Nat.le_trans (Nat.mul_le_mul_left 6 ?_) (hump_sum B x (a + n))
    rw [sumN_split]
    exact Nat.le_add_left _ _
  omega
theorem sum_quadratic (c : Nat) : ∀ m, 6 * sumN (m + 1) (fun u => u * (u + c)) = (m + 1) * m * (2 * m + 1 + 3 * c)
  | 0 => by simp [sumN]
  | m + 1 => by
    rw [show sumN (m + 1 + 1) (fun u => u * (u + c)) = sumN (m + 1) (fun u => u * (u + c)) + (m + 1) * (m + 1 + c) from rfl, Nat.mul_add, sum_quadratic c m]
    grind

/-! ## The number of crossings -/
theorem book_crossings (k m n : Nat) (hk : 1 ≤ k) :
    3 * k * TG (bk k (m + 1) (2 * m + 3) n) k n ≤ n * ((m + 1) * (m + 1) * (m + 1)) * ((2 * k + 1) * (k + 1)) := by
  have hf : 1 ≤ 2 * m + 3 := by omega
  have h1 : TG (bk k (m + 1) (2 * m + 3) n) k n ≤ (t2 n fun b c => sumN k fun p => nr k (m + 1) p (c - b) * nr k (m + 1) p (c - b) + (2 * m + 3) * nr k (m + 1) p (c - b)) +
      sumN k fun p => t2 n fun b c => hump (n + p * (2 * m + 3)) (2 * m + 3) (b + c) := by
    rw [TG_pages, t2_sumN, ← sumN_add]
    refine sumN_le fun p hp => ?_
    rw [X_middle, ← t2_add]
    exact t2_le fun b c hbc hc => pair_page k (m + 1) (2 * m + 3) n hf hp hbc hc
  -- the long edges
  have h2 : 12 * (sumN k fun p => t2 n fun b c => hump (n + p * (2 * m + 3)) (2 * m + 3) (b + c)) ≤ k * (n * ((2 * m + 3) * (2 * m + 2) * (2 * m + 1))) := by
    rw [← sumN_mul, ← sumN_const k (n * ((2 * m + 3) * (2 * m + 2) * (2 * m + 1)))]
    exact sumN_le fun p _ => hump_pairs (n + p * (2 * m + 3)) (2 * m) n
  -- the short edges
  have h3 : k * (t2 n fun b c => sumN k fun p => nr k (m + 1) p (c - b) * nr k (m + 1) p (c - b) + (2 * m + 3) * nr k (m + 1) p (c - b)) ≤
      n * sumN (m + 1) fun u => u * (u + (k - 1 + k * (2 * m + 3))) := by
    rw [← t2_mul]
    have a1 : ∀ b c, b < c → c < n → k * (sumN k fun p => nr k (m + 1) p (c - b) * nr k (m + 1) p (c - b) + (2 * m + 3) * nr k (m + 1) p (c - b)) ≤
        if c - b ≤ m + 1 then (m + 1 - 1 - (c - b - 1)) * (m + 1 - 1 - (c - b - 1) + (k - 1 + k * (2 * m + 3))) else 0 := by
      intro b c hbc _
      rw [sumN_add, sumN_mul, nr_sum k (m + 1) (c - b) hk, Nat.mul_add]
      have a2 := nr_sq k (m + 1) (c - b) hk
      refine Nat.le_trans (Nat.add_le_add_right a2 _) ?_
      by_cases h : c - b ≤ m + 1
      · rw [ite_eq_left h, show m + 1 - (c - b) = m + 1 - 1 - (c - b - 1) by omega]
        generalize m + 1 - 1 - (c - b - 1) = u
        generalize k - 1 = k1
        exact Nat.le_of_eq (by grind)
      · rw [ite_eq_right h, show m + 1 - (c - b) = 0 by omega]; simp
    refine Nat.le_trans (t2_le a1) ?_
    have a3 := near_sum (m + 1) n fun i _ => (m + 1 - 1 - i) * (m + 1 - 1 - i + (k - 1 + k * (2 * m + 3)))
    rw [a3, ← sumN_mul, ← sumN_rev fun u => n * (u * (u + (k - 1 + k * (2 * m + 3))))]
    refine sumN_le fun i _ => ?_
    rw [sumN_const]
    exact Nat.mul_le_mul_right _ (by omega)
  have h4 := sum_quadratic (k - 1 + k * (2 * m + 3)) m
  -- together
  generalize TG (bk k (m + 1) (2 * m + 3) n) k n = T at *
  generalize (t2 n fun b c => sumN k fun p => nr k (m + 1) p (c - b) * nr k (m + 1) p (c - b) + (2 * m + 3) * nr k (m + 1) p (c - b)) = A at *
  generalize (sumN k fun p => t2 n fun b c => hump (n + p * (2 * m + 3)) (2 * m + 3) (b + c)) = C at *
  generalize sumN (m + 1) (fun u => u * (u + (k - 1 + k * (2 * m + 3)))) = Q at *
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h4
  have b1 := Nat.mul_le_mul_left (12 * (j + 1)) h1
  have b2 := Nat.mul_le_mul_left (j + 1) h2
  have b3 := Nat.mul_le_mul_left 12 h3
  have b4 : 12 * (n * Q) = 2 * n * ((m + 1) * m * (2 * m + 1 + 3 * (j + (j + 1) * (2 * m + 3)))) := by rw [← h4]; grind
  have b5 : 2 * n * ((m + 1) * m * (2 * m + 1 + 3 * (j + (j + 1) * (2 * m + 3)))) + (j + 1) * ((j + 1) * (n * ((2 * m + 3) * (2 * m + 2) * (2 * m + 1)))) +
      n * ((m + 1) * (12 * (m + 1) + 2 * (j * j) + 16 * j + 6)) = 4 * (n * ((m + 1) * (m + 1) * (m + 1)) * ((2 * (j + 1) + 1) * (j + 1 + 1))) := by grind
  have b6 : 12 * (j + 1) * (A + C) = 12 * ((j + 1) * A) + (j + 1) * (12 * C) := by grind
  have b7 : 12 * (j + 1) * T = 4 * (3 * (j + 1) * T) := by grind
  omega

/-! ## The number of edges -/
theorem sum_threshold (t c : Nat) : ∀ n, sumN n (fun b => if t ≤ b then c else 0) = (n - t) * c
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN]
    rw [sum_threshold t c n]
    by_cases h : t ≤ n
    · rw [ite_eq_left h, show n + 1 - t = n - t + 1 by omega, Nat.succ_mul]
    · rw [ite_eq_right h, show n + 1 - t = 0 by omega, show n - t = 0 by omega, Nat.add_zero]
theorem bk_short {k S f n a b : Nat} (hk : 1 ≤ k) (h : b - a ≤ S) : bk k S f n a b < k := by
  unfold bk; rw [ite_eq_left h]; exact Nat.mod_lt _ hk
theorem bk_long {k S f n a b : Nat} (hk : 1 ≤ k) (h1 : n ≤ a + b) (h2 : a + b < n + k * f) : bk k S f n a b < k := by
  by_cases h : b - a ≤ S
  · exact bk_short hk h
  · unfold bk
    rw [ite_eq_right h, ite_eq_left ⟨h1, h2⟩]
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm]; omega
theorem book_edges (k S f M : Nat) (hk : 1 ≤ k) : S * (2 * M) + k * f * M ≤ E (bk k S f (2 * M)) k (2 * M) + (S * (S + 1) + k * f * (k * f + S)) := by
  have h1 : ∀ b, b < 2 * M → min S b + (if M + k * f + S ≤ b then k * f else 0) ≤ sumN b fun a => if bk k S f (2 * M) a b < k then 1 else 0 := by
    intro b hb
    by_cases h : M + k * f + S ≤ b
    · rw [ite_eq_left h]
      have a1 := sumN_split (fun a => if bk k S f (2 * M) a b < k then 1 else 0) (b - S) S
      rw [show b - S + S = b by omega] at a1
      have a2 := interval_le (fun a => if bk k S f (2 * M) a b < k then 1 else 0) (b - S) (2 * M - b) (2 * M - b + k * f) (by omega) fun a c1 c2 => by
        rw [ite_eq_left (bk_long hk (by omega) (by omega))]; exact Nat.le_refl 1
      have a3 := interval_le (fun i => if bk k S f (2 * M) (b - S + i) b < k then 1 else 0) S 0 S (Nat.le_refl S) fun i _ c2 => by
        rw [ite_eq_left (bk_short hk (by omega))]; exact Nat.le_refl 1
      omega
    · rw [ite_eq_right h]
      have a1 := interval_le (fun a => if bk k S f (2 * M) a b < k then 1 else 0) b (b - S) b (Nat.le_refl b) fun a c1 c2 => by
        rw [ite_eq_left (bk_short hk (by omega))]; exact Nat.le_refl 1
      omega
  have h2 := sumN_le h1
  rw [sumN_add, sum_threshold] at h2
  have h3 := sum_min S (2 * M)
  have h4 : k * f * M ≤ (2 * M - (M + k * f + S)) * (k * f) + k * f * (k * f + S) := by
    rw [Nat.mul_comm (2 * M - (M + k * f + S)), ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 * S * (2 * M) = 2 * (S * (2 * M)) := by grind
  have h6 : E (bk k S f (2 * M)) k (2 * M) = sumN (2 * M) fun b => sumN b fun a => if bk k S f (2 * M) a b < k then 1 else 0 := rfl
  have h7 : sumN (2 * M) (min S) = sumN (2 * M) fun b => min S b := rfl
  omega
theorem book_edges_le (k S f n : Nat) : E (bk k S f n) k n ≤ n * (S + k * f) := by
  have h : ∀ b, b < n → (sumN b fun a => if bk k S f n a b < k then 1 else 0) ≤ S + k * f := by
    intro b _
    have a0 : ∀ a, a < b → (if bk k S f n a b < k then 1 else 0) ≤ (if b - a ≤ S then 1 else 0) + if n ≤ a + b ∧ a + b < n + k * f then 1 else 0 := by
      intro a _
      by_cases c1 : b - a ≤ S
      · rw [ite_eq_left c1]; split <;> omega
      · by_cases c2 : n ≤ a + b ∧ a + b < n + k * f
        · rw [ite_eq_left c2]; split <;> omega
        · have : bk k S f n a b = k := by unfold bk; rw [ite_eq_right c1, ite_eq_right c2]
          rw [this, ite_eq_right (Nat.lt_irrefl k)]; exact Nat.zero_le _
    refine Nat.le_trans (sumN_le a0) ?_
    rw [sumN_add]
    have a1 := sumN_interval (fun a => if b - a ≤ S then 1 else 0) (fun i => by split <;> omega) b (b - S) b fun i hi h => by
      by_cases c : b - i ≤ S
      · omega
      · rw [ite_eq_right c] at h; exact absurd rfl h
    have a2 := sumN_interval (fun a => if n ≤ a + b ∧ a + b < n + k * f then 1 else 0) (fun i => by split <;> omega) b (n - b) (n - b + k * f) fun i hi h => by
      by_cases c : n ≤ i + b ∧ i + b < n + k * f
      · omega
      · rw [ite_eq_right c] at h; exact absurd rfl h
    omega
  have := sumN_le h
  rw [sumN_const] at this
  exact this

/-- The constant in the crossing lemma for `k` pages is at most `(2 k + 1) / (3 k (k + 1)²)`: there are drawings on `k` pages with `n` vertices, `e` edges and at most
`(2 k + 1) e³ / (3 k (k + 1)² n²)` crossings, where `e / n` and `n² / e` are arbitrarily large. The constant in `crossing_lemma` is `2 / (3 (k + 1)²)`. For one page the two numbers are `1 / 4` and `1 / 6`. -/
theorem book_constant (k B : Nat) (hk : 1 ≤ k) : ∃ (n : Nat) (D : GraphDrawing n k), 0 < n ∧ B * n ≤ D.edges ∧ B * D.edges ≤ n * n ∧
    3 * k * ((k + 1) * (k + 1)) * (n * n) * D.crossings ≤ (2 * k + 1) * (D.edges * D.edges * D.edges) := by
  obtain ⟨K, hK⟩ : ∃ K, K = k * (2 * B + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (B + 1) * (B + 1 + 1) + K * (K + (B + 1)) + B * (B + 1 + K) + 1 := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := drawingOf_spec (bk k (B + 1) (2 * B + 3) (2 * M)) (2 * M) k (by omega)
  have h3 := book_edges k (B + 1) (2 * B + 3) M hk
  have h4 := book_edges_le k (B + 1) (2 * B + 3) (2 * M)
  have h5 := book_crossings k B (2 * M) hk
  rw [← h1] at h3 h4
  rw [← h2] at h5
  generalize drawingOf (bk k (B + 1) (2 * B + 3) (2 * M)) (2 * M) k = D at *
  rw [← hK] at h3 h4
  have h6 : (k + 1) * (B + 1) * (2 * M) ≤ D.edges := by
    have a1 : K * M = 2 * (k * (B + 1)) * M + k * M := by rw [hK]; grind
    have a2 : (k + 1) * (B + 1) * (2 * M) = 2 * (k * (B + 1)) * M + (B + 1) * (2 * M) := by grind
    have a3 : 1 * M ≤ k * M := Nat.mul_le_mul_right M hk
    omega
  refine ⟨2 * M, D, by omega, ?_, ?_, ?_⟩
  · refine Nat.le_trans (Nat.mul_le_mul_right (2 * M) ?_) h6
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ k + 1 by omega)
    omega
  · refine Nat.le_trans (Nat.mul_le_mul_left B h4) ?_
    rw [show B * (2 * M * (B + 1 + K)) = 2 * M * (B * (B + 1 + K)) by grind]
    exact Nat.mul_le_mul_left (2 * M) (by omega)
  · have a1 := Nat.mul_le_mul_left ((k + 1) * (k + 1) * (2 * M * (2 * M))) h5
    have a2 := Nat.mul_le_mul_left (2 * k + 1) (Nat.mul_le_mul (Nat.mul_le_mul h6 h6) h6)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans a1 (Nat.le_trans (Nat.le_of_eq ?_) a2))
    · grind
    · grind
end KPageCrossing
