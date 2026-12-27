import KPageCrossing.Order
/-! Book drawings of arbitrary graphs: a crossing lemma for `k` pages. -/
namespace KPageCrossing

/-! ## Ordered vertices; `col a b < k` is the page of the edge between `a < b`, and `col a b = k` means that there is no edge -/
/-- number of edges -/
def E (col : Nat → Nat → Nat) (k n : Nat) : Nat := t2 n fun a b => if col a b < k then 1 else 0
/-- number of crossings -/
def TG (col : Nat → Nat → Nat) (k n : Nat) : Nat := t4 n fun a b c d => if col a c < k ∧ col a c = col b d then 1 else 0

section
variable (col : Nat → Nat → Nat) (k : Nat)
theorem TG_pages (n : Nat) : TG col k n = sumN k fun p => X (pg col p) n := by
  unfold TG X
  rw [← t4_sumN]
  refine t4_congr fun a b c d _ _ _ _ => ?_
  have h := sum_single (fun p => pg col p b d) (col a c) k
  have e : (sumN k fun p => pg col p a c * pg col p b d) = sumN k fun p => if col a c = p then pg col p b d else 0 := by
    refine sumN_congr fun p _ => ?_
    unfold pg
    by_cases h : col a c = p <;> simp [h]
  rw [e, h]
  unfold pg
  by_cases h1 : col a c < k
  · rw [ite_eq_left h1]
    by_cases h2 : col a c = col b d
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2.symm]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right fun h' => h2 h'.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]
theorem Y_pages_graph (n i : Nat) : (sumN k fun p => Y (pg col p) n i) = t2 n fun a b => if col a b < k then lev n i a b else 0 := by
  unfold Y
  rw [← t2_sumN]
  refine t2_congr fun a b _ _ => ?_
  have h := sum_single (fun _ => lev n i a b) (col a b) k
  refine Eq.trans (sumN_congr fun p _ => ?_) h
  unfold pg
  by_cases h : col a b = p <;> simp [h]
/-- the edges of a graph have almost the maximal weight -/
theorem lev_edges (n i : Nat) : i * E col k n ≤ (t2 n fun a b => if col a b < k then lev n i a b else 0) + (SP n i + SQ n i) := by
  unfold E SP SQ
  rw [← t2_mul, ← t2_add, ← t2_add]
  refine t2_le fun a b hab hb => ?_
  unfold lev out
  split <;> omega
/-- the one-page inequality, summed over the pages -/
theorem all_pages_graph (n q : Nat) (hq : 2 * q + 3 ≤ n) :
    sumN (q + 1) (fun i => i * E col k n + 2 * k * SQ n i) ≤ TG col k n + (k + 1) * sumN (q + 1) (SP n) + sumN (q + 1) (SQ n) := by
  have h := sumN_le (n := k) fun p _ => one_page (pg_le col p) n q hq
  rw [sumN_add, sumN_const, ← TG_pages, sumN_comm] at h
  have h1 : sumN (q + 1) (fun i => i * E col k n + 2 * k * SQ n i) ≤ sumN (q + 1) (fun i => sumN k fun p => Y (pg col p) n i + 2 * SQ n i) + (sumN (q + 1) (SP n) + sumN (q + 1) (SQ n)) := by
    rw [← sumN_add, ← sumN_add]
    refine sumN_le fun i hi => ?_
    have h2 := lev_edges col k n i
    rw [sumN_add, sumN_const, Y_pages_graph, show k * (2 * SQ n i) = 2 * k * SQ n i by grind]
    omega
  rw [Nat.add_mul, Nat.one_mul]
  omega
/-- the closed form of the bound for `m = q + 1` with its last term: `cr ≥ e C(m, 2) - (k + 1) n C(m + 1, 3) + 3 k C(m + 2, 4)`, times `24` -/
theorem graph_bound_full (n q : Nat) (hq : 2 * q + 3 ≤ n) :
    12 * ((q + 1) * q * E col k n) + 3 * k * ((q + 3) * (q + 2) * (q + 1) * q) ≤ 24 * TG col k n + 4 * ((k + 1) * n * ((q + 2) * (q + 1) * q)) := by
  have h := all_pages_graph col k n q hq
  have key : ∀ m, m ≤ q + 1 → 24 * sumN m (fun i => i * E col k n + 2 * k * SQ n i) + 4 * ((k + 1) * n * ((m + 1) * m * (m - 1))) =
      12 * (m * (m - 1) * E col k n) + 3 * k * ((m + 2) * (m + 1) * m * (m - 1)) + 24 * ((k + 1) * sumN m (SP n)) + 24 * sumN m (SQ n) := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      have ih := ih (by omega)
      have a1 := SP_closed n m (by omega)
      have a2 := SQ_closed n m (by omega)
      simp only [sumN, Nat.add_sub_cancel]
      generalize sumN m (fun i => i * E col k n + 2 * k * SQ n i) = s1 at *
      generalize sumN m (SP n) = s2 at *
      generalize sumN m (SQ n) = s3 at *
      generalize SP n m = p at *
      generalize SQ n m = r at *
      generalize E col k n = e at *
      have c1 : (k + 1) * (6 * p + m * (m + 1) * (m + 2)) = (k + 1) * (3 * (n * (m * (m + 1)))) := by rw [a1]
      have c2 : k * (6 * r) = k * (m * (m + 1) * (m + 2)) := by rw [a2]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; grind
      · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel] at ih
        grind
  have h1 := key (q + 1) (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at h1
  have h2 := Nat.mul_le_mul_left 24 h
  rw [Nat.mul_add, Nat.mul_add] at h2
  have e1 : (k + 1) * n * ((q + 1 + 1) * (q + 1) * q) = (k + 1) * n * ((q + 2) * (q + 1) * q) := rfl
  have e2 : 3 * k * ((q + 1 + 2) * (q + 1 + 1) * (q + 1) * q) = 3 * k * ((q + 3) * (q + 2) * (q + 1) * q) := rfl
  rw [e1, e2] at h1
  omega
/-- the bound for `m = q + 1`, without the last term -/
theorem graph_bound (n q : Nat) (hq : 2 * q + 3 ≤ n) (hk : 1 ≤ k) :
    3 * ((q + 1) * q * E col k n) ≤ 6 * TG col k n + (k + 1) * n * ((q + 2) * (q + 1) * q) := by
  have h := all_pages_graph col k n q hq
  have key : ∀ m, m ≤ q + 1 → 6 * sumN m (fun i => i * E col k n + 2 * k * SQ n i) + (k + 1) * n * ((m + 1) * m * (m - 1)) ≥ 3 * (m * (m - 1) * E col k n) + 6 * ((k + 1) * sumN m (SP n)) + 6 * sumN m (SQ n) := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      have ih := ih (by omega)
      have a1 := SP_closed n m (by omega)
      have a2 := SQ_closed n m (by omega)
      simp only [sumN, Nat.add_sub_cancel]
      generalize sumN m (fun i => i * E col k n + 2 * k * SQ n i) = s1 at *
      generalize sumN m (SP n) = s2 at *
      generalize sumN m (SQ n) = s3 at *
      generalize SP n m = p at *
      generalize SQ n m = r at *
      generalize E col k n = e at *
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have c1 : (k + 1 + 1) * (6 * p + m * (m + 1) * (m + 2)) = (k + 1 + 1) * (3 * (n * (m * (m + 1)))) := by rw [a1]
      have c2 : k * (6 * r) = k * (m * (m + 1) * (m + 2)) := by rw [a2]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; grind
      · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel] at ih
        grind
  have h1 := key (q + 1) (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at h1
  have e1 : (k + 1) * n * ((q + 1 + 1) * (q + 1) * q) = (k + 1) * n * ((q + 2) * (q + 1) * q) := rfl
  rw [e1] at h1
  omega
end

/-! ## Choice of `m` -/
/-- With `N = (k + 1) n` and `m` the integer part of `2 e / N`, the bounds give a cubic inequality. -/
theorem choose_m (N m t e c : Nat) (hN : 0 < N) (hm : 1 ≤ m) (ht : t < N) (he : 2 * e = m * N + t) (h : 3 * (m * (m - 1) * e) ≤ 6 * c + N * ((m + 1) * m * (m - 1))) :
    e * (e - N) * (2 * e - N) ≤ 3 * (N * N) * c := by
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0
    rw [show e - N = 0 by omega]; simp
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    have e1 : 2 * (e - N) = y * N + t := by
      have : (y + 1 + 1) * N = y * N + N + N := by grind
      omega
    have e2 : 2 * e - N = (y + 1) * N + t := by
      have : (y + 1 + 1) * N = (y + 1) * N + N := by grind
      omega
    obtain ⟨u, hu⟩ : ∃ u, N = t + u := ⟨N - t, by omega⟩
    have h1 : 4 * (e * (e - N) * (2 * e - N)) = ((y + 1 + 1) * N + t) * (y * N + t) * ((y + 1) * N + t) := by
      rw [← he, ← e1, ← e2]; grind
    have h2 : 2 * (N * N) * (3 * ((y + 1 + 1) * (y + 1) * e)) = 3 * (N * N) * ((y + 1 + 1) * (y + 1)) * ((y + 1 + 1) * N + t) := by
      rw [← he]; grind
    have h3 := Nat.mul_le_mul_left (2 * (N * N)) h
    rw [h2] at h3
    have h4 : 3 * (N * N) * ((y + 1 + 1) * (y + 1)) * ((y + 1 + 1) * N + t) =
        ((y + 1 + 1) * N + t) * (y * N + t) * ((y + 1) * N + t) + t * (u * (N * (3 * y + 4) + t)) + 2 * (N * N) * (N * ((y + 1 + 1 + 1) * (y + 1 + 1) * (y + 1))) := by
      subst hu; grind
    rw [h4, ← h1] at h3
    have h5 : 2 * (N * N) * (6 * c + N * ((y + 1 + 1 + 1) * (y + 1 + 1) * (y + 1))) = 4 * (3 * (N * N) * c) + 2 * (N * N) * (N * ((y + 1 + 1 + 1) * (y + 1 + 1) * (y + 1))) := by grind
    rw [h5] at h3
    omega

/-! ## Arbitrary positions of the vertices -/
/-- the page as a number, with `k` for `no edge` -/
def code {k : Nat} : Option (Fin k) → Nat
  | none => k
  | some p => p.val
theorem code_lt {k : Nat} (o : Option (Fin k)) : code o < k ↔ o ≠ none := by
  cases o with
  | none => simp [code]
  | some p => simp [code]
theorem code_inj {k : Nat} {o o' : Option (Fin k)} (h : code o = code o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some p => have := p.isLt; simp [code] at h; omega
  | some p =>
    cases o' with
    | none => have := p.isLt; simp [code] at h; omega
    | some q => exact congrArg some (Fin.ext h)
theorem full2 (n : Nat) (F : Nat → Nat → Nat) : (sumN n fun a => sumN n fun b => if a < b then F a b else 0) = t2 n F := by
  rw [sumN_comm]
  exact sumN_congr fun b hb => sumN_lt (fun a => F a b) b n (by omega)
theorem ordered_edges {n k : Nat} (D : GraphDrawing n k) (s : Nat → Fin n) (h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i))
    (h2 : ∀ i j, i < n → j < n → (D.pos (s i) < D.pos (s j) ↔ i < j)) : D.edges = E (fun a b => code (D.page (s a) (s b))) k n := by
  unfold GraphDrawing.edges E
  simp only [h1]
  rw [← full2]
  refine sumN_congr fun a ha => sumN_congr fun b hb => ?_
  have e := h2 a b ha hb
  have e' := code_lt (D.page (s a) (s b))
  by_cases h3 : a < b
  · rw [ite_eq_left h3]
    by_cases h4 : D.page (s a) (s b) ≠ none
    · rw [ite_eq_left ⟨e.2 h3, h4⟩, ite_eq_left (e'.2 h4)]
    · rw [ite_eq_right fun h => h4 h.2, ite_eq_right fun h => h4 (e'.1 h)]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (e.1 h.1)]
theorem ordered_crossings {n k : Nat} (D : GraphDrawing n k) (s : Nat → Fin n) (h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i))
    (h2 : ∀ i j, i < n → j < n → (D.pos (s i) < D.pos (s j) ↔ i < j)) : D.crossings = TG (fun a b => code (D.page (s a) (s b))) k n := by
  unfold GraphDrawing.crossings TG
  simp only [h1]
  rw [← full4]
  refine sumN_congr fun a ha => sumN_congr fun b hb => sumN_congr fun c hc => sumN_congr fun d hd => ?_
  have e : (D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)) ↔ a < b ∧ b < c ∧ c < d := by
    rw [h2 a b ha hb, h2 b c hb hc, h2 c d hc hd]
  have e' := code_lt (D.page (s a) (s c))
  by_cases h3 : a < b ∧ b < c ∧ c < d
  · rw [ite_eq_left h3]
    by_cases h4 : D.page (s a) (s c) ≠ none ∧ D.page (s a) (s c) = D.page (s b) (s d)
    · rw [ite_eq_left ⟨e.2 h3, h4⟩, ite_eq_left ⟨e'.2 h4.1, congrArg code h4.2⟩]
    · rw [ite_eq_right fun h => h4 h.2, ite_eq_right fun h => h4 ⟨e'.1 h.1, code_inj h.2⟩]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (e.1 h.1)]

/-- A crossing lemma for `k` pages: a drawing with `n` vertices and `e ≥ (k + 1) n` edges has at least `e (e - (k + 1) n) (2 e - (k + 1) n) / (3 (k + 1)² n²)` crossings. -/
theorem crossing_lemma {n k : Nat} (hk : 1 ≤ k) (D : GraphDrawing n k) (h : (k + 1) * n ≤ D.edges) :
    D.edges * (D.edges - (k + 1) * n) * (2 * D.edges - (k + 1) * n) ≤ 3 * (((k + 1) * n) * ((k + 1) * n)) * D.crossings := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [GraphDrawing.edges, sumFin]
  · obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
    rw [ordered_edges D s h1 h2] at h ⊢
    rw [ordered_crossings D s h1 h2]
    generalize (fun a b => code (D.page (s a) (s b))) = col at *
    have hE : 2 * E col k n ≤ n * (n - 1) := by
      have a1 := edge_count 1 n
      have a2 : E col k n ≤ t2 n fun _ _ => 1 := t2_le fun a b _ _ => by split <;> omega
      omega
    have hN : 0 < (k + 1) * n := Nat.mul_pos (by omega) h0
    have hd := Nat.div_add_mod (2 * E col k n) ((k + 1) * n)
    have hr := Nat.mod_lt (2 * E col k n) hN
    generalize hmd : 2 * E col k n / ((k + 1) * n) = m at *
    generalize 2 * E col k n % ((k + 1) * n) = t at *
    have hm : 2 ≤ m := by
      rw [← hmd, Nat.le_div_iff_mul_le hN]; omega
    have hmn : 2 * m + 1 ≤ n := by
      have a1 : m * ((k + 1) * n) ≤ n * (n - 1) := by
        have : (k + 1) * n * m = m * ((k + 1) * n) := Nat.mul_comm _ _
        omega
      have a2 : m * (2 * n) ≤ m * ((k + 1) * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have a3 : n * (2 * m) ≤ n * (n - 1) := by
        have : m * (2 * n) = n * (2 * m) := by grind
        omega
      have a4 := Nat.le_of_mul_le_mul_left a3 h0
      omega
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have hb := graph_bound col k n q (by omega) hk
    exact choose_m ((k + 1) * n) (q + 1) t (E col k n) (TG col k n) hN (by omega) hr (by rw [← hd, Nat.mul_comm]) (by rw [Nat.add_sub_cancel]; exact hb)

/-! ## The bounds with the last term -/
/-- For every `1 ≤ m ≤ (n - 1) / 2`: a drawing with `n` vertices and `e` edges on `k` pages has at least `e C(m, 2) - (k + 1) n C(m + 1, 3) + 3 k C(m + 2, 4)` crossings. -/
theorem crossing_bound {n k m : Nat} (h1 : 1 ≤ m) (hm : 2 * m + 1 ≤ n) (D : GraphDrawing n k) :
    12 * (m * (m - 1) * D.edges) + 3 * k * ((m + 2) * (m + 1) * m * (m - 1)) ≤ 24 * D.crossings + 4 * ((k + 1) * n * ((m + 1) * m * (m - 1))) := by
  obtain ⟨s, a1, a2⟩ := sorted (by omega) D.pos D.pos_inj
  rw [ordered_edges D s a1 a2, ordered_crossings D s a1 a2]
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact graph_bound_full _ k n q (by omega)
/-- Two pages: the same bound is `C(m, 2) (e - (m + 1) n + C(m + 2, 2))`. For `m = 2` it is `e - 3 n + 6`, as in Euler's formula. -/
theorem crossing_bound_two {n m : Nat} (h1 : 1 ≤ m) (hm : 2 * m + 1 ≤ n) (D : GraphDrawing n 2) :
    m * (m - 1) * (2 * D.edges + (m + 2) * (m + 1)) ≤ 4 * D.crossings + m * (m - 1) * (2 * ((m + 1) * n)) := by
  have h := crossing_bound h1 hm D
  have e1 : 12 * (m * (m - 1) * D.edges) + 3 * 2 * ((m + 2) * (m + 1) * m * (m - 1)) = 6 * (m * (m - 1) * (2 * D.edges + (m + 2) * (m + 1))) := by grind
  have e2 : 4 * ((2 + 1) * n * ((m + 1) * m * (m - 1))) = 6 * (m * (m - 1) * (2 * ((m + 1) * n))) := by grind
  omega
end KPageCrossing
