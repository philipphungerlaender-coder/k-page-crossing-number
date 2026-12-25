import KPageCrossing.Upper
import KPageCrossing.Graphs
/-! The one-page inequality (Theorem 2 of the paper) for drawings with arbitrary positions of the vertices, and drawings with equality. -/
namespace KPageCrossing

section
variable {n : Nat} (D : GraphDrawing n 1) (s : Nat → Fin n) (h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i))
  (h2 : ∀ i j, i < n → j < n → (D.pos (s i) < D.pos (s j) ↔ i < j))
include h1 h2
theorem ordered_between {i j : Nat} (hij : i < j) (hj : j < n) : D.between (s i) (s j) = j - i - 1 := by
  unfold GraphDrawing.between
  rw [h1]
  have e : (sumN n fun a => if D.pos (s i) < D.pos (s a) ∧ D.pos (s a) < D.pos (s j) then 1 else 0) + (sumN n fun a => if a < i + 1 then 1 else 0) = sumN n fun a => if a < j then 1 else 0 := by
    rw [← sumN_add]
    refine sumN_congr fun a ha => ?_
    have a1 := h2 i a (by omega) ha
    have a2 := h2 a j ha hj
    by_cases b1 : i < a <;> by_cases b2 : a < j
    · rw [ite_eq_left ⟨a1.2 b1, a2.2 b2⟩, ite_eq_right (by omega), ite_eq_left b2]
    · rw [ite_eq_right fun h => b2 (a2.1 h.2), ite_eq_right (by omega), ite_eq_right b2]
    · rw [ite_eq_right fun h => b1 (a1.1 h.1), ite_eq_left (by omega), ite_eq_left b2]
    · omega
  rw [count_lt, count_lt] at e; omega
theorem ordered_weight (m : Nat) : D.weight m = sumN m (Y (pg (fun a b => code (D.page (s a) (s b))) 0) n) := by
  show _ = sumN m fun i => Y (pg (fun a b => code (D.page (s a) (s b))) 0) n i
  unfold GraphDrawing.weight
  simp only [h1]
  unfold Y
  rw [← t2_sumN, ← full2]
  refine sumN_congr fun a ha => sumN_congr fun b hb => ?_
  have e := h2 a b ha hb
  have e' := code_lt (D.page (s a) (s b))
  by_cases h3 : a < b
  · rw [ite_eq_left h3]
    unfold pg
    by_cases h4 : D.page (s a) (s b) ≠ none
    · rw [ite_eq_left ⟨e.2 h3, h4⟩, ite_eq_left (show code (D.page (s a) (s b)) = 0 by have := e'.2 h4; omega), ordered_between D s h1 h2 h3 hb,
        sumFin_val m fun i => min (min (b - a - 1) (n - 2 - (b - a - 1))) i]
      refine sumN_congr fun i _ => ?_
      rw [Nat.one_mul]; unfold lev out; omega
    · rw [ite_eq_right fun h => h4 h.2, ite_eq_right (show ¬ code (D.page (s a) (s b)) = 0 from fun h => h4 (e'.1 (by omega)))]
      simp only [Nat.zero_mul, sumN_zero]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (e.1 h.1)]
theorem ordered_page : D.crossings = X (pg (fun a b => code (D.page (s a) (s b))) 0) n := by
  rw [ordered_crossings D s h1 h2, TG_pages]
  exact Nat.zero_add _
end

/-- closed forms of the constants in `one_page` -/
theorem constants (n : Nat) : ∀ m, m ≤ n → 24 * sumN m (SP n) + 3 * ((m + 2) * (m + 1) * m * (m - 1)) = 4 * n * ((m + 1) * m * (m - 1)) + 48 * sumN m (SQ n) := by
  intro m hm
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    have ih := ih (by omega)
    have a1 := SP_closed n m (by omega)
    have a2 := SQ_closed n m (by omega)
    simp only [sumN, Nat.add_sub_cancel]
    generalize sumN m (SP n) = s1 at *
    generalize sumN m (SQ n) = s2 at *
    generalize SP n m = p at *
    generalize SQ n m = r at *
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; grind
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel] at ih
      grind
/-- One page: for `1 ≤ m ≤ (n - 1) / 2` a drawing on one page has at least `∑ w_m(f) - n (m + 1) m (m - 1) / 6 + (m + 2) (m + 1) m (m - 1) / 8` crossings,
where the sum is over all edges `f`. The weight `w_m(f)` depends only on the number of vertices between the ends of `f`. -/
theorem one_page_weights {n m : Nat} (D : GraphDrawing n 1) (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) :
    24 * D.weight m + 3 * ((m + 2) * (m + 1) * m * (m - 1)) ≤ 24 * D.crossings + 4 * n * ((m + 1) * m * (m - 1)) := by
  obtain ⟨s, a1, a2⟩ := sorted (by omega) D.pos D.pos_inj
  rw [ordered_weight D s a1 a2, ordered_page D s a1 a2]
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have h := one_page (pg_le (fun a b => code (D.page (s a) (s b))) 0) n q (by omega)
  have c := constants n (q + 1) (by omega)
  rw [sumN_add, sumN_mul] at h
  omega

/-! ## Equality for consecutive classes of parallel edges -/
/-- the classes `0, …, r - 1` get the number `0`, all other classes get different numbers -/
def mark (r u : Nat) : Nat := if u < r then 0 else u
/-- the graph with the classes `a + b + t = 0, …, r - 1 (mod n)` -/
def cls (n r t a b : Nat) : Nat := if (a + b + t) % n < r then 1 else 0
theorem add_mod_ne {n x e : Nat} (h0 : 0 < e) (h1 : e < n) : x % n ≠ (x + e) % n := by
  intro h
  have h2 := Nat.mod_lt x (show 0 < n by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt h1] at h
  generalize x % n = y at *
  rcases Nat.lt_or_ge (y + e) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h; omega
theorem cls_crossings (n r t : Nat) : X (cls n r t) n = T (rotd (mark r) n t) n := by
  unfold X T
  refine t4_congr fun a b c d hab hbc hcd hd => ?_
  unfold cls rotd mark
  have hne := add_mod_ne (n := n) (x := a + c + t) (e := b + d - (a + c)) (by omega) (by omega)
  rw [show a + c + t + (b + d - (a + c)) = b + d + t by omega] at hne
  generalize (a + c + t) % n = x at *
  generalize (b + d + t) % n = y at *
  by_cases h1 : x < r
  · by_cases h2 : y < r
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2, ite_eq_left rfl]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, ite_eq_right (by omega)]
  · by_cases h2 : y < r
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega)]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, ite_eq_right hne]
/-- the numbers of crossings of all rotations together -/
theorem cls_crossings_sum (n r : Nat) (hr : r ≤ n) : 24 * sumN n (fun t => X (cls n r t) n) = n * strip n r := by
  have h := rotations (mark r) n
  have e : t2 n (fun u v => same (mark r) u v * ((v - u - 1) * (n - 1 - (v - u)))) = t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) := by
    have e1 : ∀ m, t2 (r + m) (fun u v => same (mark r) u v * ((v - u - 1) * (n - 1 - (v - u)))) = t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) := by
      intro m
      induction m with
      | zero =>
        refine t2_congr fun u v huv hv => ?_
        unfold same mark
        rw [ite_eq_left (show u < r by omega), ite_eq_left (show v < r from hv), ite_eq_left rfl, Nat.one_mul]
      | succ m ih =>
        rw [← Nat.add_assoc, t2_succ, ih, sumN_congr (G := fun _ => 0) fun u hu => ?_, sumN_zero, Nat.add_zero]
        unfold same mark
        rw [ite_eq_right (show ¬ r + m < r by omega)]
        by_cases h1 : u < r
        · rw [ite_eq_left h1, ite_eq_right (by omega), Nat.zero_mul]
        · rw [ite_eq_right h1, ite_eq_right (by omega), Nat.zero_mul]
    have := e1 (n - r)
    rwa [show r + (n - r) = n by omega] at this
  rw [e] at h
  rw [sumN_congr fun t _ => cls_crossings n r t, ← one_block n r hr, show (24 : Nat) = 12 * 2 from rfl, Nat.mul_assoc, h, Nat.mul_left_comm]
/-- the weights of all rotations together -/
theorem cls_weight_sum (n r i : Nat) (hr : r ≤ n) : sumN n (fun t => Y (cls n r t) n i) = r * t2 n (lev n i) := by
  unfold Y
  rw [← t2_sumN, ← t2_mul]
  refine t2_congr fun a b hab hb => ?_
  rw [sumN_mul_right]
  congr 1
  unfold cls
  rw [sumN_shift (fun u => if u < r then 1 else 0) n (by omega) (a + b), count_lt]; omega
/-- the sum of the weights of all edges of the complete graph -/
theorem all_weights (n : Nat) : ∀ m, 2 * m ≤ n → 24 * (sumN m fun i => t2 n (lev n i)) + 4 * n * ((m + 1) * m * (m - 1)) = 6 * (n * (n - 1)) * (m * (m - 1)) := by
  intro m hm
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    have ih := ih (by omega)
    have a1 := SP_closed n m (by omega)
    have a2 := SQ_closed n m (by omega)
    have a3 := lev_sum n m (by omega)
    have a4 := edge_count m n
    simp only [sumN, Nat.add_sub_cancel]
    generalize sumN m (fun i => t2 n (lev n i)) = s1 at *
    generalize t2 n (lev n m) = l at *
    generalize (t2 n fun _ _ => m) = c at *
    generalize SP n m = p at *
    generalize SQ n m = r at *
    generalize n * (n - 1) = w at *
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; grind
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel] at ih
      grind
theorem eq_of_sum_eq {F G : Nat → Nat} : ∀ n, (∀ i, i < n → F i ≤ G i) → sumN n F = sumN n G → ∀ i, i < n → F i = G i
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, h', i, hi => by
    have h1 := sumN_le (n := n) fun i hi => h i (by omega)
    have h2 := h n (by omega)
    have h3 : sumN n F + F n = sumN n G + G n := h'
    rcases Nat.lt_or_ge i n with h4 | h4
    · exact eq_of_sum_eq n (fun i hi => h i (by omega)) (by omega) i h4
    · rw [show i = n by omega]; omega
theorem sharp_identity (n m r : Int) (h : r = m ∨ r = m + 1) : r * (6 * (n * (n - 1)) * (m * (m - 1)) - 4 * n * ((m + 1) * m * (m - 1))) + n * (3 * ((m + 2) * (m + 1) * m * (m - 1))) =
    n * (r * (r - 1) * (r - 2) * (2 * n - 3 - r)) + n * (4 * n * ((m + 1) * m * (m - 1))) := by
  rcases h with rfl | rfl <;> grind
theorem cls_equal {n m r : Nat} (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) (hr : r = m ∨ r = m + 1) {t : Nat} (ht : t < n) :
    24 * sumN m (Y (cls n r t) n) + 3 * ((m + 2) * (m + 1) * m * (m - 1)) = 24 * X (cls n r t) n + 4 * n * ((m + 1) * m * (m - 1)) := by
  refine eq_of_sum_eq (F := fun t => 24 * sumN m (Y (cls n r t) n) + 3 * ((m + 2) * (m + 1) * m * (m - 1))) (G := fun t => 24 * X (cls n r t) n + 4 * n * ((m + 1) * m * (m - 1))) n ?_ ?_ t ht
  · intro t _
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h := one_page (g := cls n r t) (fun a b => by unfold cls; split <;> omega) n q (by omega)
    have c := constants n (q + 1) (by omega)
    rw [sumN_add, sumN_mul] at h
    show 24 * sumN (q + 1) (Y (cls n r t) n) + _ ≤ _
    have e : (sumN (q + 1) fun i => Y (cls n r t) n i) = sumN (q + 1) (Y (cls n r t) n) := rfl
    omega
  · have b1 := cls_crossings_sum n r (by omega)
    have b2 : (sumN n fun t => sumN m (Y (cls n r t) n)) = r * sumN m fun i => t2 n (lev n i) := by
      rw [sumN_comm, ← sumN_mul]
      exact sumN_congr fun i _ => cls_weight_sum n r i (by omega)
    have b3 := all_weights n m (by omega)
    have d1 : (sumN n fun t => 24 * sumN m (Y (cls n r t) n) + 3 * ((m + 2) * (m + 1) * m * (m - 1))) = 24 * (sumN n fun t => sumN m (Y (cls n r t) n)) + n * (3 * ((m + 2) * (m + 1) * m * (m - 1))) := by
      rw [sumN_add, sumN_const]; congr 1; exact sumN_mul n 24 _
    have d2 : (sumN n fun t => 24 * X (cls n r t) n + 4 * n * ((m + 1) * m * (m - 1))) = 24 * (sumN n fun t => X (cls n r t) n) + n * (4 * n * ((m + 1) * m * (m - 1))) := by
      rw [sumN_add, sumN_const]; congr 1; exact sumN_mul n 24 _
    rw [d1, d2, b1, b2]
    generalize (sumN m fun i => t2 n (lev n i)) = x at *
    have b4 := sharp_identity n m r (by omega)
    have b5 := strip_int n r (by omega)
    have c1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
    have c2 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    have b3' : 24 * (x : Int) + 4 * n * ((m + 1) * m * (m - 1)) = 6 * (n * (n - 1)) * (m * (m - 1)) := by rw [← c1, ← c2]; exact_mod_cast b3
    apply Int.ofNat_inj.1
    simp only [Int.natCast_add, Int.natCast_mul, b5, c1]
    rw [← b3'] at b4
    show 24 * ((r : Int) * x) + n * (3 * (((m : Int) + 2) * (m + 1) * m * (m - 1))) = n * ((r : Int) * (r - 1) * (r - 2) * (2 * n - 3 - r)) + n * (4 * n * (((m : Int) + 1) * m * (m - 1)))
    grind
/-- The bound in `one_page_weights` is sharp: there is equality if the graph consists of `m` or `m + 1` consecutive classes of parallel edges. -/
theorem one_page_weights_sharp {n m r t : Nat} (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) (hr : r = m ∨ r = m + 1) (D : GraphDrawing n 1) (hpos : ∀ i, D.pos i = i.val)
    (h : ∀ i j, i ≠ j → (D.page i j ≠ none ↔ (i.val + j.val + t) % n < r)) :
    24 * D.weight m + 3 * ((m + 2) * (m + 1) * m * (m - 1)) = 24 * D.crossings + 4 * n * ((m + 1) * m * (m - 1)) := by
  have hn : 0 < n := by omega
  have e1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F ⟨i % n, Nat.mod_lt _ hn⟩ := by
    intro F
    rw [← sumFin_val n fun i => F ⟨i % n, Nat.mod_lt _ hn⟩]
    unfold sumFin
    congr 2
    funext i
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
  have e2 : ∀ i j, i < n → j < n → (D.pos ⟨i % n, Nat.mod_lt _ hn⟩ < D.pos ⟨j % n, Nat.mod_lt _ hn⟩ ↔ i < j) := by
    intro i j hi hj
    rw [hpos, hpos]
    show i % n < j % n ↔ _
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  have e3 : ∀ a b, a < b → b < n → pg (fun a b => code (D.page ⟨a % n, Nat.mod_lt _ hn⟩ ⟨b % n, Nat.mod_lt _ hn⟩)) 0 a b = cls n r (t % n) a b := by
    intro a b hab hb
    have h3 := h ⟨a % n, Nat.mod_lt _ hn⟩ ⟨b % n, Nat.mod_lt _ hn⟩ (fun h4 => by
      have h5 : a % n = b % n := congrArg Fin.val h4
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h5; omega)
    have h4 := code_lt (D.page ⟨a % n, Nat.mod_lt _ hn⟩ ⟨b % n, Nat.mod_lt _ hn⟩)
    have h5 : (a % n + b % n + t) % n = (a + b + t % n) % n := by
      rw [Nat.mod_eq_of_lt (show a < n by omega), Nat.mod_eq_of_lt hb, Nat.add_mod_mod]
    have h3 : D.page ⟨a % n, Nat.mod_lt _ hn⟩ ⟨b % n, Nat.mod_lt _ hn⟩ ≠ none ↔ (a % n + b % n + t) % n < r := h3
    rw [h5] at h3
    show (if code (D.page ⟨a % n, Nat.mod_lt _ hn⟩ ⟨b % n, Nat.mod_lt _ hn⟩) = 0 then 1 else 0) = if (a + b + t % n) % n < r then 1 else 0
    by_cases h6 : (a + b + t % n) % n < r
    · rw [ite_eq_left h6, ite_eq_left (by have := h4.2 (h3.2 h6); omega)]
    · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 (h3.1 (h4.1 (by omega)))]
  have e4 := cls_equal h1 h2 hr (Nat.mod_lt t hn)
  rw [ordered_weight D _ e1 e2, ordered_page D _ e1 e2]
  have e5 : ∀ i, Y (pg (fun a b => code (D.page ⟨a % n, Nat.mod_lt _ hn⟩ ⟨b % n, Nat.mod_lt _ hn⟩)) 0) n i = Y (cls n r (t % n)) n i := fun i =>
    t2_congr fun a b hab hb => by rw [e3 a b hab hb]
  have e6 : X (pg (fun a b => code (D.page ⟨a % n, Nat.mod_lt _ hn⟩ ⟨b % n, Nat.mod_lt _ hn⟩)) 0) n = X (cls n r (t % n)) n :=
    t4_congr fun a b c d hab hbc hcd hd => by rw [e3 a c (by omega) (by omega), e3 b d (by omega) hd]
  rw [e6, sumN_congr fun i _ => e5 i]
  exact e4
end KPageCrossing
