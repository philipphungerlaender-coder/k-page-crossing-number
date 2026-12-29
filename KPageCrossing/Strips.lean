import KPageCrossing.Ladder
import KPageCrossing.Chordal
/-! Drawings of `K_{m,m}` with separated classes on few pages such that every edge is crossed only a few times. The edge between the `x`-th vertex of the first class
and the `y`-th vertex of the second class lies on the page with the number `⌊(l x + (l + 1) y) / (l (l + 3) + 1)⌋`. -/
namespace KPageCrossing.Strips

/-! ## Sums -/
theorem right_count (x c : Nat) : ∀ N, (sumN N fun a => if x < a ∧ a ≤ x + c then 1 else 0) = min (N - (x + 1)) c
  | 0 => by simp [sumN]
  | N + 1 => by
    show (sumN N fun a => if x < a ∧ a ≤ x + c then 1 else 0) + (if x < N ∧ N ≤ x + c then 1 else 0) = _
    rw [right_count x c N]
    split <;> omega
theorem left_count (x c : Nat) : ∀ N, (sumN N fun a => if a < x ∧ x ≤ a + c then 1 else 0) = min N x - (x - c)
  | 0 => by simp [sumN]
  | N + 1 => by
    show (sumN N fun a => if a < x ∧ x ≤ a + c then 1 else 0) + (if N < x ∧ x ≤ N + c then 1 else 0) = _
    rw [left_count x c N]
    split <;> omega
theorem far_right (F : Nat → Nat) (v : Nat) : ∀ N, (sumN N fun b => if v < b then F (b - v) else 0) = sumN (N - 1 - v) fun j => F (j + 1)
  | 0 => by rw [show 0 - 1 - v = 0 by omega]; rfl
  | N + 1 => by
    show (sumN N fun b => if v < b then F (b - v) else 0) + (if v < N then F (N - v) else 0) = _
    rw [far_right F v N]
    by_cases h : v < N
    · rw [ite_eq_left h, show N + 1 - 1 - v = (N - 1 - v) + 1 by omega]
      show _ = _ + F (N - 1 - v + 1)
      rw [show N - 1 - v + 1 = N - v by omega]
    · rw [ite_eq_right h, show N + 1 - 1 - v = N - 1 - v by omega]; rfl
theorem far_left (F : Nat → Nat) {v N : Nat} (h : v ≤ N) : (sumN N fun a => if a < v then F (v - a) else 0) = sumN v fun j => F (j + 1) := by
  rw [sumN_lt (fun a => F (v - a)) v N h, ← sumN_rev (fun j => F (j + 1)) v]
  exact sumN_congr fun i hi => by rw [show v - 1 - i + 1 = v - i by omega]
theorem cut (F : Nat → Nat) (l : Nat) (h : ∀ j, l < j → F j = 0) (M : Nat) : (sumN M fun j => F (j + 1)) ≤ sumN l fun j => F (j + 1) := by
  rcases Nat.le_total M l with h1 | h1
  · exact sumN_mono _ h1
  · obtain ⟨d, rfl⟩ : ∃ d, M = l + d := ⟨M - l, by omega⟩
    rw [sumN_split, (sumN_congr fun i _ => h (l + i + 1) (by omega)).trans (sumN_zero d)]
    exact Nat.le_refl _
theorem arith (l : Nat) : ∀ n, n ≤ l + 1 → 2 * (sumN n fun j => l + 1 - j) + n * n = n * (2 * l + 3)
  | 0, _ => by simp [sumN]
  | n + 1, h => by
    have ih := arith l n (by omega)
    show 2 * ((sumN n fun j => l + 1 - j) + (l + 1 - n)) + (n + 1) * (n + 1) = _
    have e1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
    have e2 : (n + 1) * (2 * l + 3) = n * (2 * l + 3) + (2 * l + 3) := Nat.succ_mul _ _
    omega

/-! ## The edges on one page -/
/-- `l i + (l + 1) j ≤ c` holds for at most this number of integers `i ≥ 1` -/
def room (l c j : Nat) : Nat := (c - (l + 1) * j) / l
theorem room_zero {l c j : Nat} (hl : 1 ≤ l) (hc : c ≤ l * (l + 3)) (hj : l < j) : room l c j = 0 := by
  have h1 : (l + 1) * (l + 1) ≤ (l + 1) * j := Nat.mul_le_mul_left _ hj
  have h2 : (l + 1) * (l + 1) = l * l + 2 * l + 1 := by grind
  have h3 : l * (l + 3) = l * l + 3 * l := by grind
  exact Nat.div_eq_of_lt (by omega)
theorem room_add {l c c' j : Nat} (hl : 1 ≤ l) (hc : c + c' = l * (l + 3)) (h1 : 1 ≤ j) (h2 : j ≤ l) : room l c j + room l c' j ≤ l + 2 - j := by
  unfold room
  have a1 := Nat.div_mul_le_self (c - (l + 1) * j) l
  have a2 := Nat.div_mul_le_self (c' - (l + 1) * j) l
  generalize (c - (l + 1) * j) / l = A at a1 ⊢
  generalize (c' - (l + 1) * j) / l = B at a2 ⊢
  refine Classical.byContradiction fun h => ?_
  have a3 : (l + 3 - j) * l ≤ (A + B) * l := Nat.mul_le_mul_right l (by omega)
  have a4 : (l + 3 - j) * l + j * l = l * (l + 3) := by rw [← Nat.add_mul, show l + 3 - j + j = l + 3 by omega, Nat.mul_comm]
  have a5 : (A + B) * l = A * l + B * l := Nat.add_mul _ _ _
  have a6 : (l + 1) * j = j * l + j := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  rcases Nat.eq_zero_or_pos A with hA | hA <;> rcases Nat.eq_zero_or_pos B with hB | hB
  · omega
  · subst hA
    have := Nat.mul_le_mul_right l hB
    omega
  · subst hB
    have := Nat.mul_le_mul_right l hA
    omega
  · have := Nat.mul_le_mul_right l hB
    have := Nat.mul_le_mul_right l hA
    omega

def val (l x y : Nat) : Nat := l * x + (l + 1) * y
def wid (l : Nat) : Nat := l * (l + 3) + 1
theorem step_right {l x y x' y' : Nat} (hl : 1 ≤ l) (hx : x < x') (hy : y < y') (h : val l x' y' / wid l = val l x y / wid l) :
    x' ≤ x + room l (wid l - 1 - val l x y % wid l) (y' - y) := by
  have hW : 0 < wid l := Nat.succ_pos _
  have a1 := Nat.div_add_mod (val l x y) (wid l)
  have a2 := Nat.div_add_mod (val l x' y') (wid l)
  have a3 := Nat.mod_lt (val l x y) hW
  have a4 := Nat.mod_lt (val l x' y') hW
  rw [h] at a2
  obtain ⟨i, rfl⟩ : ∃ i, x' = x + i := ⟨x' - x, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, y' = y + j := ⟨y' - y, by omega⟩
  have a5 : val l (x + i) (y + j) = val l x y + (i * l + (l + 1) * j) := by unfold val; grind
  rw [show y + j - y = j by omega]
  have a6 : i ≤ room l (wid l - 1 - val l x y % wid l) j := by
    unfold room
    exact (Nat.le_div_iff_mul_le hl).2 (by omega)
  omega
theorem step_left {l x y x' y' : Nat} (hl : 1 ≤ l) (hx : x' < x) (hy : y' < y) (h : val l x' y' / wid l = val l x y / wid l) :
    x ≤ x' + room l (val l x y % wid l) (y - y') := by
  have hW : 0 < wid l := Nat.succ_pos _
  have a1 := Nat.div_add_mod (val l x y) (wid l)
  have a2 := Nat.div_add_mod (val l x' y') (wid l)
  rw [h] at a2
  obtain ⟨i, rfl⟩ : ∃ i, x = x' + i := ⟨x - x', by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, y = y' + j := ⟨y - y', by omega⟩
  have a5 : val l (x' + i) (y' + j) = val l x' y' + (i * l + (l + 1) * j) := by unfold val; grind
  rw [show y' + j - y' = j by omega]
  have a6 : i ≤ room l (val l (x' + i) (y' + j) % wid l) j := by
    unfold room
    exact (Nat.le_div_iff_mul_le hl).2 (by omega)
  omega
/-- the edges that cross a given edge, counted by the difference in the second class -/
theorem total {l c c' v N : Nat} (hl : 1 ≤ l) (hc : c + c' = l * (l + 3)) (hv : v ≤ N) :
    2 * ((sumN N fun b => if v < b then room l c (b - v) else 0) + sumN N fun a => if a < v then room l c' (v - a) else 0) ≤ l * (l + 3) := by
  rw [far_right (room l c) v N, far_left (room l c') hv]
  have h1 := cut (room l c) l (fun j hj => room_zero hl (by omega) hj) (N - 1 - v)
  have h2 := cut (room l c') l (fun j hj => room_zero hl (by omega) hj) v
  have h3 : (sumN l fun j => room l c (j + 1)) + (sumN l fun j => room l c' (j + 1)) ≤ sumN l fun j => l + 1 - j := by
    rw [← sumN_add]
    exact sumN_le fun j hj => by
      have := room_add hl hc (show 1 ≤ j + 1 by omega) (show j + 1 ≤ l by omega)
      omega
  have h4 := arith l l (by omega)
  have h5 : l * (2 * l + 3) = l * (l + 3) + l * l := by grind
  omega

/-! ## The drawing -/
theorem page_lt {l m k x y : Nat} (hk : (2 * l + 1) * (m - 1) < (l * (l + 3) + 1) * k) (hx : x < m) (hy : y < m) : val l x y / wid l < k := by
  refine Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt ?_ hk)
  have h1 : l * x ≤ l * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (l + 1) * y ≤ (l + 1) * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (2 * l + 1) * (m - 1) = l * (m - 1) + (l + 1) * (m - 1) := by rw [← Nat.add_mul]; congr 1; omega
  unfold val
  omega
def drawing {l m k : Nat} (hk : (2 * l + 1) * (m - 1) < (l * (l + 3) + 1) * k) : GraphDrawing (m + m) k where
  pos u := u.val
  pos_inj _ _ h := Fin.ext h
  page u v :=
    if h : u.val < m ∧ m ≤ v.val then some ⟨val l u.val (v.val - m) / wid l, page_lt hk h.1 (by omega)⟩
    else if h : v.val < m ∧ m ≤ u.val then some ⟨val l v.val (u.val - m) / wid l, page_lt hk h.1 (by omega)⟩ else none
  page_symm u v := by
    by_cases h1 : u.val < m ∧ m ≤ v.val
    · rw [dite_eq_left h1, dite_eq_right (show ¬ (v.val < m ∧ m ≤ u.val) by omega), dite_eq_left h1]
    · by_cases h2 : v.val < m ∧ m ≤ u.val
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2, dite_eq_right h1]
end KPageCrossing.Strips
namespace KPageCrossing
open Strips Chordal
/-- `K_{m,m}` if the vertices of one class lie before those of the other class: for `q = l (l + 3) / 2` with `l ≥ 1`, that is, `q = 2, 5, 9, 14, …`, there is a drawing on `k` pages
in which every edge is crossed at most `q` times if `(2 q + 1) k > (2 l + 1) (m - 1)`. So about `(2 l + 1) m / (2 q + 1)` pages are enough, and this is less than `2 m / (l + 2)`. -/
theorem bipartite_strips {l m k : Nat} (hl : 1 ≤ l) (hk : (2 * l + 1) * (m - 1) < (l * (l + 3) + 1) * k) :
    ∃ D : GraphDrawing (m + m) k, (∀ u v, u.val < m → m ≤ v.val → D.pos u < D.pos v ∧ D.page u v ≠ none) ∧ ∀ u v, D.pos u < D.pos v → 2 * D.edgeCrossings u v ≤ l * (l + 3) := by
  refine ⟨drawing hk, fun u v h1 h2 => ⟨show u.val < v.val by omega, ?_⟩, fun u v huv => ?_⟩
  · show (if h : u.val < m ∧ m ≤ v.val then _ else _) ≠ none
    rw [dite_eq_left ⟨h1, h2⟩]; exact Option.some_ne_none _
  · change u.val < v.val at huv
    by_cases h : u.val < m ∧ m ≤ v.val
    · have p1 : (drawing hk).page u v = some ⟨val l u.val (v.val - m) / wid l, page_lt hk h.1 (by omega)⟩ := dite_eq_left h
      have h1 : (val l u.val (v.val - m) % wid l) < wid l := Nat.mod_lt _ (Nat.succ_pos _)
      have hW : wid l = l * (l + 3) + 1 := rfl
      let c := wid l - 1 - val l u.val (v.val - m) % wid l
      let c' := val l u.val (v.val - m) % wid l
      let R : Nat → Nat → Nat := fun a b => if v.val < b then (if u.val < a ∧ a ≤ u.val + room l c (b - v.val) then 1 else 0) else 0
      let L : Nat → Nat → Nat := fun a b => if a < v.val then (if b < u.val ∧ u.val ≤ b + room l c' (v.val - a) then 1 else 0) else 0
      have h2 : (drawing hk).edgeCrossings u v ≤ sumFin (m + m) fun a => sumFin (m + m) fun b => R a.val b.val + L a.val b.val := by
        unfold GraphDrawing.edgeCrossings
        refine sumFin_le fun a => sumFin_le fun b => ?_
        split
        · rename_i h3
          obtain ⟨⟨h4, h5⟩, h6, _, h7⟩ := h3
          change u.val < a.val at h4
          change a.val < v.val at h5
          change b.val < u.val ∨ v.val < b.val at h6
          rw [p1] at h7
          by_cases h8 : a.val < m ∧ m ≤ b.val
          · rw [show (drawing hk).page a b = some ⟨val l a.val (b.val - m) / wid l, page_lt hk h8.1 (by omega)⟩ from dite_eq_left h8] at h7
            have h9 : val l a.val (b.val - m) / wid l = val l u.val (v.val - m) / wid l := congrArg Fin.val (Option.some.inj h7)
            have h10 := step_right hl h4 (show v.val - m < b.val - m by omega) h9
            rw [show b.val - m - (v.val - m) = b.val - v.val by omega] at h10
            have h11 : R a.val b.val = 1 := by
              show (if v.val < b.val then _ else 0) = 1
              rw [ite_eq_left (show v.val < b.val by omega)]; exact ite_eq_left ⟨h4, h10⟩
            omega
          · by_cases h9 : b.val < m ∧ m ≤ a.val
            · rw [show (drawing hk).page a b = some ⟨val l b.val (a.val - m) / wid l, page_lt hk h9.1 (by omega)⟩ from (dite_eq_right h8).trans (dite_eq_left h9)] at h7
              have h10 : val l b.val (a.val - m) / wid l = val l u.val (v.val - m) / wid l := congrArg Fin.val (Option.some.inj h7)
              have h11 := step_left hl (show b.val < u.val by omega) (show a.val - m < v.val - m by omega) h10
              rw [show v.val - m - (a.val - m) = v.val - a.val by omega] at h11
              have h12 : L a.val b.val = 1 := by
                show (if a.val < v.val then _ else 0) = 1
                rw [ite_eq_left h5]; exact ite_eq_left ⟨by omega, h11⟩
              omega
            · rw [show (drawing hk).page a b = none from (dite_eq_right h8).trans (dite_eq_right h9)] at h7
              exact absurd h7 (Option.some_ne_none _).symm
        · exact Nat.zero_le _
      have h3 : (sumFin (m + m) fun a => sumFin (m + m) fun b => R a.val b.val + L a.val b.val) =
          (sumN (m + m) fun b => sumN (m + m) fun a => R a b) + sumN (m + m) fun a => sumN (m + m) fun b => L a b := by
        rw [← sumN_comm, ← sumN_add, ← sumFin_val]
        refine sumFin_congr fun a => ?_
        rw [← sumN_add, ← sumFin_val]
      have h4 : (sumN (m + m) fun b => sumN (m + m) fun a => R a b) ≤ sumN (m + m) fun b => if v.val < b then room l c (b - v.val) else 0 := sumN_le fun b _ => by
        by_cases h5 : v.val < b
        · rw [ite_eq_left h5, sumN_congr fun a _ => show R a b = _ from ite_eq_left h5, right_count]; exact Nat.min_le_right _ _
        · rw [ite_eq_right h5, sumN_congr fun a _ => show R a b = _ from ite_eq_right h5, sumN_zero]; exact Nat.le_refl _
      have h5 : (sumN (m + m) fun a => sumN (m + m) fun b => L a b) ≤ sumN (m + m) fun a => if a < v.val then room l c' (v.val - a) else 0 := sumN_le fun a _ => by
        by_cases h6 : a < v.val
        · rw [ite_eq_left h6, sumN_congr fun b _ => show L a b = _ from ite_eq_left h6, left_count]; omega
        · rw [ite_eq_right h6, sumN_congr fun b _ => show L a b = _ from ite_eq_right h6, sumN_zero]; exact Nat.le_refl _
      have h6 := total (c := c) (c' := c') (v := v.val) (N := m + m) hl (by show wid l - 1 - _ + _ = _; omega) (by omega)
      omega
    · have p1 : (drawing hk).page u v = none := (dite_eq_right h).trans (dite_eq_right (by omega))
      have h1 : (drawing hk).edgeCrossings u v = 0 := by
        unfold GraphDrawing.edgeCrossings
        refine Eq.trans (sumFin_congr fun a => Eq.trans (sumFin_congr fun b => ite_eq_right fun h => h.2.2.1 p1) ((sumFin_val (m + m) fun _ => 0).trans (sumN_zero _))) ((sumFin_val (m + m) fun _ => 0).trans (sumN_zero _))
      rw [h1]; exact Nat.zero_le _
end KPageCrossing
