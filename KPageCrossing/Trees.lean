import KPageCrossing.IntervalGraph
import KPageCrossing.Bipartite
/-! One page: a lower bound for the number of crossings if the vertices can be numbered such that for every vertex `i` the neighbours before `i` are pairwise adjacent, and there are at least `min i k` of them.
The bound is the number of crossings in a drawing of the `k`-th power of a path. The crossings are counted at the last of the four vertices. The file `Chordal.lean` shows that every `k`-connected chordal graph has such a numbering.
In the lemmas, the letter `k` is used instead of `d`. -/
namespace KPageCrossing.Trees
open Intervals

/-! ## Sums -/
theorem le_sum (F : Nat → Nat) {a b : Nat} (h : a < b) : F a ≤ sumN b F := Nat.le_trans (Nat.le_add_left (F a) (sumN a F)) (sumN_mono F (show a + 1 ≤ b from h))
/-- `⌊(r - 1)² / 4⌋` -/
def half (r : Nat) : Nat := sumN r fun j => j / 2
/-- `r (r - 1) (r - 2) / 6` -/
def tet (r : Nat) : Nat := sumN r ch
/-- the sum of the numbers `⌊j / 2⌋ (r - j)` -/
def loss (r : Nat) : Nat := sumN r fun j => j / 2 * (r - j)
/-- the closed forms -/
theorem half_eq (r : Nat) : 4 * half r + 2 * r = r * r + r % 2 := sum_halves r
theorem ch_add (r : Nat) : 2 * ch r + r = r * r := by
  have h1 := ch_eq r
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.add_sub_cancel] at h1
    have : (r + 1) * (r + 1) = (r + 1) * r + (r + 1) := by grind
    omega
theorem tet_eq : ∀ r, 6 * tet r + 3 * (r * r) = r * r * r + 2 * r
  | 0 => rfl
  | r + 1 => by
    have ih := tet_eq r
    have h1 := ch_add r
    show 6 * (tet r + ch r) + _ = _
    have h2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by grind
    have h3 : (r + 1) * (r + 1) * (r + 1) = r * r * r + 3 * (r * r) + 3 * r + 1 := by grind
    omega
theorem loss_succ (r : Nat) : loss (r + 1) = loss r + half (r + 1) := by
  show sumN r (fun j => j / 2 * (r + 1 - j)) + r / 2 * (r + 1 - r) = sumN r _ + (sumN r (fun j => j / 2) + r / 2)
  rw [show r + 1 - r = 1 by omega, Nat.mul_one, ← Nat.add_assoc, ← sumN_add]
  congr 1
  exact sumN_congr fun j hj => by rw [show r + 1 - j = (r - j) + 1 by omega, Nat.mul_add, Nat.mul_one]
/-- the closed form of the number `tet r + loss r` -/
theorem number_eq : ∀ r, 8 * (tet r + loss r) + 5 * (r * r) = 2 * (r * r * r) + 2 * r + r % 2
  | 0 => rfl
  | r + 1 => by
    have ih := number_eq r
    have h1 := ch_add r
    have h2 := half_eq (r + 1)
    rw [loss_succ]
    show 8 * (tet r + ch r + _) + _ = _
    have h3 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by grind
    have h4 : (r + 1) * (r + 1) * (r + 1) = r * r * r + 3 * (r * r) + 3 * r + 1 := by grind
    omega
/-- the number of crossings with the last vertex `i` in the best drawing of the `k`-th power of a path -/
def best (k i : Nat) : Nat := tet (min i k) + sumN (i - k) fun s => half (k - s)
theorem best_sum (k : Nat) : ∀ m, sumN k (fun j => j / 2 * min (k - j) m) = sumN m fun s => half (k - s)
  | 0 => (sumN_congr fun j _ => by rw [Nat.min_zero, Nat.mul_zero]).trans (sumN_zero k)
  | m + 1 => by
    show _ = sumN m (fun s => half (k - s)) + half (k - m)
    rw [← best_sum k m]
    unfold half
    rw [← sumN_lt (fun j => j / 2) (k - m) k (by omega), ← sumN_add]
    refine sumN_congr fun j _ => ?_
    by_cases c : j < k - m
    · rw [ite_eq_left c, show min (k - j) (m + 1) = min (k - j) m + 1 by omega, Nat.mul_add, Nat.mul_one]
    · rw [ite_eq_right c, show min (k - j) (m + 1) = min (k - j) m by omega, Nat.add_zero]

/-! ## Vertices with many neighbours in a complete subgraph -/
theorem one_point (y : Nat) : ∀ N, y < N → sumN N (fun v => if v = y then 1 else 0) = 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show sumN N _ + (if N = y then 1 else 0) = 1
    by_cases c : N = y
    · rw [ite_eq_left c, (sumN_congr fun v hv => ite_eq_right (by omega)).trans (sumN_zero N)]
    · rw [ite_eq_right c, one_point y N (by omega)]
/-- a subset with `m` elements -/
theorem subset (f : Nat → Nat) (hf : ∀ u, f u ≤ 1) {m : Nat} : ∀ i, m ≤ sumN i f → ∃ x : Nat → Nat, (∀ u, x u ≤ f u) ∧ sumN i x = m
  | 0, h => ⟨fun _ => 0, fun _ => Nat.zero_le _, (Nat.le_zero.1 h).symm⟩
  | i + 1, h => by
    have h' : m ≤ sumN i f + f i := h
    rcases Nat.lt_or_ge (sumN i f) m with c | c
    · exact ⟨f, fun _ => Nat.le_refl _, by show sumN i f + f i = m; have := hf i; omega⟩
    · obtain ⟨x, hx, hs⟩ := subset f hf i c
      refine ⟨fun u => if u < i then x u else 0, fun u => ?_, ?_⟩
      · dsimp only
        split
        · exact hx u
        · exact Nat.zero_le _
      · show sumN i (fun u => if u < i then x u else 0) + (if i < i then x i else 0) = m
        rw [ite_eq_right (Nat.lt_irrefl i), Nat.add_zero, sumN_congr (G := x) fun u hu => ite_eq_left hu, hs]
section
variable {n k : Nat} {adj : Nat → Nat → Nat} (h01 : ∀ a b, adj a b ≤ 1) (hsy : ∀ a b, adj a b = adj b a)
  (hcl : ∀ u v w, u < w → v < w → w < n → u ≠ v → adj u w = 1 → adj v w = 1 → adj u v = 1) (hdg : ∀ i, i < n → min i k ≤ dg adj i)
include h01 hsy hcl hdg
/-- Let `x` describe a set of `k` pairwise adjacent vertices among the first `k + t` vertices. If `s ≤ t`, then at least `s` of the other ones of these vertices have at least `k + 1 - s` neighbours in this set. -/
theorem many_neighbours : ∀ t, k + t ≤ n → ∀ x : Nat → Nat, (∀ u, x u ≤ 1) → sumN (k + t) x = k → (∀ u v, u < k + t → v < k + t → u ≠ v → x u = 1 → x v = 1 → adj u v = 1) →
    ∀ s, s ≤ t → s ≤ sumN (k + t) fun v => (1 - x v) * if k + 1 - s ≤ sumN (k + t) (fun u => x u * adj u v) then 1 else 0
  | 0, _, _, _, _, _, s, hs => by rw [Nat.le_zero.1 hs]; exact Nat.zero_le _
  | t + 1, hn, x, hx, hsum, hq, s, hs => by
    have ih := many_neighbours t (by omega)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have hd : k ≤ sumN (k + t) fun u => adj u (k + t) := by have := hdg (k + t) (by omega); rwa [Nat.min_eq_right (by omega)] at this
    have hsum' : sumN (k + t) x + x (k + t) = k := hsum
    show r + 1 ≤ sumN (k + t) (fun v => (1 - x v) * if k + 1 - (r + 1) ≤ sumN (k + t) (fun u => x u * adj u v) + x (k + t) * adj (k + t) v then 1 else 0) +
      (1 - x (k + t)) * if k + 1 - (r + 1) ≤ sumN (k + t) (fun u => x u * adj u (k + t)) + x (k + t) * adj (k + t) (k + t) then 1 else 0
    rcases bit_cases (hx (k + t)) with e | e
    · -- the last vertex does not belong to the set
      rw [e] at hsum' ⊢
      have hq' : ∀ u v, u < k + t → v < k + t → u ≠ v → x u = 1 → x v = 1 → adj u v = 1 := fun u v hu hv => hq u v (by omega) (by omega)
      by_cases c : r + 1 ≤ t
      · refine Nat.le_trans (ih x hx hsum' hq' (r + 1) c) (Nat.le_trans (sumN_le fun v _ => Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _))
        rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
      · obtain rfl : r = t := by omega
        have h1 := ih x hx hsum' hq' r (Nat.le_refl _)
        have h2 : sumN (k + r) (fun v => (1 - x v) * if k + 1 - r ≤ sumN (k + r) (fun u => x u * adj u v) then 1 else 0) ≤
            sumN (k + r) fun v => (1 - x v) * if k + 1 - (r + 1) ≤ sumN (k + r) (fun u => x u * adj u v) + 0 * adj (k + r) v then 1 else 0 := by
          refine sumN_le fun v _ => Nat.mul_le_mul_left _ ?_
          split <;> split <;> omega
        have h3 : sumN (k + r) (fun u => x u + adj u (k + r)) ≤ sumN (k + r) fun u => 1 + x u * adj u (k + r) := by
          refine sumN_le fun u _ => ?_
          rcases bit_cases (hx u) with a | a <;> rcases bit_cases (h01 u (k + r)) with b | b <;> rw [a, b] <;> decide
        rw [sumN_add, sumN_add, sumN_const] at h3
        rw [ite_eq_left (c := k + 1 - (r + 1) ≤ sumN (k + r) (fun u => x u * adj u (k + r)) + 0 * adj (k + r) (k + r)) (by omega)]
        omega
    · -- the last vertex belongs to the set: it has a neighbour `y` that does not belong to it
      rw [e] at hsum' ⊢
      obtain ⟨y, hy, hy1, hy2⟩ : ∃ y, y < k + t ∧ adj y (k + t) = 1 ∧ x y = 0 := Classical.byContradiction fun h' => by
        have : sumN (k + t) (fun u => adj u (k + t)) ≤ sumN (k + t) x := sumN_le fun u hu => by
          rcases bit_cases (h01 u (k + t)) with a | a
          · rw [a]; exact Nat.zero_le _
          · rcases bit_cases (hx u) with b | b
            · exact absurd ⟨u, hu, a, b⟩ h'
            · rw [a, b]; exact Nat.le_refl _
        omega
      have hyx : ∀ u, u < k + t → x u = 1 → adj u y = 1 := fun u hu a =>
        hcl u y (k + t) hu hy (by omega) (fun h => by subst h; omega) (hq u (k + t) (by omega) (by omega) (by omega) a e) hy1
      have hone := one_point y (k + t) hy
      have hyall : sumN (k + t) (fun u => x u * adj u y) + 1 * adj (k + t) y = k := by
        rw [sumN_congr (G := x) fun u hu => ?_, hsy (k + t) y, hy1]
        · exact hsum'
        · rcases bit_cases (hx u) with a | a
          · rw [a, Nat.zero_mul]
          · rw [a, hyx u hu a]
      have h1 := ih (fun u => if u = y then 1 else x u) (fun u => by have := hx u; split <;> omega)
        (by
          rw [sumN_congr (G := fun u => x u + if u = y then 1 else 0) fun u _ => ?_, sumN_add, hone]
          · exact hsum'
          · by_cases c : u = y
            · rw [ite_eq_left c, ite_eq_left c, c, hy2]
            · rw [ite_eq_right c, ite_eq_right c, Nat.add_zero])
        (fun u v hu hv huv a b => by
          by_cases c : u = y
          · rw [ite_eq_right (fun h => huv (c.trans h.symm))] at b
            rw [c, hsy]; exact hyx v hv b
          · rw [ite_eq_right c] at a
            by_cases c' : v = y
            · rw [c']; exact hyx u hu a
            · rw [ite_eq_right c'] at b
              exact hq u v (by omega) (by omega) huv a b) r (by omega)
      have h2 : sumN (k + t) (fun v => (1 - if v = y then 1 else x v) * (if k + 1 - r ≤ sumN (k + t) (fun u => (if u = y then 1 else x u) * adj u v) then 1 else 0) + if v = y then 1 else 0) ≤
          sumN (k + t) fun v => (1 - x v) * if k + 1 - (r + 1) ≤ sumN (k + t) (fun u => x u * adj u v) + 1 * adj (k + t) v then 1 else 0 := by
        refine sumN_le fun v _ => ?_
        by_cases c : v = y
        · subst c
          rw [ite_eq_left rfl, ite_eq_left rfl, hy2, hyall, ite_eq_left (by omega : k + 1 - (r + 1) ≤ k)]; omega
        · rw [ite_eq_right c, ite_eq_right c, Nat.add_zero]
          refine Nat.mul_le_mul_left _ ?_
          have : sumN (k + t) (fun u => (if u = y then 1 else x u) * adj u v) ≤ sumN (k + t) fun u => x u * adj u v + if u = y then 1 else 0 := by
            refine sumN_le fun u _ => ?_
            by_cases d : u = y
            · rw [ite_eq_left d, ite_eq_left d, Nat.one_mul]
              exact Nat.le_trans (h01 u v) (Nat.le_add_left _ _)
            · rw [ite_eq_right d, ite_eq_right d]; exact Nat.le_refl _
          rw [sumN_add, hone] at this
          split <;> split <;> omega
      rw [sumN_add, hone] at h2
      omega
/-- a lower bound for the number of crossings with the last vertex `i` -/
theorem last_vertex {i : Nat} (hi : i < n) (K : Nat → Nat) (hK : ∀ y z, y < i → z < i → K y = K z → y = z) :
    best k i ≤ sumN i fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then adj y i * adj u z else 0 := by
  -- we only use `min i k` of the edges from `i` to vertices before `i`
  obtain ⟨x, hx, hxs⟩ := subset (fun u => adj u i) (fun u => h01 u i) i (hdg i hi)
  have hx1 : ∀ u, x u ≤ 1 := fun u => Nat.le_trans (hx u) (h01 u i)
  have hx2 : ∀ u, x u = 1 → adj u i = 1 := fun u a => by have : x u ≤ adj u i := hx u; have := h01 u i; omega
  let B : Nat → Nat → Nat := fun a b => if b = i then x a else if a = i then x b else adj a b
  have b1 : ∀ y, B y i = x y := fun y => ite_eq_left rfl
  have b2 : ∀ u z, u < i → z < i → B u z = adj u z := fun u z hu hz => by
    show (if z = i then x u else if u = i then x z else adj u z) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have b3 : dg B i = min i k := (sumN_congr fun h _ => b1 h).trans hxs
  have h1 := last_vertex_floor (adj := B) (fun a b => by show (if b = i then x a else if a = i then x b else adj a b) ≤ 1; split; exact hx1 a; split; exact hx1 b; exact h01 a b)
    (fun a b => by
      show (if b = i then x a else if a = i then x b else adj a b) = if a = i then x b else if b = i then x a else adj b a
      by_cases c : a = i <;> by_cases d : b = i <;> simp only [c, d, ite_true, ite_false]
      exact hsy a b) (i := i)
    (fun u z hu hz huz a b => by rw [b1] at a b; rw [b2 u z hu hz]; exact hcl u z i hu hz hi huz (hx2 u a) (hx2 z b)) (fun j => if i ≤ k then 0 else min (k - j) (i - k)) (fun j hj => by
    show (if i ≤ k then 0 else min (k - j) (i - k)) ≤ _
    by_cases c : i ≤ k
    · rw [ite_eq_left c]; exact Nat.zero_le _
    · rw [ite_eq_right c]
      rw [b3] at hj
      obtain ⟨t, rfl⟩ : ∃ t, i = k + t := ⟨i - k, by omega⟩
      rw [Nat.min_eq_right (by omega)] at hxs
      refine Nat.le_trans (many_neighbours h01 hsy hcl hdg t (by omega) x hx1 hxs (fun u v hu hv huv a b => hcl u v (k + t) hu hv hi huv (hx2 u a) (hx2 v b)) (min (k - j) (k + t - k)) (by omega)) ?_
      refine sumN_le fun v hv => ?_
      rw [b1 v, sumN_congr (F := fun y => B y (k + t) * B v y) (G := fun u => x u * adj u v) fun u hu => by rw [b1, b2 v u hv hu, hsy v u]]
      refine Nat.mul_le_mul_left _ ?_
      split <;> split <;> omega) K hK
  rw [b3] at h1
  refine Nat.le_trans ?_ (show (sumN i fun u => sumN i fun y => sumN i fun z => if K u < K y ∧ K y < K z then B y i * B u z else 0) ≤ _ from
    sumN_le fun u hu => sumN_le fun y _ => sumN_le fun z hz => by
      rw [b1, b2 u z hu hz]
      split
      · exact Nat.mul_le_mul_right _ (hx y)
      · exact Nat.le_refl _)
  unfold best
  by_cases c : i ≤ k
  · rw [show i - k = 0 by omega]
    have h2 := tet_eq (min i k)
    show tet (min i k) + 0 ≤ _
    omega
  · rw [Nat.min_eq_right (by omega)] at h1 ⊢
    have h2 := tet_eq k
    rw [sumN_congr (F := fun j => j / 2 * if i ≤ k then 0 else min (k - j) (i - k)) (G := fun j => j / 2 * min (k - j) (i - k)) fun j _ => by rw [ite_eq_right c], best_sum] at h1
    omega
/-- every drawing of a `k`-tree -/
theorem tree_ordered (P : Nat → Nat) (hP : ∀ a b, a < n → b < n → P a = P b → a = b) :
    sumN n (best k) ≤ quad n fun a b c d => if P a < P b ∧ P b < P c ∧ P c < P d then adj a c * adj b d else 0 := by
  have h1 := crossings_by_last hsy P hP (fun i => 2 * best k i) fun i hi K hK => Nat.mul_le_mul_left 2 (last_vertex h01 hsy hcl hdg hi K hK)
  rw [sumN_mul] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.zero_lt_succ 1)
end
/-- the closed form of the number `tet k + loss k` -/
theorem factor_eq (k : Nat) : (k * (k - 2) * (2 * k - 1) + 7) / 8 = tet k + loss k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · rcases (show k = 0 ∨ k = 1 by omega) with e | e <;> subst e <;> rfl
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 := number_eq (2 + t)
    rw [show 2 + t - 2 = t by omega, show 2 * (2 + t) - 1 = 2 * t + 3 by omega]
    have a1 : (2 + t) * t * (2 * t + 3) + 5 * ((2 + t) * (2 + t)) = 2 * ((2 + t) * (2 + t) * (2 + t)) + 2 * (2 + t) := by grind
    omega
theorem half_sum (k : Nat) : sumN k (fun s => half (k - s)) = loss k := by
  rw [← best_sum k k]
  exact sumN_congr fun j _ => by rw [Nat.min_eq_left (Nat.sub_le _ _)]
theorem best_lower (n k : Nat) : (tet k + loss k) * (n - 2 * k) ≤ sumN n (best k) := by
  rcases Nat.lt_or_ge n (2 * k) with h | h
  · rw [show n - 2 * k = 0 by omega]; exact Nat.zero_le _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 2 * k + m - 2 * k = m by omega, sumN_split, Nat.mul_comm, ← sumN_const]
    refine Nat.le_trans (sumN_le fun t _ => ?_) (Nat.le_add_left _ _)
    unfold best
    rw [Nat.min_eq_right (by omega), ← half_sum]
    exact Nat.add_le_add_left (sumN_mono _ (by omega)) _
theorem best_upper (n k : Nat) : sumN n (best k) ≤ (tet k + loss k) * n := by
  rw [Nat.mul_comm, ← sumN_const]
  refine sumN_le fun i _ => Nat.add_le_add (sumN_mono _ (Nat.min_le_right _ _)) ?_
  rw [← best_sum]
  exact sumN_le fun j _ => Nat.mul_le_mul_left _ (Nat.min_le_left _ _)

/-! ## The drawing of the power of a path -/
theorem count1 (m : Nat) : ∀ c, sumN (m + c) (fun a => if m ≤ a then 1 else 0) = c
  | 0 => (sumN_congr fun a ha => ite_eq_right (by omega)).trans (sumN_zero m)
  | c + 1 => by
    show sumN (m + c) _ + (if m ≤ m + c then 1 else 0) = c + 1
    rw [count1 m c, ite_eq_left (Nat.le_add_right _ _)]
theorem count2 (m : Nat) : ∀ c, t2 (m + c) (fun a _ => if m ≤ a then 1 else 0) = ch c
  | 0 => (sumN_congr fun b hb => (sumN_congr fun a ha => ite_eq_right (by omega)).trans (sumN_zero b)).trans (sumN_zero m)
  | c + 1 => by
    show t2 (m + c) _ + sumN (m + c) _ = ch c + c
    rw [count2 m c, count1 m c]
theorem count3 (m : Nat) : ∀ c, t3 (m + c) (fun a _ _ => if m ≤ a then 1 else 0) = tet c
  | 0 => (sumN_congr fun g hg => (sumN_congr fun b hb => (sumN_congr fun a ha => ite_eq_right (by omega)).trans (sumN_zero b)).trans (sumN_zero g)).trans (sumN_zero m)
  | c + 1 => by
    show t3 (m + c) _ + t2 (m + c) _ = tet c + ch c
    rw [count3 m c, count2 m c]
theorem parity1 (m : Nat) : ∀ c, sumN (m + c) (fun b => if m ≤ b ∧ b % 2 = (m + c) % 2 then 1 else 0) = c / 2
  | 0 => (sumN_congr fun a ha => ite_eq_right (by omega)).trans (sumN_zero m)
  | 1 => by
    show sumN m _ + (if m ≤ m ∧ m % 2 = (m + 1) % 2 then 1 else 0) = 0
    rw [ite_eq_right (by omega)]
    exact (sumN_congr fun a ha => ite_eq_right (by omega)).trans (sumN_zero m)
  | c + 2 => by
    show sumN (m + c) _ + (if m ≤ m + c ∧ (m + c) % 2 = (m + (c + 2)) % 2 then 1 else 0) + (if m ≤ m + c + 1 ∧ (m + c + 1) % 2 = (m + (c + 2)) % 2 then 1 else 0) = (c + 2) / 2
    rw [ite_eq_left (by omega), ite_eq_right (by omega), show (m + (c + 2)) % 2 = (m + c) % 2 by omega, parity1 m c]; omega
/-- pairs of numbers with the same parity -/
theorem parity2 (m : Nat) : ∀ c, t2 (m + c) (fun b g => if m ≤ b ∧ b % 2 = g % 2 then 1 else 0) = half c
  | 0 => (sumN_congr fun b hb => (sumN_congr fun a ha => ite_eq_right (by omega)).trans (sumN_zero b)).trans (sumN_zero m)
  | c + 1 => by
    show t2 (m + c) _ + sumN (m + c) (fun b => if m ≤ b ∧ b % 2 = (m + c) % 2 then 1 else 0) = half c + c / 2
    rw [parity2 m c, parity1 m c]
theorem parity_le {m M i : Nat} (hM : M ≤ i) : t2 i (fun b g => if m ≤ b ∧ g < M ∧ b % 2 = g % 2 then 1 else 0) ≤ half (M - m) := by
  have h1 : t2 i (fun b g => if m ≤ b ∧ g < M ∧ b % 2 = g % 2 then 1 else 0) = t2 M fun b g => if m ≤ b ∧ b % 2 = g % 2 then 1 else 0 := by
    unfold t2
    rw [← sumN_lt _ M i hM]
    refine sumN_congr fun g _ => ?_
    by_cases c : g < M
    · rw [ite_eq_left c]; exact sumN_congr fun b _ => by simp [c]
    · rw [ite_eq_right c]; exact (sumN_congr fun b _ => ite_eq_right fun h => c h.2.1).trans (sumN_zero g)
  rw [h1]
  rcases Nat.le_total m M with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [parity2, show m + c - m = c by omega]; exact Nat.le_refl _
  · rw [show t2 M (fun b g => if m ≤ b ∧ b % 2 = g % 2 then 1 else 0) = 0 from
      (sumN_congr fun b hb => (sumN_congr fun a ha => ite_eq_right (by omega)).trans (sumN_zero b)).trans (sumN_zero M)]
    exact Nat.zero_le _
/-- the triples `a < b < g` of vertices before `i` for which two of the edges between these four vertices cross in the drawing of the `k`-th power of a path -/
theorem triples_le (k i : Nat) : t3 i (fun a b g => (if i ≤ a + k then 1 else 0) + if a + k < i ∧ i ≤ b + k ∧ g ≤ a + k ∧ b % 2 = g % 2 then 1 else 0) ≤ best k i := by
  rw [t3_add]
  refine Nat.add_le_add ?_ ?_
  · have h1 := count3 (i - k) (min i k)
    rw [show i - k + min i k = i by omega] at h1
    rw [← h1]
    exact t3_le fun a b g _ _ _ => by split <;> split <;> omega
  · let F : Nat → Nat → Nat → Nat := fun a b g => if i - k ≤ b ∧ g < a + k + 1 ∧ b % 2 = g % 2 then 1 else 0
    have h1 : t3 i (fun a b g => if a + k < i ∧ i ≤ b + k ∧ g ≤ a + k ∧ b % 2 = g % 2 then 1 else 0) ≤ sumN (i - k) fun a => t2 i (F a) := by
      rw [← t2_sumN]
      refine sumN_le fun g _ => sumN_le fun b _ => ?_
      rcases Nat.lt_or_ge b (i - k) with h | h
      · exact Nat.le_trans (Nat.le_of_eq ((sumN_congr fun a _ => ite_eq_right (by omega)).trans (sumN_zero b))) (Nat.zero_le _)
      · show _ ≤ sumN (i - k) fun a => F a b g
        rw [← sumN_lt (fun a => F a b g) (i - k) b h]
        refine sumN_le fun a _ => ?_
        show (if a + k < i ∧ i ≤ b + k ∧ g ≤ a + k ∧ b % 2 = g % 2 then 1 else 0) ≤ if a < i - k then (if i - k ≤ b ∧ g < a + k + 1 ∧ b % 2 = g % 2 then 1 else 0) else 0
        by_cases c : a + k < i ∧ i ≤ b + k ∧ g ≤ a + k ∧ b % 2 = g % 2
        · rw [ite_eq_left c, ite_eq_left (by omega), ite_eq_left (by omega)]; exact Nat.le_refl _
        · rw [ite_eq_right c]; exact Nat.zero_le _
    refine Nat.le_trans h1 ?_
    rw [← sumN_rev]
    refine sumN_le fun s hs => Nat.le_trans (parity_le (by omega)) (sumN_mono _ (by omega))
/-- a sum over all ordered pairs -/
theorem ordered_pairs (F : Nat → Nat → Nat) : ∀ g, sumN g (fun e => sumN g fun f => F e f) = t2 g (fun a b => F a b + F b a) + sumN g fun a => F a a
  | 0 => rfl
  | g + 1 => by
    have ih := ordered_pairs F g
    show sumN g (fun e => sumN g (F e) + F e g) + (sumN g (F g) + F g g) = t2 g _ + sumN g (fun a => F a g + F g a) + (sumN g (fun a => F a a) + F g g)
    rw [sumN_add, sumN_add]
    change sumN g (fun e => sumN g (F e)) = _ at ih
    omega
/-- the position of the vertex `v`: first the even numbers in increasing order, then the odd numbers in decreasing order -/
def place (n v : Nat) : Nat := if v % 2 = 0 then v else 2 * n + 1 - v
/-- adjacent vertices in the `k`-th power of a path -/
def near (k u v : Nat) : Nat := if u ≠ v ∧ u ≤ v + k ∧ v ≤ u + k then 1 else 0
theorem near_comm (k u v : Nat) : near k u v = near k v u := by
  unfold near
  split <;> split <;> omega
theorem near_le (k u v : Nat) : near k u v ≤ 1 := by
  unfold near
  split <;> omega
/-- the cases in which the edge between `i` and `y` crosses the edge between `u` and `z`, where `i` is larger than the three other vertices -/
theorem place_key {n i u y z : Nat} (hi : i < n) (hu : u < i) (hy : y < i) (hz : z < i)
    (h : (place n i < place n u ∧ place n u < place n y ∧ place n y < place n z) ∨ (place n z < place n i ∧ place n i < place n u ∧ place n u < place n y) ∨
      (place n y < place n z ∧ place n z < place n i ∧ place n i < place n u) ∨ (place n u < place n y ∧ place n y < place n z ∧ place n z < place n i)) :
    (((u < z ∧ y < z) ∧ z % 2 = 0) ∧ ((u < y ∧ y % 2 = z % 2) ∨ (y < u ∧ u % 2 ≠ z % 2))) ∨ (((z < u ∧ y < u) ∧ u % 2 ≠ 0) ∧ ((z < y ∧ y % 2 = u % 2) ∨ (y < z ∧ z % 2 ≠ u % 2))) := by
  have pl : ∀ v, v < n → (v % 2 = 0 ∧ place n v = v) ∨ (v % 2 = 1 ∧ place n v = 2 * n + 1 - v) := fun v _ => by unfold place; split <;> omega
  have a1 := pl i hi
  have a2 := pl u (by omega)
  have a3 := pl y (by omega)
  have a4 := pl z (by omega)
  generalize place n i = p1 at *
  generalize place n u = p2 at *
  generalize place n y = p3 at *
  generalize place n z = p4 at *
  clear pl
  rcases h with h | h | h | h <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> rcases a4 with a4 | a4 <;> first | (exfalso; omega) | omega
theorem path_drawing (n k : Nat) :
    quad n (fun a b c d => if place n a < place n b ∧ place n b < place n c ∧ place n c < place n d then near k a c * near k b d else 0) ≤ sumN n (best k) := by
  refine Nat.le_trans (quad_split_ge n _ fun a b c d h => ?_) (sumN_le fun i hi => ?_)
  · have : place n a < place n b ∧ place n b < place n c ∧ place n c < place n d := Classical.byContradiction fun h' => h (ite_eq_right h')
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h' <;> subst h' <;> omega
  · -- the edge between `f` and `i` and the edge between `e` and `g`, where `g` is larger than `e` and `f`
    let T : Nat → Nat → Nat → Nat := fun e f g => if ((e < f ∧ f % 2 = g % 2) ∨ (f < e ∧ e % 2 ≠ g % 2)) ∧ i ≤ f + k ∧ g ≤ e + k then 1 else 0
    let T1 : Nat → Nat → Nat → Nat := fun e f g => if (e < g ∧ f < g) ∧ g % 2 = 0 then T e f g else 0
    let T2 : Nat → Nat → Nat → Nat := fun e f g => if (e < g ∧ f < g) ∧ g % 2 ≠ 0 then T e f g else 0
    have h1 : (sumN i fun u => sumN i fun y => sumN i fun z => T1 u y z + T2 z y u) ≤ best k i := by
      simp only [sumN_add]
      have e1 : (sumN i fun u => sumN i fun y => sumN i fun z => T2 z y u) = sumN i fun u => sumN i fun y => sumN i fun z => T2 u y z :=
        (sumN_congr fun u _ => sumN_comm _ _ _).trans ((sumN_comm _ _ _).trans (sumN_congr fun z _ => sumN_comm _ _ _))
      rw [e1]
      simp only [← sumN_add]
      rw [sumN_congr fun u _ => sumN_comm _ _ _, sumN_comm]
      refine Nat.le_trans ?_ (triples_le k i)
      refine sumN_le fun g hg => ?_
      have e2 : (sumN i fun e => sumN i fun f => T1 e f g + T2 e f g) = sumN g fun e => sumN g fun f => T e f g := by
        rw [← sumN_lt _ g i (by omega)]
        refine sumN_congr fun e _ => ?_
        by_cases c : e < g
        · rw [ite_eq_left c, ← sumN_lt _ g i (by omega)]
          refine sumN_congr fun f _ => ?_
          show (if (e < g ∧ f < g) ∧ g % 2 = 0 then T e f g else 0) + (if (e < g ∧ f < g) ∧ g % 2 ≠ 0 then T e f g else 0) = _
          split <;> split <;> split <;> omega
        · rw [ite_eq_right c]
          refine (sumN_congr fun f _ => ?_).trans (sumN_zero i)
          show (if (e < g ∧ f < g) ∧ g % 2 = 0 then T e f g else 0) + (if (e < g ∧ f < g) ∧ g % 2 ≠ 0 then T e f g else 0) = _
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [e2, ordered_pairs, sumN_congr (F := fun a => T a a g) (G := fun _ => 0) fun a _ => ite_eq_right (by omega), sumN_zero, Nat.add_zero]
      refine t2_le fun a b hab hb => ?_
      show (if ((a < b ∧ b % 2 = g % 2) ∨ (b < a ∧ a % 2 ≠ g % 2)) ∧ i ≤ b + k ∧ g ≤ a + k then 1 else 0) + (if ((b < a ∧ a % 2 = g % 2) ∨ (a < b ∧ b % 2 ≠ g % 2)) ∧ i ≤ a + k ∧ g ≤ b + k then 1 else 0) ≤
        (if i ≤ a + k then 1 else 0) + if a + k < i ∧ i ≤ b + k ∧ g ≤ a + k ∧ b % 2 = g % 2 then 1 else 0
      split <;> split <;> split <;> split <;> omega
    refine Nat.le_trans (sumN_le fun u hu => sumN_le fun y hy => sumN_le fun z hz => ?_) h1
    show (if place n i < place n u ∧ place n u < place n y ∧ place n y < place n z then near k i y * near k u z else 0) + (if place n z < place n i ∧ place n i < place n u ∧ place n u < place n y then near k z u * near k i y else 0) +
      (if place n y < place n z ∧ place n z < place n i ∧ place n i < place n u then near k y i * near k z u else 0) + (if place n u < place n y ∧ place n y < place n z ∧ place n z < place n i then near k u z * near k y i else 0) ≤
      (if (u < z ∧ y < z) ∧ z % 2 = 0 then T u y z else 0) + if (z < u ∧ y < u) ∧ u % 2 ≠ 0 then T z y u else 0
    rw [near_comm k i y, near_comm k z u]
    by_cases c : near k y i = 1 ∧ near k u z = 1
    · have c1 : y ≠ i ∧ y ≤ i + k ∧ i ≤ y + k := Classical.byContradiction fun h' => by have := c.1; rw [near, ite_eq_right h'] at this; omega
      have c2 : u ≠ z ∧ u ≤ z + k ∧ z ≤ u + k := Classical.byContradiction fun h' => by have := c.2; rw [near, ite_eq_right h'] at this; omega
      rw [c.1, c.2]
      by_cases c3 : (place n i < place n u ∧ place n u < place n y ∧ place n y < place n z) ∨ (place n z < place n i ∧ place n i < place n u ∧ place n u < place n y) ∨
          (place n y < place n z ∧ place n z < place n i ∧ place n i < place n u) ∨ (place n u < place n y ∧ place n y < place n z ∧ place n z < place n i)
      · refine Nat.le_trans (m := 1) (by split <;> split <;> split <;> split <;> omega) ?_
        rcases place_key hi hu hy hz c3 with h | h
        · rw [ite_eq_left h.1]
          refine Nat.le_trans ?_ (Nat.le_add_right _ _)
          show 1 ≤ if _ then 1 else 0
          rw [ite_eq_left (by omega)]; exact Nat.le_refl _
        · rw [ite_eq_left (c := (z < u ∧ y < u) ∧ u % 2 ≠ 0) h.1]
          refine Nat.le_trans ?_ (Nat.le_add_left _ _)
          show 1 ≤ if _ then 1 else 0
          rw [ite_eq_left (by omega)]; exact Nat.le_refl _
      · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
        split <;> split <;> split <;> split <;> omega
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      have c1 : near k y i * near k u z = 0 := by
        rcases bit_cases (near_le k y i) with a | a <;> rcases bit_cases (near_le k u z) with b | b <;> rw [a, b] <;> first | rfl | exact absurd ⟨a, b⟩ c
      rw [Nat.mul_comm (near k u z), c1]; simp
end KPageCrossing.Trees

namespace KPageCrossing
open Intervals Trees in
/-- a lower bound for the number of crossings if the vertices `s 0, …, s (n - 1)` are numbered such that for every `w` the neighbours before `s w` are pairwise adjacent, and there are at least `min w d` of them -/
theorem Trees.numbered_bound {n d : Nat} (D : GraphDrawing n 1) (s : Nat → Fin n) (hs : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i)) (inj : ∀ a b, a < n → b < n → s a = s b → a = b)
    (hc : ∀ u v w, u < v → v < w → w < n → D.page (s u) (s w) ≠ none → D.page (s v) (s w) ≠ none → D.page (s u) (s v) ≠ none)
    (h : ∀ w, w < n → min w d ≤ sumN w fun u => if D.page (s u) (s w) ≠ none then 1 else 0) : sumN n (best d) ≤ D.crossings := by
  let adj : Nat → Nat → Nat := fun i j => if D.page (s i) (s j) ≠ none then 1 else 0
  have h01 : ∀ a b, adj a b ≤ 1 := fun a b => by show (if _ then 1 else 0) ≤ 1; split <;> omega
  have hsy : ∀ a b, adj a b = adj b a := fun a b => by show (if D.page (s a) (s b) ≠ none then 1 else 0) = _; rw [D.page_symm]
  have edge : ∀ a b, adj a b = 1 → D.page (s a) (s b) ≠ none := fun a b h => Classical.byContradiction fun h' => by
    have : adj a b = 0 := ite_eq_right h'
    omega
  have key : ∀ u v w, u < v → v < w → w < n → adj u w = 1 → adj v w = 1 → adj u v = 1 := fun u v w huv hvw hw e1 e2 =>
    ite_eq_left (hc u v w huv hvw hw (edge _ _ e1) (edge _ _ e2))
  have hcl : ∀ u v w, u < w → v < w → w < n → u ≠ v → adj u w = 1 → adj v w = 1 → adj u v = 1 := fun u v w hu hv hw huv e1 e2 => by
    rcases Nat.lt_or_gt_of_ne huv with h | h
    · exact key u v w h hv hw e1 e2
    · rw [hsy]; exact key v u w h hu hw e2 e1
  rw [crossings_quad D s hs]
  exact tree_ordered h01 hsy hcl h (fun i => D.pos (s i)) fun a b ha hb h' => inj a b ha hb (D.pos_inj _ _ h')
/-- a drawing of the `d`-th power of a path -/
def Trees.path (n d : Nat) : GraphDrawing n 1 where
  pos v := Trees.place n v.val
  pos_inj i j h := by
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    unfold Trees.place at h
    split at h <;> split at h <;> omega
  page u v := if u ≠ v ∧ u.val ≤ v.val + d ∧ v.val ≤ u.val + d then some 0 else none
  page_symm u v := by
    by_cases c : u ≠ v ∧ u.val ≤ v.val + d ∧ v.val ≤ u.val + d
    · rw [ite_eq_left c, ite_eq_left ⟨c.1.symm, c.2.2, c.2.1⟩]
    · rw [ite_eq_right c, ite_eq_right fun h => c ⟨h.1.symm, h.2.2, h.2.1⟩]
theorem Trees.path_page (n d : Nat) (u v : Fin n) : (Trees.path n d).page u v ≠ none ↔ u ≠ v ∧ u.val ≤ v.val + d ∧ v.val ≤ u.val + d := by
  show (if u ≠ v ∧ u.val ≤ v.val + d ∧ v.val ≤ u.val + d then some 0 else none) ≠ none ↔ _
  by_cases c : u ≠ v ∧ u.val ≤ v.val + d ∧ v.val ≤ u.val + d
  · rw [ite_eq_left c]; exact ⟨fun _ => c, fun _ => by simp⟩
  · rw [ite_eq_right c]; exact ⟨fun h => absurd rfl h, fun h => absurd h c⟩
open Intervals Trees in
theorem Trees.path_crossings (n d : Nat) : (path n d).crossings ≤ sumN n (best d) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact Nat.zero_le _
  let s : Nat → Fin n := fun i => if h : i < n then ⟨i, h⟩ else ⟨0, h0⟩
  have sv : ∀ i, i < n → (s i).val = i := fun i hi => by simp only [s, dite_true, hi]
  have hs : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i) := fun F => by
    rw [← sumFin_val]
    exact congrArg (sumFin n) (funext fun i => congrArg F (Fin.ext (sv i.val i.isLt).symm))
  rw [crossings_quad _ s hs]
  refine Nat.le_trans (Nat.le_of_eq ?_) (path_drawing n d)
  have hp : ∀ a, a < n → (path n d).pos (s a) = place n a := fun a ha => by show place n (s a).val = _; rw [sv a ha]
  have he : ∀ a b, a < n → b < n → (if (path n d).page (s a) (s b) ≠ none then 1 else 0) = near d a b := fun a b ha hb => by
    have h1 := path_page n d (s a) (s b)
    rw [sv a ha, sv b hb, show s a ≠ s b ↔ a ≠ b from ⟨fun h h' => h (by rw [h']), fun h h' => h (by rw [← sv a ha, ← sv b hb, h'])⟩] at h1
    unfold near
    by_cases c : a ≠ b ∧ a ≤ b + d ∧ b ≤ a + d
    · rw [ite_eq_left c, ite_eq_left (h1.2 c)]
    · rw [ite_eq_right c, ite_eq_right fun h => c (h1.1 h)]
  refine sumN_congr fun a ha => sumN_congr fun b hb => sumN_congr fun c hc => sumN_congr fun e he' => ?_
  dsimp only
  rw [hp a ha, hp b hb, hp c hc, hp e he', he a c ha hc, he b e hb he']
open Intervals Trees in
theorem Trees.le_path_crossings (n d : Nat) : sumN n (best d) ≤ (path n d).crossings := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact Nat.zero_le _
  let s : Nat → Fin n := fun i => if h : i < n then ⟨i, h⟩ else ⟨0, h0⟩
  have sv : ∀ i, i < n → (s i).val = i := fun i hi => by simp only [s, dite_true, hi]
  have hp : ∀ a b, a < n → b < n → ((path n d).page (s a) (s b) ≠ none ↔ a ≠ b ∧ a ≤ b + d ∧ b ≤ a + d) := fun a b ha hb => by
    have h1 := path_page n d (s a) (s b)
    rwa [sv a ha, sv b hb, show s a ≠ s b ↔ a ≠ b from ⟨fun h h' => h (by rw [h']), fun h h' => h (by rw [← sv a ha, ← sv b hb, h'])⟩] at h1
  refine numbered_bound _ s (fun F => ?_) (fun a b ha hb h => by rw [← sv a ha, ← sv b hb, h]) (fun u v w huv hvw hw h1 h2 => ?_) fun w hw => ?_
  · rw [← sumFin_val]
    exact congrArg (sumFin n) (funext fun i => congrArg F (Fin.ext (sv i.val i.isLt).symm))
  · have a1 := (hp u w (by omega) hw).1 h1
    exact (hp u v (by omega) (by omega)).2 ⟨by omega, by omega, by omega⟩
  · -- the vertex `w` has `min w d` neighbours before it
    have h1 := count1 (w - d) (min w d)
    rw [show w - d + min w d = w by omega] at h1
    refine Nat.le_of_eq (h1.symm.trans (sumN_congr fun u hu => ?_))
    have h2 := hp u w (by omega) hw
    by_cases c : w - d ≤ u
    · rw [ite_eq_left c, ite_eq_left (h2.2 ⟨by omega, by omega, by omega⟩)]
    · rw [ite_eq_right c, ite_eq_right fun h => c (by have := h2.1 h; omega)]
end KPageCrossing
