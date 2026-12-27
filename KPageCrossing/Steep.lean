import KPageCrossing.AllGraphs
/-! Two pages: every graph has at least `0.08 e³ / n² - 0.5 e² / n` crossings (Section 5.6 of the paper).
For every number `d` of vertices between two vertices we choose a number `dec S H b d`. These numbers decrease, first in steps of length `b + 1` and from `d = S` on in steps of length `1`. A pair of vertices gets a cost from each of
its two vertices. The sum of the costs from one vertex does not depend on the positions of its neighbours (`cost_sum`), and the two costs of a pair together with the product `x y` are not too small (`pair`).
This gives an inequality for one page in which the weight of an edge depends only on the number of vertices between its ends (`one_page`), and by summation a bound for `k` pages (`pages`).
In the paper, `d` is `j - 1`, `S` is `s - 1`, `H` is `h + s - 1` and `b` is `2`. Then `dec S H b d` is `c_j`, `wt S H b d` is `w_j` and `extra S b` is the function `g`. -/
namespace KPageCrossing
namespace Steep

/-! ## Triangular numbers -/
/-- `1 + 2 + … + v` -/
def tri (v : Nat) : Nat := sumN v fun i => i + 1
theorem tri_succ (v : Nat) : tri (v + 1) = tri v + (v + 1) := rfl
theorem tri_two : ∀ v, 2 * tri v = v * (v + 1)
  | 0 => rfl
  | v + 1 => by have := tri_two v; rw [tri_succ]; grind
theorem tri_pred (v : Nat) : tri v = tri (v - 1) + v := by
  cases v with
  | zero => rfl
  | succ v => rfl
theorem tri_mono {u v : Nat} (h : u ≤ v) : tri u ≤ tri v := sumN_mono _ h

/-! ## The costs that belong to one vertex -/
section
variable (c f : Nat → Nat)
/-- The cost of a pair of vertices with `d` vertices between them for one of its two vertices. This vertex has `x` neighbours behind the other one, and `e = 1` if the two vertices are adjacent. -/
def cost (d e x : Nat) : Nat := tri (c d - x) + e * ((sumN d fun i => c i - x) + f x)

/-- The sum of the costs depends only on the number of neighbours. Here `s d = 1` if there is an edge to the vertex with `d` vertices in between. -/
theorem cost_sum (l : Nat) (s : Nat → Nat) (hs : ∀ d, s d ≤ 1) :
    (sumN l fun d => cost c f d (s d) (sumN (l - 1 - d) fun t => s (d + 1 + t))) = (sumN l fun d => tri (c d)) + sumN (sumN l s) f := by
  have key : ∀ m, m ≤ l → (sumN m fun d => cost c f d (s d) (sumN (l - 1 - d) fun t => s (d + 1 + t))) + sumN (sumN (l - m) fun t => s (m + t)) f =
      (sumN m fun d => tri (c d - sumN (l - m) fun t => s (m + t))) + sumN (sumN l s) f := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.sub_zero, show (sumN l fun t => s (0 + t)) = sumN l s from sumN_congr fun t _ => by rw [Nat.zero_add]]
      rfl
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have e1 : (sumN (l - m) fun t => s (m + t)) = s m + sumN (l - 1 - m) fun t => s (m + 1 + t) := by
        rw [show l - m = (l - 1 - m) + 1 by omega, sumN_first]
        exact congrArg _ (sumN_congr fun t _ => by congr 1; omega)
      rw [e1] at ih
      rw [show l - (m + 1) = l - 1 - m by omega]
      simp only [sumN]
      generalize (sumN (l - 1 - m) fun t => s (m + 1 + t)) = x at *
      unfold cost at *
      rcases bit_cases (hs m) with h | h
      · rw [h, Nat.zero_add] at ih
        rw [h, Nat.zero_mul]; omega
      · rw [h, Nat.add_comm 1] at ih
        have e2 : (sumN m fun d => tri (c d - x)) = (sumN m fun d => tri (c d - (x + 1))) + sumN m fun d => c d - x := by
          rw [← sumN_add]
          exact sumN_congr fun d _ => by rw [tri_pred (c d - x), show c d - x - 1 = c d - (x + 1) by omega]
        have e3 : sumN (x + 1) f = sumN x f + f x := rfl
        rw [h, Nat.one_mul]; omega
  have h := key l (Nat.le_refl _)
  rw [Nat.sub_self] at h
  simpa [sumN] using h
end

/-! ## One pair of vertices -/
theorem consecutive (u v : Nat) : 2 * (u * v) + u ≤ u * u + v * v + v := by
  rcases Nat.le_total u v with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, v = u + t := ⟨v - u, by omega⟩
    have : u * u + (u + t) * (u + t) + (u + t) = 2 * (u * (u + t)) + u + (t * t + t) := by grind
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, u = v + t := ⟨u - v, by omega⟩
    have h1 : (v + t) * (v + t) + v * v + v + t = 2 * ((v + t) * v) + (v + t) + t * t := by grind
    have h2 := Nat.le_mul_self t
    omega
/-- the main inequality for two vertices with at least `d` neighbours -/
theorem core {C d : Nat} (hd : d ≤ C) : ∀ {x y : Nat}, d ≤ x → d ≤ y → C * (C + 1) + d * (x + y) ≤ x * y + (tri (C - x) + tri (C - y)) + tri (C + d) := by
  have h1 : ∀ x y, x ≤ C → y ≤ C → C * (C + 1) + d * (x + y) ≤ x * y + (tri (C - x) + tri (C - y)) + tri (C + d) := by
    intro x y hx hy
    obtain ⟨p, hp⟩ : ∃ p, C = x + p := ⟨C - x, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, C = y + q := ⟨C - y, by omega⟩
    have a1 := tri_two (C - x)
    have a2 := tri_two (C - y)
    have a3 := tri_two (C + d)
    rw [show C - x = p by omega] at a1 ⊢
    rw [show C - y = q by omega] at a2 ⊢
    have a4 := consecutive (x + y) (C + d)
    have a5 : 2 * (x * y) + p * (p + 1) + q * (q + 1) + (C + d) * (C + d + 1) + (2 * ((x + y) * (C + d)) + (x + y)) =
        2 * (C * (C + 1)) + 2 * (d * (x + y)) + ((x + y) * (x + y) + (C + d) * (C + d) + (C + d)) := by
      have b1 : (C : Int) = x + p := by omega
      have b2 : (q : Int) = x + p - y := by omega
      have : (2 * (x * y) + p * (p + 1) + q * (q + 1) + (C + d) * (C + d + 1) + (2 * ((x + y) * (C + d)) + (x + y)) : Int) =
        2 * (C * (C + 1)) + 2 * (d * (x + y)) + ((x + y) * (x + y) + (C + d) * (C + d) + (C + d)) := by rw [b2, b1]; grind
      exact_mod_cast this
    omega
  have h2 : ∀ x y, d ≤ y → C ≤ x → C * (C + 1) + d * (C + y) ≤ C * y + (tri (C - C) + tri (C - y)) + tri (C + d) → C * (C + 1) + d * (x + y) ≤ x * y + (tri (C - x) + tri (C - y)) + tri (C + d) := by
    intro x y hy hx h
    obtain ⟨t, rfl⟩ : ∃ t, x = C + t := ⟨x - C, by omega⟩
    rw [show C - (C + t) = C - C by omega]
    have a1 := Nat.mul_le_mul_left t hy
    have a2 : d * (C + t + y) = d * (C + y) + t * d := by grind
    have a3 : (C + t) * y = C * y + t * y := Nat.add_mul _ _ _
    omega
  intro x y hx hy
  rcases Nat.le_total x C with a | a <;> rcases Nat.le_total y C with b | b
  · exact h1 x y a b
  · have := h2 y x hx b (h1 C x (Nat.le_refl _) a)
    rw [Nat.add_comm x, Nat.mul_comm x, Nat.add_comm (tri (C - x))]; exact this
  · exact h2 x y hy a (h1 C y (Nat.le_refl _) b)
  · refine h2 x y hy a ?_
    have := h2 y C hd b (h1 C C (Nat.le_refl _) (Nat.le_refl _))
    rw [Nat.add_comm C y, Nat.mul_comm C y, Nat.add_comm (tri (C - C))]; exact this
/-- two vertices that are not adjacent -/
theorem pair_none (c x y : Nat) : tri c ≤ x * y + (tri (c - x) + tri (c - y)) := by
  have h1 := core (Nat.zero_le c) (Nat.zero_le x) (Nat.zero_le y)
  have h2 := tri_two c
  simp only [Nat.zero_mul, Nat.add_zero] at h1
  omega

/-! ## The numbers `c d` -/
/-- the sequence `c`; the last step of length `b + 1` is the one from `S - 1` to `S` -/
def dec (S H b d : Nat) : Nat := (H - d) + b * (S - d)
/-- the weight of an edge with `d` vertices between its ends -/
def wt (S H b d : Nat) : Nat := min d S * (H + 1 + b * (S + 1)) - tri (min d S) + (tri (H - S) - tri (H - d))
/-- the additional cost -/
def extra (S b x : Nat) : Nat := b * tri (S - x)

section
variable {S H b : Nat}
theorem dec_step {d : Nat} (hS : S ≤ H) (hd : d < S) : dec S H b d = dec S H b (d + 1) + (1 + b) := by
  unfold dec
  rw [show S - d = S - (d + 1) + 1 by omega, show H - d = H - (d + 1) + 1 by omega, Nat.mul_add]; omega
theorem dec_sum (hS : S ≤ H) (x : Nat) : ∀ m, x + m ≤ S → sumN (x + m) (dec S H b) = sumN x (dec S H b) + (m * dec S H b (x + m) + (1 + b) * tri m)
  | 0, _ => by simp [tri, sumN]
  | m + 1, h => by
    have ih := dec_sum hS x m (by omega)
    have h1 := dec_step (b := b) hS (show x + m < S by omega)
    show sumN (x + m) _ + dec S H b (x + m) = _
    rw [ih, h1, tri_succ, show x + (m + 1) = x + m + 1 from rfl]
    generalize dec S H b (x + m + 1) = C
    generalize tri m = T
    grind
theorem low {C x m : Nat} (h : x ≤ C) : m * C + tri m + 2 * tri C + (x + m) * x = tri (C + (x + m)) + tri (C - x) := by
  obtain ⟨p, rfl⟩ : ∃ p, C = x + p := ⟨C - x, by omega⟩
  have a1 := tri_two m
  have a2 := tri_two (x + p)
  have a3 := tri_two (x + p + (x + m))
  have a4 := tri_two p
  rw [show x + p - x = p by omega]
  have a5 : 2 * (m * (x + p)) + m * (m + 1) + 2 * ((x + p) * (x + p + 1)) + 2 * ((x + m) * x) = (x + p + (x + m)) * (x + p + (x + m) + 1) + p * (p + 1) := by grind
  omega
theorem sum_drop (c : Nat → Nat) (x : Nat) : ∀ d, sumN d c ≤ (sumN d fun i => c i - x) + d * x
  | 0 => Nat.zero_le _
  | d + 1 => by
    have ih := sum_drop c x d
    have e : (d + 1) * x = d * x + x := Nat.succ_mul _ _
    simp only [sumN]; omega
theorem edge_near (hS : 2 * S ≤ H) {d : Nat} (hd : d ≤ S) (x y : Nat) :
    2 * sumN d (dec S H b) + 2 * tri (dec S H b d) ≤ x * y + (cost (dec S H b) (extra S b) d 1 x + cost (dec S H b) (extra S b) d 1 y) + tri (dec S H b d + d) := by
  have hC : S ≤ dec S H b d := by unfold dec; omega
  have h1 := sum_drop (dec S H b) x d
  have h2 := sum_drop (dec S H b) y d
  -- one of the two vertices has few neighbours
  have key : ∀ x y, x < d → sumN d (dec S H b) ≤ (sumN d fun i => dec S H b i - x) + d * x →
      2 * sumN d (dec S H b) + 2 * tri (dec S H b d) ≤ x * y + (cost (dec S H b) (extra S b) d 1 x + cost (dec S H b) (extra S b) d 1 y) + tri (dec S H b d + d) := by
    intro x y hx h1
    obtain ⟨m, rfl⟩ : ∃ m, d = x + m := ⟨d - x, by omega⟩
    have h3 := dec_sum (b := b) (show S ≤ H by omega) x m hd
    have h4 := low (m := m) (show x ≤ dec S H b (x + m) by omega)
    have h5 := sum_drop (dec S H b) y x
    have h6 : (sumN x fun i => dec S H b i - y) ≤ sumN (x + m) fun i => dec S H b i - y := sumN_mono (fun i => dec S H b i - y) (by omega)
    have h7 : b * tri m ≤ extra S b x := Nat.mul_le_mul_left b (tri_mono (by omega))
    have h8 : (1 + b) * tri m = tri m + b * tri m := by rw [Nat.add_mul, Nat.one_mul]
    unfold cost
    rw [Nat.one_mul, Nat.one_mul]
    omega
  rcases Nat.lt_or_ge x d with hx | hx
  · exact key x y hx h1
  rcases Nat.lt_or_ge y d with hy | hy
  · have := key y x hy h2
    rw [Nat.mul_comm x y]; omega
  · have h3 := core (show d ≤ dec S H b d by omega) hx hy
    have h4 := tri_two (dec S H b d)
    rw [Nat.mul_add d x y] at h3
    unfold cost
    rw [Nat.one_mul, Nat.one_mul]
    omega
theorem wt_near (hS : 2 * S ≤ H) {d : Nat} (hd : d ≤ S) : wt S H b d + tri (dec S H b d + d) = 2 * sumN d (dec S H b) + tri (dec S H b d) := by
  have h1 := dec_sum (b := b) (show S ≤ H by omega) 0 d (by omega)
  rw [Nat.zero_add] at h1
  have h2 : tri (H - S) - tri (H - d) = 0 := Nat.sub_eq_zero_of_le (tri_mono (by omega))
  unfold wt
  rw [Nat.min_eq_left hd, h2, Nat.add_zero, h1]
  obtain ⟨p, rfl⟩ : ∃ p, S = d + p := ⟨S - d, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, H = d + p + q := ⟨H - (d + p), by omega⟩
  have e1 : dec (d + p) (d + p + q) b d = p + q + b * p := by unfold dec; rw [show d + p + q - d = p + q by omega, show d + p - d = p by omega]
  rw [e1, show sumN 0 (dec (d + p) (d + p + q) b) = 0 from rfl, Nat.zero_add]
  have a1 := tri_two d
  have a2 := tri_two (p + q + b * p)
  have a3 := tri_two (p + q + b * p + d)
  have a4 : tri d ≤ d * (d + p + q + 1 + b * (d + p + 1)) := by
    have : d * (d + 1) ≤ d * (d + p + q + 1 + b * (d + p + 1)) := Nat.mul_le_mul_left _ (by omega)
    omega
  have a5 : (1 + b) * tri d * 2 = (1 + b) * (d * (d + 1)) := by rw [Nat.mul_assoc, Nat.mul_comm (tri d), a1]
  have a6 : 2 * (d * (d + p + q + 1 + b * (d + p + 1))) + (p + q + b * p + d) * (p + q + b * p + d + 1) =
      d * (d + 1) + 4 * (d * (p + q + b * p)) + 2 * ((1 + b) * (d * (d + 1))) + (p + q + b * p) * (p + q + b * p + 1) := by grind
  omega
theorem cost_far (d x : Nat) (hd : S ≤ d) : cost (dec S H b) (extra S b) d 1 x = cost (dec S H b) (extra S b) S 1 x := by
  obtain ⟨t, rfl⟩ : ∃ t, d = S + t := ⟨d - S, by omega⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih (by omega)]
    unfold cost
    have h1 : dec S H b (S + (t + 1)) = H - (S + t) - 1 := by unfold dec; rw [show S - (S + (t + 1)) = 0 by omega, Nat.mul_zero]; omega
    have h2 : dec S H b (S + t) = H - (S + t) := by unfold dec; rw [show S - (S + t) = 0 by omega, Nat.mul_zero]; omega
    have h3 := tri_pred (dec S H b (S + t) - x)
    show tri (dec S H b (S + (t + 1)) - x) + 1 * (((sumN (S + t) fun i => dec S H b i - x) + (dec S H b (S + t) - x)) + extra S b x) = _
    rw [h1, show H - (S + t) - 1 - x = dec S H b (S + t) - x - 1 by rw [h2]; omega, Nat.one_mul, Nat.one_mul]
    omega
theorem wt_far (hS : S ≤ H) {d : Nat} (hd : S ≤ d) : tri (dec S H b d) + wt S H b d = tri (dec S H b S) + wt S H b S := by
  have h1 : dec S H b d = H - d := by unfold dec; rw [show S - d = 0 by omega, Nat.mul_zero]; omega
  have h2 : dec S H b S = H - S := by unfold dec; rw [Nat.sub_self, Nat.mul_zero]; omega
  have h3 : tri (H - d) ≤ tri (H - S) := tri_mono (by omega)
  unfold wt
  rw [h1, h2, Nat.min_eq_right hd, Nat.min_self, Nat.sub_self]
  omega
/-- the inequality for a pair of vertices -/
theorem pair (hS : 2 * S ≤ H) (d x y : Nat) {e : Nat} (he : e ≤ 1) :
    tri (dec S H b d) + e * wt S H b d ≤ x * y + (cost (dec S H b) (extra S b) d e x + cost (dec S H b) (extra S b) d e y) := by
  rcases bit_cases he with h | h
  · subst h
    have := pair_none (dec S H b d) x y
    unfold cost
    omega
  · subst h
    have key : ∀ d, d ≤ S → tri (dec S H b d) + 1 * wt S H b d ≤ x * y + (cost (dec S H b) (extra S b) d 1 x + cost (dec S H b) (extra S b) d 1 y) := by
      intro d hd
      have h1 := edge_near (b := b) hS hd x y
      have h2 := wt_near (b := b) hS hd
      omega
    rcases Nat.le_total d S with hd | hd
    · exact key d hd
    · have h1 := key S (Nat.le_refl _)
      have h2 := wt_far (b := b) (show S ≤ H by omega) hd
      rw [cost_far d x hd, cost_far d y hd]
      omega
end

/-! ## One page -/
theorem sumN_all {F : Nat → Nat} {L : Nat} (h : ∀ j, L ≤ j → F j = 0) (m : Nat) : sumN m F ≤ sumN L F :=
  Nat.le_trans (near_ge m L F h) (near_le m L F |> fun _ => sumN_le fun j _ => by split <;> omega)

section
variable {S H b : Nat} {g : Nat → Nat → Nat} (hS : 2 * S ≤ H) (hg : ∀ a b, g a b ≤ 1) (n : Nat)
include hg in
/-- the costs that belong to the first vertices of the pairs -/
theorem costs_right (c f : Nat → Nat) : (t2 n fun u v => cost c f (v - u - 1) (g u v) (R g n u v)) = (t2 n fun u v => tri (c (v - u - 1))) + sumN n fun u => sumN (rp g n u) f := by
  rw [t2_rows, t2_rows, ← sumN_add]
  refine sumN_congr fun u _ => ?_
  have h := cost_sum c f (n - 1 - u) (fun j => g u (u + 1 + j)) fun _ => hg _ _
  have e1 : rp g n u = sumN (n - 1 - u) fun j => g u (u + 1 + j) := rfl
  have e2 : (sumN (n - 1 - u) fun j => tri (c (u + 1 + j - u - 1))) = sumN (n - 1 - u) fun j => tri (c j) := sumN_congr fun j _ => by rw [show u + 1 + j - u - 1 = j by omega]
  rw [e1, e2, ← h]
  refine sumN_congr fun j _ => ?_
  rw [show u + 1 + j - u - 1 = j by omega]
  congr 1
  unfold R
  rw [show n - 1 - (u + 1 + j) = n - 1 - u - 1 - j by omega]
  exact sumN_congr fun t _ => by congr 1; omega
include hg in
/-- the costs that belong to the second vertices of the pairs -/
theorem costs_left (c f : Nat → Nat) : (t2 n fun u v => cost c f (v - u - 1) (g u v) (U g u v)) = (t2 n fun u v => tri (c (v - u - 1))) + sumN n fun v => sumN (lp g v) f := by
  unfold t2
  rw [← sumN_add]
  refine sumN_congr fun v _ => ?_
  have h := cost_sum c f v (fun j => g (v - 1 - j) v) fun _ => hg _ _
  have e1 : lp g v = sumN v fun j => g (v - 1 - j) v := (sumN_rev (fun r => g r v) v).symm
  have e2 : (sumN v fun u => tri (c (v - u - 1))) = sumN v fun j => tri (c j) := by
    rw [← sumN_rev fun j => tri (c j)]
    exact sumN_congr fun u _ => by rw [show v - u - 1 = v - 1 - u by omega]
  rw [e1, e2, ← h, ← sumN_rev fun u => cost c f (v - u - 1) (g u v) (U g u v)]
  refine sumN_congr fun j hj => ?_
  show cost c f (v - (v - 1 - j) - 1) (g (v - 1 - j) v) (U g (v - 1 - j) v) = _
  rw [show v - (v - 1 - j) - 1 = j by omega]
  congr 1
  unfold U
  rw [← sumN_rev fun r => g r v]
  exact sumN_congr fun t _ => by congr 1; omega
include hS hg in
/-- one page: a lower bound in which the weight of an edge depends only on the number of vertices between its ends -/
theorem one_page : (t2 n fun u v => g u v * wt S H b (v - u - 1)) ≤ X g n + ((sumN H fun d => tri (dec S H b d)) + 2 * sumN S (extra S b)) * n := by
  have h1 := t2_le (n := n) (F := fun u v => tri (dec S H b (v - u - 1)) + g u v * wt S H b (v - u - 1))
    (G := fun u v => U g u v * R g n u v + (cost (dec S H b) (extra S b) (v - u - 1) (g u v) (R g n u v) + cost (dec S H b) (extra S b) (v - u - 1) (g u v) (U g u v))) fun u v _ _ => by
      have := pair (b := b) hS (v - u - 1) (R g n u v) (U g u v) (hg u v)
      rw [Nat.mul_comm (R g n u v)] at this
      exact this
  rw [t2_add, t2_add, t2_add, ← X_middle, costs_right hg, costs_left hg] at h1
  have h2 : (t2 n fun u v => tri (dec S H b (v - u - 1))) ≤ n * sumN H fun d => tri (dec S H b d) := by
    rw [t2_rows, ← sumN_const]
    refine sumN_le fun u _ => ?_
    refine Nat.le_trans (Nat.le_of_eq (sumN_congr fun j _ => ?_)) (sumN_all (F := fun d => tri (dec S H b d)) (L := H) (fun j hj => ?_) (n - 1 - u))
    · rw [show u + 1 + j - u - 1 = j by omega]
    · show tri (dec S H b j) = 0
      rw [show dec S H b j = 0 by unfold dec; rw [show S - j = 0 by omega, Nat.mul_zero]; omega]; rfl
  have h3 : ∀ q : Nat → Nat, (sumN n fun u => sumN (q u) (extra S b)) ≤ n * sumN S (extra S b) := by
    intro q
    rw [← sumN_const]
    refine sumN_le fun u _ => sumN_all (fun j hj => ?_) _
    unfold extra
    rw [show S - j = 0 by omega]; rfl
  have h4 := h3 (rp g n)
  have h5 := h3 (lp g)
  have e : ((sumN H fun d => tri (dec S H b d)) + 2 * sumN S (extra S b)) * n = n * (sumN H fun d => tri (dec S H b d)) + 2 * (n * sumN S (extra S b)) := by
    rw [Nat.add_mul, Nat.mul_comm _ n, Nat.mul_assoc, Nat.mul_comm _ n]
  omega
end

/-! ## Several pages -/
/-- the weight of the long edges -/
theorem wt_le {S H b : Nat} (hS : S ≤ H) (d : Nat) (hH : 2 * S ≤ H) : wt S H b d ≤ wt S H b H := by
  have key : ∀ d, d ≤ S → wt S H b d ≤ wt S H b S := by
    intro d hd
    have h1 : tri (H - S) - tri (H - d) = 0 := Nat.sub_eq_zero_of_le (tri_mono (by omega))
    unfold wt
    rw [Nat.min_eq_left hd, h1, Nat.min_self, Nat.sub_self, Nat.add_zero, Nat.add_zero]
    obtain ⟨p, rfl⟩ : ∃ p, S = d + p := ⟨S - d, by omega⟩
    have a1 := tri_two d
    have a2 := tri_two (d + p)
    have a3 : d * (H + 1 + b * (d + p + 1)) + p * (H + 1 + b * (d + p + 1)) = (d + p) * (H + 1 + b * (d + p + 1)) := (Nat.add_mul _ _ _).symm
    have a4 : p * (2 * d + p + 1) ≤ p * (H + 1 + b * (d + p + 1)) := Nat.mul_le_mul_left _ (by omega)
    have a5 : (d + p) * (d + p + 1) = d * (d + 1) + p * (2 * d + p + 1) := by grind
    omega
  have h1 := wt_far (b := b) hS hS
  have h2 : dec S H b H = 0 := by unfold dec; rw [show S - H = 0 by omega, Nat.mul_zero]; omega
  rw [h2, show tri 0 = 0 from rfl] at h1
  rcases Nat.le_total d S with hd | hd
  · have := key d hd; omega
  · have := wt_far (b := b) hS hd; omega
/-- `k` pages, for every choice of `S`, `H` and `b` -/
theorem pages {S H b : Nat} (hS : 2 * S ≤ H) (col : Nat → Nat → Nat) (k n : Nat) : wt S H b H * E col k n ≤
    TG col k n + ((sumN H fun d => wt S H b H - wt S H b d) + k * ((sumN H fun d => tri (dec S H b d)) + 2 * sumN S (extra S b))) * n := by
  have h1 := sumN_le (n := k) fun p _ => one_page (b := b) hS (pg_le col p) n
  rw [sumN_add, sumN_const, ← TG_pages, ← t2_sumN] at h1
  have h2 : wt S H b H * E col k n ≤ (t2 n fun u v => sumN k fun p => pg col p u v * wt S H b (v - u - 1)) + t2 n fun u v => wt S H b H - wt S H b (v - u - 1) := by
    unfold E
    rw [← t2_mul, ← t2_add]
    refine t2_le fun u v _ _ => ?_
    have h3 : (sumN k fun p => pg col p u v * wt S H b (v - u - 1)) = if col u v < k then wt S H b (v - u - 1) else 0 := by
      refine Eq.trans (sumN_congr fun p _ => ?_) (sum_single (fun _ => wt S H b (v - u - 1)) (col u v) k)
      unfold pg
      by_cases h : col u v = p <;> simp [h]
    rw [h3]
    have := wt_le (b := b) (show S ≤ H by omega) (v - u - 1) hS
    split <;> omega
  have h4 : (t2 n fun u v => wt S H b H - wt S H b (v - u - 1)) ≤ n * sumN H fun d => wt S H b H - wt S H b d := by
    rw [t2_rows, ← sumN_const]
    refine sumN_le fun u _ => ?_
    refine Nat.le_trans (Nat.le_of_eq (sumN_congr fun j _ => ?_)) (sumN_all (F := fun d => wt S H b H - wt S H b d) (L := H) (fun j hj => ?_) (n - 1 - u))
    · rw [show u + 1 + j - u - 1 = j by omega]
    · have a1 := wt_far (b := b) (show S ≤ H by omega) (show S ≤ j by omega)
      have a2 := wt_far (b := b) (show S ≤ H by omega) (show S ≤ H by omega)
      have a3 : ∀ j, H ≤ j → dec S H b j = 0 := fun j hj => by unfold dec; rw [show S - j = 0 by omega, Nat.mul_zero]; omega
      rw [a3 j hj] at a1
      rw [a3 H (Nat.le_refl _)] at a2
      show wt S H b H - wt S H b j = 0
      omega
  rw [Nat.add_mul, Nat.mul_comm _ n, Nat.mul_assoc k]
  omega

/-! ## Two pages -/
/-- `1 + 3 + 6 + …`, times `6` -/
theorem tri_sum : ∀ h, 6 * (sumN h fun t => tri (h - t)) = h * (h + 1) * (h + 2)
  | 0 => rfl
  | h + 1 => by
    have e : (sumN (h + 1) fun t => tri (h + 1 - t)) = tri (h + 1) + sumN h fun t => tri (h - t) := by
      rw [sumN_first]
      exact congrArg _ (sumN_congr fun t _ => by rw [show h + 1 - (t + 1) = h - t by omega])
    have a1 := tri_sum h
    have a2 := tri_two (h + 1)
    rw [e]; grind
theorem tri_steps (h : Nat) : ∀ S, 4 * (sumN S fun i => tri (h + 3 * (i + 1))) = 2 * (S * (h * (h + 1))) + 3 * ((2 * h + 1) * (S * (S + 1))) + 3 * (S * (S + 1) * (2 * S + 1))
  | 0 => by simp [sumN]
  | S + 1 => by
    have a1 := tri_steps h S
    have a2 := tri_two (h + 3 * (S + 1))
    simp only [sumN]; grind
theorem first_weights (A : Nat) : ∀ S, 6 * (sumN S fun d => d * A) = 3 * (A * (S * (S - 1))) ∧ 6 * (sumN S tri) + 6 * tri S = S * (S + 1) * (S + 2)
  | 0 => ⟨by simp [sumN], rfl⟩
  | S + 1 => by
    obtain ⟨a1, a2⟩ := first_weights A S
    have a3 := tri_two (S + 1)
    have a4 := tri_two S
    refine ⟨?_, ?_⟩
    · simp only [sumN, Nat.add_sub_cancel]
      cases S with
      | zero => simp [sumN]
      | succ S => rw [Nat.add_sub_cancel] at a1; grind
    · simp only [sumN]; grind
/-- the two numbers for `H = 3 S + 2` and `b = 2` -/
theorem numbers (S : Nat) : 2 * wt S (3 * S + 2) 2 (3 * S + 2) = 13 * (S * S) + 19 * S + 6 ∧
    2 * ((sumN (3 * S + 2) fun d => wt S (3 * S + 2) 2 (3 * S + 2) - wt S (3 * S + 2) 2 d) + 2 * ((sumN (3 * S + 2) fun d => tri (dec S (3 * S + 2) 2 d)) + 2 * sumN S (extra S 2))) =
      45 * (S * S * S) + 119 * (S * S) + 98 * S + 24 := by
  have hdec : ∀ d, dec S (3 * S + 2) 2 d = (3 * S + 2 - d) + 2 * (S - d) := fun _ => rfl
  have hL : wt S (3 * S + 2) 2 (3 * S + 2) + tri S = S * (5 * S + 5) + tri (2 * S + 2) := by
    have h1 : tri S ≤ S * (5 * S + 5) := by
      have a1 := tri_two S
      have a2 : S * (S + 1) ≤ S * (5 * S + 5) := Nat.mul_le_mul_left _ (by omega)
      omega
    unfold wt
    rw [Nat.min_eq_right (show S ≤ 3 * S + 2 by omega), show 3 * S + 2 - S = 2 * S + 2 by omega, Nat.sub_self, show tri 0 = 0 from rfl, show 3 * S + 2 + 1 + 2 * (S + 1) = 5 * S + 5 by omega]
    omega
  have a1 := tri_two S
  have a2 := tri_two (2 * S + 2)
  have hL2 : 2 * wt S (3 * S + 2) 2 (3 * S + 2) = 13 * (S * S) + 19 * S + 6 := by grind
  refine ⟨hL2, ?_⟩
  -- the pairs with fewer than `S` vertices in between
  have hw : ∀ d, d < S → wt S (3 * S + 2) 2 d + tri d = d * (5 * S + 5) := by
    intro d hd
    have h1 : tri (3 * S + 2 - S) - tri (3 * S + 2 - d) = 0 := Nat.sub_eq_zero_of_le (tri_mono (by omega))
    have h2 : tri d ≤ d * (5 * S + 5) := by
      have b1 := tri_two d
      have b2 : d * (d + 1) ≤ d * (5 * S + 5) := Nat.mul_le_mul_left _ (by omega)
      omega
    unfold wt
    rw [Nat.min_eq_left (by omega), h1, show 3 * S + 2 + 1 + 2 * (S + 1) = 5 * S + 5 by omega]
    omega
  have s1 : (sumN S fun d => wt S (3 * S + 2) 2 (3 * S + 2) - wt S (3 * S + 2) 2 d) + sumN S (fun d => d * (5 * S + 5)) = S * wt S (3 * S + 2) 2 (3 * S + 2) + sumN S tri := by
    rw [← sumN_const S (wt S (3 * S + 2) 2 (3 * S + 2)), ← sumN_add, ← sumN_add]
    refine sumN_congr fun d hd => ?_
    have := wt_le (b := 2) (show S ≤ 3 * S + 2 by omega) d (by omega)
    have := hw d hd
    omega
  have s2 : (sumN S fun d => tri (dec S (3 * S + 2) 2 d)) = sumN S fun i => tri (2 * S + 2 + 3 * (i + 1)) := by
    rw [← sumN_rev fun i => tri (2 * S + 2 + 3 * (i + 1))]
    exact sumN_congr fun d _ => by rw [hdec]; congr 1; omega
  -- the other pairs
  have s3 : (sumN (2 * S + 2) fun t => tri (dec S (3 * S + 2) 2 (S + t))) = sumN (2 * S + 2) fun t => tri (2 * S + 2 - t) :=
    sumN_congr fun t _ => by rw [hdec]; congr 1; omega
  have s4 : (sumN (2 * S + 2) fun t => wt S (3 * S + 2) 2 (3 * S + 2) - wt S (3 * S + 2) 2 (S + t)) = sumN (2 * S + 2) fun t => tri (2 * S + 2 - t) := by
    rw [← s3]
    refine sumN_congr fun t _ => ?_
    have b1 := wt_far (b := 2) (show S ≤ 3 * S + 2 by omega) (show S ≤ S + t by omega)
    have b2 := wt_far (b := 2) (show S ≤ 3 * S + 2 by omega) (show S ≤ 3 * S + 2 by omega)
    rw [show dec S (3 * S + 2) 2 (3 * S + 2) = 0 by rw [hdec]; omega, show tri 0 = 0 from rfl] at b2
    omega
  have s5 : sumN S (extra S 2) = 2 * sumN S fun t => tri (S - t) := by rw [← sumN_mul]; rfl
  have t1 := sumN_split (fun d => wt S (3 * S + 2) 2 (3 * S + 2) - wt S (3 * S + 2) 2 d) S (2 * S + 2)
  have t2 := sumN_split (fun d => tri (dec S (3 * S + 2) 2 d)) S (2 * S + 2)
  rw [show S + (2 * S + 2) = 3 * S + 2 by omega] at t1 t2
  rw [t1, t2, s2, s3, s4, s5]
  have u1 := tri_sum (2 * S + 2)
  have u2 := tri_sum S
  have u3 := tri_steps (2 * S + 2) S
  obtain ⟨u4, u5⟩ := first_weights (5 * S + 5) S
  have u6 : 3 * ((5 * S + 5) * (S * (S - 1))) + 3 * ((5 * S + 5) * S) = 3 * ((5 * S + 5) * (S * S)) := by
    cases S with
    | zero => rfl
    | succ S => rw [Nat.add_sub_cancel]; grind
  generalize wt S (3 * S + 2) 2 (3 * S + 2) = L at *
  generalize (sumN S fun d => L - wt S (3 * S + 2) 2 d) = x1 at *
  generalize (sumN S fun d => d * (5 * S + 5)) = x2 at *
  generalize sumN S tri = x3 at *
  generalize tri S = x4 at *
  generalize (sumN (2 * S + 2) fun t => tri (2 * S + 2 - t)) = x5 at *
  generalize (sumN S fun i => tri (2 * S + 2 + 3 * (i + 1))) = x6 at *
  generalize (sumN S fun t => tri (S - t)) = x7 at *
  have v1 : 2 * (S * L) = 13 * (S * S * S) + 19 * (S * S) + 6 * S := by
    have : S * (2 * L) = S * (13 * (S * S) + 19 * S + 6) := by rw [hL2]
    grind
  have v2 : 3 * ((5 * S + 5) * (S * S)) = 15 * (S * S * S) + 15 * (S * S) := by grind
  have v3 : 3 * ((5 * S + 5) * S) = 15 * (S * S) + 15 * S := by grind
  have v4 : (2 * S + 2) * (2 * S + 2 + 1) * (2 * S + 2 + 2) = 8 * (S * S * S) + 36 * (S * S) + 52 * S + 24 := by grind
  have v5 : S * (S + 1) * (S + 2) = S * S * S + 3 * (S * S) + 2 * S := by grind
  have v6 : 2 * (S * ((2 * S + 2) * (2 * S + 2 + 1))) + 3 * ((2 * (2 * S + 2) + 1) * (S * (S + 1))) + 3 * (S * (S + 1) * (2 * S + 1)) = 26 * (S * S * S) + 56 * (S * S) + 30 * S := by grind
  have v7 : S * (S + 1) = S * S + S := by grind
  omega
/-- two pages, for every `S` -/
theorem two_pages {n : Nat} (D : GraphDrawing n 2) (S : Nat) : (13 * (S * S) + 19 * S + 6) * D.edges ≤ 2 * D.crossings + (45 * (S * S * S) + 119 * (S * S) + 98 * S + 24) * n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : D.edges = 0 := rfl
    rw [this]; simp
  obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
  rw [ordered_edges D s h1 h2, ordered_crossings D s h1 h2]
  generalize (fun a b => code (D.page (s a) (s b))) = col
  have h3 := pages (S := S) (H := 3 * S + 2) (b := 2) (by omega) col 2 n
  obtain ⟨h4, h5⟩ := numbers S
  rw [← h4, ← h5, Nat.mul_assoc, Nat.mul_assoc]
  omega
/-- the cubic inequality between two consecutive values of `S = q + 1` -/
theorem cubic (n q r : Int) (h0 : 0 ≤ n) (h1 : 0 ≤ q) (h2 : 0 ≤ r) (h3 : 0 ≤ 26 * n - r) :
    8 * ((26 * (n * q) + 41 * n + r) * (26 * (n * q) + 41 * n + r) * (26 * (n * q) + 41 * n + r)) + 6250 * (n * n * n * (45 * ((q + 1) * (q + 1) * (q + 1)) + 119 * ((q + 1) * (q + 1)) + 98 * (q + 1) + 24)) ≤
      1250 * (n * n * ((13 * ((q + 1) * (q + 1)) + 19 * (q + 1) + 6) * (26 * (n * q) + 41 * n + r))) + 250 * (n * ((26 * (n * q) + 41 * n + r) * (26 * (n * q) + 41 * n + r))) := by
  have k1 : 0 ≤ n * n := Int.mul_nonneg h0 h0
  have k2 : 0 ≤ q * q := Int.mul_nonneg h1 h1
  have k3 : 0 ≤ q * q * q := Int.mul_nonneg k2 h1
  have p1 := Int.mul_nonneg (Int.mul_nonneg h3 k1) (show 0 ≤ 321 * (q * q * q) + 22533 * (q * q) + 40778 * q + 14441 by omega)
  have p2 := Int.mul_nonneg (Int.mul_nonneg h2 k1) (show 0 ≤ 321 * (q * q * q) + 22871 * (q * q) + 64932 * q + 55573 by omega)
  have p3 := Int.mul_nonneg (Int.mul_nonneg h2 h3) (show 0 ≤ 4 * r + 312 * (n * q) + 471 * n by have := Int.mul_nonneg h0 h1; omega)
  have id : 26 * (1250 * (n * n * ((13 * ((q + 1) * (q + 1)) + 19 * (q + 1) + 6) * (26 * (n * q) + 41 * n + r))) + 250 * (n * ((26 * (n * q) + 41 * n + r) * (26 * (n * q) + 41 * n + r))) -
      (8 * ((26 * (n * q) + 41 * n + r) * (26 * (n * q) + 41 * n + r) * (26 * (n * q) + 41 * n + r)) + 6250 * (n * n * n * (45 * ((q + 1) * (q + 1) * (q + 1)) + 119 * ((q + 1) * (q + 1)) + 98 * (q + 1) + 24)))) =
      2 * ((26 * n - r) * (n * n) * (321 * (q * q * q) + 22533 * (q * q) + 40778 * q + 14441)) + 2 * (r * (n * n) * (321 * (q * q * q) + 22871 * (q * q) + 64932 * q + 55573)) +
      52 * (r * (26 * n - r) * (4 * r + 312 * (n * q) + 471 * n)) := by grind
  omega
end Steep

/-- Every drawing on two pages of a graph with `n` vertices and `e` edges has at least `0.08 e³ / n² - 0.5 e² / n` crossings. -/
theorem two_page_midrange {n : Nat} (D : GraphDrawing n 2) : 8 * (D.edges * D.edges * D.edges) ≤ 100 * (n * n) * D.crossings + 50 * n * (D.edges * D.edges) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : D.edges = 0 := rfl
    rw [this]; simp
  have key := Steep.two_pages D
  generalize D.edges = e at *
  generalize D.crossings = x at *
  have k0 : (0 : Int) ≤ n := Int.natCast_nonneg _
  have k4 : 0 ≤ (n : Int) * n := Int.mul_nonneg k0 k0
  rcases Nat.lt_or_ge (25 * n) (4 * e) with h1 | h1
  · rcases Nat.lt_or_ge (5 * e) (41 * n) with h2 | h2
    · -- `S = 0`
      have h3 := key 0
      have k1 : (0 : Int) ≤ 4 * e - 25 * n := by omega
      have k2 : (0 : Int) ≤ 41 * n - 5 * e := by omega
      have k3 : (0 : Int) ≤ 2 * x + 24 * n - 6 * e := by omega
      have p1 := Int.mul_nonneg k3 k4
      have p2 := Int.mul_nonneg k2 k4
      have p3 := Int.mul_nonneg k1 k4
      have p4 := Int.mul_nonneg (Int.mul_nonneg k1 k2) (show (0 : Int) ≤ 130 * e + 1066 * n by omega)
      have id : 325 * (100 * (n * n) * x + 50 * n * (e * e) - 8 * (e * e * e) : Int) = 16250 * ((2 * x + 24 * n - 6 * e) * (n * n)) + 22500 * ((41 * n - 5 * e) * (n * n)) +
          8794 * ((4 * e - 25 * n) * (n * n)) + (4 * e - 25 * n) * (41 * n - 5 * e) * (130 * e + 1066 * n) := by grind
      have goal : (8 * (e * e * e) : Int) ≤ 100 * (n * n) * x + 50 * n * (e * e) := by omega
      exact_mod_cast goal
    · -- `S = q + 1` with `26 n (S + 1) ≤ 5 e + 11 n < 26 n (S + 2)`
      obtain ⟨q, r, hr, hq⟩ : ∃ q r, r < 26 * n ∧ 5 * e = 26 * (n * q) + 41 * n + r := by
        refine ⟨(5 * e - 41 * n) / (26 * n), (5 * e - 41 * n) % (26 * n), Nat.mod_lt _ (by omega), ?_⟩
        have := Nat.div_add_mod (5 * e - 41 * n) (26 * n)
        rw [Nat.mul_assoc] at this
        omega
      have h3 : ((13 * ((q + 1) * (q + 1)) + 19 * (q + 1) + 6) * e : Int) ≤ 2 * x + (45 * ((q + 1) * (q + 1) * (q + 1)) + 119 * ((q + 1) * (q + 1)) + 98 * (q + 1) + 24) * n := by exact_mod_cast key (q + 1)
      have k5 : (5 * e : Int) = 26 * (n * q) + 41 * n + r := by exact_mod_cast hq
      have h4 := Steep.cubic n q r k0 (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega)
      rw [← k5] at h4
      generalize (13 * (((q : Int) + 1) * (q + 1)) + 19 * (q + 1) + 6) = L at *
      generalize (45 * (((q : Int) + 1) * (q + 1) * (q + 1)) + 119 * ((q + 1) * (q + 1)) + 98 * (q + 1) + 24) = N at *
      have p1 := Int.mul_nonneg (show 0 ≤ 2 * (x : Int) + N * n - L * e by omega) k4
      have e1 : 8 * (5 * e * (5 * e) * (5 * e) : Int) = 125 * (8 * (e * e * e)) := by grind
      have e2 : 1250 * ((n : Int) * n * (L * (5 * e))) = 6250 * (L * e * (n * n)) := by grind
      have e3 : 250 * ((n : Int) * (5 * e * (5 * e))) = 125 * (50 * n * (e * e)) := by grind
      have e4 : (2 * (x : Int) + N * n - L * e) * (n * n) = 2 * (n * n * x) + n * n * n * N - L * e * (n * n) := by grind
      have goal : (8 * (e * e * e) : Int) ≤ 100 * (n * n * x) + 50 * n * (e * e) := by omega
      rw [Nat.mul_assoc 100]
      exact_mod_cast goal
  · have h2 := Nat.mul_le_mul_right (e * e) h1
    have e1 : 4 * e * (e * e) = 4 * (e * e * e) := by grind
    have e2 : 50 * n * (e * e) = 2 * (25 * n * (e * e)) := by grind
    omega
end KPageCrossing
