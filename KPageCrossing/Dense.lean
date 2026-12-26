import KPageCrossing.Many
import KPageCrossing.Graphs
/-! Graphs with few missing edges: a lower bound for `k` pages, and drawings with equality. -/
namespace KPageCrossing

/-! ## Lower bound -/
/-- the missing edges; `col a b = k` means that there is no edge between `a` and `b` -/
def miss (col : Nat → Nat → Nat) (k a b : Nat) : Nat := if col a b < k then 0 else 1
theorem gauss : ∀ m, 2 * sumN m (fun i => i) = m * (m - 1)
  | 0 => rfl
  | m + 1 => by
    simp only [sumN, Nat.mul_add, gauss m, Nat.add_sub_cancel]
    obtain h | h := Nat.eq_zero_or_pos m
    · subst h; rfl
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]; grind

section
variable (col : Nat → Nat → Nat) (k n : Nat)
theorem edges_miss : 2 * (E col k n + t2 n (miss col k)) = n * (n - 1) := by
  have h := edge_count 1 n
  rw [Nat.one_mul] at h
  rw [← h]
  unfold E
  rw [← t2_add]
  congr 1
  refine t2_congr fun a b _ _ => ?_
  unfold miss; split <;> rfl
/-- the sum of the one-page inequalities over the pages of a drawing -/
theorem sum_pages_graph (m : Nat) :
    (sumN k fun p => sumN m fun i => Y (pg col p) n i + 2 * SQ n i) + sumN m (fun i => t2 n fun a b => miss col k a b * lev n i a b) = sumN m (fun i => t2 n (lev n i) + k * (2 * SQ n i)) ∧
    (sumN k fun p => X (pg col p) n + sumN m (SP n)) = TG col k n + k * sumN m (SP n) := by
  constructor
  · rw [sumN_comm, ← sumN_add]
    refine sumN_congr fun i _ => ?_
    rw [sumN_add, sumN_const, Y_pages_graph, Nat.add_right_comm, ← t2_add]
    congr 1
    refine t2_congr fun a b _ _ => ?_
    unfold miss; split <;> omega
  · rw [sumN_add, sumN_const, ← TG_pages]
variable {col k n} {m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (hk : 0 < k) (hs : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1)
include hm hn hk hs
/-- Every missing edge lowers the bound by at most `m (m - 1) / 2`. -/
theorem dense_lower : Z24 k n ≤ 24 * TG col k n + 12 * (t2 n (miss col k) * (m * (m - 1))) := by
  obtain ⟨h2, h3⟩ := sum_pages_graph col k n m
  have h4 := bound_value hm hn hk hs
  have h1 : (sumN k fun p => sumN m fun i => Y (pg col p) n i + 2 * SQ n i) ≤ sumN k fun p => X (pg col p) n + sumN m (SP n) := by
    refine sumN_le fun p _ => ?_
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    exact one_page (pg_le col p) n q (by omega)
  have h5 : sumN m (fun i => t2 n fun a b => miss col k a b * lev n i a b) ≤ t2 n (miss col k) * sumN m fun i => i := by
    rw [← sumN_mul]
    refine sumN_le fun i _ => ?_
    rw [Nat.mul_comm, ← t2_mul]
    refine t2_le fun a b _ _ => ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by unfold lev; omega)
  have h6 : t2 n (miss col k) * (m * (m - 1)) = 2 * (t2 n (miss col k) * sumN m fun i => i) := by rw [← gauss m, Nat.mul_left_comm]
  omega
/-- There is equality if every page satisfies the one-page inequality with equality and all missing edges are long. -/
theorem dense_equal (h1 : ∀ p, p < k → Sharp (pg col p) n m) (h2 : ∀ a b, a < b → b < n → ¬ col a b < k → lev n (m - 1) a b = m - 1) :
    Z24 k n = 24 * TG col k n + 12 * (t2 n (miss col k) * (m * (m - 1))) := by
  obtain ⟨h3, h4⟩ := sum_pages_graph col k n m
  have h5 := bound_value hm hn hk hs
  have h6 : (sumN k fun p => sumN m fun i => Y (pg col p) n i + 2 * SQ n i) = sumN k fun p => X (pg col p) n + sumN m (SP n) := sumN_congr h1
  have h7 : sumN m (fun i => t2 n fun a b => miss col k a b * lev n i a b) = t2 n (miss col k) * sumN m fun i => i := by
    rw [← sumN_mul]
    refine sumN_congr fun i hi => ?_
    rw [Nat.mul_comm, ← t2_mul]
    refine t2_congr fun a b hab hb => ?_
    unfold miss
    split
    · simp
    · rename_i h
      have := h2 a b hab hb h
      rw [Nat.one_mul, Nat.mul_one]
      unfold lev at *; omega
  have h8 : t2 n (miss col k) * (m * (m - 1)) = 2 * (t2 n (miss col k) * sumN m fun i => i) := by rw [← gauss m, Nat.mul_left_comm]
  omega
end

/-! ## Choosing edges -/
theorem pick1 (f : Nat → Nat) (hf : ∀ i, f i ≤ 1) : ∀ n t, t ≤ sumN n f → ∃ g : Nat → Nat, (∀ i, g i ≤ f i) ∧ sumN n g = t
  | 0, t, h => ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp only [sumN] at h ⊢; omega⟩
  | n + 1, t, h => by
    simp only [sumN] at h
    rcases Nat.lt_or_ge (sumN n f) t with h1 | h1
    · refine ⟨f, fun _ => Nat.le_refl _, ?_⟩
      have := hf n
      simp only [sumN]; omega
    · obtain ⟨g, h2, h3⟩ := pick1 f hf n t h1
      refine ⟨fun i => if i < n then g i else 0, fun i => by dsimp only; split; exact h2 i; exact Nat.zero_le _, ?_⟩
      simp only [sumN]
      rw [ite_eq_right (Nat.lt_irrefl n), Nat.add_zero, ← h3]
      exact sumN_congr fun i hi => ite_eq_left hi
/-- every number of edges up to the number of all edges of `F` is possible -/
theorem pick2 (F : Nat → Nat → Nat) (hF : ∀ a b, F a b ≤ 1) : ∀ n t, t ≤ t2 n F → ∃ G : Nat → Nat → Nat, (∀ a b, G a b ≤ F a b) ∧ t2 n G = t
  | 0, t, h => ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, by simp only [t2, sumN] at h ⊢; omega⟩
  | n + 1, t, h => by
    rw [t2_succ] at h
    rcases Nat.lt_or_ge (t2 n F) t with h1 | h1
    · obtain ⟨g, h2, h3⟩ := pick1 (fun a => F a n) (fun a => hF a n) n (t - t2 n F) (by omega)
      refine ⟨fun a b => if b = n then g a else F a b, fun a b => ?_, ?_⟩
      · dsimp only
        split
        · rename_i e; rw [e]; exact h2 a
        · exact Nat.le_refl _
      · rw [t2_succ, sumN_congr (G := g) fun a _ => ite_eq_left rfl, h3, t2_congr (G := F) fun a b _ hb => ite_eq_right (by omega)]
        omega
    · obtain ⟨G, h2, h3⟩ := pick2 F hF n t h1
      refine ⟨fun a b => if b < n then G a b else 0, fun a b => by dsimp only; split; exact h2 a b; exact Nat.zero_le _, ?_⟩
      rw [t2_succ, sumN_congr (G := fun _ => 0) fun a _ => ite_eq_right (Nat.lt_irrefl n), sumN_zero, Nat.add_zero, ← h3]
      exact t2_congr fun a b _ hb => ite_eq_left hb

/-! ## The long edges of a class -/
theorem count_between (p q : Nat) : ∀ n, sumN n (fun b => if p ≤ b ∧ b < q then 1 else 0) = min q n - p
  | 0 => by simp [sumN]
  | n + 1 => by simp only [sumN, count_between p q n]; split <;> omega
theorem le_sum {F : Nat → Nat} {a : Nat} : ∀ {b : Nat}, a < b → F a ≤ sumN b F
  | 0, h => absurd h (Nat.not_lt_zero _)
  | b + 1, h => by
    simp only [sumN]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with h1 | h1
    · rw [h1]; omega
    · have := le_sum (F := F) h1; omega
/-- the edges with at least `m - 1` vertices on both sides -/
def long (n m a b : Nat) : Nat := if lev n (m - 1) a b = m - 1 then 1 else 0
/-- The number of long edges in the class `c + m` is at least `(n - 2 m + 1) / 2` for odd `n`, and at least `(n - 2 m + 2) / 2` or `(n - 2 m) / 2` for even `n`. -/
theorem long_count {n m c : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (h2 : c + m < n) :
    n - 2 * m + 1 ≤ 2 * (t2 n fun a b => band n (c + m) 1 a b * long n m a b) + (if n % 2 = 0 ∧ c % 2 = 1 then 1 else 0) ∧
    (n % 2 = 0 → c % 2 = 0 → n - 2 * m + 2 ≤ 2 * t2 n fun a b => band n (c + m) 1 a b * long n m a b) := by
  generalize hd : c + m = d at *
  have key : ∀ b, b < n → (if (d + m + 1) / 2 ≤ b ∧ b < min d ((d + n - m) / 2) + 1 then 1 else 0) + (if (d + n + m + 1) / 2 ≤ b ∧ b < n then 1 else 0) ≤
      sumN b fun a => band n d 1 a b * long n m a b := by
    intro b hb
    have one : ∀ a, a < b → (a + b = d ∨ a + b = d + n) → m ≤ b - a → b - a + m ≤ n → 1 ≤ sumN b fun a => band n d 1 a b * long n m a b := by
      intro a hab h3 h4 h5
      have e1 : (a + b) % n = d := by
        rcases h3 with h3 | h3
        · rw [h3, Nat.mod_eq_of_lt h2]
        · rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have e2 : band n d 1 a b = 1 := by unfold band; exact ite_eq_left (by omega)
      have e3 : long n m a b = 1 := by unfold long lev out; exact ite_eq_left (by omega)
      have h6 := le_sum (F := fun a => band n d 1 a b * long n m a b) hab
      rw [e2, e3] at h6
      exact h6
    split
    · rename_i h3
      rw [ite_eq_right (by omega)]
      exact one (d - b) (by omega) (by omega) (by omega) (by omega)
    · split
      · exact one (d + n - b) (by omega) (by omega) (by omega) (by omega)
      · exact Nat.zero_le _
  have h3 : _ ≤ t2 n fun a b => band n d 1 a b * long n m a b := sumN_le key
  rw [sumN_add, count_between, count_between] at h3
  split <;> omega
/-- the number of long edges in the classes `m, 2 m + 1, 3 m + 2, …` -/
theorem long_sum {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) : ∀ s, (∀ p, p < s → p * (m + 1) + m < n) →
    s * (n - 2 * m + 1) ≤ (2 * sumN s fun p => t2 n fun a b => band n (p * (m + 1) + m) 1 a b * long n m a b) ∧
    (n % 2 = 0 → m % 2 = 0 → s % 2 = 1 → s * (n - 2 * m + 1) + 1 ≤ 2 * sumN s fun p => t2 n fun a b => band n (p * (m + 1) + m) 1 a b * long n m a b) ∧
    (n % 2 = 0 → m % 2 = 1 → s * (n - 2 * m + 1) + s ≤ 2 * sumN s fun p => t2 n fun a b => band n (p * (m + 1) + m) 1 a b * long n m a b)
  | 0, _ => by simp [sumN]
  | s + 1, h => by
    have ih := long_sum hm hn s fun p hp => h p (by omega)
    obtain ⟨h1, h2⟩ := long_count hm hn (h s (by omega))
    have h3 : (m % 2 = 1 → (s * (m + 1)) % 2 = 0) ∧ (m % 2 = 0 → (s * (m + 1)) % 2 = s % 2) := by
      rw [Nat.mul_mod]
      constructor
      · intro h3; rw [show (m + 1) % 2 = 0 by omega]; rfl
      · intro h3; rw [show (m + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
    simp only [sumN]
    rw [Nat.succ_mul]
    generalize (sumN s fun p => t2 n fun a b => band n (p * (m + 1) + m) 1 a b * long n m a b) = x at *
    generalize (t2 n fun a b => band n (s * (m + 1) + m) 1 a b * long n m a b) = y at *
    generalize s * (m + 1) = z at *
    generalize s * (n - 2 * m + 1) = u at *
    split at h1 <;> omega

/-! ## The drawings -/
section
variable {k n m s : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (e : n = k * m + s) (hs1 : 1 ≤ s) (hs2 : s ≤ k)
include hk e hs1 hs2
/-- the first `s` pages have `m + 1` classes, the others have `m` classes -/
theorem sizes (p : Nat) (hp : p ≤ k) : start k n p = p * m + min p s ∧ (p < k → size k n p = if p < s then m + 1 else m) := by
  rcases Nat.eq_or_lt_of_le hs2 with h | h
  · subst h
    have e' : n = s * (m + 1) := by rw [e, Nat.mul_succ]
    have h1 : n / s = m + 1 := by rw [e', Nat.mul_div_cancel_left _ (by omega)]
    have h2 : n % s = 0 := by rw [e', Nat.mul_mod_right]
    unfold start size
    rw [h1, h2, Nat.mul_succ]
    refine ⟨by omega, fun h3 => ?_⟩
    rw [ite_eq_right (Nat.not_lt_zero p), ite_eq_left h3]
  · have h1 : n / k = m := by rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
    have h2 : n % k = s := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    unfold start size
    rw [h1, h2]
    exact ⟨rfl, fun _ => rfl⟩
include hm
/-- For every `t ≤ s (n - 2 m + 1) / 2`, and for even `n` and odd `m` also for `t ≤ s (n - 2 m + 2) / 2`, we can delete `t` edges from the standard drawing such that every deleted edge has `m (m - 1) / 2` crossings. -/
theorem dense_drawing (hn : 2 * m + 1 ≤ n) (t : Nat) (ht : 2 * t ≤ s * (n - 2 * m + 1) ∨ (n % 2 = 0 ∧ m % 2 = 1 ∧ 2 * t ≤ s * (n - 2 * m + 2))) :
    ∃ col : Nat → Nat → Nat, (∀ a b, col a b ≤ k) ∧ t2 n (miss col k) = t ∧ Z24 k n = 24 * TG col k n + 12 * (t * (m * (m - 1))) := by
  have h0 : 0 < n := by omega
  have hsz := sizes hk e hs1 hs2
  have hsize : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1 := fun p hp => by rw [(hsz p (by omega)).2 hp]; split <;> omega
  have hstart : ∀ p, p < s → start k n p = p * (m + 1) := fun p hp => by rw [(hsz p (by omega)).1, Nat.min_eq_left (by omega), Nat.mul_succ]
  have hend : ∀ p, p < k → start k n p + size k n p ≤ n := fun p hp => by
    have h1 := start_mono k n (show p + 1 ≤ k by omega)
    rw [start_last k n hk, start_succ] at h1; exact h1
  -- the last classes of the pages with `m + 1` classes
  have hlast : ∀ p, p < s → p * (m + 1) + m < n := fun p hp => by
    have h1 := hend p (by omega)
    rw [hstart p hp, (hsz p (by omega)).2 (by omega), ite_eq_left hp] at h1
    omega
  have hblk : ∀ p, p < s → ∀ q, q < k → ∀ u, u = p * (m + 1) + m → (blk k n u = q ↔ p = q) := by
    intro p hp q hq u hu
    have h1 : blk k n u = p := (blk_iff k n (by omega)).2 (by rw [hstart p hp, (hsz p (by omega)).2 (by omega), ite_eq_left hp]; omega)
    rw [h1]
  -- the long edges in these classes
  have hR : ∀ a b, (sumN s fun p => band n (p * (m + 1) + m) 1 a b * long n m a b) ≤ 1 := fun a b => by
    by_cases h1 : ∃ q, q < s ∧ (a + b) % n = q * (m + 1) + m
    · obtain ⟨q, hq, h1⟩ := h1
      have h2 : ∀ p, p < s → band n (p * (m + 1) + m) 1 a b * long n m a b ≤ if q = p then 1 else 0 := by
        intro p hp
        have h3 := hblk p hp q (by omega) _ rfl
        have h4 := hblk q hq q (by omega) _ rfl
        by_cases h5 : q = p
        · rw [ite_eq_left h5]
          have h6 : band n (p * (m + 1) + m) 1 a b ≤ 1 := by unfold band; split <;> omega
          have h7 : long n m a b ≤ 1 := by unfold long; split <;> omega
          exact Nat.mul_le_mul h6 h7
        · rw [ite_eq_right h5]
          have h6 : (a + b) % n ≠ p * (m + 1) + m := fun h7 => by
            rw [← h7, h1] at h3
            exact h5 (h3.1 (h4.2 rfl)).symm
          unfold band
          rw [ite_eq_right (by omega), Nat.zero_mul]
          exact Nat.le_refl _
      refine Nat.le_trans (sumN_le h2) ?_
      rw [sum_single (fun _ => 1) q s]
      split <;> omega
    · rw [sumN_congr (G := fun _ => 0) fun p hp => ?_, sumN_zero]
      · omega
      · have h4 : (a + b) % n ≠ p * (m + 1) + m := fun h5 => h1 ⟨p, hp, h5⟩
        unfold band
        rw [ite_eq_right (by omega), Nat.zero_mul]
  have hcount : t ≤ t2 n fun a b => sumN s fun p => band n (p * (m + 1) + m) 1 a b * long n m a b := by
    obtain ⟨h1, _, h2⟩ := long_sum hm hn s hlast
    rw [t2_sumN]
    rcases ht with ht | ⟨h3, h4, ht⟩
    · omega
    · have h2 := h2 h3 h4
      rw [show n - 2 * m + 2 = n - 2 * m + 1 + 1 by omega, Nat.mul_succ] at ht
      omega
  obtain ⟨S, hS, hSt⟩ := pick2 _ hR n t hcount
  · -- a deleted edge is long and lies in one of these classes
    have hS1 : ∀ a b, S a b ≠ 0 → lev n (m - 1) a b = m - 1 ∧ ∃ p, p < s ∧ (a + b) % n = p * (m + 1) + m := by
      intro a b h
      have h1 := hS a b
      refine Classical.byContradiction fun h2 => h (Nat.le_zero.1 (Nat.le_trans h1 (Nat.le_of_eq ?_)))
      rw [sumN_congr (G := fun _ => 0) fun p hp => ?_, sumN_zero]
      by_cases h3 : lev n (m - 1) a b = m - 1
      · have h4 : (a + b) % n ≠ p * (m + 1) + m := fun h5 => h2 ⟨h3, p, hp, h5⟩
        unfold band
        rw [ite_eq_right (by omega), Nat.zero_mul]
      · unfold long
        rw [ite_eq_right h3, Nat.mul_zero]
    have hSle : ∀ a b, S a b ≤ 1 := fun a b => Nat.le_trans (hS a b) (hR a b)
    let col : Nat → Nat → Nat := fun a b => if S a b = 0 then blk k n ((a + b) % n) else k
    have hb : ∀ a b, blk k n ((a + b) % n) < k := fun a b => blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ h0)
    have hcol : ∀ a b, col a b < k ↔ S a b = 0 := fun a b => by
      have := hb a b
      show (if S a b = 0 then blk k n ((a + b) % n) else k) < k ↔ _
      split <;> omega
    have hmiss : t2 n (miss col k) = t := by
      rw [← hSt]
      refine t2_congr fun a b _ _ => ?_
      have h1 := hcol a b
      have h2 := hSle a b
      unfold miss
      split <;> omega
    refine ⟨col, fun a b => ?_, hmiss, ?_⟩
    · have := hb a b
      show (if S a b = 0 then blk k n ((a + b) % n) else k) ≤ k
      split <;> omega
    · rw [← hmiss]
      refine dense_equal hm hn hk hsize (fun p hp => ?_) fun a b _ _ h => (hS1 a b fun h1 => h ((hcol a b).2 h1)).1
      have hpg : ∀ a b, pg col p a b = if S a b = 0 ∧ start k n p ≤ (a + b) % n ∧ (a + b) % n < start k n p + size k n p then 1 else 0 := by
        intro a b
        have h1 := blk_iff k n (u := (a + b) % n) hp
        show (if (if S a b = 0 then blk k n ((a + b) % n) else k) = p then 1 else 0) = _
        by_cases h2 : S a b = 0
        · rw [ite_eq_left h2]
          by_cases h3 : blk k n ((a + b) % n) = p
          · rw [ite_eq_left h3, ite_eq_left ⟨h2, h1.1 h3⟩]
          · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h1.2 h4.2)]
        · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right fun h4 => h2 h4.1]
      by_cases hps : p < s
      · have h2 := (hsz p (by omega)).2 hp
        rw [ite_eq_left hps] at h2
        have h3 := hstart p hps
        have h4 := hlast p hps
        have e1 : (fun a b => band n (p * (m + 1)) m a b + band n (p * (m + 1) + m) 1 a b) = band n (p * (m + 1)) (m + 1) := by
          funext a b
          unfold band
          split <;> split <;> split <;> omega
        refine Sharp.congr (g := fun a b => band n (p * (m + 1)) m a b + (if S a b = 0 ∧ (a + b) % n = p * (m + 1) + m then 1 else 0)) (fun a b _ _ => ?_)
          (split_sharp (c := band n (p * (m + 1) + m) 1) hm hn (fun a b => ?_) (fun a b => ?_) (fun a b x y => band_one a b x y) (band_sharp hm hn (Or.inl rfl) (by omega))
            (by rw [e1]; exact band_sharp hm hn (Or.inr rfl) (by omega)))
        · rw [hpg, h2, h3]
          have h5 : S a b ≠ 0 → p * (m + 1) ≤ (a + b) % n → (a + b) % n < p * (m + 1) + (m + 1) → (a + b) % n = p * (m + 1) + m := by
            intro h5 h6 h7
            obtain ⟨_, q, hq, h8⟩ := hS1 a b h5
            have h9 := (hblk q hq p hp _ h8).1 ((blk_iff k n hp).2 (by rw [h2, h3]; exact ⟨h6, h7⟩))
            rw [← h9]; exact h8
          unfold band
          by_cases h6 : (a + b) % n = p * (m + 1) + m
          · rw [ite_eq_right (by omega), Nat.zero_add]
            by_cases h7 : S a b = 0
            · rw [ite_eq_left ⟨h7, h6⟩, ite_eq_left (by omega)]
            · rw [ite_eq_right fun h8 => h7 h8.1, ite_eq_right fun h8 => h7 h8.1]
          · rw [ite_eq_right (c := S a b = 0 ∧ (a + b) % n = p * (m + 1) + m) fun h8 => h6 h8.2, Nat.add_zero]
            by_cases h7 : p * (m + 1) ≤ (a + b) % n ∧ (a + b) % n < p * (m + 1) + m
            · rw [ite_eq_left h7, ite_eq_left ⟨Classical.byContradiction fun h8 => h6 (h5 h8 h7.1 (by omega)), by omega⟩]
            · rw [ite_eq_right h7, ite_eq_right (by omega)]
        · unfold band; split <;> split <;> omega
        · unfold band; split <;> split <;> omega
      · have h2 := (hsz p (by omega)).2 hp
        rw [ite_eq_right hps] at h2
        have h3 := hend p hp
        refine Sharp.congr (g := band n (start k n p) (size k n p)) (fun a b _ _ => ?_) (band_sharp hm hn (hsize p hp) h3)
        rw [hpg]
        unfold band
        by_cases h4 : start k n p ≤ (a + b) % n ∧ (a + b) % n < start k n p + size k n p
        · have h5 : S a b = 0 := Classical.byContradiction fun h5 => by
            obtain ⟨_, q, hq, h8⟩ := hS1 a b h5
            have h9 := (hblk q hq p hp _ h8).1 ((blk_iff k n hp).2 h4)
            omega
          rw [ite_eq_left h4, ite_eq_left ⟨h5, h4⟩]
        · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 h5.2]
end

/-! ## Arbitrary positions of the vertices -/
theorem E_congr {col col' : Nat → Nat → Nat} {k n : Nat} (h : ∀ a b, a < b → b < n → col a b = col' a b) : E col k n = E col' k n :=
  t2_congr fun a b hab hb => by simp only [h a b hab hb]
theorem TG_congr {col col' : Nat → Nat → Nat} {k n : Nat} (h : ∀ a b, a < b → b < n → col a b = col' a b) : TG col k n = TG col' k n :=
  t4_congr fun a b c d hab hbc hcd hd => by simp only [h a c (by omega) (by omega), h b d (by omega) hd]
/-- the numbers `m` and `s = n - k m` for `m = ⌊(n - 1) / k⌋` -/
theorem dense_parameters {n k : Nat} (hk : 2 ≤ k) (hn : k < n) :
    1 ≤ (n - 1) / k ∧ 2 * ((n - 1) / k) + 1 ≤ n ∧ n = k * ((n - 1) / k) + (n - k * ((n - 1) / k)) ∧ 1 ≤ n - k * ((n - 1) / k) ∧ n - k * ((n - 1) / k) ≤ k := by
  have h1 := Nat.div_add_mod (n - 1) k
  have h2 := Nat.mod_lt (n - 1) (show 0 < k by omega)
  have h3 : 1 ≤ (n - 1) / k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h4 := Nat.mul_le_mul_right ((n - 1) / k) hk
  omega
/-- Let `m` be the integer part of `(n - 1) / k`, and let `c` be the `k`-page crossing number of `K_n`. A drawing on `k` pages of a graph with `n` vertices in which only `t` edges are missing
has at least `c - t m (m - 1) / 2` crossings. -/
theorem dense_graphs {n k c t m : Nat} (hk : 2 ≤ k) (hc : IsCrossingNumber n k c) (hm : m = (n - 1) / k) (D : GraphDrawing n k) (ht : 2 * (D.edges + t) = n * (n - 1)) :
    2 * c ≤ 2 * D.crossings + t * (m * (m - 1)) := by
  subst hm
  obtain ⟨⟨B, rfl⟩, h0⟩ := hc
  have hB := (isCrossingNumber_iff (by omega) B).1 ⟨⟨B, rfl⟩, h0⟩
  rcases Nat.lt_or_ge k n with hn | hn
  · obtain ⟨h1, h2, h3, h4, h5⟩ := dense_parameters hk hn
    obtain ⟨s, h6, h7⟩ := sorted (by omega) D.pos D.pos_inj
    have h8 := edges_miss (fun a b => code (D.page (s a) (s b))) k n
    have h9 := dense_lower (col := fun a b => code (D.page (s a) (s b))) (k := k) h1 h2 (by omega) fun p hp => by
      rw [(sizes (by omega) h3 h4 h5 p (by omega)).2 hp]; split <;> omega
    rw [ordered_edges D s h6 h7] at ht
    rw [ordered_crossings D s h6 h7]
    rw [show t2 n (miss (fun a b => code (D.page (s a) (s b))) k) = t by omega] at h9
    omega
  · -- there are at most as many vertices as pages
    have h1 : Z24 k n = 0 := by
      unfold Z24 strip
      rcases Nat.eq_or_lt_of_le hn with h2 | h2
      · subst h2; simp [Nat.div_self (show 0 < n by omega)]
      · simp [Nat.div_eq_of_lt h2]
    omega
/-- The bound of `dense_graphs` is sharp for `t ≤ (n - k m) (n - 2 m + 1) / 2`, and for even `n` and odd `m` also for `t ≤ (n - k m) (n - 2 m + 2) / 2`. -/
theorem dense_graphs_sharp {n k c t m : Nat} (hk : 2 ≤ k) (hn : k < n) (hc : IsCrossingNumber n k c) (hm : m = (n - 1) / k)
    (ht : 2 * t ≤ (n - k * m) * (n - 2 * m + 1) ∨ (n % 2 = 0 ∧ m % 2 = 1 ∧ 2 * t ≤ (n - k * m) * (n - 2 * m + 2))) :
    ∃ D : GraphDrawing n k, 2 * (D.edges + t) = n * (n - 1) ∧ 2 * c = 2 * D.crossings + t * (m * (m - 1)) := by
  subst hm
  obtain ⟨⟨B, rfl⟩, h0⟩ := hc
  have hB := (isCrossingNumber_iff (by omega) B).1 ⟨⟨B, rfl⟩, h0⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := dense_parameters hk hn
  obtain ⟨col, h6, h7, h8⟩ := dense_drawing (by omega) h1 h3 h4 h5 h2 t ht
  have hp : 0 < n := by omega
  let D : GraphDrawing n k :=
    { pos := fun i => i.val
      pos_inj := fun _ _ h => Fin.ext h
      page := fun i j => if h : col (min i.val j.val) (max i.val j.val) < k then some ⟨_, h⟩ else none
      page_symm := fun i j => by simp only [Nat.min_comm i.val j.val, Nat.max_comm i.val j.val] }
  have h9 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F ⟨i % n, Nat.mod_lt _ hp⟩ := fun F => by
    unfold sumFin
    rw [sum_list ⟨0, hp⟩, List.length_finRange]
    refine sumN_congr fun i hi => congrArg F (Fin.ext ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
    simp [Nat.mod_eq_of_lt hi]
  have h10 : ∀ i j, i < n → j < n → (D.pos ⟨i % n, Nat.mod_lt _ hp⟩ < D.pos ⟨j % n, Nat.mod_lt _ hp⟩ ↔ i < j) := fun i j hi hj => by
    show i % n < j % n ↔ _
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  have h11 : ∀ a b, a < b → b < n → code (D.page ⟨a % n, Nat.mod_lt _ hp⟩ ⟨b % n, Nat.mod_lt _ hp⟩) = col a b := fun a b hab hb => by
    have e1 : min (a % n) (b % n) = a := by rw [Nat.mod_eq_of_lt (show a < n by omega), Nat.mod_eq_of_lt hb]; omega
    have e2 : max (a % n) (b % n) = b := by rw [Nat.mod_eq_of_lt (show a < n by omega), Nat.mod_eq_of_lt hb]; omega
    have h12 := h6 a b
    show code (if h : col (min (a % n) (b % n)) (max (a % n) (b % n)) < k then some ⟨_, h⟩ else none) = _
    split
    · show col (min (a % n) (b % n)) (max (a % n) (b % n)) = _
      rw [e1, e2]
    · rename_i h13
      rw [e1, e2] at h13
      show k = _
      omega
  have h12 := edges_miss col k n
  refine ⟨D, ?_, ?_⟩
  · rw [ordered_edges D _ h9 h10, E_congr h11]; omega
  · rw [ordered_crossings D _ h9 h10, TG_congr h11]; omega
end KPageCrossing
