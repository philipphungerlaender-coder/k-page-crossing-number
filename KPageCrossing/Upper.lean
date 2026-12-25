import KPageCrossing.Formula
/-! The drawings of Damiani, D'Antona and Salemi and of de Klerk, Pasechnik and Salazar: the classes of parallel edges `a + b = s (mod n)` are divided into `k` intervals of almost equal size.
The average number of crossings over all rotations is `Z24 k n / 24`. By the lower bound every rotation has this number of crossings. -/
namespace KPageCrossing

/-! ## Counting quadruples `a < b < c < d` with `b + d = a + c + e` -/
theorem diag (F : Nat → Nat → Nat) (n e : Nat) (he : 1 ≤ e) : t2 n (fun u v => if v = u + e then F u v else 0) = sumN (n - e) fun u => F u (u + e) := by
  rw [t2_rows]
  have h : ∀ u, u < n → (sumN (n - 1 - u) fun j => if u + 1 + j = u + e then F u (u + 1 + j) else 0) = if u < n - e then F u (u + e) else 0 := by
    intro u hu
    have h1 := sum_single (fun j => F u (u + 1 + j)) (e - 1) (n - 1 - u)
    rw [show (sumN (n - 1 - u) fun j => if u + 1 + j = u + e then F u (u + 1 + j) else 0) = sumN (n - 1 - u) fun p => if e - 1 = p then F u (u + 1 + p) else 0 from
      sumN_congr fun j _ => by
        by_cases h : e - 1 = j
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)], h1, show u + 1 + (e - 1) = u + e by omega]
    by_cases h : u < n - e
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [sumN_congr h]
  rcases Nat.lt_or_ge n e with h2 | h2
  · rw [show n - e = 0 by omega, sumN_congr (G := fun _ => 0) fun u _ => ite_eq_right (Nat.not_lt_zero u), sumN_zero]; rfl
  · have h3 := sumN_split (fun u => if u < n - e then F u (u + e) else 0) (n - e) e
    rw [show n - e + e = n by omega] at h3
    rw [h3, sumN_congr (G := fun u => F u (u + e)) fun u hu => ite_eq_left hu, sumN_congr (n := e) (G := fun _ => 0) fun u _ => ite_eq_right (by omega), sumN_zero, Nat.add_zero]
theorem count_gt (x : Nat) : ∀ n, sumN n (fun c => if x < c then 1 else 0) = n - 1 - x
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN, count_gt x n]
    split <;> omega
theorem quad3 (n e : Nat) (he : 1 ≤ e) (hn : e ≤ n) : t3 n (fun a b c => if b + n = a + c + e then 1 else 0) = (e - 1) * (n - e) := by
  have h : ∀ c, c < n → t2 c (fun a b => if b + n = a + c + e then 1 else 0) = (if n - e < c then 1 else 0) * (n - e) := by
    intro c hc
    by_cases h : n - e < c
    · have h1 := diag (fun _ _ => 1) c (c + e - n) (by omega)
      rw [sumN_const, Nat.mul_one] at h1
      rw [ite_eq_left h, Nat.one_mul, show n - e = c - (c + e - n) by omega, ← h1]
      refine t2_congr fun a b _ _ => ?_
      by_cases h2 : b = a + (c + e - n)
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · rw [ite_eq_right h, Nat.zero_mul, t2_congr (G := fun _ _ => 0) fun a b hab hb => ite_eq_right (by omega)]
      unfold t2; simp only [sumN_zero]
  unfold t3
  rw [sumN_congr h, sumN_mul_right, count_gt]
  congr 1; omega
theorem quad4 (e : Nat) (he : 1 ≤ e) : ∀ n, 2 * t4 n (fun a b c d => if b + d = a + c + e then 1 else 0) = (e - 1) * (n - e) * (n - e - 1)
  | 0 => by simp [t4, sumN]
  | n + 1 => by
    rw [t4_succ, Nat.mul_add, quad4 e he n]
    rcases Nat.lt_or_ge n e with h | h
    · rw [t3_congr (G := fun _ _ _ => 0) fun a b c hab hbc hc => ite_eq_right (by omega)]
      have h0 : t3 n (fun _ _ _ => 0) = 0 := by unfold t3 t2; simp only [sumN_zero]
      rw [h0, show n - e = 0 by omega, show n + 1 - e - 1 = 0 by omega]; simp
    · rw [quad3 n e he h]
      obtain ⟨x, rfl⟩ : ∃ x, n = e + x := ⟨n - e, by omega⟩
      rw [show e + x - e = x by omega, show e + x + 1 - e = x + 1 by omega, show x + 1 - 1 = x from rfl]
      rcases Nat.eq_zero_or_pos x with h1 | h1
      · subst h1; simp
      · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        rw [show y + 1 - 1 = y from rfl]
        generalize e - 1 = z
        grind

/-! ## Rotations -/
theorem sumN_shift (H : Nat → Nat) (n : Nat) (hn : 0 < n) : ∀ s, sumN n (fun t => H ((s + t) % n)) = sumN n H
  | 0 => sumN_congr fun t ht => by rw [Nat.zero_add, Nat.mod_eq_of_lt ht]
  | s + 1 => by
    rw [← sumN_shift H n hn s]
    have h1 := sumN_first (fun t => H ((s + t) % n)) n
    have h2 : sumN (n + 1) (fun t => H ((s + t) % n)) = sumN n (fun t => H ((s + t) % n)) + H ((s + n) % n) := rfl
    have h3 : (s + n) % n = (s + 0) % n := by rw [Nat.add_mod_right, Nat.add_zero]
    rw [h3] at h2
    have h4 : sumN n (fun t => H ((s + 1 + t) % n)) = sumN n fun i => H ((s + (i + 1)) % n) := sumN_congr fun t _ => by rw [show s + 1 + t = s + (t + 1) by omega]
    omega
section
variable (B : Nat → Nat)
/-- `u` and `v` have the same value -/
def same (u v : Nat) : Nat := if B u = B v then 1 else 0
theorem same_symm (u v : Nat) : same B u v = same B v u := by
  unfold same
  by_cases h : B u = B v
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
theorem mul_ite_add (s : Nat) (P Q : Prop) [Decidable P] [Decidable Q] : s * ((if P then 1 else 0) + if Q then 1 else 0) = (if P then s else 0) + if Q then s else 0 := by
  split <;> split <;> omega
theorem cyclic_pairs (n e : Nat) (h0 : 0 < e) (h1 : e < n) :
    sumN n (fun u => same B u ((u + e) % n)) = t2 n fun u v => same B u v * ((if v = u + e then 1 else 0) + if v = u + (n - e) then 1 else 0) := by
  have e1 : t2 n (fun u v => same B u v * ((if v = u + e then 1 else 0) + if v = u + (n - e) then 1 else 0)) =
      t2 n (fun u v => if v = u + e then same B u v else 0) + t2 n fun u v => if v = u + (n - e) then same B u v else 0 := by
    rw [← t2_add]
    exact t2_congr fun u v _ _ => mul_ite_add _ _ _
  rw [e1, diag _ _ _ h0, diag _ _ _ (by omega), show n - (n - e) = e by omega]
  have h2 := sumN_split (fun u => same B u ((u + e) % n)) (n - e) e
  rw [show n - e + e = n by omega] at h2
  rw [h2]
  congr 1
  · exact sumN_congr fun u hu => by rw [Nat.mod_eq_of_lt (by omega)]
  · refine sumN_congr fun u hu => ?_
    rw [show n - e + u + e = u + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), same_symm, show n - e + u = u + (n - e) by omega]
/-- the rotated drawing -/
def rotd (n t a b : Nat) : Nat := B ((a + b + t) % n)
theorem t4_t2 (n m : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : t4 n (fun a b c d => t2 m fun u v => F u v a b c d) = t2 m fun u v => t4 n (F u v) := by
  show t4 n (fun a b c d => sumN m fun v => sumN v fun u => F u v a b c d) = sumN m fun v => sumN v fun u => t4 n (F u v)
  rw [t4_sumN]
  exact sumN_congr fun v _ => t4_sumN _ _ _
theorem t4_mul (n c : Nat) (F : Nat → Nat → Nat → Nat → Nat) : t4 n (fun a b c' d => c * F a b c' d) = c * t4 n F := by simp only [t4, t3_mul, sumN_mul]
/-- the sum of the numbers of crossings over all rotations -/
theorem rotations (n : Nat) : 2 * sumN n (fun t => T (rotd B n t) n) = n * t2 n fun u v => same B u v * ((v - u - 1) * (n - 1 - (v - u))) := by
  have h1 : sumN n (fun t => T (rotd B n t) n) = t4 n fun a b c d => t2 n fun u v => same B u v * ((if v = u + (b + d - (a + c)) then 1 else 0) + if v = u + (n - (b + d - (a + c))) then 1 else 0) := by
    show sumN n (fun t => t4 n fun a b c d => if rotd B n t a c = rotd B n t b d then 1 else 0) = _
    rw [← t4_sumN]
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    rw [← cyclic_pairs B n _ (by omega) (by omega), ← sumN_shift (fun u => same B u ((u + (b + d - (a + c))) % n)) n (by omega) (a + c)]
    refine sumN_congr fun t _ => ?_
    unfold rotd same
    rw [show (b + d + t) % n = ((a + c + t) % n + (b + d - (a + c))) % n by rw [Nat.mod_add_mod]; congr 1; omega]
  rw [h1, t4_t2, ← t2_mul, ← t2_mul]
  refine t2_congr fun u v huv hv => ?_
  rw [t4_mul, t4_add]
  have a1 : t4 n (fun a b c d => if v = u + (b + d - (a + c)) then 1 else 0) = t4 n fun a b c d => if b + d = a + c + (v - u) then 1 else 0 := by
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    by_cases h : v = u + (b + d - (a + c))
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have a2 : t4 n (fun a b c d => if v = u + (n - (b + d - (a + c))) then 1 else 0) = t4 n fun a b c d => if b + d = a + c + (n - (v - u)) then 1 else 0 := by
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    by_cases h : v = u + (n - (b + d - (a + c)))
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have q1 := quad4 (v - u) (by omega) n
  have q2 := quad4 (n - (v - u)) (by omega) n
  rw [a1, a2]
  generalize t4 n (fun a b c d => if b + d = a + c + (v - u) then 1 else 0) = x at *
  generalize t4 n (fun a b c d => if b + d = a + c + (n - (v - u)) then 1 else 0) = y at *
  obtain ⟨p, hp⟩ : ∃ p, v - u = p + 1 := ⟨v - u - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, n - (v - u) = q + 1 := ⟨n - (v - u) - 1, by omega⟩
  rw [show n - (n - (v - u)) = v - u by omega, hq, hp] at q2
  rw [hp, show n - (p + 1) = q + 1 by omega] at q1
  rw [hp, show n - 1 - (p + 1) = q by omega, show n = p + q + 2 by omega]
  simp only [Nat.add_sub_cancel] at q1 q2 ⊢
  generalize same B u v = s
  have : 2 * (x + y) = (p + q + 2) * (p * q) := by grind
  rw [Nat.mul_left_comm, this]; grind
end

/-! ## The blocks -/
/-- the pairs inside one block of size `r` -/
theorem one_block (n : Nat) : ∀ r, r ≤ n → 12 * t2 r (fun u v => (v - u - 1) * (n - 1 - (v - u))) = strip n r := by
  have h1 : ∀ r, r + 1 ≤ n → 6 * ((sumN r (fun j => j * (n - 2 - j)) : Nat) : Int) = r * (r - 1) * (3 * n - 5 - 2 * r) := by
    intro r hr
    induction r with
    | zero => simp [sumN]
    | succ r ih =>
      have ih := ih (by omega)
      simp only [sumN, Int.natCast_add, Int.natCast_mul]
      rw [show ((n - 2 - r : Nat) : Int) = (n : Int) - 2 - r by omega]
      show 6 * (((sumN r fun j => j * (n - 2 - j) : Nat) : Int) + r * ((n : Int) - 2 - r)) = ((r : Int) + 1) * ((r : Int) + 1 - 1) * (3 * n - 5 - 2 * ((r : Int) + 1))
      generalize ((sumN r fun j => j * (n - 2 - j) : Nat) : Int) = s at *
      grind
  intro r hr
  apply Int.ofNat_inj.1
  induction r with
  | zero => simp [t2, sumN, strip]
  | succ r ih =>
    have ih := ih (by omega)
    have h2 := h1 r hr
    have e : (sumN r fun u => (r - u - 1) * (n - 1 - (r - u))) = sumN r fun j => j * (n - 2 - j) := by
      rw [← sumN_rev fun j => j * (n - 2 - j)]
      exact sumN_congr fun u hu => by congr 1 <;> omega
    rw [t2_succ, e]
    rw [strip_int n r (by omega)] at ih
    rw [strip_int n (r + 1) hr]
    simp only [Int.natCast_mul, Int.natCast_add] at ih ⊢
    show (12 : Int) * _ = ((r : Int) + 1) * ((r : Int) + 1 - 1) * ((r : Int) + 1 - 2) * (2 * n - 3 - ((r : Int) + 1))
    have ih' : (12 : Int) * ((t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) : Nat) : Int) = r * (r - 1) * (r - 2) * (2 * n - 3 - r) := ih
    generalize ((t2 r fun u v => (v - u - 1) * (n - 1 - (v - u)) : Nat) : Int) = x at *
    generalize ((sumN r fun j => j * (n - 2 - j) : Nat) : Int) = y at *
    grind

section
variable (k n : Nat)
/-- first element of block `p` -/
def start (p : Nat) : Nat := p * (n / k) + min p (n % k)
def size (p : Nat) : Nat := if p < n % k then n / k + 1 else n / k
theorem start_succ (p : Nat) : start k n (p + 1) = start k n p + size k n p := by
  unfold start size
  rw [Nat.succ_mul]
  split <;> omega
theorem start_mono {p q : Nat} (h : p ≤ q) : start k n p ≤ start k n q := by
  unfold start
  have := Nat.mul_le_mul_right (n / k) h
  omega
theorem start_last (hk : 0 < k) : start k n k = n := by
  unfold start
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.mod_lt n hk
  omega
/-- number of the block that contains `u` -/
def blk (u : Nat) : Nat := sumN k fun p => if start k n (p + 1) ≤ u then 1 else 0
theorem blk_eq {p u : Nat} (hp : p < k) (h1 : start k n p ≤ u) (h2 : u < start k n (p + 1)) : blk k n u = p := by
  unfold blk
  rw [sumN_congr (G := fun q => if q < p then 1 else 0) fun q _ => ?_, count_lt]
  · omega
  · by_cases h : q < p
    · have := start_mono k n (show q + 1 ≤ p by omega)
      rw [ite_eq_left h, ite_eq_left (by omega)]
    · have := start_mono k n (show p + 1 ≤ q + 1 by omega)
      rw [ite_eq_right h, ite_eq_right (by omega)]
theorem blk_lt {p u : Nat} (h : u < start k n p) : blk k n u < p := by
  have h0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h1 | h1
    · subst h1; simp [start] at h
    · exact h1
  have h1 : blk k n u ≤ sumN k fun q => if q < p - 1 then 1 else 0 := by
    refine sumN_le fun q _ => ?_
    by_cases h2 : q < p - 1
    · rw [ite_eq_left h2]; split <;> omega
    · have := start_mono k n (show p ≤ q + 1 by omega)
      rw [ite_eq_right h2, ite_eq_right (by omega)]; exact Nat.le_refl _
  rw [count_lt] at h1; omega
/-- the pairs in the same block, for the first `p` blocks -/
theorem blocks (w : Nat → Nat) : ∀ p, p ≤ k → t2 (start k n p) (fun u v => same (blk k n) u v * w (v - u)) = sumN p fun q => t2 (size k n q) fun u v => w (v - u)
  | 0, _ => by simp [start, t2, sumN]
  | p + 1, hp => by
    have ih := blocks w p (by omega)
    have h : ∀ m, m ≤ size k n p → t2 (start k n p + m) (fun u v => same (blk k n) u v * w (v - u)) = t2 (start k n p) (fun u v => same (blk k n) u v * w (v - u)) + t2 m fun u v => w (v - u) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hs := start_succ k n p
        have b1 : blk k n (start k n p + m) = p := blk_eq k n (by omega) (by omega) (by omega)
        rw [← Nat.add_assoc, t2_succ, ihm (by omega), t2_succ, sumN_split, sumN_congr (n := start k n p) (G := fun _ => 0) fun u hu => ?_, sumN_zero, Nat.zero_add, Nat.add_assoc]
        · congr 2
          refine sumN_congr fun u hu => ?_
          have b2 : blk k n (start k n p + u) = p := blk_eq k n (by omega) (by omega) (by omega)
          unfold same
          rw [b1, b2, ite_eq_left rfl, Nat.one_mul]
          congr 1; omega
        · have b2 := blk_lt k n hu
          unfold same
          rw [b1, ite_eq_right (by omega), Nat.zero_mul]
    rw [start_succ, h _ (Nat.le_refl _), ih]; rfl
theorem size_sum (F : Nat → Nat) (hk : 0 < k) : sumN k (fun p => F (size k n p)) = n % k * F (n / k + 1) + (k - n % k) * F (n / k) := by
  have hr := Nat.mod_lt n hk
  have h := sumN_split (fun p => F (size k n p)) (n % k) (k - n % k)
  rw [show n % k + (k - n % k) = k by omega] at h
  rw [h, sumN_congr (n := n % k) (G := fun _ => F (n / k + 1)) fun p hp => by unfold size; rw [ite_eq_left hp],
    sumN_congr (n := k - n % k) (G := fun _ => F (n / k)) fun p _ => by unfold size; rw [ite_eq_right (by omega)], sumN_const, sumN_const]
theorem size_le (hk : 0 < k) {p : Nat} (hp : p < k) : size k n p ≤ n := by
  have h1 := start_succ k n p
  have h2 := start_mono k n (show p + 1 ≤ k by omega)
  rw [start_last k n hk] at h2; omega

/-- all rotations together have `n * Z24 k n / 24` crossings -/
theorem rotations_sum (hk : 0 < k) : 24 * sumN n (fun t => T (rotd (blk k n) n t) n) = n * Z24 k n := by
  have h1 := rotations (blk k n) n
  have h2 := blocks k n (fun x => (x - 1) * (n - 1 - x)) k (Nat.le_refl k)
  rw [start_last k n hk] at h2
  have h3 : 12 * (sumN k fun q => t2 (size k n q) fun u v => (v - u - 1) * (n - 1 - (v - u))) = Z24 k n := by
    unfold Z24
    rw [← size_sum k n (strip n) hk, ← sumN_mul]
    exact sumN_congr fun p hp => one_block n _ (size_le k n hk hp)
  rw [← h3, show (24 : Nat) = 12 * 2 from rfl, Nat.mul_assoc, h1]
  have h4 : t2 n (fun u v => same (blk k n) u v * ((v - u - 1) * (n - 1 - (v - u)))) = sumN k fun q => t2 (size k n q) fun u v => (v - u - 1) * (n - 1 - (v - u)) := h2
  rw [h4, Nat.mul_left_comm]
/-- the drawing has the number of crossings of the lower bound -/
theorem upper_ordered (hk : 0 < k) : 24 * T (rotd (blk k n) n 0) n = Z24 k n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [T, t4, sumN, Z24, strip, Nat.zero_div, Nat.zero_mod]
  · have hb : ∀ t a b, rotd (blk k n) n t a b < k := fun t a b => blk_lt k n (by rw [start_last k n hk]; exact Nat.mod_lt _ h0)
    have h1 := rotations_sum k n hk
    have h2 : ∀ t, Z24 k n ≤ 24 * T (rotd (blk k n) n t) n := fun t => lower_ordered hk _ (hb t) n
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h3 := sumN_first (fun t => 24 * T (rotd (blk k (m + 1)) (m + 1) t) (m + 1)) m
    rw [sumN_mul, h1] at h3
    have h4 := sumN_le (n := m) (F := fun _ => Z24 k (m + 1)) (G := fun i => 24 * T (rotd (blk k (m + 1)) (m + 1) (i + 1)) (m + 1)) fun i _ => h2 (i + 1)
    rw [sumN_const] at h4
    rw [Nat.succ_mul] at h3
    have h5 := h2 0
    omega
end
end KPageCrossing
