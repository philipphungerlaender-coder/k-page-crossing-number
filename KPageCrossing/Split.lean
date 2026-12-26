import KPageCrossing.Optimal
/-! If `k` does not divide `n`, then there are many drawings of `K_n` on `k` pages with `Z_k(n)` crossings: the edges of one class can be divided arbitrarily between two pages. -/
namespace KPageCrossing

/-- equality in the one-page inequality for `m` -/
def Sharp (g : Nat → Nat → Nat) (n m : Nat) : Prop := sumN m (fun i => Y g n i + 2 * SQ n i) = X g n + sumN m (SP n)
theorem Sharp.congr {g g' : Nat → Nat → Nat} {n m : Nat} (h : ∀ a b, a < b → b < n → g a b = g' a b) (hs : Sharp g n m) : Sharp g' n m := by
  unfold Sharp at *
  have e1 : ∀ i, Y g' n i = Y g n i := fun i => t2_congr fun a b hab hb => by rw [h a b hab hb]
  have e2 : X g' n = X g n := t4_congr fun a b c d hab hbc hcd hd => by rw [h a c (by omega) (by omega), h b d (by omega) hd]
  rw [e2, ← hs]
  exact sumN_congr fun i _ => by rw [e1]
/-- crossings between the edges of `g` and the edges of `s` -/
def between (g s : Nat → Nat → Nat) (n : Nat) : Nat := t4 n fun a b c d => g a c * s b d + s a c * g b d
theorem X_add (g s : Nat → Nat → Nat) (n : Nat) : X (fun a b => g a b + s a b) n = X g n + between g s n + X s n := by
  unfold X between
  rw [← t4_add, ← t4_add]
  exact t4_congr fun a b c d _ _ _ _ => by grind
theorem Y_add (g s : Nat → Nat → Nat) (n i : Nat) : Y (fun a b => g a b + s a b) n i = Y g n i + Y s n i := by
  unfold Y
  rw [← t2_add]
  exact t2_congr fun a b _ _ => Nat.add_mul _ _ _

/-- Let the edges of `c` be pairwise non-crossing. If `g` and `g + c` satisfy the one-page inequality with equality, then so does `g` with an arbitrary part of the edges of `c`. -/
theorem split_sharp {g c s : Nat → Nat → Nat} {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) (h1 : ∀ a b, g a b + c a b ≤ 1) (h2 : ∀ a b, s a b ≤ c a b)
    (hc : ∀ a b x y, a < b → b < x → x < y → y < n → c a x * c b y = 0) (hg : Sharp g n m) (hgc : Sharp (fun a b => g a b + c a b) n m) : Sharp (fun a b => g a b + s a b) n m := by
  -- the inequality for every part of `c`
  have part : ∀ s : Nat → Nat → Nat, (∀ a b, s a b ≤ c a b) → X s n = 0 ∧ sumN m (Y s n) ≤ between g s n := by
    intro s hs
    have e1 : X s n = 0 := by
      unfold X
      rw [t4_congr (G := fun _ _ _ _ => 0) fun a b x y h3 h4 h5 h6 => ?_]
      · unfold t4 t3 t2; simp only [sumN_zero]
      · have a1 := Nat.mul_le_mul (hs a x) (hs b y)
        rw [hc a b x y h3 h4 h5 h6] at a1
        exact Nat.le_zero.1 a1
    refine ⟨e1, ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h3 := one_page (g := fun a b => g a b + s a b) (fun a b => by have := h1 a b; have := hs a b; show g a b + s a b ≤ 1; omega) n q (by omega)
    rw [X_add, e1] at h3
    simp only [Y_add] at h3
    unfold Sharp at hg
    rw [sumN_add] at h3 hg
    rw [sumN_add] at h3
    have e2 : (sumN (q + 1) fun i => Y s n i) = sumN (q + 1) (Y s n) := rfl
    omega
  have hs' : ∀ a b, c a b - s a b ≤ c a b := fun a b => Nat.sub_le _ _
  obtain ⟨a1, a2⟩ := part s h2
  obtain ⟨b1, b2⟩ := part (fun a b => c a b - s a b) hs'
  obtain ⟨c1, _⟩ := part c fun a b => Nat.le_refl _
  have e1 : between g c n = between g s n + between g (fun a b => c a b - s a b) n := by
    unfold between
    rw [← t4_add]
    refine t4_congr fun a b x y _ _ _ _ => ?_
    have := h2 a x
    have := h2 b y
    show g a x * c b y + c a x * g b y = (g a x * s b y + s a x * g b y) + (g a x * (c b y - s b y) + (c a x - s a x) * g b y)
    have e3 : c b y = s b y + (c b y - s b y) := by omega
    have e4 : c a x = s a x + (c a x - s a x) := by omega
    generalize c b y - s b y = u at *
    generalize c a x - s a x = v at *
    rw [e3, e4]; grind
  have e2 : sumN m (Y c n) = sumN m (Y s n) + sumN m (Y (fun a b => c a b - s a b) n) := by
    rw [← sumN_add]
    refine sumN_congr fun i _ => ?_
    unfold Y
    rw [← t2_add]
    refine t2_congr fun a b _ _ => ?_
    have := h2 a b
    show c a b * lev n i a b = s a b * lev n i a b + (c a b - s a b) * lev n i a b
    rw [← Nat.add_mul]
    congr 1; omega
  unfold Sharp at hg hgc ⊢
  rw [X_add, c1] at hgc
  rw [X_add, a1]
  simp only [Y_add] at hgc ⊢
  rw [sumN_add] at hg hgc ⊢
  rw [sumN_add] at hgc ⊢
  have e3 : (sumN m fun i => Y s n i) = sumN m (Y s n) := rfl
  have e4 : (sumN m fun i => Y c n i) = sumN m (Y c n) := rfl
  have e5 : (sumN m fun i => Y g n i) = sumN m (Y g n) := rfl
  omega

/-! ## Bands of classes -/
/-- the classes `p, …, p + r - 1` -/
def band (n p r a b : Nat) : Nat := if p ≤ (a + b) % n ∧ (a + b) % n < p + r then 1 else 0
theorem band_cls {n p r : Nat} (h0 : 0 < n) (h : p + r ≤ n) : band n p r = cls n r (n - p) := by
  funext a b
  have h4 := Nat.mod_lt (a + b) h0
  have e : (a + b + (n - p)) % n = ((a + b) % n + (n - p)) % n := by rw [Nat.mod_add_mod]
  unfold band cls
  rw [e]
  generalize (a + b) % n = x at *
  have h5 : (x + (n - p)) % n < r ↔ p ≤ x ∧ x < p + r := by
    rcases Nat.lt_or_ge x p with h6 | h6
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show x + (n - p) = x - p + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  by_cases h6 : p ≤ x ∧ x < p + r
  · rw [ite_eq_left h6, ite_eq_left (h5.2 h6)]
  · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 (h5.1 h7)]
theorem band_sharp {n m p r : Nat} (h1 : 1 ≤ m) (h2 : 2 * m + 1 ≤ n) (hr : r = m ∨ r = m + 1) (h : p + r ≤ n) : Sharp (band n p r) n m := by
  rw [band_cls (by omega) h]; exact cls_sharp h1 h2 hr _
/-- edges of the same class do not cross -/
theorem band_one {n p : Nat} (a b x y : Nat) (h1 : a < b) (h2 : b < x) (h3 : x < y) (h4 : y < n) : band n p 1 a x * band n p 1 b y = 0 := by
  have h5 := add_mod_ne (n := n) (x := a + x) (e := b + y - (a + x)) (by omega) (by omega)
  rw [show a + x + (b + y - (a + x)) = b + y by omega] at h5
  unfold band
  by_cases h6 : p ≤ (a + x) % n ∧ (a + x) % n < p + 1
  · by_cases h7 : p ≤ (b + y) % n ∧ (b + y) % n < p + 1
    · omega
    · rw [ite_eq_right h7, Nat.mul_zero]
  · rw [ite_eq_right h6, Nat.zero_mul]

/-- In the standard drawing, the last class of the last page with `⌊n / k⌋ + 1` classes can be divided arbitrarily between this page and the next one. -/
theorem split_ordered {n k : Nat} (hk : 1 ≤ k) (hn : k < n) (hd : ¬ k ∣ n) (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k)
    (h1 : ∀ a b, a < b → b < n → (a + b) % n ≠ n % k * (n / k + 1) - 1 → col a b = blk k n ((a + b) % n))
    (h2 : ∀ a b, a < b → b < n → (a + b) % n = n % k * (n / k + 1) - 1 → col a b = n % k - 1 ∨ col a b = n % k) : 24 * T col n = Z24 k n := by
  have hs0 : n % k ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  have hs1 := Nat.mod_lt n (show 0 < k by omega)
  have hk2 : 2 ≤ k := by omega
  have hdm := Nat.div_add_mod n k
  have hm : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hmn : 2 * (n / k) + 1 ≤ n := by
    have := Nat.mul_le_mul_right (n / k) hk2
    omega
  have hsize : ∀ p, size k n p = n / k ∨ size k n p = n / k + 1 := fun p => by unfold size; split <;> omega
  have hstart : ∀ p, p ≤ n % k → start k n p = p * (n / k + 1) := fun p hp => by unfold start; rw [Nat.min_eq_left hp, Nat.mul_succ]
  have hst1 := hstart (n % k) (Nat.le_refl _)
  have hst2 := hstart (n % k - 1) (by omega)
  have hst3 := start_succ k n (n % k - 1)
  have hst4 := start_succ k n (n % k)
  have hst5 := start_mono k n (show n % k + 1 ≤ k by omega)
  rw [start_last k n (by omega)] at hst5
  have hz1 : size k n (n % k - 1) = n / k + 1 := by unfold size; exact ite_eq_left (by omega)
  have hz2 : size k n (n % k) = n / k := by unfold size; exact ite_eq_right (by omega)
  rw [show n % k - 1 + 1 = n % k by omega] at hst3
  refine (optimal_iff hm hmn (by omega) (fun p _ => hsize p) col hcol).2 fun p hp => ?_
  show Sharp (pg col p) n (n / k)
  -- the page of a class
  have hblk : ∀ a b, blk k n ((a + b) % n) = p ↔ start k n p ≤ (a + b) % n ∧ (a + b) % n < start k n p + size k n p := fun a b => blk_iff k n hp
  rcases (by omega : p = n % k - 1 ∨ p = n % k ∨ (p ≠ n % k - 1 ∧ p ≠ n % k)) with h3 | h3 | h3
  · -- the page with one class more
    subst h3
    rw [hz1] at hblk
    have e1 : (fun a b => band n (start k n (n % k - 1)) (n / k) a b + band n (start k n (n % k) - 1) 1 a b) = band n (start k n (n % k - 1)) (n / k + 1) := by
      funext a b
      unfold band
      split <;> split <;> split <;> omega
    refine Sharp.congr (g := fun a b => band n (start k n (n % k - 1)) (n / k) a b + (if (a + b) % n = start k n (n % k) - 1 ∧ col a b = n % k - 1 then 1 else 0)) (fun a b hab hb => ?_)
      (split_sharp (c := band n (start k n (n % k) - 1) 1) hm hmn (fun a b => ?_) (fun a b => ?_) (fun a b x y => band_one a b x y) (band_sharp hm hmn (Or.inl rfl) (by omega))
        (by rw [e1]; exact band_sharp hm hmn (Or.inr rfl) (by omega)))
    · have a1 := h1 a b hab hb
      have a2 := h2 a b hab hb
      have a3 := hblk a b
      rw [← hst1] at a1 a2
      unfold band pg
      by_cases h4 : (a + b) % n = start k n (n % k) - 1
      · rw [ite_eq_right (by omega), Nat.zero_add]
        by_cases h5 : col a b = n % k - 1
        · rw [ite_eq_left ⟨h4, h5⟩, ite_eq_left h5]
        · rw [ite_eq_right fun h => h5 h.2, ite_eq_right h5]
      · rw [ite_eq_right (c := (a + b) % n = start k n (n % k) - 1 ∧ col a b = n % k - 1) fun h => h4 h.1, Nat.add_zero, a1 h4]
        by_cases h5 : blk k n ((a + b) % n) = n % k - 1
        · rw [ite_eq_left h5, ite_eq_left (by omega)]
        · rw [ite_eq_right h5, ite_eq_right (by omega)]
    · unfold band; split <;> split <;> omega
    · unfold band; split <;> split <;> omega
  · -- the next page
    subst h3
    rw [hz2] at hblk
    have e1 : (fun a b => band n (start k n (n % k)) (n / k) a b + band n (start k n (n % k) - 1) 1 a b) = band n (start k n (n % k) - 1) (n / k + 1) := by
      funext a b
      unfold band
      split <;> split <;> split <;> omega
    refine Sharp.congr (g := fun a b => band n (start k n (n % k)) (n / k) a b + (if (a + b) % n = start k n (n % k) - 1 ∧ col a b = n % k then 1 else 0)) (fun a b hab hb => ?_)
      (split_sharp (c := band n (start k n (n % k) - 1) 1) hm hmn (fun a b => ?_) (fun a b => ?_) (fun a b x y => band_one a b x y) (band_sharp hm hmn (Or.inl rfl) (by omega))
        (by rw [e1]; exact band_sharp hm hmn (Or.inr rfl) (by omega)))
    · have a1 := h1 a b hab hb
      have a2 := h2 a b hab hb
      have a3 := hblk a b
      rw [← hst1] at a1 a2
      unfold band pg
      by_cases h4 : (a + b) % n = start k n (n % k) - 1
      · rw [ite_eq_right (by omega), Nat.zero_add]
        by_cases h5 : col a b = n % k
        · rw [ite_eq_left ⟨h4, h5⟩, ite_eq_left h5]
        · rw [ite_eq_right fun h => h5 h.2, ite_eq_right h5]
      · rw [ite_eq_right (c := (a + b) % n = start k n (n % k) - 1 ∧ col a b = n % k) fun h => h4 h.1, Nat.add_zero, a1 h4]
        by_cases h5 : blk k n ((a + b) % n) = n % k
        · rw [ite_eq_left h5, ite_eq_left (by omega)]
        · rw [ite_eq_right h5, ite_eq_right (by omega)]
    · unfold band; split <;> split <;> omega
    · unfold band; split <;> split <;> omega
  · -- all other pages are the same as in the standard drawing
    have h4 := start_succ k n p
    have h5 := start_mono k n (show p + 1 ≤ k by omega)
    rw [start_last k n (by omega)] at h5
    refine Sharp.congr (g := band n (start k n p) (size k n p)) (fun a b hab hb => ?_) (band_sharp hm hmn (hsize p) (by omega))
    have a1 := h1 a b hab hb
    have a2 := h2 a b hab hb
    have a3 := hblk a b
    have a4 := blk_iff k n (p := n % k - 1) (u := (a + b) % n) (by omega)
    rw [← hst1] at a1 a2
    unfold band pg
    by_cases h6 : (a + b) % n = start k n (n % k) - 1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [a1 h6]
      by_cases h7 : blk k n ((a + b) % n) = p
      · rw [ite_eq_left h7, ite_eq_left (by omega)]
      · rw [ite_eq_right h7, ite_eq_right (by omega)]
end KPageCrossing
