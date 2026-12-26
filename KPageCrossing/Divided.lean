import KPageCrossing.Many
/-! Drawings of `K_n` in which every page consists of consecutive classes of parallel edges, except that the first and the last class of a page may be divided between this page and the neighbouring pages.
Such a drawing has the least possible number of crossings if and only if a simple condition on the divided classes holds for every page. -/
namespace KPageCrossing

/-! ## Sums that are zero -/
theorem sumN_eq_zero {F : Nat → Nat} : ∀ {n : Nat}, sumN n F = 0 ↔ ∀ i, i < n → F i = 0
  | 0 => ⟨fun _ i h => absurd h (Nat.not_lt_zero i), fun _ => rfl⟩
  | n + 1 => by
    simp only [sumN]
    constructor
    · intro h i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h1 | h1
      · rw [h1]; omega
      · exact sumN_eq_zero.1 (show sumN n F = 0 by omega) i h1
    · intro h
      rw [sumN_eq_zero.2 fun i hi => h i (by omega), h n (by omega)]
theorem t4_eq_zero {F : Nat → Nat → Nat → Nat → Nat} {n : Nat} : t4 n F = 0 ↔ ∀ a b c d, a < b → b < c → c < d → d < n → F a b c d = 0 := by
  unfold t4 t3 t2
  constructor
  · intro h a b c d h1 h2 h3 h4
    exact sumN_eq_zero.1 (sumN_eq_zero.1 (sumN_eq_zero.1 (sumN_eq_zero.1 h d h4) c h3) b h2) a h1
  · intro h
    exact sumN_eq_zero.2 fun d hd => sumN_eq_zero.2 fun c hc => sumN_eq_zero.2 fun b hb => sumN_eq_zero.2 fun a ha => h a b c d ha hb hc hd

/-! ## Two divided classes -/
theorem between_add_left (g g' s : Nat → Nat → Nat) (n : Nat) : between (fun a b => g a b + g' a b) s n = between g s n + between g' s n := by
  unfold between
  rw [← t4_add]
  exact t4_congr fun a b c d _ _ _ _ => by grind
theorem between_add_right (g s s' : Nat → Nat → Nat) (n : Nat) : between g (fun a b => s a b + s' a b) n = between g s n + between g s' n := by
  unfold between
  rw [← t4_add]
  exact t4_congr fun a b c d _ _ _ _ => by grind
theorem X_zero {c s : Nat → Nat → Nat} {n : Nat} (hc : ∀ a b x y, a < b → b < x → x < y → y < n → c a x * c b y = 0) (hs : ∀ a b, s a b ≤ c a b) : X s n = 0 :=
  t4_eq_zero.2 fun a b x y h1 h2 h3 h4 => by
    have := Nat.mul_le_mul (hs a x) (hs b y)
    rw [hc a b x y h1 h2 h3 h4] at this
    exact Nat.le_zero.1 this
/-- `Sharp` as an equation between sums -/
theorem sharp_iff (g : Nat → Nat → Nat) (n m : Nat) : Sharp g n m ↔ sumN m (Y g n) + 2 * sumN m (SQ n) = X g n + sumN m (SP n) := by
  unfold Sharp
  rw [sumN_add, sumN_mul]
theorem sumY_add (g s : Nat → Nat → Nat) (n m : Nat) : sumN m (Y (fun a b => g a b + s a b) n) = sumN m (Y g n) + sumN m (Y s n) := by
  rw [← sumN_add]
  exact sumN_congr fun i _ => Y_add g s n i

section
variable {A C C' F F' E E' : Nat → Nat → Nat} {n m : Nat} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n)
  (hC : ∀ a b x y, a < b → b < x → x < y → y < n → C a x * C b y = 0) (hC' : ∀ a b x y, a < b → b < x → x < y → y < n → C' a x * C' b y = 0)
include hm hn hC hC'
/-- If `A`, `A + C` and `A + C'` satisfy the one-page inequality with equality, then a part of `C` and a part of `C'` can be added to `A` if and only if they do not cross. -/
theorem sharp_add (h1 : ∀ a b, A a b + C a b ≤ 1) (h2 : ∀ a b, A a b + C' a b ≤ 1) (hF : ∀ a b, F a b ≤ C a b) (hE : ∀ a b, E a b ≤ C' a b)
    (s0 : Sharp A n m) (s1 : Sharp (fun a b => A a b + C a b) n m) (s2 : Sharp (fun a b => A a b + C' a b) n m) :
    Sharp (fun a b => A a b + F a b + E a b) n m ↔ between F E n = 0 := by
  have s3 := split_sharp hm hn h1 hF hC s0 s1
  have s4 := split_sharp hm hn h2 hE hC' s0 s2
  rw [sharp_iff] at s0 s3 s4 ⊢
  rw [X_add, sumY_add] at s3 s4
  rw [X_add (fun a b => A a b + F a b) E, sumY_add (fun a b => A a b + F a b) E, X_add A F, sumY_add A F, between_add_left A F E]
  rw [X_zero hC hF] at s3 ⊢
  rw [X_zero hC' hE] at s4 ⊢
  omega
/-- If `A + C`, `A + C'` and `A + C + C'` satisfy the one-page inequality with equality, then a part `F'` of `C` and a part `E'` of `C'` can be deleted from `A + C + C'` if and only if they do not cross. -/
theorem sharp_delete (h1 : ∀ a b, A a b + C a b + C' a b ≤ 1) (hF : ∀ a b, F a b + F' a b = C a b) (hE : ∀ a b, E a b + E' a b = C' a b)
    (s1 : Sharp (fun a b => A a b + C a b) n m) (s2 : Sharp (fun a b => A a b + C' a b) n m) (s3 : Sharp (fun a b => A a b + C a b + C' a b) n m) :
    Sharp (fun a b => A a b + F a b + E a b) n m ↔ between F' E' n = 0 := by
  have s4 := split_sharp (s := E) hm hn h1 (fun a b => by have := hE a b; omega) hC' s1 s3
  have s5 := split_sharp (g := fun a b => A a b + C' a b) (c := C) (s := F) hm hn (fun a b => by have := h1 a b; omega) (fun a b => by have := hF a b; omega) hC s2
    (by rw [show (fun a b => A a b + C' a b + C a b) = fun a b => A a b + C a b + C' a b from funext fun a => funext fun b => by omega]; exact s3)
  have eC : C = fun a b => F a b + F' a b := funext fun a => funext fun b => (hF a b).symm
  have eC' : C' = fun a b => E a b + E' a b := funext fun a => funext fun b => (hE a b).symm
  have z1 := X_zero (s := F) hC fun a b => by have := hF a b; omega
  have z2 := X_zero (s := F') hC fun a b => by have := hF a b; omega
  have z3 := X_zero (s := E) hC' fun a b => by have := hE a b; omega
  have z4 := X_zero (s := E') hC' fun a b => by have := hE a b; omega
  have z5 := X_zero (s := C) hC fun a b => Nat.le_refl _
  have z6 := X_zero (s := C') hC' fun a b => Nat.le_refl _
  rw [sharp_iff] at s3 s4 s5 ⊢
  rw [X_add (fun a b => A a b + C a b) C', sumY_add (fun a b => A a b + C a b) C', X_add A C, sumY_add A C, between_add_left A C C', z5, z6] at s3
  rw [X_add (fun a b => A a b + C a b) E, sumY_add (fun a b => A a b + C a b) E, X_add A C, sumY_add A C, between_add_left A C E, z5, z3] at s4
  rw [X_add (fun a b => A a b + C' a b) F, sumY_add (fun a b => A a b + C' a b) F, X_add A C', sumY_add A C', between_add_left A C' F, z6, z1] at s5
  rw [X_add (fun a b => A a b + F a b) E, sumY_add (fun a b => A a b + F a b) E, X_add A F, sumY_add A F, between_add_left A F E, z1, z3]
  have b1 : between C C' n = between F E n + between F E' n + (between F' E n + between F' E' n) := by rw [eC, eC', between_add_left, between_add_right, between_add_right]
  have b2 : between C E n = between F E n + between F' E n := by rw [eC, between_add_left]
  have b3 : between C' F n = between F E n + between F E' n := by
    rw [eC', between_add_left]
    have comm : ∀ g s : Nat → Nat → Nat, between g s n = between s g n := fun g s => t4_congr fun a b c d _ _ _ _ => by grind
    rw [comm E F, comm E' F]
  have b4 : between A C n = between A F n + between A F' n := by rw [eC, between_add_right]
  have b5 : between A C' n = between A E n + between A E' n := by rw [eC', between_add_right]
  have y1 : sumN m (Y C n) = sumN m (Y F n) + sumN m (Y F' n) := by rw [eC, sumY_add]
  have y2 : sumN m (Y C' n) = sumN m (Y E n) + sumN m (Y E' n) := by rw [eC', sumY_add]
  omega
end

/-! ## One page -/
/-- Edges between consecutive vertices on the circle do not matter. -/
theorem Sharp.diagonals {g g' : Nat → Nat → Nat} {n m : Nat} (h : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → g a b = g' a b) : Sharp g n m ↔ Sharp g' n m := by
  have e1 : ∀ i, Y g n i = Y g' n i := fun i => t2_congr fun a b _ hb => by
    rcases Classical.em (a + 2 ≤ b ∧ b + 2 ≤ a + n) with h1 | h1
    · rw [h a b h1.1 h1.2 hb]
    · rw [lev_edge hb h1, Nat.mul_zero, Nat.mul_zero]
  have e2 : X g n = X g' n := t4_congr fun a b c d _ _ _ _ => by rw [h a c (by omega) (by omega) (by omega), h b d (by omega) (by omega) (by omega)]
  have e3 : Y g n = Y g' n := funext e1
  rw [sharp_iff, sharp_iff, e2, e3]
/-- the class with the number `j` -/
def one (n t j a b : Nat) : Nat := if (a + b + t) % n = j then 1 else 0
theorem one_cross (n t j a b x y : Nat) (h1 : a < b) (h2 : b < x) (h3 : x < y) (h4 : y < n) : one n t j a x * one n t j b y = 0 := by
  have h5 := add_mod_ne (n := n) (x := a + x + t) (e := b + y - (a + x)) (by omega) (by omega)
  rw [show a + x + t + (b + y - (a + x)) = b + y + t by omega] at h5
  unfold one
  by_cases h6 : (a + x + t) % n = j
  · rw [ite_eq_right (c := (b + y + t) % n = j) (by omega), Nat.mul_zero]
  · rw [ite_eq_right h6, Nat.zero_mul]
/-- the classes with the numbers `1, …, r` -/
def inner (n t r a b : Nat) : Nat := if 1 ≤ (a + b + t) % n ∧ (a + b + t) % n ≤ r then 1 else 0
theorem inner_cls {n t r : Nat} (h0 : 0 < n) (hr : r < n) : inner n t r = cls n r (t + (n - 1)) := by
  funext a b
  have h1 := Nat.mod_lt (a + b + t) h0
  have e : (a + b + (t + (n - 1))) % n = ((a + b + t) % n + (n - 1)) % n := by rw [Nat.mod_add_mod, ← Nat.add_assoc]
  unfold inner cls
  rw [e]
  generalize (a + b + t) % n = x at *
  rcases Nat.eq_zero_or_pos x with h2 | h2
  · subst h2
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [show x + (n - 1) = x - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases h3 : x ≤ r
    · rw [ite_eq_left ⟨h2, h3⟩, ite_eq_left (by omega)]
    · rw [ite_eq_right fun h => h3 h.2, ite_eq_right (by omega)]
/-- the inner classes together with the class `0` -/
theorem inner_zero {n t r : Nat} : (fun a b => inner n t r a b + one n t 0 a b) = cls n (r + 1) t := by
  funext a b
  unfold inner one cls
  generalize (a + b + t) % n = x
  split <;> split <;> split <;> omega
/-- the inner classes together with the class `r + 1` -/
theorem inner_last {n t r : Nat} : (fun a b => inner n t r a b + one n t (r + 1) a b) = inner n t (r + 1) := by
  funext a b
  unfold inner one
  generalize (a + b + t) % n = x
  split <;> split <;> split <;> omega
/-- two divided classes without crossings -/
theorem no_crossings (u : Nat → Nat → Nat) (n t i j : Nat) : between (fun a b => u a b * one n t i a b) (fun a b => u a b * one n t j a b) n = 0 ↔ ∀ a b x y, a < b → b < x → x < y → y < n →
    (((a + x + t) % n = i ∧ (b + y + t) % n = j) ∨ ((a + x + t) % n = j ∧ (b + y + t) % n = i)) → u a x = 0 ∨ u b y = 0 := by
  unfold between
  rw [t4_eq_zero]
  constructor
  · intro h a b x y h1 h2 h3 h4 h5
    have h6 : u a x * one n t i a x * (u b y * one n t j b y) + u a x * one n t j a x * (u b y * one n t i b y) = 0 := h a b x y h1 h2 h3 h4
    unfold one at h6
    rcases h5 with h5 | h5
    · rw [ite_eq_left h5.1, ite_eq_left h5.2, Nat.mul_one, Nat.mul_one] at h6
      exact Nat.mul_eq_zero.1 (show u a x * u b y = 0 by omega)
    · rw [ite_eq_left (c := (a + x + t) % n = j) h5.1, ite_eq_left (c := (b + y + t) % n = i) h5.2, Nat.mul_one, Nat.mul_one] at h6
      exact Nat.mul_eq_zero.1 (show u a x * u b y = 0 by omega)
  · intro h a b x y h1 h2 h3 h4
    have h5 := h a b x y h1 h2 h3 h4
    have e1 : u a x * one n t i a x * (u b y * one n t j b y) = 0 := by
      by_cases h6 : (a + x + t) % n = i ∧ (b + y + t) % n = j
      · rcases h5 (Or.inl h6) with h7 | h7 <;> rw [h7] <;> simp
      · unfold one
        by_cases h7 : (a + x + t) % n = i
        · rw [ite_eq_right (c := (b + y + t) % n = j) fun h8 => h6 ⟨h7, h8⟩, Nat.mul_zero, Nat.mul_zero]
        · rw [ite_eq_right h7, Nat.mul_zero, Nat.zero_mul]
    have e2 : u a x * one n t j a x * (u b y * one n t i b y) = 0 := by
      by_cases h6 : (a + x + t) % n = j ∧ (b + y + t) % n = i
      · rcases h5 (Or.inr h6) with h7 | h7 <;> rw [h7] <;> simp
      · unfold one
        by_cases h7 : (a + x + t) % n = j
        · rw [ite_eq_right (c := (b + y + t) % n = i) fun h8 => h6 ⟨h7, h8⟩, Nat.mul_zero, Nat.mul_zero]
        · rw [ite_eq_right h7, Nat.mul_zero, Nat.zero_mul]
    show u a x * one n t i a x * (u b y * one n t j b y) + u a x * one n t j a x * (u b y * one n t i b y) = 0
    rw [e1, e2]
section
variable {g : Nat → Nat → Nat} {n m r t : Nat}
  (h1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → 1 ≤ (a + b + t) % n → (a + b + t) % n ≤ r → g a b = 1)
  (h2 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → r + 1 < (a + b + t) % n → g a b = 0)
include h1 h2
/-- the page consists of the inner classes and parts of the two outer classes -/
theorem page_parts : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → g a b = inner n t r a b + g a b * one n t 0 a b + g a b * one n t (r + 1) a b := by
  intro a b h3 h4 h5
  have h6 := h1 a b h3 h4 h5
  have h7 := h2 a b h3 h4 h5
  have h8 := Nat.mod_lt (a + b + t) (show 0 < n by omega)
  unfold inner one
  generalize (a + b + t) % n = x at *
  rcases (by omega : x = 0 ∨ (1 ≤ x ∧ x ≤ r) ∨ x = r + 1 ∨ r + 1 < x) with h9 | h9 | h9 | h9
  · rw [ite_eq_right (by omega), ite_eq_left h9, ite_eq_right (by omega)]; omega
  · rw [ite_eq_left h9, ite_eq_right (by omega), ite_eq_right (by omega), h6 h9.1 h9.2]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h9]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h7 h9]
variable (hg : ∀ a b, g a b ≤ 1) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n)
include hg hm hn
/-- A page with `m` complete classes satisfies the one-page inequality with equality if and only if its edges in the two divided classes do not cross. -/
theorem page_large (hr : r = m) : Sharp g n m ↔ ∀ a b x y, a < b → b < x → x < y → y < n →
    (((a + x + t) % n = 0 ∧ (b + y + t) % n = r + 1) ∨ ((a + x + t) % n = r + 1 ∧ (b + y + t) % n = 0)) → g a x = 0 ∨ g b y = 0 := by
  subst hr
  have h0 : 0 < n := by omega
  have part : ∀ j a b, g a b * one n t j a b ≤ one n t j a b := fun j a b => Nat.le_trans (Nat.mul_le_mul_right _ (hg a b)) (by rw [Nat.one_mul]; exact Nat.le_refl _)
  rw [Sharp.diagonals (page_parts h1 h2), sharp_add (C := one n t 0) (C' := one n t (r + 1)) hm hn (one_cross n t 0) (one_cross n t (r + 1))
    (fun a b => by unfold inner one; split <;> split <;> omega) (fun a b => by unfold inner one; split <;> split <;> omega) (part 0) (part (r + 1))
    (by rw [inner_cls h0 (by omega)]; exact cls_sharp hm hn (Or.inl rfl) _) (by rw [inner_zero]; exact cls_sharp hm hn (Or.inr rfl) _)
    (by rw [inner_last, inner_cls h0 (by omega)]; exact cls_sharp hm hn (Or.inr rfl) _)]
  exact no_crossings g n t 0 (r + 1)
/-- A page with `m - 1` complete classes satisfies the one-page inequality with equality if and only if the missing edges in the two divided classes do not cross. -/
theorem page_small (hr : r + 1 = m) : Sharp g n m ↔ ∀ a b x y, a < b → b < x → x < y → y < n →
    (((a + x + t) % n = 0 ∧ (b + y + t) % n = r + 1) ∨ ((a + x + t) % n = r + 1 ∧ (b + y + t) % n = 0)) → 1 - g a x = 0 ∨ 1 - g b y = 0 := by
  subst hr
  have h0 : 0 < n := by omega
  have part : ∀ j a b, g a b * one n t j a b + (1 - g a b) * one n t j a b = one n t j a b := fun j a b => by
    rw [← Nat.add_mul, show g a b + (1 - g a b) = 1 by have := hg a b; omega, Nat.one_mul]
  rw [Sharp.diagonals (page_parts h1 h2), sharp_delete (C := one n t 0) (C' := one n t (r + 1)) (F' := fun a b => (1 - g a b) * one n t 0 a b) (E' := fun a b => (1 - g a b) * one n t (r + 1) a b)
    hm hn (one_cross n t 0) (one_cross n t (r + 1)) (fun a b => by unfold inner one; split <;> split <;> split <;> omega) (part 0) (part (r + 1))
    (by rw [inner_zero]; exact cls_sharp hm hn (Or.inl rfl) _) (by rw [inner_last, inner_cls h0 (by omega)]; exact cls_sharp hm hn (Or.inl rfl) _)
    (by rw [show (fun a b => inner n t r a b + one n t 0 a b + one n t (r + 1) a b) = cls n (r + 1 + 1) t from funext fun a => funext fun b => by
          unfold inner one cls; generalize (a + b + t) % n = x; split <;> split <;> split <;> split <;> omega]
        exact cls_sharp hm hn (Or.inr rfl) _)]
  exact no_crossings (fun a b => 1 - g a b) n t 0 (r + 1)
end

/-! ## All pages -/
theorem size_values {n k m : Nat} (hk : 2 ≤ k) (hn : k < n) (hm : m = (n - 1) / k) : ∀ p, p < k → size k n p = m ∨ size k n p = m + 1 := by
  subst hm
  have h1 := Nat.div_add_mod (n - 1) k
  have h2 := Nat.mod_lt (n - 1) (show 0 < k by omega)
  have h3 := Nat.div_add_mod n k
  have h4 := Nat.mod_lt n (show 0 < k by omega)
  have h5 : n / k = (n - 1) / k ∨ (n / k = (n - 1) / k + 1 ∧ n % k = 0) := by
    rcases (by omega : (n - 1) % k + 1 < k ∨ (n - 1) % k + 1 = k) with h6 | h6
    · left
      rw [show n = k * ((n - 1) / k) + ((n - 1) % k + 1) by omega, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h6, Nat.add_zero]
      congr 1; omega
    · right
      have h7 : n = k * ((n - 1) / k + 1) := by rw [Nat.mul_succ]; omega
      have h8 : n / k = (n - 1) / k + 1 := by
        rw [Nat.div_eq_iff (by omega)]
        have e : k * ((n - 1) / k + 1) = ((n - 1) / k + 1) * k := Nat.mul_comm _ _
        omega
      refine ⟨h8, ?_⟩
      rw [h7, Nat.mul_mod_right]
  intro p _
  unfold size
  split <;> omega
/-- Let `m` be the integer part of `(n - 1) / k`. We consider drawings of `K_n` on `k` pages in which every page `p` contains `r p` consecutive classes of parallel edges, the inner classes of `p`,
and otherwise only edges of the two classes next to them. Here `r p` is `m` or `m - 1`, and the classes are counted such that the inner classes of `p` have the numbers `1, …, r p`.
Such a drawing has the least possible number of crossings if and only if for every page `p` and every pair of crossing edges, one in the class `0` and one in the class `r p + 1`:
if `r p = m`, then at most one of the two edges lies on `p`, and if `r p = m - 1`, then at least one of them lies on `p`. -/
theorem optimal_drawings_divided {n k m : Nat} (hk : 2 ≤ k) (hn : k < n) (hm : m = (n - 1) / k) (D : BookDrawing n k) (hpos : ∀ i, D.pos i = i.val) (t r : Fin k → Nat) (hr : ∀ p, r p = m ∨ r p + 1 = m)
    (h1 : ∀ i j p, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → 1 ≤ (i.val + j.val + t p) % n → (i.val + j.val + t p) % n ≤ r p → D.page i j = p)
    (h2 : ∀ i j p, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → r p + 1 < (i.val + j.val + t p) % n → D.page i j ≠ p) :
    IsCrossingNumber n k (crossings D) ↔ ∀ p i i' j j', i < i' → i' < j → j < j' →
      (((i.val + j.val + t p) % n = 0 ∧ (i'.val + j'.val + t p) % n = r p + 1) ∨ ((i.val + j.val + t p) % n = r p + 1 ∧ (i'.val + j'.val + t p) % n = 0)) →
      (r p = m → D.page i j ≠ p ∨ D.page i' j' ≠ p) ∧ (r p + 1 = m → D.page i j = p ∨ D.page i' j' = p) := by
  have h0 : 0 < n := by omega
  have hd := Nat.div_add_mod (n - 1) k
  have hm1 : 1 ≤ m := by rw [hm]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hmn : 2 * m + 1 ≤ n := by
    have := Nat.mul_le_mul_right ((n - 1) / k) hk
    omega
  rw [isCrossingNumber_iff (by omega), natural_order h0 D hpos]
  generalize hcol : (fun a b => (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val) = col
  have hc : ∀ i j : Fin n, col i.val j.val = (D.page i j).val := fun i j => by
    rw [← hcol]
    show (D.page ⟨i.val % n, _⟩ ⟨j.val % n, _⟩).val = _
    congr 2
    · exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    · exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hlt : ∀ a b, col a b < k := fun a b => by rw [← hcol]; exact (D.page _ _).isLt
  have hp : ∀ (p : Fin k) (i j : Fin n), pg col p.val i.val j.val = if D.page i j = p then 1 else 0 := fun p i j => by
    unfold pg
    rw [hc]
    by_cases h : D.page i j = p
    · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.ext h')]
  rw [optimal_iff hm1 hmn (by omega) (size_values hk hn hm) col hlt]
  have key : ∀ p : Fin k, Sharp (pg col p.val) n m ↔ ∀ i i' j j' : Fin n, i < i' → i' < j → j < j' →
      (((i.val + j.val + t p) % n = 0 ∧ (i'.val + j'.val + t p) % n = r p + 1) ∨ ((i.val + j.val + t p) % n = r p + 1 ∧ (i'.val + j'.val + t p) % n = 0)) →
      (r p = m → D.page i j ≠ p ∨ D.page i' j' ≠ p) ∧ (r p + 1 = m → D.page i j = p ∨ D.page i' j' = p) := by
    intro p
    have a1 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → 1 ≤ (a + b + t p) % n → (a + b + t p) % n ≤ r p → pg col p.val a b = 1 := fun a b h3 h4 h5 h6 h7 => by
      have h8 := h1 ⟨a, by omega⟩ ⟨b, h5⟩ p h3 h4 h6 h7
      have h9 := hp p ⟨a, by omega⟩ ⟨b, h5⟩
      rw [ite_eq_left h8] at h9; exact h9
    have a2 : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → r p + 1 < (a + b + t p) % n → pg col p.val a b = 0 := fun a b h3 h4 h5 h6 => by
      have h8 := h2 ⟨a, by omega⟩ ⟨b, h5⟩ p h3 h4 h6
      have h9 := hp p ⟨a, by omega⟩ ⟨b, h5⟩
      rw [ite_eq_right h8] at h9; exact h9
    rcases hr p with h3 | h3
    · rw [page_large a1 a2 (pg_le col p.val) hm1 hmn h3]
      constructor
      · intro h i i' j j' h4 h5 h6 h7
        refine ⟨fun _ => ?_, fun h8 => by omega⟩
        rcases h i.val i'.val j.val j'.val h4 h5 h6 j'.isLt h7 with h8 | h8
        · rw [hp] at h8; exact Or.inl fun h9 => by rw [ite_eq_left h9] at h8; omega
        · rw [hp] at h8; exact Or.inr fun h9 => by rw [ite_eq_left h9] at h8; omega
      · intro h a b x y h4 h5 h6 h7 h8
        have h9 := (h ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨x, by omega⟩ ⟨y, h7⟩ h4 h5 h6 h8).1 h3
        have b1 := hp p ⟨a, by omega⟩ ⟨x, by omega⟩
        have b2 := hp p ⟨b, by omega⟩ ⟨y, h7⟩
        rcases h9 with h9 | h9
        · rw [ite_eq_right h9] at b1; exact Or.inl b1
        · rw [ite_eq_right h9] at b2; exact Or.inr b2
    · rw [page_small a1 a2 (pg_le col p.val) hm1 hmn h3]
      constructor
      · intro h i i' j j' h4 h5 h6 h7
        refine ⟨fun h8 => by omega, fun _ => ?_⟩
        rcases h i.val i'.val j.val j'.val h4 h5 h6 j'.isLt h7 with h8 | h8
        · rw [hp] at h8; exact Or.inl (Classical.byContradiction fun h9 => by rw [ite_eq_right h9] at h8; omega)
        · rw [hp] at h8; exact Or.inr (Classical.byContradiction fun h9 => by rw [ite_eq_right h9] at h8; omega)
      · intro h a b x y h4 h5 h6 h7 h8
        have h9 := (h ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨x, by omega⟩ ⟨y, h7⟩ h4 h5 h6 h8).2 h3
        have b1 := hp p ⟨a, by omega⟩ ⟨x, by omega⟩
        have b2 := hp p ⟨b, by omega⟩ ⟨y, h7⟩
        rcases h9 with h9 | h9
        · rw [ite_eq_left h9] at b1; exact Or.inl (by show 1 - pg col p.val a x = 0; rw [show pg col p.val a x = 1 from b1])
        · rw [ite_eq_left h9] at b2; exact Or.inr (by show 1 - pg col p.val b y = 0; rw [show pg col p.val b y = 1 from b2])
  constructor
  · intro h p
    exact (key p).1 (h p.val p.isLt)
  · intro h p hp'
    exact (key ⟨p, hp'⟩).2 (h ⟨p, hp'⟩)
end KPageCrossing
