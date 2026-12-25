import KPageCrossing.Triangle
/-! Complete bipartite graphs: every vertex is replaced by several copies, so that the two classes have the same size. -/
namespace KPageCrossing

/-- number of pairs in a set with `x` elements -/
def ch (x : Nat) : Nat := sumN x fun t => t
theorem ch_eq : ∀ x, 2 * ch x = x * (x - 1)
  | 0 => rfl
  | 1 => rfl
  | x + 2 => by
    have ih := ch_eq (x + 1)
    have : ch (x + 2) = ch (x + 1) + (x + 1) := rfl
    rw [this, Nat.mul_add, ih, show x + 1 - 1 = x from rfl, show x + 2 - 1 = x + 1 from rfl]
    grind

/-! ## Copies: vertex `i < n` has `c i` copies -/
section
variable (c : Nat → Nat) (n : Nat)
/-- number of copies of the first `p` vertices -/
def st (p : Nat) : Nat := sumN p c
/-- the original of the copy `x` -/
def org (x : Nat) : Nat := sumN n fun p => if st c (p + 1) ≤ x then 1 else 0
theorem st_mono {p q : Nat} (h : p ≤ q) : st c p ≤ st c q := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
theorem org_eq {p t : Nat} (hp : p < n) (ht : t < c p) : org c n (st c p + t) = p := by
  have e : st c (p + 1) = st c p + c p := rfl
  unfold org
  rw [sumN_congr (G := fun q => if q < p then 1 else 0) fun q _ => ?_, count_lt]
  · omega
  · by_cases h : q < p
    · have := st_mono c (show q + 1 ≤ p by omega)
      rw [ite_eq_left h, ite_eq_left (by omega)]
    · have := st_mono c (show p + 1 ≤ q + 1 by omega)
      rw [ite_eq_right h, ite_eq_right (by omega)]
/-- sums over the copies -/
theorem copies1' (F : Nat → Nat) {p o : Nat} (hp : p < n) (ho : o ≤ c p) : sumN (st c p + o) (fun x => F (org c n x)) = sumN (st c p) (fun x => F (org c n x)) + o * F p := by
  rw [sumN_split, sumN_congr (n := o) (G := fun _ => F p) fun t ht => by rw [org_eq c n hp (by omega)], sumN_const]
theorem copies1 (F : Nat → Nat) : ∀ p, p ≤ n → sumN (st c p) (fun x => F (org c n x)) = sumN p fun i => c i * F i
  | 0, _ => rfl
  | p + 1, hp => by
    show sumN (st c p + c p) _ = _
    rw [copies1' c n F (by omega) (Nat.le_refl _), copies1 F p (by omega)]; rfl
theorem copies2' (K : Nat → Nat → Nat) {p : Nat} (hp : p < n) : ∀ o, o ≤ c p → t2 (st c p + o) (fun x y => K (org c n x) (org c n y)) =
    t2 (st c p) (fun x y => K (org c n x) (org c n y)) + o * (sumN p fun i => c i * K i p) + ch o * K p p
  | 0, _ => by simp [ch, sumN]
  | o + 1, ho => by
    rw [← Nat.add_assoc, t2_succ, copies2' K hp o (by omega), org_eq c n hp (by omega), copies1' c n (fun i => K i p) hp (by omega), copies1 c n (fun i => K i p) p (by omega),
      show ch (o + 1) = ch o + o from rfl, Nat.succ_mul, Nat.add_mul]
    omega
theorem copies2 (K : Nat → Nat → Nat) : ∀ p, p ≤ n → t2 (st c p) (fun x y => K (org c n x) (org c n y)) = t2 p (fun i j => c i * c j * K i j) + sumN p fun i => ch (c i) * K i i
  | 0, _ => rfl
  | p + 1, hp => by
    show t2 (st c p + c p) _ = _
    rw [copies2' c n K (by omega) _ (Nat.le_refl _), copies2 K p (by omega), t2_succ, ← sumN_mul, sumN_congr (F := fun i => c p * (c i * K i p)) (G := fun i => c i * c p * K i p) fun i _ => by grind]
    show _ = _ + _ + (sumN p (fun i => ch (c i) * K i i) + ch (c p) * K p p)
    omega
theorem copies3' (H : Nat → Nat → Nat → Nat) (h0 : ∀ i j, H i j i = 0) {p : Nat} (hp : p < n) : ∀ o, o ≤ c p → t3 (st c p + o) (fun x y z => H (org c n x) (org c n y) (org c n z)) =
    t3 (st c p) (fun x y z => H (org c n x) (org c n y) (org c n z)) + o * (t2 p (fun i j => c i * c j * H i j p) + sumN p fun i => ch (c i) * H i i p) + ch o * sumN p fun i => c i * H i p p
  | 0, _ => by simp [ch, sumN]
  | o + 1, ho => by
    rw [← Nat.add_assoc, t3_succ, copies3' H h0 hp o (by omega), org_eq c n hp (by omega), copies2' c n (fun i j => H i j p) hp o (by omega), copies2 c n (fun i j => H i j p) p (by omega),
      show ch (o + 1) = ch o + o from rfl, Nat.succ_mul, Nat.add_mul, h0, Nat.mul_zero]
    omega
theorem copies3 (H : Nat → Nat → Nat → Nat) (h0 : ∀ i j, H i j i = 0) : ∀ p, p ≤ n → t3 (st c p) (fun x y z => H (org c n x) (org c n y) (org c n z)) =
    t3 p (fun i j l => c i * c j * c l * H i j l) + t2 p (fun i j => ch (c i) * c j * H i i j) + t2 p fun i j => c i * ch (c j) * H i j j
  | 0, _ => rfl
  | p + 1, hp => by
    show t3 (st c p + c p) _ = _
    rw [copies3' c n H h0 (by omega) _ (Nat.le_refl _), copies3 H h0 p (by omega), t3_succ, t2_succ, t2_succ, Nat.mul_add, ← t2_mul, ← sumN_mul, ← sumN_mul,
      t2_congr (F := fun i j => c p * (c i * c j * H i j p)) (G := fun i j => c i * c j * c p * H i j p) fun i j _ _ => by grind,
      sumN_congr (F := fun i => c p * (ch (c i) * H i i p)) (G := fun i => ch (c i) * c p * H i i p) fun i _ => by grind,
      sumN_congr (F := fun i => ch (c p) * (c i * H i p p)) (G := fun i => c i * ch (c p) * H i p p) fun i _ => by grind]
    omega
theorem copies4' (G : Nat → Nat → Nat → Nat → Nat) (h0 : ∀ i j l, G i j i l = 0) (h1 : ∀ i j l, G i j l j = 0) {p : Nat} (hp : p < n) : ∀ o, o ≤ c p →
    t4 (st c p + o) (fun x y z w => G (org c n x) (org c n y) (org c n z) (org c n w)) = t4 (st c p) (fun x y z w => G (org c n x) (org c n y) (org c n z) (org c n w)) +
      o * (t3 p (fun i j l => c i * c j * c l * G i j l p) + t2 p (fun i j => ch (c i) * c j * G i i j p) + t2 p fun i j => c i * ch (c j) * G i j j p) +
      ch o * (t2 p (fun i j => c i * c j * G i j p p) + sumN p fun i => ch (c i) * G i i p p)
  | 0, _ => by simp [ch, sumN]
  | o + 1, ho => by
    rw [← Nat.add_assoc, t4_succ, copies4' G h0 h1 hp o (by omega), org_eq c n hp (by omega), copies3' c n (fun i j l => G i j l p) (fun i j => h0 i j p) hp o (by omega),
      copies3 c n (fun i j l => G i j l p) (fun i j => h0 i j p) p (by omega), show ch (o + 1) = ch o + o from rfl, Nat.succ_mul, Nat.add_mul,
      sumN_congr (F := fun i => c i * G i p p p) (G := fun _ => 0) fun i _ => by rw [h1, Nat.mul_zero], sumN_zero, Nat.mul_zero]
    omega
/-- crossings between copies -/
theorem copies4 (G : Nat → Nat → Nat → Nat → Nat) (h0 : ∀ i j l, G i j i l = 0) (h1 : ∀ i j l, G i j l j = 0) : ∀ p, p ≤ n →
    t4 (st c p) (fun x y z w => G (org c n x) (org c n y) (org c n z) (org c n w)) = t4 p (fun i j l m => c i * c j * c l * c m * G i j l m) +
      t3 p (fun i j l => ch (c i) * c j * c l * G i i j l) + t3 p (fun i j l => c i * ch (c j) * c l * G i j j l) + t3 p (fun i j l => c i * c j * ch (c l) * G i j l l) +
      t2 p fun i j => ch (c i) * ch (c j) * G i i j j
  | 0, _ => rfl
  | p + 1, hp => by
    show t4 (st c p + c p) _ = _
    rw [copies4' c n G h0 h1 (by omega) _ (Nat.le_refl _), copies4 G h0 h1 p (by omega), t4_succ, t3_succ, t3_succ, t3_succ, t2_succ, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      ← t3_mul, ← t2_mul, ← t2_mul, ← t2_mul, ← sumN_mul,
      t3_congr (F := fun i j l => c p * (c i * c j * c l * G i j l p)) (G := fun i j l => c i * c j * c l * c p * G i j l p) fun i j l _ _ _ => by grind,
      t2_congr (F := fun i j => c p * (ch (c i) * c j * G i i j p)) (G := fun i j => ch (c i) * c j * c p * G i i j p) fun i j _ _ => by grind,
      t2_congr (F := fun i j => c p * (c i * ch (c j) * G i j j p)) (G := fun i j => c i * ch (c j) * c p * G i j j p) fun i j _ _ => by grind,
      t2_congr (F := fun i j => ch (c p) * (c i * c j * G i j p p)) (G := fun i j => c i * c j * ch (c p) * G i j p p) fun i j _ _ => by grind,
      sumN_congr (F := fun i => ch (c p) * (ch (c i) * G i i p p)) (G := fun i => ch (c i) * ch (c p) * G i i p p) fun i _ => by grind]
    omega
end

/-! ## Two classes of vertices -/
section
variable (α : Nat → Nat) (hα : ∀ i, α i ≤ 1)
include hα
/-- pairs of vertices from different classes -/
theorem pairs_mixed : ∀ p, t2 p (fun i j => if α i = α j then 0 else 1) = sumN p α * sumN p fun i => 1 - α i
  | 0 => rfl
  | p + 1 => by
    rw [t2_succ, pairs_mixed p]
    show _ = (sumN p α + α p) * ((sumN p fun i => 1 - α i) + (1 - α p))
    rcases bit_cases (hα p) with h | h
    · rw [h, sumN_congr (F := fun i => if α i = 0 then 0 else 1) (G := α) fun i _ => by rcases bit_cases (hα i) with h1 | h1 <;> rw [h1] <;> rfl]
      grind
    · rw [h, sumN_congr (F := fun i => if α i = 1 then 0 else 1) (G := fun i => 1 - α i) fun i _ => by rcases bit_cases (hα i) with h1 | h1 <;> rw [h1] <;> rfl]
      grind
/-- pairs of vertices from the second class -/
theorem pairs_same : ∀ p, t2 p (fun i j => if α i + α j = 0 then 1 else 0) = ch (sumN p fun i => 1 - α i)
  | 0 => rfl
  | p + 1 => by
    rw [t2_succ, pairs_same p]
    show _ = ch ((sumN p fun i => 1 - α i) + (1 - α p))
    rcases bit_cases (hα p) with h | h
    · rw [h, sumN_congr (F := fun i => if α i + 0 = 0 then 1 else 0) (G := fun i => 1 - α i) fun i _ => by rcases bit_cases (hα i) with h1 | h1 <;> rw [h1] <;> rfl]
      rfl
    · rw [h, sumN_congr (F := fun i => if α i + 1 = 0 then 1 else 0) (G := fun _ => 0) fun i _ => ite_eq_right (by omega), sumN_zero]
      rfl
/-- triples with exactly one vertex from the first class -/
theorem triples_one : ∀ p, t3 p (fun i j l => if α i + α j + α l = 1 then 1 else 0) = sumN p α * ch (sumN p fun i => 1 - α i)
  | 0 => rfl
  | p + 1 => by
    rw [t3_succ, triples_one p]
    show _ = (sumN p α + α p) * ch ((sumN p fun i => 1 - α i) + (1 - α p))
    rcases bit_cases (hα p) with h | h
    · rw [h, t2_congr (F := fun i j => if α i + α j + 0 = 1 then 1 else 0) (G := fun i j => if α i = α j then 0 else 1) fun i j _ _ => by
          rcases bit_cases (hα i) with h1 | h1 <;> rcases bit_cases (hα j) with h2 | h2 <;> rw [h1, h2] <;> rfl, pairs_mixed α hα]
      show _ = (sumN p α + 0) * (ch (sumN p fun i => 1 - α i) + sumN p fun i => 1 - α i)
      rw [Nat.add_zero, Nat.mul_add]
    · rw [h, t2_congr (F := fun i j => if α i + α j + 1 = 1 then 1 else 0) (G := fun i j => if α i + α j = 0 then 1 else 0) fun i j _ _ => by
          rcases bit_cases (hα i) with h1 | h1 <;> rcases bit_cases (hα j) with h2 | h2 <;> rw [h1, h2] <;> rfl, pairs_same α hα]
      show _ = (sumN p α + 1) * ch (sumN p fun i => 1 - α i)
      rw [Nat.succ_mul]
/-- triples with exactly one vertex from the second class -/
theorem triples_two (p : Nat) : t3 p (fun i j l => if α i + α j + α l = 2 then 1 else 0) = (sumN p fun i => 1 - α i) * ch (sumN p α) := by
  have h := triples_one (fun i => 1 - α i) (fun i => by omega) p
  rw [sumN_congr (F := fun i => 1 - (1 - α i)) (G := α) fun i _ => by have := hα i; omega] at h
  rw [← h]
  refine t3_congr fun i j l _ _ _ => ?_
  have h1 := hα i
  have h2 := hα j
  have h3 := hα l
  by_cases h4 : α i + α j + α l = 2
  · rw [ite_eq_left h4, ite_eq_left (by omega)]
  · rw [ite_eq_right h4, ite_eq_right (by omega)]
end

theorem t3_le {n : Nat} {F G : Nat → Nat → Nat → Nat} (h : ∀ a b c, a < b → b < c → c < n → F a b c ≤ G a b c) : t3 n F ≤ t3 n G :=
  sumN_le fun c hc => t2_le fun a b hab hb => h a b c hab hb hc

/-! ## The copied drawing -/
section
variable (col : Nat → Nat → Nat) (k u v n : Nat) (α : Nat → Nat) (hα : ∀ i, α i ≤ 1) (hc : ∀ i j, col i j < k ↔ α i ≠ α j)
/-- number of copies of the vertex `i` -/
def cp (i : Nat) : Nat := if α i = 1 then v else u
/-- crossings of the copies -/
def cr4 (i j l m : Nat) : Nat := if col i l < k ∧ col i l = col j m then 1 else 0
omit hα hc in
theorem triple_le {x y z g1 g2 g3 : Nat} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (h1 : g1 ≤ if x ≠ y ∧ x ≠ z then 1 else 0) (h2 : g2 ≤ if x ≠ y ∧ y ≠ z then 1 else 0)
    (h3 : g3 ≤ if x ≠ z ∧ y ≠ z then 1 else 0) : ch (if x = 1 then v else u) * (if y = 1 then v else u) * (if z = 1 then v else u) * g1 +
      (if x = 1 then v else u) * ch (if y = 1 then v else u) * (if z = 1 then v else u) * g2 + (if x = 1 then v else u) * (if y = 1 then v else u) * ch (if z = 1 then v else u) * g3 ≤
      ch v * (u * u) * (if x + y + z = 1 then 1 else 0) + ch u * (v * v) * (if x + y + z = 2 then 1 else 0) := by
  have hg1 : g1 = 0 ∨ g1 = 1 := by split at h1 <;> omega
  have hg2 : g2 = 0 ∨ g2 = 1 := by split at h2 <;> omega
  have hg3 : g3 = 0 ∨ g3 = 1 := by split at h3 <;> omega
  rcases bit_cases hx with rfl | rfl <;> rcases bit_cases hy with rfl | rfl <;> rcases bit_cases hz with rfl | rfl <;>
    rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl <;> rcases hg3 with rfl | rfl <;> simp at h1 h2 h3 ⊢ <;> simp [Nat.mul_assoc, Nat.mul_comm]
omit hα hc in
theorem pair_le {x y g : Nat} (hx : x ≤ 1) (hy : y ≤ 1) (h : g ≤ if x ≠ y ∧ x ≠ y then 1 else 0) :
    ch (if x = 1 then v else u) * ch (if y = 1 then v else u) * g ≤ ch u * ch v * (if x = y then 0 else 1) := by
  have hg : g = 0 ∨ g = 1 := by split at h <;> omega
  rcases bit_cases hx with rfl | rfl <;> rcases bit_cases hy with rfl | rfl <;> rcases hg with rfl | rfl <;> simp at h ⊢ <;> simp [Nat.mul_comm]
include hc
theorem cr4_le (i j l m : Nat) : cr4 col k i j l m ≤ if α i ≠ α l ∧ α j ≠ α m then 1 else 0 := by
  unfold cr4
  split
  · rename_i h
    have h1 := (hc i l).1 h.1
    have h2 := (hc j m).1 (h.2 ▸ h.1)
    rw [ite_eq_left ⟨h1, h2⟩]; exact Nat.le_refl _
  · exact Nat.zero_le _
include hα
theorem copied_crossings : TG (fun x y => col (org (cp u v α) n x) (org (cp u v α) n y)) k (st (cp u v α) n) ≤
    u * v * (u * v) * TG col k n + (sumN n α * ch (sumN n fun i => 1 - α i) * (ch v * (u * u)) + (sumN n fun i => 1 - α i) * ch (sumN n α) * (ch u * (v * v))) +
      sumN n α * (sumN n fun i => 1 - α i) * (ch u * ch v) := by
  have h := copies4 (cp u v α) n (cr4 col k) (fun i j l => ite_eq_right fun h => (hc i i).1 h.1 rfl) (fun i j l => ite_eq_right fun (h : col i l < k ∧ col i l = col j j) => (hc j j).1 (h.2 ▸ h.1) rfl) n (Nat.le_refl _)
  have e : TG (fun x y => col (org (cp u v α) n x) (org (cp u v α) n y)) k (st (cp u v α) n) =
      t4 (st (cp u v α) n) fun x y z w => cr4 col k (org (cp u v α) n x) (org (cp u v α) n y) (org (cp u v α) n z) (org (cp u v α) n w) := rfl
  rw [e, h]
  have a1 : t4 n (fun i j l m => cp u v α i * cp u v α j * cp u v α l * cp u v α m * cr4 col k i j l m) ≤ u * v * (u * v) * TG col k n := by
    have : u * v * (u * v) * TG col k n = t4 n fun i j l m => u * v * (u * v) * cr4 col k i j l m := by
      unfold TG t4
      rw [← sumN_mul]
      exact sumN_congr fun d _ => (t3_mul d _ _).symm
    rw [this]
    refine sumN_le fun m _ => t3_le fun i j l _ _ _ => ?_
    show cp u v α i * cp u v α j * cp u v α l * cp u v α m * cr4 col k i j l m ≤ u * v * (u * v) * cr4 col k i j l m
    have h1 := cr4_le col k α hc i j l m
    by_cases h2 : α i ≠ α l ∧ α j ≠ α m
    · have h3 : cp u v α i * cp u v α j * cp u v α l * cp u v α m = u * v * (u * v) := by
        unfold cp
        rcases bit_cases (hα i) with b1 | b1 <;> rcases bit_cases (hα j) with b2 | b2 <;> rcases bit_cases (hα l) with b3 | b3 <;> rcases bit_cases (hα m) with b4 | b4 <;>
          rw [b1, b3, b2, b4] at h2 <;> simp [b1, b2, b3, b4] at h2 ⊢ <;> grind
      rw [h3]; exact Nat.le_refl _
    · rw [ite_eq_right h2] at h1
      rw [Nat.le_zero.1 h1]; exact Nat.zero_le _
  have a2 : t3 n (fun i j l => ch (cp u v α i) * cp u v α j * cp u v α l * cr4 col k i i j l) + t3 n (fun i j l => cp u v α i * ch (cp u v α j) * cp u v α l * cr4 col k i j j l) +
      t3 n (fun i j l => cp u v α i * cp u v α j * ch (cp u v α l) * cr4 col k i j l l) ≤
      sumN n α * ch (sumN n fun i => 1 - α i) * (ch v * (u * u)) + (sumN n fun i => 1 - α i) * ch (sumN n α) * (ch u * (v * v)) := by
    rw [← triples_one α hα n, ← triples_two α hα n, Nat.mul_comm (t3 n fun i j l => if α i + α j + α l = 1 then 1 else 0), Nat.mul_comm (t3 n fun i j l => if α i + α j + α l = 2 then 1 else 0),
      ← t3_mul, ← t3_mul, ← t3_add, ← t3_add, ← t3_add]
    refine t3_le fun i j l _ _ _ => ?_
    exact triple_le u v (hα i) (hα j) (hα l) (cr4_le col k α hc i i j l) (cr4_le col k α hc i j j l) (cr4_le col k α hc i j l l)
  have a3 : t2 n (fun i j => ch (cp u v α i) * ch (cp u v α j) * cr4 col k i i j j) ≤ sumN n α * (sumN n fun i => 1 - α i) * (ch u * ch v) := by
    rw [← pairs_mixed α hα n, Nat.mul_comm, ← t2_mul]
    refine t2_le fun i j _ _ => ?_
    exact pair_le u v (hα i) (hα j) (cr4_le col k α hc i i j j)
  omega
end

section
variable (col : Nat → Nat → Nat) (k u v n : Nat) (α : Nat → Nat) (hα : ∀ i, α i ≤ 1) (hc : ∀ i j, col i j < k ↔ α i ≠ α j)
include hα in
theorem copied_vertices : st (cp u v α) n = sumN n α * v + (sumN n fun i => 1 - α i) * u := by
  unfold st
  rw [← sumN_mul_right, ← sumN_mul_right, ← sumN_add]
  refine sumN_congr fun i _ => ?_
  unfold cp
  rcases bit_cases (hα i) with h | h <;> rw [h] <;> simp
include hα hc in
theorem copied_edges : E (fun x y => col (org (cp u v α) n x) (org (cp u v α) n y)) k (st (cp u v α) n) = u * v * (sumN n α * sumN n fun i => 1 - α i) := by
  have h := copies2 (cp u v α) n (fun i j => if col i j < k then 1 else 0) n (Nat.le_refl _)
  refine Eq.trans h ?_
  rw [sumN_congr (F := fun i => ch (cp u v α i) * if col i i < k then 1 else 0) (G := fun _ => 0) fun i _ => by rw [ite_eq_right fun h => (hc i i).1 h rfl, Nat.mul_zero], sumN_zero, Nat.add_zero,
    ← pairs_mixed α hα n, ← t2_mul]
  refine t2_congr fun i j _ _ => ?_
  by_cases h1 : α i = α j
  · rw [ite_eq_right fun h2 => (hc i j).1 h2 h1, ite_eq_left h1]; rfl
  · rw [ite_eq_left ((hc i j).2 h1), ite_eq_right h1]
    unfold cp
    rcases bit_cases (hα i) with b1 | b1 <;> rcases bit_cases (hα j) with b2 | b2 <;> rw [b1, b2] at h1 ⊢ <;> simp at h1 ⊢ <;> exact Nat.mul_comm _ _
end

/-! ## The final comparison -/
theorem final_int (a b k t c ca cb cu cv : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) (h1 : 2 * ca = a * (a - 1)) (h2 : 2 * cb = b * (b - 1))
    (h3 : 2 * cu = a * k * (a * k - 1)) (h4 : 2 * cv = b * k * (b * k - 1))
    (T : t ≤ a * k * (b * k) * (a * k * (b * k)) * c + (a * cb * (cv * (a * k * (a * k))) + b * ca * (cu * (b * k * (b * k)))) + a * b * (cu * cv))
    (H : 12 * (a * b * (a * b - 1) * (a * k * (b * k) * (a * b))) + 3 * k * ((a * b + 2) * (a * b + 1) * (a * b) * (a * b - 1)) ≤
      24 * t + 2 * (a * b * k) * (a * b * (a * b + 1) * (2 * (a * b) + 1)) + 4 * k * (2 * (a * b * k)) * ((a * b + 1) * (a * b) * (a * b - 1))) :
    (4 * k - 1) * (a * b * (a * b)) ≤ 6 * (k * k * k) * (4 * c + a * b * (a + b - 1)) := by
  have e1 : 24 * (a * cb * (cv * (a * k * (a * k)))) = 6 * (a * (b * (b - 1)) * (b * k * (b * k - 1) * (a * k * (a * k)))) := by rw [← h2, ← h4]; grind
  have e2 : 24 * (b * ca * (cu * (b * k * (b * k)))) = 6 * (b * (a * (a - 1)) * (a * k * (a * k - 1) * (b * k * (b * k)))) := by rw [← h1, ← h3]; grind
  have e3 : 24 * (a * b * (cu * cv)) = 6 * (a * b * (a * k * (a * k - 1) * (b * k * (b * k - 1)))) := by rw [← h3, ← h4]; grind
  have hm : 1 ≤ a * b := Int.le_trans ha (by have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ a by omega); rwa [Int.mul_one] at this)
  have T' : 24 * t ≤ 24 * (a * b * (a * b) * (k * k * (k * k)) * c) + 6 * (k * k * (k * k) * (a * b * (a * b) * (a * b)) * (a + b - 1)) - 12 * (k * k * k * (a * b * (a * b) * (a * b))) + 6 * (k * k * (a * b * (a * b))) := by
    have : 24 * (a * k * (b * k) * (a * k * (b * k)) * c + (a * cb * (cv * (a * k * (a * k))) + b * ca * (cu * (b * k * (b * k)))) + a * b * (cu * cv)) =
        24 * (a * b * (a * b) * (k * k * (k * k)) * c) + 6 * (k * k * (k * k) * (a * b * (a * b) * (a * b)) * (a + b - 1)) - 12 * (k * k * k * (a * b * (a * b) * (a * b))) + 6 * (k * k * (a * b * (a * b))) := by
      have : 24 * (a * k * (b * k) * (a * k * (b * k)) * c + (a * cb * (cv * (a * k * (a * k))) + b * ca * (cu * (b * k * (b * k)))) + a * b * (cu * cv)) =
        24 * (a * k * (b * k) * (a * k * (b * k)) * c) + 24 * (a * cb * (cv * (a * k * (a * k)))) + 24 * (b * ca * (cu * (b * k * (b * k)))) + 24 * (a * b * (cu * cv)) := by grind
      rw [this, e1, e2, e3]
      grind
    omega
  clear e1 e2 e3 T h1 h2 h3 h4
  have e4 : a * k * (b * k) * (a * b) = k * k * (a * b * (a * b)) := by grind
  rw [e4] at H
  generalize a * b = m at *
  generalize a + b - 1 = s at *
  have hr : 0 ≤ 12 * (k * (k - 1) * (m * m)) + (2 * k - 5) * m - 6 := by
    obtain ⟨j, hj⟩ : ∃ j : Nat, k = j + 2 := ⟨(k - 2).toNat, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : Nat, m = q + 1 := ⟨(m - 1).toNat, by omega⟩
    subst hj hq
    have : 12 * (((j : Int) + 2) * ((j : Int) + 2 - 1) * (((q : Int) + 1) * ((q : Int) + 1))) + (2 * ((j : Int) + 2) - 5) * ((q : Int) + 1) - 6 =
      12 * ((j : Int) * j * (((q : Int) + 1) * ((q : Int) + 1))) + 36 * ((j : Int) * (((q : Int) + 1) * ((q : Int) + 1))) + 24 * ((q : Int) * q) + 47 * q + 17 + 2 * ((j : Int) * q) + 2 * j := by grind
    rw [this]
    have a1 : (0 : Int) ≤ (j : Int) * j * (((q : Int) + 1) * ((q : Int) + 1)) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
    have a2 : (0 : Int) ≤ (j : Int) * (((q : Int) + 1) * ((q : Int) + 1)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have a3 : (0 : Int) ≤ (q : Int) * q := Int.mul_nonneg (by omega) (by omega)
    have a4 : (0 : Int) ≤ (j : Int) * q := Int.mul_nonneg (by omega) (by omega)
    omega
  have hkm : 0 < k * m := Int.mul_pos (by omega) (by omega)
  have hr' := Int.mul_nonneg (Int.le_of_lt hkm) hr
  have key : k * m * m * (6 * (k * k * k) * (4 * c + m * s)) - k * m * m * ((4 * k - 1) * (m * m)) =
      (24 * (m * m * (k * k * (k * k)) * c) + 6 * (k * k * (k * k) * (m * m * m) * s) - 12 * (k * k * k * (m * m * m)) + 6 * (k * k * (m * m)) - 24 * t) +
      (24 * t + 2 * (m * k) * (m * (m + 1) * (2 * m + 1)) + 4 * k * (2 * (m * k)) * ((m + 1) * m * (m - 1)) - (12 * (m * (m - 1) * (k * k * (m * m))) + 3 * k * ((m + 2) * (m + 1) * m * (m - 1)))) +
      k * m * (12 * (k * (k - 1) * (m * m)) + (2 * k - 5) * m - 6) := by grind
  have : k * m * m * ((4 * k - 1) * (m * m)) ≤ k * m * m * (6 * (k * k * k) * (4 * c + m * s)) := by omega
  exact Int.le_of_mul_le_mul_left this (Int.mul_pos hkm (by omega))

/-! ## The theorem -/
theorem ch_int (x : Nat) : 2 * (ch x : Int) = x * ((x : Int) - 1) := by
  have h := ch_eq x
  cases x with
  | zero => rfl
  | succ x =>
    rw [Nat.add_sub_cancel] at h
    rw [show ((x + 1 : Nat) : Int) - 1 = x by omega]
    exact_mod_cast h
/-- the bound for ordered vertices, `α i = 1` for the first class -/
theorem bipartite_ordered (col : Nat → Nat → Nat) (hs : ∀ i j, col i j = col j i) {k a b : Nat} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (α : Nat → Nat) (hα : ∀ i, α i ≤ 1)
    (hc : ∀ i j, col i j < k ↔ α i ≠ α j) (hA : sumN (a + b) α = a) (hB : (sumN (a + b) fun i => 1 - α i) = b) :
    (4 * k - 1) * (a * b * (a * b)) ≤ 6 * (k * k * k) * (4 * TG col k (a + b) + a * b * (a + b - 1)) := by
  obtain ⟨q, hq⟩ : ∃ q, a * b = q + 1 := ⟨a * b - 1, by have := Nat.mul_pos ha hb; omega⟩
  have hN := copied_vertices (a * k) (b * k) (a + b) α hα
  have hE := copied_edges col k (a * k) (b * k) (a + b) α hα hc
  have hT := copied_crossings col k (a * k) (b * k) (a + b) α hα hc
  rw [hA, hB] at hN hE hT
  have hN' : a * (b * k) + b * (a * k) = 2 * (a * b * k) := by grind
  rw [hN'] at hN
  have hq' : 2 * q + 3 ≤ st (cp (a * k) (b * k) α) (a + b) := by
    rw [hN, hq]
    have := Nat.mul_le_mul_left (q + 1) hk
    omega
  have H := triangle_bound (fun x y => col (org (cp (a * k) (b * k) α) (a + b) x) (org (cp (a * k) (b * k) α) (a + b) y)) k (fun x y => hs _ _)
    (fun x => Nat.le_of_not_lt fun h => (hc _ _).1 h rfl) _ (fun x y z _ _ _ h1 h2 h3 => by
      have h1 := (hc _ _).1 h1
      have h2 := (hc _ _).1 h2
      have h3 := (hc _ _).1 h3
      have c1 := hα (org (cp (a * k) (b * k) α) (a + b) x)
      have c2 := hα (org (cp (a * k) (b * k) α) (a + b) y)
      have c3 := hα (org (cp (a * k) (b * k) α) (a + b) z)
      omega) q hq'
  rw [hE] at H
  generalize TG (fun x y => col (org (cp (a * k) (b * k) α) (a + b) x) (org (cp (a * k) (b * k) α) (a + b) y)) k (st (cp (a * k) (b * k) α) (a + b)) = t at *
  rw [hN] at H
  have hqi : (a : Int) * b = q + 1 := by exact_mod_cast hq
  have H' : 12 * (((q : Int) + 1) * q * (a * k * (b * k) * (a * b))) + 3 * k * (((q : Int) + 3) * (q + 2) * (q + 1) * q) ≤
      24 * t + 2 * (a * b * k) * ((q + 1) * (q + 2) * (2 * q + 3)) + 4 * k * (2 * (a * b * k)) * ((q + 2) * (q + 1) * q) := by exact_mod_cast H
  have hz := final_int (a : Int) b k t (TG col k (a + b)) (ch a) (ch b) (ch (a * k)) (ch (b * k)) (by omega) (by omega) (by omega) (ch_int a) (ch_int b)
    (by have := ch_int (a * k); exact_mod_cast this) (by have := ch_int (b * k); exact_mod_cast this) (by exact_mod_cast hT)
    (by
      rw [show (a : Int) * b - 1 = q by omega, show (a : Int) * b + 2 = q + 3 by omega, show (a : Int) * b + 1 = q + 2 by omega, show 2 * ((a : Int) * b) + 1 = 2 * q + 3 by omega]
      rw [hqi] at H' ⊢
      exact H')
  have c1 : ((4 * k - 1 : Nat) : Int) = 4 * k - 1 := by omega
  have c2 : ((a + b - 1 : Nat) : Int) = a + b - 1 := by omega
  rw [← c1, ← c2] at hz
  exact_mod_cast hz
/-- A lower bound for `k`-page drawings of the complete bipartite graph `K_{a,b}` for `k ≥ 2`: at least `(4 k - 1) a² b² / (24 k³) - a b (a + b - 1) / 4` crossings. -/
theorem complete_bipartite {a b k : Nat} (hk : 2 ≤ k) (D : GraphDrawing (a + b) k) (h : ∀ i j, D.page i j ≠ none ↔ ¬ (i.val < a ↔ j.val < a)) :
    (4 * k - 1) * (a * b * (a * b)) ≤ 6 * (k * k * k) * (4 * D.crossings + a * b * (a + b - 1)) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  obtain ⟨s, a1, a2⟩ := sorted (by omega) D.pos D.pos_inj
  rw [ordered_crossings D s a1 a2]
  have hA : (sumN (a + b) fun i => if (s i).val < a then 1 else 0) = a := by
    rw [← a1 fun i => if i.val < a then 1 else 0, sumFin_val (a + b) fun i => if i < a then 1 else 0, count_lt]; omega
  have hB : (sumN (a + b) fun i => 1 - if (s i).val < a then 1 else 0) = b := by
    have h1 : (sumN (a + b) fun i => if (s i).val < a then 1 else 0) + (sumN (a + b) fun i => 1 - if (s i).val < a then 1 else 0) = a + b := by
      rw [← sumN_add, sumN_congr (G := fun _ => 1) fun i _ => by split <;> rfl, sumN_const, Nat.mul_one]
    omega
  refine bipartite_ordered _ (fun i j => congrArg code (D.page_symm _ _)) hk ha hb (fun i => if (s i).val < a then 1 else 0) (fun i => by show (if _ then 1 else 0) ≤ 1; split <;> omega) ?_ hA hB
  intro i j
  rw [code_lt, h]
  by_cases h1 : (s i).val < a <;> by_cases h2 : (s j).val < a <;> simp [h1, h2]
end KPageCrossing
