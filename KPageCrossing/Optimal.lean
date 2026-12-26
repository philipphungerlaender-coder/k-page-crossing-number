import KPageCrossing.Pages
import KPageCrossing.Main
/-! If `k` divides `n` and `n ≥ 3 k`, then the drawing of `K_n` on `k` pages with `Z_k(n)` crossings is unique. -/
namespace KPageCrossing

/-! ## Dividing the classes among the pages -/
theorem mod_add_of_zero {x n i : Nat} (h : x % n = 0) (hi : i < n) : (x + i) % n = i := by
  rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
theorem pred_mod {x n : Nat} (hn : 0 < n) (h : 1 ≤ (x + 1) % n) : x % n + 1 = (x + 1) % n := by
  have h1 := Nat.mod_lt x hn
  have h2 : (x + 1) % n = (x % n + 1) % n := by rw [Nat.mod_add_mod]
  rcases (by omega : x % n + 1 < n ∨ x % n + 1 = n) with h3 | h3
  · rw [h2, Nat.mod_eq_of_lt h3]
  · rw [h2, h3, Nat.mod_self] at h; omega
/-- If every page consists of `m + 1` consecutive classes, then the pages are consecutive blocks. -/
theorem consecutive_blocks {k m n : Nat} (hn : n = k * (m + 1)) (hk : 2 ≤ k) (f t' : Nat → Nat) (hf : ∀ c, f c < k) (h : ∀ p, p < k → ∀ c, f c = p ↔ (c + t' p) % n < m + 1) :
    ∃ (t : Nat) (π : Nat → Nat), (∀ j, π j < k) ∧ (∀ i j, i < k → j < k → π i = π j → i = j) ∧ ∀ c, f c = π ((c + t) % n / (m + 1)) := by
  have hn2 : 2 * (m + 1) ≤ n := by rw [hn]; exact Nat.mul_le_mul_right _ hk
  have hblock : ∀ j, j < k → j * (m + 1) + (m + 1) ≤ n := fun j hj => by
    rw [hn, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  -- `c j` is the first class of block `j`
  generalize ht : t' 0 = t at *
  have hc : ∀ j, j * (m + 1) + t * (n - 1) + t = j * (m + 1) + t * n := by
    intro j
    obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ t x]; omega
  have key : ∀ j, j < k → (j * (m + 1) + t * (n - 1) + t' (f (j * (m + 1) + t * (n - 1)))) % n = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 : (0 * (m + 1) + t * (n - 1) + t' 0) % n = 0 := by rw [ht, hc, Nat.zero_mul, Nat.zero_add, Nat.mul_mod_left]
      rw [((h 0 (by omega) _).2 (by omega))]; exact h1
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have h2 := hblock j (by omega)
      have e : (j + 1) * (m + 1) + t * (n - 1) = j * (m + 1) + t * (n - 1) + m + 1 := by rw [Nat.succ_mul]; omega
      rw [e]
      generalize j * (m + 1) + t * (n - 1) = c at *
      have h3 := (h _ (hf (c + m + 1)) (c + m + 1)).1 rfl
      rcases Nat.eq_zero_or_pos ((c + m + 1 + t' (f (c + m + 1))) % n) with h4 | h4
      · exact h4
      · exfalso
        have h5 := pred_mod (x := c + m + t' (f (c + m + 1))) (n := n) (by omega) (by rw [show c + m + t' (f (c + m + 1)) + 1 = c + m + 1 + t' (f (c + m + 1)) by omega]; exact h4)
        rw [show c + m + t' (f (c + m + 1)) + 1 = c + m + 1 + t' (f (c + m + 1)) by omega] at h5
        have h6 := (h _ (hf (c + m + 1)) (c + m)).2 (by omega)
        have h7 := (h _ (hf c) (c + m)).2 (by rw [show c + m + t' (f c) = c + t' (f c) + m by omega, mod_add_of_zero ih (by omega)]; omega)
        rw [← h6, h7, show c + m + 1 + t' (f c) = c + t' (f c) + (m + 1) by omega, mod_add_of_zero ih (by omega)] at h3
        omega
  refine ⟨t, fun j => f (j * (m + 1) + t * (n - 1)), fun j => hf _, ?_, ?_⟩
  · have lt : ∀ i j, i < j → j < k → f (i * (m + 1) + t * (n - 1)) ≠ f (j * (m + 1) + t * (n - 1)) := by
      intro i j hij hj h1
      have h2 := key i (by omega)
      have h3 := key j hj
      have h4 := hblock j hj
      obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
      rw [← h1] at h3
      have e : (i + (d + 1)) * (m + 1) = i * (m + 1) + (d * (m + 1) + (m + 1)) := by rw [Nat.add_mul, Nat.succ_mul]
      rw [e] at h3 h4
      rw [show i * (m + 1) + (d * (m + 1) + (m + 1)) + t * (n - 1) + t' (f (i * (m + 1) + t * (n - 1))) = i * (m + 1) + t * (n - 1) + t' (f (i * (m + 1) + t * (n - 1))) + (d * (m + 1) + (m + 1)) by omega] at h3
      rw [Nat.add_mod, h2, Nat.zero_add, Nat.mod_mod] at h3
      rcases Nat.lt_or_ge (d * (m + 1) + (m + 1)) n with h5 | h5
      · rw [Nat.mod_eq_of_lt h5] at h3; omega
      · have : i * (m + 1) = 0 := by omega
        have h6 : d * (m + 1) + (m + 1) = n := by omega
        rw [hn, ← Nat.succ_mul] at h6
        have := Nat.eq_of_mul_eq_mul_right (show 0 < m + 1 by omega) h6
        omega
    intro i j hi hj h1
    rcases (by omega : i < j ∨ i = j ∨ j < i) with h2 | h2 | h2
    · exact absurd h1 (lt i j h2 hj)
    · exact h2
    · exact absurd h1.symm (lt j i h2 hi)
  · intro c
    show f c = f ((c + t) % n / (m + 1) * (m + 1) + t * (n - 1))
    have h1 := Nat.mod_lt (c + t) (show 0 < n by omega)
    have h2 := Nat.div_add_mod (c + t) n
    have h3 := Nat.div_add_mod ((c + t) % n) (m + 1)
    have h4 := Nat.mod_lt ((c + t) % n) (show 0 < m + 1 by omega)
    have h5 : (c + t) % n / (m + 1) < k := by rw [Nat.div_lt_iff_lt_mul (by omega), ← hn]; exact h1
    generalize (c + t) % n / (m + 1) = j at *
    generalize (c + t) % n % (m + 1) = i at *
    have h6 := key j h5
    have h7 := hc j
    refine (h _ (hf _) c).2 ?_
    generalize t' (f (j * (m + 1) + t * (n - 1))) = s at *
    have h8 := Nat.div_add_mod (j * (m + 1) + t * (n - 1) + s) n
    generalize (j * (m + 1) + t * (n - 1) + s) / n = w at *
    generalize (c + t) / n = w' at *
    have h9 : (c + s + t * n) % n = i := by
      have e : c + s + t * n = i + (w' + w) * n := by
        rw [Nat.add_mul, Nat.mul_comm w' n, Nat.mul_comm w n]
        rw [Nat.mul_comm (m + 1) j] at h3
        omega
      rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_mul_mod_self_right] at h9
    omega

/-- every class contains an edge between vertices that are not consecutive on the circle -/
theorem exists_edge {n : Nat} (hn : 6 ≤ n) (c : Nat) : ∃ u v, u + 2 ≤ v ∧ v + 2 ≤ u + n ∧ v < n ∧ (u + v) % n = c % n := by
  have h := Nat.mod_lt c (show 0 < n by omega)
  rcases (by omega : c % n = 0 ∨ c % n = 1 ∨ c % n = n - 1 ∨ (2 ≤ c % n ∧ c % n + 2 ≤ n)) with h1 | h1 | h1 | h1
  · exact ⟨1, n - 1, by omega, by omega, by omega, by rw [h1, show 1 + (n - 1) = n by omega, Nat.mod_self]⟩
  · exact ⟨2, n - 1, by omega, by omega, by omega, by rw [h1, show 2 + (n - 1) = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
  · exact ⟨1, n - 2, by omega, by omega, by omega, by rw [h1, show 1 + (n - 2) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]⟩
  · exact ⟨0, c % n, by omega, by omega, h, by rw [Nat.zero_add, Nat.mod_mod]⟩

/-- The drawings with `Z_k(n)` crossings for `n = k (m + 1)`: the page of an edge is the block of its class. -/
theorem ordered_unique {k m n : Nat} (hn : n = k * (m + 1)) (hk : 2 ≤ k) (hm : 2 ≤ m) (col : Nat → Nat → Nat) (hcol : ∀ a b, col a b < k) :
    24 * T col n = Z24 k n ↔ ∃ (t : Nat) (π : Nat → Nat), (∀ j, π j < k) ∧ (∀ i j, i < k → j < k → π i = π j → i = j) ∧
      ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → col u v = π ((u + v + t) % n / (m + 1)) := by
  have hn2 : 2 * (m + 1) ≤ n := by rw [hn]; exact Nat.mul_le_mul_right _ hk
  constructor
  · intro h
    have h1 : ∀ p, ∃ t, p < k → ∀ u v, u + 2 ≤ v → v + 2 ≤ u + n → v < n → (col u v = p ↔ (u + v + t) % n < m + 1) := by
      intro p
      rcases Nat.lt_or_ge p k with hp | hp
      · have T1 := pages_tight hk (by omega) col hcol (hn ▸ h) p hp
        rw [← hn] at T1
        obtain ⟨t, ht⟩ := page_strip (pg_le col p) hm (by omega) T1
        refine ⟨t, fun _ u v h1 h2 h3 => ?_⟩
        rw [← ht u v h1 h2 h3]
        unfold pg
        by_cases h4 : col u v = p
        · rw [ite_eq_left h4]; exact ⟨fun _ => rfl, fun _ => h4⟩
        · rw [ite_eq_right h4]; exact ⟨fun h5 => absurd h5 h4, fun h5 => by omega⟩
      · exact ⟨0, fun hp' => by omega⟩
    obtain ⟨t', ht'⟩ := Classical.axiomOfChoice h1
    obtain ⟨u, hu⟩ := Classical.axiomOfChoice (exists_edge (n := n) (by omega))
    obtain ⟨v, hv⟩ := Classical.axiomOfChoice hu
    have hs : ∀ (a b s : Nat), a % n = b % n → (a + s) % n = (b + s) % n := fun a b s h2 => by rw [Nat.add_mod, h2, ← Nat.add_mod]
    have hf : ∀ p, p < k → ∀ c, col (u c) (v c) = p ↔ (c + t' p) % n < m + 1 := by
      intro p hp c
      obtain ⟨a1, a2, a3, a4⟩ := hv c
      rw [ht' p hp _ _ a1 a2 a3, hs _ _ _ a4]
    obtain ⟨t, π, b1, b2, b3⟩ := consecutive_blocks hn hk (fun c => col (u c) (v c)) t' (fun c => hcol _ _) hf
    refine ⟨t, π, b1, b2, fun x y h2 h3 h4 => ?_⟩
    rw [← b3 (x + y)]
    exact ((hf _ (hcol x y) (x + y)).2 ((ht' _ (hcol x y) x y h2 h3 h4).1 rfl)).symm
  · rintro ⟨t, π, h1, h2, h3⟩
    rw [← rotd_crossings k n (by omega) (by omega) t]
    congr 1
    have hblk : ∀ x, x < n → blk k n x = x / (m + 1) := by
      intro x hx
      have h4 : x / (m + 1) < k := by rw [Nat.div_lt_iff_lt_mul (by omega), ← hn]; exact hx
      have h5 := Nat.div_add_mod x (m + 1)
      have h6 := Nat.mod_lt x (show 0 < m + 1 by omega)
      rw [blk_iff k n h4]
      have e1 : size k n (x / (m + 1)) = m + 1 := by rw [hn]; exact size_dvd (by omega) _
      have e2 : start k n (x / (m + 1)) = (m + 1) * (x / (m + 1)) := by
        unfold start
        rw [hn, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega : 0 < k), Nat.mul_comm, Nat.min_eq_right (Nat.zero_le _)]; rfl
      rw [e1, e2]; omega
    refine t4_congr fun a b c d hab hbc hcd hd => ?_
    have x1 := Nat.mod_lt (a + c + t) (show 0 < n by omega)
    have x2 := Nat.mod_lt (b + d + t) (show 0 < n by omega)
    rw [h3 a c (by omega) (by omega) (by omega), h3 b d (by omega) (by omega) hd]
    unfold rotd
    rw [hblk _ x1, hblk _ x2]
    have y1 : (a + c + t) % n / (m + 1) < k := by rw [Nat.div_lt_iff_lt_mul (by omega), ← hn]; exact x1
    have y2 : (b + d + t) % n / (m + 1) < k := by rw [Nat.div_lt_iff_lt_mul (by omega), ← hn]; exact x2
    by_cases h4 : (a + c + t) % n / (m + 1) = (b + d + t) % n / (m + 1)
    · rw [ite_eq_left h4, ite_eq_left (by rw [h4])]
    · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h2 _ _ y1 y2 h5)]

/-! ## Arbitrary positions of the vertices -/
theorem isCrossingNumber_iff {n k : Nat} (hk : 1 ≤ k) (D : BookDrawing n k) : IsCrossingNumber n k (crossings D) ↔ 24 * crossings D = Z24 k n := by
  have h1 := upper_bound n k hk
  have h2 := lower_bound hk D
  constructor
  · intro h
    have := h.2 (blockDrawing n k hk)
    omega
  · intro h
    refine ⟨⟨D, rfl⟩, fun D' => ?_⟩
    have := lower_bound hk D'
    omega
theorem strictMono_id {n : Nat} (φ : Nat → Nat) (h1 : ∀ i, i < n → φ i < n) (h2 : ∀ i j, i < j → j < n → φ i < φ j) : ∀ i, i < n → φ i = i := by
  have a1 : ∀ i, i < n → i ≤ φ i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih => intro h; have := ih (by omega); have := h2 i (i + 1) (by omega) h; omega
  have a2 : ∀ d i, i + d + 1 = n → φ i ≤ i := by
    intro d
    induction d with
    | zero => intro i h; have := h1 i (by omega); omega
    | succ d ih => intro i h; have := ih (i + 1) (by omega); have := h2 i (i + 1) (by omega) (by omega); omega
  intro i hi
  have := a1 i hi
  have := a2 (n - 1 - i) i (by omega)
  omega

/-- Let `k ≥ 2` be a divisor of `n` with `n ≥ 3 k`, and let `r i` be the number of vertices before the vertex `i` on the spine. A drawing of `K_n` on `k` pages has the least possible number of crossings
if and only if, up to edges between consecutive vertices on the circle, every page consists of `n / k` consecutive classes of parallel edges: there are a rotation `t` and a permutation `π` of the pages
such that the edge between `i` and `j` lies on the page `π p`, where `p` is the integer part of `((r i + r j + t) mod n) / (n / k)`. -/
theorem optimal_drawings {n k : Nat} (hk : 2 ≤ k) (hd : k ∣ n) (hn : 3 * k ≤ n) (D : BookDrawing n k) (r : Fin n → Fin n) (hr : ∀ i j, D.pos i < D.pos j ↔ r i < r j) :
    IsCrossingNumber n k (crossings D) ↔ ∃ (t : Nat) (π : Fin k → Fin k), (∀ p q, π p = π q → p = q) ∧
      ∀ i j p, (r i).val + 2 ≤ (r j).val → (r j).val + 2 ≤ (r i).val + n → ((r i).val + (r j).val + t) % n / (n / k) = p.val → D.page i j = π p := by
  obtain ⟨q, hq⟩ := hd
  have hq3 : 3 ≤ q := by
    rcases Nat.lt_or_ge q 3 with h | h
    · have : k * q ≤ k * 2 := Nat.mul_le_mul_left k (by omega)
      omega
    · exact h
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hnk : n / k = m + 1 := by rw [hq, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  obtain ⟨s, h1, h2⟩ := sorted (by omega) D.pos D.pos_inj
  -- `s` is the inverse of `r`
  have hrs : ∀ a, a < n → (r (s a)).val = a := strictMono_id (fun a => (r (s a)).val) (fun a _ => (r (s a)).isLt) fun a b hab hb => (hr _ _).1 ((h2 a b (by omega) hb).2 hab)
  have hsr : ∀ i, s (r i).val = i := by
    intro i
    have e : r (s (r i).val) = r i := Fin.ext (hrs _ (r i).isLt)
    refine D.pos_inj _ _ ?_
    have a1 := hr (s (r i).val) i
    have a2 := hr i (s (r i).val)
    rw [e] at a1 a2
    have a3 : ¬ r i < r i := Nat.lt_irrefl _
    omega
  rw [isCrossingNumber_iff (by omega) D, ordered D s h1 h2, hnk, ordered_unique hq hk (by omega) _ fun a b => (D.page (s a) (s b)).isLt]
  constructor
  · rintro ⟨t, π, b1, b2, b3⟩
    refine ⟨t, fun p => ⟨π p.val, b1 _⟩, fun p p' h => Fin.ext (b2 _ _ p.isLt p'.isLt (congrArg Fin.val h)), fun i j p h3 h4 h5 => Fin.ext ?_⟩
    have := b3 _ _ h3 h4 (r j).isLt
    rw [hsr, hsr, h5] at this
    exact this
  · rintro ⟨t, π, b2, b3⟩
    have hlt : ∀ u v, (u + v + t) % n / (m + 1) < k := fun u v => by rw [Nat.div_lt_iff_lt_mul (by omega), ← hq]; exact Nat.mod_lt _ (by omega)
    refine ⟨t, fun x => if hx : x < k then (π ⟨x, hx⟩).val else 0, fun j => ?_, fun i j hi hj h => ?_, fun u v h3 h4 h5 => ?_⟩
    · show (if hx : j < k then (π ⟨j, hx⟩).val else 0) < k
      split
      · exact (π _).isLt
      · omega
    · have h' : (if hx : i < k then (π ⟨i, hx⟩).val else 0) = (if hx : j < k then (π ⟨j, hx⟩).val else 0) := h
      rw [dite_eq_left hi, dite_eq_left hj] at h'
      exact congrArg Fin.val (b2 _ _ (Fin.ext h'))
    · show (D.page (s u) (s v)).val = if hx : (u + v + t) % n / (m + 1) < k then (π ⟨(u + v + t) % n / (m + 1), hx⟩).val else 0
      rw [dite_eq_left (hlt u v)]
      refine congrArg Fin.val (b3 (s u) (s v) ⟨_, hlt u v⟩ ?_ ?_ ?_)
      · rw [hrs u (by omega), hrs v h5]; exact h3
      · rw [hrs u (by omega), hrs v h5]; exact h4
      · rw [hrs u (by omega), hrs v h5]
end KPageCrossing
