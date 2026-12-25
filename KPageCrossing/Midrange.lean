import KPageCrossing.Table
/-! One page: every graph has at least about `0.23 e³ / n²` crossings. The kernel checks the table, everything else follows from `table_ordered`. -/
namespace KPageCrossing

/-! ## Checking a list of numbers -/
/-- the entry `i` of a list -/
noncomputable def nth (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l
noncomputable def rowOk (a i : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun x _ ih b => Bool.rec false (ih (Nat.add b i)) (Nat.ble (Nat.add a x) b)) l
/-- `l i + l k ≤ (s + i) (s + k) + c` for all entries -/
noncomputable def allOk (l : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun x l ih i c => Bool.rec false (ih (Nat.succ i) c) (rowOk x i (x :: l) (Nat.add (Nat.mul i i) c))) l
theorem rowOk_spec (a i : Nat) : ∀ (l : List Nat) (b : Nat), rowOk a i l b = true → ∀ k, k < l.length → a + nth l k ≤ b + k * i
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | x :: l, b, h, k, hk => by
    have h1 : (Bool.rec false (rowOk a i l (b + i)) (Nat.ble (a + x) b) : Bool) = true := h
    cases h2 : Nat.ble (a + x) b with
    | false => rw [h2] at h1; exact absurd h1 Bool.false_ne_true
    | true =>
      rw [h2] at h1
      cases k with
      | zero => have := Nat.le_of_ble_eq_true h2; show a + x ≤ b + 0 * i; omega
      | succ k =>
        have := rowOk_spec a i l (b + i) h1 k (Nat.lt_of_succ_lt_succ hk)
        show a + nth l k ≤ b + (k + 1) * i
        rw [Nat.succ_mul]; omega
theorem allOk_spec : ∀ (l : List Nat) (s c : Nat), allOk l s c = true → ∀ i k, i ≤ k → k < l.length → nth l i + nth l k ≤ (s + i) * (s + k) + c
  | [], _, _, _, _, k, _, hk => absurd hk (Nat.not_lt_zero k)
  | x :: l, s, c, h, i, k, hik, hk => by
    have h1 : (Bool.rec false (allOk l (s + 1) c) (rowOk x s (x :: l) (s * s + c)) : Bool) = true := h
    cases h2 : rowOk x s (x :: l) (s * s + c) with
    | false => rw [h2] at h1; exact absurd h1 Bool.false_ne_true
    | true =>
      rw [h2] at h1
      cases i with
      | zero =>
        have := rowOk_spec x s (x :: l) _ h2 k hk
        show x + nth (x :: l) k ≤ (s + 0) * (s + k) + c
        have e : (s + 0) * (s + k) = s * s + k * s := by grind
        omega
      | succ i =>
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have := allOk_spec l (s + 1) c h1 i k (by omega) (Nat.lt_of_succ_lt_succ hk)
        show nth l i + nth l k ≤ (s + (i + 1)) * (s + (k + 1)) + c
        rw [show s + (i + 1) = s + 1 + i by omega, show s + (k + 1) = s + 1 + k by omega]; exact this

/-- a function on all natural numbers: behind the last entry it is constant -/
noncomputable def ext (l : List Nat) (i : Nat) : Nat := nth l (min i 330)
theorem ext_pair (l : List Nat) (c : Nat) (hl : l.length = 331) (h : allOk l 0 c = true) (i k : Nat) : ext l i + ext l k ≤ i * k + c := by
  have h1 : ∀ i k, i ≤ k → ext l i + ext l k ≤ i * k + c := fun i k hik => by
    have a1 := allOk_spec l 0 c h (min i 330) (min k 330) (by omega) (by omega)
    have a2 : min i 330 * min k 330 ≤ i * k := Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    rw [Nat.zero_add, Nat.zero_add] at a1
    exact Nat.le_trans a1 (Nat.add_le_add_right a2 c)
  rcases Nat.le_total i k with hik | hik
  · exact h1 i k hik
  · have := h1 k i hik
    rw [Nat.mul_comm] at this; omega
theorem ext_mono (l : List Nat) (h : ∀ i, i < 330 → nth l i ≤ nth l (i + 1)) (i k : Nat) (hik : i ≤ k) : ext l i ≤ ext l k := by
  have h1 : ∀ d i, i + d ≤ 330 → nth l i ≤ nth l (i + d) := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih => intro i hi; exact Nat.le_trans (ih i (by omega)) (h (i + d) (by omega))
  have := h1 (min k 330 - min i 330) (min i 330) (by omega)
  rw [show min i 330 + (min k 330 - min i 330) = min k 330 by omega] at this
  exact this

/-! ## The table -/
/-- the numbers for the pairs of vertices with a small distance, in three strips -/
noncomputable def tV (m i : Nat) : Nat := if m < 14 then ext tabV1 i else if m < 28 then ext tabV2 i else ext tabV3 i
def tV0 (m : Nat) : Nat := if m < 14 then 22024 else if m < 28 then 7475 else 2581
set_option maxRecDepth 100000
theorem tab_sums : ∀ i, i < 331 → nth tabS1 i = nth tabH i + nth tabV1 i ∧ nth tabS2 i = nth tabH i + nth tabV2 i ∧ nth tabS3 i = nth tabH i + nth tabV3 i := by decide +kernel
theorem tab_mono : ∀ i, i < 330 → nth tabV1 i ≤ nth tabV1 (i + 1) ∧ nth tabV2 i ≤ nth tabV2 (i + 1) ∧ nth tabV3 i ≤ nth tabV3 (i + 1) := by decide +kernel
theorem okH : allOk tabH 0 (2 * 6144) = true := by decide +kernel
theorem okV1 : allOk tabV1 0 (2 * 22024) = true := by decide +kernel
theorem okV2 : allOk tabV2 0 (2 * 7475) = true := by decide +kernel
theorem okV3 : allOk tabV3 0 (2 * 2581) = true := by decide +kernel
theorem okS1 : allOk tabS1 0 (2 * 6144 + 2 * 22024) = true := by decide +kernel
theorem okS2 : allOk tabS2 0 (2 * 6144 + 2 * 7475) = true := by decide +kernel
theorem okS3 : allOk tabS3 0 (2 * 6144 + 2 * 2581) = true := by decide +kernel
theorem len_all : tabH.length = 331 ∧ tabV1.length = 331 ∧ tabV2.length = 331 ∧ tabV3.length = 331 ∧ tabS1.length = 331 ∧ tabS2.length = 331 ∧ tabS3.length = 331 := by decide +kernel
theorem tV_zero (m : Nat) : tV m 0 = 0 := by
  unfold tV; split
  · rfl
  · split <;> rfl
theorem tV_mono (m i k : Nat) (h : i ≤ k) : tV m i ≤ tV m k := by
  unfold tV; split
  · exact ext_mono _ (fun i hi => (tab_mono i hi).1) i k h
  · split
    · exact ext_mono _ (fun i hi => (tab_mono i hi).2.1) i k h
    · exact ext_mono _ (fun i hi => (tab_mono i hi).2.2) i k h
theorem tV_pair (m i k : Nat) : tV m i + tV m k ≤ 1 * (i * k) + 2 * tV0 m := by
  unfold tV tV0; rw [Nat.one_mul]; split
  · exact ext_pair _ _ len_all.2.1 okV1 i k
  · split
    · exact ext_pair _ _ len_all.2.2.1 okV2 i k
    · exact ext_pair _ _ len_all.2.2.2.1 okV3 i k
theorem tS_pair (m i k : Nat) : ext tabH i + ext tabH k + (tV m i + tV m k) ≤ 1 * (i * k) + 2 * 6144 + 2 * tV0 m := by
  have hi := tab_sums (min i 330) (by omega)
  have hk := tab_sums (min k 330) (by omega)
  unfold tV tV0; rw [Nat.one_mul]; split
  · have := ext_pair _ _ len_all.2.2.2.2.1 okS1 i k
    unfold ext at this ⊢; omega
  · split
    · have := ext_pair _ _ len_all.2.2.2.2.2.1 okS2 i k
      unfold ext at this ⊢; omega
    · have := ext_pair _ _ len_all.2.2.2.2.2.2 okS3 i k
      unfold ext at this ⊢; omega

/-! ## The sum of the table entries for one vertex -/
/-- the sum for a vertex whose number of neighbours lies in block `c` -/
noncomputable def tG (c : Nat) : Nat := sumN c (ext tabH) + sumN 46 fun m => tV m (c - m - 1)
theorem telescope (W : Nat → Nat) (c s : Nat) : ∀ l, (sumN l fun m => W (c + 1 - (s + m) - 1)) + W (c - (s + l)) = (sumN l fun m => W (c - (s + m) - 1)) + W (c - s)
  | 0 => rfl
  | l + 1 => by
    have ih := telescope W c s l
    simp only [sumN]
    rw [show c + 1 - (s + l) - 1 = c - (s + l) by omega, show c - (s + (l + 1)) = c - (s + l) - 1 by omega]
    omega
theorem strips (c : Nat) : (sumN 46 fun m => tV m (c - m - 1)) =
    (sumN 14 fun m => ext tabV1 (c - (0 + m) - 1)) + (sumN 14 fun m => ext tabV2 (c - (14 + m) - 1)) + sumN 18 fun m => ext tabV3 (c - (28 + m) - 1) := by
  have h1 := sumN_split (fun m => tV m (c - m - 1)) 14 32
  have h2 := sumN_split (fun m => tV (14 + m) (c - (14 + m) - 1)) 14 18
  rw [show 14 + 32 = 46 from rfl] at h1
  rw [show 14 + 18 = 32 from rfl] at h2
  have e1 : (sumN 14 fun m => tV m (c - m - 1)) = sumN 14 fun m => ext tabV1 (c - (0 + m) - 1) := sumN_congr fun m hm => by
    unfold tV; rw [ite_eq_left hm, Nat.zero_add]
  have e2 : (sumN 14 fun m => tV (14 + m) (c - (14 + m) - 1)) = sumN 14 fun m => ext tabV2 (c - (14 + m) - 1) := sumN_congr fun m hm => by
    unfold tV; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have e3 : (sumN 18 fun m => tV (14 + (14 + m)) (c - (14 + (14 + m)) - 1)) = sumN 18 fun m => ext tabV3 (c - (28 + m) - 1) := sumN_congr fun m hm => by
    unfold tV; rw [ite_eq_right (by omega), ite_eq_right (by omega), show 14 + (14 + m) = 28 + m by omega]
  rw [h1, h2, e1, e2, e3, Nat.add_assoc]
theorem tG_step (c : Nat) : tG (c + 1) + (ext tabV1 (c - 14) + ext tabV2 (c - 28) + ext tabV3 (c - 46)) = tG c + ext tabH c + (ext tabV1 c + ext tabV2 (c - 14) + ext tabV3 (c - 28)) := by
  unfold tG
  rw [strips, strips]
  have h1 := telescope (ext tabV1) c 0 14
  have h2 := telescope (ext tabV2) c 14 14
  have h3 := telescope (ext tabV3) c 28 18
  rw [show c - (0 + 14) = c - 14 by omega, Nat.sub_zero] at h1
  rw [show c - (14 + 14) = c - 28 by omega] at h2
  rw [show c - (28 + 18) = c - 46 by omega] at h3
  simp only [sumN] at h1 h2 h3 ⊢
  omega
/-- the check of `12288 c ≤ tG c + 86787` for `f` consecutive values of `c` -/
noncomputable def gOk (f : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun _ ih c G =>
    Bool.rec false (ih (Nat.succ c) (Nat.sub (Nat.add G (Nat.add (ext tabH c) (Nat.add (ext tabV1 c) (Nat.add (ext tabV2 (Nat.sub c 14)) (ext tabV3 (Nat.sub c 28))))))
      (Nat.add (ext tabV1 (Nat.sub c 14)) (Nat.add (ext tabV2 (Nat.sub c 28)) (ext tabV3 (Nat.sub c 46)))))) (Nat.ble (Nat.mul 12288 c) (Nat.add G 86787))) f
theorem gOk_spec : ∀ f c, gOk f c (tG c) = true → ∀ d, d < f → 12288 * (c + d) ≤ tG (c + d) + 86787
  | 0, _, _, d, hd => absurd hd (Nat.not_lt_zero d)
  | f + 1, c, h, d, hd => by
    have h1 : (Bool.rec false (gOk f (c + 1) (tG c + (ext tabH c + (ext tabV1 c + (ext tabV2 (c - 14) + ext tabV3 (c - 28)))) -
      (ext tabV1 (c - 14) + (ext tabV2 (c - 28) + ext tabV3 (c - 46))))) (Nat.ble (12288 * c) (tG c + 86787)) : Bool) = true := h
    have h3 : tG c + (ext tabH c + (ext tabV1 c + (ext tabV2 (c - 14) + ext tabV3 (c - 28)))) - (ext tabV1 (c - 14) + (ext tabV2 (c - 28) + ext tabV3 (c - 46))) = tG (c + 1) := by
      have := tG_step c; omega
    rw [h3] at h1
    cases h2 : Nat.ble (12288 * c) (tG c + 86787) with
    | false => rw [h2] at h1; exact absurd h1 Bool.false_ne_true
    | true =>
      rw [h2] at h1
      cases d with
      | zero => exact Nat.le_of_ble_eq_true h2
      | succ d =>
        have := gOk_spec f (c + 1) h1 d (by omega)
        rw [show c + (d + 1) = c + 1 + d by omega]; exact this
theorem tG_zero : tG 0 = 0 := by
  unfold tG
  rw [sumN_congr (n := 46) (G := fun _ => 0) fun m _ => by rw [show 0 - m - 1 = 0 by omega, tV_zero], sumN_zero]; rfl
theorem gOk_all : gOk 378 0 0 = true := by decide +kernel
theorem last_entry : nth tabH 330 = 12288 := by decide +kernel
theorem tG_bound : ∀ c, 12288 * c ≤ sumN c (ext tabH) + (sumN 46 fun m => tV m (c - m - 1)) + 86787 := by
  intro c
  show 12288 * c ≤ tG c + 86787
  rcases Nat.lt_or_ge c 378 with h | h
  · have := gOk_spec 378 0 (by rw [tG_zero]; exact gOk_all) c h
    rw [Nat.zero_add] at this; exact this
  · obtain ⟨d, rfl⟩ : ∃ d, c = 377 + d := ⟨c - 377, by omega⟩
    clear h
    induction d with
    | zero => exact gOk_spec 378 0 (by rw [tG_zero]; exact gOk_all) 377 (by omega)
    | succ d ih =>
      have h1 := tG_step (377 + d)
      have h2 : ext tabH (377 + d) = 12288 := by unfold ext; rw [show min (377 + d) 330 = 330 by omega]; exact last_entry
      have h3 := ext_mono tabV1 (fun i hi => (tab_mono i hi).1) (377 + d - 14) (377 + d) (by omega)
      have h4 := ext_mono tabV2 (fun i hi => (tab_mono i hi).2.1) (377 + d - 28) (377 + d - 14) (by omega)
      have h5 := ext_mono tabV3 (fun i hi => (tab_mono i hi).2.2) (377 + d - 46) (377 + d - 28) (by omega)
      show 12288 * (377 + d + 1) ≤ tG (377 + d + 1) + 86787
      omega

/-! ## The bound for all graphs -/
theorem table_page {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n t : Nat) : t * t * (12288 * t2 n g) ≤ X g n + t * t * t * (1092462 * n) := by
  rcases Nat.eq_zero_or_pos t with h | ht
  · subst h; simp
  · have h1 := table_ordered hg n (ext tabH) tV tV0 1 6144 12288 86787 46 tV_zero tV_mono
      (fun i k => by rw [Nat.one_mul]; exact ext_pair _ _ len_all.1 okH i k) (fun m i k _ => tV_pair m i k) (fun m i k _ => tS_pair m i k) tG_bound ht
    rw [show 2 * 86787 + 2 * sumN 46 tV0 = 1092462 from rfl, Nat.one_mul] at h1
    have e1 : t * t * (2 * 12288 * t2 n g) = t * t * (12288 * t2 n g) + t * t * (2 * 6144 * t2 n g) := by grind
    omega
/-- the best choice of `t` -/
theorem choose_t (A B n e x : Nat) (hn : 0 < n) (hB : 0 < B) (h : ∀ t, t * t * (A * e) ≤ x + t * t * t * (B * n)) :
    4 * (A * A * A) * (e * e * e) ≤ 27 * (B * B) * (n * n) * (x + A * e) := by
  have hM : 0 < 3 * (B * n) := Nat.mul_pos (by omega) (Nat.mul_pos hB hn)
  obtain ⟨M, hM'⟩ : ∃ M, M = 3 * (B * n) := ⟨_, rfl⟩
  obtain ⟨t, r, hr, hE⟩ : ∃ t r, r < M ∧ 2 * (A * e) = M * t + r := ⟨2 * (A * e) / M, 2 * (A * e) % M, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  have h1 := h t
  have h2 : t * t * t * M + 3 * (t * t * r) ≤ 6 * x := by
    have e1 : 6 * (t * t * (A * e)) = 3 * (t * t * (M * t + r)) := by rw [← hE]; grind
    have e2 : 3 * (t * t * (M * t + r)) = 3 * (t * t * t * M) + 3 * (t * t * r) := by grind
    have e3 : 6 * (t * t * t * (B * n)) = 2 * (t * t * t * M) := by rw [hM']; grind
    omega
  have h3 := Nat.mul_le_mul_left (M * M) h2
  have h4 : r * r ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have h5 := Nat.mul_le_mul_left (M * t) h4
  have h6 := Nat.mul_le_mul_left r h4
  have e4 : (M * t + r) * (M * t + r) * (M * t + r) = M * M * (t * t * t * M + 3 * (t * t * r)) + 3 * (M * t * (r * r)) + r * (r * r) := by grind
  have e5 : 3 * (M * M * (M * t + r)) = 3 * (M * t * (M * M)) + 3 * (r * (M * M)) := by grind
  have h7 : (M * t + r) * (M * t + r) * (M * t + r) ≤ M * M * (6 * x) + 3 * (M * M * (M * t + r)) := by omega
  rw [← hE, hM'] at h7
  have e6 : 2 * (A * e) * (2 * (A * e)) * (2 * (A * e)) = 2 * (4 * (A * A * A) * (e * e * e)) := by grind
  have e7 : 3 * (B * n) * (3 * (B * n)) * (6 * x) + 3 * (3 * (B * n) * (3 * (B * n)) * (2 * (A * e))) = 2 * (27 * (B * B) * (n * n) * (x + A * e)) := by grind
  omega
theorem midrange_ordered {g : Nat → Nat → Nat} (hg : ∀ a b, g a b ≤ 1) (n : Nat) (hn : 0 < n) :
    23 * (t2 n g * t2 n g * t2 n g) ≤ 100 * (n * n) * (X g n + 12288 * t2 n g) := by
  have h1 := choose_t 12288 1092462 n (t2 n g) (X g n) hn (by decide) fun t => table_page hg n t
  generalize t2 n g * t2 n g * t2 n g = u at *
  have e1 : 27 * (1092462 * 1092462) * (n * n) * (X g n + 12288 * t2 n g) = 27 * (1092462 * 1092462) * (n * n * (X g n + 12288 * t2 n g)) := Nat.mul_assoc _ _ _
  rw [Nat.mul_assoc 100]
  rw [e1] at h1
  generalize n * n * (X g n + 12288 * t2 n g) = v at *
  omega
/-- Every drawing on one page of a graph with `n` vertices and `e` edges has at least `0.23 e³ / n² - 12288 e` crossings. -/
theorem one_page_midrange {n : Nat} (D : GraphDrawing n 1) : 23 * (D.edges * D.edges * D.edges) ≤ 100 * (n * n) * (D.crossings + 12288 * D.edges) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : D.edges = 0 := rfl
    rw [this]; simp
  · obtain ⟨s, h1, h2⟩ := sorted h0 D.pos D.pos_inj
    rw [ordered_edges D s h1 h2, ordered_crossings D s h1 h2, TG_pages]
    generalize hcol : (fun a b => code (D.page (s a) (s b))) = col at *
    have e1 : E col 1 n = t2 n (pg col 0) := by
      unfold E pg
      refine t2_congr fun a b _ _ => ?_
      by_cases h : col a b = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    have e2 : (sumN 1 fun p => X (pg col p) n) = X (pg col 0) n := Nat.zero_add _
    rw [e1, e2]
    exact midrange_ordered (pg_le col 0) n h0
end KPageCrossing
