import KPageCrossing.GrowUpper
import KPageCrossing.Divided
/-! Many optimal drawings: `r` classes can be divided arbitrarily between two pages, independently of each other. Here `r` is the distance from `n` to the nearest multiple of `k`. -/
namespace KPageCrossing

/-- the number of additional classes on the page `p`: the first `2 r` pages have `m + 1`, `m`, `m + 1`, `m`, … classes, and all other pages have `m + δ` classes -/
def ept (r δ p : Nat) : Nat := if p < 2 * r then (p + 1) % 2 else δ
/-- the first class on the page `p` -/
def stt (m r δ : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => stt m r δ p + m + ept r δ p
theorem stt_eq (m r δ : Nat) : ∀ p, stt m r δ p = p * m + if p ≤ 2 * r then (p + 1) / 2 else r + (p - 2 * r) * δ
  | 0 => by simp [stt]
  | p + 1 => by
    have ih := stt_eq m r δ p
    unfold stt ept
    rw [ih, Nat.succ_mul p m]
    rcases (by omega : p < 2 * r ∨ p = 2 * r ∨ 2 * r < p) with h | h | h
    · rw [ite_eq_left (show p ≤ 2 * r by omega), ite_eq_left h, ite_eq_left (show p + 1 ≤ 2 * r by omega)]; omega
    · subst h
      rw [ite_eq_left (Nat.le_refl _), ite_eq_right (Nat.lt_irrefl _), ite_eq_right (show ¬ 2 * r + 1 ≤ 2 * r by omega), show 2 * r + 1 - 2 * r = 1 by omega]; omega
    · rw [ite_eq_right (show ¬ p ≤ 2 * r by omega), ite_eq_right (show ¬ p < 2 * r by omega), ite_eq_right (show ¬ p + 1 ≤ 2 * r by omega), show p + 1 - 2 * r = p - 2 * r + 1 by omega, Nat.succ_mul (p - 2 * r) δ]; omega
theorem stt_mono (m r δ : Nat) {p q : Nat} (h : p ≤ q) : stt m r δ p ≤ stt m r δ q := by
  induction q, h using le_induction with
  | base => exact Nat.le_refl _
  | succ q _ ih => show stt m r δ p ≤ stt m r δ q + m + ept r δ q; omega

/-- the largest number `j < J` with `A j ≤ x` -/
def blkf (A : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | J + 1, x => if A J ≤ x then J else blkf A J x
theorem blkf_spec {A : Nat → Nat} {x : Nat} (h0 : A 0 ≤ x) : ∀ {J : Nat}, 0 < J → blkf A J x < J ∧ A (blkf A J x) ≤ x ∧ ∀ j, blkf A J x < j → j < J → x < A j
  | 0, h => absurd h (Nat.lt_irrefl _)
  | J + 1, _ => by
    unfold blkf
    by_cases h1 : A J ≤ x
    · rw [ite_eq_left h1]; exact ⟨Nat.lt_succ_self _, h1, fun j h2 h3 => by omega⟩
    · rw [ite_eq_right h1]
      have hJ : 0 < J := by
        rcases Nat.eq_zero_or_pos J with h | h
        · subst h; exact absurd h0 h1
        · exact h
      obtain ⟨h2, h3, h4⟩ := blkf_spec h0 hJ
      refine ⟨by omega, h3, fun j h5 h6 => ?_⟩
      rcases Nat.lt_or_ge j J with h7 | h7
      · exact h4 j h5 h7
      · rw [show j = J by omega]; omega

/-- the length of the diagonal `i, j`, seen from its class `(i + j) % n` -/
def lenc (n i j : Nat) : Nat := if i + j < n then max i j - min i j else n - (max i j - min i j)
theorem lenc_symm (n i j : Nat) : lenc n i j = lenc n j i := by unfold lenc; rw [Nat.add_comm, Nat.max_comm, Nat.min_comm]
theorem exists_lenc {n c l : Nat} (h1 : c < n) (h2 : 2 ≤ l) (h3 : l + 2 ≤ n) (h4 : (c + l) % 2 = 0) : ∃ i j, i + 2 ≤ j ∧ j < n ∧ j + 2 ≤ i + n ∧ (i + j) % n = c ∧ lenc n i j = l := by
  rcases Nat.lt_or_ge c l with h5 | h5
  · refine ⟨(c + l) / 2, (c + 2 * n - l) / 2, by omega, by omega, by omega, ?_, ?_⟩
    · rw [show (c + l) / 2 + (c + 2 * n - l) / 2 = c + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · unfold lenc
      rw [ite_eq_right (by omega)]; omega
  · refine ⟨(c - l) / 2, (c + l) / 2, by omega, by omega, by omega, ?_, ?_⟩
    · rw [show (c - l) / 2 + (c + l) / 2 = c by omega, Nat.mod_eq_of_lt h1]
    · unfold lenc
      rw [ite_eq_left (by omega)]; omega

section
variable (n k m r δ x : Nat)
/-- the bit of `x` that belongs to the diagonal with the length `l` of the class that is divided between the pages `p` and `p + 1` -/
def bitx (p l : Nat) : Bool := decide ((l - 2) / 2 < (n - 3) / 2) && x.testBit (p / 2 * ((n - 3) / 2) + (l - 2) / 2)
/-- the page of a diagonal with the class `c` and the length `l` -/
def pgx (c l : Nat) : Nat :=
  if blkf (stt m r δ) k c < 2 * r ∧ blkf (stt m r δ) k c % 2 = 0 ∧ c = stt m r δ (blkf (stt m r δ) k c) + m ∧ bitx n x (blkf (stt m r δ) k c) l = true then blkf (stt m r δ) k c + 1 else blkf (stt m r δ) k c
end

section
variable {n k m r δ : Nat} (hS : stt m r δ k = n) (hk : 1 ≤ k) (x : Nat)
include hS hk
theorem pgx_spec {c : Nat} (hc : c < n) : blkf (stt m r δ) k c < k ∧ stt m r δ (blkf (stt m r δ) k c) ≤ c ∧ c < stt m r δ (blkf (stt m r δ) k c + 1) := by
  obtain ⟨h1, h2, h3⟩ := blkf_spec (A := stt m r δ) (x := c) (Nat.zero_le _) hk
  refine ⟨h1, h2, ?_⟩
  rcases Nat.lt_or_ge (blkf (stt m r δ) k c + 1) k with h4 | h4
  · exact h3 _ (Nat.lt_succ_self _) h4
  · rw [show blkf (stt m r δ) k c + 1 = k by omega, hS]; exact hc
theorem pgx_blk {c p : Nat} (hp : p < k) (h1 : stt m r δ p ≤ c) (h2 : c < stt m r δ (p + 1)) : blkf (stt m r δ) k c = p := by
  have h3 : c < n := Nat.lt_of_lt_of_le h2 (hS ▸ stt_mono m r δ hp)
  obtain ⟨a1, a2, a3⟩ := pgx_spec hS hk h3
  rcases Nat.lt_trichotomy (blkf (stt m r δ) k c) p with h4 | h4 | h4
  · have := stt_mono m r δ (show blkf (stt m r δ) k c + 1 ≤ p from h4); omega
  · exact h4
  · have := stt_mono m r δ (show p + 1 ≤ blkf (stt m r δ) k c from h4); omega
theorem pgx_lt (hr : 2 * r ≤ k) {c l : Nat} (hc : c < n) : pgx n k m r δ x c l < k := by
  obtain ⟨a1, a2, a3⟩ := pgx_spec hS hk hc
  unfold pgx
  split <;> omega
/-- the first `m` classes of a page -/
theorem pgx_whole {c l p : Nat} (hp : p < k) (h1 : stt m r δ p ≤ c) (h2 : c < stt m r δ p + m) : pgx n k m r δ x c l = p := by
  have h3 : stt m r δ (p + 1) = stt m r δ p + m + ept r δ p := rfl
  have h4 := pgx_blk hS hk hp h1 (by omega)
  unfold pgx
  rw [h4, ite_eq_right (by omega)]
/-- the class that is divided between the pages `p` and `p + 1` -/
theorem pgx_divided (hr : 2 * r ≤ k) {l p : Nat} (hp : p < 2 * r) (hp2 : p % 2 = 0) : pgx n k m r δ x (stt m r δ p + m) l = if bitx n x p l = true then p + 1 else p := by
  have h3 : stt m r δ (p + 1) = stt m r δ p + m + ept r δ p := rfl
  have h5 : ept r δ p = 1 := by unfold ept; rw [ite_eq_left hp]; omega
  have h4 := pgx_blk hS hk (p := p) (c := stt m r δ p + m) (by omega) (by omega) (by omega)
  unfold pgx
  rw [h4]
  by_cases h6 : bitx n x p l = true
  · rw [ite_eq_left ⟨hp, hp2, rfl, h6⟩, ite_eq_left h6]
  · rw [ite_eq_right fun h => h6 h.2.2.2, ite_eq_right h6]
/-- the classes of a page -/
theorem pgx_eq {c l p : Nat} (hc : c < n) (h : pgx n k m r δ x c l = p) : (stt m r δ p ≤ c ∧ c < stt m r δ (p + 1)) ∨ (p < 2 * r ∧ p % 2 = 1 ∧ c + 1 = stt m r δ p) := by
  obtain ⟨a1, a2, a3⟩ := pgx_spec hS hk hc
  unfold pgx at h
  split at h
  · rename_i h1
    right
    have h3 : stt m r δ (blkf (stt m r δ) k c + 1) = stt m r δ (blkf (stt m r δ) k c) + m + ept r δ (blkf (stt m r δ) k c) := rfl
    have h5 : ept r δ (blkf (stt m r δ) k c) = 1 := by unfold ept; rw [ite_eq_left h1.1]; omega
    rw [← h]
    omega
  · left; rw [← h]; exact ⟨a2, a3⟩
end

/-- the drawing that belongs to `x`, where the first page begins with the class `n - τ` -/
def split {n k m r δ : Nat} (hS : stt m r δ k = n) (hk : 1 ≤ k) (hr : 2 * r ≤ k) (h0 : 0 < n) (τ x : Nat) : BookDrawing n k where
  pos i := i.val
  pos_inj i j h := Fin.ext h
  page i j := ⟨pgx n k m r δ x ((i.val + j.val + τ) % n) (lenc n i.val j.val), pgx_lt hS hk x hr (Nat.mod_lt _ h0)⟩
  page_symm i j := Fin.ext (by show pgx n k m r δ x ((i.val + j.val + τ) % n) (lenc n i.val j.val) = pgx n k m r δ x ((j.val + i.val + τ) % n) (lenc n j.val i.val); rw [Nat.add_comm i.val, lenc_symm])

section
variable {n k m r δ : Nat} (hS : stt m r δ k = n) (hk : 2 ≤ k) (hr : 2 * r ≤ k) (hδ : δ ≤ 1) (hm : 2 ≤ m) (hmn : m = (n - 1) / k) (hkn : k < n) (h0 : 0 < n)
include hk hδ hm hmn hkn
theorem split_optimal (τ x : Nat) : IsCrossingNumber n k (crossings (split hS (by omega) hr h0 τ x)) := by
  have hk1 : 1 ≤ k := by omega
  have step : ∀ p, stt m r δ (p + 1) = stt m r δ p + m + ept r δ p := fun p => rfl
  have ep1 : ∀ p, ept r δ p ≤ 1 := fun p => by unfold ept; split <;> omega
  have bound : ∀ {p}, p < k → stt m r δ p + m + ept r δ p ≤ n := fun {p} hp => by rw [← step, ← hS]; exact stt_mono m r δ hp
  -- the position of a class after a shift
  have sh : ∀ (i j : Fin n) {p : Nat}, p < k → ((i.val + j.val + (τ + (n - stt m r δ p + 1))) % n = 0 ∧ ((i.val + j.val + τ) % n + 1 = stt m r δ p ∨ (stt m r δ p = 0 ∧ (i.val + j.val + τ) % n + 1 = n))) ∨
      (stt m r δ p ≤ (i.val + j.val + τ) % n ∧ (i.val + j.val + (τ + (n - stt m r δ p + 1))) % n = (i.val + j.val + τ) % n - stt m r δ p + 1) ∨ ((i.val + j.val + τ) % n + 1 < stt m r δ p ∧ (i.val + j.val + (τ + (n - stt m r δ p + 1))) % n = n - stt m r δ p + (i.val + j.val + τ) % n + 1) := by
    intro i j p hp
    have b := bound hp
    have hc := Nat.mod_lt (i.val + j.val + τ) h0
    rw [← Nat.add_assoc, ← Nat.mod_add_mod]
    generalize (i.val + j.val + τ) % n = c at *
    rcases Nat.lt_or_ge c (stt m r δ p) with h1 | h1
    · rcases Nat.eq_or_lt_of_le (show c + 1 ≤ stt m r δ p from h1) with h2 | h2
      · left
        exact ⟨by rw [show c + (n - stt m r δ p + 1) = n by omega, Nat.mod_self], Or.inl h2⟩
      · right; right
        exact ⟨h2, by rw [show c + (n - stt m r δ p + 1) = n - stt m r δ p + c + 1 by omega, Nat.mod_eq_of_lt (by omega)]⟩
    · rcases (by omega : c - stt m r δ p + 1 = n ∨ c - stt m r δ p + 1 < n) with h2 | h2
      · left
        exact ⟨by rw [show c + (n - stt m r δ p + 1) = n + n by omega, Nat.add_mod_right, Nat.mod_self], Or.inr ⟨by omega, by omega⟩⟩
      · right; left
        exact ⟨h1, by rw [show c + (n - stt m r δ p + 1) = c - stt m r δ p + 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]⟩
  refine (optimal_drawings_divided hk hkn hmn (split hS hk1 hr h0 τ x) (fun _ => rfl) (fun p => τ + (n - stt m r δ p.val + 1)) (fun _ => m) (fun _ => Or.inl rfl) (fun i j p _ _ h1 h2 => ?_) fun i j p _ _ h1 h2 => ?_).2 fun p i i' j j' h1 h2 h3 h4 => ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
  · -- the whole classes of a page
    have b := bound p.isLt
    refine Fin.ext (pgx_whole hS hk1 x p.isLt ?_ ?_)
    · rcases sh i j p.isLt with h3 | h3 | h3 <;> omega
    · rcases sh i j p.isLt with h3 | h3 | h3 <;> omega
  · -- the other pages
    have h3 : pgx n k m r δ x ((i.val + j.val + τ) % n) (lenc n i.val j.val) = p.val := congrArg Fin.val h2
    have b := step p.val
    have b1 := ep1 p.val
    rcases pgx_eq hS hk1 x (Nat.mod_lt _ h0) h3 with h4 | h4
    · rcases sh i j p.isLt with h5 | h5 | h5 <;> omega
    · rcases sh i j p.isLt with h5 | h5 | h5 <;> omega
  · -- the two classes next to the whole classes
    have key : ∀ i j i' j' : Fin n, (i.val + j.val + (τ + (n - stt m r δ p.val + 1))) % n = 0 → (i'.val + j'.val + (τ + (n - stt m r δ p.val + 1))) % n = m + 1 → (split hS hk1 hr h0 τ x).page i j = p → (split hS hk1 hr h0 τ x).page i' j' = p → False := by
      intro i j i' j' e1 e2 e3 e4
      have e3 : pgx n k m r δ x ((i.val + j.val + τ) % n) (lenc n i.val j.val) = p.val := congrArg Fin.val e3
      have e4 : pgx n k m r δ x ((i'.val + j'.val + τ) % n) (lenc n i'.val j'.val) = p.val := congrArg Fin.val e4
      have b := step p.val
      have b1 := ep1 p.val
      have b2 := bound p.isLt
      -- the first page
      have b4 : stt m r δ p.val = 0 → stt m r δ (p.val + 1) + m ≤ n := fun h => by
        have a1 := bound (p := 1) (by omega)
        have a2 : stt m r δ 1 = 0 + m + ept r δ 0 := rfl
        rcases Nat.eq_zero_or_pos p.val with h' | h'
        · rw [h', Nat.zero_add]; omega
        · have := stt_mono m r δ (show 1 ≤ p.val from h'); omega
      have c := Nat.mod_lt (i.val + j.val + τ) h0
      have c' := Nat.mod_lt (i'.val + j'.val + τ) h0
      rcases pgx_eq hS hk1 x (Nat.mod_lt _ h0) e3 with h5 | h5
      · rcases sh i j p.isLt with h6 | h6 | h6 <;> omega
      · have b3 : ept r δ p.val = 0 := by unfold ept; rw [ite_eq_left h5.1]; omega
        rcases pgx_eq hS hk1 x (Nat.mod_lt _ h0) e4 with h7 | h7
        · rcases sh i' j' p.isLt with h6 | h6 | h6 <;> omega
        · rcases sh i' j' p.isLt with h6 | h6 | h6 <;> omega
    rcases Classical.em ((split hS hk1 hr h0 τ x).page i j = p) with a1 | a1
    · refine Or.inr fun a2 => ?_
      rcases h4 with h4 | h4
      · exact key i j i' j' h4.1 h4.2 a1 a2
      · exact key i' j' i j h4.2 h4.1 a2 a1
    · exact Or.inl a1
end
end KPageCrossing
