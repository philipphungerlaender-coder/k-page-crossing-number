import KPageCrossing.Slices
/-! A code for the drawings with the least possible number of crossings: `O (n)` values for the position of the first boundary, two sets of lengths for every pair of consecutive boundaries with a step of the rarer size, and a bounded number of small numbers. -/
namespace KPageCrossing

/-- the parts of the code -/
inductive Slot where
  | pos
  | gap (t : Nat)
  | fst (j t : Nat)
  | duo (j p : Nat)
  | short (t : Nat)
/-- the values of the parts of the code -/
abbrev Val := Nat × (Nat → Bool) × (Nat → Bool)
def Val.num (x : Nat) : Val := (x, (fun _ => false), (fun _ => false))
/-- the bounds for the number of values -/
def slotB (n k m T : Nat) : Slot → Nat
  | .pos => n * (6 * k + 2)
  | .gap _ => 2
  | .fst _ _ => 2
  | .duo j _ => 1024 * 2 ^ ((cutA n m (j + 1) - cutA n m j) / 2)
  | .short _ => T
/-- all parts of the code -/
def slots (k r E : Nat) : List Slot :=
  [Slot.pos] ++ ((List.range (2 * k + 1)).map Slot.gap ++ (((List.range (2 * k)).flatMap fun j => (List.range (2 * k)).map (Slot.fst j)) ++ (((List.range (2 * k)).flatMap fun j => (List.range (2 * r)).map (Slot.duo j)) ++ (List.range E).map Slot.short)))
theorem mem_gap {k r E t : Nat} (h : t < 2 * k + 1) : Slot.gap t ∈ slots k r E :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_range.2 h, rfl⟩))
theorem mem_fst {k r E j t : Nat} (hj : j < 2 * k) (h : t < 2 * k) : Slot.fst j t ∈ slots k r E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨t, List.mem_range.2 h, rfl⟩⟩)))
theorem mem_duo {k r E j p : Nat} (hj : j < 2 * k) (h : p < 2 * r) : Slot.duo j p ∈ slots k r E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨p, List.mem_range.2 h, rfl⟩⟩))))
theorem mem_short {k r E t : Nat} (h : t < E) : Slot.short t ∈ slots k r E :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 h, rfl⟩))))

/-- different values that are only numbers below `b` -/
theorem nodup_num {b : Nat} {V : List Val} (h1 : V.Nodup) (h2 : ∀ v, v ∈ V → ∃ x, x < b ∧ v = Val.num x) : V.length ≤ b := by
  have := nodup_below (b := b) (V := V.map fun v => v.1) ?_ ?_
  · rwa [List.length_map] at this
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {v v'} hv hv' h h' => h ?_) h1
    obtain ⟨x, _, rfl⟩ := h2 v hv
    obtain ⟨x', _, rfl⟩ := h2 v' hv'
    exact congrArg Val.num h'
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨x, h3, rfl⟩ := h2 v hv
    exact h3
/-- different pairs of sets -/
theorem nodup_duo {m α β : Nat} (hm : 5 ≤ m) (hw : Range m α β) {V : List Val} (h1 : V.Nodup) (h2 : ∀ v, v ∈ V → v.1 = 0 ∧ Duo m α β v.2) : V.length ≤ 1024 * 2 ^ ((β + 1 - α) / 2) := by
  have := duo_count hm hw (V := V.map fun v => v.2) ?_ ?_
  · rwa [List.length_map] at this
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {v v'} hv hv' h h' => h (Prod.ext ((h2 v hv).1.trans (h2 v' hv').1.symm) h')) h1
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
    exact (h2 v hv).2

section
variable {n k : Nat} (h0 : 0 < n) (m b : Nat) (D : BookDrawing n k)
/-- the numbers of the long diagonals -/
def num : Nat → Nat → Nat := lift (D.col h0) 3
/-- the boundaries for the window with the number `j` -/
noncomputable def bnd (j t : Nat) : Nat := cutf (num h0 D) n (refA n m j) (6 * k + t)
/-- the answers for the window with the number `j` -/
noncomputable def answ (j t : Nat) : Nat → Bool := ans (num h0 D) m (cutA n m j) (cutA n m (j + 1) - 1) (6 * k) (bnd h0 m D j) t
/-- the step with the number `p` of the size `m + b` -/
noncomputable def pstep (j p : Nat) : Nat := (pick m (bnd h0 m D j) k b).getD p 0
/-- the code of a drawing -/
noncomputable def drawCode : Slot → Val
  | .pos => Val.num (bnd h0 m D 0 0)
  | .gap t => Val.num (bnd h0 m D 0 (t + 1) - bnd h0 m D 0 t - m)
  | .fst j t => Val.num (if cutA n m j < cutA n m (j + 1) ∧ fst1 (num h0 D) m (cutA n m j) (cutA n m (j + 1) - 1) (6 * k) (bnd h0 m D j) (t + 1) = true then 1 else 0)
  | .duo j p => if cutA n m j < cutA n m (j + 1) then (0, answ h0 m D j (pstep h0 m b D j p), answ h0 m D j (pstep h0 m b D j p + 1)) else Val.num 0
  | .short t => Val.num (resf (num h0 D) (D.col h0) n k (D.col h0 ((cand (num h0 D) n k m).getD t n + 2) ((cand (num h0 D) n k m).getD t n + 4)))
theorem drawCode_duo {j p : Nat} (h : cutA n m j < cutA n m (j + 1)) : drawCode h0 m b D (.duo j p) = (0, answ h0 m D j (pstep h0 m b D j p), answ h0 m D j (pstep h0 m b D j p + 1)) := ite_eq_left h
theorem drawCode_duo_zero {j p : Nat} (h : ¬ cutA n m j < cutA n m (j + 1)) : drawCode h0 m b D (.duo j p) = Val.num 0 := ite_eq_right h
end

section
variable {n k m s : Nat} (h0 : 0 < n) (hm : 7 ≤ m) (hk : 3 ≤ k) (hs : n = k * m + s) (hs1 : 1 ≤ s) (hsk : s ≤ k)
include hm hk hs hs1 hsk
theorem size_facts : 3 * m + 1 ≤ n ∧ n ≤ k * (m + 1) ∧ k < n := by
  have h1 : 3 * m ≤ k * m := Nat.mul_le_mul_right _ hk
  have h2 : k * 1 ≤ k * m := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ]
  omega
omit hm hk hs hs1 hsk in
theorem num_zero (D : BookDrawing n k) : num h0 D 0 3 = 0 := by simp [num, lift, sumN]
theorem num_numb {D : BookDrawing n k} (C : Colouring (D.col h0) (D.leaf h0) n k m) : Numb (num h0 D) n k m := by
  obtain ⟨hn, _, _⟩ := size_facts hm hk hs hs1 hsk
  exact C.numb h0 (by omega) ⟨by omega, by omega⟩ (by omega)
theorem bnd_spec {D : BookDrawing n k} (C : Colouring (D.col h0) (D.leaf h0) n k m) {j : Nat} (hj : cutA n m j < cutA n m (j + 1)) (t : Nat) :
    Cut (num h0 D) n (refA n m j) (6 * k + t) (bnd h0 m D j t) ∧ bnd h0 m D j t ≤ n + 2 * n * (3 * k + t) := by
  obtain ⟨hn, _, _⟩ := size_facts hm hk hs hs1 hsk
  have w := cutA_win hm (by omega) hj
  have Q := num_numb h0 hm hk hs hs1 hsk C
  have w3 := w.half'
  have w4 := w.hn
  have w5 := w.ref
  have z : zig (num h0 D) (refA n m j) n ≤ 2 * k := Q.cel_first (num_zero h0 D) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨d, d1, d2⟩ := Q.exists_cut (β := refA n m j) (by omega) (by omega) w4 (by omega) (i := 6 * k + t) (q := 3 * k + t) (Nat.lt_of_le_of_lt z (by omega)) (by omega)
  have h1 : Cut (num h0 D) n (refA n m j) (6 * k + t) (bnd h0 m D j t) := cutf_spec ⟨d, d1⟩
  exact ⟨h1, by rw [h1.unique d1]; exact d2⟩
omit hs hs1 hsk hk in
theorem first_window (hn : 2 * m + 1 ≤ n) : cutA n m 0 < cutA n m (0 + 1) := by rw [cutA_succ, cutA_zero]; omega
/-- the number of values of a part of the code -/
theorem drawCode_values {L : List (BookDrawing n k)} (hL : ∀ D, D ∈ L → Colouring (D.col h0) (D.leaf h0) n k m) (b : Nat) (j : Slot) {V : List Val} (h1 : V.Nodup) (h2 : ∀ v, v ∈ V → ∃ D, D ∈ L ∧ drawCode h0 m b D j = v) :
    V.length ≤ slotB n k m k j := by
  obtain ⟨hn, hkm, hkn⟩ := size_facts hm hk hs hs1 hsk
  cases j with
  | pos =>
    refine nodup_num h1 fun v hv => ?_
    obtain ⟨D, hD, rfl⟩ := h2 v hv
    refine ⟨_, ?_, rfl⟩
    have := (bnd_spec h0 hm hk hs hs1 hsk (hL D hD) (first_window hm (by omega)) 0).2
    have e : 2 * n * (3 * k + 0) = n * (6 * k) := by rw [Nat.add_zero, Nat.mul_comm 2 n, Nat.mul_assoc, ← Nat.mul_assoc 2 3 k]
    show _ < n * (6 * k + 2)
    rw [Nat.mul_add]
    omega
  | gap t =>
    refine nodup_num h1 fun v hv => ?_
    obtain ⟨D, hD, rfl⟩ := h2 v hv
    refine ⟨_, ?_, rfl⟩
    have := (num_numb h0 hm hk hs hs1 hsk (hL D hD)).cut_gap (cutA_win hm (by omega) (first_window hm (by omega))) (bnd_spec h0 hm hk hs hs1 hsk (hL D hD) (first_window hm (by omega)) t).1
      (bnd_spec h0 hm hk hs hs1 hsk (hL D hD) (first_window hm (by omega)) (t + 1)).1
    show _ < 2
    omega
  | fst j t =>
    refine nodup_num h1 fun v hv => ?_
    obtain ⟨D, hD, rfl⟩ := h2 v hv
    exact ⟨_, by show (if _ then 1 else 0) < 2; split <;> omega, rfl⟩
  | duo j p =>
    show V.length ≤ 1024 * 2 ^ ((cutA n m (j + 1) - cutA n m j) / 2)
    by_cases hj : cutA n m j < cutA n m (j + 1)
    · have := nodup_duo (m := m) (α := cutA n m j) (β := cutA n m (j + 1) - 1) (by omega) (cutA_range hm hn hj) h1 fun v hv => by
        obtain ⟨D, hD, rfl⟩ := h2 v hv
        rw [drawCode_duo h0 m b D hj]
        exact ⟨rfl, (num_numb h0 hm hk hs hs1 hsk (hL D hD)).ans_duo (cutA_win hm (by omega) hj) (fun t => (bnd_spec h0 hm hk hs hs1 hsk (hL D hD) hj t).1) _⟩
      rwa [show cutA n m (j + 1) - 1 + 1 - cutA n m j = cutA n m (j + 1) - cutA n m j by omega] at this
    · have := nodup_num (b := 1) h1 fun v hv => by
        obtain ⟨D, hD, rfl⟩ := h2 v hv
        rw [drawCode_duo_zero h0 m b D hj]
        exact ⟨0, by omega, rfl⟩
      have h3 := Nat.two_pow_pos ((cutA n m (j + 1) - cutA n m j) / 2)
      omega
  | short t =>
    refine nodup_num h1 fun v hv => ?_
    obtain ⟨D, hD, rfl⟩ := h2 v hv
    exact ⟨_, ((hL D hD).resf_spec (by omega) ⟨by omega, by omega⟩ (by omega) (D.col_lt h0 _ _)).1, rfl⟩
end
end KPageCrossing
