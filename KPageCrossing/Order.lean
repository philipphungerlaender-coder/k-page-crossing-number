import KPageCrossing.Lower
import KPageCrossing.Defs
/-! Drawings with arbitrary positions of the vertices: sorted by their positions, the vertices become `0, …, n - 1`. -/
namespace KPageCrossing

/-! ## The full sum over four vertices -/
theorem sumN_ite (n : Nat) (P : Prop) [Decidable P] (F : Nat → Nat) : sumN n (fun i => if P then F i else 0) = if P then sumN n F else 0 := by
  by_cases h : P
  · simp only [h, ite_true]
  · simp only [h, ite_false, sumN_zero]
theorem sumN_lt (F : Nat → Nat) (b n : Nat) (h : b ≤ n) : sumN n (fun a => if a < b then F a else 0) = sumN b F := by
  have h1 := sumN_split (fun a => if a < b then F a else 0) b (n - b)
  rw [show b + (n - b) = n by omega] at h1
  rw [h1, sumN_congr (n := b) (G := F) fun a ha => ite_eq_left ha, sumN_congr (n := n - b) (G := fun _ => 0) fun a _ => ite_eq_right (by omega), sumN_zero, Nat.add_zero]
theorem swap3 (n : Nat) (G : Nat → Nat → Nat → Nat) : (sumN n fun a => sumN n fun b => sumN n fun c => G a b c) = sumN n fun c => sumN n fun b => sumN n fun a => G a b c := by
  rw [sumN_congr fun a _ => sumN_comm n n (G a), sumN_comm]
  exact sumN_congr fun c _ => sumN_comm n n fun a b => G a b c
theorem swap4 (n : Nat) (G : Nat → Nat → Nat → Nat → Nat) : (sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => G a b c d) = sumN n fun d => sumN n fun c => sumN n fun b => sumN n fun a => G a b c d := by
  rw [sumN_congr fun a _ => swap3 n (G a), sumN_comm]
  refine sumN_congr fun d _ => ?_
  rw [sumN_comm]
  exact sumN_congr fun c _ => sumN_comm n n fun a b => G a b c d
theorem full4 (n : Nat) (F : Nat → Nat → Nat → Nat → Nat) :
    (sumN n fun a => sumN n fun b => sumN n fun c => sumN n fun d => if a < b ∧ b < c ∧ c < d then F a b c d else 0) = t4 n F := by
  rw [swap4 n fun a b c d => if a < b ∧ b < c ∧ c < d then F a b c d else 0]
  unfold t4 t3 t2
  refine sumN_congr fun d hd => ?_
  rw [← sumN_lt _ d n (by omega)]
  refine sumN_congr fun c hc => ?_
  rw [← sumN_lt _ c n (by omega), ← sumN_ite]
  refine sumN_congr fun b hb => ?_
  rw [← sumN_lt _ b n (by omega), ← sumN_ite, ← sumN_ite]
  refine sumN_congr fun a ha => ?_
  by_cases h1 : a < b <;> by_cases h2 : b < c <;> by_cases h3 : c < d <;> simp [h1, h2, h3]

/-! ## Sorting -/
theorem sum_list {α : Type} (x : α) (F : α → Nat) : ∀ l : List α, (l.map F).sum = sumN l.length fun i => F (l.getD i x)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_list x F l, List.length_cons, sumN_first]
    rfl
theorem sumFin_val (n : Nat) (F : Nat → Nat) : (sumFin n fun i => F i.val) = sumN n F := by
  unfold sumFin
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rfl
  · rw [sum_list (⟨0, h⟩ : Fin n), List.length_finRange]
    refine sumN_congr fun i hi => ?_
    simp [List.getD, hi]
/-- the vertices in the order of their positions -/
theorem sorted {n : Nat} (h0 : 0 < n) (pos : Fin n → Nat) (inj : ∀ i j, pos i = pos j → i = j) :
    ∃ s : Nat → Fin n, (∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i)) ∧ ∀ i j, i < n → j < n → (pos (s i) < pos (s j) ↔ i < j) := by
  let le : Fin n → Fin n → Bool := fun i j => decide (pos i ≤ pos j)
  have hp : ((List.finRange n).mergeSort le).Perm (List.finRange n) := List.mergeSort_perm _ _
  have hs : ((List.finRange n).mergeSort le).Pairwise fun i j => le i j = true := List.pairwise_mergeSort
    (fun a b c h1 h2 => by simp only [le, decide_eq_true_eq] at *; omega) (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hn : ((List.finRange n).mergeSort le).Nodup := hp.nodup_iff.2 (List.nodup_finRange n)
  generalize (List.finRange n).mergeSort le = l at *
  have hlen : l.length = n := by rw [hp.length_eq, List.length_finRange]
  have get : ∀ i (h : i < l.length), l.getD i ⟨0, h0⟩ = l[i] := fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have lt : ∀ i j, i < j → j < n → pos (l.getD i ⟨0, h0⟩) < pos (l.getD j ⟨0, h0⟩) := by
    intro i j hij hj
    have hi' : i < l.length := by omega
    have hj' : j < l.length := by omega
    rw [get i hi', get j hj']
    have h1 := List.pairwise_iff_getElem.1 hs i j hi' hj' hij
    have h2 := List.pairwise_iff_getElem.1 hn i j hi' hj' hij
    simp only [le, decide_eq_true_eq] at h1
    rcases Nat.lt_or_eq_of_le h1 with h3 | h3
    · exact h3
    · exact absurd (inj _ _ h3) h2
  refine ⟨fun i => l.getD i ⟨0, h0⟩, fun F => ?_, fun i j hi hj => ⟨fun h => ?_, fun h => lt i j h hj⟩⟩
  · unfold sumFin
    rw [← (hp.map F).sum_nat, sum_list ⟨0, h0⟩, hlen]
  · rcases (by omega : i < j ∨ i = j ∨ j < i) with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (Nat.lt_irrefl _)
    · exact absurd h (Nat.lt_asymm (lt j i h1 hi))

/-- the number of crossings of a drawing after sorting -/
theorem ordered {n k : Nat} (D : BookDrawing n k) (s : Nat → Fin n) (h1 : ∀ F : Fin n → Nat, sumFin n F = sumN n fun i => F (s i))
    (h2 : ∀ i j, i < n → j < n → (D.pos (s i) < D.pos (s j) ↔ i < j)) : crossings D = T (fun a b => (D.page (s a) (s b)).val) n := by
  unfold crossings T
  simp only [h1]
  rw [← full4]
  refine sumN_congr fun a ha => sumN_congr fun b hb => sumN_congr fun c hc => sumN_congr fun d hd => ?_
  have e : (D.pos (s a) < D.pos (s b) ∧ D.pos (s b) < D.pos (s c) ∧ D.pos (s c) < D.pos (s d)) ↔ a < b ∧ b < c ∧ c < d := by
    rw [h2 a b ha hb, h2 b c hb hc, h2 c d hc hd]
  by_cases h3 : a < b ∧ b < c ∧ c < d
  · rw [ite_eq_left h3]
    by_cases h4 : D.page (s a) (s c) = D.page (s b) (s d)
    · rw [ite_eq_left ⟨e.2 h3, h4⟩, ite_eq_left (congrArg Fin.val h4)]
    · rw [ite_eq_right fun h => h4 h.2, ite_eq_right fun h => h4 (Fin.ext h)]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (e.1 h.1)]
end KPageCrossing
