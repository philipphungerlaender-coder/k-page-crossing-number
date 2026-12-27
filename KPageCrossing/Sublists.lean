import KPageCrossing.Sums
/-! Lists of all sublists, and sums over them. -/
namespace KPageCrossing

/-- all sublists of a list -/
def subl {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: L => subl L ++ (subl L).map (x :: ·)
theorem subl_cons {α : Type} (x : α) (L : List α) : subl (x :: L) = subl L ++ (subl L).map (x :: ·) := rfl
theorem mem_subl {α : Type} : ∀ {L S : List α}, S ∈ subl L ↔ S.Sublist L
  | [], S => by simp [subl]
  | x :: L, S => by
    unfold subl
    rw [List.mem_append, List.mem_map, mem_subl, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨T, h, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨T, rfl, mem_subl.1 h⟩
    · rintro (h | ⟨T, rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨T, mem_subl.2 h, rfl⟩
theorem length_subl {α : Type} : ∀ L : List α, (subl L).length = 2 ^ L.length
  | [] => rfl
  | x :: L => by unfold subl; rw [List.length_append, List.length_map, length_subl L, List.length_cons, Nat.pow_succ]; omega
theorem nodup_subl {α : Type} : ∀ {L : List α}, L.Nodup → (subl L).Nodup
  | [], _ => by simp [subl]
  | x :: L, h => by
    unfold subl
    have h1 := List.nodup_cons.1 h
    refine List.nodup_append.2 ⟨nodup_subl h1.2, List.Pairwise.map _ (fun S T h2 h3 => h2 (List.cons.inj h3).2) (nodup_subl h1.2), fun S hS T hT h2 => ?_⟩
    obtain ⟨U, _, rfl⟩ := List.mem_map.1 hT
    exact h1.1 ((mem_subl.1 hS).subset (by rw [h2]; exact List.mem_cons_self))
/-- a sublist of a list without repetitions is determined by its elements -/
theorem subl_filter {L S : List Nat} (h : S.Sublist L) (hL : L.Nodup) : L.filter (fun x => decide (x ∈ S)) = S := by
  induction h with
  | slnil => rfl
  | @cons S L x h1 ih =>
    have h2 := List.nodup_cons.1 hL
    rw [List.filter_cons_of_neg (by simp; exact fun h3 => h2.1 (h1.subset h3)), ih h2.2]
  | @cons_cons S L x h1 ih =>
    have h2 := List.nodup_cons.1 hL
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    refine Eq.trans (List.filter_congr fun y hy => ?_) (ih h2.2)
    have : y ≠ x := fun e => h2.1 (e ▸ hy)
    simp [this]
theorem subl_ext {L S S' : List Nat} (hL : L.Nodup) (h : S ∈ subl L) (h' : S' ∈ subl L) (e : ∀ x, x ∈ L → (x ∈ S ↔ x ∈ S')) : S = S' := by
  rw [← subl_filter (mem_subl.1 h) hL, ← subl_filter (mem_subl.1 h') hL]
  exact List.filter_congr fun x hx => by simp [e x hx]

/-! ## Sums over lists -/
def Sm {α : Type} (L : List α) (f : α → Nat) : Nat := (L.map f).sum
section
variable {α β : Type}
theorem Sm_nil (f : α → Nat) : Sm [] f = 0 := rfl
theorem Sm_cons (x : α) (L : List α) (f : α → Nat) : Sm (x :: L) f = f x + Sm L f := by simp [Sm]
theorem Sm_append (L L' : List α) (f : α → Nat) : Sm (L ++ L') f = Sm L f + Sm L' f := by simp [Sm]
theorem Sm_map (g : α → β) (L : List α) (f : β → Nat) : Sm (L.map g) f = Sm L fun x => f (g x) := by simp [Sm, Function.comp_def]
theorem Sm_congr {L : List α} {f g : α → Nat} (h : ∀ x, x ∈ L → f x = g x) : Sm L f = Sm L g := by
  unfold Sm; rw [List.map_congr_left h]
theorem Sm_add (L : List α) (f g : α → Nat) : Sm L (fun x => f x + g x) = Sm L f + Sm L g := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [Sm_cons, Sm_cons, Sm_cons, ih]; omega
theorem Sm_mul (L : List α) (c : Nat) (f : α → Nat) : Sm L (fun x => c * f x) = c * Sm L f := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [Sm_cons, Sm_cons, ih, Nat.mul_add]
theorem Sm_mul_right (L : List α) (c : Nat) (f : α → Nat) : Sm L (fun x => f x * c) = Sm L f * c := by
  rw [Nat.mul_comm, ← Sm_mul]; exact Sm_congr fun x _ => Nat.mul_comm _ _
theorem Sm_zero (L : List α) : Sm L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [Sm_cons, ih]
theorem Sm_comm (L : List α) (L' : List β) (f : α → β → Nat) : Sm L (fun x => Sm L' fun y => f x y) = Sm L' fun y => Sm L fun x => f x y := by
  induction L with
  | nil => exact (Sm_zero L').symm
  | cons x L ih => rw [Sm_cons, ih, ← Sm_add]; exact Sm_congr fun y _ => (Sm_cons x L fun x => f x y).symm
theorem length_flatMap_Sm (L : List α) (f : α → List β) : (L.flatMap f).length = Sm L fun x => (f x).length := by simp [Sm, List.length_flatMap]
/-- sums over the sublists of a list that is divided into two parts -/
theorem Sm_subl_append (L' : List α) : ∀ (L : List α) (f : List α → Nat), Sm (subl (L ++ L')) f = Sm (subl L) fun S => Sm (subl L') fun S' => f (S ++ S')
  | [], f => by simp [subl, Sm]
  | x :: L, f => by
    rw [List.cons_append, subl_cons, subl_cons, Sm_append, Sm_append, Sm_map, Sm_map, Sm_subl_append L' L, Sm_subl_append L' L]; rfl
/-- the number of sublists all of whose elements have a given property -/
theorem pow_filter (q : α → Bool) : ∀ L : List α, 2 ^ (L.filter q).length = Sm (subl L) fun S => if S.all q then 1 else 0
  | [] => by simp [subl, Sm]
  | x :: L => by
    rw [subl_cons, Sm_append, Sm_map, ← pow_filter q L]
    cases h : q x
    · rw [List.filter_cons_of_neg (by simp [h]), Sm_congr (g := fun _ => 0) fun S _ => by simp [h], Sm_zero, Nat.add_zero]
    · rw [List.filter_cons_of_pos h, List.length_cons, Nat.pow_succ, Sm_congr (g := fun S => if S.all q then 1 else 0) fun S _ => by simp [h], ← pow_filter q L]; omega
/-- sums over the sublists of the elements with a given property -/
theorem Sm_subl_filter (q : α → Bool) : ∀ (L : List α) (f : List α → Nat), Sm (subl (L.filter q)) f = Sm (subl L) fun S => if S.all q then f S else 0
  | [], f => by simp [subl, Sm]
  | x :: L, f => by
    rw [subl_cons, Sm_append, Sm_map, ← Sm_subl_filter q L]
    cases h : q x
    · rw [List.filter_cons_of_neg (by simp [h]), Sm_congr (L := subl L) (g := fun _ => 0) fun S _ => by simp [h], Sm_zero, Nat.add_zero]
    · rw [List.filter_cons_of_pos h, subl_cons, Sm_append, Sm_map, Sm_congr (L := subl L) (g := fun S => if S.all q then f (x :: S) else 0) fun S _ => by simp [h], ← Sm_subl_filter q L]
theorem Sm_subl_nil (f : List α → Nat) : ∀ L : List α, Sm (subl L) f = f [] + Sm (subl L) fun S => if S = [] then 0 else f S
  | [] => by simp [subl, Sm]
  | x :: L => by
    rw [subl_cons, Sm_append, Sm_append, Sm_map, Sm_map, Sm_subl_nil f L, Sm_congr (L := subl L) (g := fun S => f (x :: S)) (f := fun S => if x :: S = [] then 0 else f (x :: S)) fun S _ => ite_eq_right (by simp)]
    omega
/-- only the sublists of the first part count -/
theorem Sm_subl_left {L L' : List α} {f : List α → Nat} (h : ∀ S S', S ∈ subl L → S' ∈ subl L' → S' ≠ [] → f (S ++ S') = 0) : Sm (subl (L ++ L')) f = Sm (subl L) f := by
  rw [Sm_subl_append]
  refine Sm_congr fun S hS => ?_
  rw [Sm_subl_nil, List.append_nil, Sm_congr (g := fun _ => 0) fun S' hS' => ?_, Sm_zero, Nat.add_zero]
  by_cases h1 : S' = []
  · exact ite_eq_left h1
  · rw [ite_eq_right h1]; exact h S S' hS hS' h1
/-- only the sublists of the second part count -/
theorem Sm_subl_right {L L' : List α} {f : List α → Nat} (h : ∀ S S', S ∈ subl L → S' ∈ subl L' → S ≠ [] → f (S ++ S') = 0) : Sm (subl (L ++ L')) f = Sm (subl L') f := by
  rw [Sm_subl_append, Sm_comm]
  refine Sm_congr fun S' hS' => ?_
  rw [Sm_subl_nil, List.nil_append, Sm_congr (g := fun _ => 0) fun S hS => ?_, Sm_zero, Nat.add_zero]
  by_cases h1 : S = []
  · exact ite_eq_left h1
  · rw [ite_eq_right h1]; exact h S S' hS hS' h1
end

/-! ## Arithmetic progressions -/
/-- the numbers `a, a + 2, …, a + 2 (k - 1)` -/
def seg : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => a :: seg (a + 2) k
theorem mem_seg : ∀ {k a x : Nat}, x ∈ seg a k ↔ a ≤ x ∧ (x + a) % 2 = 0 ∧ x < a + 2 * k
  | 0, a, x => by simp [seg]; omega
  | k + 1, a, x => by unfold seg; rw [List.mem_cons, mem_seg]; omega
theorem length_seg : ∀ (k a : Nat), (seg a k).length = k
  | 0, _ => rfl
  | k + 1, a => by unfold seg; rw [List.length_cons, length_seg k]
theorem nodup_seg : ∀ (k a : Nat), (seg a k).Nodup
  | 0, _ => List.nodup_nil
  | k + 1, a => by unfold seg; exact List.nodup_cons.2 ⟨fun h => by have := mem_seg.1 h; omega, nodup_seg k _⟩
theorem seg_append (k : Nat) : ∀ (j a : Nat), seg a (j + k) = seg a j ++ seg (a + 2 * j) k
  | 0, a => by rw [Nat.zero_add]; rfl
  | j + 1, a => by
    rw [show j + 1 + k = j + k + 1 by omega]
    show a :: seg (a + 2) (j + k) = a :: seg (a + 2) j ++ seg (a + 2 * (j + 1)) k
    rw [seg_append k j, List.cons_append, show a + 2 + 2 * j = a + 2 * (j + 1) by omega]
/-- the number of elements in an interval -/
theorem count_seg (lo hi : Nat) (q : Nat → Bool) : ∀ (k a : Nat), (∀ x, x ∈ seg a k → (q x = true ↔ lo ≤ x ∧ x ≤ hi)) → ((seg a k).filter q).length = min k ((hi + 2 - a) / 2) - (lo + 1 - a) / 2
  | 0, a, _ => by rw [Nat.zero_min, Nat.zero_sub]; rfl
  | k + 1, a, h => by
    have ih := count_seg lo hi q k (a + 2) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := h a List.mem_cons_self
    unfold seg
    cases h2 : q a
    · rw [List.filter_cons_of_neg (by simp [h2]), ih]
      have : ¬ (lo ≤ a ∧ a ≤ hi) := fun h3 => by rw [h1.2 h3] at h2; exact absurd h2 (by decide)
      omega
    · rw [List.filter_cons_of_pos h2, List.length_cons, ih]
      have := h1.1 h2
      omega

/-! ## Sums that depend only on the last or on the first element of a sublist -/
def top (S : List Nat) : Nat := S.getLast?.getD 0
def bot (n : Nat) (S : List Nat) : Nat := S.headD n
theorem Sm_const (c : Nat) (L : List α) : Sm L (fun _ => c) = L.length * c := by
  induction L with
  | nil => rw [List.length_nil, Nat.zero_mul]; rfl
  | cons x L ih => rw [Sm_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
theorem Sm_top (g : Nat → Nat) (a : Nat) : ∀ k, Sm (subl (seg a k)) (fun S => g (top S)) = g 0 + sumN k fun i => 2 ^ i * g (a + 2 * i)
  | 0 => by simp [seg, subl, Sm, top, sumN]
  | k + 1 => by
    rw [seg_append 1 k a, Sm_subl_append]
    have e : ∀ S, (Sm (subl (seg (a + 2 * k) 1)) fun S' => g (top (S ++ S'))) = g (top S) + g (a + 2 * k) := fun S => by simp [seg, subl, Sm, top]
    rw [Sm_congr fun S _ => e S, Sm_add, Sm_top g a k, Sm_const, length_subl, length_seg]
    simp only [sumN]; omega
theorem Sm_bot (n : Nat) (g : Nat → Nat) : ∀ k a, Sm (subl (seg a k)) (fun S => g (bot n S)) = g n + sumN k fun j => 2 ^ j * g (a + 2 * (k - 1 - j))
  | 0, a => by simp [seg, subl, Sm, bot, sumN]
  | k + 1, a => by
    unfold seg
    rw [subl_cons, Sm_append, Sm_map, Sm_bot n g k (a + 2)]
    have e : Sm (subl (seg (a + 2) k)) (fun S => g (bot n (a :: S))) = 2 ^ k * g a := by
      show Sm (subl (seg (a + 2) k)) (fun _ => g a) = _
      rw [Sm_const, length_subl, length_seg]
    rw [e]
    simp only [sumN]
    rw [sumN_congr (n := k) (G := fun j => 2 ^ j * g (a + 2 * (k + 1 - 1 - j))) fun j hj => by rw [show a + 2 + 2 * (k - 1 - j) = a + 2 * (k + 1 - 1 - j) by omega], show a + 2 * (k + 1 - 1 - k) = a by omega]
    omega
/-- the last element is the largest one -/
theorem top_max {a : Nat} (h0 : 0 < a) : ∀ {k : Nat} {S : List Nat}, S ∈ subl (seg a k) → (S = [] ∧ top S = 0) ∨ (top S ∈ S ∧ ∀ y, y ∈ S → y ≤ top S)
  | 0, S, h => by simp [seg, subl] at h; rw [h]; exact Or.inl ⟨rfl, rfl⟩
  | k + 1, S, h => by
    rw [mem_subl, seg_append 1 k a, List.sublist_append_iff] at h
    obtain ⟨S₁, S₂, rfl, h1, h2⟩ := h
    have h3 : S₂ = [] ∨ S₂ = [a + 2 * k] := by
      have h4 := mem_subl.2 h2
      simp [seg, subl] at h4; exact h4
    rcases h3 with rfl | rfl
    · rw [List.append_nil]; exact top_max h0 (mem_subl.2 h1)
    · right
      have e : top (S₁ ++ [a + 2 * k]) = a + 2 * k := by simp [top]
      rw [e]
      refine ⟨by simp, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · have := mem_seg.1 (h1.subset hy); omega
      · rw [List.mem_singleton] at hy; omega
/-- the first element is the smallest one -/
theorem bot_min (n : Nat) : ∀ {k a : Nat} {S : List Nat}, S ∈ subl (seg a k) → (S = [] ∧ bot n S = n) ∨ (bot n S ∈ S ∧ ∀ y, y ∈ S → bot n S ≤ y)
  | 0, a, S, h => by simp [seg, subl] at h; rw [h]; exact Or.inl ⟨rfl, rfl⟩
  | k + 1, a, S, h => by
    unfold seg at h
    rw [subl_cons, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨T, h, rfl⟩
    · exact bot_min n h
    · right
      refine ⟨List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.le_refl _
      · have := mem_seg.1 ((mem_subl.1 h).subset hy)
        show a ≤ y; omega
end KPageCrossing
