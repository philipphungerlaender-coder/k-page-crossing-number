import KPageCrossing.Sublists
import KPageCrossing.Orbits
/-! Counting the elements of a list with a property with the help of another list. -/
namespace KPageCrossing

theorem Sm_ite {α : Type} (q : α → Prop) [DecidablePred q] : ∀ L : List α, (Sm L fun x => if q x then 1 else 0) = (L.filter fun x => decide (q x)).length
  | [] => rfl
  | x :: L => by
    rw [Sm_cons, Sm_ite q L]
    by_cases h : q x
    · rw [ite_eq_left h, List.filter_cons_of_pos (p := fun x => decide (q x)) (decide_eq_true h), List.length_cons, Nat.add_comm]
    · rw [ite_eq_right h, List.filter_cons_of_neg (p := fun x => decide (q x)) (by simp [h]), Nat.zero_add]
/-- a sublist whose elements have a property -/
theorem sublist_filter {α : Type} {S L : List α} {q : α → Bool} (h : S.Sublist L) (hq : ∀ x, x ∈ S → q x = true) : S.Sublist (L.filter q) := by
  have := h.filter q
  rwa [List.filter_eq_self.2 hq] at this
/-- counting the elements of a list with a property with the help of another list -/
theorem count_by {α : Type} {L M : List α} {q : α → Prop} [DecidablePred q] (hL : L.Nodup) (hM : M.Nodup) (h : ∀ x, x ∈ M ↔ x ∈ L ∧ q x) : (Sm L fun x => if q x then 1 else 0) = M.length := by
  rw [Sm_ite]
  refine length_eq_of_mem (hL.filter _) hM fun x => ?_
  rw [List.mem_filter, decide_eq_true_iff, h]

theorem Sm_filter {α : Type} (q : α → Bool) (f : α → Nat) : ∀ L : List α, Sm (L.filter q) f = Sm L fun x => if q x then f x else 0
  | [] => rfl
  | x :: L => by
    rw [Sm_cons, ← Sm_filter q f L]
    cases h : q x
    · rw [List.filter_cons_of_neg (by simp [h])]; exact (Nat.zero_add _).symm
    · rw [List.filter_cons_of_pos h, Sm_cons]; rfl

/-! ## Pairs -/
section
variable {α β γ : Type}
/-- the pairs of an element `a` of a list and an element of a second list that can depend on `a` -/
def dep (A : List α) (B : α → List β) : List (α × β) := A.flatMap fun a => (B a).map fun b => (a, b)
theorem mem_dep {A : List α} {B : α → List β} {p : α × β} : p ∈ dep A B ↔ p.1 ∈ A ∧ p.2 ∈ B p.1 := by
  unfold dep
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, h1, h2⟩
    obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
    exact ⟨h1, h3⟩
  · exact fun h => ⟨p.1, h.1, List.mem_map.2 ⟨p.2, h.2, rfl⟩⟩
theorem nodup_dep {A : List α} {B : α → List β} (hA : A.Nodup) (hB : ∀ a, a ∈ A → (B a).Nodup) : (dep A B).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun a h => List.Pairwise.map _ (fun b b' h1 h2 => h1 (congrArg Prod.snd h2)) (hB a h), List.Pairwise.imp (fun {a a'} h p h1 p' h2 h3 => h ?_) hA⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2
  exact congrArg Prod.fst h3
theorem length_dep (A : List α) (B : α → List β) : (dep A B).length = Sm A fun a => (B a).length := by
  unfold dep
  rw [length_flatMap_Sm]
  exact Sm_congr fun a _ => List.length_map _
/-- counting with a bijection -/
theorem count_pairs {L : List γ} {q : γ → Prop} [DecidablePred q] {M : List β} (f : γ → β) (g : β → γ) (hL : L.Nodup) (hM : M.Nodup) (h1 : ∀ x, x ∈ L → q x → f x ∈ M ∧ g (f x) = x)
    (h2 : ∀ y, y ∈ M → g y ∈ L ∧ q (g y) ∧ f (g y) = y) : (Sm L fun x => if q x then 1 else 0) = M.length := by
  rw [← List.length_map g]
  refine count_by hL ?_ fun x => ?_
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {y y'} h3 h4 h5 h6 => h5 ?_) hM)
    rw [← (h2 y h3).2.2, ← (h2 y' h4).2.2, h6]
  · rw [List.mem_map]
    constructor
    · rintro ⟨y, h3, rfl⟩; exact ⟨(h2 y h3).1, (h2 y h3).2.1⟩
    · rintro ⟨h3, h4⟩; exact ⟨f x, (h1 x h3 h4).1, (h1 x h3 h4).2⟩
end
end KPageCrossing
