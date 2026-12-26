import KPageCrossing.Complete
/-! Two pages and `n = 2 m + 1` vertices: the number of drawings with the least possible number of crossings. -/
namespace KPageCrossing

/-- all codes for `m = u + 3` in which the largest level in the class `m + 1` is `i + 1` -/
def codesAt (u i : Nat) : List Code :=
  (List.range (2 ^ i)).flatMap fun b => (List.range (2 ^ (u + 1 - i) - 1)).map (fun a => ⟨a + 1, 2 ^ i + b, 0⟩) ++ (List.range (2 ^ (u - i))).map (fun a => ⟨2 ^ (u - i) + a, 2 ^ i + b, u + 2 - i⟩)
/-- all codes for `m = u + 3` -/
def codes (u : Nat) : List Code := (List.range (2 ^ (u + 2) - 1)).map (fun b => ⟨0, b, 0⟩) ++ (List.range (u + 1)).flatMap (codesAt u)

theorem mem_codesAt {u i : Nat} (hi : i ≤ u) {k : Code} : k ∈ codesAt u i ↔ (2 ^ i ≤ k.B ∧ k.B < 2 ^ (i + 1) ∧ ((1 ≤ k.A ∧ k.A < 2 ^ (u + 1 - i) ∧ k.E = 0) ∨ (2 ^ (u - i) ≤ k.A ∧ k.A < 2 ^ (u + 1 - i) ∧ k.E = u + 2 - i))) := by
  have e1 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  have e2 : 2 ^ (u + 1 - i) = 2 ^ (u - i) + 2 ^ (u - i) := by rw [show u + 1 - i = u - i + 1 by omega, Nat.pow_succ]; omega
  unfold codesAt
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, h1, h2⟩
    rw [List.mem_range] at h1
    rcases List.mem_append.1 h2 with h2 | h2
    · obtain ⟨a, h3, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_range] at h3
      exact ⟨Nat.le_add_right _ _, by show 2 ^ i + b < _; omega, Or.inl ⟨Nat.le_add_left _ _, by show a + 1 < _; omega, rfl⟩⟩
    · obtain ⟨a, h3, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_range] at h3
      exact ⟨Nat.le_add_right _ _, by show 2 ^ i + b < _; omega, Or.inr ⟨Nat.le_add_right _ _, by show 2 ^ (u - i) + a < _; omega, rfl⟩⟩
  · rcases k with ⟨A, B, E⟩
    rintro ⟨h1, h2, h3⟩
    have h1 : 2 ^ i ≤ B := h1
    have h2 : B < 2 ^ (i + 1) := h2
    refine ⟨B - 2 ^ i, List.mem_range.2 (by omega), List.mem_append.2 ?_⟩
    rw [Nat.add_sub_cancel' h1]
    rcases h3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · have h3 : 1 ≤ A := h3
      have h4 : A < 2 ^ (u + 1 - i) := h4
      have h5 : E = 0 := h5
      exact Or.inl (List.mem_map.2 ⟨A - 1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel h3, h5]⟩)
    · have h3 : 2 ^ (u - i) ≤ A := h3
      have h4 : A < 2 ^ (u + 1 - i) := h4
      have h5 : E = u + 2 - i := h5
      exact Or.inr (List.mem_map.2 ⟨A - 2 ^ (u - i), List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' h3, h5]⟩)

theorem mem_codes {u : Nat} {k : Code} : k ∈ codes u ↔ Good (u + 3) k := by
  unfold codes
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h1 | ⟨i, h1, h2⟩)
    · obtain ⟨b, h2, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at h2
      exact Or.inl ⟨rfl, rfl, by show b + 1 < 2 ^ (u + 2); omega⟩
    · rw [List.mem_range] at h1
      obtain ⟨h3, h4, h5⟩ := (mem_codesAt (by omega)).1 h2
      refine Or.inr ⟨i + 1, by omega, by omega, h3, h4, ?_⟩
      rw [show u + 3 - 1 - (i + 1) = u + 1 - i by omega, show u + 3 - 2 - (i + 1) = u - i by omega, show u + 3 - (i + 1) = u + 2 - i by omega]
      exact h5
  · rcases k with ⟨A, B, E⟩
    rintro (⟨h1, h2, h3⟩ | ⟨L, h1, h2, h3, h4, h5⟩)
    · have h1 : A = 0 := h1
      have h2 : E = 0 := h2
      have h3 : B + 1 < 2 ^ (u + 2) := h3
      exact Or.inl (List.mem_map.2 ⟨B, List.mem_range.2 (by omega), by rw [h1, h2]⟩)
    · refine Or.inr ⟨L - 1, List.mem_range.2 (by omega), (mem_codesAt (by omega)).2 ⟨h3, by rw [Nat.sub_add_cancel h1]; exact h4, ?_⟩⟩
      rw [show u + 1 - (L - 1) = u + 3 - 1 - L by omega, show u - (L - 1) = u + 3 - 2 - L by omega, show u + 2 - (L - 1) = u + 3 - L by omega]
      exact h5

theorem nodup_map_range {β : Type} (f : Nat → β) (h : ∀ a b, f a = f b → a = b) (k : Nat) : ((List.range k).map f).Nodup :=
  List.Pairwise.map f (fun _ _ h1 h2 => h1 (h _ _ h2)) List.nodup_range

theorem nodup_codesAt (u i : Nat) : (codesAt u i).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun b _ => List.nodup_append.2 ⟨nodup_map_range _ (fun x y h => ?_) _, nodup_map_range _ (fun x y h => ?_) _, fun k h1 k' h2 h3 => ?_⟩, ?_⟩
  · have := congrArg Code.A h
    have : x + 1 = y + 1 := this
    omega
  · have := congrArg Code.A h
    have : 2 ^ (u - i) + x = 2 ^ (u - i) + y := this
    omega
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, h4, rfl⟩ := List.mem_map.1 h2
    have h5 : 0 = u + 2 - i := congrArg Code.E h3
    have h6 : x + 1 = 2 ^ (u - i) + y := congrArg Code.A h3
    have h7 : x < 2 ^ (u + 1 - i) - 1 := List.mem_range.1 (by obtain ⟨z, h8, h9⟩ := List.mem_map.1 h1; have h10 : z + 1 = x + 1 := congrArg Code.A h9; rw [show x = z by omega]; exact h8)
    rw [show u + 1 - i = 0 by omega] at h7
    omega
  · refine List.Pairwise.imp (fun {b b'} h k h1 k' h2 h3 => h ?_) List.nodup_range
    have key : ∀ {b : Nat} {k : Code}, k ∈ (List.range (2 ^ (u + 1 - i) - 1)).map (fun a => (⟨a + 1, 2 ^ i + b, 0⟩ : Code)) ++ (List.range (2 ^ (u - i))).map (fun a => ⟨2 ^ (u - i) + a, 2 ^ i + b, u + 2 - i⟩) → k.B = 2 ^ i + b := by
      intro b k h4
      rcases List.mem_append.1 h4 with h4 | h4
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h4; rfl
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h4; rfl
    have h4 := key h1
    have h5 := key h2
    rw [h3] at h4
    omega

theorem nodup_codes (u : Nat) : (codes u).Nodup := by
  refine List.nodup_append.2 ⟨nodup_map_range _ (fun x y h => congrArg Code.B h) _, List.pairwise_flatMap.2 ⟨fun i _ => nodup_codesAt u i, ?_⟩, fun k h1 k' h2 h3 => ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {i i'} hi hi' h k h1 k' h2 h3 => h ?_) List.nodup_range
    rw [List.mem_range] at hi hi'
    obtain ⟨x1, x2, _⟩ := (mem_codesAt (by omega)).1 h1
    obtain ⟨y1, y2, _⟩ := (mem_codesAt (by omega)).1 h2
    rw [h3] at x1 x2
    have z1 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt x1 y2)
    have z2 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt y1 x2)
    omega
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨i, h4, h5⟩ := List.mem_flatMap.1 h2
    rw [List.mem_range] at h4
    obtain ⟨_, _, x3⟩ := (mem_codesAt (by omega)).1 h5
    rw [← h3] at x3
    have := Nat.two_pow_pos (u - i)
    rcases x3 with ⟨x3, _⟩ | ⟨x3, _⟩
    · exact absurd x3 (by show ¬ 1 ≤ 0; omega)
    · have x3 : 2 ^ (u - i) ≤ 0 := x3
      omega

theorem length_flatMap_range {β : Type} (f : Nat → List β) (c : Nat) (h : ∀ a, (f a).length = c) (k : Nat) : ((List.range k).flatMap f).length = k * c := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, h, Nat.succ_mul]

theorem length_codes (u : Nat) : (codes u).length = (3 * u + 5) * 2 ^ u := by
  have h1 : ∀ i, i ≤ u → (codesAt u i).length + 2 ^ i = 3 * 2 ^ u := by
    intro i hi
    unfold codesAt
    rw [length_flatMap_range _ (2 ^ (u + 1 - i) - 1 + 2 ^ (u - i)) fun b => by rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]]
    have e2 : 2 ^ (u + 1 - i) = 2 * 2 ^ (u - i) := by rw [show u + 1 - i = u - i + 1 by omega, Nat.pow_succ]; omega
    have e3 := Nat.two_pow_pos (u - i)
    rw [show 2 ^ (u + 1 - i) - 1 + 2 ^ (u - i) = 3 * 2 ^ (u - i) - 1 by omega, Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm, ← Nat.pow_add, show i + (u - i) = u by omega]
    have e4 : 2 ^ i ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hi
    omega
  have h2 : ∀ j, j ≤ u + 1 → ((List.range j).flatMap (codesAt u)).length + 2 ^ j = 1 + j * (3 * 2 ^ u) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.zero_mul]; rfl
    | succ j ih =>
      intro hj
      have h3 := ih (by omega)
      have h4 := h1 j (by omega)
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, Nat.pow_succ, Nat.succ_mul]
      omega
  have h3 := h2 (u + 1) (Nat.le_refl _)
  unfold codes
  rw [List.length_append, List.length_map, List.length_range]
  have e1 : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; omega
  have e2 : 2 ^ (u + 2) = 4 * 2 ^ u := by rw [Nat.pow_add]; omega
  have e3 : (u + 1) * (3 * 2 ^ u) = 3 * (u * 2 ^ u) + 3 * 2 ^ u := by rw [Nat.succ_mul, Nat.mul_left_comm]
  have e4 : (3 * u + 5) * 2 ^ u = 3 * (u * 2 ^ u) + 5 * 2 ^ u := by rw [Nat.add_mul, Nat.mul_assoc]
  have e5 := Nat.two_pow_pos u
  rw [e3, e1] at h3
  rw [e4, e2]
  omega

/-- Two pages and an odd number `n = 2 m + 1` of vertices, `m ≥ 3`: there are exactly `n (3 m - 4) 2 ^ (m - 3)` drawings of `K_n` with the vertices `0, …, n - 1` in this order and with the least possible number of crossings.
Here two drawings count as the same if they agree on all edges between vertices that are not neighbors on the circle, possibly after an exchange of the two pages. -/
theorem optimal_drawings_two_pages_count {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1) :
    ∃ f : Fin (n * ((3 * m - 4) * 2 ^ (m - 3))) → BookDrawing n 2,
      (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 2 (crossings (f a))) ∧
      (∀ a b, ((∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (f a).page i j = (f b).page i j) ∨
        (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (f a).page i j ≠ (f b).page i j)) → a = b) ∧
      ∀ D : BookDrawing n 2, (∀ i, D.pos i = i.val) → IsCrossingNumber n 2 (crossings D) →
        ∃ a, (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D.page i j = (f a).page i j) ∨
          (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D.page i j ≠ (f a).page i j) := by
  obtain ⟨u, rfl⟩ : ∃ u, m = u + 3 := ⟨m - 3, by omega⟩
  let l : List (Nat × Code) := (List.range n).flatMap fun t => (codes u).map fun k => (t, k)
  have hl : l.length = n * ((3 * (u + 3) - 4) * 2 ^ (u + 3 - 3)) := by
    show ((List.range n).flatMap _).length = _
    rw [length_flatMap_range _ _ fun t => List.length_map _, length_codes, Nat.add_sub_cancel, show 3 * (u + 3) - 4 = 3 * u + 5 by omega]
  have mem : ∀ x : Nat × Code, x ∈ l ↔ x.1 < n ∧ Good (u + 3) x.2 := by
    intro x
    show x ∈ (List.range n).flatMap _ ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨k, h3, rfl⟩ := List.mem_map.1 h2
      exact ⟨List.mem_range.1 h1, mem_codes.1 h3⟩
    · exact fun ⟨h1, h2⟩ => ⟨x.1, List.mem_range.2 h1, List.mem_map.2 ⟨x.2, mem_codes.2 h2, rfl⟩⟩
  have nd : l.Nodup := by
    refine List.pairwise_flatMap.2 ⟨fun t _ => List.Pairwise.map _ (fun _ _ h1 h2 => h1 (congrArg Prod.snd h2)) (nodup_codes u), ?_⟩
    refine List.Pairwise.imp (fun {t t'} h x h1 y h2 h3 => h ?_) List.nodup_range
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2
    exact congrArg Prod.fst h3
  have ha : ∀ a : Fin (n * ((3 * (u + 3) - 4) * 2 ^ (u + 3 - 3))), a.val < l.length := fun a => by rw [hl]; exact a.isLt
  refine ⟨fun a => draw n (u + 3) (l[a.val]'(ha a)).1 (l[a.val]'(ha a)).2, fun a => ⟨fun _ => rfl, ?_⟩, fun a b h => ?_, fun D h1 h2 => ?_⟩
  · exact draw_optimal hm hn _ ((mem _).1 (List.getElem_mem (ha a))).2
  · have h1 := (mem _).1 (List.getElem_mem (ha a))
    have h2 := (mem _).1 (List.getElem_mem (ha b))
    have h3 := draw_inj hm hn h1.1 h2.1 h1.2 h2.2 h
    exact Fin.ext ((nd.getElem_inj).1 (Prod.ext h3.1 h3.2))
  · obtain ⟨t, k, h3, h4, p, h5⟩ := draw_complete hm hn D h1 h2
    obtain ⟨a, h6, h7⟩ := List.getElem_of_mem ((mem (t, k)).2 ⟨h3, h4⟩)
    refine ⟨⟨a, by rw [← hl]; exact h6⟩, ?_⟩
    show (∀ i j, _ → _ → D.page i j = (draw n (u + 3) (l[a]).1 (l[a]).2).page i j) ∨ ∀ i j, _ → _ → D.page i j ≠ (draw n (u + 3) (l[a]).1 (l[a]).2).page i j
    rw [h7]
    rcases (by decide : ∀ p : Fin 2, p = 0 ∨ p ≠ 0) p with h8 | h8
    · exact Or.inl fun i j x1 x2 => (by decide : ∀ p : Fin 2, p = 0 → ∀ x y : Fin 2, (x = p ↔ y = 0) → x = y) p h8 _ _ (h5 i j x1 x2)
    · exact Or.inr fun i j x1 x2 => (by decide : ∀ p : Fin 2, p ≠ 0 → ∀ x y : Fin 2, (x = p ↔ y = 0) → x ≠ y) p h8 _ _ (h5 i j x1 x2)
end KPageCrossing
