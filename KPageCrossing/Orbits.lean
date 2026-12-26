import KPageCrossing.Symmetry
/-! Two pages and `n = 2 m + 1` vertices: the number of drawings with the least possible number of crossings up to rotations, reflections and the exchange of the pages. -/
namespace KPageCrossing

/-! ## Fixed points of an involution -/
theorem length_eq_of_mem {β : Type} {l l' : List β} (h : l.Nodup) (h' : l'.Nodup) (h1 : ∀ x, x ∈ l ↔ x ∈ l') : l.length = l'.length := ((List.perm_ext_iff_of_nodup h h').2 h1).length_eq

/-- the codes in the order in which we choose one of two mirror images -/
def Code.before (k k' : Code) : Bool := decide (k.A < k'.A ∨ (k.A = k'.A ∧ k.B < k'.B))

section
variable {m : Nat}
theorem mirror_eq {k : Code} (G : Good m k) (h1 : (mirror m k).A = k.A) (h2 : (mirror m k).B = k.B) : mirror m k = k := by
  have h3 : (mirror m k).E = k.E := by
    have G' := mirror_good G
    rcases Classical.em (k.A = 0) with h3 | h3
    · rw [G.A_zero h3, G'.A_zero (h1.trans h3)]
    · have h4 : k.B ≠ 0 := fun h4 => h3 (G.B_zero h4).1
      have h5 : k.B = k.A := by rw [mirror_two h4 h3] at h1; exact h1
      rw [mirror_two h4 h3]
      show (if k.E = 0 then 0 else m + 1 - k.E) = k.E
      rcases Classical.em (k.E = 0) with h6 | h6
      · rw [ite_eq_left h6, h6]
      · obtain ⟨a, b, x1, x2, x3, x4, x5, x6, x7, x8⟩ := G.tops h3
        rw [h5] at x2 x5 x6
        have x9 := bit_lt x4 x2
        have x10 := bit_lt x6 x1
        rw [ite_eq_right h6]; omega
  generalize mirror m k = k' at *
  cases k; cases k'
  simp only at h1 h2 h3
  rw [h1, h2, h3]

theorem not_before (k k' : Code) : ¬ (k.before k' = true ∧ k'.before k = true) := by
  rintro ⟨h1, h2⟩
  have h1 := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  omega
theorem eq_of_not_before {k : Code} (G : Good m k) (h1 : ¬ k.before (mirror m k) = true) (h2 : ¬ (mirror m k).before k = true) : mirror m k = k := by
  have h1 : ¬ (k.A < (mirror m k).A ∨ (k.A = (mirror m k).A ∧ k.B < (mirror m k).B)) := fun h => h1 (decide_eq_true h)
  have h2 : ¬ ((mirror m k).A < k.A ∨ ((mirror m k).A = k.A ∧ (mirror m k).B < k.B)) := fun h => h2 (decide_eq_true h)
  exact mirror_eq G (by omega) (by omega)

/-- the codes of the drawings that agree with their mirror image, for `m = u + 3` and `h = (u + 2) / 2` -/
def fixed (u : Nat) : List Code :=
  (List.range (2 ^ ((u + 2) / 2))).map (fun a => ⟨a, a, 0⟩) ++ (List.range (if u % 2 = 0 then 2 ^ (u / 2) else 0)).map (fun a => ⟨2 ^ (u / 2) + a, 2 ^ (u / 2) + a, u / 2 + 2⟩)

theorem mem_fixed {u : Nat} {k : Code} : k ∈ fixed u ↔ Good (u + 3) k ∧ mirror (u + 3) k = k := by
  unfold fixed
  rw [List.mem_append]
  constructor
  · rintro (h1 | h1)
    · obtain ⟨a, h2, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at h2
      rcases Classical.em (a = 0) with h3 | h3
      · refine ⟨Or.inl ⟨h3, rfl, ?_⟩, mirror_zero h3⟩
        show a + 1 < 2 ^ (u + 2)
        have := Nat.two_pow_pos u
        rw [Nat.pow_add]; omega
      · obtain ⟨i, h4, h5⟩ := exists_top h3
        have h6 := bit_lt h2 (top_bit h4 h5)
        refine ⟨good_of_tops h4 h5 h4 h5 (by omega) (Or.inl rfl), ?_⟩
        rw [mirror_two (show a ≠ 0 from h3) h3]; rfl
    · obtain ⟨a, h2, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at h2
      have h3 : u % 2 = 0 := Classical.byContradiction fun h3 => by rw [ite_eq_right h3] at h2; omega
      rw [ite_eq_left h3] at h2
      have h4 := Nat.two_pow_pos (u / 2)
      have h5 : 2 ^ (u / 2) + a < 2 ^ (u / 2 + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨good_of_tops (Nat.le_add_right _ _) h5 (Nat.le_add_right _ _) h5 (by omega) (Or.inr ⟨by omega, rfl⟩), ?_⟩
      have h6 : 2 ^ (u / 2) + a ≠ 0 := by omega
      rw [mirror_two (show 2 ^ (u / 2) + a ≠ 0 from h6) h6]
      show (⟨_, _, if u / 2 + 2 = 0 then 0 else u + 3 + 1 - (u / 2 + 2)⟩ : Code) = _
      rw [ite_eq_right (by omega), show u + 3 + 1 - (u / 2 + 2) = u / 2 + 2 by omega]
  · rintro ⟨G, h1⟩
    rcases Classical.em (k.B = 0) with h2 | h2
    · obtain ⟨h3, h4⟩ := G.B_zero h2
      refine Or.inl (List.mem_map.2 ⟨0, List.mem_range.2 (Nat.two_pow_pos _), ?_⟩)
      cases k; simp only at h2 h3 h4; rw [h2, h3, h4]
    · rcases Classical.em (k.A = 0) with h3 | h3
      · -- the mirror image is a different drawing
        have h4 := G.B_lt h3
        have h5 := congrArg Code.B h1
        rw [mirror_one h2 h3] at h5
        have h5 : 2 ^ (u + 2) - (k.B + 1) = k.B := h5
        have h4 : k.B + 1 < 2 ^ (u + 2) := h4
        rw [Nat.pow_succ] at h4 h5
        omega
      · have h4 := congrArg Code.B h1
        rw [mirror_two h2 h3] at h4
        have h4 : k.A = k.B := h4
        obtain ⟨a, b, x1, x2, x3, x4, x5, x6, x7, x8⟩ := G.tops h3
        rw [← h4] at x2 x5 x6
        have x9 := bit_lt x4 x2
        have x10 := bit_lt x6 x1
        have x11 : a = b := by omega
        subst x11
        rcases x8 with x8 | ⟨x8, x12⟩
        · refine Or.inl (List.mem_map.2 ⟨k.A, List.mem_range.2 (Nat.lt_of_lt_of_le x4 (Nat.pow_le_pow_right (by decide) (by omega))), ?_⟩)
          cases k; simp only at h4 x8 ⊢; rw [← h4, x8]
        · have x13 : u / 2 = a := by omega
          refine Or.inr (List.mem_map.2 ⟨k.A - 2 ^ a, List.mem_range.2 ?_, ?_⟩)
          · rw [ite_eq_left (by omega), x13]
            rw [Nat.pow_succ] at x4; omega
          · rw [x13, Nat.add_sub_cancel' x3, ← x12]
            cases k; simp only at h4 ⊢; rw [← h4]

theorem nodup_fixed (u : Nat) : (fixed u).Nodup := by
  refine List.nodup_append.2 ⟨nodup_map_range _ (fun x y h => congrArg Code.A h) _, nodup_map_range _ (fun x y h => ?_) _, fun k h1 k' h2 h3 => ?_⟩
  · have : 2 ^ (u / 2) + x = 2 ^ (u / 2) + y := congrArg Code.A h
    omega
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 h2
    have : 0 = u / 2 + 2 := congrArg Code.E h3
    omega
theorem length_fixed (u : Nat) : (fixed u).length = if (u + 3) % 2 = 0 then 2 ^ ((u + 3 - 2) / 2) else 3 * 2 ^ ((u + 3 - 3) / 2) := by
  unfold fixed
  rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
  rcases Classical.em (u % 2 = 0) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), show (u + 3 - 3) / 2 = u / 2 by omega, show (u + 2) / 2 = u / 2 + 1 by omega, Nat.pow_succ]; omega
  · rw [ite_eq_right h, ite_eq_left (by omega), show (u + 3 - 2) / 2 = (u + 2) / 2 by omega, Nat.add_zero]

/-- one code for every pair of mirror images -/
def representatives (u : Nat) : List Code := (codes u).filter fun k => !(mirror (u + 3) k).before k

theorem mem_representatives {u : Nat} {k : Code} : k ∈ representatives u ↔ Good (u + 3) k ∧ ¬ (mirror (u + 3) k).before k = true := by
  unfold representatives
  rw [List.mem_filter, mem_codes, Bool.not_eq_true', Bool.not_eq_true]
theorem nodup_representatives (u : Nat) : (representatives u).Nodup := List.Pairwise.filter _ (nodup_codes u)
theorem length_representatives (u : Nat) : 2 * (representatives u).length = (codes u).length + (fixed u).length := by
  let μ := mirror (u + 3)
  -- three parts of the list
  have h1 : ∀ l : List Code, (∀ k ∈ l, Good (u + 3) k) →
      l.length = (l.filter fun k => (μ k).before k).length + (l.filter fun k => k.before (μ k)).length + (l.filter fun k => !((μ k).before k) && !(k.before (μ k))).length ∧
      (l.filter fun k => !((μ k).before k)).length = (l.filter fun k => k.before (μ k)).length + (l.filter fun k => !((μ k).before k) && !(k.before (μ k))).length := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons k l ih =>
      intro h
      obtain ⟨x1, x2⟩ := ih fun k h1 => h k (List.mem_cons_of_mem _ h1)
      have x3 := not_before k (μ k)
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons, List.length_cons]
      rcases Bool.eq_false_or_eq_true ((μ k).before k) with x4 | x4 <;> rcases Bool.eq_false_or_eq_true (k.before (μ k)) with x5 | x5
      · exact absurd ⟨x5, x4⟩ x3
      all_goals
        rw [x4, x5]
        simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true, List.length_cons]
        omega
  obtain ⟨h2, h3⟩ := h1 (codes u) fun k h => mem_codes.1 h
  have h4 : ((codes u).filter fun k => (μ k).before k).length = ((codes u).filter fun k => k.before (μ k)).length := by
    rw [← List.length_map μ]
    refine length_eq_of_mem ?_ (List.Pairwise.filter _ (nodup_codes u)) fun k => ?_
    · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {k k'} x1 x2 x3 x4 => x3 ?_) (List.Pairwise.filter _ (nodup_codes u)))
      have y1 := mem_codes.1 (List.mem_filter.1 x1).1
      have y2 := mem_codes.1 (List.mem_filter.1 x2).1
      have x4 : mirror (u + 3) k = mirror (u + 3) k' := x4
      rw [← mirror_mirror y1, x4, mirror_mirror y2]
    · constructor
      · intro x1
        obtain ⟨k', x2, rfl⟩ := List.mem_map.1 x1
        obtain ⟨x3, x4⟩ := List.mem_filter.1 x2
        have x5 := mem_codes.1 x3
        refine List.mem_filter.2 ⟨mem_codes.2 (mirror_good x5), ?_⟩
        show (mirror (u + 3) k').before (mirror (u + 3) (mirror (u + 3) k')) = true
        rw [mirror_mirror x5]; exact x4
      · intro x1
        obtain ⟨x3, x4⟩ := List.mem_filter.1 x1
        have x5 := mem_codes.1 x3
        refine List.mem_map.2 ⟨mirror (u + 3) k, List.mem_filter.2 ⟨mem_codes.2 (mirror_good x5), ?_⟩, mirror_mirror x5⟩
        show (mirror (u + 3) (mirror (u + 3) k)).before (mirror (u + 3) k) = true
        rw [mirror_mirror x5]; exact x4
  have h5 : ((codes u).filter fun k => !((μ k).before k) && !(k.before (μ k))).length = (fixed u).length := by
    refine length_eq_of_mem (List.Pairwise.filter _ (nodup_codes u)) (nodup_fixed u) fun k => ?_
    rw [List.mem_filter, mem_codes, mem_fixed, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    constructor
    · rintro ⟨x1, x2, x3⟩
      exact ⟨x1, eq_of_not_before x1 (by rw [show k.before (mirror (u + 3) k) = false from x3]; decide) (by rw [show (mirror (u + 3) k).before k = false from x2]; decide)⟩
    · rintro ⟨x1, x2⟩
      have x3 : k.before k = false := Bool.eq_false_iff.2 fun x3 => not_before k k ⟨x3, x3⟩
      have x4 : μ k = k := x2
      rw [x4]; exact ⟨x1, x3, x3⟩
  unfold representatives
  have h6 : ((codes u).filter fun k => !((mirror (u + 3) k).before k)).length = ((codes u).filter fun k => !((μ k).before k)).length := rfl
  omega
end

/-! ## The number of drawings -/
theorem two_cases (π : Fin 2 → Fin 2) (h : ∀ p q, π p = π q → p = q) : (∀ x, π x = 0 ↔ x = 0) ∨ (∀ x, π x = 0 ↔ ¬ x = 0) := by
  have two : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have two' : ∀ x y : Fin 2, x ≠ y → ¬ x = 0 → y = 0 := by decide
  have h1 : π 0 ≠ π 1 := fun h2 => absurd (h _ _ h2) (by decide)
  rcases Classical.em (π 0 = 0) with h2 | h2
  · left
    intro x
    rcases two x with rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => h2⟩
    · exact ⟨fun h3 => absurd (h2.trans h3.symm) h1, fun h3 => absurd h3 (by decide)⟩
  · right
    intro x
    rcases two x with rfl | rfl
    · exact ⟨fun h3 => absurd h3 h2, fun h3 => absurd rfl h3⟩
    · exact ⟨fun _ => by decide, fun _ => two' _ _ h1 h2⟩

/-- Two pages and an odd number `n = 2 m + 1` of vertices, `m ≥ 3`: the number `N` of drawings of `K_n` with the least possible number of crossings, up to symmetry. The vertices `0, …, n - 1` lie on the circle in this order.
`S D D'` means that some rotation or reflection `σ` of the circle, together with a permutation `π` of the pages, maps `D` to `D'`, up to edges between consecutive vertices. -/
theorem optimal_drawings_two_pages_count_symmetry {n m N : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1)
    (hN : 2 * N = (3 * m - 4) * 2 ^ (m - 3) + if m % 2 = 0 then 2 ^ ((m - 2) / 2) else 3 * 2 ^ ((m - 3) / 2)) (S : BookDrawing n 2 → BookDrawing n 2 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 2 → Fin 2), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin N → BookDrawing n 2, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 2 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 2, (∀ i, D.pos i = i.val) → IsCrossingNumber n 2 (crossings D) → ∃ a, S (f a) D := by
  obtain ⟨u, rfl⟩ : ∃ u, m = u + 3 := ⟨m - 3, by omega⟩
  have h0 : 0 < n := by omega
  have hl : (representatives u).length = N := by
    have h1 := length_representatives u
    rw [length_codes, length_fixed] at h1
    have h2 : (3 * (u + 3) - 4) * 2 ^ (u + 3 - 3) = (3 * u + 5) * 2 ^ u := by rw [Nat.add_sub_cancel, show 3 * (u + 3) - 4 = 3 * u + 5 by omega]
    rw [h2] at hN
    omega
  have ha : ∀ a : Fin N, a.val < (representatives u).length := fun a => by rw [hl]; exact a.isLt
  have same : ∀ x y z : Fin 2, (z = 0 ↔ x = 0) → (z = 0 ↔ y = 0) → x = y := by decide
  have diff : ∀ x y z : Fin 2, (z = 0 ↔ x = 0) → (z = 0 ↔ ¬ y = 0) → x ≠ y := by decide
  have diff' : ∀ x y z : Fin 2, (z = 0 ↔ ¬ x = 0) → (z = 0 ↔ y = 0) → x ≠ y := by decide
  have same' : ∀ x y z : Fin 2, (z = 0 ↔ ¬ x = 0) → (z = 0 ↔ ¬ y = 0) → x = y := by decide
  refine ⟨fun a => draw n (u + 3) 0 ((representatives u)[a.val]'(ha a)), fun a => ⟨fun _ => rfl, ?_⟩, fun a b h => ?_, fun D h1 h2 => ?_⟩
  · exact draw_optimal hm hn _ (mem_representatives.1 (List.getElem_mem (ha a))).1
  · obtain ⟨G, r1⟩ := mem_representatives.1 (List.getElem_mem (ha a))
    obtain ⟨G', r2⟩ := mem_representatives.1 (List.getElem_mem (ha b))
    refine Fin.ext (((nodup_representatives u).getElem_inj (hi := ha a) (hj := ha b)).1 ?_)
    obtain ⟨σ, π, h1, h2, h3⟩ := (hS _ _).1 h
    have h3 : ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (draw n (u + 3) 0 ((representatives u)[b.val]'(ha b))).page (σ i) (σ j) = π ((draw n (u + 3) 0 ((representatives u)[a.val]'(ha a))).page i j) := h3
    generalize (representatives u)[a.val]'(ha a) = k at *
    generalize (representatives u)[b.val]'(ha b) = k' at *
    rcases h1 with ⟨s, h1⟩ | ⟨s, h1⟩
    · refine (draw_inj hm hn h0 (Nat.mod_lt (0 + 2 * s) h0) G G' ?_).2
      rcases two_cases π h2 with h4 | h4
      · exact Or.inl fun i j x1 x2 => same _ _ _ ((h3 i j x1 x2) ▸ h4 _) (draw_rotate (h1 i) (h1 j))
      · exact Or.inr fun i j x1 x2 => diff' _ _ _ ((h3 i j x1 x2) ▸ h4 _) (draw_rotate (h1 i) (h1 j))
    · have hs : s < n := by rw [← h1 ⟨0, h0⟩]; exact Nat.mod_lt _ h0
      obtain ⟨t', h5, h6⟩ := draw_mirror hm hn h0 hs G' h1
      have h7 : k = mirror (u + 3) k' := by
        refine (draw_inj hm hn h0 h5 G (mirror_good G') ?_).2
        rcases two_cases π h2 with h4 | h4 <;> rcases h6 with h6 | h6
        · exact Or.inl fun i j x1 x2 => same _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
        · exact Or.inr fun i j x1 x2 => diff _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
        · exact Or.inr fun i j x1 x2 => diff' _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
        · exact Or.inl fun i j x1 x2 => same' _ _ _ ((h3 i j x1 x2) ▸ h4 _) (h6 i j (level_bounds hn x1 x2).1)
      rw [h7] at r1 ⊢
      rw [mirror_mirror G'] at r1
      exact eq_of_not_before G' r1 r2
  · obtain ⟨t, k, h3, G, p, h4⟩ := draw_complete hm hn D h1 h2
    have h5 : ∀ x y : Fin n, 1 ≤ level n x.val y.val → (D.page x y = p ↔ (draw n (u + 3) t k).page x y = 0) := by
      intro x y x1
      have x2 := x.isLt
      have x3 := y.isLt
      rcases (by unfold level at x1; omega : (x.val + 2 ≤ y.val ∧ y.val + 2 ≤ x.val + n) ∨ (y.val + 2 ≤ x.val ∧ x.val + 2 ≤ y.val + n)) with x4 | x4
      · exact h4 x y x4.1 x4.2
      · rw [D.page_symm, (draw n (u + 3) t k).page_symm]; exact h4 y x x4.1 x4.2
    have back : ∀ t, t < n → ∃ s, (t + 2 * s) % n = 0 := by
      intro t ht
      refine ⟨(n - t) * (u + 4), ?_⟩
      have x1 : 2 * ((n - t) * (u + 4)) = n * (n - t) + (n - t) := by rw [Nat.mul_left_comm, show 2 * (u + 4) = n + 1 by omega, Nat.mul_succ, Nat.mul_comm]
      rw [x1, show t + (n * (n - t) + (n - t)) = n + n * (n - t) by omega, Nat.add_mul_mod_self_left, Nat.mod_self]
    -- the permutation of the pages
    have perm : ∀ (q : Fin 2), ∃ π : Fin 2 → Fin 2, (∀ p q, π p = π q → p = q) ∧ ∀ x y : Fin 2, (x = q ↔ y = 0) → x = π y := by
      intro q
      rcases (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q with rfl | rfl
      · exact ⟨fun x => x, fun _ _ h => h, by decide⟩
      · exact ⟨fun x => if x = 0 then 1 else 0, by decide, by decide⟩
    have exch : ∀ p : Fin 2, ∃ q : Fin 2, ∀ x, x = p ↔ ¬ x = q := by decide
    rcases Classical.em ((mirror (u + 3) k).before k = true) with h6 | h6
    · -- the mirror image is the representative
      have G' := mirror_good G
      obtain ⟨a, h7, h8⟩ := List.getElem_of_mem (mem_representatives.2 ⟨G', fun h7 => by rw [mirror_mirror G] at h7; exact not_before _ _ ⟨h6, h7⟩⟩)
      obtain ⟨t', h9, h10⟩ := draw_mirror hm hn h3 h0 G (σ := fun i => ⟨(n - i.val) % n, Nat.mod_lt _ h0⟩) (s := 0) fun i => by
        show ((n - i.val) % n + i.val) % n = 0
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt i.isLt), Nat.mod_self]
      obtain ⟨s, h11⟩ := back t' h9
      let ρ : Fin n → Fin n := fun i => ⟨(i.val + s) % n, Nat.mod_lt _ h0⟩
      let σ : Fin n → Fin n := fun i => ⟨(n - (ρ i).val) % n, Nat.mod_lt _ h0⟩
      have h12 : ∀ i j : Fin n, 1 ≤ level n i.val j.val → 1 ≤ level n (ρ i).val (ρ j).val := fun i j h => by
        show 1 ≤ level n ((i.val + s) % n) ((j.val + s) % n)
        rw [level_rotate i.isLt j.isLt]; exact h
      have h13 : ∀ i : Fin n, ((σ i).val + (ρ i).val) % n = 0 := fun i => by
        show ((n - (ρ i).val) % n + (ρ i).val) % n = 0
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (ρ i).isLt), Nat.mod_self]
      have h14 : ∀ i j : Fin n, 1 ≤ level n i.val j.val → 1 ≤ level n (σ i).val (σ j).val := fun i j h => by
        rw [level_reflect (ρ i).isLt (ρ j).isLt (σ i).isLt (σ j).isLt (h13 i) (h13 j)]; exact h12 i j h
      have h15 : ∀ i j : Fin n, (draw n (u + 3) t' (mirror (u + 3) k)).page (ρ i) (ρ j) = 0 ↔ (draw n (u + 3) 0 (mirror (u + 3) k)).page i j = 0 := fun i j => by
        have := draw_rotate (n := n) (m := u + 3) (t := t') (s := s) (k := mirror (u + 3) k) (i := i) (j := j) (i' := ρ i) (j' := ρ j) rfl rfl
        rwa [h11] at this
      have h16 : ∃ q : Fin 2, ∀ i j : Fin n, 1 ≤ level n i.val j.val → (D.page (σ i) (σ j) = q ↔ (draw n (u + 3) 0 (mirror (u + 3) k)).page i j = 0) := by
        rcases h10 with h10 | h10
        · exact ⟨p, fun i j x1 => (h5 _ _ (h14 i j x1)).trans ((h10 _ _ (h12 i j x1)).trans (h15 i j))⟩
        · obtain ⟨q, hq⟩ := exch p
          refine ⟨q, fun i j x1 => ?_⟩
          have x2 := (hq _).symm.trans ((h5 _ _ (h14 i j x1)).trans (h10 _ _ (h12 i j x1)))
          exact (Decidable.not_iff_not.1 x2).trans (h15 i j)
      obtain ⟨q, h17⟩ := h16
      obtain ⟨π, h18, h19⟩ := perm q
      refine ⟨⟨a, by rw [← hl]; exact h7⟩, (hS _ _).2 ⟨σ, π, Or.inr ⟨(n - s % n) % n, fun i => ?_⟩, h18, fun i j x1 x2 => h19 _ _ ?_⟩⟩
      · have x1 := h13 i
        have x2 : ((σ i).val + (i.val + s) % n) % n = 0 := x1
        rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.add_mod_mod] at x2
        have x3 := Nat.mod_lt s h0
        have x4 : ((σ i).val + i.val + s % n + (n - s % n)) % n = (n - s % n) % n := by rw [← Nat.mod_add_mod, x2, Nat.zero_add]
        rw [show (σ i).val + i.val + s % n + (n - s % n) = (σ i).val + i.val + n by omega, Nat.add_mod_right] at x4
        exact x4
      · show _ ↔ (draw n (u + 3) 0 ((representatives u)[a])).page i j = 0
        rw [h8]; exact h17 i j (level_bounds hn x1 x2).1
    · obtain ⟨a, h7, h8⟩ := List.getElem_of_mem (mem_representatives.2 ⟨G, h6⟩)
      obtain ⟨s, h11⟩ := back t h3
      let ρ : Fin n → Fin n := fun i => ⟨(i.val + s) % n, Nat.mod_lt _ h0⟩
      have h12 : ∀ i j : Fin n, 1 ≤ level n i.val j.val → 1 ≤ level n (ρ i).val (ρ j).val := fun i j h => by
        show 1 ≤ level n ((i.val + s) % n) ((j.val + s) % n)
        rw [level_rotate i.isLt j.isLt]; exact h
      have h15 : ∀ i j : Fin n, (draw n (u + 3) t k).page (ρ i) (ρ j) = 0 ↔ (draw n (u + 3) 0 k).page i j = 0 := fun i j => by
        have := draw_rotate (n := n) (m := u + 3) (t := t) (s := s) (k := k) (i := i) (j := j) (i' := ρ i) (j' := ρ j) rfl rfl
        rwa [h11] at this
      obtain ⟨π, h18, h19⟩ := perm p
      refine ⟨⟨a, by rw [← hl]; exact h7⟩, (hS _ _).2 ⟨ρ, π, Or.inl ⟨s, fun _ => rfl⟩, h18, fun i j x1 x2 => h19 _ _ ?_⟩⟩
      show _ ↔ (draw n (u + 3) 0 ((representatives u)[a])).page i j = 0
      rw [h8]; exact (h5 _ _ (h12 i j (level_bounds hn x1 x2).1)).trans (h15 i j)
end KPageCrossing
