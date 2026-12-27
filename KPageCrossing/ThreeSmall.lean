import KPageCrossing.ThreeOrbits
/-! Three pages and `n ≥ 7` vertices, where `n` is not divisible by `3`: the number of all drawings with the least possible number of crossings. The previous files contain the proof for `n ≥ 10`.
For `n = 7` and `n = 8` all drawings are found by a search over the pages of the diagonals, which is computed by the kernel of Lean. -/
namespace KPageCrossing
namespace Small

/-! ## The search -/
/-- the list `g (i - 1), …, g 0` -/
def down (g : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => g i :: down g i
/-- the sum of the binary digits of `r` at the places where `p` stands in the list -/
def hits (p : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: c, r => (if x = p then r % 2 else 0) + hits p c (r / 2)
/-- The diagonals have the numbers `0, 1, 2, …`, and `c` is the list of the pages of the first ones in reverse order. The list `rs` contains a number for every further diagonal, and its binary digits say which of the earlier diagonals are crossed.
The result contains the pages of all diagonals in reverse order, for all drawings with at most `z` further crossings in which the pages `0, 1, 2` appear in this order for the first time. The pages in `c` are the first `u` ones. -/
def search : List Nat → List Nat → Nat → Nat → List (List Nat)
  | [], c, _, _ => [c]
  | r :: rs, c, u, z => [0, 1, 2].flatMap fun p => if p ≤ u ∧ hits p c r ≤ z then search rs (p :: c) (max u (p + 1)) (z - hits p c r) else []
/-- the number of the crossings of the diagonals `i, i + 1, …` with earlier ones, if `g j` is the page of the diagonal `j` -/
def cost (g : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, i => hits (g i) (down g i) r + cost g rs (i + 1)

theorem down_congr {g g' : Nat → Nat} : ∀ {i : Nat}, (∀ j, j < i → g j = g' j) → down g i = down g' i
  | 0, _ => rfl
  | i + 1, h => by rw [down, down, h i (Nat.lt_succ_self i), down_congr fun j hj => h j (Nat.lt_succ_of_lt hj)]
theorem down_inj {g g' : Nat → Nat} : ∀ {i : Nat}, down g i = down g' i → ∀ j, j < i → g j = g' j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, h, j, hj => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h3 | h3
    · exact down_inj h2 j h3
    · rw [h3]; exact h1
theorem hits_perm {g ρ : Nat → Nat} (hg : ∀ i, g i < 3) (P : Perm3 ρ) {p : Nat} (hp : p < 3) : ∀ i r, hits (ρ p) (down (fun j => ρ (g j)) i) r = hits p (down g i) r
  | 0, _ => rfl
  | i + 1, r => by
    rw [down, down, hits, hits, hits_perm hg P hp i (r / 2)]
    by_cases h : g i = p
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (P.inj _ _ (hg i) hp h')]
/-- the permutation that interchanges `a` and `b` -/
def change (a b x : Nat) : Nat := if x = a then b else if x = b then a else x
theorem change_inj {a b x y : Nat} (h : change a b x = change a b y) : x = y := by unfold change at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
theorem perm_change {ρ : Nat → Nat} (P : Perm3 ρ) {a b : Nat} (ha : a < 3) (hb : b < 3) : Perm3 fun x => change a b (ρ x) :=
  ⟨fun i hi => by have := P.lt i hi; show change a b (ρ i) < 3; unfold change; split <;> (try split) <;> omega, fun i j hi hj h => P.inj i j hi hj (change_inj h)⟩
/-- the search finds every drawing, up to a permutation of the pages -/
theorem search_sound {g : Nat → Nat} (hg : ∀ i, g i < 3) : ∀ (rs : List Nat) (i : Nat) (ρ : Nat → Nat) (u z : Nat), Perm3 ρ → (∀ j, j < i → ρ (g j) < u) → cost g rs i ≤ z →
    ∃ ρ', Perm3 ρ' ∧ down (fun j => ρ' (g j)) (i + rs.length) ∈ search rs (down (fun j => ρ (g j)) i) u z
  | [], i, ρ, u, z, P, _, _ => ⟨ρ, P, List.mem_singleton.2 rfl⟩
  | r :: rs, i, ρ, u, z, P, hu, hz => by
    -- the page of the diagonal `i` is one of the first `u` pages or the next one
    obtain ⟨ρ₁, P₁, h1, h2⟩ : ∃ ρ₁, Perm3 ρ₁ ∧ (∀ j, j < i → ρ₁ (g j) = ρ (g j)) ∧ ρ₁ (g i) ≤ u := by
      rcases Nat.lt_or_ge u (ρ (g i)) with h | h
      · have h3 := P.lt _ (hg i)
        refine ⟨_, perm_change P (a := ρ (g i)) (b := u) h3 (by omega), fun j hj => ?_, ?_⟩
        · have := hu j hj
          show change _ _ _ = _
          rw [change, ite_eq_right (by omega), ite_eq_right (by omega)]
        · show change _ _ _ ≤ _
          rw [change, ite_eq_left rfl]; exact Nat.le_refl _
      · exact ⟨ρ, P, fun _ _ => rfl, h⟩
    rw [cost] at hz
    have e := hits_perm hg P₁ (hg i) i r
    obtain ⟨ρ', P', h3⟩ := search_sound hg rs (i + 1) ρ₁ (max u (ρ₁ (g i) + 1)) (z - hits (g i) (down g i) r) P₁ (fun j hj => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h4 | h4
      · rw [h1 j h4]; have := hu j h4; omega
      · rw [h4]; omega) (by omega)
    refine ⟨ρ', P', ?_⟩
    rw [← down_congr h1, List.length_cons, show i + (rs.length + 1) = i + 1 + rs.length by omega]
    refine List.mem_flatMap.2 ⟨ρ₁ (g i), ?_, ?_⟩
    · have := P₁.lt _ (hg i)
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · rw [e, ite_eq_left ⟨h2, by omega⟩]; exact h3

/-! ## The crossings -/
/-- The number of the diagonal between the vertices `a < b`. Long diagonals have small numbers. -/
def ix (n a b : Nat) : Nat := if 2 * (b - a) ≤ n then n * (n - 1) / 2 - (b - a) * n + a else n * (n - 1) / 2 - (n - (b - a)) * n + b
/-- the pairs of crossing diagonals, where `32 i + j` stands for the diagonals `i` and `j < i` -/
def crossPairs (n : Nat) : List Nat := (List.range n).flatMap fun d => (List.range d).flatMap fun c => (List.range c).flatMap fun b => (List.range b).map fun a =>
  32 * max (ix n a c) (ix n b d) + min (ix n a c) (ix n b d)
/-- the pairs that belong to the numbers in the search -/
def rowPairs (i : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | j + 1, r => if r % 2 = 1 then (32 * i + j) :: rowPairs i j (r / 2) else rowPairs i j (r / 2)
def allPairs : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, i => rowPairs i i r ++ allPairs rs (i + 1)
/-- `1` if the two diagonals have the same page, otherwise `0` -/
def eqPage (g : Nat → Nat) (x : Nat) : Nat := if g (x / 32) = g (x % 32) then 1 else 0
theorem eqPage_pair (g : Nat → Nat) (i : Nat) {j : Nat} (h : j < 32) : eqPage g (32 * i + j) = if g i = g j then 1 else 0 := by
  unfold eqPage; rw [show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega]
theorem rowPairs_sum (g : Nat → Nat) (i : Nat) : ∀ j r, j ≤ 32 → Sm (rowPairs i j r) (eqPage g) = hits (g i) (down g j) r
  | 0, _, _ => rfl
  | j + 1, r, h => by
    rw [rowPairs, down, hits, ← rowPairs_sum g i j (r / 2) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one r with h1 | h1
    · rw [h1, ite_eq_right (by decide), ite_self, Nat.zero_add]
    · rw [h1, ite_eq_left rfl, Sm_cons, eqPage_pair g i (by omega)]; congr 1; simp only [eq_comm]
theorem allPairs_sum (g : Nat → Nat) : ∀ rs i, i + rs.length ≤ 32 → Sm (allPairs rs i) (eqPage g) = cost g rs i
  | [], _, _ => rfl
  | r :: rs, i, h => by
    rw [List.length_cons] at h
    rw [allPairs, Sm_append, rowPairs_sum g i i r (by omega), allPairs_sum g rs (i + 1) (by omega), cost]

/-! ## Drawings and their codes -/
/-- the digit of `C` to the base `3` at the place `i` -/
def digit (C i : Nat) : Nat := Nat.mod (Nat.div C (Nat.pow 3 i)) 3
theorem digit_lt (C i : Nat) : digit C i < 3 := Nat.mod_lt _ (by decide)
/-- the drawing with the code `C`: the diagonal with the number `i` has the page `digit C i` -/
def draw (n C : Nat) : BookDrawing n 3 where
  pos i := i.val
  pos_inj _ _ h := Fin.ext h
  page i j := ⟨digit C (ix n (min i.val j.val) (max i.val j.val)), digit_lt _ _⟩
  page_symm i j := by simp only [Nat.min_comm, Nat.max_comm]
/-- a number that depends only on which diagonals have the same page as one of the diagonals `0, 1, 2, 3` -/
def pattern (C : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => 16 * pattern C i + ((if digit C i = digit C 0 then 1 else 0) + (if digit C i = digit C 1 then 2 else 0) + (if digit C i = digit C 2 then 4 else 0) + if digit C i = digit C 3 then 8 else 0)
theorem pattern_congr {C C' K : Nat} (hK : 4 ≤ K) (h : ∀ i j, i < K → j < K → (digit C i = digit C j ↔ digit C' i = digit C' j)) : ∀ i, i ≤ K → pattern C i = pattern C' i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pattern, pattern, pattern_congr hK h i (by omega)]
    simp only [h i 0 hi (by omega), h i 1 hi (by omega), h i 2 hi (by omega), h i 3 hi (by omega)]
/-- the rotations (`s < n`) and the reflections (`n ≤ s < 2 n`) of the vertices -/
def dihedral (n s a : Nat) : Nat := if s < n then (a + s) % n else (s - n + (n - a)) % n
/-- the number of the diagonal `d` after the map `s` -/
def moved (n s : Nat) (d : Nat × Nat) : Nat := ix n (min (dihedral n s d.1) (dihedral n s d.2)) (max (dihedral n s d.1) (dihedral n s d.2))

/-- What is computed for `n = 7` and for `n = 8`. Here `z` is the least possible number of crossings, `dl` is the list of the diagonals, and `rows` contains the numbers for the search.
`codes` contains the codes of all drawings with `z` crossings, and `reps` contains one of them for every orbit.
The second number in a pair in `codes` is `27 (32 r + s) + p`. It says that the map `s` and the permutation of the pages with the code `p` belong to the drawing with the number `r` in `reps`. -/
structure Data (n z : Nat) (dl : List (Nat × Nat)) (rows reps : List Nat) (codes : List (Nat × Nat)) : Prop where
  pos : 0 < n
  number : Z24 3 n = 24 * z
  length : 4 ≤ rows.length ∧ rows.length ≤ 32
  -- the numbers of the diagonals
  diag : ∀ b, b < n → ∀ a, a < n → a + 2 ≤ b → b + 2 ≤ a + n → ix n a b < rows.length ∧ dl.getD (ix n a b) (0, 0) = (a, b)
  diag' : ∀ i, i < rows.length → (dl.getD i (0, 0)).1 + 2 ≤ (dl.getD i (0, 0)).2 ∧ (dl.getD i (0, 0)).2 + 2 ≤ (dl.getD i (0, 0)).1 + n ∧ (dl.getD i (0, 0)).2 < n ∧
    ix n (dl.getD i (0, 0)).1 (dl.getD i (0, 0)).2 = i
  pairs : (crossPairs n).isPerm (allPairs rows 0) = true
  -- the result of the search
  all : search rows [] 0 z = codes.map fun x => down (digit x.1) rows.length
  cost : ∀ x, x ∈ codes → Sm (allPairs rows 0) (eqPage (digit x.1)) = z
  pages : ∀ x, x ∈ codes → ∀ q, q < 3 → ∃ i, i < rows.length ∧ digit x.1 i = q
  diff : (codes.map fun x => pattern x.1 rows.length).Nodup
  -- the orbits
  sub : ∀ R, R ∈ reps → R ∈ codes.map Prod.fst
  orbit : ∀ x, x ∈ codes → x.2 / 864 < reps.length ∧ x.2 / 27 % 32 < 2 * n ∧ (∀ i, i < 3 → ∀ j, j < 3 → digit (x.2 % 27) i = digit (x.2 % 27) j → i = j) ∧
    ∀ i, i < rows.length → digit (reps.getD (x.2 / 864) 0) i = digit (x.2 % 27) (digit x.1 (moved n (x.2 / 27 % 32) (dl.getD i (0, 0))))
  diff' : reps.Pairwise fun R R' => ∀ s, s < 2 * n → ∃ i, i < rows.length ∧ ∃ j, j < rows.length ∧
    ¬(digit R i = digit R j ↔ digit R' (moved n s (dl.getD i (0, 0))) = digit R' (moved n s (dl.getD j (0, 0))))

/-- the pages of the diagonals are given by `g` -/
def Via {n : Nat} (D : BookDrawing n 3) (g : Nat → Nat) : Prop := ∀ i j : Fin n, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (D.page i j).val = g (ix n i.val j.val)
theorem via_draw (n C : Nat) : Via (draw n C) (digit C) := fun i j h _ => by
  show digit C (ix n (min i.val j.val) (max i.val j.val)) = _
  rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]

section
variable {n z : Nat} {dl : List (Nat × Nat)} {rows reps : List Nat} {codes : List (Nat × Nat)} (W : Data n z dl rows reps codes)
include W
theorem Data.via (D : BookDrawing n 3) : Via D fun i => D.col W.pos (dl.getD i (0, 0)).1 (dl.getD i (0, 0)).2 := fun i j h1 h2 => by
  show _ = D.col W.pos (dl.getD (ix n i.val j.val) (0, 0)).1 (dl.getD (ix n i.val j.val) (0, 0)).2
  rw [(W.diag j.val j.isLt i.val i.isLt h1 h2).2]; exact (D.col_val W.pos i j).symm
theorem Data.same {D D' : BookDrawing n 3} {g g' : Nat → Nat} (h : Via D g) (h' : Via D' g') : SamePages D D' ↔ ∀ i j, i < rows.length → j < rows.length → (g i = g j ↔ g' i = g' j) := by
  constructor
  · intro H i j hi hj
    obtain ⟨a1, a2, a3, a4⟩ := W.diag' i hi
    obtain ⟨b1, b2, b3, b4⟩ := W.diag' j hj
    have := H ⟨(dl.getD i (0, 0)).1, by omega⟩ ⟨_, a3⟩ ⟨(dl.getD j (0, 0)).1, by omega⟩ ⟨_, b3⟩ a1 a2 b1 b2
    rw [Fin.ext_iff, Fin.ext_iff, h _ _ a1 a2, h _ _ b1 b2, h' _ _ a1 a2, h' _ _ b1 b2] at this
    simpa only [a4, b4] using this
  · intro H i j x y a1 a2 a3 a4
    rw [Fin.ext_iff, Fin.ext_iff, h _ _ a1 a2, h _ _ a3 a4, h' _ _ a1 a2, h' _ _ a3 a4]
    exact H _ _ (W.diag _ j.isLt _ i.isLt a1 a2).1 (W.diag _ y.isLt _ x.isLt a3 a4).1
theorem Data.crossings_eq {D : BookDrawing n 3} (hD : ∀ i, D.pos i = i.val) {g : Nat → Nat} (h : Via D g) : crossings D = Sm (allPairs rows 0) (eqPage g) := by
  have hg : ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → b < n → ix n a b < 32 ∧ D.col W.pos a b = g (ix n a b) := fun a b h1 h2 h3 => by
    have h4 : a < n := by omega
    exact ⟨Nat.lt_of_lt_of_le (W.diag b h3 a h4 h1 h2).1 W.length.2, (D.col_val W.pos ⟨a, h4⟩ ⟨b, h3⟩).trans (h ⟨a, h4⟩ ⟨b, h3⟩ h1 h2)⟩
  have e : Sm (allPairs rows 0) (eqPage g) = Sm (crossPairs n) (eqPage g) := ((List.isPerm_iff.1 W.pairs).map (eqPage g)).sum_nat.symm
  rw [natural_order W.pos D hD, e]
  simp only [crossPairs, Sm_flatMap, Sm_range, Sm_map]
  refine t4_congr (F := fun a b c d => if D.col W.pos a c = D.col W.pos b d then 1 else 0)
    (G := fun a b c d => eqPage g (32 * max (ix n a c) (ix n b d) + min (ix n a c) (ix n b d))) fun a b c d h1 h2 h3 h4 => ?_
  obtain ⟨i1, i2⟩ := hg a c (by omega) (by omega) (by omega)
  obtain ⟨i3, i4⟩ := hg b d (by omega) (by omega) (by omega)
  rw [i2, i4]
  rcases Nat.le_total (ix n a c) (ix n b d) with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_left h, eqPage_pair g _ i1]; simp only [eq_comm]
  · rw [Nat.max_eq_left h, Nat.min_eq_right h, eqPage_pair g _ i3]
theorem Data.optimal {D : BookDrawing n 3} : IsCrossingNumber n 3 (crossings D) ↔ crossings D = z := by
  rw [isCrossingNumber_iff (by decide), W.number]; omega
theorem Data.good : ∀ D, D ∈ (codes.map fun x => draw n x.1) → (∀ i, D.pos i = i.val) ∧ IsCrossingNumber n 3 (crossings D) := fun D hD => by
  obtain ⟨x, h, rfl⟩ := List.mem_map.1 hD
  exact ⟨fun _ => rfl, W.optimal.2 ((W.crossings_eq (fun _ => rfl) (via_draw n x.1)).trans (W.cost x h))⟩
/-- the search finds all drawings -/
theorem Data.mem (D : BookDrawing n 3) (h1 : ∀ i, D.pos i = i.val) (h2 : IsCrossingNumber n 3 (crossings D)) : ∃ x, x ∈ codes ∧ SamePages D (draw n x.1) := by
  have v := W.via D
  obtain ⟨ρ, P, h3⟩ := search_sound (g := fun i => D.col W.pos (dl.getD i (0, 0)).1 (dl.getD i (0, 0)).2) (fun i => D.col_lt W.pos _ _) rows 0 id 0 z Perm3.id (fun j hj => absurd hj (Nat.not_lt_zero _)) (by
    rw [← allPairs_sum _ _ _ (by have := W.length; omega), ← W.crossings_eq h1 v, W.optimal.1 h2]; exact Nat.le_refl _)
  rw [Nat.zero_add] at h3
  have h4 : down (fun i => ρ (D.col W.pos (dl.getD i (0, 0)).1 (dl.getD i (0, 0)).2)) rows.length ∈ codes.map fun x => down (digit x.1) rows.length := W.all ▸ h3
  obtain ⟨x, h5, h6⟩ := List.mem_map.1 h4
  refine ⟨x, h5, (W.same v (via_draw n x.1)).2 fun i j hi hj => ?_⟩
  rw [down_inj h6 i hi, down_inj h6 j hj]
  exact ⟨fun e => congrArg ρ e, fun e => P.inj _ _ (D.col_lt W.pos _ _) (D.col_lt W.pos _ _) e⟩
theorem Data.mem' (D : BookDrawing n 3) (h1 : ∀ i, D.pos i = i.val) (h2 : IsCrossingNumber n 3 (crossings D)) : ∃ D', D' ∈ (codes.map fun x => draw n x.1) ∧ SamePages D D' := by
  obtain ⟨x, h3, h4⟩ := W.mem D h1 h2
  exact ⟨_, List.mem_map.2 ⟨x, h3, rfl⟩, h4⟩
/-- drawings with the same pages differ by a permutation of the pages -/
theorem Data.exists_perm {D D' : BookDrawing n 3} (h1 : ∀ i, D.pos i = i.val) (h2 : IsCrossingNumber n 3 (crossings D)) (h : SamePages D D') :
    ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j) := by
  refine h.perm_of_all W.pos fun q => ?_
  obtain ⟨x, h3, h4⟩ := W.mem D h1 h2
  have h5 := (W.same (W.via D) (via_draw n x.1)).1 h4
  -- three diagonals with different pages
  obtain ⟨i, hi, ei⟩ := W.pages x h3 0 (by decide)
  obtain ⟨j, hj, ej⟩ := W.pages x h3 1 (by decide)
  obtain ⟨k, hk, ek⟩ := W.pages x h3 2 (by decide)
  have a1 := h5 i j hi hj; have a2 := h5 i k hi hk; have a3 := h5 j k hj hk
  rw [ei, ej] at a1; rw [ei, ek] at a2; rw [ej, ek] at a3
  have lt : ∀ i, D.col W.pos (dl.getD i (0, 0)).1 (dl.getD i (0, 0)).2 < 3 := fun i => D.col_lt W.pos _ _
  have b1 := lt i; have b2 := lt j; have b3 := lt k
  have find : ∀ i, i < rows.length → D.col W.pos (dl.getD i (0, 0)).1 (dl.getD i (0, 0)).2 = q.val → ∃ x : Nat × Nat, x.1 + 2 ≤ x.2 ∧ x.2 + 2 ≤ x.1 + n ∧ D.col W.pos x.1 x.2 = q.val :=
    fun i hi e => ⟨dl.getD i (0, 0), (W.diag' i hi).1, (W.diag' i hi).2.1, e⟩
  have := q.isLt
  rcases (by omega : D.col W.pos (dl.getD i (0, 0)).1 (dl.getD i (0, 0)).2 = q.val ∨ D.col W.pos (dl.getD j (0, 0)).1 (dl.getD j (0, 0)).2 = q.val ∨
    D.col W.pos (dl.getD k (0, 0)).1 (dl.getD k (0, 0)).2 = q.val) with e | e | e
  · exact find i hi e
  · exact find j hj e
  · exact find k hk e
theorem Data.count {N : Nat} (hN : codes.length = N) (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j)) :
    ∃ f : Fin N → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D :=
  fun_of_list _ (by rw [List.length_map, hN]) W.good
    (List.pairwise_map.2 ((List.pairwise_map.1 W.diff).imp fun {x y} h H => h (pattern_congr W.length.1 ((W.same (via_draw n x.1) (via_draw n y.1)).1 H) _ (Nat.le_refl _)))) W.mem' W.exists_perm S hS

/-! ## Rotations and reflections -/
omit W in
def dmap (h0 : 0 < n) (s : Nat) : Fin n → Fin n := if s < n then turn h0 s else mirr h0 (s - n)
omit W in
theorem dmap_val (h0 : 0 < n) (s : Nat) (i : Fin n) : (dmap h0 s i).val = dihedral n s i.val := by unfold dmap dihedral; split <;> rfl
omit W in
theorem maps_iff (h0 : 0 < n) {D D' : BookDrawing n 3} : rots h0 D D' + refs h0 D D' ≠ 0 ↔ ∃ s, s < 2 * n ∧ SamePages D (D'.pull (dmap h0 s)) := by
  have h1 : rots h0 D D' ≠ 0 ↔ _ := cntN_pos
  have h2 : refs h0 D D' ≠ 0 ↔ _ := cntN_pos
  constructor
  · intro h
    rcases (by omega : rots h0 D D' ≠ 0 ∨ refs h0 D D' ≠ 0) with h | h
    · obtain ⟨a, ha, h3⟩ := h1.1 h
      exact ⟨a, by omega, by rw [dmap, ite_eq_left ha]; exact h3⟩
    · obtain ⟨a, ha, h3⟩ := h2.1 h
      exact ⟨n + a, by omega, by rw [dmap, ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact h3⟩
  · rintro ⟨s, hs, h⟩
    unfold dmap at h
    by_cases h3 : s < n
    · rw [ite_eq_left h3] at h
      have := h1.2 ⟨s, h3, h⟩; omega
    · rw [ite_eq_right h3] at h
      have := h2.2 ⟨s - n, by omega, h⟩; omega
theorem Data.via_pull (C s : Nat) : Via ((draw n C).pull (dmap W.pos s)) fun i => digit C (moved n s (dl.getD i (0, 0))) := fun i j h1 h2 => by
  show digit C (ix n (min (dmap W.pos s i).val (dmap W.pos s j).val) (max (dmap W.pos s i).val (dmap W.pos s j).val)) = digit C (moved n s (dl.getD (ix n i.val j.val) (0, 0)))
  rw [(W.diag j.val j.isLt i.val i.isLt h1 h2).2, dmap_val, dmap_val]; rfl
theorem Data.count_symmetry {M : Nat} (hM : reps.length = M) (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 3 → Fin 3), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin M → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := by
  refine fun_of_orbits W.pos (R := reps.map (draw n)) W.good W.mem' (fun D hD => ?_) (List.pairwise_map.2 (W.diff'.imp fun {R R'} H => ?_)) (fun D hD => ?_) (by rw [List.length_map, hM]) W.exists_perm S hS
  · obtain ⟨R, h1, rfl⟩ := List.mem_map.1 hD
    obtain ⟨x, h2, rfl⟩ := List.mem_map.1 (W.sub R h1)
    exact List.mem_map.2 ⟨x, h2, rfl⟩
  · refine Decidable.byContradiction fun h => ?_
    obtain ⟨s, hs, h1⟩ := (maps_iff W.pos).1 h
    obtain ⟨i, hi, j, hj, h2⟩ := H s hs
    exact h2 ((W.same (via_draw n R) (W.via_pull R' s)).1 h1 i j hi hj)
  · obtain ⟨x, h1, rfl⟩ := List.mem_map.1 hD
    obtain ⟨h2, h3, h4, h5⟩ := W.orbit x h1
    refine ⟨_, List.mem_map.2 ⟨reps.getD (x.2 / 864) 0, ?_, rfl⟩, (maps_iff W.pos).2 ⟨_, h3, (W.same (via_draw n _) (W.via_pull x.1 _)).2 fun i j hi hj => ?_⟩⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; exact List.getElem_mem h2
    · rw [h5 i hi, h5 j hj]
      exact ⟨fun e => h4 _ (digit_lt _ _) _ (digit_lt _ _) e, fun e => congrArg _ e⟩
end

/-! ## The computation -/
def dl7 : List (Nat × Nat) := [(0, 3), (1, 4), (2, 5), (3, 6), (0, 4), (1, 5), (2, 6), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (0, 5), (1, 6)]
def rows7 : List Nat := [0, 1, 3, 3, 3, 19, 51, 34, 35, 289, 289, 289, 289, 4385]
def reps7 : List Nat := [3861819, 2033487, 1738242, 2269683]
def codes7 : List (Nat × Nat) := [
  (3861819, 21), (2033487, 885), (1738242, 1749), (2269683, 2613), (3864006, 1176), (2092536, 2904), (2053170, 312), (3859635, 1207), (3872757, 38), (1974441, 343), (1738245, 2935), (2269686, 1766), (3864009, 2630), (2092539, 902),
  (3859590, 1830), (3866151, 2694), (3826785, 102), (3885834, 1068), (2269641, 966), (3863964, 2796), (2801082, 204), (3859671, 2827), (3866232, 1847), (3767817, 1099), (4122111, 119), (3885915, 2711), (675399, 235), (3864045, 983),
  (3865017, 1047), (3766602, 1911), (3943749, 2775), (2880867, 183), (4475190, 1149), (3884700, 2877), (3871578, 285), (3859914, 1006), (3866475, 2840), (3768060, 2734), (3413766, 142), (3945207, 1112), (3886158, 1870), (3862101, 248),
  (3859644, 2653), (3846522, 61), (3866205, 1220), (1738254, 925), (2269695, 2948), (3864018, 1789), (1915401, 356)]
theorem data7 : Data 7 2 dl7 rows7 reps7 codes7 where
  pos := by decide +kernel
  number := by decide +kernel
  length := by decide +kernel
  diag := by decide +kernel
  diag' := by decide +kernel
  pairs := by decide +kernel
  all := by decide +kernel
  cost := by decide +kernel
  pages := by decide +kernel
  diff := by decide +kernel
  sub := by decide +kernel
  orbit := by decide +kernel
  diff' := by decide +kernel
def dl8 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (0, 5), (1, 6), (2, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (0, 6), (1, 7)]
def rows8 : List Nat := [0, 1, 3, 7, 6, 7, 39, 99, 99, 99, 611, 1635, 1090, 1091, 1601, 16961, 16961, 16961, 16961, 279105]
def reps8 : List Nat := [1264019157, 1522299483, 1525488129, 1264196304, 1651616793]
def codes8 : List (Nat × Nat) := [
  (1264019157, 21), (1522299483, 885), (1267207803, 993), (1525488129, 1749), (1264196304, 2613), (1651616793, 3477), (1522476630, 3822), (1264021344, 2721), (1268804313, 3585), (1267209990, 3714), (1264198491, 258), (1651618980, 1230),
  (1268981460, 1122), (1656401949, 1986), (1656388668, 289), (2818650135, 1261), (1670737575, 1153), (2832999042, 2017), (1268981301, 3853), (1656401790, 2630), (2818663257, 3494), (1651605861, 3745), (1656388830, 2738), (1670737737, 3602),
  (1264198494, 1766), (1651618983, 1010), (1268981463, 902), (1656401952, 38), (2745862599, 102), (2831956041, 1074), (2746925481, 966), (2833018923, 1830), (2745921648, 2802), (2875061811, 3666), (2832015090, 3795), (2745863328, 2694),
  (2747457651, 3558), (2746926210, 3687), (2745922377, 231), (2875062540, 1203), (2747516700, 1095), (2876656863, 1959), (1656388677, 1789), (2818650144, 1033), (1670737584, 925), (2832999051, 61), (2818669827, 3758), (2746925292, 3625),
  (2833018734, 2761), (2831936412, 3517), (1670737827, 3866), (2832999294, 2653), (2745862653, 2030), (2831956095, 1274), (2746925535, 1166), (2833018977, 302)]
theorem data8 : Data 8 5 dl8 rows8 reps8 codes8 where
  pos := by decide +kernel
  number := by decide +kernel
  length := by decide +kernel
  diag := by decide +kernel
  diag' := by decide +kernel
  pairs := by decide +kernel
  all := by decide +kernel
  cost := by decide +kernel
  pages := by decide +kernel
  diff := by decide +kernel
  sub := by decide +kernel
  orbit := by decide +kernel
  diff' := by decide +kernel
end Small

/-! ## The theorems -/
/-- Three pages and `n ≥ 7` vertices, where `3` does not divide `n`. With `m = ⌊(n - 1) / 3⌋` and `a = 3 * 2 ^ ((n - 1) / 2)` for odd `n` and `a = 17 * 2 ^ ((n - 6) / 2)` for even `n`, let `N = a - (2 m + 13) 2 ^ (m - 2)` if `n = 3 m + 1` and `N = a - (5 m + 17) 2 ^ (m - 2)` if `n = 3 m + 2`.
Then there are exactly `n N` drawings of `K_n` with the vertices `0, …, n - 1` in this order and with the least possible number of crossings.
Here `S D D'` means that `D` and `D'` are the same drawing up to a permutation of the pages, if edges between consecutive vertices on the circle are not considered. -/
theorem optimal_drawings_three_pages_count {n m N : Nat} (hn : 7 ≤ n) (hd : ¬ 3 ∣ n) (hm : m = (n - 1) / 3)
    (hN : N + (if n % 3 = 1 then 2 * m + 13 else 5 * m + 17) * 2 ^ (m - 2) = if n % 2 = 1 then 3 * 2 ^ ((n - 1) / 2) else 17 * 2 ^ ((n - 6) / 2))
    (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ π : Fin 3 → Fin 3, (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page i j = π (D.page i j)) :
    ∃ f : Fin (n * N) → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := by
  rcases (by omega : n = 7 ∨ n = 8 ∨ 10 ≤ n) with rfl | rfl | h
  · obtain rfl : m = 2 := hm
    obtain rfl : N = 7 := by simpa using hN
    exact Small.data7.count rfl S hS
  · obtain rfl : m = 2 := hm
    obtain rfl : N = 7 := by simpa using hN
    exact Small.data8.count rfl S hS
  · exact three_pages_count (by omega) (count_form (by omega) (by omega) hN) S hS

/-- The same as `optimal_drawings_three_pages_count`, but now the drawings are also counted only once if they differ by a rotation or a reflection of the circle: Here `S D D'` means that a rotation or a reflection of the vertices `0, …, n - 1` and a permutation of the pages map `D` to `D'`, if edges between consecutive vertices on the circle are not considered.
The number of the drawings is `(N + N') / 2`, where `N` is the number in `optimal_drawings_three_pages_count`. If `n` is odd, then `N' = 2 ^ ⌊(m - 1) / 2⌋`. If `n` is even, then `N' = (3 * 2 ^ ⌊n / 4⌋ + 4 * 2 ^ ⌊(n - 2) / 4⌋ - c * 2 ^ ⌊m / 2⌋) / 2`, where `c = 8` if `n = 3 m + 1` and `c = 7` if `n = 3 m + 2`. -/
theorem optimal_drawings_three_pages_count_symmetry {n m N N' M : Nat} (hn : 7 ≤ n) (hd : ¬ 3 ∣ n) (hm : m = (n - 1) / 3)
    (hN : N + (if n % 3 = 1 then 2 * m + 13 else 5 * m + 17) * 2 ^ (m - 2) = if n % 2 = 1 then 3 * 2 ^ ((n - 1) / 2) else 17 * 2 ^ ((n - 6) / 2))
    (hN' : if n % 2 = 1 then N' = 2 ^ ((m - 1) / 2) else 2 * N' + (if n % 3 = 1 then 8 else 7) * 2 ^ (m / 2) = 3 * 2 ^ (n / 4) + 4 * 2 ^ ((n - 2) / 4))
    (hM : 2 * M = N + N') (S : BookDrawing n 3 → BookDrawing n 3 → Prop)
    (hS : ∀ D D', S D D' ↔ ∃ (σ : Fin n → Fin n) (π : Fin 3 → Fin 3), ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨ (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
      (∀ p q, π p = π q → p = q) ∧ ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → D'.page (σ i) (σ j) = π (D.page i j)) :
    ∃ f : Fin M → BookDrawing n 3, (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 3 (crossings (f a))) ∧ (∀ a b, S (f a) (f b) → a = b) ∧
      ∀ D : BookDrawing n 3, (∀ i, D.pos i = i.val) → IsCrossingNumber n 3 (crossings D) → ∃ a, S (f a) D := by
  rcases (by omega : n = 7 ∨ n = 8 ∨ 10 ≤ n) with rfl | rfl | h
  · obtain rfl : m = 2 := hm
    obtain rfl : N = 7 := by simpa using hN
    obtain rfl : N' = 1 := by simpa using hN'
    exact Small.data7.count_symmetry (by show 4 = M; omega) S hS
  · obtain rfl : m = 2 := hm
    obtain rfl : N = 7 := by simpa using hN
    obtain rfl : N' = 3 := by simp at hN'; omega
    exact Small.data8.count_symmetry (by show 5 = M; omega) S hS
  · exact three_pages_count_symmetry h hd hm hN hN' hM S hS
end KPageCrossing
