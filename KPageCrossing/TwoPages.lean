import KPageCrossing.Flip
/-! All drawings of `K_n` on two pages with the least possible number of crossings, for odd `n ≥ 7`. -/
namespace KPageCrossing

theorem onCircle_sharp {g : Nat → Nat → Nat} {n m : Nat} : Sharp (onCircle g n) n m ↔ Sharp g n m := by
  have e : Y (onCircle g n) n = Y g n := funext fun i => onCircle_Y g n i
  rw [sharp_iff, sharp_iff, onCircle_X, e]
/-- an edge on the circle as an edge on the line -/
theorem onCircle_line {n : Nat} (a b : Nat) (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : ∃ x y, x + 2 ≤ y ∧ y + 2 ≤ x + n ∧ y < n ∧ ∀ g : Nat → Nat → Nat, onCircle g n a b = g x y := by
  have h0 : 0 < n := by omega
  have h3 := Nat.mod_lt a h0
  have key : ∀ f : Nat → Nat → Nat, Cyc f n → f a b = f (a % n) (a % n + (b - a)) := fun f C => by rw [C.mod, show a + (b - a) = b by omega]
  rcases Nat.lt_or_ge (a % n + (b - a)) n with h4 | h4
  · refine ⟨a % n, a % n + (b - a), by omega, by omega, h4, fun g => ?_⟩
    unfold onCircle
    have e : b % n = a % n + (b - a) := by
      have h5 := Nat.mod_add_mod a n (b - a)
      rw [Nat.mod_eq_of_lt h4, show a + (b - a) = b by omega] at h5
      exact h5.symm
    rw [e, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  · refine ⟨a % n + (b - a) - n, a % n, by omega, by omega, h3, fun g => ?_⟩
    unfold onCircle
    have e : b % n = a % n + (b - a) - n := by
      have h5 := Nat.mod_add_mod a n (b - a)
      rw [mod_sub h4 (by omega), show a + (b - a) = b by omega] at h5
      exact h5.symm
    rw [e, Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩]

/-- Two pages and an odd number `n = 2 m + 1 ≥ 7` of vertices. A drawing of `K_n` has the least possible number of crossings if and only if it has the following shape for one of the two pages `p` and a rotation `t`,
where `(i + j + t) mod n` is the number of the class of parallel edges that contains the edge between `i` and `j`, and edges between consecutive vertices on the circle are not considered.
* The classes `m + 2, …, 2 m` lie on the other page.
* The classes `1, …, m` lie on `p`, with one possible exception: an edge that cuts off only one vertex `v` can lie on the other page if the edges from `v` in the classes `0` and `m + 1` lie on `p`.
  This is only possible for the classes `2, …, m - 1`.
* An edge of the class `0` and an edge of the class `m + 1` that cross do not both lie on `p`. -/
theorem optimal_drawings_two_pages {n m : Nat} (hm : 3 ≤ m) (hn : n = 2 * m + 1) (D : BookDrawing n 2) (hpos : ∀ i, D.pos i = i.val) :
    IsCrossingNumber n 2 (crossings D) ↔ ∃ (t : Nat) (p : Fin 2),
      (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → m + 2 ≤ (i.val + j.val + t) % n → D.page i j ≠ p) ∧
      (∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → 1 ≤ (i.val + j.val + t) % n → (i.val + j.val + t) % n ≤ m → D.page i j = p ∨
        (2 ≤ (i.val + j.val + t) % n ∧ (i.val + j.val + t) % n + 1 ≤ m ∧ ∃ v u w : Fin n,
          (((i.val + 1) % n = v.val ∧ (v.val + 1) % n = j.val) ∨ ((j.val + 1) % n = v.val ∧ (v.val + 1) % n = i.val)) ∧
          (v.val + u.val + t) % n = 0 ∧ (v.val + w.val + t) % n = m + 1 ∧ D.page v u = p ∧ D.page v w = p)) ∧
      (∀ i i' j j', i < i' → i' < j → j < j' →
        (((i.val + j.val + t) % n = 0 ∧ (i'.val + j'.val + t) % n = m + 1) ∨ ((i.val + j.val + t) % n = m + 1 ∧ (i'.val + j'.val + t) % n = 0)) → D.page i j ≠ p ∨ D.page i' j' ≠ p) := by
  have h0 : 0 < n := by omega
  rw [isCrossingNumber_iff (by omega), natural_order h0 D hpos]
  generalize hcol : (fun a b => (D.page ⟨a % n, Nat.mod_lt _ h0⟩ ⟨b % n, Nat.mod_lt _ h0⟩).val) = col
  have hc : ∀ i j : Fin n, col i.val j.val = (D.page i j).val := fun i j => by
    rw [← hcol]
    show (D.page ⟨i.val % n, _⟩ ⟨j.val % n, _⟩).val = _
    congr 2
    · exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    · exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hlt : ∀ a b, col a b < 2 := fun a b => by rw [← hcol]; exact (D.page _ _).isLt
  rw [optimal_iff (k := 2) (m := m) (by omega) (by omega) (by omega) (size_values (by omega) (by omega) (by omega)) col hlt]
  -- the pages on the circle
  let h : Fin 2 → Nat → Nat → Nat := fun p => onCircle (pg col p.val) n
  have H : ∀ p, Cyc (h p) n := fun p => onCircle_cyc (pg_le col p.val) n
  have two : ∀ p q : Fin 2, p ≠ q → ∀ r : Fin 2, r = p ∨ r = q := by decide
  have other : ∀ p : Fin 2, ∃ q : Fin 2, p ≠ q := by decide
  have sum : ∀ p q : Fin 2, p ≠ q → ∀ x y, pg col p.val x y + pg col q.val x y = 1 := fun p q hpq x y => by
    unfold pg
    have h1 := hlt x y
    rcases two p q hpq ⟨col x y, h1⟩ with h2 | h2
    · have h3 : col x y = p.val := congrArg Fin.val h2
      rw [ite_eq_left h3, ite_eq_right fun h4 => hpq (Fin.ext (h3.symm.trans h4))]
    · have h3 : col x y = q.val := congrArg Fin.val h2
      rw [ite_eq_left h3, ite_eq_right fun h4 => hpq (Fin.ext (h4.symm.trans h3))]
  have hs : ∀ p q : Fin 2, p ≠ q → ∀ a b, a + 2 ≤ b → b + 2 ≤ a + n → h p a b + h q a b = 1 := fun p q hpq a b h1 h2 => by
    obtain ⟨x, y, _, _, _, h3⟩ := onCircle_line a b h1 h2
    show onCircle _ n a b + onCircle _ n a b = 1
    rw [h3, h3]; exact sum p q hpq x y
  have hs' : ∀ p q : Fin 2, p ≠ q → ∀ a b, h p a b + h q a b ≤ 1 := fun p q hpq a b => by
    show onCircle _ n a b + onCircle _ n a b ≤ 1
    unfold onCircle
    split
    · exact Nat.le_of_eq (sum p q hpq _ _)
    · omega
  -- values of the pages
  have val : ∀ (p : Fin 2) (i j : Fin n), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n → (h p i.val j.val = 1 ↔ D.page i j = p) := fun p i j h1 h2 => by
    show onCircle _ n _ _ = 1 ↔ _
    rw [onCircle_eq _ h1 h2 j.isLt]
    unfold pg
    rw [hc]
    by_cases h3 : D.page i j = p
    · rw [ite_eq_left (congrArg Fin.val h3)]; exact ⟨fun _ => h3, fun _ => rfl⟩
    · rw [ite_eq_right fun h4 => h3 (Fin.ext h4)]; exact ⟨fun h4 => by omega, fun h4 => absurd h4 h3⟩
  have val' : ∀ (p : Fin 2) (v u : Fin n), v.val + 2 ≤ u.val ∧ u.val + 2 ≤ v.val + n ∨ u.val + 2 ≤ v.val ∧ v.val + 2 ≤ u.val + n → (h p v.val u.val = 1 ↔ D.page v u = p) := fun p v u h1 => by
    rcases h1 with h1 | h1
    · exact val p v u h1.1 h1.2
    · rw [(H p).symm, D.page_symm]; exact val p u v h1.1 h1.2
  constructor
  · intro hopt
    have S : ∀ p : Fin 2, Sharp (h p) n m := fun p => onCircle_sharp.2 (hopt p.val p.isLt)
    have P := pair_of_sharp (by omega) hn (H 0) (H 1) (hs 0 1 (by decide)) (hs' 0 1 (by decide)) (S 0)
    obtain ⟨t, p, q, hpq, F⟩ : ∃ (t : Nat) (p q : Fin 2), p ≠ q ∧ Form (h p) (h q) n m t := by
      obtain ⟨t, F | F⟩ := P.exists_form hm hn
      · exact ⟨t, 0, 1, by decide, F⟩
      · exact ⟨t, 1, 0, by decide, F⟩
    refine ⟨t, p, ?_, ?_, ?_⟩
    · intro i j h1 h2 h3 h4
      have h5 := F.blue i.val j.val h1 h2 h3
      exact hpq (h4.symm.trans ((val q i j h1 h2).1 h5))
    · intro i j h1 h2 h3 h4
      rcases F.red i.val j.val h1 h2 h3 h4 with h5 | ⟨h5, h6, v, u, w, h7, h8, h9, h10, h11⟩
      · exact Or.inl ((val p i j h1 h2).1 h5)
      · have md : ∀ x, (v % n + x % n + t) % n = (v + x + t) % n := fun x => by rw [Nat.add_assoc, Nat.mod_add_mod, Nat.add_left_comm, Nat.mod_add_mod, show x + (v + t) = v + x + t by omega]
        have one : ∀ x, h p v x = 1 → D.page ⟨v % n, Nat.mod_lt _ h0⟩ ⟨x % n, Nat.mod_lt _ h0⟩ = p := fun x hx => by
          have hx' : onCircle (pg col p.val) n v x = 1 := hx
          unfold onCircle at hx'
          split at hx'
          · unfold pg at hx'
            split at hx'
            · next h12 =>
              rcases Nat.le_total (v % n) (x % n) with h13 | h13
              · rw [Nat.min_eq_left h13, Nat.max_eq_right h13] at h12
                exact Fin.ext ((hc ⟨v % n, Nat.mod_lt _ h0⟩ ⟨x % n, Nat.mod_lt _ h0⟩).symm.trans h12)
              · rw [Nat.min_eq_right h13, Nat.max_eq_left h13] at h12
                rw [D.page_symm]
                exact Fin.ext ((hc ⟨x % n, Nat.mod_lt _ h0⟩ ⟨v % n, Nat.mod_lt _ h0⟩).symm.trans h12)
            · omega
          · omega
        refine Or.inr ⟨h5, h6, ⟨v % n, Nat.mod_lt _ h0⟩, ⟨u % n, Nat.mod_lt _ h0⟩, ⟨w % n, Nat.mod_lt _ h0⟩, ?_, (md u).trans h8, (md w).trans h9, one u h10, one w h11⟩
        have hj := j.isLt
        have hi := i.isLt
        rcases h7 with h7 | h7
        · left
          constructor
          · show (i.val + 1) % n = v % n
            rw [h7.2]
          · show (v % n + 1) % n = j.val
            rw [Nat.mod_add_mod, show v + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
        · right
          constructor
          · show (j.val + 1) % n = v % n
            rw [h7.2]
          · show (v % n + 1) % n = i.val
            rw [Nat.mod_add_mod, show v + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · intro i i' j j' h1 h2 h3 h4
      have h1' : i.val < i'.val := h1
      have h2' : i'.val < j.val := h2
      have h3' : j.val < j'.val := h3
      have hj' := j'.isLt
      rcases F.cross i.val i'.val j.val j'.val h1 h2 h3 (by omega) h4 with h5 | h5
      · exact Or.inl fun h6 => by rw [(val p i j (by omega) (by omega)).2 h6] at h5; omega
      · exact Or.inr fun h6 => by rw [(val p i' j' (by omega) (by omega)).2 h6] at h5; omega
  · rintro ⟨t, p, b1, b2, b3⟩
    obtain ⟨q, hpq⟩ := other p
    have F : Form (h p) (h q) n m t := by
      refine Form.of_lt (H p) (H q) (fun a b h1 h2 h3 h4 => ?_) (fun a b h1 h2 h3 h4 h5 => ?_) fun a a' b b' h1 h2 h3 h4 h5 => ?_
      · refine (val q ⟨a, by omega⟩ ⟨b, h1⟩ h2 h3).2 ?_
        rcases two p q hpq (D.page ⟨a, by omega⟩ ⟨b, h1⟩) with h5 | h5
        · exact absurd h5 (b1 _ _ h2 h3 h4)
        · exact h5
      · rcases b2 ⟨a, by omega⟩ ⟨b, h1⟩ h2 h3 h4 h5 with h6 | ⟨h6, h7, v, u, w, h8, h9, h10, h11, h12⟩
        · exact Or.inl ((val p ⟨a, by omega⟩ ⟨b, h1⟩ h2 h3).2 h6)
        · have h6 : 2 ≤ (a + b + t) % n := h6
          have h7 : (a + b + t) % n + 1 ≤ m := h7
          have h8 : ((a + 1) % n = v.val ∧ (v.val + 1) % n = b) ∨ ((b + 1) % n = v.val ∧ (v.val + 1) % n = a) := h8
          have hv := v.isLt
          -- the vertex `v` as a natural number between `1` and `n`
          have h13 : ∃ z, ((a + 2 = b ∧ z = a + 1) ∨ (b + 2 = a + n ∧ z = b + 1)) ∧ (z = v.val ∨ z = v.val + n) := by
            rcases h8 with h8 | h8
            · have e1 := h8.1
              have e2 := h8.2
              rw [Nat.mod_eq_of_lt (by omega)] at e1
              rw [← e1] at e2
              rcases (by omega : a + 1 + 1 < n ∨ a + 1 + 1 = n) with h14 | h14
              · rw [Nat.mod_eq_of_lt h14] at e2; exact ⟨a + 1, Or.inl ⟨by omega, rfl⟩, Or.inl e1⟩
              · omega
            · have e1 := h8.1
              have e2 := h8.2
              rcases (by omega : b + 1 < n ∨ b + 1 = n) with h14 | h14
              · rw [Nat.mod_eq_of_lt h14] at e1
                rw [← e1] at e2
                rcases (by omega : b + 1 + 1 < n ∨ b + 1 + 1 = n) with h15 | h15
                · rw [Nat.mod_eq_of_lt h15] at e2; omega
                · rw [h15, Nat.mod_self] at e2; exact ⟨b + 1, Or.inr ⟨by omega, rfl⟩, Or.inl e1⟩
              · rw [h14, Nat.mod_self] at e1
                rw [← e1, Nat.mod_eq_of_lt (by omega)] at e2
                exact ⟨b + 1, Or.inr ⟨by omega, rfl⟩, Or.inr (by omega)⟩
          obtain ⟨z, h14, h15⟩ := h13
          have e3 : ∀ x, (z + x + t) % n = (v.val + x + t) % n := fun x => by
            rcases h15 with h15 | h15
            · rw [h15]
            · rw [h15, show v.val + n + x + t = v.val + x + t + n by omega, Nat.add_mod_right]
          have e4 : (v.val + v.val + t) % n = (a + b + t) % n := by
            rcases (by omega : v.val + v.val + t = a + b + t ∨ v.val + v.val + t = a + b + t + n ∨ v.val + v.val + t + n = a + b + t) with h16 | h16 | h16
            · rw [h16]
            · rw [h16, Nat.add_mod_right]
            · rw [← h16, Nat.add_mod_right]
          -- the edges from `v` in the two divided classes are diagonals
          have dia : ∀ x : Fin n, (v.val + x.val + t) % n = 0 ∨ (v.val + x.val + t) % n = m + 1 → D.page v x = p → h p z x.val = 1 := by
            intro x h16 h17
            have hx := x.isLt
            have e5 : h p z x.val = h p v.val x.val := by
              rcases h15 with h15 | h15
              · rw [h15]
              · rw [h15, (H p).per]
            rw [e5]
            refine (val' p v x ?_).2 h17
            refine Classical.byContradiction fun h18 => ?_
            have e6 : ∀ y r, y % n = r → (y + 1) % n = (r + 1) % n := fun y r hy => by rw [← hy, Nat.mod_add_mod]
            rcases (by omega : x.val = v.val ∨ (x.val = v.val + 1 ∨ x.val + n = v.val + 1) ∨ (x.val + 1 = v.val ∨ x.val + 1 = v.val + n)) with h19 | h19 | h19
            · rw [h19, e4] at h16; omega
            · have h20 := e6 _ _ e4
              rw [Nat.mod_eq_of_lt (show (a + b + t) % n + 1 < n by omega)] at h20
              have h21 : (v.val + x.val + t) % n = (v.val + v.val + t + 1) % n := by
                rcases h19 with h19 | h19
                · rw [h19]; congr 1; omega
                · rw [show v.val + v.val + t + 1 = v.val + x.val + t + n by omega, Nat.add_mod_right]
              omega
            · have h21 : (v.val + x.val + t + 1) % n = (a + b + t) % n := by
                rw [← e4]
                rcases h19 with h19 | h19
                · congr 1; omega
                · rw [show v.val + x.val + t + 1 = v.val + v.val + t + n by omega, Nat.add_mod_right]
              rcases h16 with h16 | h16
              · have h20 := e6 _ _ h16
                rw [Nat.mod_eq_of_lt (show 0 + 1 < n by omega)] at h20; omega
              · have h20 := e6 _ _ h16
                rw [Nat.mod_eq_of_lt (show m + 1 + 1 < n by omega)] at h20; omega
          exact Or.inr ⟨h6, h7, z, u.val, w.val, h14, (e3 _).trans h9, (e3 _).trans h10, dia u (Or.inl h9) h11, dia w (Or.inr h10) h12⟩
      · have le : ∀ x y, h p x y ≤ 1 := (H p).le
        rcases b3 ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨b, by omega⟩ ⟨b', h1⟩ h2 h3 h4 h5 with h6 | h6
        · left
          have h7 := le a b
          refine Classical.byContradiction fun h8 => h6 ((val p ⟨a, by omega⟩ ⟨b, by omega⟩ (by show a + 2 ≤ b; omega) (by show b + 2 ≤ a + n; omega)).1 (by show h p a b = 1; omega))
        · right
          have h7 := le a' b'
          refine Classical.byContradiction fun h8 => h6 ((val p ⟨a', by omega⟩ ⟨b', h1⟩ (by show a' + 2 ≤ b'; omega) (by show b' + 2 ≤ a' + n; omega)).1 (by show h p a' b' = 1; omega))
    have S := F.sharp hm hn (H p) (H q) (hs p q hpq)
    intro r hr
    rcases two p q hpq ⟨r, hr⟩ with h1 | h1
    · have := onCircle_sharp.1 S.1
      rw [← h1] at this
      exact this
    · have := onCircle_sharp.1 S.2
      rw [← h1] at this
      exact this
end KPageCrossing
