import KPageCrossing.ThreeOdd
/-! Three pages: the number of the sorted drawings that are mapped to themselves by a rotation or by a reflection, for even `n`. -/
namespace KPageCrossing

/-- the lengths in a class that are at most `h` -/
def hl (h e : Nat) : List Nat := seg (2 + e % 2) ((h - e % 2) / 2)
theorem mem_hl {h e x : Nat} (h0 : 1 ≤ h) : x ∈ hl h e ↔ 2 ≤ x ∧ x ≤ h ∧ (x + e) % 2 = 0 := by unfold hl; rw [mem_seg]; omega
theorem nodup_hl (h e : Nat) : (hl h e).Nodup := nodup_seg _ _
theorem hl_sublist {h n e : Nat} (hh : h + 2 ≤ n) : (hl h e).Sublist (lens n e) := by
  unfold hl lens
  rw [show (n - 2 - e % 2) / 2 = (h - e % 2) / 2 + ((n - 2 - e % 2) / 2 - (h - e % 2) / 2) by omega, seg_append]
  exact List.sublist_append_left _ _
/-- the elements that are at most `h` -/
def lo (h : Nat) (Y : List Nat) : List Nat := Y.filter fun x => decide (x ≤ h)
theorem mem_lo {h x : Nat} {Y : List Nat} : x ∈ lo h Y ↔ x ∈ Y ∧ x ≤ h := by unfold lo; rw [List.mem_filter, decide_eq_true_iff]
theorem lo_sublist {h n e : Nat} (h0 : 2 ≤ h) (hh : h + 2 ≤ n) {Y : List Nat} (hY : Y.Sublist (lens n e)) : (lo h Y).Sublist (hl h e) := by
  have a : lo h (lens n e) = hl h e := subl_ext (nodup_lens n e) (mem_subl.2 List.filter_sublist) (mem_subl.2 (hl_sublist hh)) fun x hx => by
    rw [mem_lo, mem_hl (by omega)]
    have := (mem_lens (by omega)).1 hx
    exact ⟨fun h => ⟨this.1, h.2, this.2.2⟩, fun h => ⟨hx, h.2.1⟩⟩
  rw [← a]; exact hY.filter _
/-- two sublists of a class with the same elements are equal -/
theorem lens_ext {n e : Nat} {S S' : List Nat} (h : S.Sublist (lens n e)) (h' : S'.Sublist (lens n e)) (hx : ∀ x, x ∈ lens n e → (x ∈ S ↔ x ∈ S')) : S = S' :=
  subl_ext (nodup_lens n e) (mem_subl.2 h) (mem_subl.2 h') hx
/-- the condition for lengths `u, v ≤ h` that all diagonals of the lengths `u, n - u` and `v, n - v` in classes at distance `δ` do not cross -/
def Nc (δ u v : Nat) : Prop := u + v ≤ δ ∨ u + δ ≤ v ∨ v + δ ≤ u
instance (δ u v : Nat) : Decidable (Nc δ u v) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
def nca (δ : Nat) (U : List Nat) (v : Nat) : Bool := U.all fun u => decide (Nc δ u v)
theorem nca_iff {δ v : Nat} {U : List Nat} : nca δ U v = true ↔ ∀ u, u ∈ U → Nc δ u v := by simp [nca]
/-- the set of all `x` with `x ∈ U` or `n - x ∈ U` -/
def sym (n e : Nat) (U : List Nat) : List Nat := (lens n e).filter fun x => decide (x ∈ U ∨ n - x ∈ U)
theorem mem_sym {n e x : Nat} {U : List Nat} : x ∈ sym n e U ↔ x ∈ lens n e ∧ (x ∈ U ∨ n - x ∈ U) := by unfold sym; rw [List.mem_filter, decide_eq_true_iff]

/-- the set of the `x ≤ h` in `U` and of the `x > h` for which `n - x` is not in `U` -/
def anti (n h e : Nat) (U : List Nat) : List Nat := (lens n e).filter fun x => decide ((x ≤ h ∧ x ∈ U) ∨ (h < x ∧ ¬ n - x ∈ U))
theorem mem_anti {n h e x : Nat} {U : List Nat} : x ∈ anti n h e U ↔ x ∈ lens n e ∧ ((x ≤ h ∧ x ∈ U) ∨ (h < x ∧ ¬ n - x ∈ U)) := by unfold anti; rw [List.mem_filter, decide_eq_true_iff]

section
variable {n h δ : Nat} (hn : n = 2 * h) (h1 : 3 ≤ δ) (hδ : δ % 2 = 1) (h2 : δ + 2 ≤ h) (h4 : h + 1 ≤ 2 * δ)
include hn h1 h2
theorem lo_sym {e : Nat} {U : List Nat} (hU : U.Sublist (hl h e)) : lo h (sym n e U) = U := by
  refine lens_ext (n := n) (e := e) (List.filter_sublist.trans List.filter_sublist) (hU.trans (hl_sublist (by omega))) fun x hx => ?_
  rw [mem_lo, mem_sym]
  constructor
  · rintro ⟨⟨_, a | a⟩, b⟩
    · exact a
    · have := (mem_hl (by omega)).1 (hU.subset a)
      rwa [show n - x = x by omega] at a
  · intro a
    have := (mem_hl (by omega)).1 (hU.subset a)
    exact ⟨⟨hx, Or.inl a⟩, this.2.1⟩
theorem sym_lo {e : Nat} {Y : List Nat} (hY : Y.Sublist (lens n e)) (hs : ∀ y, y ∈ Y → n - y ∈ Y) : sym n e (lo h Y) = Y := by
  refine lens_ext (n := n) (e := e) List.filter_sublist hY fun x hx => ?_
  have hx' := (mem_lens (by omega)).1 hx
  rw [mem_sym, mem_lo, mem_lo]
  constructor
  · rintro ⟨_, a | a⟩
    · exact a.1
    · have := hs _ a.1
      rwa [show n - (n - x) = x by omega] at this
  · intro a
    rcases Nat.le_total x h with b | b
    · exact ⟨hx, Or.inl ⟨a, b⟩⟩
    · exact ⟨hx, Or.inr ⟨hs x a, by omega⟩⟩
include hδ
/-- the number of codes that belong to drawings with a half turn -/
theorem count_half (t : Nat) : (Sm (tcodes n δ t) fun k => if HalfC n k then 1 else 0) + 2 ^ (hl h t).length = Sm (subl (hl h (t + δ))) fun U => 2 ^ ((hl h t).filter (nca δ U)).length := by
  have key := count_pairs (L := tcodes n δ t) (q := HalfC n) (M := dep ((subl (hl h (t + δ))).filter fun U => decide (U ≠ [])) fun U => subl ((hl h t).filter (nca δ U)))
    (fun k => (lo h k.Y, lo h k.S)) (fun p => ⟨sym n (t + δ) p.1, [], sym n t p.2⟩) (nodup_tcodes t) (nodup_dep ((nodup_subl (nodup_hl _ _)).filter _) fun U _ => nodup_subl ((nodup_hl _ _).filter _)) ?_ ?_
  · rw [key, length_dep, Sm_congr fun U _ => length_subl _, Sm_subl_nil]
    have a : ∀ L : List (List Nat), (Sm (L.filter fun U => decide (U ≠ [])) fun U => 2 ^ ((hl h t).filter (nca δ U)).length) = Sm L fun U => if U = [] then 0 else 2 ^ ((hl h t).filter (nca δ U)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons U L ih =>
        rw [Sm_cons, ← ih]
        by_cases b : U = []
        · rw [List.filter_cons_of_neg (by simp [b]), ite_eq_left b, Nat.zero_add]
        · rw [List.filter_cons_of_pos (by simp [b]), Sm_cons, ite_eq_right b]
    rw [a, Nat.add_comm]
    congr 3
    exact (List.filter_eq_self.2 fun _ _ => rfl).symm
  · intro k hk ⟨c1, c2, c3⟩
    obtain ⟨b1, b2, b3, b4⟩ := mem_tcodes.1 hk
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tcode_mem (by omega) (by omega) hk
    refine ⟨mem_dep.2 ⟨List.mem_filter.2 ⟨mem_subl.2 (lo_sublist (by omega) (by omega) b2), decide_eq_true ?_⟩, mem_subl.2 (sublist_filter (lo_sublist (by omega) (by omega) (b4.trans List.filter_sublist)) ?_)⟩, ?_⟩
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ b1
      rcases Nat.le_total y h with b | b
      · exact List.ne_nil_of_mem (mem_lo.2 ⟨hy, b⟩)
      · exact List.ne_nil_of_mem (mem_lo.2 ⟨c3 y hy, by omega⟩)
    · intro v hv
      refine nca_iff.2 fun u hu => ?_
      have hv := mem_lo.1 hv
      have hu := mem_lo.1 hu
      have d1 := a5 v u hv.1 hu.1
      have d2 := a5 (n - v) u (c2 v hv.1) hu.1
      have d3 := a3 v hv.1
      have d4 := a1 u hu.1
      unfold Cr at d1 d2; unfold Nc; omega
    · show (⟨sym n (t + δ) (lo h k.Y), [], sym n t (lo h k.S)⟩ : TCode) = k
      rw [sym_lo hn h1 h2 b2 c3, sym_lo hn h1 h2 (b4.trans List.filter_sublist) c2, ← c1]
  · rintro ⟨U, V⟩ hp
    obtain ⟨hU, hV⟩ := mem_dep.1 hp
    obtain ⟨hU, hU0⟩ := List.mem_filter.1 hU
    have hU := mem_subl.1 hU
    have hU0 : U ≠ [] := of_decide_eq_true hU0
    have hV : V.Sublist ((hl h t).filter (nca δ U)) := mem_subl.1 hV
    refine ⟨mem_tcodes.2 ⟨?_, List.filter_sublist, List.nil_sublist _, sublist_filter List.filter_sublist fun x hx => ?_⟩, ⟨rfl, fun x hx => ?_, fun y hy => ?_⟩, ?_⟩
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hU0
      exact List.ne_nil_of_mem (mem_sym.2 ⟨(hl_sublist (by omega)).subset (hU.subset hu), Or.inl hu⟩)
    · rw [Bool.and_eq_true]
      refine ⟨free_iff.2 fun y hy c => ?_, rfl⟩
      obtain ⟨e1, e2⟩ := mem_sym.1 hx
      obtain ⟨e3, e4⟩ := mem_sym.1 hy
      have e1 := (mem_lens (by omega)).1 e1
      have e3 := (mem_lens (by omega)).1 e3
      have k1 : ∀ v, v ∈ V → v ≤ h ∧ nca δ U v = true := fun v hv => ⟨((mem_hl (by omega)).1 (List.mem_filter.1 (hV.subset hv)).1).2.1, (List.mem_filter.1 (hV.subset hv)).2⟩
      have k2 : ∀ u, u ∈ U → u ≤ h := fun u hu => ((mem_hl (by omega)).1 (hU.subset hu)).2.1
      rcases e2 with e2 | e2 <;> rcases e4 with e4 | e4 <;>
      · have m1 := k1 _ e2
        have m2 := k2 _ e4
        have m3 := nca_iff.1 m1.2 _ e4
        unfold Nc at m3; unfold Cr at c; omega
    · obtain ⟨e1, e2⟩ := mem_sym.1 hx
      have e1 := (mem_lens (by omega)).1 e1
      refine mem_sym.2 ⟨(mem_lens (by omega)).2 (by omega), ?_⟩
      rw [show n - (n - x) = x by omega]; exact e2.symm
    · obtain ⟨e1, e2⟩ := mem_sym.1 hy
      have e1 := (mem_lens (by omega)).1 e1
      refine mem_sym.2 ⟨(mem_lens (by omega)).2 (by omega), ?_⟩
      rw [show n - (n - y) = y by omega]; exact e2.symm
    · show (lo h (sym n (t + δ) U), lo h (sym n t V)) = (U, V)
      rw [lo_sym hn h1 h2 hU, lo_sym hn h1 h2 (hV.trans List.filter_sublist)]

/-! ## Reflections with one divided class -/
omit hδ in
theorem lo_anti {e : Nat} {U : List Nat} (hU : U.Sublist (hl h e)) : lo h (anti n h e U) = U := by
  refine lens_ext (n := n) (e := e) (List.filter_sublist.trans List.filter_sublist) (hU.trans (hl_sublist (by omega))) fun x hx => ?_
  rw [mem_lo, mem_anti]
  constructor
  · rintro ⟨⟨_, a | a⟩, b⟩
    · exact a.2
    · omega
  · intro a
    have := (mem_hl (by omega)).1 (hU.subset a)
    exact ⟨⟨hx, Or.inl ⟨this.2.1, a⟩⟩, this.2.1⟩
omit hδ h1 h2 in
theorem anti_lo {e : Nat} {Y : List Nat} (h0 : 2 ≤ h) (hY : Y.Sublist (lens n e)) (hs : ∀ y, y ∈ lens n e → (y ∈ Y ↔ ¬ n - y ∈ Y)) : anti n h e (lo h Y) = Y := by
  refine lens_ext (n := n) (e := e) List.filter_sublist hY fun x hx => ?_
  have hx' := (mem_lens (by omega)).1 hx
  rw [mem_anti, mem_lo, mem_lo]
  constructor
  · rintro ⟨_, a | a⟩
    · exact a.2.1
    · exact (hs x hx).2 fun b => a.2 ⟨b, by omega⟩
  · intro a
    rcases Nat.lt_or_ge h x with b | b
    · exact ⟨hx, Or.inr ⟨b, fun c => (hs x hx).1 a c.1⟩⟩
    · exact ⟨hx, Or.inl ⟨b, a, b⟩⟩
theorem count_mirrY (t : Nat) (ht : (t + h) % 2 = 0) : (Sm (tcodes n δ t) fun k => if MirrY n δ t k then 1 else 0) = 2 ^ (hl h (t + δ)).length := by
  rw [← length_subl]
  refine count_pairs (fun k => lo h k.Y) (fun U => ⟨anti n h (t + δ) U, [], []⟩) (nodup_tcodes t) (nodup_subl (nodup_hl _ _)) ?_ ?_
  · intro k hk ⟨c1, c2, c3⟩
    obtain ⟨b1, b2, b3, b4⟩ := mem_tcodes.1 hk
    refine ⟨mem_subl.2 (lo_sublist (by omega) (by omega) b2), ?_⟩
    rw [anti_lo hn (by omega) b2 c3]
    rcases k with ⟨Y, W, S⟩
    have c1 : W = [] := c1
    have c2 : S = [] := c2
    rw [c1, c2]
  · intro U hU
    have hU := mem_subl.1 hU
    have hs : ∀ y, y ∈ lens n (t + δ) → (y ∈ anti n h (t + δ) U ↔ ¬ n - y ∈ anti n h (t + δ) U) := by
      intro y hy
      have hy' := (mem_lens (by omega)).1 hy
      have hy2 : n - y ∈ lens n (t + δ) := (mem_lens (by omega)).2 (by omega)
      rw [mem_anti, mem_anti, show n - (n - y) = y by omega]
      rcases Nat.lt_or_ge h y with b | b
      · constructor
        · rintro ⟨_, a | a⟩ ⟨_, c | c⟩
          · omega
          · omega
          · exact a.2 c.2
          · omega
        · exact fun a => ⟨hy, Or.inr ⟨b, fun c => a ⟨hy2, Or.inl ⟨by omega, c⟩⟩⟩⟩
      · constructor
        · rintro ⟨_, a | a⟩ ⟨_, c | c⟩
          · omega
          · exact c.2 a.2
          · omega
          · omega
        · refine fun a => ⟨hy, Or.inl ⟨b, ?_⟩⟩
          by_cases c : y ∈ U
          · exact c
          · exact absurd ⟨hy2, Or.inr ⟨by omega, c⟩⟩ a
    refine ⟨mem_tcodes.2 ⟨?_, List.filter_sublist, List.nil_sublist _, List.nil_sublist _⟩, ⟨rfl, rfl, hs⟩, lo_anti hn h1 h2 hU⟩
    have hx : 2 + (t + δ) % 2 ∈ lens n (t + δ) := (mem_lens (by omega)).2 (by omega)
    by_cases c : 2 + (t + δ) % 2 ∈ anti n h (t + δ) U
    · exact List.ne_nil_of_mem c
    · exact List.ne_nil_of_mem (Decidable.not_not.1 fun d => c ((hs _ hx).2 d))
omit hδ in
theorem no_mirrY (t : Nat) (ht : (t + δ + h) % 2 = 0) : (Sm (tcodes n δ t) fun k => if MirrY n δ t k then 1 else 0) = 0 := by
  refine (Sm_congr fun k hk => ite_eq_right fun ⟨_, _, c⟩ => ?_).trans (Sm_zero _)
  have := c h ((mem_lens (by omega)).2 (by omega))
  rw [show n - h = h by omega] at this
  by_cases d : h ∈ k.Y
  · exact this.1 d d
  · exact d (this.2 d)
omit hδ in
theorem no_mirrW (t : Nat) (ht : (t + h) % 2 = 0) : (Sm (tcodes n δ t) fun k => if MirrW n δ t k then 1 else 0) = 0 := by
  refine (Sm_congr fun k hk => ite_eq_right fun ⟨_, _, c⟩ => ?_).trans (Sm_zero _)
  have := c h ((mem_lens (by omega)).2 (by omega))
  rw [show n - h = h by omega] at this
  cases d : k.X n δ h <;> rw [d] at this <;> exact absurd this (by decide)

/-! ## Reflections with three divided classes -/
/-- the set of all `x` with `n - x ∈ U` -/
def refl (n e : Nat) (U : List Nat) : List Nat := (lens n e).filter fun x => decide (n - x ∈ U)
omit hn h1 hδ h2 in
theorem mem_refl {e x : Nat} {U : List Nat} : x ∈ refl n e U ↔ x ∈ lens n e ∧ n - x ∈ U := by unfold refl; rw [List.mem_filter, decide_eq_true_iff]
/-- the divided class in the middle -/
def half (n h δ t : Nat) (U V : List Nat) : List Nat := (lens n t).filter fun x => decide ((x ≤ h ∧ x ∈ V) ∨ (h < x ∧ ¬ n - x ∈ V ∧ free n δ U (n - x) = true))
omit hn h1 hδ h2 in
theorem mem_half {t x : Nat} {U V : List Nat} : x ∈ half n h δ t U V ↔ x ∈ lens n t ∧ ((x ≤ h ∧ x ∈ V) ∨ (h < x ∧ ¬ n - x ∈ V ∧ free n δ U (n - x) = true)) := by unfold half; rw [List.mem_filter, decide_eq_true_iff]
def wdec (h : Nat) (k : TCode) : Bool × List Nat × List Nat := if k.Y.all (fun y => decide (y ≤ h)) then (true, k.Y, lo h k.S) else (false, k.W, lo h k.S)
def wcode (n h δ t : Nat) : Bool × List Nat × List Nat → TCode
  | (true, U, V) => ⟨U, refl n (t + δ) U, half n h δ t U V⟩
  | (false, U, V) => ⟨refl n (t + δ) U, U, half n h δ t U V⟩
def wlist (n h δ t : Nat) : List (Bool × List Nat × List Nat) := dep [true, false] fun _ => dep ((subl (hl (h - δ) (t + δ))).filter fun U => decide (U ≠ [])) fun U => subl ((hl h t).filter (free n δ U))
omit hn h1 hδ h2 in
theorem mem_wlist {t : Nat} {b : Bool} {U V : List Nat} : (b, U, V) ∈ wlist n h δ t ↔ U ≠ [] ∧ U.Sublist (hl (h - δ) (t + δ)) ∧ V.Sublist ((hl h t).filter (free n δ U)) := by
  unfold wlist
  rw [mem_dep, mem_dep, List.mem_filter, decide_eq_true_iff, mem_subl, mem_subl]
  constructor
  · rintro ⟨_, ⟨a1, a2⟩, a3⟩; exact ⟨a2, a1, a3⟩
  · rintro ⟨a1, a2, a3⟩; exact ⟨by cases b <;> simp, ⟨a2, a1⟩, a3⟩
omit hδ in
include h4 in
/-- a set of diagonals `U` with lengths `u ≤ h - δ` and its image -/
theorem low_facts {t : Nat} {U : List Nat} (hU : ∀ u, u ∈ U → 2 ≤ u ∧ u + δ ≤ h ∧ (u + t + δ) % 2 = 0) :
    (∀ x, x ∈ lens n t → x ≤ h → free n δ (refl n (t + δ) U) x = true) ∧ (∀ x, x ∈ lens n t → h ≤ x → free n δ U x = true) ∧ ∀ x, x ∈ lens n t → free n δ (refl n (t + δ) U) x = free n δ U (n - x) := by
  refine ⟨fun x hx hh => free_iff.2 fun y hy c => ?_, fun x hx hh => free_iff.2 fun y hy c => ?_, fun x hx => ?_⟩
  · have := hU _ (mem_refl.1 hy).2
    have := (mem_lens (by omega)).1 (mem_refl.1 hy).1
    unfold Cr at c; omega
  · have := hU _ hy
    unfold Cr at c; omega
  · have hx := (mem_lens (by omega)).1 hx
    rw [Bool.eq_iff_iff, free_iff, free_iff]
    constructor
    · intro a u hu c
      have := hU _ hu
      refine a (n - u) (mem_refl.2 ⟨(mem_lens (by omega)).2 (by omega), by rwa [show n - (n - u) = u by omega]⟩) ?_
      unfold Cr at c ⊢; omega
    · intro a y hy c
      have h5 := (mem_lens (by omega)).1 (mem_refl.1 hy).1
      refine a _ (mem_refl.1 hy).2 ?_
      unfold Cr at c ⊢; omega
include h4
theorem wcode_mem {t : Nat} (ht : (t + h) % 2 = 1) {p : Bool × List Nat × List Nat} (hp : p ∈ wlist n h δ t) : wcode n h δ t p ∈ tcodes n δ t ∧ MirrW n δ t (wcode n h δ t p) ∧ wdec h (wcode n h δ t p) = p := by
  obtain ⟨b, U, V⟩ := p
  obtain ⟨u0, uh, vh⟩ := mem_wlist.1 hp
  have hU : ∀ u, u ∈ U → 2 ≤ u ∧ u + δ ≤ h ∧ (u + t + δ) % 2 = 0 := fun u hu => by have := (mem_hl (by omega)).1 (uh.subset hu); omega
  have hV : ∀ v, v ∈ V → 2 ≤ v ∧ v ≤ h ∧ (v + t) % 2 = 0 ∧ free n δ U v = true := fun v hv => by
    have := List.mem_filter.1 (vh.subset hv)
    have a := (mem_hl (by omega)).1 this.1
    exact ⟨a.1, a.2.1, a.2.2, this.2⟩
  obtain ⟨f1, f2, f3⟩ := low_facts hn h1 h2 h4 hU
  have ul : U.Sublist (lens n (t + δ)) := uh.trans (hl_sublist (by omega))
  have um : ∀ u, u ∈ U → n - u ∈ refl n (t + δ) U := fun u hu => by
    have := hU u hu
    exact mem_refl.2 ⟨(mem_lens (by omega)).2 (by omega), by rwa [show n - (n - u) = u by omega]⟩
  have r0 : refl n (t + δ) U ≠ [] := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ u0
    exact List.ne_nil_of_mem (um u hu)
  -- the diagonals in the middle class
  have sf : ∀ x, x ∈ half n h δ t U V → free n δ U x = true ∧ free n δ (refl n (t + δ) U) x = true := by
    intro x hx
    obtain ⟨a1, a2 | a2⟩ := mem_half.1 hx
    · exact ⟨(hV x a2.2).2.2.2, f1 x a1 a2.1⟩
    · exact ⟨f2 x a1 (by omega), by rw [f3 x a1]; exact a2.2.2⟩
  have lh : lo h (half n h δ t U V) = V := by
    refine lens_ext (n := n) (e := t) (List.filter_sublist.trans List.filter_sublist) ((vh.trans List.filter_sublist).trans (hl_sublist (by omega))) fun x hx => ?_
    rw [mem_lo, mem_half]
    constructor
    · rintro ⟨⟨_, a | a⟩, c⟩
      · exact a.2
      · omega
    · intro a
      have := hV x a
      exact ⟨⟨hx, Or.inl ⟨this.2.1, a⟩⟩, this.2.1⟩
  -- the reflection in the middle class
  have mid1 : ∀ x, x ∈ lens n t → h < x → ((x ∈ half n h δ t U V ∨ free n δ U (n - x) = false) ↔ ¬ n - x ∈ half n h δ t U V) := by
    intro x hx b
    have hx' := (mem_lens (by omega)).1 hx
    have hx2 : n - x ∈ lens n t := (mem_lens (by omega)).2 (by omega)
    have e : n - x ∈ half n h δ t U V ↔ n - x ∈ V := by
      rw [mem_half]
      exact ⟨fun a => a.2.elim (fun a => a.2) (fun a => by omega), fun a => ⟨hx2, Or.inl ⟨by omega, a⟩⟩⟩
    rw [e, mem_half]
    constructor
    · rintro (⟨_, a | a⟩ | a) c
      · omega
      · exact a.2.1 c
      · have := (hV _ c).2.2.2; rw [a] at this; exact absurd this (by decide)
    · intro a
      cases d : free n δ U (n - x)
      · exact Or.inr rfl
      · exact Or.inl ⟨hx, Or.inr ⟨b, a, rfl⟩⟩
  -- both halves of the class
  have both : ∀ F : Nat → Bool, (∀ x, x ∈ lens n t → h < x → F x = !F (n - x)) → ∀ x, x ∈ lens n t → F x = !F (n - x) := by
    intro F hF x hx
    have hx' := (mem_lens (by omega)).1 hx
    rcases Nat.lt_or_ge h x with b | b
    · exact hF x hx b
    · have := hF (n - x) ((mem_lens (by omega)).2 (by omega)) (by omega)
      rw [show n - (n - x) = x by omega] at this
      rw [this, Bool.not_not]
  cases b
  · refine ⟨mem_tcodes.2 ⟨r0, List.filter_sublist, sublist_filter ul fun w hw => far_iff.2 fun y hy => ?_, sublist_filter List.filter_sublist fun x hx => ?_⟩, ⟨u0, fun y hy => ?_, both _ fun x hx b => ?_⟩, ?_⟩
    · have := hU w hw
      have := hU _ (mem_refl.1 hy).2
      omega
    · rw [Bool.and_eq_true]; exact ⟨(sf x hx).2, (sf x hx).1⟩
    · exact ⟨fun a => (mem_refl.1 a).2, fun a => mem_refl.2 ⟨hy, a⟩⟩
    · have hx' := (mem_lens (by omega)).1 hx
      have m := mid1 x hx b
      show (decide (x ∈ half n h δ t U V) || !free n δ U x) = !(decide (n - x ∈ half n h δ t U V) || !free n δ U (n - x))
      rw [f2 x hx (by omega)]
      by_cases c : n - x ∈ half n h δ t U V
      · have := (sf _ c).1
        rw [this, decide_eq_true c, decide_eq_false fun d => m.1 (Or.inl d) c]; rfl
      · rw [decide_eq_false c]
        rcases m.2 c with d | d
        · have : free n δ U (n - x) = true := by rw [← f3 x hx]; exact (sf x d).2
          rw [decide_eq_true d, this]; rfl
        · rw [d, decide_eq_false fun e => ?_]; rfl
          have := (sf x e).2; rw [f3 x hx, d] at this; exact absurd this (by decide)
    · show (if (refl n (t + δ) U).all (fun y => decide (y ≤ h)) then _ else _) = _
      refine (ite_eq_right ?_).trans (show (false, U, lo h (half n h δ t U V)) = _ by rw [lh])
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ u0
      intro a
      have := of_decide_eq_true (List.all_eq_true.1 a _ (um u hu))
      have := hU u hu
      omega
  · refine ⟨mem_tcodes.2 ⟨u0, ul, sublist_filter List.filter_sublist fun w hw => far_iff.2 fun y hy => ?_, sublist_filter List.filter_sublist fun x hx => ?_⟩, ⟨r0, fun y hy => ?_, both _ fun x hx b => ?_⟩, ?_⟩
    · have := hU y hy
      have := hU _ (mem_refl.1 hw).2
      omega
    · rw [Bool.and_eq_true]; exact ⟨(sf x hx).1, (sf x hx).2⟩
    · have := (mem_lens (by omega)).1 hy
      constructor
      · exact fun a => um y a
      · intro a
        have := (mem_refl.1 a).2
        rwa [show n - (n - y) = y by omega] at this
    · have hx' := (mem_lens (by omega)).1 hx
      have m := mid1 x hx b
      show (decide (x ∈ half n h δ t U V) || !free n δ (refl n (t + δ) U) x) = !(decide (n - x ∈ half n h δ t U V) || !free n δ (refl n (t + δ) U) (n - x))
      rw [f1 (n - x) ((mem_lens (by omega)).2 (by omega)) (by omega), f3 x hx]
      by_cases c : n - x ∈ half n h δ t U V
      · have := (sf _ c).1
        rw [this, decide_eq_true c, decide_eq_false fun d => m.1 (Or.inl d) c]; rfl
      · rw [decide_eq_false c]
        rcases m.2 c with d | d
        · rw [decide_eq_true d]; rfl
        · rw [d]; simp
    · show (if U.all (fun y => decide (y ≤ h)) then _ else _) = _
      refine (ite_eq_left ?_).trans (show (true, U, lo h (half n h δ t U V)) = _ by rw [lh])
      exact List.all_eq_true.2 fun u hu => decide_eq_true (by have := hU u hu; omega)
theorem wdec_mem {t : Nat} (ht : (t + h) % 2 = 1) {k : TCode} (hk : k ∈ tcodes n δ t) (hm : MirrW n δ t k) : wdec h k ∈ wlist n h δ t ∧ wcode n h δ t (wdec h k) = k := by
  obtain ⟨c1, c2, c3⟩ := hm
  obtain ⟨b1, b2, b3, b4⟩ := mem_tcodes.1 hk
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tcode_mem (by omega) (by omega) hk
  -- the set `W` is the image of the set `Y`
  have d1 : ∀ y, y ∈ k.Y → n - y ∈ k.W := fun y hy => (c2 y (b2.subset hy)).1 hy
  have d2 : ∀ w, w ∈ k.W → n - w ∈ k.Y := fun w hw => by
    have := a2 w hw
    exact (c2 (n - w) ((mem_lens (by omega)).2 (by omega))).2 (by rwa [show n - (n - w) = w by omega])
  have wl : k.W.Sublist (lens n (t + δ)) := b3.trans List.filter_sublist
  have d3 : ∀ y, y ∈ k.Y → y + δ ≤ h ∨ h + δ ≤ y := fun y hy => by
    have := a4 y _ hy (d1 y hy); have := a1 y hy; omega
  have d4 : ∀ y y', y ∈ k.Y → y' ∈ k.Y → y + δ ≤ h → h + δ ≤ y' → False := fun y y' hy hy' e e' => by
    have := a4 y _ hy (d1 y' hy'); have := a1 y hy; have := a1 y' hy'; omega
  have rf : ∀ {U U' : List Nat}, U'.Sublist (lens n (t + δ)) → (∀ y, y ∈ lens n (t + δ) → (y ∈ U' ↔ n - y ∈ U)) → refl n (t + δ) U = U' := fun h5 h6 =>
    lens_ext List.filter_sublist h5 fun y hy => by rw [mem_refl, h6 y hy]; exact ⟨fun a => a.2, fun a => ⟨hy, a⟩⟩
  have low : ∀ {U : List Nat}, U.Sublist (lens n (t + δ)) → (∀ u, u ∈ U → u + δ ≤ h) → U.Sublist (hl (h - δ) (t + δ)) := fun {U} h5 h6 => by
    have := lo_sublist (h := h - δ) (by omega) (by omega) h5
    have e : lo (h - δ) U = U := List.filter_eq_self.2 fun u hu => decide_eq_true (by have := h6 u hu; omega)
    rwa [e] at this
  -- the middle class
  have sl : k.S.Sublist (lens n t) := b4.trans List.filter_sublist
  have fS : ∀ x, x ∈ k.S → free n δ k.Y x = true ∧ free n δ k.W x = true := fun x hx => ⟨free_iff.2 fun y hy => a5 x y hx hy, free_iff.2 fun w hw => a6 x w hx hw⟩
  have hf : ∀ {U : List Nat}, (∀ u, u ∈ U → 2 ≤ u ∧ u + δ ≤ h ∧ (u + t + δ) % 2 = 0) → (∀ x, x ∈ k.S → free n δ U x = true) → (∀ x, x ∈ k.S → h < x → free n δ U (n - x) = true) →
      (∀ x, x ∈ lens n t → h < x → free n δ U (n - x) = true → (x ∈ k.S ↔ ¬ n - x ∈ k.S)) → half n h δ t U (lo h k.S) = k.S := fun {U} h5 h6 h7 h8 => by
    refine lens_ext List.filter_sublist sl fun x hx => ?_
    have hx' := (mem_lens (by omega)).1 hx
    rw [mem_half, mem_lo, mem_lo]
    constructor
    · rintro ⟨_, a | a⟩
      · exact a.2.1
      · exact (h8 x hx a.1 a.2.2).2 fun e => a.2.1 ⟨e, by omega⟩
    · intro a
      rcases Nat.lt_or_ge h x with b | b
      · exact ⟨hx, Or.inr ⟨b, fun e => (h8 x hx b (h7 x a b)).1 a e.1, h7 x a b⟩⟩
      · exact ⟨hx, Or.inl ⟨b, a, b⟩⟩
  have vf : ∀ {U : List Nat}, (∀ x, x ∈ k.S → free n δ U x = true) → (lo h k.S).Sublist ((hl h t).filter (free n δ U)) := fun h5 =>
    sublist_filter (lo_sublist (by omega) (by omega) sl) fun x hx => h5 x (mem_lo.1 hx).1
  unfold wdec
  by_cases hY : k.Y.all (fun y => decide (y ≤ h)) = true
  · rw [ite_eq_left hY]
    have hU : ∀ u, u ∈ k.Y → 2 ≤ u ∧ u + δ ≤ h ∧ (u + t + δ) % 2 = 0 := fun u hu => by
      have := of_decide_eq_true (List.all_eq_true.1 hY u hu)
      have := a1 u hu
      have := d3 u hu
      omega
    obtain ⟨f1, f2, f3⟩ := low_facts hn h1 h2 h4 hU
    have rw' : refl n (t + δ) k.Y = k.W := rf wl fun y hy => ⟨fun a => d2 y a, fun a => by
      have := d1 _ a
      have h9 := (mem_lens (by omega)).1 hy
      rwa [show n - (n - y) = y by omega] at this⟩
    refine ⟨mem_wlist.2 ⟨b1, low b2 fun u hu => (hU u hu).2.1, vf fun x hx => (fS x hx).1⟩, ?_⟩
    show (⟨k.Y, refl n (t + δ) k.Y, half n h δ t k.Y (lo h k.S)⟩ : TCode) = k
    rw [rw', hf hU (fun x hx => (fS x hx).1) (fun x hx _ => by rw [← f3 x (sl.subset hx), rw']; exact (fS x hx).2) fun x hx b e => ?_]
    have hx' := (mem_lens (by omega)).1 hx
    have m := c3 x hx
    unfold TCode.X at m
    rw [← rw', f3 x hx, e, f1 (n - x) ((mem_lens (by omega)).2 (by omega)) (by omega)] at m
    by_cases c : x ∈ k.S <;> by_cases d : n - x ∈ k.S <;> simp [c, d] at m ⊢
  · rw [ite_eq_right hY]
    have hW : ∀ u, u ∈ k.W → 2 ≤ u ∧ u + δ ≤ h ∧ (u + t + δ) % 2 = 0 := fun u hu => by
      have p1 := a2 u hu
      have p2 := d2 u hu
      rcases d3 _ p2 with p3 | p3
      · refine absurd (List.all_eq_true.2 fun y hy => decide_eq_true ?_) hY
        rcases d3 y hy with p4 | p4
        · omega
        · exact (d4 _ y p2 hy p3 p4).elim
      · omega
    obtain ⟨f1, f2, f3⟩ := low_facts hn h1 h2 h4 hW
    have rw' : refl n (t + δ) k.W = k.Y := rf b2 fun y hy => c2 y hy
    refine ⟨mem_wlist.2 ⟨c1, low wl fun u hu => (hW u hu).2.1, vf fun x hx => (fS x hx).2⟩, ?_⟩
    show (⟨refl n (t + δ) k.W, k.W, half n h δ t k.W (lo h k.S)⟩ : TCode) = k
    rw [rw', hf hW (fun x hx => (fS x hx).2) (fun x hx _ => by rw [← f3 x (sl.subset hx), rw']; exact (fS x hx).1) fun x hx b e => ?_]
    have m := c3 x hx
    unfold TCode.X at m
    rw [e, f2 x hx (by omega)] at m
    by_cases c : x ∈ k.S <;> by_cases d : n - x ∈ k.S <;> simp [c, d] at m ⊢
/-- the number of codes that belong to drawings with a reflection and three divided classes -/
theorem count_mirrW (t : Nat) (ht : (t + h) % 2 = 1) : (Sm (tcodes n δ t) fun k => if MirrW n δ t k then 1 else 0) = 2 * Sm (subl (hl (h - δ) (t + δ))) fun U => if U = [] then 0 else 2 ^ ((hl h t).filter (free n δ U)).length := by
  rw [count_pairs (wdec h) (wcode n h δ t) (nodup_tcodes t) ?_ (fun k hk hm => wdec_mem hn h1 hδ h2 h4 ht hk hm) fun p hp => wcode_mem hn h1 hδ h2 h4 ht hp]
  · unfold wlist
    rw [length_dep, Sm_congr fun b _ => length_dep _ _, Sm_const]
    congr 1
    rw [Sm_congr fun U _ => length_subl _, Sm_filter]
    exact Sm_congr fun U _ => by by_cases h : U = [] <;> simp [h]
  · unfold wlist
    exact nodup_dep (by decide) fun _ _ => nodup_dep ((nodup_subl (nodup_hl _ _)).filter _) fun U _ => nodup_subl ((nodup_hl _ _).filter _)
end
end KPageCrossing
