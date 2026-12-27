import KPageCrossing.Trees
/-! Chordal graphs. The vertices of every `d`-connected chordal graph can be numbered such that for every vertex `w` the neighbours before `w` are pairwise adjacent, and there are at least `min w d` of them.
For this we need a theorem of Dirac: every chordal graph has a vertex whose neighbours are pairwise adjacent. Together with `Trees.lean` this gives the least number of crossings of these graphs on one page. -/
namespace KPageCrossing
/-- A graph is chordal if every cycle with at least four vertices has a chord. Here `c 0, …, c (l - 1)` are the vertices of the cycle, and a chord is an edge between two vertices `c i` and `c j` that do not follow each other on the cycle. -/
def GraphDrawing.Chordal {n k : Nat} (D : GraphDrawing n k) : Prop :=
  ∀ (l : Nat) (c : Nat → Fin n), 4 ≤ l → (∀ i j, i < j → j < l → c i ≠ c j) → (∀ i, i + 1 < l → D.page (c i) (c (i + 1)) ≠ none) → D.page (c (l - 1)) (c 0) ≠ none →
    ∃ i j, i + 2 ≤ j ∧ j < l ∧ ¬ (i = 0 ∧ j = l - 1) ∧ D.page (c i) (c j) ≠ none

/-- A graph is `d`-connected if it has more than `d` vertices and one has to delete at least `d` of them to disconnect it. Here `f` divides the vertices into three classes `0`, `1` and `2`: if the classes `0` and `2` are not empty and no edge joins them,
then the class `1` contains at least `d` vertices. In a complete graph there is no such `f`, and so it is `d`-connected for all `d < n`. -/
def GraphDrawing.Connected {n k : Nat} (D : GraphDrawing n k) (d : Nat) : Prop :=
  d < n ∧ ∀ f : Fin n → Fin 3, (∃ u, f u = 0) → (∃ v, f v = 2) → (∀ u v, f u = 0 → f v = 2 → D.page u v = none) → d ≤ sumFin n fun v => if f v = 1 then 1 else 0

namespace Chordal
open Intervals Trees
variable {n : Nat}

/-! ## Sums over sets of vertices -/
theorem sumFin_idx (h0 : 0 < n) (F : Fin n → Nat) : sumFin n F = sumN n fun i => F ⟨i % n, Nat.mod_lt _ h0⟩ := by
  rw [← sumFin_val]
  exact congrArg (sumFin n) (funext fun i => congrArg F (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm))
theorem sumFin_add (F G : Fin n → Nat) : sumFin n (fun v => F v + G v) = sumFin n F + sumFin n G := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rfl
  · rw [sumFin_idx h, sumFin_idx h F, sumFin_idx h G, sumN_add]
theorem sumFin_le {F G : Fin n → Nat} (h : ∀ v, F v ≤ G v) : sumFin n F ≤ sumFin n G := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact Nat.le_refl _
  · rw [sumFin_idx h0, sumFin_idx h0 G]; exact sumN_le fun i _ => h _
theorem sumFin_congr {F G : Fin n → Nat} (h : ∀ v, F v = G v) : sumFin n F = sumFin n G := congrArg (sumFin n) (funext h)
theorem sumFin_point (y : Fin n) (F : Fin n → Nat) : sumFin n (fun v => if v = y then F v else 0) = F y := by
  have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  rw [sumFin_idx h0, sumN_congr (G := fun i => F y * if i = y.val then 1 else 0) fun i hi => ?_, sumN_mul, one_point y.val n y.isLt, Nat.mul_one]
  have e : (⟨i % n, Nat.mod_lt _ h0⟩ : Fin n) = y ↔ i = y.val := by
    rw [Fin.ext_iff]
    show i % n = y.val ↔ _
    rw [Nat.mod_eq_of_lt hi]
  by_cases c : i = y.val
  · rw [ite_eq_left (e.2 c), ite_eq_left c, e.2 c, Nat.mul_one]
  · rw [ite_eq_right fun h => c (e.1 h), ite_eq_right c, Nat.mul_zero]
open Classical in
/-- the number of elements -/
noncomputable def card (U : Fin n → Prop) : Nat := sumFin n fun v => if U v then 1 else 0
open Classical in
/-- a sum over a set, and one element -/
theorem sum_remove {U V : Fin n → Prop} {v : Fin n} (hV : ∀ w, V w ↔ U w ∧ w ≠ v) (hv : U v) (F : Fin n → Nat) : sumFin n (fun w => if U w then F w else 0) = sumFin n (fun w => if V w then F w else 0) + F v := by
  rw [← sumFin_point v F, ← sumFin_add]
  refine sumFin_congr fun w => ?_
  by_cases c : w = v
  · rw [ite_eq_left (c ▸ hv), ite_eq_right (c := V w) fun h => ((hV w).1 h).2 c, ite_eq_left c, Nat.zero_add]
  · rw [ite_eq_right (c := w = v) c, Nat.add_zero]
    by_cases c' : U w
    · rw [ite_eq_left c', ite_eq_left ((hV w).2 ⟨c', c⟩)]
    · rw [ite_eq_right c', ite_eq_right fun h => c' ((hV w).1 h).1]
theorem card_le {U V : Fin n → Prop} (h : ∀ v, V v → U v) : card V ≤ card U := sumFin_le fun v => by
  by_cases c : V v
  · rw [ite_eq_left c, ite_eq_left (h v c)]; exact Nat.le_refl _
  · rw [ite_eq_right c]; exact Nat.zero_le _
theorem card_lt {U V : Fin n → Prop} (h : ∀ v, V v → U v) {a : Fin n} (ha : U a) (hb : ¬ V a) : card V < card U := by
  have h1 : card U = card (fun w => U w ∧ w ≠ a) + 1 := sum_remove (fun _ => Iff.rfl) ha fun _ => 1
  rw [h1]
  exact Nat.lt_succ_of_le (card_le fun v hv => ⟨h v hv, fun h' => hb (h' ▸ hv)⟩)

/-! ## Paths -/
/-- the vertices that can be reached from `b` over vertices of the set `W` -/
inductive Reach (A : Fin n → Fin n → Prop) (W : Fin n → Prop) (b : Fin n) : Fin n → Prop
  | start : Reach A W b b
  | step {u v : Fin n} : Reach A W b u → A u v → W v → Reach A W b v
theorem least {P : Nat → Prop} (h : ∃ l, P l) : ∃ l, P l ∧ ∀ m, m < l → ¬ P m := by
  obtain ⟨l, hl⟩ := h
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases c : ∃ m, m < l ∧ P m
    · obtain ⟨m, hm, hp⟩ := c
      exact ih m hm hp
    · exact ⟨l, hl, fun m hm hp => c ⟨m, hm, hp⟩⟩
/-- a path of length `l` from `x` to `y` over vertices of the set `C` -/
def Path (A : Fin n → Fin n → Prop) (C : Fin n → Prop) (x y : Fin n) (l : Nat) : Prop :=
  ∃ p : Nat → Fin n, p 0 = x ∧ p l = y ∧ (∀ i, 0 < i → i < l → C (p i)) ∧ ∀ i, i < l → A (p i) (p (i + 1))
theorem Path.append {A : Fin n → Fin n → Prop} {C : Fin n → Prop} {x u v : Fin n} {l : Nat} (h : Path A C x u l) (hu : 0 < l → C u) (huv : A u v) : Path A C x v (l + 1) := by
  obtain ⟨p, p0, pl, pc, pe⟩ := h
  refine ⟨fun i => if i ≤ l then p i else v, (ite_eq_left (Nat.zero_le _)).trans p0, ite_eq_right (by omega), fun i h1 h2 => ?_, fun i hi => ?_⟩
  · show C (if i ≤ l then p i else v)
    rw [ite_eq_left (by omega)]
    rcases Nat.lt_or_ge i l with c | c
    · exact pc i h1 c
    · rw [show i = l by omega, pl]; exact hu (by omega)
  · show A (if i ≤ l then p i else v) (if i + 1 ≤ l then p (i + 1) else v)
    rw [ite_eq_left (by omega)]
    rcases Nat.lt_or_ge i l with c | c
    · rw [ite_eq_left (show i + 1 ≤ l by omega)]; exact pe i c
    · rw [ite_eq_right (by omega), show i = l by omega, pl]; exact huv

section
variable {A : Fin n → Fin n → Prop} (hsy : ∀ u v, A u v → A v u)
  (hch : ∀ (l : Nat) (c : Nat → Fin n), 4 ≤ l → (∀ i j, i < j → j < l → c i ≠ c j) → (∀ i, i + 1 < l → A (c i) (c (i + 1))) → A (c (l - 1)) (c 0) → ∃ i j, i + 2 ≤ j ∧ j < l ∧ ¬ (i = 0 ∧ j = l - 1) ∧ A (c i) (c j))
include hsy hch
/-- Let `W` be a set of vertices that are not adjacent to `a`. If two neighbours `x` and `y` of `a` have neighbours that can be reached from the same vertex over `W`, then they are adjacent. -/
theorem clique {W : Fin n → Prop} {a b x y : Fin n} (hW : ∀ v, W v → v ≠ a ∧ ¬ A a v) (hb : W b) (hxa : x ≠ a) (hya : y ≠ a) (hax : A a x) (hay : A a y) (hxy : x ≠ y) {c d : Fin n}
    (hc : Reach A W b c) (hd : Reach A W b d) (hxc : A x c) (hyd : A y d) : A x y := Classical.byContradiction fun hn => by
  have hC : ∀ v, Reach A W b v → v ≠ a ∧ ¬ A a v := fun v h => by
    cases h with
    | start => exact hW _ hb
    | step _ _ h => exact hW _ h
  -- there is a path from `x` to `y` over these vertices
  have h1 : ∃ l, Path A (Reach A W b) x y l := by
    have e1 : ∃ l, Path A (Reach A W b) x c l := ⟨1, fun i => if i = 0 then x else c, rfl, rfl, fun i _ _ => by omega, fun i hi => by rw [show i = 0 by omega]; exact hxc⟩
    have e2 : ∀ u, Reach A W b u → (∃ l, Path A (Reach A W b) x u l) → ∃ l, Path A (Reach A W b) x b l := fun u hu => by
      induction hu with
      | start => exact id
      | step h huv hv ih => exact fun ⟨l, hl⟩ => ih ⟨l + 1, hl.append (fun _ => Reach.step h huv hv) (hsy _ _ huv)⟩
    have e3 : ∀ u, Reach A W b u → ∃ l, Path A (Reach A W b) x u l := fun u hu => by
      induction hu with
      | start => exact e2 c hc e1
      | step h huv hv ih => obtain ⟨l, hl⟩ := ih; exact ⟨l + 1, hl.append (fun _ => h) huv⟩
    obtain ⟨l, hl⟩ := e3 d hd
    exact ⟨l + 1, hl.append (fun _ => hd) (hsy _ _ hyd)⟩
  -- a shortest path has no chords
  obtain ⟨l, ⟨p, p0, pl, pc, pe⟩, hmin⟩ := least h1
  have h2 : ∀ i j, i + 2 ≤ j → j ≤ l → ¬ A (p i) (p j) := fun i j hij hj hA => by
    refine hmin (l - (j - i) + 1) (by omega) ⟨fun t => if t ≤ i then p t else p (t + (j - i) - 1), (ite_eq_left (Nat.zero_le _)).trans p0, ?_, fun t t1 t2 => ?_, fun t ht => ?_⟩
    · show (if l - (j - i) + 1 ≤ i then _ else p (l - (j - i) + 1 + (j - i) - 1)) = y
      rw [ite_eq_right (by omega), show l - (j - i) + 1 + (j - i) - 1 = l by omega, pl]
    · show Reach A W b (if t ≤ i then p t else p (t + (j - i) - 1))
      split
      · exact pc t t1 (by omega)
      · exact pc _ (by omega) (by omega)
    · show A (if t ≤ i then p t else p (t + (j - i) - 1)) (if t + 1 ≤ i then p (t + 1) else p (t + 1 + (j - i) - 1))
      by_cases c1 : t + 1 ≤ i
      · rw [ite_eq_left (by omega), ite_eq_left c1]; exact pe t (by omega)
      · rw [ite_eq_right c1]
        by_cases c2 : t ≤ i
        · rw [ite_eq_left c2, show t = i by omega, show i + 1 + (j - i) - 1 = j by omega]; exact hA
        · rw [ite_eq_right c2, show t + 1 + (j - i) - 1 = t + (j - i) - 1 + 1 by omega]; exact pe _ (by omega)
  have h3 : ∀ i j, i < j → j ≤ l → p i ≠ p j := fun i j hij hj h => by
    rcases Nat.lt_or_ge j l with c | c
    · exact h2 i (j + 1) (by omega) (by omega) (h ▸ pe j c)
    · have hj' : j = l := by omega
      rw [hj', pl] at h
      exact hmin i (by omega) ⟨p, p0, h, fun t t1 t2 => pc t t1 (by omega), fun t ht => pe t (by omega)⟩
  have hl : 2 ≤ l := by
    rcases Nat.lt_or_ge l 2 with c | c
    · rcases (show l = 0 ∨ l = 1 by omega) with e | e
      · subst e; exact absurd (p0.symm.trans pl) hxy
      · subst e
        have := pe 0 (by omega)
        rw [p0, pl] at this
        exact absurd this hn
    · exact c
  have ha : ∀ i, i ≤ l → p i ≠ a := fun i hi => by
    rcases Nat.eq_zero_or_pos i with c | c
    · rw [c, p0]; exact hxa
    · rcases Nat.lt_or_ge i l with c' | c'
      · exact (hC _ (pc i c c')).1
      · rw [show i = l by omega, pl]; exact hya
  -- together with `a`, the path forms a cycle without chords
  obtain ⟨i, j, h4, h5, h6, h7⟩ := hch (l + 2) (fun t => if t = 0 then a else p (t - 1)) (by omega) (fun i j hij hj => by
      show (if i = 0 then a else p (i - 1)) ≠ if j = 0 then a else p (j - 1)
      rw [ite_eq_right (c := j = 0) (by omega)]
      by_cases c : i = 0
      · rw [ite_eq_left c]; exact (ha _ (by omega)).symm
      · rw [ite_eq_right c]; exact h3 _ _ (by omega) (by omega)) (fun i hi => by
      show A (if i = 0 then a else p (i - 1)) (if i + 1 = 0 then a else p (i + 1 - 1))
      rw [ite_eq_right (c := i + 1 = 0) (by omega), Nat.add_sub_cancel]
      by_cases c : i = 0
      · rw [ite_eq_left c, c, p0]; exact hax
      · rw [ite_eq_right c]
        have := pe (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this) (by
      show A (if l + 2 - 1 = 0 then a else p (l + 2 - 1 - 1)) (if 0 = 0 then a else p (0 - 1))
      rw [ite_eq_right (by omega), ite_eq_left rfl, show l + 2 - 1 - 1 = l by omega, pl]
      exact hsy _ _ hay)
  change A (if i = 0 then a else p (i - 1)) (if j = 0 then a else p (j - 1)) at h7
  rw [ite_eq_right (c := j = 0) (by omega)] at h7
  by_cases c : i = 0
  · rw [ite_eq_left c] at h7
    exact (hC _ (pc (j - 1) (by omega) (by omega))).2 h7
  · rw [ite_eq_right c] at h7
    exact h2 (i - 1) (j - 1) (by omega) (by omega) h7
/-- Dirac: if a vertex `a` is not adjacent to all other vertices of a set `U`, then `U` contains a vertex that is not adjacent to `a` and whose neighbours in `U` are pairwise adjacent. -/
theorem dirac : ∀ (N : Nat) (U : Fin n → Prop), card U ≤ N → ∀ a b, U a → U b → b ≠ a → ¬ A a b →
    ∃ v, U v ∧ v ≠ a ∧ ¬ A a v ∧ ∀ x y, U x → U y → x ≠ y → x ≠ v → y ≠ v → A x v → A y v → A x y
  | 0, U, hN, a, _, ha, _, _, _ => by
    have := card_lt (U := U) (V := fun _ => False) (fun _ h => h.elim) ha id
    omega
  | N + 1, U, hN, a, b, ha, hb, hab, hnab => by
    -- the component `C` of `b` if we delete `a` and its neighbours, and the set `S` of the neighbours of `C`
    let W : Fin n → Prop := fun v => U v ∧ v ≠ a ∧ ¬ A a v
    let C : Fin n → Prop := Reach A W b
    let S : Fin n → Prop := fun x => U x ∧ x ≠ a ∧ A a x ∧ ∃ c, C c ∧ A x c
    have hC : ∀ v, C v → W v := fun v h => by
      cases h with
      | start => exact ⟨hb, hab, hnab⟩
      | step _ _ h => exact h
    have h1 : ∀ x c, U x → C c → A x c → ¬ C x → S x := fun x c hx hc hxc hn => by
      have hxa : x ≠ a := fun h => (hC c hc).2.2 (h ▸ hxc)
      exact ⟨hx, hxa, Classical.byContradiction fun h => hn (Reach.step hc (hsy _ _ hxc) ⟨hx, hxa, h⟩), c, hc, hxc⟩
    have h2 : ∀ x y, S x → S y → x ≠ y → A x y := fun x y ⟨_, hxa, hax, c, hc, hxc⟩ ⟨_, hya, hay, d, hd, hyd⟩ hxy =>
      clique hsy hch (W := W) (fun v hv => hv.2) ⟨hb, hab, hnab⟩ hxa hya hax hay hxy hc hd hxc hyd
    let V : Fin n → Prop := fun v => C v ∨ S v
    have hV : card V < card U := card_lt (fun v h => h.elim (fun h => (hC v h).1) fun h => h.1) ha fun h => h.elim (fun h => (hC a h).2.1 rfl) fun h => h.2.1 rfl
    have hC' : card C < card U := card_lt (fun v h => (hC v h).1) ha fun h => (hC a h).2.1 rfl
    -- it suffices to find a vertex of `C` whose neighbours in `C ∪ S` are pairwise adjacent
    suffices h : ∃ v, C v ∧ ∀ x y, V x → V y → x ≠ y → x ≠ v → y ≠ v → A x v → A y v → A x y by
      obtain ⟨v, hv, h⟩ := h
      have h3 : ∀ x, U x → A x v → V x := fun x hx hxv => by
        by_cases c : C x
        · exact Or.inl c
        · exact Or.inr (h1 x v hx hv hxv c)
      exact ⟨v, (hC v hv).1, (hC v hv).2.1, (hC v hv).2.2, fun x y hx hy e1 e2 e3 e4 e5 => h x y (h3 x hx e4) (h3 y hy e5) e1 e2 e3 e4 e5⟩
    by_cases c1 : ∃ s c, S s ∧ C c ∧ ¬ A s c
    · obtain ⟨s, c, hs, hc, hn⟩ := c1
      obtain ⟨v, hv, hvs, hnv, h⟩ := dirac N V (by omega) s c (Or.inr hs) (Or.inl hc) (fun h => (hC c hc).2.2 (h ▸ hs.2.2.1)) hn
      exact ⟨v, hv.elim id fun h' => absurd (h2 s v hs h' hvs.symm) hnv, h⟩
    · have h4 : ∀ s c, S s → C c → A s c := fun s c hs hc => Classical.byContradiction fun h => c1 ⟨s, c, hs, hc, h⟩
      suffices h : ∃ v, C v ∧ ∀ x y, C x → C y → x ≠ y → x ≠ v → y ≠ v → A x v → A y v → A x y by
        obtain ⟨v, hv, h⟩ := h
        refine ⟨v, hv, fun x y hx hy e1 e2 e3 e4 e5 => ?_⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact h x y hx hy e1 e2 e3 e4 e5
        · exact hsy _ _ (h4 y x hy hx)
        · exact h4 x y hx hy
        · exact h2 x y hx hy e1
      by_cases c2 : ∃ c c', C c ∧ C c' ∧ c' ≠ c ∧ ¬ A c c'
      · obtain ⟨c, c', hc, hc', e, hn⟩ := c2
        obtain ⟨v, hv, _, _, h⟩ := dirac N C (by omega) c c' hc hc' e hn
        exact ⟨v, hv, h⟩
      · exact ⟨b, Reach.start, fun x y hx hy e _ _ _ _ => Classical.byContradiction fun h => c2 ⟨x, y, hx, hy, e.symm, h⟩⟩
open Classical in
/-- the numbering of the vertices of a set `U`, if one has to delete at least `d` vertices of `U` to disconnect it -/
theorem numbering (d : Nat) (z : Fin n) : ∀ (m : Nat) (U : Fin n → Prop), card U = m →
    (∀ X Y : Fin n → Prop, (∀ v, X v → U v) → (∀ v, Y v → U v) → (∃ x, X x) → (∃ y, Y y) → (∀ v, X v → ¬ Y v) → (∀ x y, X x → Y y → ¬ A x y) → d ≤ card fun v => U v ∧ ¬ X v ∧ ¬ Y v) →
    ∃ s : Nat → Fin n, (∀ i, i < m → U (s i)) ∧ (∀ i j, i < j → j < m → s i ≠ s j) ∧ (∀ i j w, i < j → j < w → w < m → A (s i) (s w) → A (s j) (s w) → A (s i) (s j)) ∧
      (∀ w, w < m → min w d ≤ sumN w fun i => if A (s i) (s w) then 1 else 0) ∧ ∀ F : Fin n → Nat, sumFin n (fun v => if U v then F v else 0) = sumN m fun i => F (s i)
  | 0, U, hU, _ => by
    have h0 : ∀ v, ¬ U v := fun v hv => by
      have := card_lt (U := U) (V := fun _ => False) (fun _ h => h.elim) hv id
      omega
    refine ⟨fun _ => z, fun i h => by omega, fun i j _ h => by omega, fun i j w _ _ h => by omega, fun w h => by omega, fun F => ?_⟩
    rw [sumFin_congr (G := fun v => 0 * F v) fun v => by rw [ite_eq_right (h0 v), Nat.zero_mul]]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [sumFin_idx h]
      simp only [Nat.zero_mul]
      exact sumN_zero n
  | m + 1, U, hU, hcon => by
    -- a vertex whose neighbours in `U` are pairwise adjacent
    obtain ⟨v, hv, hsimp⟩ : ∃ v, U v ∧ ∀ x y, U x → U y → x ≠ y → x ≠ v → y ≠ v → A x v → A y v → A x y := by
      by_cases c : ∃ a b, U a ∧ U b ∧ b ≠ a ∧ ¬ A a b
      · obtain ⟨a, b, ha, hb, hab, hn⟩ := c
        obtain ⟨v, hv, _, _, h⟩ := dirac hsy hch (card U) U (Nat.le_refl _) a b ha hb hab hn
        exact ⟨v, hv, h⟩
      · obtain ⟨v, hv⟩ : ∃ v, U v := Classical.byContradiction fun h => by
          have : card U ≤ card fun _ : Fin n => False := card_le fun v hv => h ⟨v, hv⟩
          have h0 : (card fun _ : Fin n => False) = 0 := by
            refine (sumFin_congr (G := fun _ => 0) fun v => ite_eq_right id).trans ?_
            rcases Nat.eq_zero_or_pos n with h | h
            · subst h; rfl
            · rw [sumFin_idx h]; exact sumN_zero n
          omega
        exact ⟨v, hv, fun x y hx hy e _ _ _ _ => Classical.byContradiction fun h => c ⟨x, y, hx, hy, e.symm, h⟩⟩
    let U' : Fin n → Prop := fun w => U w ∧ w ≠ v
    have hU' : card U' = m := by
      have : card U = card U' + 1 := sum_remove (fun _ => Iff.rfl) hv fun _ => 1
      omega
    obtain ⟨s, s1, s2, s3, s4, s5⟩ := numbering d z m U' hU' fun X Y hX hY hx hy hXY hA => by
      by_cases c : ∃ y, Y y ∧ A y v
      · obtain ⟨y, hy1, hy2⟩ := c
        refine Nat.le_trans (hcon X (fun w => Y w ∨ w = v) (fun w hw => (hX w hw).1) (fun w hw => hw.elim (fun h => (hY w h).1) fun h => h ▸ hv) hx ⟨v, Or.inr rfl⟩
          (fun w hw h => h.elim (hXY w hw) (hX w hw).2) fun x w hx' hw => ?_) (card_le fun w ⟨h1, h2, h3⟩ => ⟨⟨h1, fun h => h3 (Or.inr h)⟩, h2, fun h => h3 (Or.inl h)⟩)
        rcases hw with hw | hw
        · exact hA x w hx' hw
        · rw [hw]
          exact fun h => hA x y hx' hy1 (hsimp x y (hX x hx').1 (hY y hy1).1 (fun e => hXY x hx' (e ▸ hy1)) (hX x hx').2 (hY y hy1).2 h hy2)
      · refine Nat.le_trans (hcon (fun w => X w ∨ w = v) Y (fun w hw => hw.elim (fun h => (hX w h).1) fun h => h ▸ hv) (fun w hw => (hY w hw).1) ⟨v, Or.inr rfl⟩ hy
          (fun w hw h => hw.elim (fun h' => hXY w h' h) fun e => (hY w h).2 e) fun w y hw hy' => ?_) (card_le fun w ⟨h1, h2, h3⟩ => ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h), h3⟩)
        rcases hw with hw | hw
        · exact hA w y hw hy'
        · rw [hw]; exact fun h => c ⟨y, hy', hsy _ _ h⟩
    have t1 : ∀ i, i < m → (if i = m then v else s i) = s i := fun i hi => ite_eq_right (by omega)
    refine ⟨fun i => if i = m then v else s i, fun i hi => ?_, fun i j hij hj => ?_, fun i j w hij hjw hw => ?_, fun w hw => ?_, fun F => ?_⟩
    · show U (if i = m then v else s i)
      split
      · exact hv
      · exact (s1 i (by omega)).1
    · show (if i = m then v else s i) ≠ if j = m then v else s j
      rw [t1 i (by omega)]
      by_cases c : j = m
      · rw [ite_eq_left c]; exact (s1 i (by omega)).2
      · rw [ite_eq_right c]; exact s2 i j hij (by omega)
    · show A (if i = m then v else s i) (if w = m then v else s w) → A (if j = m then v else s j) (if w = m then v else s w) → A (if i = m then v else s i) (if j = m then v else s j)
      rw [t1 i (by omega), t1 j (by omega)]
      by_cases c : w = m
      · rw [ite_eq_left c]
        have a1 := s1 i (by omega)
        have a2 := s1 j (by omega)
        exact hsimp _ _ a1.1 a2.1 (s2 i j hij (by omega)) a1.2 a2.2
      · rw [ite_eq_right c]; exact s3 i j w hij hjw (by omega)
    · show min w d ≤ sumN w fun i => if A (if i = m then v else s i) (if w = m then v else s w) then 1 else 0
      by_cases c : w = m
      · rw [ite_eq_left c, sumN_congr (G := fun i => if A (s i) v then 1 else 0) fun i hi => by rw [t1 i (by omega)], c, ← s5 fun u => if A u v then 1 else 0]
        by_cases c' : ∃ y, U' y ∧ ¬ A y v
        · refine Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (hcon (fun w => w = v) (fun w => U' w ∧ ¬ A w v) (fun w hw => hw ▸ hv) (fun w hw => hw.1.1) ⟨v, rfl⟩ c' (fun w hw h => h.1.2 hw)
            fun x y hx hy h => hy.2 (hsy _ _ (hx ▸ h))) (sumFin_le fun w => ?_))
          by_cases e : U w ∧ ¬ w = v ∧ ¬ (U' w ∧ ¬ A w v)
          · rw [ite_eq_left e, ite_eq_left (show U' w from ⟨e.1, e.2.1⟩), ite_eq_left (Classical.byContradiction fun h => e.2.2 ⟨⟨e.1, e.2.1⟩, h⟩)]; exact Nat.le_refl _
          · rw [ite_eq_right e]; exact Nat.zero_le _
        · refine Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.le_of_eq hU'.symm) (sumFin_le fun w => ?_))
          by_cases e : U' w
          · rw [ite_eq_left e, ite_eq_left e, ite_eq_left (Classical.byContradiction fun h => c' ⟨w, e, h⟩)]; exact Nat.le_refl _
          · rw [ite_eq_right e]; exact Nat.zero_le _
      · rw [ite_eq_right c, sumN_congr (G := fun i => if A (s i) (s w) then 1 else 0) fun i hi => by rw [t1 i (by omega)]]
        exact s4 w (by omega)
    · rw [sum_remove (V := U') (fun _ => Iff.rfl) hv F]
      show _ = sumN m (fun i => F (if i = m then v else s i)) + F (if m = m then v else s m)
      rw [s5 F, ite_eq_left rfl, sumN_congr (F := fun i => F (if i = m then v else s i)) fun i hi => by rw [t1 i hi]]
end
end Chordal
open Intervals Trees Chordal in
open Classical in
/-- a lower bound for the number of crossings in a drawing of a `d`-connected chordal graph -/
theorem Chordal.bound {n d : Nat} (D : GraphDrawing n 1) (h : D.Chordal) (hd : D.Connected d) : sumN n (best d) ≤ D.crossings := by
  have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le d) hd.1
  have hn : card (fun _ : Fin n => True) = n := by
    refine (sumFin_congr (G := fun _ => 1) fun v => ite_eq_left trivial).trans ?_
    rw [sumFin_idx h0, sumN_const, Nat.mul_one]
  obtain ⟨s, _, s2, s3, s4, s5⟩ := numbering (A := fun u v => D.page u v ≠ none) (fun u v h => by rwa [D.page_symm]) h d ⟨0, h0⟩ n (fun _ => True) hn fun X Y _ _ ⟨x, hx⟩ ⟨y, hy⟩ hXY hA => by
    refine Nat.le_trans (hd.2 (fun v => if X v then 0 else if Y v then 2 else 1) ⟨x, ite_eq_left hx⟩ ⟨y, (ite_eq_right fun h => hXY y h hy).trans (ite_eq_left hy)⟩ fun u v hu hv => ?_) (sumFin_le fun w => ?_)
    · have h1 : X u := Classical.byContradiction fun h1 => by
        rw [ite_eq_right h1] at hu
        split at hu <;> exact absurd hu (by decide)
      have h2 : Y v := Classical.byContradiction fun h2 => by
        rw [ite_eq_right h2] at hv
        split at hv <;> exact absurd hv (by decide)
      exact Classical.byContradiction (hA u v h1 h2)
    · by_cases h1 : X w
      · rw [ite_eq_left h1, ite_eq_right (by decide)]; exact Nat.zero_le _
      · rw [ite_eq_right h1]
        by_cases h2 : Y w
        · rw [ite_eq_left h2, ite_eq_right (by decide)]; exact Nat.zero_le _
        · rw [ite_eq_right h2, ite_eq_left rfl, ite_eq_left ⟨trivial, h1, h2⟩]; exact Nat.le_refl _
  refine numbered_bound D s (fun F => ?_) (fun a b ha hb e => ?_) s3 fun w hw => ?_
  · rw [← s5 F]; exact sumFin_congr fun v => (ite_eq_left trivial).symm
  · rcases Nat.lt_trichotomy a b with c | c | c
    · exact absurd e (s2 a b c hb)
    · exact c
    · exact absurd e.symm (s2 b a c ha)
  · refine Nat.le_trans (s4 w hw) (Nat.le_of_eq (sumN_congr fun i _ => ?_))
    by_cases c : D.page (s i) (s w) ≠ none
    · exact (ite_eq_left c).trans (ite_eq_left c).symm
    · exact (ite_eq_right c).trans (ite_eq_right c).symm
/-- the largest of the numbers `F 0, …, F (l - 1)` -/
theorem Chordal.largest (F : Nat → Nat) : ∀ l, 0 < l → ∃ m, m < l ∧ ∀ i, i < l → F i ≤ F m
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | l + 1, _ => by
    rcases Nat.eq_zero_or_pos l with h | h
    · exact ⟨0, by omega, fun i hi => by rw [show i = 0 by omega]; exact Nat.le_refl _⟩
    · obtain ⟨m, hm, h1⟩ := largest F l h
      rcases Nat.le_total (F l) (F m) with c | c
      · exact ⟨m, by omega, fun i hi => by
          rcases Nat.lt_or_ge i l with c' | c'
          · exact h1 i c'
          · rw [show i = l by omega]; exact c⟩
      · exact ⟨l, by omega, fun i hi => by
          rcases Nat.lt_or_ge i l with c' | c'
          · exact Nat.le_trans (h1 i c') c
          · rw [show i = l by omega]; exact Nat.le_refl _⟩
open Trees in
/-- The `d`-th power of a path is chordal: on a cycle, the two neighbours of the vertex with the largest number are adjacent. -/
theorem Chordal.path_chordal (n d : Nat) : (path n d).Chordal := fun l c hl hc he hz => by
  obtain ⟨m, hm, hmax⟩ := largest (fun i => (c i).val) l (by omega)
  have key : ∀ i j, i < l → j < l → i ≠ j → i ≠ m → j ≠ m → (path n d).page (c i) (c m) ≠ none → (path n d).page (c j) (c m) ≠ none → (path n d).page (c i) (c j) ≠ none := fun i j hi hj hij him hjm h1 h2 => by
    have a1 := (path_page n d _ _).1 h1
    have a2 := (path_page n d _ _).1 h2
    have a3 : (c i).val ≤ (c m).val := hmax i hi
    have a4 : (c j).val ≤ (c m).val := hmax j hj
    refine (path_page n d _ _).2 ⟨?_, by omega, by omega⟩
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hc i j h hj
    · exact (hc j i h hi).symm
  have sy : ∀ u v, (path n d).page u v ≠ none → (path n d).page v u ≠ none := fun u v h => by rwa [(path n d).page_symm]
  by_cases h0 : m = 0
  · exact ⟨1, l - 1, by omega, by omega, by omega, key 1 (l - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (sy _ _ (by rw [h0]; exact he 0 (by omega))) (by rw [h0]; exact hz)⟩
  · by_cases h1 : m = l - 1
    · exact ⟨0, l - 2, by omega, by omega, by omega, key 0 (l - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (sy _ _ (by rw [h1]; exact hz)) (by
        have := he (l - 2) (by omega)
        rwa [show l - 2 + 1 = m by omega] at this)⟩
    · exact ⟨m - 1, m + 1, by omega, by omega, by omega, key (m - 1) (m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        have := he (m - 1) (by omega)
        rwa [show m - 1 + 1 = m by omega] at this) (sy _ _ (he m (by omega)))⟩
open Trees in
/-- The `d`-th power of a path is `d`-connected: if two vertices with the numbers `0` and `2` are as close as possible, then the vertices between them have the number `1`. -/
theorem Chordal.path_connected {n d : Nat} (h : d < n) : (path n d).Connected d := ⟨h, fun f ⟨u, hu⟩ ⟨v, hv⟩ hf => by
  have h0 : 0 < n := by omega
  -- the smallest distance
  obtain ⟨t, ⟨a, b, hab, hab'⟩, hmin⟩ := least (P := fun t => ∃ a b : Fin n, a.val + t = b.val ∧ ((f a = 0 ∧ f b = 2) ∨ (f a = 2 ∧ f b = 0))) (by
    rcases Nat.le_total u.val v.val with c | c
    · exact ⟨v.val - u.val, u, v, by omega, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨u.val - v.val, v, u, by omega, Or.inr ⟨hv, hu⟩⟩)
  have ht : d < t := Classical.byContradiction fun c => by
    have hne : a ≠ b := fun e => by subst e; rcases hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
    rcases hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (path_page n d a b).2 ⟨hne, by omega, by omega⟩ (hf a b h1 h2)
    · exact (path_page n d b a).2 ⟨hne.symm, by omega, by omega⟩ (hf b a h2 h1)
  have hbet : ∀ w : Fin n, a.val < w.val → w.val < b.val → f w = 1 := fun w h1 h2 => by
    rcases (show f w = 0 ∨ f w = 1 ∨ f w = 2 by have : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
                                                exact this _) with c | c | c
    · rcases hab' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact absurd ⟨w, b, by omega, Or.inl ⟨c, e2⟩⟩ (hmin (b.val - w.val) (by omega))
      · exact absurd ⟨a, w, by omega, Or.inr ⟨e1, c⟩⟩ (hmin (w.val - a.val) (by omega))
    · exact c
    · rcases hab' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact absurd ⟨a, w, by omega, Or.inl ⟨e1, c⟩⟩ (hmin (w.val - a.val) (by omega))
      · exact absurd ⟨w, b, by omega, Or.inr ⟨c, e2⟩⟩ (hmin (b.val - w.val) (by omega))
  have hb := b.isLt
  rw [sumFin_idx h0]
  have h1 : (sumN n fun i => if a.val + 1 ≤ i ∧ i < b.val then 1 else 0) ≤ sumN n fun i => if f ⟨i % n, Nat.mod_lt _ h0⟩ = 1 then 1 else 0 := sumN_le fun i hi => by
    by_cases c : a.val + 1 ≤ i ∧ i < b.val
    · rw [ite_eq_left c, ite_eq_left (hbet ⟨i % n, Nat.mod_lt _ h0⟩ (by show a.val < i % n; rw [Nat.mod_eq_of_lt hi]; omega) (by show i % n < b.val; rw [Nat.mod_eq_of_lt hi]; omega))]; exact Nat.le_refl _
    · rw [ite_eq_right c]; exact Nat.zero_le _
  have h2 : (sumN n fun i => if a.val + 1 ≤ i ∧ i < b.val then 1 else 0) = b.val - (a.val + 1) := by
    have e1 := Trees.count1 (a.val + 1) (b.val - (a.val + 1))
    rw [show a.val + 1 + (b.val - (a.val + 1)) = b.val by omega] at e1
    rw [← e1, ← sumN_lt _ b.val n (by omega)]
    refine sumN_congr fun i _ => ?_
    by_cases c1 : i < b.val
    · by_cases c2 : a.val + 1 ≤ i
      · rw [ite_eq_left ⟨c2, c1⟩, ite_eq_left c1, ite_eq_left c2]
      · rw [ite_eq_right fun h => c2 h.1, ite_eq_left c1, ite_eq_right c2]
    · rw [ite_eq_right fun h => c1 h.2, ite_eq_right c1]
  omega⟩
open Trees in
/-- Among all `d`-connected chordal graphs with `n` vertices, the `d`-th power of a path has the least number of crossings on one page. In this graph, two vertices are adjacent if and only if they differ by at most `d`. It is itself chordal and `d`-connected.
It has a drawing `P` such that every drawing `D` of a `d`-connected chordal graph with `n` vertices has at least as many crossings. For `c = ⌈d (d - 2) (2 d - 1) / 8⌉`, the number of crossings of `P` lies between `c (n - 2 d)` and `c n`.
In Lean, `(a + 7) / 8` is the number `a / 8`, rounded up, and `a - b` is `0` for `a < b`. -/
theorem one_page_chordal {n d : Nat} (h : d < n) : ∃ P : GraphDrawing n 1, (∀ u v : Fin n, P.page u v ≠ none ↔ u ≠ v ∧ u.val ≤ v.val + d ∧ v.val ≤ u.val + d) ∧ P.Chordal ∧ P.Connected d ∧
    (∀ D : GraphDrawing n 1, D.Chordal → D.Connected d → P.crossings ≤ D.crossings) ∧
    (d * (d - 2) * (2 * d - 1) + 7) / 8 * (n - 2 * d) ≤ P.crossings ∧ P.crossings ≤ (d * (d - 2) * (2 * d - 1) + 7) / 8 * n := by
  rw [factor_eq]
  exact ⟨path n d, path_page n d, Chordal.path_chordal n d, Chordal.path_connected h, fun D h hd => Nat.le_trans (path_crossings n d) (Chordal.bound D h hd), Nat.le_trans (best_lower n d) (le_path_crossings n d), Nat.le_trans (path_crossings n d) (best_upper n d)⟩
end KPageCrossing
