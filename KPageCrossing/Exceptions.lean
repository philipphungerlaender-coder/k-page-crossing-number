import KPageCrossing.Strays
/-! The number of vertices for which the diagonal between the two neighbours does not lie on the page of a certain longer diagonal is bounded in terms of `k`. -/
namespace KPageCrossing

/-- the vertices `i + 3` for which the diagonal `i + 2, i + 4` does not lie on the page of the diagonal `i + 1, i + 4` -/
def exc (c : Nat → Nat → Nat) (n : Nat) : List Nat := (List.range n).filter fun i => decide (c (i + 2) (i + 4) ≠ c (i + 1) (i + 4))
theorem mem_exc {c : Nat → Nat → Nat} {n i : Nat} : i ∈ exc c n ↔ i < n ∧ c (i + 2) (i + 4) ≠ c (i + 1) (i + 4) := by simp [exc]
/-- four numbers that determine such a vertex -/
def Key (P : Nat → Nat → Nat) (n m i : Nat) (q : Nat × Nat × Nat × Nat) : Prop :=
  (q.1 = 0 ∧ q.2.1 = P (i + 1) (i + 4) ∧ P (i + 1) (i + 4) < P (i + 2) (i + 5)) ∨
  (q.1 = 1 ∧ ∃ l, Block P n m (i + 3) q.2.1 l ∧ q.2.2.1 = (l - (i + 3)) / (m - 3) ∧ q.2.2.2 = (i + 3 + l) % 3)

theorem close_of_div {x y w : Nat} (hw : 0 < w) (h : x / w = y / w) : x < y + w := by
  have h1 := Nat.div_add_mod x w
  have h2 := Nat.div_add_mod y w
  have h3 := Nat.mod_lt x hw
  rw [h] at h1
  omega
theorem Key.unique {P : Nat → Nat → Nat} {n k m i i' : Nat} {q : Nat × Nat × Nat × Nat} (Q : Numb P n k m) (hm : 7 ≤ m) (hn : 2 * m + 1 ≤ n) (h : Key P n m i q) (h' : Key P n m i' q) : i = i' := by
  have key : ∀ {i i'}, Key P n m i q → Key P n m i' q → ¬ i < i' := by
    intro i i' h h' hi
    rcases h with ⟨a1, a2, a3⟩ | ⟨a1, l, a2, a3, a4⟩ <;> rcases h' with ⟨b1, b2, b3⟩ | ⟨b1, l', b2, b3, b4⟩
    · have := Q.le (a := i + 2) (b := i + 5) (a' := i' + 1) (b' := i' + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · omega
    · omega
    · have c1 := close_of_div (by omega) (a3.symm.trans b3)
      have c2 := close_of_div (by omega) (b3.symm.trans a3)
      have c3 := a2.first
      have c4 := b2.first
      have := a2.next Q (by omega) hn b2 (by omega) (by omega) (by omega)
      omega
  have h1 := key h h'
  have h2 := key h' h
  omega

open Classical in
/-- the vertices for which there are such numbers; they depend only on the numbers of the long diagonals -/
noncomputable def cand (P : Nat → Nat → Nat) (n k m : Nat) : List Nat := (List.range n).filter fun i => decide (∃ q : Nat × Nat × Nat × Nat, Key P n m i q ∧ q.1 < 8 * k ∧ q.2.1 < 8 * k ∧ q.2.2.1 < 8 * k ∧ q.2.2.2 < 8 * k)
theorem mem_cand {P : Nat → Nat → Nat} {n k m i : Nat} : i ∈ cand P n k m ↔ i < n ∧ ∃ q : Nat × Nat × Nat × Nat, Key P n m i q ∧ q.1 < 8 * k ∧ q.2.1 < 8 * k ∧ q.2.2.1 < 8 * k ∧ q.2.2.2 < 8 * k := by simp [cand]
/-- the number of these vertices -/
theorem length_cand {P : Nat → Nat → Nat} {n k m : Nat} (Q : Numb P n k m) (hm : 7 ≤ m) (hn : 2 * m + 1 ≤ n) : (cand P n k m).length ≤ (8 * k) ^ 4 := by
  have h1 : ∀ i, ∃ q : Nat × Nat × Nat × Nat, i ∈ cand P n k m → Key P n m i q ∧ q.1 < 8 * k ∧ q.2.1 < 8 * k ∧ q.2.2.1 < 8 * k ∧ q.2.2.2 < 8 * k := fun i => by
    by_cases hi : i ∈ cand P n k m
    · obtain ⟨q, hq⟩ := (mem_cand.1 hi).2
      exact ⟨q, fun _ => hq⟩
    · exact ⟨(0, 0, 0, 0), fun h => absurd h hi⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h1
  refine count_digits (ι := Nat × Nat × Nat × Nat → Nat) (fun i i' => i = i') (8 * k) [fun q => q.1, fun q => q.2.1, fun q => q.2.2.1, fun q => q.2.2.2] (fun g i => g (f i)) _ ?_ ?_ ?_
  · intro i hi g hg
    obtain ⟨_, a1, a2, a3, a4⟩ := hf i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  · exact List.nodup_range.filter _
  · intro i i' hi hi' h
    have a1 := (hf i hi).1
    have a2 := (hf i' hi').1
    have e : f i = f i' := by
      have b1 := h (fun q => q.1) (by simp)
      have b2 := h (fun q => q.2.1) (by simp)
      have b3 := h (fun q => q.2.2.1) (by simp)
      have b4 := h (fun q => q.2.2.2) (by simp)
      exact Prod.ext b1 (Prod.ext b2 (Prod.ext b3 b4))
    exact a1.unique Q hm hn (e ▸ a2)
/-- If two numberings are equal, then they have the same vertices of this kind. -/
theorem cand_congr {P P' : Nat → Nat → Nat} {n k m : Nat} (hm : 3 ≤ m) (hn : 6 ≤ n) (h : ∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → P a b = P' a b) : cand P n k m = cand P' n k m := by
  have key : ∀ {P P' : Nat → Nat → Nat}, (∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → P a b = P' a b) → ∀ {i q}, Key P n m i q → Key P' n m i q := fun {P P'} h {i q} K => by
    rcases K with ⟨a1, a2, a3⟩ | ⟨a1, l, ⟨b1, b2, b3, b4, b5⟩, a3, a4⟩
    · have e1 := h (i + 1) (i + 4) (by omega) (by omega)
      have e2 := h (i + 2) (i + 5) (by omega) (by omega)
      exact Or.inl ⟨a1, by omega, by omega⟩
    · exact Or.inr ⟨a1, l, ⟨b1, b2, fun s s1 s2 => by rw [← h (i + 3) s s1 (by omega)]; exact b3 s s1 s2, fun t t1 t2 => by rw [← h (i + 3) t (by omega) (by omega)]; exact b4 t t1 t2,
        fun t t1 t2 => by rw [← h (i + 3) t (by omega) t2]; exact b5 t t1 t2⟩, a3, a4⟩
  unfold cand
  exact List.filter_congr fun i _ => decide_eq_decide.2 ⟨fun ⟨q, q1, q2⟩ => ⟨q, key h q1, q2⟩, fun ⟨q, q1, q2⟩ => ⟨q, key (fun a b h1 h2 => (h a b h1 h2).symm) q1, q2⟩⟩

namespace Colouring
variable {n k m : Nat} (h0 : 0 < n) {D : BookDrawing n k} (C : Colouring (D.col h0) (D.leaf h0) n k m) (hm : 7 ≤ m) (hn : 2 * m + 1 ≤ n) (hk : 2 ≤ k) (hkm : n ≤ k * (m + 1))
include C hm hn hk hkm
theorem exists_key {i : Nat} (hi : i ∈ exc (D.col h0) n) : ∃ q : Nat × Nat × Nat × Nat, Key (lift (D.col h0) 3) n m i q ∧ q.1 < 8 * k ∧ q.2.1 < 8 * k ∧ q.2.2.1 < 8 * k ∧ q.2.2.2 < 8 * k := by
  have Q := C.numb h0 (by omega) ⟨hn, by omega⟩ hk
  obtain ⟨h1, h2⟩ := mem_exc.1 hi
  have z : lift (D.col h0) 3 0 3 = 0 := by simp [lift, sumN]
  have t1 := Q.full_turn (a := 0) (b := 3) (by omega) (by omega)
  have t2 := Q.full_turn (a := 0 + n) (b := 3 + n) (by omega) (by omega)
  by_cases h3 : lift (D.col h0) 3 (i + 1) (i + 4) < lift (D.col h0) 3 (i + 2) (i + 5)
  · have := Q.le (a := i + 1) (b := i + 4) (a' := 0 + n) (b' := 3 + n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨(0, lift (D.col h0) 3 (i + 1) (i + 4), 0, 0), Or.inl ⟨rfl, rfl, h3⟩, by show 0 < _; omega, by show lift (D.col h0) 3 (i + 1) (i + 4) < _; omega, by show 0 < _; omega, by show 0 < _; omega⟩
  · -- the two next longer diagonals lie on the same page
    have h4 := Q.le (a := i + 1) (b := i + 4) (a' := i + 2) (b' := i + 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5 : D.col h0 (i + 1) (i + 4) = D.col h0 (i + 2) (i + 5) := (C.same_page (by omega) ⟨hn, by omega⟩ hk (by omega) (by omega) (by omega) (by omega)).2 (congrArg (· % k) (by omega))
    obtain ⟨j, l, B⟩ := C.stray_block (by omega) ⟨hn, by omega⟩ hk (r := i + 1) (by omega) h2 (by show D.col h0 (i + 2) (i + 4) ≠ D.col h0 (i + 2) (i + 5); rw [← h5]; exact h2)
    refine ⟨(1, j, (l - (i + 3)) / (m - 3), (i + 3 + l) % 3), Or.inr ⟨rfl, l, B, rfl, rfl⟩, by show 1 < _; omega, ?_, ?_, by show (i + 3 + l) % 3 < _; omega⟩
    · show j < _
      have b1 := B.first
      have b2 := B.last
      have b3 : lift (D.col h0) 3 (i + 3) l = j := B.mid l (Nat.le_refl l) (by omega)
      have := Q.le (a := i + 3) (b := l) (a' := 0 + n + n) (b' := 3 + n + n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · show (l - (i + 3)) / (m - 3) < _
      have b2 := B.last
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have b3 : k * (m + 1) ≤ k * (2 * (m - 3)) := Nat.mul_le_mul_left _ (by omega)
      have b4 : k * (2 * (m - 3)) = 2 * (k * (m - 3)) := by rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
      have b5 : 8 * k * (m - 3) = 8 * (k * (m - 3)) := Nat.mul_assoc _ _ _
      omega
/-- the vertices for which the diagonal between the two neighbours does not lie on the page of the next longer one are among them -/
theorem exc_sub {i : Nat} (hi : i ∈ exc (D.col h0) n) : i ∈ cand (lift (D.col h0) 3) n k m := mem_cand.2 ⟨(mem_exc.1 hi).1, C.exists_key h0 hm hn hk hkm hi⟩
end Colouring
end KPageCrossing
