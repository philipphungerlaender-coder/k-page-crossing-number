import KPageCrossing.Digits
/-! The numbers of the diagonals with at least two vertices on both sides, in a drawing with the least possible number of crossings. -/
namespace KPageCrossing

/-- The numbers `P a b` of the long diagonals, that is of the diagonals `a, b` with `a + 3 ≤ b` and `b + 3 ≤ a + n`. If two of them cross, then their numbers differ by at most one if their classes differ by at most `m`, and by at least one otherwise. -/
structure Numb (P : Nat → Nat → Nat) (n k m : Nat) : Prop where
  flip : ∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → P b (a + n) = P a b + k
  le : ∀ {a b a' b' : Nat}, a ≤ a' → b ≤ b' → a + 3 ≤ b → b + 3 ≤ a + n → a' + 3 ≤ b' → b' + 3 ≤ a' + n → P a b ≤ P a' b'
  near : ∀ {a a' b b' : Nat}, a < a' → a' < b → b < b' → b' < a + n → a + 3 ≤ b → b + 3 ≤ a + n → a' + 3 ≤ b' → b' + 3 ≤ a' + n → a' - a + (b' - b) ≤ m → P a' b' ≤ P a b + 1
  far : ∀ {a a' b b' : Nat}, a < a' → a' < b → b < b' → b' < a + n → a + 3 ≤ b → b + 3 ≤ a + n → a' + 3 ≤ b' → b' + 3 ≤ a' + n → m < a' - a + (b' - b) → P a b + 1 ≤ P a' b'

/-- the numbers depend only on the pages of the long diagonals -/
theorem lift_agree {c c' : Nat → Nat → Nat} {n : Nat} (hn : 6 ≤ n) (h : ∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → c' a b = c a b) {a b : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) : lift c' 3 a b = lift c 3 a b := by
  unfold lift
  congr 1
  · exact sumN_congr fun i _ => by rw [h i (i + 3) (by omega) (by omega), h (i + 1) (i + 1 + 3) (by omega) (by omega)]
  · exact sumN_congr fun t ht => by rw [h a (a + 3 + t) (by omega) (by omega), h a (a + 3 + t + 1) (by omega) (by omega)]

section
variable {n k m : Nat} (h0 : 0 < n)
/-- a move does not change the pages of the long diagonals -/
theorem Move.long {D D' : BookDrawing n k} (hn : 5 ≤ n) (M : Move D D') {a b : Nat} (h1 : a + 3 ≤ b) (h2 : b + 3 ≤ a + n) : D'.col h0 a b = D.col h0 a b := by
  obtain ⟨u, v, w, u1, v1, _, _, h3⟩ := M
  exact Move.agree h0 hn u1 v1 h3 (by omega) (by omega) (fun h => by omega) fun h => by omega
theorem Colouring.numb {D : BookDrawing n k} (C : Colouring (D.col h0) (D.leaf h0) n k m) (hm : 3 ≤ m) (hn : 2 * m + 1 ≤ n ∧ (9 ≤ n ∨ k = 2)) (hk : 2 ≤ k) : Numb (lift (D.col h0) 3) n k m := by
  obtain ⟨N, E, e1, e2, e3, e4, e5, e6⟩ := exists_chain h0 hm hn hk C n (Nat.le_refl _)
  have tidy : ∀ a, (E N).col h0 (a + 1) (a + 3) = (E N).col h0 a (a + 3) ∨ (E N).col h0 (a + 1) (a + 3) = (E N).col h0 (a + 1) (a + 4) := by
    intro a
    have c1 := e6 (a % n) (Nat.mod_lt _ h0)
    unfold Tidy at c1
    have c2 : ∀ i j, (E N).col h0 (a % n + i) (a % n + j) = (E N).col h0 (a + i) (a + j) := fun i j => by
      unfold BookDrawing.col; simp only [Nat.mod_add_mod]
    have c3 : ∀ j, (E N).col h0 (a % n) (a % n + j) = (E N).col h0 a (a + j) := fun j => c2 0 j
    rw [c2, c2, c3] at c1; exact c1
  have S := e5.sorted_two hm hn hk tidy
  have W := e5.width (by omega) (by omega) S (by omega)
  -- the long diagonals keep their pages
  have long : ∀ t, t ≤ N → ∀ a b, a + 3 ≤ b → b + 3 ≤ a + n → (E t).col h0 a b = D.col h0 a b := by
    intro t
    induction t with
    | zero => intro _ a b _ _; rw [e2]
    | succ t ih => intro ht a b h1 h2; exact ((e4 t (by omega)).long h0 (by omega) h1 h2).trans (ih (by omega) a b h1 h2)
  have key : ∀ {a b}, a + 3 ≤ b → b + 3 ≤ a + n → lift ((E N).col h0) 2 a b = lift (D.col h0) 3 a b + lift ((E N).col h0) 2 0 3 := fun {a b} h1 h2 => by
    rw [e5.lift_two hm hn tidy h1 h2, lift_agree (by omega) (long N (Nat.le_refl _)) h1 h2]
  refine ⟨fun a b h1 h2 => ?_, fun {a b a' b'} h1 h2 h3 h4 h5 h6 => ?_, fun {a a' b b'} h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun {a a' b b'} h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  · have := S.flip a b (by omega) (by omega)
    rw [key h1 h2, key (a := b) (b := a + n) (by omega) (by omega)] at this
    omega
  · have := S.le (by omega) h1 h2 (by omega) (by omega) (by omega) (by omega)
    rw [key h3 h4, key h5 h6] at this
    omega
  · have := (W a a' b b' h1 h2 h3 h4).1 h9
    rw [key h5 h6, key h7 h8] at this
    omega
  · have := (W a a' b b' h1 h2 h3 h4).2 h9
    rw [key h5 h6, key h7 h8] at this
    omega
end
end KPageCrossing
