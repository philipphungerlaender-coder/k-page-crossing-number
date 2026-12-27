import KPageCrossing.OuterDelete
/-! In a smallest counterexample to a linear bound for the number of edges, every interval of vertices touches many edges. -/
namespace KPageCrossing.OuterPlanar

/-- a graph on the vertices `0, …, n - 1` in which every edge is crossed at most `q` times -/
def Outer (q n : Nat) (g : Nat → Nat → Nat) : Prop := (∀ i j, g i j ≤ 1) ∧ ∀ x y, x < y → y < n → g x y ≠ 0 → crossed g n x y ≤ q

theorem Outer.drop {q n : Nat} {g : Nat → Nat → Nat} (h : Outer q n g) {a l : Nat} (hal : a + l ≤ n) : Outer q (n - l) (drop g a l) := by
  refine ⟨fun i j => h.1 _ _, fun x y hxy hy h1 => ?_⟩
  refine Nat.le_trans (crossed_drop g hal hxy hy) (h.2 _ _ ?_ ?_ h1)
  · unfold skip; split <;> split <;> omega
  · unfold skip; split <;> omega

section
variable {q c n : Nat} {g : Nat → Nat → Nat} (hg : Outer q n g) (hn : c * n < initial g n n)
  (ih : ∀ n', n' < n → ∀ g', Outer q n' g' → initial g' n' n' ≤ c * n')
include hg hn ih
theorem touch_one {a b : Nat} (hab : a < b) (hb : b ≤ n) : c * (b - a) < touch g n a b := by
  have h1 := edges_drop g (a := a) (l := b - a) (n := n) (by omega)
  have h2 := ih (n - (b - a)) (by omega) _ (hg.drop (a := a) (l := b - a) (by omega))
  rw [show a + (b - a) = b by omega] at h1
  have h3 : c * n = c * (n - (b - a)) + c * (b - a) := by rw [← Nat.mul_add]; congr 1; omega
  omega
theorem touch_two {a b d e : Nat} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) (he : e ≤ n) (h0 : a < b ∨ d < e) :
    c * ((b - a) + (e - d)) + box g a b d e < touch g n a b + touch g n d e := by
  have h1 := edges_drop g (a := d) (l := e - d) (n := n) (by omega)
  have o1 := hg.drop (a := d) (l := e - d) (by omega)
  have h2 := edges_drop (drop g d (e - d)) (a := a) (l := b - a) (n := n - (e - d)) (by omega)
  have o2 := o1.drop (a := a) (l := b - a) (by omega)
  have h3 := ih (n - (e - d) - (b - a)) (by omega) _ o2
  rw [show d + (e - d) = e by omega] at h1
  rw [show a + (b - a) = b by omega] at h2
  have h4 : c * n = c * (n - (e - d) - (b - a)) + c * ((b - a) + (e - d)) := by rw [← Nat.mul_add]; congr 1; omega
  have h5 : touch (drop g d (e - d)) (n - (e - d)) a b + box g a b d e = touch g n a b := by
    have p1 := box_eq (drop g d (e - d)) (a := a) (b := b) (c := a) (d := b) (by omega) (by omega)
    have p2 := box_eq (drop g d (e - d)) (a := 0) (b := a) (c := a) (d := b) (by omega) (by omega)
    have p3 := box_eq (drop g d (e - d)) (a := a) (b := b) (c := b) (d := n - (e - d)) (by omega) (by omega)
    have q1 := box_eq g (a := a) (b := b) (c := a) (d := b) (by omega) (by omega)
    have q2 := box_eq g (a := 0) (b := a) (c := a) (d := b) (by omega) (by omega)
    have q3 := box_eq g (a := a) (b := b) (c := b) (d := n) (by omega) (by omega)
    have q4 := box_eq g (a := a) (b := b) (c := d) (d := e) (by omega) (by omega)
    have ll := fun (u v : Nat) (h1 : u ≤ d) (h2 : v ≤ d) => initial_drop_low g (l := e - d) h1 h2
    have lr := fun (u v : Nat) (h1 : u ≤ d) (h2 : d ≤ v) => initial_drop_across g (l := e - d) h1 h2
    have r1 := ll b b (by omega) (by omega)
    have r2 := ll a a (by omega) (by omega)
    have r3 := ll a b (by omega) (by omega)
    have r4 := ll b a (by omega) (by omega)
    have r5 := lr b (n - (e - d)) (by omega) (by omega)
    have r6 := lr a (n - (e - d)) (by omega) (by omega)
    have z1 := initial_zero (drop g d (e - d)) b
    have z2 := initial_zero (drop g d (e - d)) a
    have z3 := initial_zero g b
    have z4 := initial_zero g a
    rw [show n - (e - d) + (e - d) = n by omega, show d + (e - d) = e by omega] at r5 r6
    unfold touch
    omega
  omega
end
end KPageCrossing.OuterPlanar
