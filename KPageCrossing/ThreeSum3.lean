import KPageCrossing.ThreeSum2
/-! Three pages: the sums for the number of the sorted drawings with the least possible number of crossings. -/
namespace KPageCrossing

theorem powers (T : Nat) : ∀ h, h ≤ T → (sumN h fun i => 2 ^ (T - (i + 1))) + 2 ^ (T - h) = 2 ^ T
  | 0, _ => by simp [sumN]
  | h + 1, hT => by
    have ih := powers T h (by omega)
    simp only [sumN]
    rw [show T - h = T - (h + 1) + 1 by omega, Nat.pow_succ] at ih
    omega
theorem powers_inner (h : Nat) : ∀ R, R ≤ h → (sumN h fun j => 2 ^ (R - (j + 1))) + R + 1 = 2 ^ R + h
  | 0, _ => by
    rw [sumN_congr (G := fun _ => 1) fun j _ => by rw [Nat.zero_sub], sumN_const]; omega
  | R + 1, hR => by
    obtain ⟨l, rfl⟩ : ∃ l, h = l + 1 := ⟨h - 1, by omega⟩
    have ih := powers_inner l R (by omega)
    rw [sumN_first, sumN_congr (G := fun j => 2 ^ (R - (j + 1))) fun j _ => by congr 1; omega, show R + 1 - (0 + 1) = R by omega, Nat.pow_succ]
    omega
theorem count_down (c : Nat) : ∀ h, 2 * (sumN h fun i => h + c - i) = h * h + h + 2 * (c * h)
  | 0 => by simp [sumN]
  | h + 1 => by
    have ih := count_down c h
    rw [sumN_first, sumN_congr (G := fun i => h + c - i) fun i _ => by omega, Nat.mul_add, ih]
    simp only [Nat.mul_add, Nat.add_mul]; omega
theorem powers_outer (c h : Nat) (hc : c ≤ 1) : 2 * (sumN h fun i => sumN h fun j => 2 ^ (h + c - (i + 1) - (j + 1))) + h + 2 * (c * h) + 2 * 2 ^ c = 2 * 2 ^ (h + c) + h * h := by
  have a1 := powers (h + c) h (by omega)
  have a2 := count_down c h
  have a3 : (sumN h fun i => sumN h fun j => 2 ^ (h + c - (i + 1) - (j + 1))) + (sumN h fun i => h + c - i) = (sumN h fun i => 2 ^ (h + c - (i + 1))) + h * h := by
    rw [← sumN_add, ← sumN_const h h, ← sumN_add]
    exact sumN_congr fun i hi => by have := powers_inner h (h + c - (i + 1)) (by omega); omega
  rw [Nat.add_sub_cancel_left] at a1
  omega
section
variable (T h : Nat)
/-- the values of `Phi` -/
theorem Phi_one : Phi T 1 1 h h = 4 * 2 ^ T + 4 * (sumN h fun i => 2 ^ (T - (i + 1))) + sumN h fun i => sumN h fun j => 2 ^ (T - (i + 1) - (j + 1)) := by
  unfold Phi
  have e1 : ∀ i, T - 1 - i = T - (i + 1) := fun i => by omega
  have e2 : ∀ i j, T - (i + 1) - 1 - j = T - (i + 1) - (j + 1) := fun i j => by omega
  simp only [e1, e2, sumN_add, sumN_mul_right, Nat.pow_succ]; omega
theorem Phi_two : Phi T 0 1 (h + 1) h = 6 * 2 ^ T + 5 * (sumN h fun i => 2 ^ (T - (i + 1))) + sumN h fun i => sumN h fun j => 2 ^ (T - (i + 1) - (j + 1)) := by
  unfold Phi
  have e1 : ∀ i, T - 1 - i = T - (i + 1) := fun i => by omega
  have e2 : ∀ i j, T - (i + 1) - 1 - j = T - (i + 1) - (j + 1) := fun i j => by omega
  rw [sumN_first]
  simp only [Nat.sub_zero, e1, e2, sumN_add, sumN_mul_right, Nat.pow_succ]; omega
theorem Phi_two' : Phi T 1 0 h (h + 1) = 6 * 2 ^ T + 5 * (sumN h fun i => 2 ^ (T - (i + 1))) + sumN h fun i => sumN h fun j => 2 ^ (T - (i + 1) - (j + 1)) := by
  unfold Phi
  have e1 : ∀ i, T - 1 - i = T - (i + 1) := fun i => by omega
  simp only [Nat.sub_zero, sumN_first, e1, sumN_add, sumN_mul_right, Nat.pow_succ]; omega
theorem Phi_three : Phi T 0 0 (h + 1) (h + 1) = 9 * 2 ^ T + 6 * (sumN h fun i => 2 ^ (T - (i + 1))) + sumN h fun i => sumN h fun j => 2 ^ (T - (i + 1) - (j + 1)) := by
  unfold Phi
  simp only [Nat.sub_zero, sumN_first, sumN_add, sumN_mul_right, Nat.pow_succ]; omega
end

/-- from an equation with a common factor -/
theorem cancel_factor {L c P Q V : Nat} (h : L + c * P = c * Q) (h' : Q = P + V) : L = c * V := by
  rw [h', Nat.mul_add] at h; omega
section
variable {n δ : Nat}
/-- the numbers of codes for odd `n` -/
theorem tcodes_odd {u : Nat} (hu : 2 ≤ u) (hδ : δ = 2 * u) (t : Nat) : (n = 6 * u + 1 → (tcodes n δ t).length = 2 ^ (δ - 3) * (24 * 2 ^ u - (12 * u + 26))) ∧ (n + 1 = 6 * u → (tcodes n δ t).length = 2 ^ (δ - 3) * (12 * 2 ^ u - (10 * u + 12))) := by
  obtain ⟨h, rfl⟩ : ∃ h, u = h + 1 := ⟨u - 1, by omega⟩
  have key : ∀ T, (n = 3 * δ + 1 ∨ n + 1 = 3 * δ) → mid n δ t = T → mid n δ (t + δ) = T → T ≤ h + 1 → (tcodes n δ t).length + 2 ^ (δ - 3) * (2 * 2 ^ (T + 1) + 4 * (T + 1) + (h + 3) * (h + 2)) =
      2 ^ (δ - 3) * (2 * (6 * 2 ^ T + 5 * (sumN h fun i => 2 ^ (T - (i + 1))) + sumN h fun i => sumN h fun j => 2 ^ (T - (i + 1) - (j + 1))) + 4 * 2 ^ T) := by
    intro T h3 e1 e2 e3
    have k := tcodes_count (by omega) h3 t
    rw [e1, e2] at k
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · rw [show (t + δ) % 2 = 0 by omega, show (n + (t + δ)) % 2 = 1 by omega, show (n + t) % 2 = 1 by omega, ht, show low δ (t + δ) = h + 1 by unfold low; omega, show low δ (n + (t + δ)) = h by unfold low; omega,
        show low δ t = h + 1 by unfold low; omega, show low δ (n + t) = h by unfold low; omega, Phi_two] at k
      rw [show T + 1 - 0 - 1 = T by omega] at k
      rw [k]; congr 1; omega
    · rw [show (t + δ) % 2 = 1 by omega, show (n + (t + δ)) % 2 = 0 by omega, show (n + t) % 2 = 0 by omega, ht, show low δ (t + δ) = h by unfold low; omega, show low δ (n + (t + δ)) = h + 1 by unfold low; omega,
        show low δ t = h by unfold low; omega, show low δ (n + t) = h + 1 by unfold low; omega, Phi_two', Nat.mul_comm (h + 2)] at k
      rw [show T + 1 - 1 - 0 = T by omega] at k
      rw [k]; congr 1; omega
  constructor
  · intro hn
    refine cancel_factor (key (h + 1) (by omega) (by unfold mid low; omega) (by unfold mid low; omega) (Nat.le_refl _)) ?_
    have a1 := powers (h + 1) h (by omega)
    have a2 := powers_outer 1 h (by omega)
    have a3 : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
    have a4 : (h + 3) * (h + 2) = h * h + 5 * h + 6 := by simp only [Nat.mul_add, Nat.add_mul]; omega
    rw [show h + 1 - h = 1 by omega] at a1
    rw [a4, Nat.pow_succ 2 (h + 1)]
    omega
  · intro hn
    refine cancel_factor (key h (by omega) (by unfold mid low; omega) (by unfold mid low; omega) (by omega)) ?_
    have a1 := powers h h (by omega)
    have a2 := powers_outer 0 h (by omega)
    have a3 : h < 2 ^ h := Nat.lt_two_pow_self
    have a4 : (h + 3) * (h + 2) = h * h + 5 * h + 6 := by simp only [Nat.mul_add, Nat.add_mul]; omega
    rw [Nat.sub_self] at a1
    simp only [Nat.add_zero] at a2
    rw [a4, Nat.pow_succ 2 h]
    omega
/-- the numbers of codes for even `n` -/
theorem tcodes_even {u : Nat} (hu : 1 ≤ u) (hδ : δ = 2 * u + 1) (t : Nat) :
    (n = 6 * u + 4 → (tcodes n δ t).length = 2 ^ (δ - 3) * (if (t + δ) % 2 = 1 then 30 * 2 ^ u - (12 * u + 30) else 38 * 2 ^ u - (12 * u + 34))) ∧
    (n = 6 * u + 2 → (tcodes n δ t).length = 2 ^ (δ - 3) * (if (t + δ) % 2 = 1 then 15 * 2 ^ u - (10 * u + 15) else 19 * 2 ^ u - (10 * u + 19))) := by
  obtain ⟨h, rfl⟩ : ∃ h, u = h + 1 := ⟨u - 1, by omega⟩
  have key : ∀ T, (n = 3 * δ + 1 ∨ n + 1 = 3 * δ) → n % 2 = 0 → ((t + δ) % 2 = 1 → mid n δ t = T + 1 ∧ mid n δ (t + δ) = T) → ((t + δ) % 2 = 0 → mid n δ t = T ∧ mid n δ (t + δ) = T + 1) →
      (tcodes n δ t).length + 2 ^ (δ - 3) * ((if (t + δ) % 2 = 1 then 4 * 2 ^ (T + 1) + 4 * (T + 1) else 4 * 2 ^ T + 4 * (T + 2)) + (h + 3) * (h + 3)) =
      2 ^ (δ - 3) * ((4 * 2 ^ (T + 1) + 4 * (sumN (h + 1) fun i => 2 ^ (T + 1 - (i + 1))) + sumN (h + 1) fun i => sumN (h + 1) fun j => 2 ^ (T + 1 - (i + 1) - (j + 1))) +
        (9 * 2 ^ T + 6 * (sumN h fun i => 2 ^ (T - (i + 1))) + sumN h fun i => sumN h fun j => 2 ^ (T - (i + 1) - (j + 1))) + 4 * (if (t + δ) % 2 = 1 then 2 ^ T else 2 ^ (T + 1))) := by
    intro T h3 h4 e1 e2
    have k := tcodes_count (by omega) h3 t
    rcases Nat.mod_two_eq_zero_or_one (t + δ) with ht | ht
    · obtain ⟨e1, e3⟩ := e2 ht
      rw [e1, e3, show t % 2 = 1 by omega, show (n + (t + δ)) % 2 = 0 by omega, show (n + t) % 2 = 1 by omega, ht, show low δ (t + δ) = h + 1 by unfold low; omega, show low δ (n + (t + δ)) = h + 1 by unfold low; omega,
        show low δ t = h + 1 by unfold low; omega, show low δ (n + t) = h + 1 by unfold low; omega, Phi_one, Phi_three, show h + 1 + 2 = h + 3 from rfl] at k
      rw [show T + 1 - 0 - 0 = T + 1 by omega] at k
      rw [ht, ite_eq_right (by decide), ite_eq_right (by decide)]
      refine Eq.trans ?_ (k.trans ?_)
      · congr 2; rw [Nat.pow_succ]; omega
      · congr 1; omega
    · obtain ⟨e1, e3⟩ := e1 ht
      rw [e1, e3, show t % 2 = 0 by omega, show (n + (t + δ)) % 2 = 1 by omega, show (n + t) % 2 = 0 by omega, ht, show low δ (t + δ) = h + 1 by unfold low; omega, show low δ (n + (t + δ)) = h + 1 by unfold low; omega,
        show low δ t = h + 1 by unfold low; omega, show low δ (n + t) = h + 1 by unfold low; omega, Phi_one, Phi_three, show h + 1 + 2 = h + 3 from rfl] at k
      rw [show T + 1 + 1 - 1 - 1 = T by omega] at k
      rw [ht, ite_eq_left rfl, ite_eq_left rfl]
      refine Eq.trans ?_ (k.trans ?_)
      · congr 2; rw [Nat.pow_succ 2 (T + 1)]; omega
      · congr 1
  have a4 : (h + 3) * (h + 3) = h * h + 6 * h + 9 := by simp only [Nat.mul_add, Nat.add_mul]; omega
  have a5 : (h + 1) * (h + 1) = h * h + 2 * h + 1 := by simp only [Nat.mul_add, Nat.add_mul]; omega
  constructor
  · intro hn
    refine cancel_factor (key (h + 1) (by omega) (by omega) (fun ht => by unfold mid low; omega) (fun ht => by unfold mid low; omega)) ?_
    have a1 := powers (h + 1) h (by omega)
    have a2 := powers_outer 1 h (by omega)
    have b1 := powers (h + 1 + 1) (h + 1) (by omega)
    have b2 := powers_outer 1 (h + 1) (by omega)
    have a3 : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
    rw [show h + 1 - h = 1 by omega] at a1
    rw [show h + 1 + 1 - (h + 1) = 1 by omega] at b1
    rw [a5] at b2
    rw [a4, Nat.pow_succ 2 (h + 1)] at *
    split <;> omega
  · intro hn
    refine cancel_factor (key h (by omega) (by omega) (fun ht => by unfold mid low; omega) (fun ht => by unfold mid low; omega)) ?_
    have a1 := powers h h (by omega)
    have a2 := powers_outer 0 h (by omega)
    have b1 := powers (h + 1) (h + 1) (by omega)
    have b2 := powers_outer 0 (h + 1) (by omega)
    have a3 : h < 2 ^ h := Nat.lt_two_pow_self
    rw [Nat.sub_self] at a1 b1
    simp only [Nat.add_zero] at a2 b2
    rw [a5] at b2
    rw [a4]
    simp only [Nat.pow_succ 2 h] at *
    split <;> omega
end
end KPageCrossing
