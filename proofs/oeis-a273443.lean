import OMAStatements.S_oeis_a273443

/-!
Same argument as the merged proofs (@jleguina, @romechenko): the ON cells of stages 0 to 3 are described
explicitly, and from stage 4 on every cell but the centre is ON; each stage follows from the previous one by the
general `step` lemma, now as one induction over a single stage predicate `P t`.
-/

namespace OMA.S_oeis_a273443

open PowerSeries

theorem testBit721 (k : ℕ) :
    Nat.testBit 721 k = decide (k = 0 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 9) := by
  rcases Nat.lt_or_ge k 10 with h | h
  · interval_cases k <;> decide
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 721 < 2 ^ 10)
      (Nat.pow_le_pow_right (by norm_num) h))]
    simp; omega

/-- The general step, for stages described by predicates. -/
theorem step (t : ℕ) (P Q : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] [∀ x y, Decidable (Q x y)]
    (hP : ∀ x y, state t x y = decide (P x y))
    (hQ : ∀ x y, (Q x y ↔ (let k := (if P x y then 1 else 0) + 2 * ((if P (x - 1) y then 1 else 0)
      + (if P (x + 1) y then 1 else 0) + (if P x (y - 1) then 1 else 0)
      + (if P x (y + 1) then 1 else 0)); k = 0 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 9))) :
    ∀ x y, state (t + 1) x y = decide (Q x y) := by
  intro x y
  show Nat.testBit 721 _ = _
  rw [testBit721, hP, hP, hP, hP, hP]
  apply Bool.decide_congr
  rw [hQ]
  simp only [Bool.toNat, decide_eq_true_eq, cond_eq_if]

/-- The ON cells of stage `t`: stages 0 to 3, then everything but the origin. -/
def P : ℕ → ℤ → ℤ → Prop
  | 0, x, y => x = 0 ∧ y = 0
  | 1, x, y => ¬ ((x = 0 ∧ (y = 0 ∨ y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)))
  | 2, x, y => ¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1))
  | 3, x, y => ¬ (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ ¬ (x = 0 ∧ y = 0))
  | _ + 4, x, y => ¬ (x = 0 ∧ y = 0)

instance (t : ℕ) (x y : ℤ) : Decidable (P t x y) := by unfold P; split <;> infer_instance

theorem stage (t : ℕ) : ∀ x y, state t x y = decide (P t x y) := by
  induction t with
  | zero => exact fun x y => rfl
  | succ t ih =>
    refine step t _ _ ih fun x y => ?_
    by_cases h1 : P t x y <;> by_cases h2 : P t (x - 1) y <;> by_cases h3 : P t (x + 1) y <;>
      by_cases h4 : P t x (y - 1) <;> by_cases h5 : P t x (y + 1) <;> simp [h1, h2, h3, h4, h5] <;>
      rcases t with _ | _ | _ | _ | t <;> simp only [P] at * <;> omega

/-- Barker's formula `a(n) = 4n(1+n)` for `n > 3`: every cell but the centre is ON. -/
theorem closed_form (n : ℕ) (hn : 3 < n) : on n = 4 * n * (1 + n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have : ((Finset.range (2 * (k + 4) + 1) ×ˢ Finset.range (2 * (k + 4) + 1)).filter fun p : ℕ × ℕ =>
      state (k + 4) ((p.1 : ℤ) - ↑(k + 4)) ((p.2 : ℤ) - ↑(k + 4))) =
      (Finset.range (2 * (k + 4) + 1) ×ˢ Finset.range (2 * (k + 4) + 1)).erase (k + 4, k + 4) := by
    ext p
    simp [stage, P, Prod.ext_iff]
    constructor <;> intro h <;> omega
  rw [on, this, Finset.card_erase_of_mem (by simp), Finset.card_product, Finset.card_range]
  exact Nat.sub_eq_of_eq_add (by ring)

/-- Barker's recurrence. -/
theorem recurrence (n : ℕ) (hn : 6 < n) :
    (on n : ℤ) = 3 * on (n - 1) - 3 * on (n - 2) + on (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp (disch := omega) only [Nat.reduceSubDiff, closed_form]
  push_cast
  ring

/-- Barker's g.f. with the denominator cleared. -/
theorem gf : mk (fun n => (on n : ℤ)) * (1 - X) ^ 3 =
    (1 + X + 12 * X ^ 2 - 11 * X ^ 3 + 16 * X ^ 4 - 18 * X ^ 5 + 7 * X ^ 6 : PowerSeries ℤ) := by
  set A : PowerSeries ℤ := mk (fun n => (on n : ℤ)) with hA
  rw [show A * (1 - X) ^ 3 = A - C 3 * (A * X ^ 1) + C 3 * (A * X ^ 2) - A * X ^ 3 by rw [map_ofNat]; ring,
    show (1 + X + 12 * X ^ 2 - 11 * X ^ 3 + 16 * X ^ 4 - 18 * X ^ 5 + 7 * X ^ 6 : PowerSeries ℤ) =
      1 + X ^ 1 + C 12 * X ^ 2 - C 11 * X ^ 3 + C 16 * X ^ 4 - C 18 * X ^ 5 + C 7 * X ^ 6 by
      simp only [map_ofNat, pow_one]]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_one,
    coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 7 with h | h
  · have h0 : on 0 = 1 := by decide +kernel
    have h1 : on 1 = 4 := by decide +kernel
    have h2 : on 2 = 21 := by decide +kernel
    have h3 : on 3 = 41 := by decide +kernel
    interval_cases n <;> simp [h0, h1, h2, h3, closed_form]
  · have r := recurrence n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    linear_combination r

end OMA.S_oeis_a273443

theorem OMA.solution : type_of% @OMA.S_oeis_a273443.main :=
  ⟨OMA.S_oeis_a273443.closed_form, OMA.S_oeis_a273443.recurrence, OMA.S_oeis_a273443.gf⟩
