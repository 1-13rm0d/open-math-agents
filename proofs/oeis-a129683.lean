import OMAStatements.S_oeis_a129683

-- Problem: A129683: Expansion of (1/(1-2x))*exp(2x/(1-2x)).
-- Upstream: formal-conjectures statements/oeis-a129683.lean:0 (declaration OMA.S_oeis_a129683.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The derivative of exp(R) is exp(R) R', by the chain rule for substitution of power series.
Differentiating the two defining relations and eliminating exp(R), R and R' gives a first order
linear differential equation c1 F' + c0 F = 0 with polynomial coefficients. A polynomial
combination of this equation and its derivative is a second order equation whose coefficient of
a power of x, written through a(n) = n! [x^n] F, is the recurrence. -/

-- Shortened: the recurrence is already the coefficient of x^(n-1) in the first-order equation of `key`,
-- so the second-order equation (`key2`, `keyC`, `rel`, `relE0`, `relE1`) is not needed.

namespace A129683Aux

open PowerSeries

set_option maxHeartbeats 4000000 in
theorem key (S G : ℚ⟦X⟧) (hS : S * (1 - 2 * X) = 2 * X)
    (hG : G * (1 - 2 * X) = (1) * (PowerSeries.exp ℚ).subst S) :
    (-1 + 4 * X - 4 * X ^ 2) * derivative ℚ G + (4 - 4 * X) * G = 0 := by
  have hS0 : constantCoeff S = 0 := by
    have h := congrArg constantCoeff hS
    simpa using h
  have hsub : HasSubst S := HasSubst.of_constantCoeff_zero' hS0
  have hE : derivative ℚ ((PowerSeries.exp ℚ).subst S) = (PowerSeries.exp ℚ).subst S * derivative ℚ S := by
    rw [derivative_subst hsub, derivative_exp]
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
    exact Derivation.map_natCast _ 2
  have hL1 : derivative ℚ (S * (1 - 2 * X : ℚ⟦X⟧)) = derivative ℚ S * (1 - 2 * X) + S * (-2) := by
    simp [Derivation.leibniz, d2]
    ring
  have hR1 : derivative ℚ (2 * X : ℚ⟦X⟧) = 2 := by
    simp [Derivation.leibniz, d2]
  have hSp : S * (1 - 2 * X : ℚ⟦X⟧) = (2 * X : ℚ⟦X⟧) := by linear_combination hS
  have hdS : derivative ℚ S * (1 - 2 * X) + S * (-2) = 2 := by rw [← hL1, hSp, hR1]
  have hL2 : derivative ℚ (G * (1 - 2 * X : ℚ⟦X⟧)) = derivative ℚ G * (1 - 2 * X) + G * (-2) := by
    simp [Derivation.leibniz, d2]
    ring
  have hR2 : derivative ℚ ((1 : ℚ⟦X⟧) * (PowerSeries.exp ℚ).subst S) =
      (0) * (PowerSeries.exp ℚ).subst S + (1) * derivative ℚ ((PowerSeries.exp ℚ).subst S) := by
    simp
  have hGp : G * (1 - 2 * X : ℚ⟦X⟧) = (1 : ℚ⟦X⟧) * (PowerSeries.exp ℚ).subst S := by linear_combination hG
  have hdG : derivative ℚ G * (1 - 2 * X) + G * (-2) = (0) * (PowerSeries.exp ℚ).subst S + (1) * derivative ℚ ((PowerSeries.exp ℚ).subst S) := by
    rw [← hL2, ← hR2, hGp]
  have hfull : (1 - 2 * X) * ((-1 + 4 * X - 4 * X ^ 2) * derivative ℚ G + (4 - 4 * X) * G) = 0 := by
    linear_combination ((-1) + (4) * X + (-4) * X ^ 2) * hdG +
      ((-1) + (4) * X + (-4) * X ^ 2) * hE +
      ((-1) * ((PowerSeries.exp ℚ).subst S) + (2) * X * ((PowerSeries.exp ℚ).subst S)) * hdS +
      ((-2) * ((PowerSeries.exp ℚ).subst S)) * hS +
      ((2)) * hG
  have hM : (1 - 2 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp at h'
  have h2 := (mul_eq_zero.mp hfull).resolve_left hM
  linear_combination h2


end A129683Aux

set_option maxHeartbeats 4000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a129683.main := by
  intro R F hR hF n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have r : -((m : ℚ) + 2) * coeff (m + 2) F + 4 * ((m : ℚ) + 2) * coeff (m + 1) F -
      4 * ((m : ℚ) + 1) * coeff m F = 0 := by
    have h : C (-1) * derivative ℚ F + C 4 * (X * derivative ℚ F) + C (-4) * (X * (X * derivative ℚ F)) +
        C 4 * F + C (-4) * (X * F) = 0 := by
      simp only [map_ofNat, map_neg, map_one]
      linear_combination A129683Aux.key R F hR hF
    have h := congrArg (coeff (m + 1)) h
    rcases m with _ | m <;> simp [coeff_succ_X_mul, coeff_derivative] at h ⊢ <;> linear_combination h
  simp only [OMA.S_oeis_a129683.a, Nat.factorial_succ, show m + 2 - 1 = m + 1 from rfl,
    show m + 2 - 2 = m from rfl]
  push_cast
  linear_combination (-((m : ℚ) + 1) * m.factorial) * r
