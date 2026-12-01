import OMAStatements.S_mo_434426
import Mathlib

-- Problem: mo-434426, the double series of 1 / (s_m (s_m + s_n)) with s_m = a^m / m, a > 1,
-- equals a^2 / (2 (a - 1)^4).
-- Same argument as the merged proof by @ivillar: T(m, n) + T(n, m) = (1 / s_m) (1 / s_n) with all
-- terms positive, so twice the double sum is the square of the sum of m / a^m = a / (a - 1)^2.

open OMA.S_mo_434426 in
theorem OMA.solution : type_of% @OMA.S_mo_434426.main := by
  intro a ha
  have ha0 : 0 < a := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  have hs m : 0 < scale a m := by unfold scale; positivity
  have hU : HasSum (fun m => 1 / scale a m) (a / (a - 1) ^ 2) := by
    rw [show (fun m => 1 / scale a m) = fun n => ((n + 1 : ℕ) : ℝ) * a⁻¹ ^ (n + 1) from
      funext fun m => by simp [scale]; ring, show a / (a - 1) ^ 2 = a⁻¹ / (1 - a⁻¹) ^ 2 -
      ∑ i ∈ Finset.range 1, (i : ℝ) * a⁻¹ ^ i by simp; field_simp]
    exact (hasSum_nat_add_iff' 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [norm_inv, Real.norm_eq_abs, abs_of_pos ha0]; exact inv_lt_one_of_one_lt₀ ha))
  have hT (p : ℕ × ℕ) :
      term a p.1 p.2 + term a p.2 p.1 = 1 / scale a p.1 * (1 / scale a p.2) := by
    have := hs p.1; have := hs p.2; unfold term; field_simp; ring
  have h0 m n : 0 ≤ term a m n := by have := hs m; have := hs n; unfold term; positivity
  have hP := hU.mul hU (hU.summable.mul_of_nonneg hU.summable (fun m => (one_div_pos.2 (hs m)).le)
    fun m => (one_div_pos.2 (hs m)).le)
  have hF : Summable fun p : ℕ × ℕ => term a p.1 p.2 :=
    .of_nonneg_of_le (fun p => h0 _ _) (fun p => by linarith [hT p, h0 p.2 p.1]) hP.summable
  have hS :=
    (hF.hasSum.add ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hF.hasSum)).unique (hP.congr_fun hT)
  rw [← hF.tsum_prod]
  field_simp at hS ⊢
  linear_combination hS
