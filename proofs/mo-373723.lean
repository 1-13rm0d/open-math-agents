import OMAStatements.S_mo_373723
import Mathlib

/-!
# Disproof of mo-373723 (tanh statistics do not determine a distribution)

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/373723

The function `x ↦ tanh ⟪x, z⟫` is odd, so its integral against any probability measure that is
symmetric under `x ↦ -x` vanishes, for every `z`. In dimension one the normalised Lebesgue measures
on the balls of radius 1 and 2 about the origin are both symmetric and absolutely continuous, so
all of these statistics agree (they are all zero), yet the two measures differ: the first gives
the unit ball mass 1 and the second gives it mass 1/2.
-/

open MeasureTheory Metric ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373723.main) := fun h => by
  have v r (hr : (0 : ℝ) < r) := (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) hr).ne'
  have := cond_apply_self (v 1 one_pos) measure_ball_lt_top.ne
  rw [h 1 _ _ (cond_isProbabilityMeasure_of_finite (v 1 one_pos) measure_ball_lt_top.ne)
    (cond_isProbabilityMeasure_of_finite (v 2 two_pos) measure_ball_lt_top.ne)
    cond_absolutelyContinuous cond_absolutelyContinuous fun z => by
      have (r : ℝ) := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg _).measurableEmbedding (fun x => Real.tanh (inner ℝ x z)) (ball 0 r)
      simp [integral_neg, neg_eq_iff_add_eq_zero, ← two_mul] at this
      simp [ProbabilityTheory.cond, integral_smul_measure, this],
    cond_apply measurableSet_ball, Set.inter_eq_self_of_subset_right (ball_subset_ball one_le_two)] at this
  simp [ENNReal.mul_inv, mul_assoc, ENNReal.inv_mul_cancel, v 1 one_pos, measure_ball_lt_top.ne,
    show volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 2) = 2 * volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) by
      simpa using Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin 1)) zero_le_two] at this
