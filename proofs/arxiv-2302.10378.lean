import OMAStatements.S_arxiv_2302_10378
import Mathlib

-- Lemma 3.3 matrices of arXiv:2302.10378, following the merged proof by @ceejcake: the determinants
-- are expanded and checked by ring, and they vanish only at z = 0 because they are sums of even powers.

open OMA.S_arxiv_2302_10378 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10378.main := by
  have d2 : ∀ z : Fin 2 → ℝ, (M24 z).det = -(z 0 ^ 2 + z 1 ^ 2) := fun z => by
    simp [M24, Matrix.det_fin_two]; ring
  have d4 : ∀ z : Fin 3 → ℝ, (M37 z).det = (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 4 * z 2 ^ 4 := fun z => by
    simp [M37, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]; ring
  refine ⟨fun z => ⟨?_, ?_, d2 z, ?_⟩, fun z => ⟨?_, ?_, d4 z, ?_⟩, fun s x => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M24]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [M24]
  · rw [d2]; contrapose!; intro h; ext i; fin_cases i <;> simp <;> nlinarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M37]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [M37, Fin.exists_fin_succ]
  · rw [d4]; contrapose!; intro h
    have : z 0 ^ 2 + z 1 ^ 2 = 0 ∧ z 2 ^ 4 = 0 := by
      constructor <;> nlinarith [sq_nonneg (z 0 ^ 2 + z 1 ^ 2), pow_two_nonneg (z 2 ^ 2)]
    ext i; fin_cases i <;> simp_all <;> nlinarith
  · simp [g, M37, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
