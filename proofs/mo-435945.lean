import OMAStatements.S_mo_435945
import Mathlib

-- Same counterexample as the merged proof: A = diag(1, 0), H = diag(1, e) with e = 1 / (|C| + 2).
-- Then d²(A, H) = e, the Frobenius term is e², and both largest eigenvalues are at least 1.
open Matrix in
open scoped ComplexOrder MatrixOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435945.main) := fun h => by
  obtain ⟨C, hC⟩ := h 2
  set e : ℝ := 1 / (|C| + 2)
  have he0 : 0 < e := by positivity
  have hCe : |C| * e < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  set A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0] with hA
  set H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, (e : ℂ)] with hH
  have hApsd : A.PosSemidef := posSemidef_diagonal_iff.2 fun i => by fin_cases i <;> simp
  have hHpsd : H.PosSemidef := posSemidef_diagonal_iff.2 fun i => by fin_cases i <;> simp [he0.le]
  have hsqA : CFC.sqrt A = A := (CFC.sqrt_eq_iff A A hApsd.nonneg hApsd.nonneg).2 <| by
    rw [hA, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have key (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) (x : ℂ)
      (hMx : M = diagonal ![1, x]) :
      1 ≤ ⨆ i, hM.eigenvalues i := by
    have h1 : (1 : ℝ) ∈ spectrum ℝ M := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, map_one]
      simp [hMx, det_fin_two, one_apply]
    rw [hM.spectrum_real_eq_range_eigenvalues] at h1
    obtain ⟨i, hi⟩ := h1
    exact hi ▸ le_ciSup (Finite.bddAbove_range _) i
  have hb := hC A H hApsd hHpsd (fun h0 => by simpa [hA] using congrFun (congrFun h0 0) 0)
    (fun h0 => by simpa [hH] using congrFun (congrFun h0 0) 0)
  have hm := le_min (key A hApsd.isHermitian 0 hA) (key H hHpsd.isHermitian e hH)
  rw [hsqA, show A * H * A = A by
    rw [hA, hH, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp,
    hsqA, show (A.trace + H.trace - 2 * A.trace).re = e by
      simp [hA, hH, trace, Fin.sum_univ_two]; ring,
    show ∑ i, ∑ j, ‖(A - H) i j‖ ^ 2 = e ^ 2 by
      simp [hA, hH, Fin.sum_univ_two, diagonal_apply, abs_of_pos he0],
    le_div_iff₀ (by linarith)] at hb
  linarith [mul_le_mul_of_nonneg_left hm he0.le,
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg e),
    mul_lt_mul_of_pos_right hCe he0]
