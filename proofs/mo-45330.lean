import OMAStatements.S_mo_45330
import Mathlib

-- Same argument as the merged proof: the path 0-1-2-3 has a 3-dimensional orthogonal representation, but
-- a zero-diagonal 3×3 unitary is supported on one of the two 3-cycles, so among the three consecutive
-- quotients one of the products `U₀⁻¹U₂`, `U₁⁻¹U₃`, `U₀⁻¹U₃` must have zero diagonal.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45330.main) := by
  intro h
  have Z (M : Matrix.unitaryGroup (Fin 3) ℂ) (hd : ∀ k, M.1 k k = 0) :
      (M.1 0 1 = 0 ∧ M.1 1 2 = 0 ∧ M.1 2 0 = 0) ∨ (M.1 0 2 = 0 ∧ M.1 1 0 = 0 ∧ M.1 2 1 = 0) := by
    have r := congrFun₂ (Matrix.mem_unitaryGroup_iff.mp M.2)
    have r00 := r 0 0
    have r11 := r 1 1
    have r22 := r 2 2
    have r01 := r 0 1
    have r02 := r 0 2
    have r12 := r 1 2
    have c12 := congrFun₂ (Matrix.mem_unitaryGroup_iff'.mp M.2) 1 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hd] at r00 r11 r22 r01 r02 r12 c12
    by_cases h : M.1 0 1 = 0
    · have h12 := r01.resolve_left fun h' => by simp [h, h'] at r00
      exact .inl ⟨h, h12, r12.resolve_left fun h' => by simp [h12, h'] at r11⟩
    · exact .inr ⟨c12.resolve_left h,
        r12.resolve_right fun h' => by simp [r02.resolve_left h, h'] at r22, r02.resolve_left h⟩
  obtain ⟨U, hU⟩ := h 4 3 (.fromRel fun i j => j.val = i.val + 1)
    ⟨![![0, 3/5, 4/5], ![1, 0, 0], ![0, 1, 0], ![3/5, 0, 4/5]],
      fun i => by fin_cases i <;> simp [OMA.S_mo_45330.ip, Fin.sum_univ_three, map_ofNat] <;> norm_num,
      fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_45330.ip, Fin.sum_univ_three] at hij ⊢⟩
  have N (A B C : Matrix.unitaryGroup (Fin 3) ℂ) (dA : ∀ k, A.1 k k = 0) (dB : ∀ k, B.1 k k = 0)
      (dC : ∀ k, C.1 k k = 0) :
      (∀ k, (A * B).1 k k = 0) ∨ (∀ k, (B * C).1 k k = 0) ∨ (∀ k, (A * B * C).1 k k = 0) := by
    rcases Z A dA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases Z B dB with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rcases Z C dC with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    all_goals first
      | (left; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]; done)
      | (right; left; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]; done)
      | (right; right; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *])
  rcases N ((U 0)⁻¹ * U 1) ((U 1)⁻¹ * U 2) ((U 2)⁻¹ * U 3) ((hU 0 1 (by decide)).2 (by simp))
    ((hU 1 2 (by decide)).2 (by simp)) ((hU 2 3 (by decide)).2 (by simp)) with k | k | k
  · rw [show (U 0)⁻¹ * U 1 * ((U 1)⁻¹ * U 2) = (U 0)⁻¹ * U 2 by group] at k
    exact absurd ((hU 0 2 (by decide)).1 k) (by simp)
  · rw [show (U 1)⁻¹ * U 2 * ((U 2)⁻¹ * U 3) = (U 1)⁻¹ * U 3 by group] at k
    exact absurd ((hU 1 3 (by decide)).1 k) (by simp)
  · rw [show (U 0)⁻¹ * U 1 * ((U 1)⁻¹ * U 2) * ((U 2)⁻¹ * U 3) = (U 0)⁻¹ * U 3 by group] at k
    exact absurd ((hU 0 3 (by decide)).1 k) (by simp)
