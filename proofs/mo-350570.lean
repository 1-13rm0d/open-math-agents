import OMAStatements.S_mo_350570
import Mathlib

-- Murty's argument as in the merged proof: for t in (0, 1), optimality at xs + t (x - xs) gives
-- 0 <= g . d + t / 2 * q; letting t -> 0+ gives g . d >= 0.
open Matrix OMA.S_mo_350570 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_350570.main := by
  intro m n A b c D hD xs hxs hmin x hx
  let g := c + xs ᵥ* D
  let d := x - xs
  let q := d ⬝ᵥ (D *ᵥ d)
  have key {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 ≤ g ⬝ᵥ d + t / 2 * q := by
    have := hmin (xs + t • d) ⟨fun i => ?_, fun j => ?_⟩
    rotate_left
    · simp [d, mulVec_add, mulVec_smul, mulVec_sub]
      nlinarith [hxs.1 i, hx.1 i]
    · simp [d]
      nlinarith [hxs.2 j, hx.2 j]
    have e : d ⬝ᵥ (D *ᵥ xs) = (xs ᵥ* D) ⬝ᵥ d := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hD.eq, dotProduct_mulVec]
    simp only [Q, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, e, ← dotProduct_mulVec xs D d] at this
    simp only [g, q, add_dotProduct, ← dotProduct_mulVec xs D d]
    nlinarith
  have := ge_of_tendsto (((by fun_prop : Continuous fun t : ℝ => g ⬝ᵥ d + t / 2 * q).tendsto' 0 _
    rfl).mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t h => key h.1 h.2)
  simp [d, dotProduct_sub] at this
  linarith

