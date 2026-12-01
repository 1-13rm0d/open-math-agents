import OMAStatements.S_mo_76969
import Mathlib

namespace OMA.P_mo_76969

open scoped InnerProductSpace ComplexOrder

abbrev R := C(unitInterval, ℂ)

/-- The continuous functions on the unit interval that vanish at the point 0. -/
noncomputable def S : Submodule ℂ R where
  carrier := {f | f 0 = 0}
  add_mem' := by simp_all
  zero_mem' := rfl
  smul_mem' := by simp_all

noncomputable def idf : R := ⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩

lemma orth (y : R) (hy : ∀ x ∈ S, ⟪x, y⟫_R = 0) : y = 0 :=
  DFunLike.coe_injective <| y.continuous.ext_on (dense_compl_singleton 0) continuous_const
    fun t ht => by
      have := congrArg (· t) (hy idf (show (((0 : unitInterval) : ℝ) : ℂ) = 0 by simp))
      simp_all [WithCStarModule.inner_def, idf]

end OMA.P_mo_76969

open scoped ComplexOrder

open OMA.P_mo_76969 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76969.main) := by
  intro h
  have := (isClosed_eq (continuous_eval_const 0) continuous_const : IsClosed (S : Set R)).closure_eq ▸
    (h R R S (fun c x (hx : x 0 = 0) => show (c * x) 0 = 0 by simp [hx]) orth).closure_eq ▸ Set.mem_univ (1 : R)
  exact one_ne_zero (show (1 : R) 0 = 0 from this)
