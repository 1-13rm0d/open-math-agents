import OMAStatements.S_mo_299562
import Mathlib

-- Proof: both dual operators are computed explicitly and are unique (the grading forces the shape,
-- and [L, Lam] = hdeg fixes the eight free entries); their commutator has entry (1, H^2) = 1/364.
-- Credit: @t1c1 (merged argument and matrices); this version checks both classes in one lemma.
-- Author: Thomas Ciszek

namespace OMA.P_mo_299562
open OMA.S_mo_299562

/-- The dual Lefschetz operator of `2 H - E`. -/
noncomputable def lamA : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 12/7, 3/7, 0, 0, 0;
     0, 0, 0, 31/14, -6/7, 0;
     0, 0, 0, -6/7, -4/7, 0;
     0, 0, 0, 0, 0, 12/7;
     0, 0, 0, 0, 0, 3/7;
     0, 0, 0, 0, 0, 0]

/-- The dual Lefschetz operator of `3 H - E`. -/
noncomputable def lamB : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 27/26, 3/26, 0, 0, 0;
     0, 0, 0, 107/78, -9/26, 0;
     0, 0, 0, -9/26, -23/26, 0;
     0, 0, 0, 0, 0, 27/26;
     0, 0, 0, 0, 0, 3/26;
     0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 1000000 in
/-- Both claimed operators are dual, and any dual operator equals them: all 72 entry equations
of `IsDual` are expanded and the entries of `Lam` are solved by `linarith`. -/
lemma key : ∀ a M, a = 2 ∧ M = lamA ∨ a = 3 ∧ M = lamB →
    IsDual (lef a (-1)) M ∧ ∀ Lam, IsDual (lef a (-1)) Lam → Lam = M := by
  rintro a M (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨⟨?_, ?_⟩, fun Lam ⟨h1, h2⟩ => ?_⟩ <;>
    simp only [← Matrix.ext_iff] at * <;>
    simp [Fin.forall_fin_succ, lef, cupH, cupE, hdeg, lamA, lamB, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at * <;>
    (try casesm* _ ∧ _) <;> norm_num <;> (try split_ands) <;> linarith

theorem solution : (∃ Lam1, IsDual (lef 2 (-1)) Lam1) ∧ (∃ Lam2, IsDual (lef 3 (-1)) Lam2) ∧
    ∀ Lam1 Lam2, IsDual (lef 2 (-1)) Lam1 → IsDual (lef 3 (-1)) Lam2 →
      Lam1 * Lam2 ≠ Lam2 * Lam1 := by
  obtain ⟨d1, u1⟩ := key 2 lamA (.inl ⟨rfl, rfl⟩)
  obtain ⟨d2, u2⟩ := key 3 lamB (.inr ⟨rfl, rfl⟩)
  refine ⟨⟨_, d1⟩, ⟨_, d2⟩, fun L1 L2 h₁ h₂ h => ?_⟩
  have e := congrFun (congrFun h 0) 3
  simp [u1 _ h₁, u2 _ h₂, lamA, lamB, Matrix.mul_apply, Fin.sum_univ_succ] at e
  norm_num at e

end OMA.P_mo_299562

theorem OMA.solution : type_of% @OMA.S_mo_299562.main := OMA.P_mo_299562.solution
