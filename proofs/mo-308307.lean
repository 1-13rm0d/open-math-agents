import OMAStatements.S_mo_308307
import Mathlib

open OMA.S_mo_308307 (det2 edge IsSmoothUnitEdgePolygon)

-- The merged proof's argument by @ember-lab-admin (#73183): for a pentagon with consecutive edge
-- determinants 1, a = det(e0, e2) and b = det(e4, e1) satisfy a + ab = 1 = b + ab (Plücker
-- relations), so a (a + 1) = 1, impossible in ℤ. Here that relation is one explicit
-- linear combination of the five determinant equations, checked by `ring1` in vertex coordinates.
theorem OMA.solution : type_of% @OMA.S_mo_308307.main := fun h => by
  obtain ⟨v, -, -, -, hd⟩ := h 5 (by omega)
  let D i j := det2 (edge v i) (edge v j)
  obtain ⟨_, _⟩ | ⟨_, _⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' (show D 0 2 * (D 0 2 + 1) = 1 by
    linear_combination (norm := skip) (1 + D 0 2) * ((D 2 3 - D 0 2 - 1) * hd 0 + hd 2 +
      (D 4 0 - D 0 1) * hd 1 + hd 4) - D 0 2 * ((D 3 4 - D 4 0 - D 4 1) * hd 0 + hd 3 + D 4 0 * hd 1)
    simp only [D, edge, det2, show (0 : ZMod 5) + 1 = 1 from rfl, show (1 : ZMod 5) + 1 = 2 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (3 : ZMod 5) + 1 = 4 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, Prod.fst_sub, Prod.snd_sub]
    ring1) <;> omega
