import OMAStatements.S_oeis_a263326

open OMA.S_oeis_a263326

-- Uses T. Adamczewski's counterexample recorded in OEIS A263326 and the incumbent proof.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263326.main) := by
  intro h
  have eq : shiftedDivisorSum 31 1 5 = shiftedDivisorSum 31 1 1829 := by
    unfold shiftedDivisorSum
    rw [show Nat.divisors 5 = {1, 5} by decide,
      show Nat.divisors 1829 = {1, 31, 59, 1829} by decide +kernel]
    norm_num
  exact (by decide : (5 : ℕ) ≠ 1829)
    ((h 31 1 (by decide) (by decide)).1 (by norm_num) (by norm_num) (congrArg Int.fract eq))
