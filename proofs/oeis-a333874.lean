import OMAStatements.S_oeis_a333874

open OMA.S_oeis_a333874

private theorem f_of_factors (n : ℕ) (l : List ℕ) (hp : l.prod = n) (hs : ∀ p ∈ l, p.Prime) :
    f n = ∏ p ∈ l.toFinset, (p - 1) := by
  have h : n.primeFactors = l.toFinset :=
    (List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hp hs)).symm
  rw [f, h]

-- Uses the counterexample from the incumbent desk proof by mjkang-estrella.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333874.main) := by
  intro h
  have hs : f 232158949 = f 232158950 ∧ ¬ 12 ∣ f 232158949 := by
    rw [f_of_factors 232158949 [11, 11, 29, 66161] (by norm_num) (by simp; norm_num),
      f_of_factors 232158950 [2, 5, 5, 401, 11579] (by norm_num) (by simp; norm_num)]
    decide +kernel
  exact hs.2 (h 232158949 (by norm_num) hs.1)
