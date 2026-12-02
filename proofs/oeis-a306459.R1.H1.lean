import OMAReductions.R_oeis_a306459_R1

-- Step oeis-a306459.R1.H1: hypothesis H1 of reduction oeis-a306459.R1
-- Credit: @josusanmartin (merged proof: explicit witnesses checked by evaluation).
-- Here the witnesses are found by one bounded kernel search with x ≤ y ≤ z.

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a306459_R1.H1 := by
  intro n hn
  obtain ⟨w, -, z, -, y, -, x, -, h⟩ : ∃ w < 6, ∃ z < 10, ∃ y ≤ z, ∃ x ≤ y,
      w ^ 3 + (x + 2).choose 3 + (y + 2).choose 3 + (z + 2).choose 3 = n := by
    revert n; decide +kernel
  exact ⟨w, x, y, z, h⟩
