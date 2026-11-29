import OMAStatements.S_oeis_a047239

-- Every a(i) is 1 or 2 mod 6, so a sum of three is 3, 4, 5 or 0 mod 6; for odd n the four
-- integers strictly between a(n-1) and a(n) are a(1)+a(1)+a(n-2), a(1)+a(1)+a(n-1),
-- a(1)+a(2)+a(n-1) and a(2)+a(2)+a(n-1); for even n nothing lies strictly between.

open OMA.S_oeis_a047239 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047239.main := by
  intro n hn
  refine ⟨⟨?_, ?_, fun i j k hi hij hjk hkn => ?_⟩, fun m ⟨_, hlo, hno⟩ => ?_⟩
  pick_goal 4
  · by_contra! hlt
    rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · unfold a at hlo hlt; split_ifs at hlo hlt <;> omega
    have h1 := hno 1 1 (2 * t - 1) le_rfl le_rfl (by omega) (by omega)
    have h2 := hno 1 1 (2 * t) le_rfl le_rfl (by omega) (by omega)
    have h3 := hno 1 2 (2 * t) le_rfl (by omega) (by omega) (by omega)
    have h4 := hno 2 2 (2 * t) (by omega) le_rfl (by omega) (by omega)
    unfold a at hlo hlt h1 h2 h3 h4; split_ifs at hlo hlt h1 h2 h3 h4 <;> omega
  all_goals unfold a; split_ifs <;> omega
