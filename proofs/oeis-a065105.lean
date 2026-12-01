import OMAStatements.S_oeis_a065105

-- Problem: A065105: Numbers not expressible as a product of Fibonacci numbers.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! (Argument of @ivillar.) 62 and 66 are not products of Fibonacci numbers (31 resp. 11 divides
them but no Fibonacci divisor of them), while 63 = 3 * 21, 64 = 8 * 8 and 65 = 5 * 13 are. So 62
and 66 are consecutive terms, a(c + 1) = 62 and a(c + 2) = 66 where c is the number of terms below
62, and c >= 7 since 7, 11, 14, 17, 19, 22, 23 are terms. The second bound fails at n = c + 1. -/

open OMA.S_oeis_a065105 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065105.main) := by
  classical
  rintro ⟨_, h2⟩
  set p : ℕ → Prop := fun m => 0 < m ∧ ¬ IsFibProduct m
  -- the prime m / gcd m 6 divides m but no Fibonacci divisor of m
  have T : ∀ m ∈ [62, 66, 7, 11, 14, 17, 19, 22, 23], p m := by
    intro m hm
    obtain ⟨hq, hqm, h0, h1, h⟩ : (m / m.gcd 6).Prime ∧ m / m.gcd 6 ∣ m ∧ 0 < m ∧ m < 144 ∧
        ∀ k < 12, Nat.fib k ∣ m → ¬ m / m.gcd 6 ∣ Nat.fib k := by
      revert m; decide
    refine ⟨h0, ?_⟩
    rintro ⟨l, hl, rfl⟩
    obtain ⟨f, hf, hqf⟩ := (Prime.dvd_prod_iff hq.prime).1 hqm
    obtain ⟨k, rfl⟩ := hl f hf
    have hk := List.dvd_prod hf
    refine h k (by_contra fun h12 => ?_) hk hqf
    have := Nat.le_of_dvd h0 hk
    have := Nat.fib_mono (show 12 ≤ k by omega)
    have : Nat.fib 12 = 144 := by decide
    omega
  have h66 : Nat.count p 66 = Nat.count p 62 + 1 := by
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ]
    simp [T 62 (by simp), p, show IsFibProduct 63 from ⟨[Nat.fib 4, Nat.fib 8], by simp, by decide⟩,
      show IsFibProduct 64 from ⟨[Nat.fib 6, Nat.fib 6], by simp, by decide⟩,
      show IsFibProduct 65 from ⟨[Nat.fib 5, Nat.fib 7], by simp, by decide⟩]
  have := h2 (Nat.count p 62 + 1) ?_
  · simp only [a, Nat.add_sub_cancel] at this
    rw [← h66, Nat.nth_count (T 66 (by simp)), Nat.nth_count (T 62 (by simp))] at this
    omega
  rw [Nat.count_eq_card_filter_range]
  refine Nat.succ_le_succ <| le_trans ?_ (Finset.card_le_card (s := {7, 11, 14, 17, 19, 22, 23}) fun x hx => ?_)
  · decide
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by norm_num), T _ (by simp)⟩
