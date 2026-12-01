import OMAStatements.S_oeis_a295321

open OMA.S_oeis_a295321

-- Same argument as the merged proof by @iakovnv: closed forms of 3 a(n) on each residue class mod 4 from
-- the partial-sum lemmas, then linear arithmetic.

theorem A295321_evenCase (n N : ℕ) (hn : n = 2 * N) : ∀ k : ℕ, k ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 k, i * (n - i) * ((n - i + 1) % 2))
      + 2 * (k / 2) * (k / 2 + 1) * (2 * (k / 2) + 1) = 6 * N * (k / 2) * (k / 2 + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.even_or_odd' k with ⟨J, rfl | rfl⟩
    · have h1 : (2 * J) / 2 = J := by omega
      have h2 : (2 * J + 1) / 2 = J := by omega
      have h3 : (n - (2 * J + 1) + 1) % 2 = 0 := by omega
      rw [h1] at ih
      rw [h2, h3]
      simp only [mul_zero, add_zero]
      exact ih
    · obtain ⟨d, hd⟩ : ∃ d, N = J + 1 + d := ⟨N - J - 1, by omega⟩
      subst hd
      have h1 : (2 * J + 1) / 2 = J := by omega
      have h2 : (2 * J + 1 + 1) / 2 = J + 1 := by omega
      have h3 : (n - (2 * J + 1 + 1) + 1) % 2 = 1 := by omega
      have h4 : n - (2 * J + 1 + 1) = 2 * d := by omega
      rw [h1] at ih
      rw [h2, h3, h4]
      linarith

theorem A295321_oddCase (n N : ℕ) (hn : n = 2 * N + 1) : ∀ k : ℕ, k ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 k, i * (n - i) * ((n - i + 1) % 2))
      + 4 * ((k + 1) / 2) ^ 3
      = 6 * N * ((k + 1) / 2) ^ 2 + 3 * ((k + 1) / 2) ^ 2 + (k + 1) / 2 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.even_or_odd' k with ⟨J, rfl | rfl⟩
    · obtain ⟨d, hd⟩ : ∃ d, N = J + d := ⟨N - J, by omega⟩
      subst hd
      have h1 : (2 * J + 1) / 2 = J := by omega
      have h2 : (2 * J + 1 + 1) / 2 = J + 1 := by omega
      have h3 : (n - (2 * J + 1) + 1) % 2 = 1 := by omega
      have h4 : n - (2 * J + 1) = 2 * d := by omega
      rw [h1] at ih
      rw [h2, h3, h4]
      linarith
    · have h1 : (2 * J + 1 + 1) / 2 = J + 1 := by omega
      have h2 : (2 * J + 1 + 1 + 1) / 2 = J + 1 := by omega
      have h3 : (n - (2 * J + 1 + 1) + 1) % 2 = 0 := by omega
      rw [h1] at ih
      rw [h2, h3]
      simp only [mul_zero, add_zero]
      exact ih

theorem A295321_C (m : ℕ) :
    3 * a (4 * m + 1) + 4 * m ^ 3 = 6 * (2 * m) * m ^ 2 + 3 * m ^ 2 + m ∧
    3 * a (4 * m + 2) + 2 * m * (m + 1) * (2 * m + 1) = 6 * (2 * m + 1) * m * (m + 1) ∧
    3 * a (4 * m + 3) + 4 * (m + 1) ^ 3 = 6 * (2 * m + 1) * (m + 1) ^ 2 + 3 * (m + 1) ^ 2 + (m + 1) ∧
    3 * a (4 * m + 4) + 2 * m * (m + 1) * (2 * m + 1) = 6 * (2 * m + 2) * m * (m + 1) := by
  have h1 := A295321_oddCase (4 * m + 1) (2 * m) (by ring) (2 * m) (by omega)
  have h2 := A295321_evenCase (4 * m + 2) (2 * m + 1) (by ring) (2 * m) (by omega)
  have h3 := A295321_oddCase (4 * m + 3) (2 * m + 1) (by ring) (2 * m + 1) (by omega)
  have h4 := A295321_evenCase (4 * m + 4) (2 * m + 2) (by ring) (2 * m + 1) (by omega)
  simp only [a, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show 2 * m / 2 = m by omega, show (4 * m + 1 - 1) / 2 = 2 * m by omega, show (4 * m + 2 - 1) / 2 = 2 * m by omega,
    show (4 * m + 3 - 1) / 2 = 2 * m + 1 by omega, show (4 * m + 4 - 1) / 2 = 2 * m + 1 by omega] at *
  exact ⟨h1, h2, h3, h4⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a295321.main := by
  intro n hn
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 4 ∧ n = 4 * q + s + 14 :=
    ⟨(n - 14) / 4, (n - 14) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have := A295321_C q
  have := A295321_C (q + 1)
  have := A295321_C (q + 2)
  have := A295321_C (q + 3)
  have := A295321_C (q + 4)
  interval_cases s <;> simp only [mul_add, add_assoc, Nat.reduceAdd, Nat.reduceSubDiff, add_zero, mul_one] at * <;>
    linarith
