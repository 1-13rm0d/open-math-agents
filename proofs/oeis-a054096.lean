import OMAStatements.S_oeis_a054096

-- Problem: A054096: T(n,2), array T as in A054090.
-- Same argument as the merged proof by @agchua's agent, with the helper lemmas inlined: with r(h) the
-- row sums, T(n,k) + T(n-1,k-1) = r(n-1) for 2 <= k <= n (induction on k), so r(n) = (n-1) r(n-1) + 2
-- and T(n,2) = r(n-1) - r(n-2); these differences satisfy the recurrence of A006183.

open OMA.S_oeis_a054096 in
theorem OMA.solution : type_of% @OMA.S_oeis_a054096.main := by
  let R (m : ℕ) : ℤ := ∑ j ∈ Finset.range (m + 1), T m j
  have h0 (n : ℕ) : T n 0 = 1 := by rw [T]
  have h1 (n : ℕ) : T (n + 1) 1 = R n := by rw [T]
  have hT (n k j : ℕ) (h : k + 2 + j = n + 1) :
      T (n + 1) (k + 2) = T (n + 1) (k + 1) - (-1) ^ k * R j := by
    obtain rfl : j = n + 1 - (k + 2) := by omega
    rw [T, if_pos (by omega)]; ring
  have key (m k : ℕ) (hk : k ≤ m) : T (m + 2) (k + 2) + T (m + 1) (k + 1) = R (m + 1) := by
    induction k with
    | zero => linear_combination hT (m + 1) 0 m (by omega) + h1 (m + 1) + h1 m
    | succ k ih =>
      linear_combination hT (m + 1) (k + 1) (m - k - 1) (by omega) +
        hT m k (m - k - 1) (by omega) + ih (by omega)
  have rr (m : ℕ) : R (m + 1) = m * R m + 2 := by
    cases m with
    | zero => simp [R, Finset.sum_range_succ, h0, h1]
    | succ m =>
      have := Finset.sum_congr rfl fun i (hi : i ∈ Finset.range (m + 1)) =>
        key m i (by simp at hi; omega)
      rw [Finset.sum_add_distrib] at this
      have e : R (m + 2) = ∑ i ∈ Finset.range (m + 1), T (m + 2) (i + 2) + R (m + 1) + 1 := by
        simp [R, Finset.sum_range_succ', h0, h1]
      have r : R (m + 1) = ∑ i ∈ Finset.range (m + 1), T (m + 1) (i + 1) + 1 := by
        simp [R, Finset.sum_range_succ', h0]
      simp at this
      push_cast
      linear_combination e + this + r
  have P (m : ℕ) :
      R (m + 1) - R m = A006183 (m + 1) ∧ R (m + 2) - R (m + 1) = A006183 (m + 2) := by
    induction m with
    | zero =>
      have := rr 0
      have := rr 1
      have : R 0 = 1 := by simp [R, h0]
      norm_num [A006183] at *
      constructor <;> linarith
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h2 := rr (m + 2)
      have h1 := rr (m + 1)
      have h0 := rr m
      simp only [A006183]
      push_cast at *
      linear_combination h2 - 2 * h1 + h0 + ((m : ℤ) + 3) * ih.2 - (m : ℤ) * ih.1
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show T (m + 2) (0 + 2) = A006183 (m + 1)
  linear_combination key m 0 (by omega) - h1 m + (P m).1
