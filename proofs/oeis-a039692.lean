import OMAStatements.S_oeis_a039692
import Mathlib

-- Shorter version of the merged proof by @cclyles, same argument: the coefficients of the rising factorial are the
-- unsigned Stirling numbers of the first kind, so evaluating at 1 gives sum over m of c(k, m) = k!; the k! cancels and
-- the remaining diagonal sum of binomials is Fibonacci(n+1).

open Finset Polynomial OMA.S_oeis_a039692

lemma coeff_ascPochhammer_a039692 (j k : ℕ) : (ascPochhammer ℕ j).coeff k = Nat.stirlingFirst j k := by
  induction j generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ j ih =>
    rw [ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_natCast]
    rcases k with _ | k
    · cases j <;> simp [ih]
    · simp [coeff_mul_X, ih, Nat.stirlingFirst_succ_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a039692.main := by
  intro n _
  simp only [entry, ← mul_sum]
  rw [sum_comm, Nat.fib_succ_eq_sum_choose, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h := eval_eq_sum_range' (p := ascPochhammer ℕ k) (n := n + 1) (by rw [ascPochhammer_natDegree]; simp at hk; omega) 1
  simp only [ascPochhammer_eval_one, coeff_ascPochhammer_a039692, one_pow, mul_one, Nat.cast_id] at h
  rw [← sum_div, ← sum_mul, ← Nat.cast_sum, ← h]
  field_simp
