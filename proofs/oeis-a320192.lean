import OMAStatements.S_oeis_a320192
import Mathlib

open Filter Topology OMA.S_oeis_a320192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a320192.main := by
  intro n hn m hm hmn
  obtain ⟨n, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have e (k : ℕ) : (S (k + 1) : ℝ) = S k + (1 / ((k : ℝ) + 1)) ^ 2 := by simp [S, Finset.sum_range_succ]
  have M : Monotone fun k => (S k : ℝ) := monotone_nat_of_le_succ fun k => by rw [e]; nlinarith
  have t : Tendsto (fun k => (S k : ℝ)) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    convert (tendsto_add_atTop_iff_nat 1).2 hasSum_zeta_two.tendsto_sum_nat with k
    simp [S, Finset.sum_range_succ']
  have q (x : ℝ) (h : 0 < x) : 1 / x * (1 / (x + 1)) = 1 / x - 1 / (x + 1) := by field_simp; ring
  have v (k : ℕ) := (tendsto_add_atTop_iff_nat (k + 1)).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have U (k : ℕ) : Real.pi ^ 2 / 6 ≤ S (k + 1) + 1 / ((k : ℝ) + 1) := by
    have := Antitone.le_of_tendsto (f := fun j => (S (j + (k + 1)) : ℝ) + 1 / ((j + (k + 1) : ℕ) : ℝ))
      (antitone_nat_of_succ_le fun j => ?_) (by simpa using ((tendsto_add_atTop_iff_nat (k + 1)).2 t).add (v k)) 0
    · simpa using this
    · have := q (j + (k + 1)) (by positivity)
      simp only [add_right_comm j 1, e]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity : (0:ℝ) < j + (k + 1)) (le_add_of_nonneg_right zero_le_one)) (by positivity : (0:ℝ) ≤ 1 / (j + (k + 1) + 1))]
  have L (k : ℕ) : S (k + 1) + 1 / ((k : ℝ) + 1) - (1 / ((k : ℝ) + 1)) ^ 2 / 2 ≤ Real.pi ^ 2 / 6 := by
    have := Monotone.ge_of_tendsto (f := fun j => (S (j + (k + 1)) : ℝ) + 1 / ((j + (k + 1) : ℕ) : ℝ) - (1 / ((j + (k + 1) : ℕ) : ℝ)) ^ 2 / 2)
      (monotone_nat_of_le_succ fun j => ?_) (by simpa using (((tendsto_add_atTop_iff_nat (k + 1)).2 t).add (v k)).sub (((v k).pow 2).div_const 2)) 0
    · simpa using this
    · have := q (j + (k + 1)) (by positivity)
      simp only [add_right_comm j 1, e]
      push_cast
      nlinarith [sq_nonneg (1 / ((j : ℝ) + (k + 1)) - 1 / ((j : ℝ) + (k + 1) + 1))]
  have u := U n
  have l := L (n + 1)
  have a := q (n + 1) (by positivity)
  rw [e] at l
  push_cast at *
  have p : 0 < (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1)) ^ 2 := by rw [← a]; positivity
  rw [abs_of_nonneg (by linarith)]
  rcases lt_or_gt_of_ne hmn with h | h
  · have := M (by omega : m ≤ n)
    have := e n
    exact lt_abs.2 (Or.inr (by nlinarith))
  · have := M (by omega : n + 2 ≤ m)
    have := e (n + 1)
    push_cast at *
    exact lt_abs.2 (Or.inl (by nlinarith))
