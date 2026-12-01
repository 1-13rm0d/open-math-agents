import OMAStatements.S_oeis_a016627
import Mathlib

-- Twin port of the merged oeis-a002391 proof by @SSmurf (A191907 row 3 → row 4).
open OMA.S_oeis_a016627 Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a016627.main := by
  have hid : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (T 4 k : ℝ) / k =
      (harmonic N : ℝ) - (harmonic (N / 4) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
      by_cases h : 4 ∣ N + 1
      · have h4 : (N + 1) / 4 = N / 4 + 1 := by omega
        rw [h4, harmonic_succ]
        have hc : ((N : ℝ) + 1) = 4 * (((N / 4 : ℕ) : ℝ) + 1) := by
          have : N + 1 = 4 * (N / 4 + 1) := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) + 1 := by positivity
        simp only [T, h, if_true]
        push_cast
        rw [hc]
        field_simp
        ring
      · have h4 : (N + 1) / 4 = N / 4 := by omega
        rw [h4]
        simp only [T, h, if_false]
        push_cast
        ring
  have hdiv : Tendsto (fun N : ℕ => N / 4) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => ⟨4 * b, fun n hn => by omega⟩)
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 := h1.comp hdiv
  have hratio : Tendsto (fun N : ℕ => (N : ℝ) / ((N / 4 : ℕ) : ℝ)) atTop (nhds 4) := by
    have hsm : Tendsto (fun N : ℕ => (3 : ℝ) / ((N / 4 : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 3).comp hdiv
    have hsq : Tendsto (fun N : ℕ => ((N % 4 : ℕ) : ℝ) / ((N / 4 : ℕ) : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) hsm
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : N % 4 ≤ 3 := by omega
      exact_mod_cast this
    have h4 := hsq.const_add 4
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    have hpos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 4)
    have hN' : (N : ℝ) = 4 * ((N / 4 : ℕ) : ℝ) + ((N % 4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N 4).symm
    field_simp
    linarith
  have hlog : Tendsto (fun N : ℕ => Real.log N - Real.log ((N / 4 : ℕ) : ℝ)) atTop
      (nhds (Real.log 4)) := by
    have h4 := (Real.continuousAt_log (by norm_num : (4 : ℝ) ≠ 0)).tendsto.comp hratio
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    have hpos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 4)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp]
    rw [Real.log_div hNpos.ne' hpos.ne']
  have h5 := (h1.sub h2).add hlog
  rw [sub_self, zero_add] at h5
  refine h5.congr (fun N => ?_)
  rw [hid]
  simp only [Function.comp]
  ring
