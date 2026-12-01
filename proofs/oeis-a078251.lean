import OMAStatements.S_oeis_a078251
import Mathlib

open Finset OMA.S_oeis_a078251 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078251.main := by
  intro n hn
  have hp := Nat.prime_nth_prime (n - 1)
  have h7 : 7 ≤ Nat.nth Nat.Prime (n - 1) := Nat.nth_prime_three_eq_seven ▸
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 3 ≤ n - 1)
  unfold a repConcat
  dsimp only
  generalize Nat.nth Nat.Prime (n - 1) = p at *
  have := Fact.mk hp
  have hx : ((10 ^ (Nat.digits 10 n).length : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have h := hp.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | norm_num at hp
  have hex : ∃ k, 0 < k ∧ p ∣ n * ∑ j ∈ range k, (10 ^ (Nat.digits 10 n).length) ^ j := by
    by_cases h1 : ((10 ^ (Nat.digits 10 n).length : ℕ) : ZMod p) = 1
    · exact ⟨p, hp.pos, ((ZMod.natCast_eq_zero_iff _ _).1 (by push_cast at h1 ⊢; simp [h1])).mul_left n⟩
    refine ⟨p - 1, by omega, ((ZMod.natCast_eq_zero_iff _ _).1 ?_).mul_left n⟩
    have := geom_sum_mul ((10 ^ (Nat.digits 10 n).length : ℕ) : ZMod p) (p - 1)
    rw [ZMod.pow_card_sub_one_eq_one hx, sub_self] at this
    push_cast at this h1 ⊢
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  rw [dif_pos hex]
  exact Nat.mul_ne_zero (by omega) (sum_pos (fun _ _ => by positivity) (nonempty_range_iff.2 (Nat.sInf_mem hex).1.ne')).ne'
