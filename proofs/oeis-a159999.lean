import OMAStatements.S_oeis_a159999
import Mathlib

-- Same argument as the merged proof: a repeated value before the stopping time would let the
-- trajectory reach 1 earlier (shift by stopping n - j), contradicting minimality; so the values up to
-- the stopping time are distinct, and value n occurs only at index 0, which accounts for the 1.

open OMA.S_oeis_a159999 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159999.main := by
  classical
  intro hC n hn
  have ht : ∀ i k, trajectory n (i + k) = trajectory (trajectory n i) k := fun i k => by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg collatzStep ih
  have hs : trajectory n (stopping n) = 1 ∧ ∀ m < stopping n, trajectory n m ≠ 1 := by
    unfold stopping
    rw [dif_pos (hC n hn)]
    exact ⟨Nat.find_spec (hC n hn), fun m => Nat.find_min (hC n hn)⟩
  have key : ∀ i j, i < j → j ≤ stopping n → trajectory n i ≠ trajectory n j := fun i j hij hj he =>
    hs.2 (i + (stopping n - j)) (by omega) (by rw [ht, he, ← ht, Nat.add_sub_cancel' hj, hs.1])
  refine ⟨key, ?_⟩
  rw [add_comm, ← Finset.card_insert_of_notMem (show 0 ∉ hits n (· < n) by simp [hits, trajectory])]
  congr 1
  ext i
  simp only [hits, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  rcases eq_or_ne i 0 with rfl | h
  · simp [trajectory]
  by_cases hi : i < stopping n + 1
  · have : n ≠ trajectory n i := key 0 i (by omega) (by omega)
    simp only [h, hi, false_or, true_and]
    omega
  · simp [h, hi]
