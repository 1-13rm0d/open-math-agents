import OMAStatements.S_arxiv_2512_25058
import Mathlib

open OMA.S_arxiv_2512_25058

-- Same reduction as the merged proof by @caa1982 (split d by parity and turn each ceiling/floor
-- comparison into a real inequality), done once for all d: the four real conditions are rewritten
-- as integer comparisons with ⌈e₀ / 2⌉, ⌈(e₁ - 1) / 2⌉, ⌊e₀ / 2⌋, ⌊(e₁ + 1) / 2⌋, which |e₀ - e₁| ≤ 1
-- keeps within one of each other, and omega closes both parity cases.
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_25058.main := by
  intro e₀ e₁ he d _
  rw [abs_le] at he
  have h1 : ⌈e₀ / 2⌉ - 1 ≤ ⌈(e₁ - 1) / 2⌉ := by
    rw [← Int.ceil_sub_one]; exact Int.ceil_mono (by linarith)
  have h2 : ⌈(e₁ - 1) / 2⌉ ≤ ⌈e₀ / 2⌉ := Int.ceil_mono (by linarith)
  have h3 : ⌊e₀ / 2⌋ ≤ ⌊(e₁ + 1) / 2⌋ := Int.floor_mono (by linarith)
  have h4 : ⌊(e₁ + 1) / 2⌋ ≤ ⌊e₀ / 2⌋ + 1 := by
    rw [← Int.floor_add_one]; exact Int.floor_mono (by linarith)
  have A (k : ℤ) : e₀ ≤ 2 * k ↔ ⌈e₀ / 2⌉ ≤ k := by rw [Int.ceil_le, div_le_iff₀' two_pos]
  have B (k : ℤ) : e₁ ≤ 2 * k + 1 ↔ ⌈(e₁ - 1) / 2⌉ ≤ k := by
    rw [Int.ceil_le, div_le_iff₀' two_pos, sub_le_iff_le_add]
  have C (k : ℤ) : e₀ < 2 * k ↔ ⌊e₀ / 2⌋ < k := by rw [Int.floor_lt, div_lt_iff₀' two_pos]
  have D (k : ℤ) : e₁ < 2 * k + 1 ↔ ⌊(e₁ + 1) / 2⌋ < k + 1 := by
    rw [Int.floor_lt]; push_cast; constructor <;> intro <;> linarith
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' d <;> simp [A, B, C, D, parity_simps] <;> omega
