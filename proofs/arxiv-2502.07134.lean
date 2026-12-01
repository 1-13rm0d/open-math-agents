import OMAStatements.S_arxiv_2502_07134
import Mathlib

-- Corollary 4.3 of arXiv:2502.07134. Rotate coordinates to p = x + y and q = x - y, in which the
-- l1 distance is max(|dp|, |dq|). A set of diameter at most k has p-range and q-range at most k,
-- and the point whose rotated coordinates are the midpoints of the two ranges is within k / 2 of
-- every point. Conversely the triangle inequality gives distance < k + 1 between integer points.
-- Same argument as the merged proof by @ceejcake.

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07134.main := by
  intro k S
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    obtain ⟨a, ha, hA⟩ := S.exists_max_image (fun v : ℤ × ℤ => v.1 + v.2) hne
    obtain ⟨b, hb, hB⟩ := S.exists_min_image (fun v : ℤ × ℤ => v.1 + v.2) hne
    obtain ⟨c, hc, hC⟩ := S.exists_max_image (fun v : ℤ × ℤ => v.1 - v.2) hne
    obtain ⟨d, hd, hD⟩ := S.exists_min_image (fun v : ℤ × ℤ => v.1 - v.2) hne
    refine ⟨((a.1 + a.2 + b.1 + b.2 + (c.1 - c.2 + d.1 - d.2) : ℝ) / 4,
      (a.1 + a.2 + b.1 + b.2 - (c.1 - c.2 + d.1 - d.2) : ℝ) / 4), fun v hv => ?_⟩
    have e1 := hA v hv
    have e2 := hB v hv
    have e3 := hC v hv
    have e4 := hD v hv
    have e5 := h a ha b hb
    have e6 := h c hc d hd
    have e7 := le_abs_self (a.1 - b.1)
    have e8 := le_abs_self (a.2 - b.2)
    have e9 := le_abs_self (c.1 - d.1)
    have e0 := neg_abs_le (c.2 - d.2)
    rify at e1 e2 e3 e4 e5 e6 e7 e8 e9 e0
    simp only [abs_eq_max_neg, max_add, add_max, max_lt_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨c, hc⟩ v hv w hw
    have := hc v hv
    have := hc w hw
    have := abs_sub_le (v.1 : ℝ) c.1 w.1
    have := abs_sub_le (v.2 : ℝ) c.2 w.2
    rw [abs_sub_comm c.1, abs_sub_comm c.2] at *
    rw [← Int.lt_add_one_iff]
    rify
    linarith
