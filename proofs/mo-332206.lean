import OMAStatements.S_mo_332206
import Mathlib

open MeasureTheory

-- Argument of the merged proof (@Aryan-Poonacha): with u = f + g, w = f - g, every level set
-- {u = a} of the bad set {u ≠ 0, w ≠ 0, u + w ≠ 0} is null (three pairwise-related points give a
-- contradiction), and a generic x pins u y or w y to one of two levels for a.e. y.
-- This version folds the helpers into one `have` and lets `grind` do the case analysis.
theorem OMA.solution : type_of% @OMA.S_mo_332206.main := by
  intro f g _ _ _ h
  rw [Measure.volume_eq_prod] at h
  have L := Measure.ae_ae_of_ae_prod h
  have T (u w : ℝ → ℝ) (H : ∀ x y, f x + f y + g x + g y = 0 ∨ f x + f y + g x - g y = 0 ∨
      f x + f y - g x + g y = 0 ∨ f x + f y - g x - g y = 0 →
      u x + u y = 0 ∨ u x + w y = 0 ∨ w x + u y = 0 ∨ w x + w y = 0) (a : ℝ) :
      ∀ᵐ y ∂(volume : Measure ℝ), y ∉ {y | (u y ≠ 0 ∧ w y ≠ 0 ∧ u y + w y ≠ 0) ∧ u y = a} := by
    refine measure_eq_zero_iff_ae_notMem.1 (by_contra fun hZ => ?_)
    have E {P : ℝ → Prop} (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
        ∃ x, ((u x ≠ 0 ∧ w x ≠ 0 ∧ u x + w x ≠ 0) ∧ u x = a) ∧ P x := by
      by_contra hc
      push Not at hc
      exact hZ (measure_mono_null hc (ae_iff.1 hP))
    have hA := L.mono fun x hx => hx.mono (H x)
    obtain ⟨p, hp, hp'⟩ := E hA
    obtain ⟨q, hq, hpq, hq'⟩ := E (hp'.and hA)
    obtain ⟨r, hr, hpr, hqr⟩ := E (hp'.and hq')
    grind
  have hA := T (fun x => f x + g x) (fun x => f x - g x) fun x y => by grind
  have hB := T (fun x => f x - g x) (fun x => f x + g x) fun x y => by grind
  obtain ⟨x, hx⟩ := L.exists
  filter_upwards [hx, hA (-(f x + g x)), hA (-(f x - g x)), hB (-(f x + g x)), hB (-(f x - g x))] with y hy
  grind
