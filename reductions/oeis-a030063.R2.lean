import OMAStatements.S_oeis_a030063
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt

-- Reduction oeis-a030063.R2 of A030063
-- Credit: @1-13rm0d
-- Route: Dujella–Slijepčević, Non-existence of non-Eulerian irregular
-- Diophantine quadruples, https://hexagonmath.org/2611.00666v1.
-- The preprint gives the bound and nine residual families. Its finite
-- exclusion is still in progress, so H2 is a separate hypothesis.

namespace OMA.R_oeis_a030063_R2

open OMA.S_oeis_a030063

/-- Analytic cutoff for the third member of a non-Eulerian irregular quadruple. -/
def H1 : Prop :=
  ∀ a b c d : ℕ,
    0 < a → a < b → b < c → c < d →
    IsSquare (a * b + 1) → IsSquare (a * c + 1) → IsSquare (a * d + 1) →
    IsSquare (b * c + 1) → IsSquare (b * d + 1) → IsSquare (c * d + 1) →
    c ≠ a + b + 2 * Nat.sqrt (a * b + 1) →
    d ≠ a + b + c + 2 * a * b * c +
      2 * Nat.sqrt (a * b + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b * c + 1) →
    c < 10 ^ 99

/-- Exclusion of irregular extensions for initial triples below the analytic cutoff. -/
def H2 : Prop :=
  ∀ a b c d : ℕ,
    c < 10 ^ 99 → 0 < a → a < b → b < c → c < d →
    IsSquare (a * b + 1) → IsSquare (a * c + 1) → IsSquare (a * d + 1) →
    IsSquare (b * c + 1) → IsSquare (b * d + 1) → IsSquare (c * d + 1) →
    c ≠ a + b + 2 * Nat.sqrt (a * b + 1) →
    d = a + b + c + 2 * a * b * c +
      2 * Nat.sqrt (a * b + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b * c + 1)

lemma select_pair (E R : ℕ → ℕ → ℕ)
    (hEsymm : ∀ x y, E x y = E y x) (hRsymm : ∀ x y, R x y = R y x)
    (hEinc : ∀ x, StrictMono (E x)) (hRinc : ∀ x, StrictMono (R x))
    {a b c d e : ℕ} (hab : a < b) (hbc : b < c) :
    (d ≠ E a b ∧ e ≠ R a b) ∨ (d ≠ E a c ∧ e ≠ R a c) ∨
      (d ≠ E b c ∧ e ≠ R b c) := by
  have he₁ := hEinc a hbc
  have he₂ : E a c < E b c := by
    rw [hEsymm a c, hEsymm b c]
    exact hEinc c hab
  have hr₁ := hRinc a hbc
  have hr₂ : R a c < R b c := by
    rw [hRsymm a c, hRsymm b c]
    exact hRinc c hab
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases hEuler₁ : d = E a b
  · have hReg₂ := h₂ (by omega)
    have hReg₃ := h₃ (by omega)
    omega
  · have hReg₁ := h₁ hEuler₁
    by_cases hEuler₂ : d = E a c
    · have hReg₃ := h₃ (by omega)
      omega
    · have hReg₂ := h₂ hEuler₂
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030063.main := by
  intro cutoff exclude ⟨s, hs⟩
  obtain ⟨hcard, hpos, hsq⟩ := hs
  let f := s.orderEmbOfFin hcard
  let c := f 3
  let d := f 4
  let E (a b : ℕ) := a + b + 2 * Nat.sqrt (a * b + 1)
  let R (a b : ℕ) := a + b + c + 2 * a * b * c +
    2 * Nat.sqrt (a * b + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b * c + 1)
  have hEsymm (a b : ℕ) : E a b = E b a := by
    simp [E, Nat.add_comm, Nat.mul_comm]
  have hRsymm (a b : ℕ) : R a b = R b a := by
    dsimp only [R]
    rw [Nat.mul_comm b a]
    ring
  have hEinc (a : ℕ) : StrictMono (E a) := by
    intro b b' hb
    have hroot : Nat.sqrt (a * b + 1) ≤ Nat.sqrt (a * b' + 1) :=
      Nat.sqrt_le_sqrt (by gcongr)
    dsimp only [E]
    omega
  have hRinc (a : ℕ) : StrictMono (R a) := by
    intro b b' hb
    have hroot₁ : Nat.sqrt (a * b + 1) ≤ Nat.sqrt (a * b' + 1) :=
      Nat.sqrt_le_sqrt (by gcongr)
    have hroot₂ : Nat.sqrt (b * c + 1) ≤ Nat.sqrt (b' * c + 1) :=
      Nat.sqrt_le_sqrt (by gcongr)
    have hprod : 2 * a * b * c ≤ 2 * a * b' * c := by gcongr
    have hrest :
        2 * Nat.sqrt (a * b + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b * c + 1) ≤
        2 * Nat.sqrt (a * b' + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b' * c + 1) := by
      gcongr
    dsimp only [R]
    omega
  have hf (i : Fin 5) : f i ∈ s := s.orderEmbOfFin_mem hcard i
  have hlt (i j : Fin 5) (h : i < j) : f i < f j := f.strictMono h
  have h01 := hlt 0 1 (by decide)
  have h12 := hlt 1 2 (by decide)
  have h23 := hlt 2 3 (by decide)
  have hcd := hlt 3 4 (by decide)
  have sq (i j : Fin 5) (h : f i < f j) : IsSquare (f i * f j + 1) :=
    hsq (f i) (hf i) (f j) (hf j) h.ne
  have impossible (i j : Fin 5) (hij : f i < f j) (hj3 : f j < c)
      (hEuler : c ≠ E (f i) (f j)) (hReg : d ≠ R (f i) (f j)) : False := by
    have hi := hpos (f i) (hf i)
    have habsq := sq i j hij
    have hacsq := sq i 3 (hij.trans hj3)
    have hadsq := sq i 4 (hij.trans (hj3.trans hcd))
    have hbcsq := sq j 3 hj3
    have hbdsq := sq j 4 (hj3.trans hcd)
    have hcdsq := sq 3 4 hcd
    have hc := cutoff (f i) (f j) c d hi hij hj3 hcd habsq hacsq hadsq hbcsq hbdsq hcdsq hEuler hReg
    exact hReg (exclude (f i) (f j) c d hc hi hij hj3 hcd habsq hacsq hadsq hbcsq hbdsq hcdsq hEuler)
  rcases select_pair E R hEsymm hRsymm hEinc hRinc (d := c) (e := d) h01 h12 with
    ⟨he, hr⟩ | ⟨he, hr⟩ | ⟨he, hr⟩
  · exact impossible 0 1 h01 (h12.trans h23) he hr
  · exact impossible 0 2 (h01.trans h12) h23 he hr
  · exact impossible 1 2 h12 h23 he hr

end OMA.R_oeis_a030063_R2
