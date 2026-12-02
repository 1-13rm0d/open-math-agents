import OMAStatements.S_oeis_a347858
import Mathlib

namespace OMA.P_oeis_a347858

open Nat

-- Credit @xor2k: the floor-function argument via `36 * N / Q` and the factorization proof of the
-- divisibilities are those of the merged proof; here both floor inequalities share one lemma and
-- both divisibilities one lemma `dvd_gen`.
lemma floor (N Q : ℕ) : 6 * N / Q + 4 * N / Q + 9 * N / Q ≤ 18 * N / Q + N / Q ∧
    N / Q + 6 * N / Q + 4 * N / Q ≤ 2 * N / Q + 9 * N / Q := by
  have h (c d : ℕ) (e : c * d = 36) : c * N / Q = 36 * N / Q / d := by
    rw [Nat.div_div_eq_div_mul, ← e, show c * d * N = c * N * d by ring,
      Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at e))]
  have h1 := h 1 36 rfl
  rw [one_mul] at h1
  rw [h1, h 2 18 rfl, h 4 9 rfl, h 6 6 rfl, h 9 4 rfl, h 18 2 rfl]
  generalize 36 * N / Q = j
  have hr : j % 36 < 36 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 36 * (j / 36) + j % 36 := (Nat.div_add_mod j 36).symm
  generalize j % 36 = r at *
  generalize j / 36 = t at *
  subst hjd
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (k) / q + (6 * k + 3) / q + (4 * k + 2) / q ≤ (2 * k + 1) / q + (9 * k + 4) / q := by
  have h1 : (k) / q = (2 * k + 1) / (2 * q) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have h2 : (2 * k + 1) / q = 2 * (2 * k + 1) / (2 * q) := by
    rw [show 2 * (2 * k + 1) = 2 * (2 * k + 1) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h4 : (4 * k + 2) / q = 4 * (2 * k + 1) / (2 * q) := by
    rw [show 4 * (2 * k + 1) = 2 * (4 * k + 2) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h6 : (6 * k + 3) / q = 6 * (2 * k + 1) / (2 * q) := by
    rw [show 6 * (2 * k + 1) = 2 * (6 * k + 3) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h9 : (9 * k + 4) / q = 9 * (2 * k + 1) / (2 * q) := by
    rw [show 9 * (2 * k + 1) = 2 * (9 * k + 4) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  rw [h1, h2, h4, h6, h9]
  exact (floor (2 * k + 1) (2 * q)).2

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fmul (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma dvd_gen (a b c d e : ℕ) (hf : ∀ q, a / q + b / q + c / q ≤ d / q + e / q) :
    a ! * b ! * c ! ∣ d ! * e ! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p a (a + b + c + d + e + 1) hp (by omega),
      fact_val p b (a + b + c + d + e + 1) hp (by omega),
      fact_val p c (a + b + c + d + e + 1) hp (by omega),
      fact_val p d (a + b + c + d + e + 1) hp (by omega),
      fact_val p e (a + b + c + d + e + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hf (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347858.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_gen _ _ _ _ _ fun q => (floor m q).1
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a347858.a
  have e0 : (9 * ((2 * m : ℕ) : ℝ) + 1) = ((18 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (((2 * m : ℕ) : ℝ) / 2 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * ((2 * m : ℕ) : ℝ) + 1) = ((6 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (9 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((18 * m)! * (m)! : ℕ) : ℝ)) =
      ((((6 * m)! * (4 * m)! * (9 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347858.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_gen _ _ _ _ _ (floor_odd k)
  refine ⟨(2 ^ (16 * k + 8) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a347858.a
  have e0 : (9 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((18 * k + 9 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((k : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (3 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((6 * k + 3 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (9 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((9 * k + 4 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d1 : ((2 * (k) + 1 : ℕ)‼ : ℝ) =
      (((2 * k + 1)! : ℕ) : ℝ) / (2 ^ (k) * (((k)! : ℕ) : ℝ)) := by
    have h := odd_fact (k)
    have h2 : 2 * (k) + 1 = 2 * k + 1 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d9 : ((2 * (9 * k + 4) + 1 : ℕ)‼ : ℝ) =
      (((18 * k + 9)! : ℕ) : ℝ) / (2 ^ (9 * k + 4) * (((9 * k + 4)! : ℕ) : ℝ)) := by
    have h := odd_fact (9 * k + 4)
    have h2 : 2 * (9 * k + 4) + 1 = 18 * k + 9 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d1, d9]
  have hcr : (c : ℝ) = ((((2 * k + 1)! * (9 * k + 4)! : ℕ) : ℝ)) /
      ((((k)! * (6 * k + 3)! * (4 * k + 2)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a347858

theorem OMA.solution : type_of% @OMA.S_oeis_a347858.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a347858.a_even m
  · exact OMA.P_oeis_a347858.a_odd m
