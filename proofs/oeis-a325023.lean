import OMAStatements.S_oeis_a325023

/-!
# A fivefold perfect counterexample to A325023

The witness is the fivefold perfect number of Carmichael (1911), identifier 5.0944123 in the Multiply Perfect Numbers database of Achim Flammenkamp (https://wwwhomes.uni-bielefeld.de/achim/mpn.html), given by its prime factorization. Its divisor count is 3195666432; witness and divisor count are both 2 modulo 5, so five divides their difference and not the divisor count. Multiplicativity of `σ` over the coprime prime powers computes both divisor statistics, and the kernel checks the divisibilities.

Source: https://oeis.org/A325023
-/

-- Credit: @KoaOkano (witness and multiplicativity argument of the merged proof)

private abbrev s : Finset (ℕ × ℕ) := {(2, 42), (3, 13), (7, 5), (11, 2), (13, 1), (19, 2), (31, 1),
  (41, 1), (43, 1), (61, 1), (83, 1), (127, 1), (163, 1), (307, 1), (331, 1), (431, 1), (547, 2),
  (613, 1), (1093, 1), (9719, 1), (2099863, 1)}

open scoped ArithmeticFunction.sigma in
open ArithmeticFunction (isMultiplicative_sigma sigma_apply_prime_pow sigma_one_apply sigma_zero_apply) in
open OMA.S_oeis_a325023 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325023.main) := by
  intro h
  have hp : ∀ x ∈ s, x.1.Prime := by norm_num
  have hc : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (x.1 ^ x.2).Coprime (y.1 ^ y.2) := by decide +kernel
  have key k : σ k (∏ x ∈ s, x.1 ^ x.2) = ∏ x ∈ s, ∑ j ∈ .range (x.2 + 1), x.1 ^ (j * k) := by
    rw [isMultiplicative_sigma.map_prod (fun x => x.1 ^ x.2) s fun x hx y hy => hc x hx y hy]
    exact Finset.prod_congr rfl fun x hx => sigma_apply_prime_pow (hp x hx)
  obtain ⟨m, hm⟩ : ∃ m, m = ∏ x ∈ s, x.1 ^ x.2 := ⟨_, rfl⟩
  have : IsTerm m ∧ ¬ sigma m ∣ m * tau m := by
    unfold IsTerm
    rw [sigma, tau, ← sigma_one_apply, ← sigma_zero_apply, hm, key, key]
    decide +kernel
  exact this.2 ((Set.ext_iff.mp h _).mp this.1).2.2.1
