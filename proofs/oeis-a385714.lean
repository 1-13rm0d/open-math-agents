import OMAStatements.S_oeis_a385714
import Mathlib

open OMA.S_oeis_a385714 in
theorem OMA.solution : type_of% @OMA.S_oeis_a385714.main := by
  -- @xor2k's argument: scaled witnesses (9, 58, 255) * 2^m and (1658, 3202, 3843) * 3^m;
  -- 1 ∉ R n as three positive cubes exceed 1; 2 ∉ R n for n ≡ 2 (mod 3) by cubes modulo 9.
  have one : ∀ n, 1 ∉ R n := fun n ⟨_, x, y, z, hx, hxy, _, h⟩ => by
    have := Nat.one_le_pow 3 x hx
    have := Nat.one_le_pow 3 y (by omega)
    rw [one_pow] at h
    omega
  refine ⟨fun n hn h3 => ?_, fun n hn h3 => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 24 := ⟨(n - 24) / 3, by omega⟩
    have : 0 < 2 ^ m := by positivity
    exact IsLeast.csInf_eq ⟨⟨by norm_num, 9 * 2 ^ m, 58 * 2 ^ m, 255 * 2 ^ m, by omega, by omega,
      by omega, by rw [pow_add, pow_mul']; ring⟩, fun k hk => Nat.lt_of_le_of_ne hk.1 fun e =>
      one _ (e ▸ hk)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 23 := ⟨(n - 23) / 3, by omega⟩
    have : 0 < 3 ^ m := by positivity
    refine IsLeast.csInf_eq ⟨⟨by norm_num, 1658 * 3 ^ m, 3202 * 3 ^ m, 3843 * 3 ^ m, by omega,
      by omega, by omega, by rw [pow_add, pow_mul']; ring⟩, fun k hk => ?_⟩
    have := hk.1
    have : k ≠ 1 := fun e => one _ (e ▸ hk)
    suffices k ≠ 2 by omega
    rintro rfl
    obtain ⟨-, x, y, z, -, -, -, h⟩ := hk
    have h2 := congrArg (Nat.cast : ℕ → ZMod 9) h
    push_cast [pow_add, pow_mul, show (2 : ZMod 9) ^ 3 = -1 by decide,
      show (8 : ZMod 9) = -1 by decide] at h2
    have key : ∀ a b c : ZMod 9, a ^ 3 + b ^ 3 + c ^ 3 ≠ 4 ∧ a ^ 3 + b ^ 3 + c ^ 3 ≠ -4 := by
      decide
    obtain e | e := neg_one_pow_eq_or (ZMod 9) m
    exacts [(key _ _ _).2 (h2.trans (by rw [e]; decide)),
      (key _ _ _).1 (h2.trans (by rw [e]; decide))]
