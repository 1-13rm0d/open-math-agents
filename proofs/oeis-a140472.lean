import OMAStatements.S_oeis_a140472

namespace OMA.P_a140472

open OMA.S_oeis_a140472

def g (n : ℕ) : ℕ := if n % 2 = 1 then n / 2 + 1 else if n = 0 then 0 else 2 * g (n / 2)

lemma g_odd (k : ℕ) : g (2 * k + 1) = k + 1 := by
  rw [g, if_pos (by omega)]; omega

lemma g_even (k : ℕ) (hk : 0 < k) : g (2 * k) = 2 * g k := by
  rw [g, if_neg (by omega), if_neg (by omega), Nat.mul_div_cancel_left k two_pos]

lemma F (n : ℕ) (hn : 0 < n) : 2 * g n = n + 2 ^ padicValNat 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [g_even k (by omega), padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
        pow_add, pow_one]
      have := ih k (by omega) (by omega)
      omega
    · rw [g_odd, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1), pow_zero]
      omega

lemma g_pos (n : ℕ) (hn : 0 < n) : 0 < g n := by
  have := F n hn
  have : 0 < 2 ^ padicValNat 2 n := by positivity
  omega

lemma g_rec (n : ℕ) (hn : 2 ≤ n) : g n = g (n - g (n - 1)) + g (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, g_odd, g_even k (by omega),
      show 2 * k - (k - 1 + 1) = k by omega, show 2 * k / 2 = k by omega]
    ring
  · have hk : 0 < k := by omega
    have := F k hk
    have := Nat.le_of_dvd hk (pow_padicValNat_dvd (p := 2) (n := k))
    rw [show 2 * k + 1 - 1 = 2 * k by omega, g_even k hk, show (2 * k + 1) / 2 = k by omega, g_odd,
      show 2 * k + 1 - 2 * g k = 2 * (k - g k) + 1 by omega, g_odd]
    omega

lemma eq_g (f : ℕ → ℕ) (hf : IsA140472 f) : ∀ n, f n = g n := by
  obtain ⟨h0, h1, hr⟩ := hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [h0, g]
      · rw [h1]; simp [g]
    · rw [hr n h, g_rec n h, ih (n - 1) (by omega)]
      have := g_pos (n - 1) (by omega)
      rw [ih (n - g (n - 1)) (by omega), ih (n / 2) (by omega)]

end OMA.P_a140472

open OMA.P_a140472 in
theorem OMA.solution : type_of% @OMA.S_oeis_a140472.main :=
  ⟨⟨g, by simp [g], by simp [g], g_rec⟩, fun f hf n hn => by rw [eq_g f hf n]; have := F n hn; omega⟩
