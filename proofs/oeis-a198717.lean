import OMAStatements.S_oeis_a198717

-- Credit: @Genbox (merged proof: g-recursion gg, ext_eq induction, closed form by induction).

open OMA.S_oeis_a198717 Finset

def gg (L : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, t => ((t:ℤ)*t+t+1) * gg L n t + (if t+2 < L then 2*((t:ℤ)+1) * gg L n (t+1) else 0) +
      (if t+3 < L then gg L n (t+2) else 0)

theorem ext_eq (L n : ℕ) : ∀ t a b, a < t+2 → b < t+2 → a ≠ b → extensions L n t a b = gg L n t := by
  induction n with
  | zero => simp [extensions, gg]
  | succ n ih =>
    intro t a b ha hb hab
    simp (disch := (try simp only [mem_erase, mem_range] at *); omega) only [extensions, gg, ih, sum_const,
      card_erase_of_mem, card_range, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a198717.main := by
  have hs : ∀ m : ℕ, 120 * sequence (m+1) = 44 + 15*3^(m+1) + 20*7^m + 10*13^m + 31^m := by
    intro m
    have : ∀ n, 120 * gg 7 n 0 = 44 + 45 * 3^n + 20 * 7^n + 10 * 13^n + 31^n ∧
        24 * gg 7 n 1 = 9 * 3^n + 8 * 7^n + 6 * 13^n + 31^n ∧
        6 * gg 7 n 2 = 2 * 7^n + 3 * 13^n + 31^n ∧ 2 * gg 7 n 3 = 13^n + 31^n ∧
        gg 7 n 4 = 31^n ∧ gg 7 n 5 = 31^n := by
      intro n
      induction n with
      | zero => simp [gg]
      | succ n ih =>
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gg, pow_succ] <;> linarith
    show 120 * extensions 7 m 0 0 1 = _
    rw [ext_eq 7 m 0 0 1 (by omega) (by omega) (by omega), pow_succ]
    linarith [(this m).1]
  refine ⟨hs, fun n => ?_⟩
  have := hs 0; have := hs 1; have := hs 2; have := hs 3; have := hs 4
  have s : sequence 0 = (0 : ℤ) := rfl
  norm_num at *
  rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [delayed, numerator, s] <;> try linarith
  have := hs (n+5); have := hs (n+4); have := hs (n+3); have := hs (n+2); have := hs (n+1); have := hs n
  simp only [pow_succ, add_assoc, Nat.reduceAdd] at *
  linarith
