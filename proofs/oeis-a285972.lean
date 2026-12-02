import OMAStatements.S_oeis_a285972

/-!
# A285972: the {10->1}-transform of Thue-Morse is 0 followed by the {01->1}-transform

rep10 deletes each 0 that comes right after a 1 and rep01 deletes each 0 that comes right before a
1. For every word u over {0, 1}, rep10(u) is an initial segment of rep01(0 u), and u has at most
twice as many letters as rep10(u): by induction on u, following the cases 0 u', 1, 1 0 r and
1 1 r. The first 2n+2 letters of the Thue-Morse word are 0 u for such a word u, and
rep10(0 u) = 0 rep10(u). So letter n of rep10(0 u) is letter n - 1 of rep10(u), which is letter
n - 1 of rep01(0 u).
-/

namespace OMA.P285972

open OMA.S_oeis_a285972

-- @jeanibarz's argument from the merged proof; `key` now also carries the length bound
-- (formerly `len10`), proved along the same case split.
theorem key : ∀ u : List ℕ, (∀ x ∈ u, x ≤ 1) →
    (∃ s, rep01 (0 :: u) = rep10 u ++ s) ∧ u.length ≤ 2 * (rep10 u).length
  | [], _ => ⟨⟨[0], by simp [rep01, rep10]⟩, by simp [rep10]⟩
  | 0 :: u, h => by
    obtain ⟨⟨s, hs⟩, hl⟩ := key u (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨⟨s, by simp [rep01, rep10, hs]⟩, by simp [rep10]; omega⟩
  | [1], _ => ⟨⟨[], by simp [rep01, rep10]⟩, by simp [rep10]⟩
  | 1 :: 0 :: r, h => by
    obtain ⟨⟨s, hs⟩, hl⟩ := key r (fun x hx => h x (by simp [hx]))
    exact ⟨⟨s, by simp [rep01, rep10, hs]⟩, by simp [rep10]; omega⟩
  | 1 :: 1 :: r, h => by
    obtain ⟨⟨s, hs⟩, hl⟩ := key (1 :: r) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [rep01, rep10] at hs hl ⊢
    exact ⟨⟨s, hs⟩, by omega⟩
  | 1 :: (c + 2) :: _, h | (c + 2) :: _, h => by simp at h

lemma tmWord_succ (L : ℕ) : tmWord (L + 1) = 0 :: (List.range L).map (fun i => tm (i + 1)) := by
  unfold tmWord
  rw [List.range_succ_eq_map]
  simp [tm, Function.comp_def]

theorem sol : type_of% @OMA.S_oeis_a285972.main := by
  intro n hn
  unfold a A285960
  have hL : 2 * (n - 1) + 4 = 2 * n + 1 + 1 := by omega
  rw [hL, tmWord_succ]
  set u := (List.range (2 * n + 1)).map (fun i => tm (i + 1)) with hu
  obtain ⟨⟨s, hs⟩, hlen⟩ := key u (by simp [hu, tm]; intros; omega)
  have e : rep10 (0 :: u) = 0 :: rep10 u := by simp [rep10]
  rw [e, hs]
  have hul : u.length = 2 * n + 1 := by simp [hu]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [List.getD_eq_getElem?_getD]
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  rw [h1, h2, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]

end OMA.P285972

theorem OMA.solution : type_of% @OMA.S_oeis_a285972.main := OMA.P285972.sol
