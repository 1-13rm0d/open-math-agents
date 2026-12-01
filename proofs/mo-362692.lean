import OMAStatements.S_mo_362692
import Mathlib

-- Same argument as the merged proof: f a = min over m in M of g m + |a \ m|, with the chain
-- bound g B <= g A + |B \ A| for A <= B in M proved by strong induction on |B \ A|.
open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_362692.main := by
  intro E _ _ M g h0 _ hlat hsub hmono hcov
  have C : ∀ n, ∀ A ∈ M, ∀ B ∈ M, A ⊆ B → #(B \ A) = n → g B ≤ g A + n := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro A hA B hB hAB rfl
    rcases hAB.eq_or_ssubset with rfl | hss
    · simp
    have := card_sdiff_add_card_eq_card hAB
    have := card_lt_card hss
    by_cases hc : ∃ c ∈ M, A ⊂ c ∧ c ⊂ B
    · obtain ⟨c, hc, h1, h2⟩ := hc
      have := card_sdiff_add_card_eq_card h1.1
      have := card_sdiff_add_card_eq_card h2.1
      have := card_lt_card h1
      have := card_lt_card h2
      have := ih _ (by omega) c hc B hB h2.1 rfl
      have := ih _ (by omega) A hA c hc h1.1 rfl
      omega
    · rcases hcov A hA B hB hss hc with h | h <;> omega
  let V (a : Finset E) : Set ℕ := {n | ∃ m ∈ M, n = g m + #(a \ m)}
  have I (a : Finset E) : ∃ m ∈ M, sInf (V a) = g m + #(a \ m) :=
    Nat.sInf_mem (s := V a) ⟨_, ∅, h0, rfl⟩
  have L (a m : Finset E) (hm : m ∈ M) : sInf (V a) ≤ g m + #(a \ m) := Nat.sInf_le ⟨m, hm, rfl⟩
  have Mo (a b : Finset E) (h : a ⊆ b) : sInf (V a) ≤ sInf (V b) := by
    obtain ⟨m, hm, e⟩ := I b
    have := card_le_card (sdiff_subset_sdiff h (subset_refl m))
    have := L a m hm; omega
  refine ⟨fun a => sInf (V a), fun a ha => ?_, fun a b => ?_, Mo, fun a b hab hno => ?_⟩
    <;> dsimp only
  · obtain ⟨m, hm, e⟩ := I a
    have := hmono a ha _ (hlat a ha m hm).2 subset_union_left
    have := C _ m hm _ (hlat a ha m hm).2 subset_union_right rfl
    rw [union_sdiff_right] at this
    exact le_antisymm (by simpa using L a a ha) (by omega)
  · obtain ⟨m1, h1, e1⟩ := I a
    obtain ⟨m2, h2, e2⟩ := I b
    have := L (a ∩ b) _ (hlat _ h1 _ h2).1
    have := L (a ∪ b) _ (hlat _ h1 _ h2).2
    have := hsub _ h1 _ h2
    have := card_union_add_card_inter ((a ∩ b) \ (m1 ∩ m2)) ((a ∪ b) \ (m1 ∪ m2))
    have := card_union_add_card_inter (a \ m1) (b \ m2)
    have := card_le_card (s := (a ∩ b) \ (m1 ∩ m2) ∪ (a ∪ b) \ (m1 ∪ m2)) (t := a \ m1 ∪ b \ m2)
      fun x => by simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have := card_le_card (s := (a ∩ b) \ (m1 ∩ m2) ∩ ((a ∪ b) \ (m1 ∪ m2))) (t := a \ m1 ∩ (b \ m2))
      fun x => by simp only [mem_union, mem_sdiff, mem_inter]; tauto
    omega
  · obtain ⟨m, hm, e⟩ := I a
    have := L b m hm
    have := (covBy_iff_card_sdiff_eq_one.1 ⟨hab, fun c h1 h2 => hno ⟨c, h1, h2⟩⟩).2
    have := card_le_card (show b \ m ⊆ a \ m ∪ b \ a from fun x => by
      simp only [mem_union, mem_sdiff]; tauto)
    have := card_union_le (a \ m) (b \ a)
    have := Mo a b hab.1
    omega
