import OMAStatements.S_mo_154600

-- Same automaton and parity argument as the merged proof by @joaonevess; the case splits are shortened.
namespace ZetaAux
open OMA.S_mo_154600

def nxt : Fin 3 → Bool → Fin 3
  | 2, _ => 2
  | 0, true => 2
  | 0, false => 1
  | 1, _ => 0

def aut : BuchiAutomaton Bool 3 where
  init := {0}
  trans q a := {nxt q a}
  acc := {2}

def wd (m : ℕ) : ℕ → Bool := fun n => decide (n = m)

def tgt (m n : ℕ) : Fin 3 := if m % 2 = 0 ∧ m < n then 2 else if n % 2 = 0 then 0 else 1

lemma step (m n : ℕ) : nxt (tgt m n) (wd m n) = tgt m (n + 1) := by
  unfold tgt wd
  by_cases n = m <;> split_ifs <;> simp_all [nxt] <;> omega

lemma run_unique (m : ℕ) (ρ : ℕ → Fin 3) (h : IsRun aut (wd m) ρ) : ∀ n, ρ n = tgt m n := by
  intro n
  induction n with
  | zero => simpa [aut, tgt] using h.1
  | succ n ih => simpa [aut, ih, step] using h.2 n

lemma accepts_iff (m : ℕ) : Accepts aut (wd m) ↔ m % 2 = 0 := by
  refine ⟨fun ⟨ρ, hρ, hacc⟩ => ?_, fun hm => ⟨tgt m, ⟨by simp [aut, tgt], by simp [aut, step]⟩,
      fun N => ⟨N + m + 1, by omega, by simp [aut, tgt, hm]⟩⟩⟩
  obtain ⟨n, -, hn⟩ := hacc 0
  simp only [run_unique m ρ hρ n, aut, tgt, Set.mem_singleton_iff] at hn
  split_ifs at hn <;> simp_all

end ZetaAux

open ZetaAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154600.main) := by
  intro h
  obtain ⟨k, hk⟩ := h Bool 3
  refine absurd (hk (wd k) (wd (k + 1)) (fun he => by simpa [wd] using congrFun he k)
    ⟨fun j hj => by simp [wd]; omega, ?_⟩ 3 aut ?_) (by omega)
  · ext w
    constructor <;> intro hw N <;> obtain ⟨p, hp, hpw⟩ := hw (N + k + 2) <;>
      exact ⟨p, by omega, fun j => by rw [← hpw j]; simp [wd]; omega⟩
  · unfold OMA.S_mo_154600.Separates
    rw [accepts_iff, accepts_iff]
    omega
