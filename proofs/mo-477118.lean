import OMAStatements.S_mo_477118

namespace OMA.P_mo_477118

open OMA.S_mo_477118

/-- The twisting cocycle: nonzero only at (2, -1). -/
def c (a b : ℤ) : ZMod 2 := if a = 2 ∧ b = -1 then 1 else 0

structure W where
  a : ℤ
  s : ZMod 2

lemma wext {x y : W} : x = y ↔ x.a = y.a ∧ x.s = y.s := by
  cases x; cases y; simp

instance : Mul W := ⟨fun x y => ⟨x.a + y.a, x.s + y.s + c x.a y.a⟩⟩
instance : One W := ⟨⟨0, 0⟩⟩

@[simp] lemma mul_a (x y : W) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_s (x y : W) : (x * y).s = x.s + y.s + c x.a y.a := rfl
@[simp] lemma one_a : (1 : W).a = 0 := rfl
@[simp] lemma one_s : (1 : W).s = 0 := rfl

lemma isLoop : IsLoop W := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ⟨⟨y.a - x.a, y.s - x.s - c x.a (y.a - x.a)⟩, ?_, ?_⟩,
    fun x y => ⟨⟨y.a - x.a, y.s - x.s - c (y.a - x.a) x.a⟩, ?_, ?_⟩⟩
  all_goals try rintro z rfl
  all_goals refine wext.2 ⟨?_, ?_⟩ <;> simp [c] <;> ring

lemma c_neg (a b : ℤ) (h : a + b = 0) : c a b = 0 := by
  simp [c]; omega

lemma inv : HasTwoSidedInverses W := fun x =>
  ⟨⟨-x.a, -x.s⟩, by constructor <;> simp [wext, c_neg, CharTwo.add_self_eq_zero], fun _ h =>
    (isLoop.2.2.1 x 1).unique h.1 (by simp [wext, c_neg, CharTwo.add_self_eq_zero])⟩

lemma magma : MagmaPowAssoc W := fun x =>
  ⟨fun n => ⟨n * x.a, n * x.s⟩, by simp [wext], fun m n hm hn => by
    have : c (m * x.a) (n * x.a) = 0 := by
      simp [c]; intro h1 h2; nlinarith
    refine wext.2 ⟨?_, ?_⟩ <;> simp [this] <;> ring⟩

lemma not_loop : ¬ LoopPowAssoc W := fun h => by
  obtain ⟨p, h1, hp⟩ := h ⟨1, 0⟩
  have e : p 2 = ⟨2, 0⟩ := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, ← hp, h1]; simp [wext, c]
  have e2 := hp 2 (-1)
  have e3 := hp (-1) 2
  norm_num [e, h1, wext, c] at e2 e3
  have : (p (-1)).a = -1 := by omega
  clear hp
  simp_all

end OMA.P_mo_477118

open OMA.P_mo_477118 in
theorem OMA.solution : type_of% @OMA.S_mo_477118.main := fun h => not_loop (h W isLoop inv magma)
