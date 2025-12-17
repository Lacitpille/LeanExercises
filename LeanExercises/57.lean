import Mathlib

/- If F is a field that is not perfect, show that F has a nontrivial purely inseparable extension. -/

open scoped Classical

theorem exists_isPurelyInseparable_and_bot_lt {F : Type _} [Field F]
    (h : ¬ PerfectField F) : ∃ E : IntermediateField F (AlgebraicClosure F), IsPurelyInseparable F E ∧ ⊥ < E := by
  classical
  refine ⟨perfectClosure F (AlgebraicClosure F), ?_⟩
  refine ⟨inferInstance, ?_⟩
  have hne :
      perfectClosure F (AlgebraicClosure F) ≠
        (⊥ : IntermediateField F (AlgebraicClosure F)) := by
    intro hEq
    apply h
    have : PerfectField F :=
      perfectField_of_perfectClosure_eq_bot F (AlgebraicClosure F) hEq
    exact this
  exact Ne.bot_lt' (Ne.symm hne)
