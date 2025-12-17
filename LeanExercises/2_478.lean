import Mathlib

open Matrix LieAlgebra

/--
The center of the Lie algebra $\mathfrak{gl}(2,K)$, where $K$ is an arbitrary field,
is $\{ aI \mid a \in K \}$, with $I$ denoting the $2 \times 2$ identity matrix.
-/

theorem ex478 {K : Type*} [Field K]:
    center K (Matrix (Fin 2) (Fin 2) K) = {a • (1 : Matrix (Fin 2) (Fin 2) K) | a : K} := by
  -- let $E^{ij}$ be the matrix with $(i,j)$-entry being $1$ and $0$ elsewhere
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) K := stdBasisMatrix i j (1 : K)
  ext A; simp [Ring.lie_def]
  constructor
  · intro h
    -- specifically $A$ commutes with $E^{01}$
    have h01 := h (E 0 1)
    -- and with $E^{10}$
    have h10 := h (E 1 0)
    -- from commuting with $E^{01}$, we have $A_{10} = 0$
    have c_eq_zero :
        A 1 0 = 0 := by
      -- look at $(0,0)$-entry of $A \cdot E^{01}$ and $E^{01} \cdot A$
      have := congrArg (fun M => M 0 0) h01
      simpa [E] using this
    -- and $A_{00} = A_{11}$
    have a_eq_d :
        A 0 0 - A 1 1 = 0 := by
      -- look at $(0,1)$-entry of $A \cdot E^{01}$ and $E^{01} \cdot A$
      have := congrArg (fun M => M 0 1) h01
      simp [E, sub_eq_zero] at this; rw [sub_eq_zero]
      exact this.symm
    -- from commuting with $E^{10}$, we have $A_{01} = 0$
    have b_eq_zero :
        A 0 1 = 0 := by
      -- look at (0,0)-entry of $A \cdot E^{10}$ and $E^{10} \cdot A$
      have := congrArg (fun M => M 0 0) h10
      simpa [E] using this.symm
    -- put the four entries together
    refine ⟨A 0 0, ?_⟩
    -- show $A = A_{00} \cdot I$ by checking entries
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a_eq_d, b_eq_zero, c_eq_zero]; rwa [← sub_eq_zero]
  · rintro ⟨a, rfl⟩ X
    simp
