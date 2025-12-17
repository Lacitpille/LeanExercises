import Mathlib

open LieAlgebra LieSubalgebra

/--
For any Lie algebra $L$ and Lie subalgebra $K \subseteq L$,
the normaliser $N_L(K) = \{ x \in L : [x, y] \in K \ \ \forall y \in K \}$ is a Lie subalgebra of $L$.
-/

theorem ex1264 {R : Type u_1} {L : Type u_2} [CommRing R] [LieRing L] [LieAlgebra R L]
    (K : LieSubalgebra R L) : ∃ (N : LieSubalgebra R L), N = {x : L | ∀ y ∈ K, ⁅x, y⁆ ∈ K} := by
  use K.normalizer
  -- this is a result from Mathlib
  ext x; simp; exact LieSubalgebra.mem_normalizer_iff K x
