import Mathlib

variable {R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
variable {q : N →ₗ[R] N} (hq : q ^ 2 = q)

/--
Given a module homomorphism \( q: N \rightarrow N \) with \( q^2 = q \),
there exists a module homomorphism \( \psi: \ker(q) \rightarrow N \).
-/
theorem ex8893 : Nonempty (LinearMap.ker q →ₗ[R] N) := by infer_instance
