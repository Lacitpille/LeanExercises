import Mathlib

open MvPolynomial

theorem ex (h : ¬ Irreducible (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ)) :
    ∃ a b c d : ℚ, (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) = (X 0 + C a * X 1 + C b) * (X 0 + C c * X 1 + C d) := by
  have h1 : ¬ IsUnit (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) := by sorry
  have aux := Or.resolve_left (irreducible_or_factor _ h1) h
  have deg_mul (p q : MvPolynomial (Fin 2) ℚ) : (p * q).totalDegree = p.totalDegree + q.totalDegree := by
    have : (p * q).support = p.support + q,support :=
    apply le_antisymm (totalDegree_mul p q)
    simp [totalDegree]
