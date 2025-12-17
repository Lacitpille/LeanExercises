import mathlib
open Polynomial

/--
Not every polynomial with integer coefficients can be expressed as a sum of cubes of polynomials
with integer coefficients.
-/

theorem not_all_poly_sum_of_cubes : ¬ (∀ p : ℤ[X], ∃ (S : Finset ℤ[X]), p = ∑ q ∈ S, q ^ 3) := by
  -- push the negative inside and use $X$ as an example
  rw [not_forall]; use X
  -- by contradiction
  rintro ⟨S, hS⟩
  -- take derivative on both sides of the equation $X = ∑ q ∈ S, q ^ 3$
  have h₁ : derivative X = derivative (∑ q ∈ S, q ^ 3) := congrArg (⇑derivative) hS
  simp [derivative_X, derivative_sum, derivative_pow] at h₁
  -- factor the constant $3$ out of the sum
  have h₂ : 1 = (∑ q ∈ S, q ^ 2 * derivative q) * 3 := by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc] at h₁; simp_rw [mul_comm]; exact h₁
  -- this implies that $3 ∣ 1$, a contradiction
  have h₃ : (3 : ℤ[X]) ∣ 1 := by
    use (∑ q ∈ S, q ^ 2 * derivative q)
    rwa [mul_comm]
  have h₄ : (3 : ℤ) ∣ 1 := by
    have : coeff (C 1 : ℤ[X]) 0 = 1 := by compute_degree
    rw [← this]
    exact ((C_dvd_iff_dvd_coeff 3 (C 1)).mp h₃) 0
  norm_num at h₄
