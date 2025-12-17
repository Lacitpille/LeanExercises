import mathlib

open Polynomial

/--
The prime number $p$ for which the polynomial $x^3 - x + 1$ has a repeated root in a field of characteristic $p$ is $23$.
-/

theorem ex563 {k : Type u} [Field k] [CharP k p]
    (h : ∃ (x : k), 1 < (X ^ 3 - X + 1 : k[X]).rootMultiplicity x) : p = 23 := by
  -- the polynomial is non-zero
  have poly_nonzero : (X ^ 3 - X + 1 : k[X]) ≠ 0 := by
    -- because it is of degree $3$
    have : (X ^ 3 - X + 1 : k[X]).natDegree = 3 := by compute_degree!
    apply ne_zero_of_natDegree_gt (by linarith : 0 < (X ^ 3 - X + 1 : k[X]).natDegree)
  obtain ⟨x, hx⟩ := h
  -- $x$ is a root of both the polynomial and its derivative by its multiplicity
  have h₁ : x ^ 3 - x + 1 = 0 := by
    simpa using ((one_lt_rootMultiplicity_iff_isRoot (poly_nonzero)).mp hx).1
  have h₂ : 3 * x ^ 2 - 1 = 0 := by
    simpa using ((one_lt_rootMultiplicity_iff_isRoot (poly_nonzero)).mp hx).2
  -- we have $3 \neq 0$ (hence we can divide by $3$) by showing that otherwise $1 = 0$
  have three_nonzero : (3 : k) ≠ 0 := by
    intro hn
    have one_eq_zero : (1 : k) = 0 := by rwa [hn, zero_mul, zero_sub, ← neg_inj, neg_neg, neg_zero] at h₂
    norm_num at one_eq_zero
  -- we also need $2 \neq 0$, which is done similarly
  have two_nonzero : (2 : k) ≠ 0 := by
    intro hn
    have : x = 1 ∨ x = -1 := by
      apply sq_eq_one_iff.mp
      calc
        x ^ 2 = x ^ 2 + 2 * x ^ 2 := by rw [hn, zero_mul, add_zero]
        _ = 3 * x ^ 2 := by ring
        _ = 1 := by rwa [sub_eq_zero] at h₂
    rcases this with x_one | x_negone
    · have one_eq_zero : (1 : k) = 0 := by rw [x_one] at h₁; norm_num at h₁
      norm_num at one_eq_zero
    · have one_eq_zero : (1 : k) = 0 := by rw [x_negone] at h₁; norm_num at h₁
      norm_num at one_eq_zero
  -- we deduce that $x = 3/2$ by calculation
  have x_eq : x = 3 / 2 := by
    have : x ^ 2 = 1 / 3 := by
      calc
        x ^ 2 = (3 * (x ^ 2) - 1) / 3 + 1 / 3 := by field_simp
        _ = 1 / 3 := by field_simp [h₂]
    rw [pow_three', ← pow_two, this] at h₁
    calc
      x = - 3 / 2 * (1 / 3 * x - x + 1) + 3 / 2 := by field_simp; ring
      _ = 3 /2 := by rw [h₁]; norm_num
  -- then $23 = 0$ by plugging the value of $x$ back into one of the polynomial it satisfies
  have twenty_three_eq_zero : (23 : k) = 0 := by
    rw [← div_left_inj' two_nonzero, ← div_left_inj' two_nonzero];
    calc
      (23 / 2 : k) / 2 = 3 * x ^ 2 - 1 := by rw [x_eq]; field_simp; ring
      _ = 0 / 2 / 2 := by rw [h₂, zero_div, zero_div]
  -- we conclude that $23$ is the characteristic with the fact that $23$ is prime
  rw [← CharP.ringChar_of_prime_eq_zero (by norm_num : Nat.Prime 23) twenty_three_eq_zero]
  exact (ringChar.eq k p).symm
