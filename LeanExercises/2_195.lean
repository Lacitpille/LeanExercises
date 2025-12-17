import Mathlib

open Polynomial Bivariate

variable {k : Type*} [Field k] [IsAlgClosed k]

/--
If $k$ is an algebraically closed field and $f \in k[x,y]$ is a polynomial such that $f(x,xy)$
vanishes everywhere on $\mathbb{A}_k^2$, then $f$ is the zero polynomial.
-/
theorem ex195 (f : k[X][Y]) (h : ∀ a b : k, evalEval a (a * b) f = 0) : f = 0 := by
  -- For each `a`, the univariate polynomial `f(a, a * Y)` is zero.
  have h₁ : ∀ a : k, (map (evalRingHom a) f).comp (C a * X) = 0 := by
    intro a; refine funext ?_
    intro b; simp
    rw [map_evalRingHom_eval a (a * b) f]
    exact h a b
  -- For each non-zero `c`, the univariate polynomial `f(c, Y)` is zero.
  have h₂ {c : k} (hc : c ≠ 0) : map (evalRingHom c) f = 0 := by
      -- it suffices to show that `f(c, x) = 0` for any `x : k`
      apply zero_of_eval_zero
      intro x
      -- which is clear by noting that the polynomial `f(c, c * Y)` evaluating at `c⁻¹ * x` gives zero
      have : eval (c⁻¹ * x) ((map (evalRingHom c) f).comp (C c * X)) = 0 := by simp [h₁ c]
      simp at this
      rw [← mul_assoc, ← one_div, mul_one_div_cancel hc, one_mul] at this
      exact this
  -- Each polynomial `coeff f i : k[X]` is zero.
  have h₃ : ∀ i, coeff f i = 0 := by
    intro i
    -- note that `coeff f i` evaluating at any non-zero `c : k` gives zero
    have h_coeff {c : k} (hc : c ≠ 0): eval c (coeff f i) = 0 := by
      simpa using (congrArg (fun (p : k[X]) => coeff p i) (h₂ hc))
    -- suppose `coeff f i` is non_zero
    by_contra h₀
    -- then `coeff f i` has finitely many roots
    have fin_roots : Finite {x | (f.coeff i).IsRoot x} := finite_setOf_isRoot h₀
    -- hence `{c : k | c ≠ 0}` is finite
    have na_fin : {c : k | c ≠ 0}.Finite := by
      -- by the fact that `{c : k | c ≠ 0}` is contained in the vanishing set of `coeff f i`
      have : {c : k | c ≠ 0} ⊆ {x | (f.coeff i).IsRoot x} := by
        intro c hc; simp; exact h_coeff (Set.mem_setOf.mp hc)
      exact Finite.Set.subset {x | (f.coeff i).IsRoot x} this
    -- but `k` is infinite, which implies that `{c : k | c ≠ 0}` is also infinite
    have na_inf : {c : k | c ≠ 0}.Infinite := by
      -- since its compliment `{c : k | c = 0}` is finite
      have : {c : k | c = 0}.Finite := by simp
      simpa using Set.Finite.infinite_compl this
    -- a contradiction
    exact na_inf na_fin
  -- The result follows by the fact that a polynomial is zero iff all its coefficients are zero.
  ext i
  simp [h₃ i]
