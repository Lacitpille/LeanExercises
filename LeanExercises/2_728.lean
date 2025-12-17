import Mathlib

open TensorProduct

variable (k : Type*) [CommSemiring k]

/--
The map $x^i \otimes x^j \mapsto x^i y^j$ is a ring isomorphism from $k[x] \otimes_k k[x]$ to $k[x,y]$.
-/

-- $\Phi$ is the algebra map $k[X] \otimes k[X] \to k[X,Y]$ with $X^i \otimes X^j \mapsto X^i \cdot Y^j$.
noncomputable def Φ : (Polynomial k ⊗[k] Polynomial k) →ₐ[k] MvPolynomial (Fin 2) k := by
  have phi1 : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
  have phi2 : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X (1 : Fin 2))
  exact Algebra.TensorProduct.lift phi1 phi2 (by intro a b; simp [Commute, SemiconjBy, mul_comm])

-- The main result: $\Phi$ is a ring isomorphism
theorem ex728 : ∃ (i : (Polynomial k ⊗[k] Polynomial k) ≃+* MvPolynomial (Fin 2) k), i.toFun = (Φ k).toRingHom := by
  -- $\Psi$ is our candidate for the inverse of $\Phi$, sending $X$ to $X \otimes 1$ and $Y$ to $1 \otimes X$.
  let Ψ : MvPolynomial (Fin 2) k →ₐ[k] (Polynomial k ⊗[k] Polynomial k) :=
      MvPolynomial.aeval ![(Polynomial.X ⊗ₜ[k] (1 : Polynomial k)), ((1 : Polynomial k) ⊗ₜ[k] Polynomial.X)]
  -- $\Phi \circ \Psi$ is the identity
  have Φ_comp_Ψ_id : (Φ k).comp Ψ = AlgHom.id k (MvPolynomial (Fin 2) k) := by
      ext i ; fin_cases i <;> simp [Φ, Ψ]
  -- $\Psi \circ \Phi$ is the identity
  have Ψ_comp_Φ_id : Ψ.comp (Φ k) = AlgHom.id k (Polynomial k ⊗[k] Polynomial k) := by
    ext <;> simp [Φ, Ψ]
  -- $\Phi$ is an isomorphism
  use (AlgEquiv.ofAlgHom (Φ k) Ψ Φ_comp_Ψ_id Ψ_comp_Φ_id); rfl
