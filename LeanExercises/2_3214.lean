import Mathlib

open CategoryTheory

variable (R : Type*) [CommRing R] (M : FGModuleCat R) (N : FGModuleCat R)

/--
Let $R$ be a commutative ring and $M, N$ be finitely generated $R$-modules that are isomorphic.
If the projective dimension of $M$ is finite, then the projective dimension of $N$ is also finite.
-/

theorem ex3214 (e : M ≅ N) (h : ∃ m : ℕ, HasProjectiveDimensionLT (ModuleCat.of R M) m) :
    ∃ n : ℕ, HasProjectiveDimensionLT (ModuleCat.of R N) n := by
  obtain ⟨m, _⟩ := h
  -- `e` gives an isomorphism between `M` and `N` as objects in the Abelian Category `ModuleCat R`
  have : ModuleCat.of R M ≅ ModuleCat.of R N := (forget₂ (FGModuleCat R) (ModuleCat R)).mapIso e
  use m; exact hasProjectiveDimensionLT_of_iso this m
