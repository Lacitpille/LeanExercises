import Mathlib

open LinearMap Representation CategoryTheory

set_option linter.unusedVariables false

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/--
If $g \in G$ and $R: G \rightarrow GL(V)$ is the matrix form of an irreducible representation of $G$, then $R^{-1}(g) = R(g^{-1})$,
where the left-hand side is the matrix inversion of the irrep of $g$ and the right-hand side is the irrep of the inverse of $g$.
-/

-- $R$ is an irrep iff $V$ does not have invariant submodule under the action of $G$
-- we can also define
def IsIrrep (R : Representation K G V) : Prop :=
    ∀ W : Submodule K V, ∀ g : G, ∀ v : W, (R g) v ∈ W → (W = ⊥ ∨ W = ⊤)

theorem ex8161 {R : Representation K G V} (h : IsIrrep R) (g : G): R.asGroupHom (g⁻¹) = (R.asGroupHom g)⁻¹ := map_inv (R.asGroupHom) g

-- theorem ex8161 {R : Representation K G V} (g : G): R (g⁻¹) = ((asGroupHom R) g)⁻¹ := by sorry
-- Module.compHom V ((MonoidAlgebra.lift K G (Module.End K V)) R).toRingHom

variable {K G V: Type u} [CommRing K] [Group G] (V : Rep K G)

/--
If $g \in G$ and $R: G \rightarrow GL(V)$ is the matrix form of an representation of $G$, then $R^{-1}(g) = R(g^{-1})$,
where the left-hand side is the matrix inversion of the rep of $g$ and the right-hand side is the rep of the inverse of $g$.
-/

theorem ex8161' (g : G):
  (MonoidHom.toHomUnits V.ρ) g⁻¹ = ((MonoidHom.toHomUnits V.ρ) g)⁻¹ := (MonoidHom.toHomUnits V.ρ).map_inv g
