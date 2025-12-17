import Mathlib

open Module

variable {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]

noncomputable section

/-- Given a type `ι`, we define the coordinate projections `(ι → R) →ₗ[R] R`. -/
def coordProj {ι : Type*} (i : ι) : (ι → R) →ₗ[R] R :=
  { toFun := fun v => v i
    map_add' := by intro v w; rfl
    map_smul' := by intro r v; rfl }

/-- If a vector in `(ι → R)` is nonzero, then some coordinate of the vector is nonzero. -/
lemma exists_coord_ne_zero_of_vec_ne {ι : Type*} {x : ι → R} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra h
  push_neg at h
  -- since we have `x = 0` if `x i ≠ 0` for all `i`, a contradiction.
  have : x = 0 := by funext i; simp[h i]
  exact hx this

/--
Let $M$ be a finitely generated projective module over a not-necessarily commutative ring $R$.
For any non-zero $e \in M$, there exists a $R$-module map $f: M \to R$ such that $f(e) \neq 0$.
-/
theorem ex1617 {e : M} (he : e ≠ 0) : ∃ f : M →ₗ[R] R, f e ≠ 0 := by
  -- there is a surjective map `f` from a finite free module to `M` by the finiteness of `M`
  have ⟨_, f, hf⟩ := Finite.exists_fin' R M
  -- which admits a right inverse `g` given by the projectiveness of `M`
  have ⟨g, H⟩ := projective_lifting_property f .id hf
  -- note we have `g e  ≠ 0`
  have : g e ≠ 0 := by
    intro h
    -- since otherwise we would have `e = 0`, which is a contradiction
    have : e = 0 := by
      -- by applying both `f ∘ g` and `id` on `e`
      have := congrArg (fun (φ : M →ₗ[R] M) => φ e) H
      simpa [h] using this.symm
    exact he this
  rcases exists_coord_ne_zero_of_vec_ne this with ⟨j, hj⟩
  exact ⟨(coordProj j).comp g, by simpa⟩
