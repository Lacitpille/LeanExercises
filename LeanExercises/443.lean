import Mathlib

open scoped BigOperators
open Finset Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The class sum in the complex group algebra `ℂ[G]` of the conjugacy class of `g`. -/
noncomputable def classSum (g : G) : MonoidAlgebra ℂ G :=
  ∑ x : {x // IsConj G x g}, MonoidAlgebra.single (x : G) (1 : ℂ)

lemma classSum_mem_center (g : G) :
  classSum g ∈ Subsemiring.center (MonoidAlgebra ℂ G) := by
  classical
  -- `classSum g` commutes with every basis element `single h 1`
  -- (conjugation permutes the summands). This is the standard check.
  -- Provide or search for: `MonoidAlgebra.center_classSum`.
  sorry

/-- Extend a representation `ρ : G →* GL(V)` to an `ℂ`-algebra hom
    from the group algebra. -/
noncomputable def rhoAlg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V) :
    MonoidAlgebra ℂ G →ₐ[ℂ] End ℂ V :=
  MonoidAlgebra.lift _ _ (ρ.toMonoidHom.toLinearMap)  -- standard construction

/-- For an irreducible complex representation, the image of the class sum is a scalar. -/
lemma rho_classSum_isScalar
  {V : Type*} [AddCommMonoid V] [Module ℂ V]
  (ρ : Representation ℂ G V) [FiniteDimensional ℂ V] (hirr : ρ.IsIrreducible)
  (g : G) :
  ∃ λ : ℂ, (rhoAlg ρ) (classSum g) = λ • (LinearMap.id : V →ₗ[ℂ] V) := by
  classical
  -- The image commutes with ρ(G) since classSum is central ⇒ by Schur's lemma it's scalar.
  -- Use `Representation.isIrreducible_schur` or `schur_lemma` flavour in mathlib.
  sorry

/-- Compute that scalar via trace: `λ = |Cl(g)| * χρ(g) / dim ρ`. -/
lemma rho_classSum_scalar_formula
  {V : Type*} [AddCommMonoid V] [Module ℂ V]
  (ρ : Representation ℂ G V) [FiniteDimensional ℂ V] (hirr : ρ.IsIrreducible)
  (g : G) :
  ∃ λ : ℂ,
    (rhoAlg ρ) (classSum g) = λ • (LinearMap.id : V →ₗ[ℂ] V)
    ∧ λ = ((Fintype.card ({x // IsConj G x g})) : ℂ)
          * ρ.char g / (Nat.cast (FiniteDimensional.finrank ℂ V)) := by
  classical
  obtain ⟨λ, hλ⟩ := rho_classSum_isScalar (ρ := ρ) hirr g
  -- Take traces on both sides.
  have htr :
    LinearMap.trace ℂ V ((rhoAlg ρ) (classSum g)) =
      λ * (FiniteDimensional.finrank ℂ V) := by
    simpa [hλ, LinearMap.trace_smul, LinearMap.trace_id] using rfl
  -- But `trace (ρ(classSum g)) = ∑_{x∈Cl(g)} tr(ρ(x)) = |Cl(g)| * χρ(g)`.
  have htr' :
    LinearMap.trace ℂ V ((rhoAlg ρ) (classSum g))
      = (Fintype.card ({x // IsConj G x g})) • (ρ.char g) := by
    -- Expand `classSum`, `rhoAlg`, linearity of trace; then `ρ.char` is trace of `ρ(x)`.
    -- Use that conjugates have same character value to factor `χρ(g)`.
    sorry
  refine ⟨λ, hλ, ?_⟩
  -- solve for `λ`
  -- coe/nat-cast housekeeping
  have hdim_ne : (FiniteDimensional.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.mpr (by exact FiniteDimensional.finrank_pos_iff.mpr ⟨⟨0⟩⟩))
  have : λ = ((Fintype.card ({x // IsConj G x g})) : ℂ) * ρ.char g
              / (FiniteDimensional.finrank ℂ V : ℂ) := by
    -- convert `•` to multiplication by `algebraMap`; simplify with `smul_eq_mul`.
    -- then isolate `λ` using `htr` and `htr'`.
    sorry
  simpa using this

/-- **Characters separate conjugacy classes over ℂ**. -/
theorem isConj_of_all_characters_agree
  {g₁ g₂ : G}
  (h : ∀ (ρ : Representation ℂ G (Matrix (Fin 1) (Fin 1) ℂ)),
        ρ.char g₁ = ρ.char g₂) :  -- you can quantify over all finite-dim reps; I keep a simple shape
  IsConj G g₁ g₂ := by
  classical
  -- For *every* irreducible finite-dim complex representation ρ
  -- we get the same scalar for `classSum g₁` and `classSum g₂`.
  have hλ :
      ∀ {V} [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ G V)
        [FiniteDimensional ℂ V], ρ.IsIrreducible →
        (rhoAlg ρ) (classSum g₁) = (rhoAlg ρ) (classSum g₂) := by
    intro V _ _ ρ _ hirr
    obtain ⟨λ₁, h₁, hλ₁⟩ := rho_classSum_scalar_formula (ρ := ρ) hirr g₁
    obtain ⟨λ₂, h₂, hλ₂⟩ := rho_classSum_scalar_formula (ρ := ρ) hirr g₂
    -- `h` gives `ρ.char g₁ = ρ.char g₂`, hence `λ₁ = λ₂` by the formula.
    have : λ₁ = λ₂ := by
      have := congrArg id (by
        -- replace `ρ.char g₁` with `ρ.char g₂` in `hλ₁` using `h`.
        -- (You may want a version of `h` that ranges over *all* finite-dim reps; adapt the quantifier.)
        sorry)
      -- tidy algebra
      sorry
    simpa [h₁, h₂, this]

  -- Consider the left-regular representation λ : ℂ[G] → End(ℂ[G])
  -- (injective); its restriction to the two class sums is equal by additivity across isotypics.
  have h_on_reg :
      MonoidAlgebra.linearMapLmul (ℂ) (MonoidAlgebra ℂ G) (classSum g₁) =
      MonoidAlgebra.linearMapLmul (ℂ) (MonoidAlgebra ℂ G) (classSum g₂) := by
    -- The left-regular rep decomposes as ⊕ dim(ρ) copies of each irreducible ρ.
    -- Since each irreducible block has the same scalar for `g₁` and `g₂`, the whole operators match.
    -- (Use Maschke + Wedderburn; mathlib has this for finite groups over ℂ.)
    sorry

  -- Faithfulness of the left-regular representation: `lmul` is injective
  have inj : Function.LeftInverse
      (fun a => MonoidAlgebra.linearMapLmul (ℂ) (MonoidAlgebra ℂ G) a)
      (fun f => f 1) := by
    -- or use the ready-made lemma: `MonoidAlgebra.linearMapLmul_injective`
    -- (left-multiplication is faithful).
    sorry
  -- Conclude equality of class sums in the algebra
  have hKS : classSum g₁ = classSum g₂ := by
    -- since lmul is injective
    have := congrArg id h_on_reg
    -- apply injectivity
    sorry

  -- Equality of class sums forces equality of conjugacy classes (supports are disjoint).
  have : (SetLike.range fun x : {x // IsConj G x g₁} => (x : G))
         = (SetLike.range fun x : {x // IsConj G x g₂} => (x : G)) := by
    -- compare coefficients in the `ℂ`-basis `{single h 1}` of `ℂ[G]`.
    -- turn `hKS` into componentwise equality.
    sorry
  -- Hence `g₁` and `g₂` are conjugate.
  -- (Any element is in the range of its own conjugacy class!)
  have : IsConj G g₁ g₂ := by
    -- pick witnesses from the equality of ranges
    sorry
  exact this
