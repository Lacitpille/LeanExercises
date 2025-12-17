import Mathlib

open CategoryTheory Classical

/-- The endofunctor `X × -` on `FintypeCat`. -/
noncomputable def prodFunctor (X : FintypeCat) : FintypeCat ⥤ FintypeCat :=
  { obj := fun Y => FintypeCat.of (X × Y)
    map := fun {Y Z} (f : Y → Z)  => fun (p : X × Y) => (p.1, f p.2)
    map_id := by intro Y; apply funext; intro p; simp
    map_comp := by intro Y Z W f g; apply funext; intro p; simp}

/-- The terminal object `*` in `FintypeCat` -/
abbrev one := FintypeCat.of PUnit

/--
In the category of finite sets,
the product functor $X \times -$ does not have a left adjoint for every finite set $X$.
-/
theorem ex2133 : ¬ ∀ X : FintypeCat, ∃ L : FintypeCat ⥤ FintypeCat, Nonempty (L ⊣ prodFunctor X) := by
  let X := FintypeCat.of (ULift (Fin 2))
  -- any `X` with cardinality other than `1` is a counter example
  -- here we take `X` to be of cardinality `2`
  push_neg; use X
  intro L; by_contra h
  -- suppose `L` is left adjoint to `X × -`
  have hAdj := choice h
  -- we have `|X| = 1`
  have h₁ : Fintype.card X = 1 := by
    -- `Hom(L(*), *) ≃ Hom(*, X × *)` by the adjunction
    have hE : (L.obj one → one) ≃ (one → (prodFunctor X).obj one) := Adjunction.homEquiv hAdj one one
    -- then `|Hom(L(*), *)| = |Hom(*, X × *)|`
    have this := Fintype.card_congr hE
    simp [Fintype.card_fun, _root_.prodFunctor] at this
    -- hence `1 = |Hom(*, X × *)| = |X × *| ^ |*| = |X|`
    calc
      Fintype.card X = (Fintype.card X * Fintype.card one) ^ (Fintype.card one) := by rfl
      _ = (Fintype.card (FintypeCat.of (↑X × ↑one))) ^ (Fintype.card one) := by rw [← Fintype.card_prod]; rfl
      _ = Fintype.card ↑one ^ Fintype.card ↑(L.obj one) := by rw [← this]
      _ = 1 ^ Fintype.card ↑(L.obj one) := by rfl
      _ = 1 := by simp
  -- but `|X| = 2` by definition
  have h₂ : Fintype.card X = 2 := by rfl
  -- a contradiction
  linarith
