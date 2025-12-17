import Mathlib


/--Suppose \\( A \\) and \\( B \\) are commutative rings containing a field \\( k \\), with \\( B \\)
finitely generated over \\( k \\) as a ring. If \\( \\varphi : A \\to B \\) is a ring homomorphism with
\\( \\varphi|_k = \\text{Id} \\) and if \\( Q \\subset B \\) is a maximal ideal, prove that \\( \\varphi^{-1}
(Q) \\subset A \\) is a maximal ideal.-/

theorem comap_isMaximal_of_finiteType {A B k : Type} [CommRing A] [CommRing B] [Field k]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k B] (φ : A →ₐ[k] B) (Q : Ideal B)
    [hQ : Q.IsMaximal] : (Ideal.comap φ.toRingHom Q).IsMaximal := by
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  letI : Semiring (B ⧸ Q) := CommSemiring.toSemiring (R := (B ⧸ Q))
  let I : Ideal A := Ideal.comap φ.toRingHom Q
  have hfinite :
      Module.Finite k (B ⧸ Q) :=
    finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  let ψ : A ⧸ I →ₐ[k] B ⧸ Q := Ideal.quotientMapₐ (I := I) (J := Q) φ le_rfl
  have hψ_inj :
      Function.Injective (Ideal.quotientMap (I := I) Q φ.toRingHom le_rfl) :=
    Ideal.quotientMap_injective (I := Q) (f := φ.toRingHom)
  have hψ_ring_inj : Function.Injective ψ := hψ_inj
  haveI : Module.Finite k (B ⧸ Q) := hfinite
  have hψ_linear_inj : Function.Injective ψ.toLinearMap := hψ_ring_inj
  haveI : Module.Finite k (A ⧸ I) :=
    Module.Finite.of_injective ψ.toLinearMap hψ_linear_inj
  haveI : IsDomain (A ⧸ I) :=
    (Function.Injective.isDomain (f := ψ.toRingHom) hψ_inj)
  have hfield : IsField (A ⧸ I) := (fieldOfFiniteDimensional k (A ⧸ I)).toIsField
  have : I.IsMaximal := Ideal.Quotient.maximal_of_isField I hfield
  simpa
