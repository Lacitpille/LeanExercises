import Mathlib

open Ideal

/-- `(5)` is a prime ideal in `ℤ`. -/
instance : (span ({5} : Set ℤ)).IsPrime :=
  isPrime_of_prime
    (prime_span_singleton_iff.mpr ((Int.prime_iff_natAbs_prime).mpr (by decide : Nat.Prime 5)))

/-- `(5)` is a maximal ideal of `ℤ`. -/
instance : IsMaximal (span ({5} : Set ℤ)) :=
  IsPrime.isMaximal
    (by infer_instance) (by by_contra h; linarith [span_singleton_eq_bot.mp h])

/--  The residue field of the local ring $\mathbb{Z}_{\langle 5\rangle}$
with maximal ideal $5\mathbb{Z}_{\langle 5\rangle}$ is $\mathbb{F}_5$. -/
noncomputable def ex2153 :
    IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span ({(5 : ℤ)} : Set ℤ))) ≃+* ZMod 5 :=
  let p := span ({5} : Set ℤ)
  let L := Localization.AtPrime (Ideal.span ({(5 : ℤ)} : Set ℤ))
  RingEquiv.trans (equivQuotMaximalIdealOfIsLocalization p L).symm (Int.quotientSpanNatEquivZMod 5)
