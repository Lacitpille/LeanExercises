import Mathlib
open BigOperators
open Polynomial

theorem irreducible_X_pow_p_sub_one_div_X_sub_one (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Irreducible (((Polynomial.X : ℤ[X]) ^ p - 1) /ₘ (Polynomial.X - 1)) := by
  have h₁ : (X ^ p - 1) /ₘ (X - 1) = ∑ i in Finset.range p, (X : Polynomial ℤ)^i := by
      have : (X - 1) * ∑ i in Finset.range p, (X : Polynomial ℤ) ^ i = (X ^ p - 1) := mul_geom_sum X p
      have hm: (X - 1 : ℤ[X]).Monic := monic_X_sub_C 1
      simpa [this] using mul_divByMonic_cancel_left (∑ i in Finset.range p, (X : Polynomial ℤ) ^ i) hm
  have h₂ : Irreducible (∑ i in Finset.range p, (X : Polynomial ℤ)^i) := by
    have hform : cyclotomic p ℤ = ∑ i in Finset.range p, (X : Polynomial ℤ)^i := by
      simpa using cyclotomic_prime ℤ p
    simpa [hform] using cyclotomic.irreducible (Nat.Prime.pos hp.out)
  rwa [h₁]
 #check Commute.mul_geom_sum₂
