import Mathlib

open Polynomial

/--\nLet \\( R \\subset R' \\) be an extension of integral domains,
and let \\( \\overline{R} \\) be the integral closure of \\( R \\) in \\( R' \\).
Show that for any two monic polynomials \\( f, g \\in R'[t] \\) with \\( f \\cdot g \\in R[t] \\),
we have \\( f, g \\in \\overline{R}[t] \\).-/

theorem mem_polynomial_integral_closure_of_prod_mem_polynomial (R S : Type) [CommRing R]
    [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [NoZeroSMulDivisors R S] (f g : S[X])
        (mem : f * g ∈ lifts (algebraMap R S)) (hf : f.Monic) (hg : g.Monic) :
            f ∈ lifts (integralClosure R S).subtype ∧ g ∈ lifts (integralClosure R S).subtype := by
  obtain ⟨h, hh⟩ :=
    (Polynomial.mem_lifts (f := algebraMap R S) (p := f * g)).1 mem
  have injRS :
      Function.Injective (algebraMap R S) :=
    (NoZeroSMulDivisors.iff_algebraMap_injective (R := R) (A := S)).1 inferInstance
  have h_monic : h.Monic := by
    refine Polynomial.monic_of_injective injRS ?_
    simpa [hh] using (hf.mul hg)
  set K := FractionRing S
  have hmap : Polynomial.map (algebraMap S K) (Polynomial.map (algebraMap R S) h) =
      Polynomial.map (algebraMap S K) (f * g) :=
    congrArg (Polynomial.map (algebraMap S K)) hh
  have hmap' :
      Polynomial.map (algebraMap R K) h =
        Polynomial.map (algebraMap S K) f * Polynomial.map (algebraMap S K) g := by
    simpa [Polynomial.map_mul, Polynomial.map_map] using hmap
  have hdivf :
      Polynomial.map (algebraMap S K) f ∣ Polynomial.map (algebraMap R K) h :=
    ⟨Polynomial.map (algebraMap S K) g, by simp [hmap']⟩
  have hdivg :
      Polynomial.map (algebraMap S K) g ∣ Polynomial.map (algebraMap R K) h :=
    ⟨Polynomial.map (algebraMap S K) f, by
      simp [hmap', mul_comm]⟩
  have hfK :
      Polynomial.map (algebraMap S K) f ∈ Polynomial.lifts (integralClosure R K).subtype :=
    integralClosure.mem_lifts_of_monic_of_dvd_map (R := R) (K := K) (f := h) h_monic
      (hf.map (algebraMap S K)) hdivf
  have hgK :
      Polynomial.map (algebraMap S K) g ∈ Polynomial.lifts (integralClosure R K).subtype :=
    integralClosure.mem_lifts_of_monic_of_dvd_map (R := R) (K := K) (f := h) h_monic
      (hg.map (algebraMap S K)) hdivg
  have hfcoeff :=
      (Polynomial.lifts_iff_coeff_lifts
        (p := Polynomial.map (algebraMap S K) f)
        (f := (integralClosure R K).subtype)).1 hfK
  have hrange : Set.range (integralClosure R S).subtype = (integralClosure R S) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      refine ⟨⟨x, hx⟩, rfl⟩
  have hgcoeff :=
      (Polynomial.lifts_iff_coeff_lifts
        (p := Polynomial.map (algebraMap S K) g)
        (f := (integralClosure R K).subtype)).1 hgK
  have injSK : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
  have hfcoeffS :
      ∀ n : ℕ, f.coeff n ∈ Set.range (integralClosure R S).subtype := by
    intro n
    obtain ⟨c, hc⟩ := hfcoeff n
    have hc_int :
        IsIntegral R (algebraMap S K (f.coeff n)) := by
      have h1 := integralClosure.isIntegral (R := R) (A := K) c
      have h2 := Polynomial.coeff_map (algebraMap S K) n (p := f)
      rw [← h2, ← hc]
      exact IsIntegral.map (integralClosure R K).val h1
    have h_intS :
      IsIntegral R (f.coeff n) := IsIntegral.tower_bot (R := R) (A := S) (B := K) (IsFractionRing.injective S K) hc_int
    rw [hrange]
    exact h_intS
  have hgcoeffS :
      ∀ n : ℕ, g.coeff n ∈ Set.range (integralClosure R S).subtype := by
    intro n
    obtain ⟨c, hc⟩ := hgcoeff n
    have hc_int :
        IsIntegral R (algebraMap S K (g.coeff n)) := by
      have h1 := integralClosure.isIntegral (R := R) (A := K) c
      have h2 := Polynomial.coeff_map (algebraMap S K) n (p := g)
      rw [← h2, ← hc]
      exact IsIntegral.algebraMap h1
    have h_intS :
      IsIntegral R (g.coeff n) := IsIntegral.tower_bot (R := R) (A := S) (B := K) (IsFractionRing.injective S K) hc_int
    rw [hrange]
    exact h_intS
  refine ⟨
    (Polynomial.lifts_iff_coeff_lifts
        (p := f) (f := (integralClosure R S).subtype)).2 hfcoeffS,
    (Polynomial.lifts_iff_coeff_lifts
        (p := g) (f := (integralClosure R S).subtype)).2 hgcoeffS⟩
