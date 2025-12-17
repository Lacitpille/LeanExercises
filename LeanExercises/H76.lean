import Mathlib

/- Show that a finite torsion-free module over a Dedekind domain is projective. -/
theorem projective_of_noZeroSMulDivisor {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [IsDedekindDomain R] [Module.Finite R M] [NoZeroSMulDivisors R M] : Module.Projective R M := by
  have h1 : ∀ (I : Ideal R) (x : I.IsMaximal),
      NoZeroSMulDivisors (Localization.AtPrime I) (LocalizedModule I.primeCompl M) := by
    intro I hI
    rw [noZeroSMulDivisors_iff]
    intro c x h
    by_cases h0 : x = 0
    right; assumption
    left
    obtain ⟨m, hm⟩ := IsLocalizedModule.mk'_surjective I.primeCompl
        (LocalizedModule.mkLinearMap I.primeCompl M) x
    obtain ⟨a, b, hc⟩ := IsLocalization.mk'_surjective I.primeCompl c
    have h_zero : IsLocalizedModule.mk'
        (LocalizedModule.mkLinearMap I.primeCompl M) (a • m.1) (b * m.2) = 0 := by
      rw [← IsLocalizedModule.mk'_smul_mk' (Localization.AtPrime I), hc, ← h, ← hm]; rfl
    obtain ⟨s, hs1⟩ :=
        (IsLocalizedModule.mk'_eq_zero' (LocalizedModule.mkLinearMap I.primeCompl M) (b * m.2)).mp h_zero
    have hs : (s : R) • a • m.1 = 0 := hs1
    have m0 : s * a = 0 := by
      rw [smul_smul] at hs
      have : m.1 ≠ 0 := by
        by_contra h
        have : IsLocalizedModule.mk'
            (LocalizedModule.mkLinearMap I.primeCompl M)  m.1 m.2 = 0 := by
          have := IsLocalizedModule.mk'_zero
              (LocalizedModule.mkLinearMap I.primeCompl M) m.2
          rw [h]; exact this
        have : x = 0 := by
          rw [← hm, ← this]; rfl
        revert this
        exact h0
      exact Or.resolve_right
          ((noZeroSMulDivisors_iff R M).mp (by infer_instance) hs) this
    have s0 : (s : R) ≠ 0 := by
      by_contra h
      exact s.property (by simp [h])
    have a0 : a = 0 := (mul_eq_zero_iff_left s0).mp m0
    rw [← hc, a0]
    exact IsLocalization.mk'_zero b
  have h2 : ∀ (I : Ideal R) (x : I.IsMaximal),
      Module.Free (Localization.AtPrime I) (LocalizedModule I.primeCompl M) := by
    intro I hI
    haveI : Module.Finite (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
      Module.Finite.of_isLocalizedModule I.primeCompl (LocalizedModule.mkLinearMap I.primeCompl M)
    have := h1 I hI
    exact Module.free_of_finite_type_torsion_free' (R := Localization.AtPrime I)
  have h3 : ∀ (I : Ideal R) (x : I.IsMaximal),
      Module.Projective (Localization.AtPrime I) (LocalizedModule I.primeCompl M) := by
    intro I hI
    have := h2 I hI
    infer_instance
  haveI := Module.finitePresentation_of_finite R M
  exact Module.projective_of_localization_maximal h3
