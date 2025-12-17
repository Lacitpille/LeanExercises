import Mathlib

/-- Torsion-free is a local property for modules over an integral domain (part 1) -/
lemma torsion_free_of_maximal_localizations
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    (h : ∀ (P : Ideal R), [P.IsMaximal] →
    NoZeroSMulDivisors (Localization.AtPrime P) (LocalizedModule P.primeCompl M)) :
    NoZeroSMulDivisors R M := by
  have hSub :
      ∀ (P : Ideal R), [P.IsMaximal] → ∀ (x : R), x ∈ P.primeCompl → x ∈ nonZeroDivisors R := by
    intro P hP x hx
    have hxP : x ∉ P := hx
    suffices h' : x ≠ 0
    simp [h']
    intro hx0
    exact hxP (by simp [hx0])
  refine (noZeroSMulDivisors_iff R M).2 ?_
  intro a x hax
  by_cases hx : x = 0
  · right
    exact hx
  · have : a = 0 := by
      by_contra ha
      have hx_aux :
          ∀ (P : Ideal R), [P.IsMaximal] →
            ∃ s : P.primeCompl, (s : R) • x = 0 := by
        intro P hP
        have hNoZero :
            NoZeroSMulDivisors (Localization.AtPrime P)
              (LocalizedModule P.primeCompl M) := h P
        set f :=
          LocalizedModule.mkLinearMap P.primeCompl M
        have hxloc0 :=
          congrArg (fun m => f m) hax
        have hxloc1 :
            (algebraMap R (Localization.AtPrime P) a) • f x = 0 := by
          simpa [f] using hxloc0
        have ha_local :
            (algebraMap R (Localization.AtPrime P) a) ≠ 0 := by
          refine IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors
              (M := P.primeCompl) (Localization.AtPrime P) ?_ ?_
          · exact hSub P
          · exact mem_nonZeroDivisors_of_ne_zero ha
        have hxlocZero : f x = 0 := by
          have hxloc_or :=
            (noZeroSMulDivisors_iff (Localization.AtPrime P)
                (LocalizedModule P.primeCompl M)).1 hNoZero hxloc1
          exact (Or.resolve_left hxloc_or ha_local)
        have hxmk :
            IsLocalizedModule.mk' f x (1 : P.primeCompl) = 0 := by
          simp [hxlocZero]
        obtain ⟨s, hs⟩ :=
          (IsLocalizedModule.mk'_eq_zero'
                f (1 : P.primeCompl)).1 hxmk
        exact ⟨s, by simpa using hs⟩
      set I : Ideal R := Ideal.torsionOf R M x
      have hI_eq_top : I = ⊤ := by
        by_contra hIne
        obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hIne
        haveI : P.IsMaximal := hPmax
        obtain ⟨s, hs⟩ := hx_aux P
        have hsI : (s : R) ∈ I := by
          simpa [I, Ideal.mem_torsionOf_iff] using hs
        exact s.property (hIP hsI)
      have : x = 0 := by
        have : (1 : R) ∈ I := by
          simp [I, hI_eq_top]
        simpa [I, Ideal.mem_torsionOf_iff] using this
      exact hx this
    exact Or.inl this

/-- Torsion-free is a local property for modules over an integral domain (part 2) -/
lemma localization_of_torsion_free {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [NoZeroSMulDivisors R M] : ∀ (I : Ideal R) [I.IsMaximal],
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


/-- Let $M$ be a finitely-generated module over a Dedekind domain.
Prove that $M$ is flat if and\nonly if $M$ is torsion-free. -/
theorem flat_iff_noZeroSMulDivisor {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [IsDedekindDomain R] [Module.Finite R M] :
    Module.Flat R M ↔ NoZeroSMulDivisors R M := by
  constructor
  · intro hF
    have : ∀ (P : Ideal R), [P.IsMaximal] →
        NoZeroSMulDivisors (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
      intro P hP
      set f := LocalizedModule.mkLinearMap P.primeCompl M
      have : Module.Finite
          (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
        exact Module.Finite.of_isLocalizedModule P.primeCompl f
      have : Module.FinitePresentation
          (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
        exact Module.finitePresentation_of_finite
            (Localization.AtPrime P) (LocalizedModule P.primeCompl M)
      have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
        Module.free_of_flat_of_isLocalRing
      exact Module.free_iff_noZeroSMulDivisors.mp this
    exact torsion_free_of_maximal_localizations this
  · intro hN
    have : ∀ (P : Ideal R), [P.IsMaximal] →
        Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
      intro P hP
      set f := LocalizedModule.mkLinearMap P.primeCompl M
      have : Module.Finite
          (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
        exact Module.Finite.of_isLocalizedModule P.primeCompl f
      have : NoZeroSMulDivisors (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
        localization_of_torsion_free P
      exact Module.free_of_finite_type_torsion_free'
          (R := Localization.AtPrime P) (M := LocalizedModule P.primeCompl M)
    have : ∀ (P : Ideal R), [P.IsMaximal] →
        Module.Flat R (LocalizedModule P.primeCompl M) := by
      intro P hP
      have : Module.Flat (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
        infer_instance
      rw [← Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl (LocalizedModule P.primeCompl M)]
      exact this
    apply Module.flat_of_localized_maximal
    exact this
