import Mathlib

/--
Let \\( R' / R \\) be an integral extension of rings. Show that \\( \\text{rad}(R) = \\text{rad}(R') \\cap R \\),
where $\\text{rad}(R)$ denotes the nilpotent radical of $R$.
-/

theorem nilpotent_eq_contraction_nilpotent_of_integral (R R' : Type) [CommRing R] [CommRing R']
    {f : R →+* R'} (hf : f.IsIntegral) (hinj : Function.Injective f) :
        nilradical R = Ideal.comap f (nilradical R') := by
  rw [nilradical_eq_sInf R, nilradical_eq_sInf R']
  have hsurj : Function.Surjective fun P : PrimeSpectrum R' => PrimeSpectrum.comap f P := by
    algebraize [f]
    intro ⟨p, hp⟩
    have : Ideal.comap (algebraMap R R') ⊥ ≤ p := by
      change Ideal.comap f ⊥ ≤ p
      simp [Ideal.comap_bot_of_injective f hinj]
    obtain ⟨Q, _, hQ, rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal R') this
    exact ⟨⟨Q, hQ⟩, rfl⟩
  have h1 : Ideal.comap f (sInf {J | J.IsPrime}) = ⨅ J ∈ {J : Ideal R' | J.IsPrime}, Ideal.comap f J :=
    Ideal.comap_sInf f {J : Ideal R' | J.IsPrime}
  have h2 : sInf {J : Ideal R | J.IsPrime} = ⨅ J ∈ {J : Ideal R | J.IsPrime}, J :=
    by simp [sInf_eq_iInf]
  rw [h1, h2]
  ext x
  simp
  constructor
  · intro hx i hi
    exact hx (Ideal.comap f i) (Ideal.comap_isPrime f i)
  · intro hx i hi
    have : ∃ (j : Ideal R'), j.IsPrime ∧ Ideal.comap f j = i := by
      obtain ⟨j, hj⟩ := hsurj ⟨i, hi⟩
      use j.1
      constructor
      · exact j.2
      · exact congrArg PrimeSpectrum.asIdeal hj
    obtain ⟨j, hj⟩ := this
    rw [← hj.2]
    exact hx j hj.1
