import Mathlib

/-- If `S` is integral over `R`, then the Krull dimension of `S` is at most that of `R`. -/
lemma ringKrullDim_le1_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  classical
  have hmono :
      StrictMono fun P : PrimeSpectrum S => PrimeSpectrum.comap (algebraMap R S) P := by
    intro P Q hPQ
    obtain ⟨hPQ_le, x, hxQ, hxP⟩ :=
      SetLike.lt_iff_le_and_exists.mp hPQ
    have hx : x ∈ (Q.asIdeal : Set S) \ P.asIdeal := ⟨hxQ, hxP⟩
    have hx_int : IsIntegral R x := Algebra.IsIntegral.isIntegral x
    simpa using
      Ideal.comap_lt_comap_of_integral_mem_sdiff
        (I := P.asIdeal) (J := Q.asIdeal) hPQ_le hx hx_int
  simpa [ringKrullDim] using
    (Order.krullDim_le_of_strictMono
      (fun P : PrimeSpectrum S => PrimeSpectrum.comap (algebraMap R S) P) hmono)

/-- If `f : R →+* S` is integral and injective, then the Krull dimension of `R` is at most that of `S`. -/
lemma ringKrullDim_le2_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R ≤ ringKrullDim S := by
  have hsurj :
      Function.Surjective fun P : PrimeSpectrum S =>
        PrimeSpectrum.comap f P := by
    algebraize [f]
    intro ⟨p, hp⟩
    obtain ⟨Q, -, hQ, rfl⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S)
        (by
          simp [Ideal.comap_bot_of_injective (algebraMap R S) hinj])
    exact ⟨⟨Q, hQ⟩, rfl⟩
  have liftAux :
      ∀ (n : ℕ) (p : LTSeries (PrimeSpectrum R)),
        p.length = n →
          ∃ q : LTSeries (PrimeSpectrum S),
            q.length = p.length ∧
              ∀ i, PrimeSpectrum.comap f (q i) = p i := by
    refine Nat.rec ?base ?step
    · intro p hp
      obtain ⟨Q, hQ⟩ := hsurj p.head
      refine ⟨RelSeries.singleton _ Q, ?_, ?_⟩
      · simp [hp]
      · intro i
        rcases i with ⟨i, hi⟩
        have : i = 0 := Nat.lt_one_iff.mp hi
        subst this
        simp [RelSeries.singleton, hQ]
        rfl
    · intro n ih p hp
      have hp₀ : p.eraseLast.length = n := by
        simp [RelSeries.eraseLast, hp]
      obtain ⟨q, hq_len, hq_spec⟩ := ih (p := p.eraseLast) hp₀
      have hp_ne : p.length ≠ 0 := by simp [hp]
      have hxlt : p.eraseLast.last < p.last := RelSeries.eraseLast_last_rel_last p hp_ne
      have hcast: ((RelSeries.eraseLast p).toFun (Fin.last (RelSeries.eraseLast p).length)).asIdeal =
            ((RelSeries.eraseLast p).toFun (Fin.last q.length)).asIdeal := by
          have : Fin.last (RelSeries.eraseLast p).length = Fin.last q.length := by
            have hcast' (i : ℕ) : i = ((i : Fin (i + 1)) : ℕ) := by refine Eq.symm (Fin.val_cast_of_lt ?_); norm_num
            calc
              Fin.last (RelSeries.eraseLast p).length = (RelSeries.eraseLast p).length := by rw [Fin.natCast_eq_last]
              _ = q.length := congrArg Nat.cast hq_len.symm
              _ = Fin.last q.length := by
                have := hcast' q.length
                rw [Fin.natCast_eq_last] at this
                exact congrArg Nat.cast this
          exact congrArg (PrimeSpectrum.asIdeal.comp (RelSeries.eraseLast p).toFun) this
      have hcomap_last : Ideal.comap f (q.last.asIdeal) = (RelSeries.eraseLast p).last.asIdeal := by
        unfold RelSeries.last
        rw [hcast]
        change ((PrimeSpectrum.comap f) (q.toFun (Fin.last q.length))).asIdeal =
            ((RelSeries.eraseLast p) (Fin.last q.length)).asIdeal
        apply congrArg PrimeSpectrum.asIdeal
        exact hq_spec (Fin.last q.length)
      have hIP : Ideal.comap f (q.last.asIdeal) ≤ p.last.asIdeal := by
        have : ((RelSeries.eraseLast p) (Fin.last (RelSeries.eraseLast p).length)).asIdeal =
            ((RelSeries.eraseLast p).last).asIdeal := by simp
        rw [hcomap_last]
        exact le_of_lt hxlt
      algebraize [f]
      obtain ⟨Q, hQle, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral
          (R := R) (S := S) (P := p.last.asIdeal) (I := q.last.asIdeal) hIP
      have hQle' : q.last ≤ ⟨Q, hQprime⟩ := by
        change q.last.asIdeal ≤ (⟨Q, hQprime⟩ : PrimeSpectrum S).asIdeal
        simpa using hQle
      have hneq : q.last ≠ ⟨Q, hQprime⟩ := by
        intro h
        have := congrArg (PrimeSpectrum.comap f) h
        have hx : p.eraseLast.last ≠ p.last := ne_of_lt hxlt
        have hx' := congrArg PrimeSpectrum.asIdeal this
        unfold RelSeries.last at hx'
        rw [hq_spec (Fin.last _)] at hx'
        change ((RelSeries.eraseLast p) (Fin.last q.length)).asIdeal = Ideal.comap (algebraMap R S) Q at hx'
        rw [hQcomap, ← hcast] at hx'
        change (RelSeries.eraseLast p).last.asIdeal = (RelSeries.last p).asIdeal at hx'
        revert hx'
        exact ne_of_lt hxlt
      have hlt : q.last < ⟨Q, hQprime⟩ := lt_of_le_of_ne hQle' hneq
      let q' := q.snoc ⟨Q, hQprime⟩ hlt
      refine ⟨q', ?_, ?_⟩
      · simp [q', RelSeries.snoc, hq_len, hp]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · apply PrimeSpectrum.ext
          have : q' (Fin.last q'.length) = ⟨Q, hQprime⟩ := by simp [q']
          rw [this]
          change Ideal.comap (algebraMap R S) Q = (p (Fin.last q'.length)).asIdeal
          have : p (Fin.last q'.length) = p.last := by
            unfold RelSeries.last
            apply congrArg p.toFun
            have : q'.length = p.length := by simp [q']; rw [hp, hq_len, hp₀]
            rw [this]
            exact Fin.cast_val_eq_self (Fin.last p.length)
          rw [this]
          exact hQcomap
        · intro j
          have : q' (Fin.castSucc j) = q j := RelSeries.snoc_castSucc q ⟨Q, hQprime⟩ hlt j
          rw [this, hq_spec j]
          have hlt : (j : ℕ) < p.length - 1 + 1 := by
            rw [Nat.sub_one_add_one hp_ne]
            have : (j : ℕ) < q'.length := j.isLt
            have heq : q'.length = p.length := by simp [q']; rw [hp, hq_len, hp₀]
            rw [← heq]; exact this
          have h0 : (RelSeries.eraseLast p) ⟨j, hlt⟩ = p j := by
            simp
            apply congrArg p.toFun
            ext
            rw [Fin.val_mk]
            refine Eq.symm (Fin.val_cast_of_lt ?_)
            have : p.length - 1 + 1 < p.length + 1 := by
              rw [Nat.sub_one_add_one hp_ne]
              apply lt_add_one
            exact lt_trans hlt this
          have : (⟨j, hlt⟩ : Fin (p.length - 1 + 1)) = j := by
            ext
            rw [Fin.val_mk]
            refine Eq.symm (Fin.val_cast_of_lt ?_)
            exact hlt
          have := congrArg (RelSeries.eraseLast p).toFun this
          rw [this] at h0
          exact h0
  have lift :
      ∀ p : LTSeries (PrimeSpectrum R),
        ∃ q : LTSeries (PrimeSpectrum S),
          q.length = p.length ∧
            ∀ i, PrimeSpectrum.comap f (q i) = p i := by
    intro p
    exact liftAux p.length p rfl
  unfold ringKrullDim
  refine iSup_le ?_
  intro p
  obtain ⟨q, hlen, _⟩ := lift p
  refine le_iSup_of_le q ?_
  simp [hlen]

/-- If `f : R →+* S` is integral and injective, then the Krull dimension of `R` is equal to that of `S`. -/
lemma ringKrullDim_eq_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R = ringKrullDim S := by
  algebraize [f]
  rw [le_antisymm_iff]
  constructor
  · exact ringKrullDim_le2_of_isIntegral hf hinj
  · exact ringKrullDim_le1_of_isIntegral

/-- Suppose that a ring $S$ is integral over the image of a ring homomorphism $R \\to S$. Show that
the Krull dimension of $M$ as an $S$-module is the same as the Krull dimension of $M$ as an
$R$-module. -/
theorem ringKrullDim_quot_annihilator_eq {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Algebra R S]
    [Module S M] [Module R M] [IsScalarTower R S M] [Algebra.IsIntegral R S] :
        ringKrullDim (S ⧸ (Module.annihilator S M)) = ringKrullDim (R ⧸ (Module.annihilator R M)) := by
  have hcomap := Module.comap_annihilator (R := S) (M := M) (R₀ := R)
  rw [← hcomap]
  have hint := Algebra.IsIntegral.quotient (R := R) (A := S) (I := (Module.annihilator S M))
  have hint' : (algebraMap (R ⧸ Ideal.comap (algebraMap R S) (Module.annihilator S M)) (S ⧸ Module.annihilator S M)).IsIntegral := by
    unfold RingHom.IsIntegral
    intro x
    have := Algebra.isIntegral_def.mp hint x
    unfold IsIntegral at this
    exact this
  have hinj := Ideal.algebraMap_quotient_injective (R := R) (A := S) (I := (Module.annihilator S M))
  exact (ringKrullDim_eq_of_isIntegral hint' hinj).symm
