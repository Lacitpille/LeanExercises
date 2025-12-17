import Mathlib

lemma two_le_of_one_lt {d : WithBot ℕ∞} (h : 1 < d) :
    2 ≤ d := by
  cases d with
  | bot => simp at h
  | coe d =>
    cases d with
    | top => exact le_top
    | coe n =>
      norm_cast at h ⊢
      norm_cast at h ⊢

lemma one_le_of_zero_lt {d : WithBot ℕ∞} (h : 0 < d) :
    1 ≤ d := by
  cases d with
  | bot => simp at h
  | coe d =>
    cases d with
    | top => exact le_top
    | coe n =>
      norm_cast at h ⊢

lemma hcomap {K : Type} [Field K] (R : Subring K) (I : Ideal R) [I.IsPrime] :
    (IsLocalRing.maximalIdeal (LocalSubring.ofPrime R I).toSubring).comap
    (algebraMap R (LocalSubring.ofPrime R I).toSubring) = I := by
  simpa using IsLocalization.AtPrime.comap_maximalIdeal (LocalSubring.ofPrime R I).toSubring I

lemma aux {K : Type} [Field K] (R : Subring K) (I : Ideal R) [I.IsPrime] :
    IsLocalRing.maximalIdeal (LocalSubring.ofPrime R I).toSubring = ⊥ → I = ⊥ := by
  intro hmax_bot
  have := congrArg
    (fun J =>
      J.comap (algebraMap R (LocalSubring.ofPrime R I).toSubring)) hmax_bot
  dsimp at this
  rw [hcomap] at this
  have hinj₀ : Function.Injective
      (algebraMap R (LocalSubring.ofPrime R I).toSubring) := by
    change Function.Injective
      (Subring.inclusion (LocalSubring.le_ofPrime R I))
    intro x y hxy
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this
  have hinj : Ideal.comap (algebraMap R (LocalSubring.ofPrime R I).toSubring) ⊥ = ⊥ := by
    change Ideal.comap (Subring.inclusion (LocalSubring.le_ofPrime R I)) ⊥ = ⊥
    ext x
    simp
    constructor
    · intro hx
      have := congrArg Subtype.val hx
      exact Subtype.ext this
    · intro hx
      rw [hx]
      simp
  rw [hinj] at this
  exact this


lemma nontop {K : Type} [Field K] (R : Subring K) (I : Ideal R) [I.IsPrime] (hI : I ≠ ⊥) :
        (LocalSubring.ofPrime R I).toSubring ≠ ⊤ := by
  intro htop
  have hmax_bot :
      IsLocalRing.maximalIdeal (LocalSubring.ofPrime R I).toSubring = ⊥ := by
    ext x
    constructor
    · intro hx
      have hnonunit : x ∈ nonunits (LocalSubring.ofPrime R I).toSubring :=
          (IsLocalRing.mem_maximalIdeal x).1 hx
      by_contra hx0
      have hx_nonzero : (x : K) ≠ 0 := by exact_mod_cast hx0
      have hx_inv_mem : ((x : (LocalSubring.ofPrime R I).toSubring) : K)⁻¹
          ∈ (LocalSubring.ofPrime R I).toSubring := by
        have : ((x : K)⁻¹ : K) ∈ (⊤ : Subring K) := by simp
        simp [htop]
      let y : (LocalSubring.ofPrime R I).toSubring := ⟨(x : K)⁻¹, hx_inv_mem⟩
      have hx_unit : IsUnit x := by
        refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
        · ext
          change (x : K) * (x : K)⁻¹ = (1 : K)
          field_simp [hx_nonzero]
        · ext
          change (x : K)⁻¹ * (x : K) = (1 : K)
          field_simp [hx_nonzero]
      exact hnonunit hx_unit
    · intro hx
      exact (IsLocalRing.residue_eq_zero_iff x).mp
          (congrArg (IsLocalRing.residue (LocalSubring.ofPrime R I).toSubring) hx)
  have : I = ⊥ := aux R I hmax_bot
  contradiction

/--If a ring \\( R \\), not a field, is a maximal proper subring of a field \\( K \\),
show \\( R \\) is a valuation ring of Krull dimension 1.-/
theorem exists_toSubring_eq_and_ringKrullDim_eq_one {K : Type} [Field K] (R : Subring K)
    (h : IsCoatom R) (hR : ¬ IsField R) :
        (∃ V : ValuationSubring K, V.toSubring = R) ∧ ringKrullDim R = 1 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have : m ≠ ⊥ := by
    intro h_bot
    have := ne_of_gt (Ideal.bot_lt_of_maximal m hR)
    contradiction
  let L : LocalSubring K := LocalSubring.ofPrime R m
  -- The localization of `R` at a maximal ideal of `R` can not be `K`.
  have L_ne_top : L.toSubring ≠ ⊤ := nontop R m this
  -- Since the localization is a proper subring, it must be equal to `R` by maximality.
  have h_eq : L.toSubring = R :=
      (IsCoatom.le_iff_eq h L_ne_top).mp (LocalSubring.le_ofPrime R m)
  -- `L` is maximal under the domination order.
  have L_max : IsMax L := by
    unfold IsMax
    intro S hS
    have : L = S := by
      have : L.toSubring = S.toSubring := by
        obtain ⟨h', h''⟩ := LocalSubring.le_def.mp hS
        have : S.toSubring ≠ ⊤ := by
          intro htop
          have : IsLocalRing.maximalIdeal L.toSubring = ⊥ := by
            have Sbot : (IsLocalRing.maximalIdeal S.toSubring) = ⊥ := by
              ext x
              constructor
              · intro hx
                have hnonunit : x ∈ nonunits S.toSubring :=
                    (IsLocalRing.mem_maximalIdeal x).1 hx
                by_contra hx0
                have hx_nonzero : (x : K) ≠ 0 := by exact_mod_cast hx0
                have hx_inv_mem :
                    ((x : S.toSubring) : K)⁻¹ ∈ S.toSubring := by
                  have : ((x : K)⁻¹ : K) ∈ (⊤ : Subring K) := by simp
                  simp [htop]
                let y : S.toSubring := ⟨(x : K)⁻¹, hx_inv_mem⟩
                have hx_unit : IsUnit x := by
                  refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
                  · ext
                    change (x : K) * (x : K)⁻¹ = (1 : K)
                    field_simp [hx_nonzero]
                  · ext
                    change (x : K)⁻¹ * (x : K) = (1 : K)
                    field_simp [hx_nonzero]
                exact hnonunit hx_unit
              · intro hx
                exact (IsLocalRing.residue_eq_zero_iff x).mp
                    (congrArg (IsLocalRing.residue S.toSubring) hx)
            refine le_antisymm ?_ bot_le
            intro x hx
            have : ¬ IsUnit x := by
              intro hunit
              rw [← IsLocalRing.not_mem_maximalIdeal] at hunit
              exact hunit hx
            have : (Subring.inclusion h') x = 0 := by
              have : ¬ IsUnit ((Subring.inclusion h') x) := by
                intro hunit
                have : IsUnit x := IsUnit.of_map (Subring.inclusion h') x hunit
                contradiction
              have : (Subring.inclusion h') x ∈ IsLocalRing.maximalIdeal S.toSubring :=
                (IsLocalRing.mem_maximalIdeal ((Subring.inclusion h') x)).2 this
              rw [Sbot] at this
              exact this
            have : x = 0 := by
              have := congrArg Subtype.val this
              exact Subtype.ext this
            exact this
          have : m = ⊥ := aux R m this
          contradiction
        rw [h_eq] at h' ⊢
        exact ((IsCoatom.le_iff_eq h this).mp h').symm
      exact LocalSubring.ext_iff.mpr this
    rw [this]
  obtain ⟨V, hV⟩ := LocalSubring.isMax_iff.mp L_max
  constructor
  · -- The subring `R` is a valuation ring.
    use V
    change V.toLocalSubring.toSubring = R
    rw [hV, h_eq]
  · -- The Krull dimension of `R` is `1`.
    -- First, show it is not `0`.
    have non_zero : ringKrullDim R ≠ 0 := by
      intro h_dim
      have : Order.krullDim (PrimeSpectrum R) ≤ 0 := by
        exact le_of_eq h_dim
      simp_rw [Order.krullDim_nonpos_iff_forall_isMax,
          (PrimeSpectrum.equivSubtype R).forall_congr_left,
          Subtype.forall, PrimeSpectrum.isMax_iff] at this
      have : (⊥ : Ideal R).IsMaximal := this (⊥ : Ideal R) (Ideal.bot_prime)
      obtain ⟨p, hp, h⟩ := Ring.not_isField_iff_exists_prime.mp hR
      have : p = ⊥ := (Ideal.IsMaximal.eq_of_le this h.ne_top bot_le).symm
      contradiction
    -- Next, show it is at most `1`.
    have gt_zero : 0 < ringKrullDim R := by
      have : Nonempty (PrimeSpectrum R) := ⟨⟨⊥, Ideal.bot_prime⟩⟩
      have : 0 ≤ ringKrullDim R := Order.krullDim_nonneg
      exact lt_of_le_of_ne this non_zero.symm
    -- Furthermore, show it is less than or equal to `1`.
    have le_one : ringKrullDim R ≤ 1 := by
      by_contra
      have : 1 < ringKrullDim R := by simp_all
      have h2 : 2 ≤ ringKrullDim R := two_le_of_one_lt this
      have : ∃ (I J : Ideal R), I.IsPrime ∧ J.IsPrime ∧ I ≠ ⊥ ∧ I < J := by
        classical
        obtain ⟨p, hp⟩ :=
          (Order.le_krullDim_iff (α := PrimeSpectrum R) (n := 2)).1 h2
        -- indices 0,1,2 in a length‑2 series
        let x0 : PrimeSpectrum R := p ⟨0, by rw [hp]; norm_num⟩
        let x1 : PrimeSpectrum R := p ⟨1, by rw [hp]; norm_num⟩
        let x2 : PrimeSpectrum R := p ⟨2, by rw [hp]; norm_num⟩
        have h01 : x0 < x1 :=
            p.strictMono (by exact Batteries.compareOfLessAndEq_eq_lt.mp rfl)
        have h12 : x1 < x2 :=
            p.strictMono (by exact Batteries.compareOfLessAndEq_eq_lt.mp rfl)
        -- ideals
        let I : Ideal R := x1.asIdeal
        let J : Ideal R := x2.asIdeal
        refine ⟨I, J, inferInstance, inferInstance, ?_, ?_⟩
        · -- I is nonzero since x0 < x1
          intro hzero
          have : x0 < x1 := h01
          have hx0_le_bot : x0.asIdeal ≤ (⊥ : Ideal R) := by
            have : x0.asIdeal ≤ I := h01.le
            simpa [I, hzero] using this
          have hx0_bot : x0.asIdeal = (⊥ : Ideal R) := le_bot_iff.mp hx0_le_bot
          have hx0x1 : x0 = x1 := PrimeSpectrum.ext (by simp [I, hzero, hx0_bot])
          exact lt_irrefl _ (hx0x1 ▸ h01)
        · -- strict inclusion I < J
          simpa [I, J] using h12
      obtain ⟨I, J, hIp, hJp, hI, hIJ⟩ := this
      have : (LocalSubring.ofPrime R I).toSubring ≠ ⊤ := nontop R I hI
      have hlocalLT : (LocalSubring.ofPrime R J).toSubring <
          (LocalSubring.ofPrime R I).toSubring := by
        have hM : J.primeCompl ≤ I.primeCompl := fun x hx hxI => hx (hIJ.le hxI)
        have hle : (LocalSubring.ofPrime R J).toSubring ≤
            (LocalSubring.ofPrime R I).toSubring := by
          let I_atJ : Ideal (Localization.AtPrime J) :=
              Ideal.map (algebraMap R (Localization.AtPrime J)) I
          have : I_atJ.IsPrime := by
            have disj : Disjoint (J.primeCompl : Set R) I := by
              simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, hIJ.le]
            apply IsLocalization.isPrime_of_isPrime_disjoint J.primeCompl _ I (by simpa) disj
          let f : Localization.AtPrime J →+* Localization.AtPrime I :=
            have : J.primeCompl ≤ Submonoid.comap (RingHom.id R) I.primeCompl := hM
            IsLocalization.map (Localization.AtPrime I) (RingHom.id R) this
          have : f.comp (algebraMap R (Localization.AtPrime J)) =
              algebraMap R (Localization.AtPrime I) := by
            ext x
            simp [f]
          intro x hx
          rcases hx with ⟨a, ha⟩
          apply (Set.mem_range).mpr
          rcases IsLocalization.mk'_surjective J.primeCompl a with ⟨r, s, h0⟩
          have := (IsLocalization.lift_mk'_spec (M := J.primeCompl) (S := Localization.AtPrime J)
              (g := R.subtype) (LocalSubring.ofPrime.proof_5 R J) r x s).mp <| by
            rw [h0, ha]
          let y := IsLocalization.mk' (Localization.AtPrime I) r ⟨s, hM s.prop⟩
          use y
          apply (IsLocalization.lift_mk'_spec (M := I.primeCompl) (S := Localization.AtPrime I)
              (g := R.subtype) (LocalSubring.ofPrime.proof_5 R I) r x ⟨s, hM s.prop⟩).mpr
          rw [this]
        -- if the subrings were equal, comaps of maximal ideals would coincide, forcing I = J
        have hne : (LocalSubring.ofPrime R J).toSubring ≠
            (LocalSubring.ofPrime R I).toSubring := by
          intro heq
          have hmaxeq : Subtype.val '' ((IsLocalRing.maximalIdeal
              (LocalSubring.ofPrime R I).toSubring) :
              Set (LocalSubring.ofPrime R I).toSubring) =
              Subtype.val '' ((IsLocalRing.maximalIdeal
              (LocalSubring.ofPrime R J).toSubring) :
              Set (LocalSubring.ofPrime R J).toSubring) := by
            ext x
            constructor
            · intro hx
              rcases hx with ⟨y, hy, hymax⟩
              simp at hy
              have h1 : x ∈ (LocalSubring.ofPrime R I).toSubring := by
                rw [← hymax]
                exact SetLike.coe_mem y
              have h2 : x ∈ (LocalSubring.ofPrime R J).toSubring := by
                rw [heq]
                exact h1
              have : y = ⟨x, h1⟩ := by
                ext
                exact hymax
              let z : (LocalSubring.ofPrime R J).toSubring := ⟨x, h2⟩
              have : ¬ IsUnit z := by
                intro hunit
                obtain ⟨z', hz'⟩ := hunit.exists_right_inv
                have : IsUnit y := by
                  have hz'' : z'.val ∈ (LocalSubring.ofPrime R I).toSubring := by
                    rw [← heq]
                    exact SetLike.coe_mem z'
                  let w : (LocalSubring.ofPrime R I).toSubring := ⟨z', hz''⟩
                  have : y * w = 1 := by
                    have hcancel : z.val * z'.val = 1 := by
                      change (z * z').val = 1
                      exact congr_arg Subtype.val hz'
                    have : (y * ⟨z', hz''⟩).val = 1 := by
                      change y.val * z' = 1
                      have : y.val = z.val := by
                        rw [hymax]
                      rw [this]
                      exact hcancel
                    exact OneMemClass.coe_eq_one.mp this
                  refine ⟨⟨y, w, this, ?_⟩, rfl⟩
                  rw [mul_comm]
                  exact this
                contradiction
              simp
              use h2
            · intro hx
              rcases hx with ⟨y, hy, hymax⟩
              simp at hy
              have h1 : x ∈ (LocalSubring.ofPrime R J).toSubring := by
                rw [← hymax]
                exact SetLike.coe_mem y
              have h2 : x ∈ (LocalSubring.ofPrime R I).toSubring := by
                rw [← heq]
                exact h1
              have : y = ⟨x, h1⟩ := by
                ext
                exact hymax
              let z : (LocalSubring.ofPrime R I).toSubring := ⟨x, h2⟩
              have : ¬ IsUnit z := by
                intro hunit
                obtain ⟨z', hz'⟩ := hunit.exists_right_inv
                have : IsUnit y := by
                  have hz'' : z'.val ∈ (LocalSubring.ofPrime R J).toSubring := by
                    rw [heq]
                    exact SetLike.coe_mem z'
                  let w : (LocalSubring.ofPrime R J).toSubring := ⟨z', hz''⟩
                  have : y * w = 1 := by
                    have hcancel : z.val * z'.val = 1 := by
                      change (z * z').val = 1
                      exact congr_arg Subtype.val hz'
                    have : (y * ⟨z', hz''⟩).val = 1 := by
                      change y.val * z' = 1
                      have : y.val = z.val := by
                        rw [hymax]
                      rw [this]
                      exact hcancel
                    exact OneMemClass.coe_eq_one.mp this
                  refine ⟨⟨y, w, this, ?_⟩, rfl⟩
                  rw [mul_comm]
                  exact this
                contradiction
              simp
              use h2
          rcases SetLike.exists_of_lt hIJ with ⟨x, hxJ, hxI⟩
          have hxJ' : (algebraMap R (LocalSubring.ofPrime R J).toSubring x).val ∈
              Subtype.val '' ((IsLocalRing.maximalIdeal
              (LocalSubring.ofPrime R J).toSubring) :
              Set (LocalSubring.ofPrime R J).toSubring) := by
            rw [← hcomap R J] at hxJ
            have : algebraMap R (LocalSubring.ofPrime R J).toSubring x ∈
                IsLocalRing.maximalIdeal (LocalSubring.ofPrime R J).toSubring := hxJ
            exact Set.mem_image_of_mem Subtype.val this
          have hxI' : (algebraMap R (LocalSubring.ofPrime R I).toSubring x).val ∉
             Subtype.val '' ((IsLocalRing.maximalIdeal
             (LocalSubring.ofPrime R I).toSubring) :
             Set (LocalSubring.ofPrime R I).toSubring) := by
            rw [← hcomap R I] at hxI
            have : algebraMap R (LocalSubring.ofPrime R I).toSubring x ∉
                IsLocalRing.maximalIdeal (LocalSubring.ofPrime R I).toSubring := hxI
            intro hmem
            rcases hmem with ⟨y, hy, hval⟩
            rw [Subtype.ext hval] at hy
            exact this hy
          rw [hmaxeq] at hxI'
          exact hxI' hxJ'
        exact lt_of_le_of_ne hle hne
      have : R < (LocalSubring.ofPrime R I).toSubring := by
        have : R ≤ (LocalSubring.ofPrime R J).toSubring := LocalSubring.le_ofPrime R J
        exact lt_of_le_of_lt this hlocalLT
      have : ¬ R = (LocalSubring.ofPrime R I).toSubring := ne_of_lt this
      have : (LocalSubring.ofPrime R I).toSubring ≠ ⊤ := nontop R I hI
      have : R = (LocalSubring.ofPrime R I).toSubring :=
          ((IsCoatom.le_iff_eq h this).mp (LocalSubring.le_ofPrime R I)).symm
      contradiction
    -- Finally, conclude the Krull dimension is exactly `1`.
    have eq_one : ringKrullDim R = 1 := by
      apply le_antisymm
      · exact le_one
      · exact one_le_of_zero_lt gt_zero
    exact eq_one
