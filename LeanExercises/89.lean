import Mathlib
set_option maxHeartbeats 1000000
open MvPolynomial TensorProduct

lemma Ideal.comap_map_eq_self_of_faithfullyFlat₀ {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
     [Module.FaithfullyFlat A B] (I : Ideal A) :
    (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
  refine le_antisymm ?_ le_comap_map
  have inj : Function.Injective
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toLinearMap.restrictScalars _ ∘ₗ
        TensorProduct.mk A B (A ⧸ I) 1) := by
    rw [LinearMap.coe_comp]
    exact (AlgEquiv.injective _).comp <| by
      have e1 : Function.Exact (0 : Unit →ₗ[A] A ⧸ I) ((mk A B (A ⧸ I)) 1) ↔
          Function.Injective ((mk A B (A ⧸ I)) 1) := by
        simp [← LinearMap.ker_eq_bot, LinearMap.exact_iff]
      have e2 : Function.Exact (0 : B ⊗[A] Unit →ₗ[A] B ⊗[A] (A ⧸ I))
          (LinearMap.lTensor B (mk A B (A ⧸ I) 1)) ↔
          Function.Injective (LinearMap.lTensor B (mk A B (A ⧸ I) 1)) := by
        simp [← LinearMap.ker_eq_bot, LinearMap.exact_iff]
      rw [← e1]
      apply Module.FaithfullyFlat.lTensor_reflects_exact A B
      simp [e2]
      have : (LinearMap.lTensor B <| TensorProduct.mk A B _ 1) =
          (TensorProduct.leftComm A B B _).symm.comp (TensorProduct.mk A B (B ⊗[A] (A ⧸ I)) 1) := by
        apply TensorProduct.ext'
        intro x y
        simp
      rw [this, LinearMap.coe_comp, LinearEquiv.coe_coe, EmbeddingLike.comp_injective]
      apply Function.RightInverse.injective (g := LinearMap.liftBaseChange B LinearMap.id)
      intro m
      simp
  intro x hx
  rw [Ideal.mem_comap] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  apply inj
  have : ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toLinearMap.restrictScalars _ ∘ₗ
      TensorProduct.mk A B (A ⧸ I) 1) x = 0 := by
    simp [← Algebra.algebraMap_eq_smul_one, hx]
  simp [this]

lemma Module.FaithfullyFlat.of_flat_of_isLocalHom₀
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Module.Flat A B]
    [IsLocalHom (algebraMap A B)] : Module.FaithfullyFlat A B := by
  refine ⟨fun m hm ↦ ?_⟩
  rw [Ideal.smul_top_eq_map, IsLocalRing.eq_maximalIdeal hm]
  by_contra eqt
  have : Submodule.restrictScalars A (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)) ≤
      Submodule.restrictScalars A (IsLocalRing.maximalIdeal B) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A B)).out 0 2).mp ‹_›
  rw [eqt, top_le_iff, Submodule.restrictScalars_eq_top_iff] at this
  exact Ideal.IsPrime.ne_top' this

lemma PrimeSpectrum.specComap_surjective_of_faithfullyFlat₀ {A : Type u_1} {B : Type u_2}
    [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] :
    Function.Surjective (algebraMap A B).specComap := by
  intro p
  have := Ideal.comap_map_eq_self_of_faithfullyFlat₀ (A := A) (B := B) p.asIdeal
  rw [Ideal.comap_map_eq_self_iff_of_isPrime] at this
  obtain ⟨q, hq, hq_comap⟩ := this
  use ⟨q, hq⟩
  exact PrimeSpectrum.ext hq_comap

lemma GoingDown_of_flat  {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {p : Ideal R} [p.IsPrime] (Q : Ideal S) [Q.IsPrime] :
    p < Ideal.under R Q → ∃ P ≤ Q, P.IsPrime ∧ P.LiesOver p := by
  have H : ∀ (P : Ideal S) [P.IsPrime], Function.Surjective
      (Localization.localRingHom (P.under R) P (algebraMap R S) rfl).specComap := by
    intro P hP
    letI : Algebra (Localization.AtPrime (P.under R)) (Localization.AtPrime P) :=
      (Localization.localRingHom (P.under R) P (algebraMap R S) rfl).toAlgebra
    letI : IsLocalHom (algebraMap (Localization.AtPrime (P.under R)) (Localization.AtPrime P)) := by
      change IsLocalHom (Localization.localRingHom (P.under R) P (algebraMap R S) rfl)
      infer_instance
    have : Module.Flat (Localization.AtPrime (P.under R)) (Localization.AtPrime P) := by
      have : IsScalarTower R (Localization.AtPrime (P.under R)) (Localization.AtPrime P) :=
        IsScalarTower.of_algebraMap_eq' <| by
          rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_eq R S (Localization.AtPrime P)]
          have : (P.under R).primeCompl ≤ Submonoid.comap (algebraMap R S) P.primeCompl := by
            intro r hr
            change algebraMap R S r ∉ P
            intro hmem
            have hr' : r ∈ (P.under R) := by
              simp
              exact hmem
            have hr'' : r ∉ (P.under R) := hr
            exact hr'' hr'
          rw [← IsLocalization.map_comp (R := R) (M := (P.under R).primeCompl) (S := Localization.AtPrime (P.under R))
            (P := S) (g := algebraMap R S) (T := P.primeCompl) (Q := Localization.AtPrime P) this]
          rfl
      have : Module.Flat S (Localization.AtPrime P) := by
        exact Localization.flat P.primeCompl
      have : Module.Flat R (Localization.AtPrime P) := by
        exact Module.Flat.trans R S (Localization.AtPrime P)
      rw [Module.flat_iff_of_isLocalization (Localization.AtPrime (P.under R)) (P.under R).primeCompl (Localization.AtPrime P)]
      exact this
    have : Module.FaithfullyFlat (Localization.AtPrime (P.under R)) (Localization.AtPrime P) := by
      exact Module.FaithfullyFlat.of_flat_of_isLocalHom₀
    apply PrimeSpectrum.specComap_surjective_of_faithfullyFlat₀
  intro hlt
  let pl : Ideal (Localization.AtPrime <| Q.under R) := p.map (algebraMap R _)
  have disj : Disjoint ((Q.under R).primeCompl : Set R) p := by
    simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left]
    exact le_of_lt hlt
  have : pl.IsPrime := by
    apply IsLocalization.isPrime_of_isPrime_disjoint (Q.under R).primeCompl _ p (by simpa) disj
  obtain ⟨⟨Pl, _⟩, hl⟩ := H Q ⟨pl, inferInstance⟩
  refine ⟨Pl.under S, ?_, Ideal.IsPrime.under S Pl, ⟨?_⟩⟩
  · exact (IsLocalization.AtPrime.orderIsoOfPrime _ Q ⟨Pl, inferInstance⟩).2.2
  · letI : Algebra (Localization.AtPrime (Q.under R)) (Localization.AtPrime Q) :=
      (Localization.localRingHom (Q.under R) Q (algebraMap R S) rfl).toAlgebra
    have : algebraMap R (Localization.AtPrime Q) =
        (Localization.localRingHom (Q.under R) Q (algebraMap R S) rfl).comp
          (algebraMap R (Localization.AtPrime (Q.under R))) := by
      rw [IsScalarTower.algebraMap_eq R S (Localization.AtPrime Q)]
      have : (Q.under R).primeCompl ≤ Submonoid.comap (algebraMap R S) Q.primeCompl := by
        intro r hr
        change algebraMap R S r ∉ Q
        intro hmem
        have hr' : r ∈ (Q.under R) := by
          exact hmem
        have hr'' : r ∉ (Q.under R) := hr
        exact hr'' hr'
      rw [← IsLocalization.map_comp (R := R) (M := (Q.under R).primeCompl) (S := Localization.AtPrime (Q.under R))
          (P := S) (g := algebraMap R S) (T := Q.primeCompl) (Q := Localization.AtPrime Q) this]
      rfl
    replace hl : Pl.under _ = pl := by
      simp [Ideal.under]
      simp at hl
      exact hl
    simp [Ideal.under]
    rw [this, ← Ideal.comap_comap]
    change p =
      Ideal.comap (algebraMap R (Localization.AtPrime (Ideal.under R Q)))
      (Ideal.comap  (algebraMap (Localization.AtPrime (Ideal.comap (algebraMap R S) Q)) (Localization.AtPrime Q)) Pl)
    simp [Ideal.under] at hl
    rw [hl]
    simp [pl]
    rw [IsLocalization.comap_map_of_isPrime_disjoint (Q.under R).primeCompl
      (Localization.AtPrime (Q.under R)) p (by simpa) disj]

lemma Order.height_eq_krullDim_Iic₀ {α : Type u_1} [Preorder α] (x : α) :
    (height x : ℕ∞) = krullDim (Set.Iic x) := by
  rw [← height_top_eq_krullDim, height, height, WithBot.coe_inj]
  apply le_antisymm
  · apply iSup_le; intro p; apply iSup_le; intro hp
    let q := LTSeries.mk p.length (fun i ↦ (⟨p.toFun i, le_trans (p.monotone (Fin.le_last _)) hp⟩
     : Set.Iic x)) (fun _ _ h ↦ p.strictMono h)
    simp only [le_top, iSup_pos, ge_iff_le]
    exact le_iSup (fun p ↦ (p.length : ℕ∞)) q
  · apply iSup_le; intro p; apply iSup_le; intro _
    have mono : StrictMono (fun (y : Set.Iic x) ↦ y.1) := fun _ _ h ↦ h
    rw [← LTSeries.map_length p (fun x ↦ x.1) mono, ]
    refine le_iSup₂ (f := fun p hp ↦ (p.length : ℕ∞)) (p.map (fun x ↦ x.1) mono) ?_
    exact (p.toFun (Fin.last p.length)).2

lemma IsLocalization.primeHeight_comap₀ {R : Type u_1} [CommRing R] (S : Submonoid R)
    {A : Type u_2} [CommRing A] [Algebra R A] [IsLocalization S A] (J : Ideal A) [J.IsPrime] :
    (Ideal.comap (algebraMap R A) J).primeHeight = J.primeHeight := by
  rw [eq_comm, Ideal.primeHeight, Ideal.primeHeight, ← WithBot.coe_inj,
    Order.height_eq_krullDim_Iic₀, Order.height_eq_krullDim_Iic₀]
  let e := IsLocalization.orderIsoOfPrime S A
  have H (p : Ideal R) (hp : p ≤ J.comap (algebraMap R A)) : Disjoint (S : Set R) p :=
    Set.disjoint_of_subset_right hp (e ⟨_, ‹J.IsPrime›⟩).2.2
  exact Order.krullDim_eq_of_orderIso
    { toFun I := ⟨⟨I.1.1.comap (algebraMap R A), (e ⟨_, I.1.2⟩).2.1⟩, Ideal.comap_mono I.2⟩
      invFun I := ⟨⟨_, (e.symm ⟨_, I.1.2, H _ I.2⟩).2⟩, Ideal.map_le_iff_le_comap.mpr I.2⟩
      left_inv I := Subtype.ext <| PrimeSpectrum.ext_iff.mpr <|
        congrArg (fun I ↦ I.1) (e.left_inv ⟨_, I.1.2⟩)
      right_inv I := Subtype.ext <| PrimeSpectrum.ext_iff.mpr <|
        congrArg (fun I ↦ I.1) (e.right_inv ⟨_, I.1.2, H _ I.2⟩)
      map_rel_iff' {I₁ I₂} := @RelIso.map_rel_iff _ _ _ _ e ⟨_, I₁.1.2⟩ ⟨_, I₂.1.2⟩ }

lemma IsLocalization.AtPrime.ringKrullDim_eq_height₀ {R : Type u_1} [CommRing R] (I : Ideal R) [I.IsPrime]
    (A : Type u_2) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A I] :
    ringKrullDim A = I.primeHeight := by
  have := IsLocalization.AtPrime.isLocalRing A I
  have h1 : (IsLocalRing.maximalIdeal A).primeHeight = ringKrullDim A := by
    letI : OrderTop (PrimeSpectrum A) :=
      {top := IsLocalRing.closedPoint A, le_top := fun _ ↦ IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top'}
    rw [ringKrullDim, Ideal.primeHeight, ← Order.height_top_eq_krullDim]
    rfl
  rw [← h1, ← IsLocalization.primeHeight_comap₀ I.primeCompl, WithBot.coe_inj]
  simp [← Ideal.height_eq_primeHeight, IsLocalization.AtPrime.comap_maximalIdeal A I]

lemma RelSeries.cons_self_tail₀ {α : Type u_1} {r : Rel α α} {p : RelSeries r} (hp : p.length ≠ 0) :
    (p.tail hp).cons p.head (p.3 ⟨0, Nat.zero_lt_of_ne_zero hp⟩) = p := by
  ext n
  · simp
    exact Nat.succ_pred_eq_of_ne_zero hp
  · simp [RelSeries.cons, RelSeries.append, Fin.append, Fin.addCases]
    by_cases h : n = 0
    · rw [h]
      simp
      rfl
    · have : n.val ≠ 0 := by
        intro hval
        apply h
        ext
        exact hval
      simp [this, Fin.tail]
      apply congrArg p.toFun
      ext
      simp
      exact Nat.succ_pred_eq_of_ne_zero this

def RelSeries.inductionOn₀ {α : Type*} {r : _} (motive : RelSeries r → Sort*)
    (singleton : (x : α) → motive (RelSeries.singleton r x))
    (cons : (p : RelSeries r) → (x : α) → (hx : r x p.head) → (hp : motive p) →
      motive (p.cons x hx)) (p : RelSeries r) :
    motive p := by
  let this {n : ℕ} (heq : p.length = n) : motive p := by
    induction n generalizing p with
    | zero =>
      convert singleton p.head
      ext n
      · exact heq
      rcases n with ⟨n, hn⟩
      have : n = 0 := by
        rw [heq] at hn
        simpa using hn
      subst this
      rfl
    | succ d hd =>
      have lq := p.tail_length (heq ▸ d.zero_ne_add_one.symm)
      nth_rw 3 [heq] at lq
      convert cons (p.tail (heq ▸ d.zero_ne_add_one.symm)) p.head
        (p.3 ⟨0, heq ▸ d.zero_lt_succ⟩) (hd _ lq)
      exact (RelSeries.cons_self_tail₀ (heq ▸ d.zero_ne_add_one.symm)).symm

  exact this rfl

lemma RelSeries.cons_cast_succ₀ {α : Type u_1} {r : Rel α α} (s : RelSeries r) (a : α)
    (h : r a s.head) (i : Fin (s.length + 1)) :
    (s.cons a h) (.cast (by simp) (.succ i)) = s i := by
  dsimp [cons]
  convert append_apply_right (singleton r a) s h i
  ext1
  dsimp
  let j := i.val
  have : j + 1 = ((j : Fin (0 + s.length + 1 + 1)) + 1).val := by
    have : (j : Fin (0 + s.length + 1 + 1)) + 1 = ↑(j + 1):= by simp
    rw [this]
    have : j + 1 < 0 + s.length + 1 + 1 := by
      simp
      exact i.prop
    exact Eq.symm (Fin.val_cast_of_lt this)
  simpa using this

lemma ringKrullDim_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  let f := algebraMap R S
  have hsurj : Function.Surjective f.specComap := PrimeSpectrum.specComap_surjective_of_faithfullyFlat₀
  have lift :
      ∀ p : LTSeries (PrimeSpectrum R),
        ∃ q : LTSeries (PrimeSpectrum S),
          q.length = p.length ∧
            ∀ (i : ℕ) (hi : i < p.length + 1), PrimeSpectrum.comap f (q i) = p i := by
    intro p
    apply RelSeries.inductionOn₀ (fun p => ∃ q : LTSeries (PrimeSpectrum S), q.length = p.length ∧ ∀ (i : ℕ) (hi : i < p.length + 1), PrimeSpectrum.comap f (q i) = p i)
    · intro x
      obtain ⟨Q, hQ⟩ := hsurj x
      refine ⟨RelSeries.singleton _ Q, ?_, ?_⟩
      · simp
      · intro i hi
        have : i = 0 := by simpa using hi
        subst this
        simp [RelSeries.singleton, hQ]
        exact hQ
    · intro p x hx H
      obtain ⟨q, hq_len, hq_spec⟩ := H
      have hxlt : x < PrimeSpectrum.comap f (q.head) := by
        change x < (PrimeSpectrum.comap f) (q 0)
        have := hq_spec 0 (by simp)
        simp at this
        rw [this]
        exact hx
      obtain ⟨X, Xle, hX, hX_spec⟩ :=
        GoingDown_of_flat (p := x.asIdeal) q.head.asIdeal hxlt
      have hlt : X < q.head.asIdeal := by
        have : X ≠ q.head.asIdeal := by
          intro heq
          have : x = (PrimeSpectrum.comap f) q.head := by
            have : x.asIdeal = ((PrimeSpectrum.comap f) (q.head)).asIdeal := by
              rw [hX_spec.over, heq]
              rfl
            exact PrimeSpectrum.ext this
          rw [← this] at hxlt
          exact LT.lt.false hxlt
        exact lt_of_le_of_ne Xle this
      use q.cons ⟨X, hX⟩ hlt
      simp
      constructor
      · exact hq_len
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          change (PrimeSpectrum.comap f) ((RelSeries.cons q ⟨X, hX⟩ hlt).head) = (p.cons x hx).head
          simp
          exact PrimeSpectrum.ext hX_spec.over.symm
        · have hq' : i - 1 < q.length + 1 := by
            letI : NeZero i := ⟨hi0⟩
            have : 1 ≤ i := NeZero.one_le
            rw [hq_len]
            exact Nat.sub_lt_sub_right this hi
          have hp' : i - 1 < p.length + 1 := by
            rw [← hq_len]
            exact hq'
          have htail_q : (q.cons ⟨X, hX⟩ hlt) i = q (⟨(i - 1), hq'⟩  : Fin (q.length + 1)) := by
            rw [← RelSeries.cons_cast_succ₀ q ⟨X, hX⟩ hlt ⟨(i - 1), hq'⟩]
            apply congrArg (RelSeries.cons q { asIdeal := X, isPrime := hX } hlt).toFun
            have : .succ (⟨(i - 1), hq'⟩  : Fin (q.length + 1)) = (i : Fin (q.length + 1 + 1)) := by
              ext
              simp
              have : i - 1 + 1 = i := Nat.succ_pred_eq_of_ne_zero hi0
              rw [this]
              symm
              have : i < q.length + 1 + 1 := by
                rw [hq_len]
                exact hi
              exact Nat.mod_eq_of_lt this
            rw [this]
            ext
            simp
          have htail_p : (p.cons x hx) i = p (⟨(i - 1), hp'⟩ : Fin (p.length + 1)) := by
            rw [← RelSeries.cons_cast_succ₀ p x hx ⟨(i - 1), hp'⟩]
            apply congrArg (p.cons x hx).toFun
            have : .succ (⟨(i - 1), hp'⟩ : Fin (p.length + 1)) = (i : Fin (p.length + 1 + 1)) := by
              ext
              simp
              have : i - 1 + 1 = i := Nat.succ_pred_eq_of_ne_zero hi0
              rw [this]
              symm
              have : i < p.length + 1 + 1 := by
                exact hi
              exact Nat.mod_eq_of_lt this
            rw [this]
            ext
            simp
          rw [htail_q, htail_p]
          have htail := hq_spec (i - 1) <| by
            rw [← hq_len]
            exact hq'
          have hcoeq : ↑(i - 1) = (⟨i - 1, hq'⟩ : Fin (q.length + 1)) := by
            ext
            simp
            exact hq'
          have hcoep : ↑(i - 1) = (⟨i - 1, hp'⟩ : Fin (p.length + 1)) := by
            ext
            simp
            exact hp'
          rw [hcoeq, hcoep] at htail
          exact htail
  unfold ringKrullDim
  refine iSup_le ?_
  intro p
  obtain ⟨q, hlen, _⟩ := lift p
  refine le_iSup_of_le q ?_
  simp [hlen]

/--Let \\( K \\) be a field and \\( L \\) an extension field of \\( K \\). If \\( P \\) is a prime ideal of
\\( L[X_1, \\dots, X_n] \\) and \\( \\mathfrak{p} = P \\cap K[X_1, \\dots, X_n] \\), then \\(
\\operatorname{ht}(P) \\geq \\operatorname{ht}(\\mathfrak{p}) \\).-/
theorem primeHeight_le_of_comap_eq {K L : Type} (n : ℕ) [Field K] [Field L] [Algebra K L]
    (P : Ideal (MvPolynomial (Fin n) L)) (p : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime]
    [p.IsPrime] (h : P.comap (MvPolynomial.map (algebraMap K L)) = p) :
    p.primeHeight ≤ P.primeHeight := by

  letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) := (MvPolynomial.map (algebraMap K L)).toAlgebra
  have e : ((MvPolynomial (Fin n) K) ⊗[K] L) ≃ₗ[(MvPolynomial (Fin n) K)] MvPolynomial (Fin n) L := by
    let e := (MvPolynomial.scalarRTensorAlgEquiv (R := K) (N := L) (σ := Fin n)).toLinearEquiv
    have e_apply (p : MvPolynomial (Fin n) K) (y : L) :
        e (p ⊗ₜ[K] y) = MvPolynomial.map (algebraMap K L) p * C y := by
      ext m
      simp [e, MvPolynomial.scalarRTensorAlgEquiv, coeff_map, Algebra.smul_def, coeff_C_mul, mul_comm]
    refine
      { toFun := e.toFun, map_add' := e.map_add, map_smul' := ?_,
        invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv }
    intro a
    apply MvPolynomial.induction_on a
    · intro a x; simp
      have hsmul : a • (1 : MvPolynomial (Fin n) K) = C a := by simp [Algebra.smul_def]
      have : (C a : MvPolynomial (Fin n) K) • (x : MvPolynomial (Fin n) K ⊗[K] L) = a • x := by
        rw [← hsmul, smul_assoc]
        simp
      rw [this, e.map_smul, Algebra.smul_def a (e x), Algebra.smul_def (C a) (e x)]
      change C ((algebraMap K L) a) * e x = MvPolynomial.map (algebraMap K L) (C a) * e x
      rw [MvPolynomial.map_C]
    · intro p q hp hq
      simp at hp hq ⊢
      intro x
      calc
        e ((p + q) • x) = e (p • x + q • x) := by rw [add_smul]
        _ = e (p • x) + e (q • x) := by rw [e.map_add]
        _ = p • e x + q • e x := by rw [hp, hq]
        _ = (p + q) • e x := by rw [add_smul]
    · intro p m hp
      simp at hp ⊢
      intro x
      have hXm : MvPolynomial.map (algebraMap K L) (X m) = X m := map_X (algebraMap K L) m
      have hsmul_Xm : (X m : MvPolynomial (Fin n) K) • e x = (X m : MvPolynomial (Fin n) L) * e x := by
        rw [← hXm]
        exact Algebra.smul_def (X m) (e x)
      have : e ((X m : MvPolynomial (Fin n) K) • x) = (X m : MvPolynomial (Fin n) L) *  e x := by
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · simp
        · intro p y
          have : (X m : MvPolynomial (Fin n) K) • p ⊗ₜ[K] y = (X m * p) ⊗ₜ[K] y := by
            rw [Algebra.smul_def (X m : MvPolynomial (Fin n) K) (p ⊗ₜ[K] y)]
            simp
          rw [this]
          simp [e_apply]
          rw [← hXm, mul_assoc]
        · intro x y hx hy
          rw [smul_add, e.map_add, hx, hy, ← mul_add, ← e.map_add]
      rw [mul_smul, hp, this, ← hsmul_Xm, smul_smul]
  have hFlat : Module.Flat (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) := by
    have : Module.Flat (MvPolynomial (Fin n) K) ((MvPolynomial (Fin n) K) ⊗[K] L) := by infer_instance
    simpa using
        (Module.Flat.of_linearEquiv (R := MvPolynomial (Fin n) K)
        (M := (MvPolynomial (Fin n) K) ⊗[K] L)
        (N := MvPolynomial (Fin n) L) e.symm)
  have : (p.primeHeight : WithBot ℕ∞) ≤ (P.primeHeight : WithBot ℕ∞) := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height₀ p (Localization.AtPrime p),
        ← IsLocalization.AtPrime.ringKrullDim_eq_height₀ P (Localization.AtPrime P)]
    letI : Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
      (Localization.localRingHom p P (MvPolynomial.map (algebraMap K L)) h.symm).toAlgebra
    letI : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) := by
      have : IsScalarTower (MvPolynomial (Fin n) K) (Localization.AtPrime p) (Localization.AtPrime P) :=
        IsScalarTower.of_algebraMap_eq' <| by
          rw [RingHom.algebraMap_toAlgebra,
            IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) (Localization.AtPrime P)]
          have : p.primeCompl ≤ Submonoid.comap (MvPolynomial.map (algebraMap K L)) P.primeCompl := by
            intro r hr
            change (MvPolynomial.map (algebraMap K L)) r ∉ P
            intro hmem
            have hr' : r ∈ p := by
              rw [← h]
              simp
              exact hmem
            have hr'' : r ∉ p := hr
            exact hr'' hr'
          simp
          rw [← IsLocalization.map_comp (R := MvPolynomial (Fin n) K)
            (M := p.primeCompl) (S := Localization.AtPrime p) (P := MvPolynomial (Fin n) L)
            (g := MvPolynomial.map (algebraMap K L)) (T := P.primeCompl)
            (Q := Localization.AtPrime P) this]
          rfl
      have : Module.Flat (MvPolynomial (Fin n) L) (Localization.AtPrime P) := by
        exact Localization.flat P.primeCompl
      have : Module.Flat (MvPolynomial (Fin n) K) (Localization.AtPrime P) := by
        exact Module.Flat.trans (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) (Localization.AtPrime P)
      rw [Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl (Localization.AtPrime P)]
      exact this
    letI : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) := by
      change IsLocalHom (Localization.localRingHom p P (MvPolynomial.map (algebraMap K L)) h.symm)
      infer_instance
    letI : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime P) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom₀
    exact ringKrullDim_le
  simpa using this
