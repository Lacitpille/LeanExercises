import Mathlib

noncomputable section

open Classical MulAction Polynomial

/-- Let `K` denote the finite field `𝔽₃` -/
abbrev K := ZMod 3
/-- Let `L` denote the finite field `𝔽₂₇` -/
abbrev L := GaloisField 3 3

instance : Fintype L := Fintype.ofFinite L

/-- Let `frob` be the Frobenius automorphism on `L`. -/
noncomputable def frob : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (R := K) (f := frobeniusEquiv L 3)
    (by
      intro x
      calc
        (frobeniusEquiv L 3) ((algebraMap K L) x) = (algebraMap K L x) ^ 3 := rfl
        _ = (algebraMap K L) (x ^ 3) := by simpa using (map_pow (algebraMap K L) x 3).symm
        _ = (algebraMap K L) x := congrArg (algebraMap K L) (by simp : (x : K) ^ 3 = x))

/-- For any `x : L`, we have `frob x = x ^ 3`. -/
@[simp] lemma frob_apply (x : L) : frob x = x ^ 3 := rfl

/-- `L` is of cardinality `27`. -/
lemma card_L : Fintype.card L = 27 := by simpa using GaloisField.card 3 3 (by decide : 3 ≠ 0)

/-- The number of points fixed by `frob` is `3`. -/
lemma card_fix_frob : Fintype.card (fixedBy L frob) = 3 := by
  let S : Finset L := {0, 1, -1}
  -- since the fixed point set of `frob` is precisely `S = {0, 1, -1}`
  have fixed_frob_eq : fixedBy L frob = S := by
    ext x; unfold fixedBy; simp
    constructor
    · intro hx
      -- `x` is fixed by `frob` implies `x ^ 3 = x`
      have hx' : x ^ 3 = x := by simpa [frob] using hx
      -- which implies `x * (x - 1) * (x + 1) = 0`
      have hx'' : x * (x - 1) * (x + 1) = 0 := by
        -- by factorization
        have : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
        simpa [hx', this]
      rw [mul_assoc] at hx''
      -- which further implies `x = 0 ∨ x = 1 ∨ x = - 1`, i.e. `x ∈ S`.
      rcases mul_eq_zero.mp hx'' with hx_zero | hx_prod
      · simp [S]; left; exact hx_zero
      · rcases mul_eq_zero.mp hx_prod with hx_sub | hx_add
        · simp [S]; right; left; exact sub_eq_zero.mp hx_sub
        · simp [S]; right; right; exact (add_eq_zero_iff_eq_neg.mp hx_add)
    · intro hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      revert hx; rintro (rfl | rfl | rfl)
      all_goals norm_num
  -- and the set `{0, 1, -1} ⊆ L` is of cardinality `3`.
  have hS_card : S.card = 3 := by
    simp [S]; apply Finset.card_pair
    -- where we need `2 < 3` to see that `-1 ≠ 1` in `K = ℤ/3ℤ`
    have : Fact (2 < 3) := by decide
    exact ne_comm.mp (CharP.neg_one_ne_one L 3)
  simpa [fixed_frob_eq] using hS_card

/-- The number of points fixed by the identity map is `27`. -/
lemma card_fix_id : Fintype.card (fixedBy L (1 : L ≃ₐ[K] L)) = 27 := by
  let e : fixedBy L (1 : L ≃ₐ[K] L) ≃ L := Equiv.subtypeUnivEquiv fun x => by simp
  -- since the identity map fixes all points in `L`
  have hcard : Fintype.card (fixedBy L (1 : L ≃ₐ[K] L)) = Fintype.card L := Fintype.card_congr e
  -- and the cardinality of `L` is `27`
  simpa [card_L] using hcard

/-- The number of points fixed by the squre of `frob` is `3`. -/
lemma card_fix_frob_sq : Fintype.card (fixedBy L (frob ^ 2)) = 3 := by
  -- the squre of `frob` is the inverse of `frob`
  have hf : (frob ^ 2 : L ≃ₐ[K] L) = frob⁻¹ := by
    -- since we have `frob ^ 3 * frob⁻¹ = frob⁻¹`
    have := congrArg (fun g : L ≃ₐ[K] L => g * frob⁻¹) <| by
      -- by the fact that `frob ^ 3 = 1`
      have : frob ^ 3 = 1 := by
        ext x; simp [pow_three, ← mul_assoc]; simp [← pow_two, ← pow_succ]
        simpa [card_L] using FiniteField.pow_card x
      exact this
    simpa [pow_succ, pow_two, mul_assoc] using this
  -- hence `frob ^ 2` and `frob` share the same fixing point set
  have hset : fixedBy L (frob ^ 2) = fixedBy L frob := by
    ext x; constructor
    · intro hx
      -- we have `frob⁻¹ x = x ` since it is fixed by `frob ^ 2`
      have hx' : frob⁻¹ x = x := by simpa [← hf]
      -- hence we have `frob (frob⁻¹ x) = frob x` by applying `frob` on both sides
      have hx'' : frob (frob⁻¹ x) = frob x := congrArg frob hx'
      simpa [← AlgEquiv.mul_apply frob frob⁻¹ x] using hx''.symm
    · intro hx
      -- we have `frob x = x` since it is fixed by `frob`
      have : frob x = x := hx
      -- hence we have `frob⁻¹ (frob x) = frob⁻¹ x` by applying `frob⁻¹` on both sides
      have hx'' := congrArg (frob⁻¹ : L ≃ₐ[K] L) this
      rw [← AlgEquiv.mul_apply frob⁻¹ frob x, inv_mul_cancel, AlgEquiv.one_apply, ← hf] at hx''
      simpa using hx''.symm
  rw [congrArg (fun (T : Set L) => Fintype.card T) hset]
  exact card_fix_frob

/-- The identity map is different from `frob`. -/
lemma id_ne_frob : (1 : L ≃ₐ[K] L) ≠ frob := by
  -- since their fixing point set have different cardinalities
  have hcard_fix_ne : Fintype.card (fixedBy L (1 : L ≃ₐ[K] L)) ≠ Fintype.card (fixedBy L frob) := by
    rw [card_fix_id, card_fix_frob]; norm_num
  intro h; apply hcard_fix_ne; simp [h]

/-- The identity map is different from `frob ^ 2`. -/
lemma id_ne_frob_sq : 1 ≠ frob ^ 2 := by
  intro h
  -- suppose not, we have `x ^ 9 - x = 0` for any `x : L`
  have aux (x : L) : x ^ 9 - x = 0 := by
    -- by applying on `x` on both sides of `h`
    have := DFunLike.congr_fun h x
    simp [pow_two] at this; apply sub_eq_zero.mpr; simpa [← pow_mul, ← Nat.pow_two] using this.symm
  -- note the degree of the polynoimal `X ^ 9 - X : L[X]` is `9`, which means the polynomial is non-zero
  have hdeg : natDegree (X ^ 9 - X : L[X]) = 9 := by compute_degree!
  -- we see that the cardinality of `L` must be less than or equal to `9`
  have := card_le_degree_of_subset_roots (R := L) (p := X ^ 9 - X) (Z := Finset.univ) fun x _ ↦ by
    simp; constructor
      -- since all elements of `L` are killed by this non-zero polynomial of degree `9`
    · have : 0 < natDegree (X ^ 9 - X : L[X]) := by rw [hdeg]; norm_num
      exact ne_zero_of_natDegree_gt this
    · simpa using (aux x)
  rw [hdeg] at this
  -- but we know that the cardinality of `L` is `27`, a contradiction
  have hL : (Finset.univ : Finset L).card = 27 := by simpa using card_L
  linarith

/-- The Frobenius map `frob` is different from its square. -/
lemma frob_ne_frob_sq : frob ≠ (frob ^ 2 : L ≃ₐ[K] L) := by
  intro h
  -- suppose not, we have `frob = 1`, contradicting to `id_ne_frob`
  have hfrob1 : frob = (1 : L ≃ₐ[K] L) := by
    -- by applying `frob⁻¹` on both sides
    have := congrArg (fun g : L ≃ₐ[K] L => g * frob⁻¹) h
    simpa [pow_two, mul_assoc] using this.symm
  exact (id_ne_frob hfrob1.symm).elim

/-- The cardinality of the Galois group `Gal(L/K)` is `3`. -/
lemma card_Aut : Fintype.card (L ≃ₐ[K] L) = 3 := by
  -- since `|Gal(L/K)|` is equal to the dimension of `L` over `K`
  have h := IsGalois.card_aut_eq_finrank K L
  -- and the dimension of `L` over `K` is `3`
  have hfinrank : Module.finrank K L = 3 := by
    simpa using GaloisField.finrank 3 (by decide : 3 ≠ 0)
  simpa [hfinrank] using h

/-- The Galois group `Gal(L/K)` consists of precisely `1`, `frob`, and `frob⁻¹`. -/
lemma Aut_eq : (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, frob, frob ^ 2} := by
  -- `{1, frob, frob ^ 2} ⊆ Gal(L/K)`
  have hsubset : ({1, frob, frob ^ 2} : Finset (L ≃ₐ[K] L)) ⊆ Finset.univ := by
    intro _ _; simp
  -- `|{1, frob, frob ^ 2}| = 3`
  have hcard_pair : ({1, frob, frob ^ 2} : Finset (L ≃ₐ[K] L)).card = 3 := by
    simp [id_ne_frob, id_ne_frob_sq, frob_ne_frob_sq]
  -- `|Gal(L/K)| = 3`
  have hcard_univ : (Finset.univ : Finset (L ≃ₐ[K] L)).card = 3 := by
    simpa using card_Aut
  -- `|Gal(L/K)| ≤ |{1, frob, frob ^ 2}|`
  have hle : (Finset.univ : Finset (L ≃ₐ[K] L)).card ≤
      ({1, frob, frob ^ 2} : Finset (L ≃ₐ[K] L)).card := by simp [hcard_univ, hcard_pair]
  -- `Gal(L/K) = {1, frob, frob ^ 2}`
  exact (Finset.eq_of_subset_of_card_le hsubset hle).symm

/--
Let $G$ be the Galois group of a field with 27 elements over its subfield with 3 elements;
the number of orbits for the action of $G$ on the field with 27 elements is $11$.
-/
theorem card_orbits_galois_action_F27_over_F3 : Fintype.card (orbitRel.Quotient (L ≃ₐ[K] L) L) = 11 := by
  -- Burnside's lemma says that the number of orbits is equal to the average number of fixing points
  -- i.e. `∑ σ ∈ Gal(L/K), |{x ∈ L : σ x = x}| = #orbits * |Gal(L/K)|`
  have hBurnside := sum_card_fixedBy_eq_card_orbits_mul_card_group (L ≃ₐ[K] L) L
  -- note that `∑ σ ∈ Gal(L/K), |{x ∈ L : σ x = x}| = 33`
  have hsum : (∑ g : L ≃ₐ[K] L, Fintype.card (fixedBy L g)) = 33 := by
    -- we need `1 ∉ {frob, frob ^ 2}` to unfold the summation sign
    have hid : 1 ∉ ({frob, frob ^ 2} : Finset (L ≃ₐ[K] L)) := by simp [id_ne_frob, id_ne_frob_sq]
    rw [Aut_eq, Finset.sum_insert hid, Finset.sum_pair frob_ne_frob_sq,
        card_fix_id, card_fix_frob, card_fix_frob_sq]
    norm_num
  -- together with `|Gal(L/K)| = 3`, we conclude that `#orbits = 11`
  rw [hsum, card_Aut] at hBurnside
  linarith
