import Mathlib

noncomputable section

open Classical MulAction

/-- Let `K` denote the finite field `𝔽₃` -/
abbrev K := ZMod 3
/-- Let `L` denote the finite field `𝔽₉` -/
abbrev L := GaloisField 3 2

instance : Fintype L := Fintype.ofFinite L

/-- Define the Frobenius map `x → x^3`. -/
def frob₀ : L →ₐ[K] L :=
  { __ := powMonoidHom 3
    map_zero' := by simp
    map_add' _ _ := by simp [add_pow_char]
    commutes' := by
      intro x; simp; rw [← RingHom.map_pow]
      exact congrArg (algebraMap K L) (FiniteField.pow_card x) }

/-- The Frobenius map `x → x^3` is an isomorphism. -/
def frob := (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).symm frob₀

/-- The cardinality of the fixed point set of the Frobenius map is `3`.  -/
lemma card_fix_frob : Fintype.card (fixedBy L frob) = 3 := by
  let S : Finset L := {0, 1, -1}
  -- The fixed point set of the Frobenius map is exactly `{0, 1, -1}`
  have fixed_frob_eq : fixedBy L frob = S := by
    ext x; unfold fixedBy; simp
    constructor
    · intro hx
      -- `x` is fixed by the Frobenius map means `x ^ 3 = x`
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
      all_goals simp
  -- Hence, the cardinality of the fixed point set of the Frobenius map
  -- is equal to the cardinality of `{0, 1, -1}`.
  have hcard : Fintype.card (fixedBy L frob) = S.card := by
    simp [fixed_frob_eq]
  -- Note that the set `{0, 1, -1} ⊆ 𝔽₃` is of cardinality `3`.
  have hS_card : S.card = 3 := by
    simp [S]; apply Finset.card_pair
    -- where we need `2 < 3` to see that `-1 ≠ 1` in `ℤ/3ℤ`
    have : Fact (2 < 3) := by decide
    exact ne_comm.mp (CharP.neg_one_ne_one L 3)
  simpa [hcard] using hS_card

/-- The cardinality of the fixed point set of the identity map is `9`. -/
lemma card_fix_id : Fintype.card (fixedBy L (1 : L ≃ₐ[K] L)) = 9 := by
  let e : fixedBy L (1 : L ≃ₐ[K] L) ≃ L :=
    Equiv.subtypeUnivEquiv fun x => by simp
  -- since the identity map fixes all points in `L`
  have hcard : Fintype.card (fixedBy L (1 : L ≃ₐ[K] L)) = Fintype.card L :=
    Fintype.card_congr e
  -- and `L` is of cardianlity `9`
  have hL : Fintype.card L = 9 := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card 3 2 (by decide : 2 ≠ 0)
  simpa [hL] using hcard

/-- The Frobenius map and the identity map are distinct. -/
lemma id_neq_frob : (1 : L ≃ₐ[K] L) ≠ frob := by
  -- by the fact that their fixed point set are distince
  have hcard_fix_ne :
      Fintype.card (fixedBy L (1 : L ≃ₐ[K] L)) ≠ Fintype.card (fixedBy L frob) := by
    rw [card_fix_frob, card_fix_id]; norm_num
  intro h
  apply hcard_fix_ne
  exact congrArg (fun (f : L ≃ₐ[K] L) => Fintype.card (fixedBy L f)) h

/-- The cardinality of `G := Gal(𝔽₉/𝔽₃)` is `2`. -/
lemma card_Aut : Fintype.card (L ≃ₐ[K] L) = 2 := by
  -- since the cardinality of `G` is equal to the dimension of `L` over `K`
  have h := IsGalois.card_aut_eq_finrank K L
  -- and the dimension of `L` over `K` is `2`.
  have hfinrank : Module.finrank K L = 2 := by
    simpa using GaloisField.finrank 3 (by decide : 2 ≠ 0)
  simpa [hfinrank] using h

/-- The Galois group `G` consists of exactly the Frobenius map and the identity map. -/
lemma Aut_eq : (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, frob} := by
  -- `{1, frob} ⊆ G`
  have hsubset : ({1, frob} : Finset (L ≃ₐ[K] L)) ⊆ Finset.univ := by
    intro σ _; simp
  -- `|{1, frob}| = 2`
  have hcard_pair : ({1, frob} : Finset (L ≃ₐ[K] L)).card = 2 := by
    simp [Finset.card_pair, id_neq_frob]
  -- `|G| = 2`
  have hcard_univ : (Finset.univ : Finset (L ≃ₐ[K] L)).card = 2 := by
    simpa using card_Aut
  -- `|G| ≤ |{1, frob}|`
  have : (Finset.univ : Finset (L ≃ₐ[K] L)).card ≤ ({1, frob} : Finset _).card := by
    linarith
  exact (Finset.eq_of_subset_of_card_le hsubset this).symm

/--
Let $G$ be the Galois group of the field with nine elements, $\mathbb{F}_9$,
over its subfield with three elements, $\mathbb{F}_3$;
then the number of orbits when $G$ acts on $\mathbb{F}_9$ by field automorphisms is $6$.
-/
theorem card_orbits_galois_action_F9_over_F3 : Fintype.card (orbitRel.Quotient (L ≃ₐ[K] L) L) = 6 := by
  -- the Burnside's lemma says that the number of orbits is the average number of fixing points
  -- i.e. we have `3 + 9 = ∑ σ ∈ G, |{x ∈ L : σ x = x}| = #orbits * |G| = #orbits * 2`
  have Burnside := sum_card_fixedBy_eq_card_orbits_mul_card_group (L ≃ₐ[K] L) L
  rw [Aut_eq, Finset.sum_pair id_neq_frob, card_fix_frob, card_fix_id, card_Aut] at Burnside
  linarith
