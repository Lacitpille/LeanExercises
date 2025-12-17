import Mathlib

open Equiv Equiv.Perm

variable {n : ℕ}

noncomputable section

/-- Identify `Fin n` with the first `n` elements of `Fin (n+2)`. -/
def finEquivFirstBlock (n : ℕ) :
    Fin n ≃ { i : Fin (n + 2) // (i : ℕ) < n } :=
{ toFun := fun i => ⟨Fin.castAdd 2 i, by simp⟩,
  invFun := fun j => ⟨(j : Fin (n+2)), j.property⟩,
  left_inv := by intro i; ext ; simp,
  right_inv := by intro j; cases j with
  | mk j hj => ext ; simp [Fin.ext_iff, hj] }

/-- Extend a permutation on `Fin n` to one on `Fin (n+2)` that fixes the last two points. -/
def extendToFinSuccSucc (σ : Perm (Fin n)) : Perm (Fin (n + 2)) :=
  σ.extendDomain (finEquivFirstBlock n)

/-- The two special points we shall swap if we need to correct the parity. -/
def τ (n : ℕ) : Perm (Fin (n+2)) :=
  swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1))

/-- The extension does not change sign. -/
lemma sign_extendToFinSuccSucc (σ : Perm (Fin n)) :
    sign (extendToFinSuccSucc (n := n) σ) = sign σ := by
  simp [extendToFinSuccSucc]

/-- The sign of τ is -1. -/
lemma sign_τ (n : ℕ) :
    sign (τ n) = (-1 : Units ℤ) := by
  simp [τ]
  refine Fin.lt_last_iff_ne_last.mp ?_
  exact Fin.castSucc_lt_last (Fin.last n)


/-- The embedding `S_n → A_{n+2}` described informally: extend σ to `Fin (n+2)`
    and multiply by the transposition of the last two points exactly when σ is odd. -/
def toAlternating (σ : Perm (Fin n)) :
    alternatingGroup (Fin (n + 2)) := by
  -- First choose the underlying permutation in `Perm (Fin (n+2))`.
  refine
  { val :=
      if h : sign σ = (1 : Units ℤ) then
        extendToFinSuccSucc (n := n) σ
      else
        extendToFinSuccSucc (n := n) σ * τ n,
    property := ?_ }
  -- Now show that its sign is 1, so it lies in the alternating group.
  have hsign :
      sign (if h : sign σ = (1 : Units ℤ) then
              extendToFinSuccSucc (n := n) σ
            else
              extendToFinSuccSucc (n := n) σ * τ n) = (1 : Units ℤ) := by
    by_cases hσ : sign σ = (1 : Units ℤ)
    · simpa [hσ] using sign_extendToFinSuccSucc (n := n) σ
    · have hσ' : sign σ = -1 := Int.units_ne_iff_eq_neg.mp hσ
      simp [hσ, hσ', sign_extendToFinSuccSucc, sign_τ]
  simpa

/-- The extended permutation leaves the last two elements of Fin(n+2) unchanged (part 1) -/
lemma extendToFinSuccSucc_apply_last_succ
    (σ : Perm (Fin n)) :
    extendToFinSuccSucc (n := n) σ
        (Fin.castSucc (Fin.last n)) =
      (Fin.castSucc (Fin.last n) : Fin (n + 2)) := by
  apply Perm.extendDomain_apply_not_subtype
  simp

/-- Extended permutations leave the last two elements of Fin(n+2) unchanged (part 2) -/
lemma extendToFinSuccSucc_apply_last_next
    (σ : Perm (Fin n)) :
    extendToFinSuccSucc (n := n) σ (Fin.last (n+1)) =
      (Fin.last (n+1) : Fin (n + 2)) := by
  apply Perm.extendDomain_apply_not_subtype
  simp

/-- Extended permutations are disjoint with τ. -/
lemma extend_disjoint_tau (σ : Perm (Fin n)) :
    Disjoint (extendToFinSuccSucc (n := n) σ) (τ n) := by
  intro x
  by_cases hx : x = Fin.castSucc (Fin.last n)
  · left; subst hx; exact extendToFinSuccSucc_apply_last_succ σ
  · by_cases hy : x = Fin.last (n+1)
    · left; subst hy; exact extendToFinSuccSucc_apply_last_next σ
    · right
      simp [τ]
      exact swap_apply_of_ne_of_ne hx hy   -- a swap fixes every other point


/-- Extended permutations commute with τ -/
lemma extend_commute_τ (σ : Perm (Fin n)) :
    (extendToFinSuccSucc (n := n) σ) * (τ n) = (τ n) * (extendToFinSuccSucc (n := n) σ) :=
  (extend_disjoint_tau (σ := σ)).commute


/-- The group homomorphism S_n → A_{n+2} -/
def toAlternatingHom : Perm (Fin n) →* alternatingGroup (Fin (n + 2)) :=
{ toFun := toAlternating (n := n),
  map_one' := by
    simp [toAlternating, extendToFinSuccSucc],
  map_mul' := by
    intro σ ι
    by_cases hs : sign σ = (1 : Units ℤ) <;> by_cases ht : sign ι = (1 : Units ℤ)
    · simp [toAlternating, hs, ht, extendToFinSuccSucc]   -- all +1
    · simp [toAlternating, hs, ht, ← mul_assoc, extendToFinSuccSucc]
    · simp [toAlternating, hs, ht, mul_assoc, ← extend_commute_τ ι]
      rw [← mul_assoc]; simp [extendToFinSuccSucc]
    · have : sign (σ * ι) = 1 := by
        rw [Perm.sign_mul, Int.units_ne_iff_eq_neg.mp hs, Int.units_ne_iff_eq_neg.mp ht]
        norm_num
      simp [toAlternating, hs, ht, this]
      rw [mul_assoc]; nth_rw 2 [← mul_assoc]; rw [← extend_commute_τ ι, mul_assoc]
      simp [τ, extendToFinSuccSucc] }

/-- τ fixes the first n elements -/
lemma tau_apply_castAdd (i : Fin n) :
    τ n (Fin.castAdd 2 i) = Fin.castAdd 2 i := by
  simp [τ]
  have hx : Fin.castAdd 2 i ≠ Fin.castSucc (Fin.last n) := by
    refine Fin.ne_of_lt ?_
    change (Fin.castAdd 2 i).1 < (Fin.castAdd 1 (Fin.last n)).1
    simp
  have hy : Fin.castAdd 2 i ≠ Fin.last (n + 1) := by
    refine Fin.ne_of_lt ?_
    change (Fin.castAdd 2 i).1 < (Fin.last (n + 1)).1
    simp; refine Fin.val_lt_of_le i ?_
    norm_num
  exact swap_apply_of_ne_of_ne hx hy

/-- `toAlternating σ` acts on the first block exactly as σ -/
lemma toAlternating_apply_castAdd (σ : Perm (Fin n)) (i : Fin n) :
    ((toAlternating σ) : Perm (Fin (n + 2)))
        (Fin.castAdd 2 i)
      = Fin.castAdd 2 (σ i) := by
  by_cases hσ : sign σ = (1 : Units ℤ)
  · simp [toAlternating, hσ, extendToFinSuccSucc]
    change (σ.extendDomain (finEquivFirstBlock n)) (finEquivFirstBlock n i) = Fin.castAdd 2 (σ i)
    simp; rfl
  · simp [toAlternating, hσ, tau_apply_castAdd, extendToFinSuccSucc]
    change (σ.extendDomain (finEquivFirstBlock n)) (finEquivFirstBlock n i) = Fin.castAdd 2 (σ i)
    simp; rfl

/-- The homomorphism `toAlternatingHom` is injective. -/
theorem toAlternatingHom_injective :
    Function.Injective (toAlternatingHom (n := n)) := by
  intro σ σ' h
  have hval : ((toAlternatingHom σ) : Perm (Fin (n + 2))) =
              ((toAlternatingHom σ') : Perm (Fin (n + 2))) :=
    congrArg Subtype.val h
  apply Perm.ext; intro i
  have := congrArg (fun f : Perm (Fin (n + 2)) => f (Fin.castAdd 2 i)) hval
  dsimp at this
  rw [← apply_eq_iff_eq (finEquivFirstBlock n), ← Subtype.coe_inj]
  change Fin.castAdd 2 (σ i) = Fin.castAdd 2 (σ' i)
  rw [← toAlternating_apply_castAdd, ← toAlternating_apply_castAdd]
  exact this

/-- Conjugating permutations along an equivalence as a monoid hom. -/
def permCongrMonoidHom {α β} (e : α ≃ β) :
    Perm α →* Perm β :=
{ toFun := fun σ => e.permCongr σ,
  map_one' := by ext; simp,
  map_mul' := by
    intro σ τ; ext x; simp}


/-- The group homomorphism G → S_{|G|}. -/
def cayleyToFin {G : Type} [Group G] [Fintype G] : G →* Perm (Fin (Fintype.card G)) :=
    (permCongrMonoidHom (Fintype.equivFin G)).comp (MulAction.toPermHom G G)

/-- The group homomorphism G to A_{|G|+2}. -/
def cayleyToAlt {G : Type} [Group G] [Fintype G] : G →* alternatingGroup (Fin (Fintype.card G + 2)) :=
  (toAlternatingHom (n := Fintype.card G)).comp cayleyToFin

/-- Injectivity of G → S_{|G|}. -/
lemma cayleyToFin_injective {G : Type} [Group G] [Fintype G] : Function.Injective (cayleyToFin (G := G)) := by
  have h1 : Function.Injective (MulAction.toPermHom G G) := MulAction.toPerm_injective
  have h2 : Function.Injective (permCongrMonoidHom (Fintype.equivFin G)) := by
    simp [permCongrMonoidHom]; exact Equiv.injective (Fintype.equivFin G).permCongr
  have := h2.comp h1
  exact this

/-- Injectivity of G to A_{|G|+2}. -/
lemma cayleyToAlt_injective {G : Type} [Group G] [Fintype G] : Function.Injective (cayleyToAlt (G := G)) :=
  (toAlternatingHom_injective (n := Fintype.card G)).comp cayleyToFin_injective

/-- Prove that any finite group is isomorphic to a subgroup of $A_n$ for some $n$. -/
theorem exists_subgroup_alternatingGroup_mulEquiv {G : Type} [Group G] [Finite G] :
    ∃ (n : ℕ) (H : Subgroup (alternatingGroup (Fin n))), Nonempty (G ≃* H) := by
  letI : Fintype G := Fintype.ofFinite G
  let m := Fintype.card G
  refine ⟨m + 2, (cayleyToAlt (G := G)).range, ?_⟩
  let f := (cayleyToAlt (G := G)).rangeRestrict
  have hf_inj : Function.Injective f := by
    refine MonoidHom.rangeRestrict_injective_iff.mpr ?_
    exact cayleyToAlt_injective
  exact ⟨MulEquiv.ofBijective f
      ⟨hf_inj, (cayleyToAlt (G := G)).rangeRestrict_surjective⟩⟩
