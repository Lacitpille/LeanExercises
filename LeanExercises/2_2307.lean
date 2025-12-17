import Mathlib

open TensorProduct Module

noncomputable section

variable {A M: Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]

/--
**Canonical map** `M ⊗[A] Mᵛ →ₗ[A] (M →ₗ[A] M)` sending `m ⊗ φ` to the endomorphism `x ↦ φ x • m`.
-/
def canToEnd :
    (M ⊗[A] Dual A M) →ₗ[A] (M →ₗ[A] M) :=
  TensorProduct.lift
    { toFun := fun m =>
      { toFun := fun φ =>
        { toFun := fun x => (φ x) • m
          map_add'   := by intro x y; simp [add_smul]
          map_smul'  := by intro a x; simp [smul_smul]}
        map_add'   := by intro φ ψ; ext x; simp [add_smul]
        map_smul'  := by intro a φ;  ext x; simp [smul_smul]}
      map_add'     := by intro m n;  ext φ x; simp [add_smul]
      map_smul'    := by intro a m;  ext φ x; simp; rw [smul_smul, mul_comm, ← smul_smul]}

/--
**Canonical map** `M →ₗ[A] Mᵛᵛ` sending `m` to the function `φ ↦ φ m`.
-/
def canToDD : M →ₗ[A] Dual A (Dual A M) :=
  { toFun := fun m =>
    { toFun := fun φ => φ m
      map_add' := by intro φ ψ; simp
      map_smul' := by intro a φ; simp}
    map_add' := by intro m n; ext φ; simp
    map_smul' := by intro a m; ext φ; simp}

/--
Let $A$ be a ring and $M$ an $A$-module such that the map $M \otimes M^\vee \rightarrow \operatorname{End}(M)$
is an isomorphism, where $M^\vee = \operatorname{Hom}(M, A)$;
then the canonical map $M \rightarrow (M^\vee)^\vee$ is an isomorphism.
-/
theorem ex2307 (e : (M ⊗[A] Dual A M) ≃ₗ[A] (M →ₗ[A] M))
    (hcanon : e.toFun = canToEnd) : ∃ f : M ≃ₗ[A] Dual A (Dual A M), f.toFun = canToDD := by

  -- Let `t` be the preimage of `id_M`
  let t : M ⊗[A] Dual A M := e.symm LinearMap.id
  -- then `e t = id_M`
  have ht₀ : e.toFun t = LinearMap.id := LinearEquiv.apply_symm_apply e LinearMap.id
  -- hence `canToEnd t = id_M` by assumption
  have ht : canToEnd t = LinearMap.id := by rw [← ht₀, hcanon];
  -- Fix a finite decomposition `t = ∑ v_i ⊗ φ_i` of `t`
  obtain ⟨S, hS⟩ := exists_finset t
  -- we can expand any `x : M` into the form `x = ∑ (φ_i x) ⊗ v_i `
  have dual_expansion (x : M) : x = ∑ p in S, (p.2 x) • p.1 := by
    -- by pushing the decomposition of `t` through the linear map `coevToEnd`.
    have hsumEnd : canToEnd t = ∑ p in S, canToEnd (p.1 ⊗ₜ p.2) := by simp [hS]
    -- and then evaluating both sides at `x`
    simpa [ht] using (congrArg (fun (F : M →ₗ[A] M) => F x) hsumEnd)
  -- Define the map `inv₀ : Dual A (Dual A M) →ₗ[A] M` sending `α` to the sum `∑ (α φ_i) • v_i`
  let inv₀ : Dual A (Dual A M) →ₗ[A] M :=
    { toFun := fun α => ∑ p in S, (α p.2) • p.1
      map_add'   := by intro α β; simp [add_smul, Finset.sum_add_distrib]
      map_smul'  := by intro a α; simp [mul_smul, Finset.smul_sum]}
  -- we have `canToDD.comp inv₀ = id`
  have can_comp_inv_id : canToDD.comp inv₀ = LinearMap.id := by
    -- by noting that for any `φ ∈ Mᵛ` we have decomposition `φ = ∑ (φ v_i) • φ_i`
    have (φ : Dual A M): φ = ∑ p in S, (φ p.1) • p.2 := by
      ext m; nth_rw 1 [dual_expansion m]; simp [mul_comm]
    ext α φ; simp [canToDD, inv₀]; nth_rw 2 [this φ]; simp [mul_comm]
  -- and `inv₀.comp canToDD = id`
  have inv_comp_can_id : inv₀.comp canToDD = LinearMap.id := by
    ext m; simp [canToDD, inv₀]; exact (dual_expansion m).symm
  -- Therefore, `canToDD` is an isomorphism
  use LinearEquiv.ofLinear canToDD inv₀ can_comp_inv_id inv_comp_can_id; rfl
