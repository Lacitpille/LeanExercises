import Mathlib

variable (F V : Type*) [Field F] [AddCommGroup V]
variable [Module F V] [Module Fᵐᵒᵖ V] [IsCentralScalar F V]

open TrivSqZeroExt

/-- Every element in `K ⊕ V` with nonzero `F`-part is a unit. -/
lemma isUnit_iff_fst_ne_zero (x : TrivSqZeroExt F V) :
    IsUnit x ↔ x.fst ≠ 0 := by
  rw [isUnit_iff_isUnit_fst (x := x), isUnit_iff_ne_zero]

/-- The only prime ideal of `K ⊕ V` is `0 ⊕ V`. -/
lemma primes_are_exactly_ker_fst (P : Ideal (TrivSqZeroExt F V)) (hP : P.IsPrime) :
    P = RingHom.ker (fstHom F F V) := by
  set φ := fstHom F F V
  -- the subset `0 ⊕ V` is contained in `P`
  have hVsubset : RingHom.ker φ ≤ P := by
    intro x hx
    -- note we have `x * x ∈ P` for any `x ∈ V`
    have : x * x ∈ P := by
      -- by the fact that `x * x = 0`
      have : x * x = 0 := by
        simp [φ] at hx
        change (x.fst * x.fst, x.fst • x.snd + MulOpposite.op x.fst • x.snd) = 0
        simp [hx]
      rw [this]; exact Ideal.zero_mem P
    -- hence `x ∈ P` by the primality of `P`
    apply hP.mem_of_pow_mem (r := x) 2
    rw [pow_two]; exact this
  -- on the other hand, `P` is contained in `0 ⊕ V`
  have hsubset : P ≤ RingHom.ker (fstHom F F V) := by
    intro x hx
    by_contra hn
    -- `hn` implies that `x` is a unit
    have : IsUnit x := (isUnit_iff_fst_ne_zero F V x).mpr hn
    -- hence `x ∉ P`, which is a contradiction
    have : x ∉ P := by
      intro hm
      rcases this with ⟨u, rfl⟩
      -- the inverse of `u` multiplied with `u` belongs to `P`
      have : (u⁻¹ : TrivSqZeroExt F V) * u ∈ P := by
        simpa using P.mul_mem_left (u⁻¹) hm
      rw [TrivSqZeroExt.inv_mul_cancel hn] at this
      exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr this)
    revert hx; exact this
  -- it follows by the two inclusions
  exact le_antisymm hsubset hVsubset

/-- `Spec(R)` has only one point. -/
instance : Subsingleton (PrimeSpectrum (TrivSqZeroExt F V)) := by
  refine ⟨?_⟩
  intro x y
  -- their underlying prime ideal of `x` equals to `0 ⊕ V`
  have hx : x.asIdeal = RingHom.ker (fstHom F F V) :=
    primes_are_exactly_ker_fst F V x.asIdeal x.isPrime
  -- their underlying prime ideal of `y` equals to `0 ⊕ V`
  have hy : y.asIdeal = RingHom.ker (fstHom F F V) :=
    primes_are_exactly_ker_fst F V y.asIdeal y.isPrime
  -- equal ideals => equal points
  simp [PrimeSpectrum.ext_iff, hx, hy]

/--
Let $F$ be a field, and consider an $F$-vector space $V$.
The trivial square-zero extension of $V$ over $F$ has Krull dimension 0.
-/
theorem krullDim_trivSqZeroExt : ringKrullDim (TrivSqZeroExt F V) = 0 := by
  exact le_antisymm Order.krullDim_nonpos_of_subsingleton Order.krullDim_nonneg
