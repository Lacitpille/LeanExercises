import Mathlib

open Matrix LinearMap Classical

/-- `5` is prime -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The rank of `sl(5,F)` over `F := ZMod 5` is 24. -/
lemma rank_ker_tr : Module.rank (ZMod 5) (LieAlgebra.SpecialLinear.sl (Fin 5) (ZMod 5)) = 24 := by
  let tr := traceLinearMap (Fin 5) (ZMod 5) (ZMod 5)
  -- by definition `sl(5,F)` is the kernel of trace
  change Module.rank (ZMod 5) (ker tr) = 24
  -- trace `tr` is surjective since it has a right-inverse
  have hsurj : Function.Surjective tr := by
    change Function.Surjective tr.toFun
    apply Function.HasRightInverse.surjective
    use (fun a => stdBasisMatrix 0 0 a); rw [Function.RightInverse, Function.LeftInverse]
    intro x; simp [tr]
  -- hence rank(range) = 1
  have rank_ran : Module.rank (ZMod 5) (range tr) = 1 := by rw [range_eq_top.mpr hsurj ]; simp
  -- recall rank(domain) = 25 for 5×5 matrices
  have rank_dom : Module.rank (ZMod 5) (Matrix (Fin 5) (Fin 5) (ZMod 5)) = 25 := by simp; norm_num
  apply Cardinal.add_one_inj.mp
  -- the result follows with rank-nullity
  nth_rw 1 [add_comm, ← rank_ran, rank_range_add_rank_ker (tr), rank_dom]; norm_num

/-- The Lie algebra $\mathfrak{sl}(5,F)$, where $F$ is a finite field with $5$ elements, has $5^{24}$ elements. -/
theorem ex2153 : Fintype.card (LieAlgebra.SpecialLinear.sl (Fin 5) (ZMod 5)) = 5 ^ 24 := by
  -- the cardinal version of the desired result
  have : Cardinal.mk (LieAlgebra.SpecialLinear.sl (Fin 5) (ZMod 5)) = 5 ^ 24 := by
    rw [cardinalMk_eq_cardinalMk_field_pow_rank (ZMod 5) (LieAlgebra.SpecialLinear.sl (Fin 5) (ZMod 5)), rank_ker_tr]
    simp; rfl
  -- the equality between two integers regarded as cardinals implies the usual equality of integers
  have aux (m n : ℕ) : (m : Cardinal) = n → m = n := by simp
  apply aux; rw [← Cardinal.mk_fintype, this]; norm_cast
