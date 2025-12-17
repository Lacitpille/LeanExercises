import Mathlib

open Matrix

variable {n : ℕ} (R : Type*) [Semiring R]

-- Define the scalar multiplication of `Mₙ(R)` acting on `Rⁿ` in the canonical way
instance : SMul (Matrix (Fin n) (Fin n) R) (Fin n → R) := ⟨mulVec⟩

-- Build the module structure of `Rⁿ` over `Mₙ(R)`
instance : Module (Matrix (Fin n) (Fin n) R) (Fin n → R) :=
  { add_smul := add_mulVec
    zero_smul := zero_mulVec
    mul_smul x y b := (mulVec_mulVec b x y).symm
    one_smul := one_mulVec
    smul_add := mulVec_add
    smul_zero := mulVec_zero }

/-- The first column projection: send a matrix to its first column. -/
def col₀ (h : n > 0) : (Matrix (Fin n) (Fin n) R)  →ₗ[(Matrix (Fin n) (Fin n) R)] (Fin n → R) :=
  { toFun := fun M => (fun i => M i ⟨0, h⟩)
    map_add' := by intro M N; rfl
    map_smul' := by intro M N; rfl }

/-- The inclusion map : send a vector to the matrix
with first column being the vector and zero elsewhere. -/
def incl₀ (h : n > 0) : (Fin n → R) →ₗ[(Matrix (Fin n) (Fin n) R)] (Matrix (Fin n) (Fin n) R) :=
  { toFun := fun v => of fun i j => if j = ⟨0, h⟩ then v i else 0
    map_add' := by
      intro v w; ext i j
      by_cases h : (j : Fin n) = ⟨0, h⟩ <;> simp [h]
    map_smul' := by
      intro M v; ext i j;
      by_cases h : (j : Fin n) = ⟨0, h⟩
      · simp [h, mul_apply]; rfl
      · simp [h, mul_apply] }

/-- The module $R^n$ is projective over the ring $M_n(R)$. -/
theorem ex2480 :
    Module.Projective (Matrix (Fin n) (Fin n) R) (Fin n → R) := by
  by_cases h : n = 0
    -- `(Fin 0 → R)` is a trivial module
  · have : Subsingleton (Fin n → R) := by rw [h]; exact Unique.instSubsingleton
    -- which is automatically free, hence projective
    have := Module.Free.of_subsingleton (Matrix (Fin n) (Fin n) R) (Fin n → R)
    infer_instance
  · change n ≠ 0 at h; rw [Nat.ne_zero_iff_zero_lt] at h
    apply Module.Projective.of_split (incl₀ R h) (col₀ R h)
    ext v i
    simp [col₀, incl₀]
