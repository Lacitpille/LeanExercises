import Mathlib

/--
The prime numbers $p$ for which the map $\varphi: \mathbb{F}_p^2 \rightarrow \mathbb{F}_p^2$,
defined by $\varphi(x, y) = (x^p, y^p)$, is a linear transformation of vector spaces over $\mathbb{F}_p$ are precisely all prime numbers $p$.
-/

theorem ex2461 :
    {p : ℕ | Nat.Prime p ∧ ∃ L : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p), (L : _ → _) = (fun v i => (v i) ^ p)} =
    {p : ℕ | Nat.Prime p} := by
  ext p; constructor
  · simp only  [Set.mem_setOf]; intro h; exact h.1
  · simp only [Set.mem_setOf]; intro h; constructor
    · exact h
      -- make the primality of `p` an instance for search
    · have : Fact p.Prime := ⟨h⟩
      use LinearMap.id; ext v x; simp
