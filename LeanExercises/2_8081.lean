import Mathlib

open Polynomial Set

/--
The only polynomial \( P(x) \) with real coefficients satisfying
\( P(0) = 0 \) and \( P(x^2 + 1) = P(x)^2 + 1 \) for all real \( x \) is \( P(x) = x \).
-/

theorem ex8081 (P : ℝ[X]) (h0 : P.eval 0 = 0)
    (h : ∀ (x : ℝ), P.eval (x ^ 2 + 1) = (P.eval x) ^ 2 + 1) : P = X := by
  -- it suffices to show that the polynomial $Q(X) = P(X) - X$ is the zero polynomial
  let Q := P - X
  suffices Q = 0 by exact sub_eq_zero.mp this
  let a : ℕ → ℝ := fun n ↦ Nat.iterate (fun x ↦ x ^ 2 + 1) n 0
  -- define the sequence $a_0 = 0, a_{n+1} = (a_{n})^2 + 1$
  have ha (n : ℕ) : a (n + 1) = (a n) ^ 2 + 1 := Function.iterate_succ_apply' (fun x => x ^ 2 + 1) n 0
  -- we first show by induction that every term of this sequence is a root of $Q$.
  have a_root : ∀ n, Q.eval (a n) = 0 := by
    intro n
    simp only [Q, eval_sub, eval_X, sub_eq_zero]
    induction n with
    | zero => exact h0
    | succ n ih => rw [ha n, h (a n), ih]
  -- then we prove that $a_n$ produces an infinite sequence
  have a_infinite : (range a).Infinite := by
    -- by the fact that $a_n$ is strictly monotonic
    have a_mono : StrictMono a := by
      apply strictMono_nat_of_lt_succ
      intro n
      -- which is a consequence of $a_n < a_{n+1} \iff 0 < (a_n)^2 - a_n + 1$
      have : 0 < a n ^ 2 - a n + 1 := by
        calc
          0 < (a n - 1 / 2) ^ 2 + 3 / 4 := by nlinarith
          _ = a n ^ 2 - a n + 1 := by ring
      rw [ha n]; linarith
    exact Set.infinite_range_of_injective a_mono.injective
  -- recall that $\{a_n\}_{n=0}^\infty$ is a subset of the roots of $Q$
  have a_root' : Set.range a ⊆ {x | Q.IsRoot x} := by
    rw [subset_def]
    intro x; rw [mem_range]; intro hx
    obtain ⟨n, hn⟩ := hx
    rw [← hn, mem_setOf, IsRoot.def]; exact a_root n
  -- we conclude that $Q$ has infinitely many roots, which means $Q = 0$
  have Q_roots_inf : {x | Q.IsRoot x}.Infinite := Infinite.mono a_root' a_infinite
  exact eq_zero_of_infinite_isRoot Q Q_roots_inf
