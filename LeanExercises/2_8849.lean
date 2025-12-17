import Mathlib

open FormalMultilinearSeries

variable {f g : ℂ → ℂ} {a : ℂ} (s t : ℕ → ℂ)

/--
Let $f$ and $g$ be functions analytic at $a \in \mathbb{C}$, with the power series expansions
$f(z) = \sum_{n=0}^{\infty} s_n (z-a)^n$ and $g(z) = \sum_{n=0}^{\infty} t_n (z-a)^n$.
Then the power series expansion of the product $f(z)g(z)$ at $a$ is given by
$f(z)g(z) = \sum_{n=0}^{\infty} \left( \sum_{i=0}^{n} s_i t_{n-i} \right) (z-a)^n$.
-/
theorem hasFPowerSeriesAt_mul_convolution
    (hf : HasFPowerSeriesAt f (ofScalars ℂ s) a) (hg : HasFPowerSeriesAt g (ofScalars ℂ t) a):
    HasFPowerSeriesAt (f * g) (ofScalars ℂ (fun n => ∑ i ∈ Finset.range (n + 1), s i * t (n - i))) a := by
  set w := (fun n => ∑ i ∈ Finset.range (n + 1), s i * t (n - i))
  -- the map `ofScalars ℂ ι n` acting on the scalar vector `(c,...,c)` gives `ι n * c ^ n`
  have aux (ι : ℕ → ℂ) (c : ℂ) : ∀ n : ℕ,
      ι n * c ^ n = (ofScalars ℂ ι n) (fun (x : Fin n) => c) := by simp [ofScalars]
  -- the norm of `ofScalars ℂ ι n` is equal to the absolute value of `ι n`
  have hnorm (n : ℕ) (ι : ℕ → ℂ) : ‖ofScalars ℂ ι n‖ = ‖ι n‖ := by
    unfold ofScalars
    rw [norm_smul (ι n) (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ)]; simp
  -- let `B(a,r₁)` be the neighborhood where `f(x)` expands to `∑ s_n (x-a)^n`
  obtain ⟨r₁, hr₁⟩ := hf
  -- let `B(a,r₂)` be the neighborhood where `g(x)` expands to `∑ t_n (x-a)^n`
  obtain ⟨r₂, hr₂⟩ := hg
  let r := r₁ ⊓ r₂
  use r
  -- for any `y ∈ B(0,r)`, we have `∑ s_i t_{n-i} y^n` converges to `(fg)(a+y)`
  have hsum : ∀ {y : ℂ}, y ∈ EMetric.ball 0 r →
      HasSum (fun n => (ofScalars ℂ w n) fun x => y) ((f * g) (a + y)) := by
    -- suppose `y ∈ B(0,r)`
    intro y hy
    -- then `y ∈ B(0,r₁)`
    have hy1 : y ∈ EMetric.ball 0 r₁ := by
      -- by the fact that `r ≤ r₁`
      have : r ≤ r₁ := by exact inf_le_left
      exact EMetric.ball_subset_ball (x := 0) this hy
    -- hence `∑ s_n y^n = f(a + y)` by the power series expansion
    have hf' : ∑' n : ℕ, s n * y ^ n = f (a + y) := by
      calc
        ∑' n : ℕ, s n * y ^ n = ∑' n : ℕ,
            (ofScalars ℂ s n) (fun (x : Fin n) => y) := tsum_congr (aux s y)
        _ = f (a + y) := HasSum.tsum_eq (hr₁.hasSum (y := y) hy1)
    -- and `y ∈ B(0,r₂)`
    have hy2 : y ∈ EMetric.ball 0 r₂ := by
      -- by the fact that `r ≤ r₂`
      have : r ≤ r₂ := by exact inf_le_right
      exact EMetric.ball_subset_ball (x := 0) this hy
    -- hence `∑ t_n y^n = g(a + y)` by the power series expansion
    have hg' : ∑' n : ℕ, t n * y ^ n = g (a + y) := by
      calc
        ∑' n : ℕ, t n * y ^ n = ∑' n : ℕ,
            (ofScalars ℂ t n) (fun (x : Fin n) => y) := tsum_congr (aux t y)
        _ = g (a + y) := HasSum.tsum_eq (hr₂.hasSum hy2)
    -- the series `∑ s_n y^n` is absolutely summable
    have Sf : Summable (fun (n : ℕ) => ‖s n * y ^ n‖) := by
      -- replace `‖s n * y ^ n‖` with `‖(ofScalars ℂ s n) (y,...,y)‖`
      have : (fun (n : ℕ) => ‖s n * y ^ n‖) =
          (fun (n : ℕ) => ‖(ofScalars ℂ s n) (fun (x : Fin n) => y)‖) := by
        ext n; rw [aux s y n]
      rw [this]
      exact summable_norm_apply (ofScalars ℂ s) (EMetric.ball_subset_ball hr₁.r_le hy1)
    -- the series `∑ t_n y^n` is absolutely summable
    have Sg : Summable (fun (n : ℕ) => ‖t n * y ^ n‖) := by
      -- replace `‖t n * y ^ n‖` with `‖(ofScalars ℂ t n) (y,...,y)‖`
      have : (fun (n : ℕ) => ‖t n * y ^ n‖) = (fun (n : ℕ) =>
          ‖(ofScalars ℂ t n) (fun (x : Fin n) => y)‖) := by
        ext n; rw [aux t y n]
      rw [this]
      exact summable_norm_apply (ofScalars ℂ t) (EMetric.ball_subset_ball hr₂.r_le hy2)
    -- replace `∑ s_i t_{n-i} y^n` with `∑ (s_i y^i) (t_{n-i} y^{n-i})`
    have : (fun (n : ℕ) => (ofScalars ℂ w n) (fun (x : Fin n) => y)) =
        (fun n => ∑ k ∈ Finset.range (n + 1), s k * y ^ k * (t (n - k) * y ^ (n - k))):= by
      ext n; rw [← aux, Finset.sum_mul]
      -- since they coincide on terms : `s_i t_{n-i} y^n = (s_i y^i) (t_{n-i} y^{n-i})`
      have : ∀ i ∈ Finset.range (n + 1),
          s i * y ^ i * (t (n - i) * y ^ (n - i)) = s i * t (n - i) * y ^ n := by
        intro i hi
        ring_nf; rw [mul_assoc (s i) (y ^ i) (y ^ (n - i)), pow_mul_pow_sub]
        simpa [Nat.lt_succ_iff, Finset.mem_range] using hi
      exact (Finset.sum_congr rfl this).symm
    change HasSum (fun (n : ℕ) =>
        (ofScalars ℂ w n) (fun (x : Fin n) => y)) (f (a + y) * g (a + y))
    rw [this, ← hf', ← hg']
    -- it follows by the product formula for absolutely summable series
    have := hasSum_sum_range_mul_of_summable_norm Sf Sg
    exact this
  -- for any non-negative real number `d`,
  -- if `d < r`, then `d` is not greater than the radius of convergence of `ofScalars ℂ w`
  have hle₀ : ∀ {d : NNReal}, d < r → d ≤ (ofScalars ℂ w).radius := by
    -- suppose `d < r`
    intro d hd₀
    -- `d` belongs to the open ball `B(0,r)` in `ℂ`
    have hd : (d : ℂ) ∈ EMetric.ball 0 r := by simpa [edist_dist] using hd₀
    -- the partial sum sequence of `∑ w n * d ^ n` is a cauchy sequence
    have : CauchySeq fun (n : ℕ) => ∑ k ∈ Finset.range n, (w k * d ^ k) := by
      -- the two sequences `(ofScalars ℂ w n) (d,...,d)` and `w n * d ^ n` are equal
      have : (fun n => (ofScalars ℂ w n) fun x => d) = (fun n => w n * d ^ n) := by
        ext n; exact (aux w d n).symm
      -- the summation `∑ w_n d^n` converges
      have : HasSum (fun n => w n * d ^ n) ((f * g) (a + d)) := by
        rw [← this]; exact (hsum hd)
      exact (HasSum.tendsto_sum_nat this).cauchySeq
    obtain ⟨C, hC₀⟩ := exists_norm_le_of_cauchySeq this
    -- the sequence `‖ofScalars ℂ w n‖ * d ^ n` is universally bounded
    have hC : ∀ n : ℕ, ‖ofScalars ℂ w n‖ * d ^ n ≤ C := by
      intro n; rw [hnorm]
      simpa using (hC₀ n)
    exact le_radius_of_bound (ofScalars ℂ w) C hC
  -- `r` is not greater than the convergence radius of `ofScalars ℂ w`
  have hle : r ≤ (ofScalars ℂ w).radius := by
    by_contra h
    obtain ⟨ℓ, h1, h2⟩ := exists_between (lt_of_not_ge h)
    -- `ℓ < r` with coercions for convenience
    have : ℓ.toNNReal < r := by rw [ENNReal.coe_toNNReal (ne_top_of_lt h2)]; exact h2
    rw [← ENNReal.coe_toNNReal (ne_top_of_lt h2)] at h1
    exact (not_le_of_gt h1) (hle₀ this)
  -- `0 < r`
  have hpos : 0 < r := by
    rw [lt_inf_iff]; constructor
    · exact hr₁.r_pos
    · exact hr₂.r_pos
  exact {r_le := hle, r_pos := hpos, hasSum := hsum}
