import Mathlib
open Polynomial Multiset Real Complex ComplexConjugate

/--
Let $\eta > 1$ be a root of the polynomial $P(x) = x^3 - x^2 - x - 1$.
Prove that for any root $\alpha$ of the quadratic polynomial $Q(x) = x^2 + (\eta - 1)x + \eta^{-1}$,
the magnitude of $\alpha$, denoted by $|\alpha|$, is equal to $\eta^{-\frac{1}{2}}$.
-/

-- **Vieta's formula** for quadratics (available in the latest version)
lemma eq_mul_mul_of_roots_quadratic_eq_pair {a b c x1 x2 : ℂ}
    (hroots : (C a * X ^ 2 + C b * X + C c).roots = {x1, x2}) :
    c = a * x1 * x2 := by
  let p : ℂ[X] := C a * X ^ 2 + C b * X + C c
  -- $p$ is a quadratic polynomial ($a \neq 0$) since it has two roots (counting multiplicity)
  have hp_natDegree : p.natDegree = 2 := le_antisymm natDegree_quadratic_le
    (by convert p.card_roots'; rw [hroots, Multiset.card_pair])
  -- we restate that the number of roots of $p$ is equal to the degree of $p$
  have hp_roots_card : p.roots.card = p.natDegree := by
    rw [hp_natDegree, hroots, Multiset.card_pair]
  -- the $2$-nd elemantrary symmetric polynomial of two variables is $X * Y$
  have h_esymm_pair_two : (x1 ::ₘ {x2}).esymm 2 = x1 * x2 := by simp [esymm, powersetCard_one]
  -- the lemma follows by applying a general version of Vieta's formula
  simpa [leadingCoeff, hp_natDegree, p, hroots, mul_assoc, add_comm x1, h_esymm_pair_two] using
    coeff_eq_esymm_roots_of_card hp_roots_card (k := 0) (by simp [hp_natDegree])

/--
The main result: if $\eta > 1$ is a real root of the polynomial $x^3 - x^2 - x - 1$ and
$\alpha$ is a complex root of the polynomial $x^2 + (\eta - 1)x + \eta^{-1}$, then
the magnitude of $\alpha$ is equal to $\eta^{-\frac{1}{2}}$
-/

theorem ex1298 (α : ℂ) (η : ℝ) (h₀ : η > 1) (h₁ : (X ^ 3 - X ^ 2 - X - 1 : ℝ[X]).eval η = 0)
    (h₂ : (C 1 * X ^ 2 + C (η - 1) * X + C η⁻¹ : ℝ[X]).aeval α = 0) : ‖α‖ = η ^ (- 1 / 2 : ℝ) := by
  set P : ℝ[X] := X ^ 3 - X ^ 2 - X - 1
  set Q : ℝ[X] := C 1 * X ^ 2 + C (η - 1) * X + C η⁻¹
  set QC : ℂ[X] := C 1 * X ^ 2 + C (ofReal η - 1) * X + C (ofReal η⁻¹)
  -- $QC$ is a quadratic polynomial
  have QC_quad : QC.natDegree = 2 := by simp [QC]; compute_degree!
  -- $QC$ is non-zero
  have QC_nonzero : QC ≠ 0 := ne_zero_of_natDegree_gt (by linarith : 0 < QC.natDegree)
  -- $\alpha$ is a root of $QC$
  have α_root_QC : QC.eval α = 0 := by simpa [QC, Q] using h₂
  -- $\eta$ is positive
  have η_pos : 0 < η := by linarith [h₀]
  -- $\eta$ satisfies a relation which simplifies our later calculations
  have η_r : η ^ 3 = η ^ 2 + η + 1 := by simp [P] at h₁; linarith
  -- we first show that α can not be real by evaluating the discriminant of Q
  have α_not_real : α ≠ conj α := by
    -- by contradiction, suppose $\alpha$ equals to a real number $r$
    intro α_real
    obtain ⟨r, rfl⟩ := conj_eq_iff_real.mp α_real.symm
    -- then $r$ is a real root of $Q$
    have r_root: 1 * (r * r) + (η - 1) * r + η⁻¹ = 0 := by
      apply ofReal_eq_zero.mp; push_cast
      calc 1 * ((r : ℂ) * r) + (η - 1) * r + (η : ℂ)⁻¹ = (r : ℂ) ^ 2 + (η - 1) * r + (η : ℂ)⁻¹ := by ring
      _ = 0 := by simpa [Q] using h₂
    -- but the discriminant of $Q$ is not a square
    have disc_not_sq : ∀ s : ℝ, discrim 1 (η - 1) η⁻¹ ≠ s ^ 2 := by
      -- suppose it is
      rintro s hr
      -- then the discriminant is non-negative
      have disc_nonneg : discrim 1 (η - 1) η⁻¹ ≥ 0 := by rw [hr]; exact sq_nonneg s
      -- but the discriminant is also negative by calculation, which is impossible
      have disc_neg : discrim 1 (η - 1) η⁻¹ < 0 := by
        unfold discrim
        rw [← mul_lt_mul_right η_pos]
        calc
          ((η - 1) ^ 2 - 4 * 1 * η⁻¹) * η = η ^ 3 - 2 * η ^ 2 + η - 4 := by field_simp; ring
          _ = - ((η - 1) ^ 2 + 2):= by rw [η_r]; ring
          _ < 0 * η := by linarith [sq_nonneg (η - 1)]
      linarith
    revert r_root
    -- which means that $Q$ has no real root, a contradiction
    exact quadratic_ne_zero_of_discrim_ne_sq disc_not_sq r
  -- we then show that the roots of $Q$ in $\mathbb{C}$ are exactly $\alpha$ and its conjugate
  have h_roots_are_pair' : {α, conj α} = QC.roots := by
    -- LHS is contained in RHS
    have l_le_r : {α, conj α} ≤ QC.roots := by
      rw [le_iff_count]
      intro x
      by_cases h' : x = α
      · rwa [h', (by simp [α_not_real] : count α {α, conj α} = 1), one_le_count_iff_mem, mem_roots (QC_nonzero), IsRoot.def]
      by_cases h'' : x = conj α
      · rw [h'', (by simp [α_not_real] : count (conj α) {α, conj α} = 1), one_le_count_iff_mem, mem_roots (QC_nonzero), IsRoot.def]
        have : conj (QC.eval α) = 0 := by rw [α_root_QC, conj_eq_iff_im.mpr zero_im]
        simpa [QC] using this
      · simp [count_eq_zero_of_not_mem, h', h'']
    apply eq_of_le_of_card_le l_le_r
    -- RHS is smaller than or equal to LHS in size
    calc
      QC.roots.card ≤ 2 := by rw [← QC_quad]; exact card_roots' QC
      _ ≤ card {α, conj α} := by norm_num
  -- we have the desired equality by Vieta's formula with the fact that $\|\alpha\|^2 = \alpha \cdot \bar{\alpha}$
  rw [← sq_eq_sq₀ (norm_nonneg α) (rpow_nonneg (by linarith : 0 ≤ η ) (- 1 / 2 : ℝ))]
  rw [← ofReal_inj]; nth_rewrite 2 [← rpow_natCast]; rw [← rpow_mul η_pos.le, ]; push_cast; rw [← mul_conj']
  nth_rewrite 1 [← one_mul α]; rw [← eq_mul_mul_of_roots_quadratic_eq_pair h_roots_are_pair'.symm, ofReal_inj]; norm_num
  exact (rpow_neg_one η).symm
