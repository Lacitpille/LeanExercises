import Mathlib

open Polynomial IntermediateField

/-
Let \( E \) be a field of characteristic zero. Consider a prime \( q \) and an element \( b
\in E^\times \) that isn’t a \( q \)-th power. Let \( E' = E(a) \) with \( a^q = b \). Show that
\( X^q - b \) is reducible over \( E \) if and only if \( [E' : E] < q \).
-/

theorem not_irreducible_iff_finrank_lt {E E' : Type} [Field E] [CharZero E] [Field E']
    [Algebra E E'] {q : ℕ} [Fact q.Prime] {b : E} (hb : b ≠ 0)
    (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'} (ha : a ^ q = algebraMap E E' b)
    (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  classical
  let f : E[X] := X ^ q - C b
  have hf_monic : f.Monic := by
    simpa [f] using monic_X_pow_sub_C b (Ne.symm (NeZero.ne' q))
  have hf_nat : f.natDegree = q := by
    simp [f]
  have hf_ne_zero : f ≠ 0 := hf_monic.ne_zero
  have h_aeval : aeval a f = 0 := by
    simp [f, ha]
  have ha_int : IsIntegral E a := ⟨f, hf_monic, h_aeval⟩
  have hμ_dvd : minpoly E a ∣ f := minpoly.dvd E a h_aeval
  have hμ_monic : (minpoly E a).Monic := minpoly.monic ha_int
  have hμ_irred : Irreducible (minpoly E a) := minpoly.irreducible ha_int
  have hdeg_le : (minpoly E a).natDegree ≤ q := by
    rw [← hf_nat]
    exact natDegree_le_of_dvd hμ_dvd hf_ne_zero
  have hfinrank :
      Module.finrank E E' = (minpoly E a).natDegree := by
    calc
      Module.finrank E E' = Module.finrank E (⊤ : IntermediateField E E') := by simp
      _ = Module.finrank E (IntermediateField.adjoin E {a}) := by rw [haE]
      _ = (minpoly E a).natDegree := by
        simpa using (IntermediateField.adjoin.finrank (K := E) (L := E') (x := a) ha_int)
  have h_irred_iff :
      Irreducible f ↔ (minpoly E a).natDegree = q := by
    constructor
    · intro hf_irred
      obtain ⟨g, hg⟩ := hμ_dvd
      have hg_unit :
          IsUnit g :=
        (hf_irred.isUnit_or_isUnit hg).resolve_left
          (minpoly.not_isUnit E a)
      have hg_ne_zero : g ≠ 0 := (IsUnit.ne_zero hg_unit)
      have hnat :
          (minpoly E a).natDegree + g.natDegree = q := by
        have hdeg := congrArg Polynomial.natDegree hg
        have hmul :=
          natDegree_mul hμ_monic.ne_zero hg_ne_zero
        simpa [f, hf_nat, hmul] using hdeg.symm
      have hgn : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hg_unit
      simpa [hgn] using hnat
    · intro hdeg
      have hdeg_le' : f.natDegree ≤ (minpoly E a).natDegree := by
        simp [hf_nat, hdeg]
      have hf_eq : f = minpoly E a :=
        eq_of_monic_of_dvd_of_natDegree_le hμ_monic hf_monic hμ_dvd hdeg_le'
      simpa [hf_eq] using hμ_irred
  have hgoal :
      ¬ Irreducible f ↔ (minpoly E a).natDegree < q := by
    constructor
    · intro hnot
      have hneq : (minpoly E a).natDegree ≠ q := by
        intro hdeg
        exact hnot ((h_irred_iff.mpr hdeg))
      exact lt_of_le_of_ne hdeg_le hneq
    · intro hlt
      have hneq : (minpoly E a).natDegree ≠ q := ne_of_lt hlt
      exact fun hf => hneq (h_irred_iff.mp hf)
  simpa [f, hfinrank] using hgoal
