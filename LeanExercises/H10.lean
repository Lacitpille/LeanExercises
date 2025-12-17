import Mathlib

/- prove that the last two digits of $3^{3^{100}} is 03-/

theorem three_pow_three_pow_mod_100 : 3 ^ (3 ^ 100) % 100 = 3 := by
  have h₁ : 3 ^ 20 ≡ 1 [MOD 100] := by decide
  have h₂ : 1 ≡ 3 ^ 100 [MOD 20] := by decide
  have h₃ (q : ℕ) (hq : 1 ≡ q [MOD 20]): 3 ^ q ≡ 3 [MOD 100] := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr hq)
    have t_nonneg : 0 ≤ t := by
      by_contra!
      have : (q : ℤ) < 0 := by
        calc
          (q : ℤ)  = 1 + 20 * t := ht
          _ < 0 := by linarith
      revert this
      exact Int.not_ofNat_neg q
    have : 3 ^ q = 3 ^ (20 * Int.toNat t + 1) := by
      rw [pow_right_inj₀, ← Int.ofNat_inj, add_comm]; push_cast
      rw [Int.toNat_of_nonneg t_nonneg]
      · exact ht
      · norm_num
      · norm_num
    have asad : 3 ^ q ≡ 1 ^ (Int.toNat t) * 3 [MOD 100] := by
      rw [this]
      rw [Nat.pow_add 3 (20 * Int.toNat t) 1, Nat.pow_mul]
      apply Nat.ModEq.mul_right; apply Nat.ModEq.pow; exact h₁
    rwa [one_pow, one_mul] at asad
  exact h₃ (3 ^ 100) h₂

#check Nat.div_add_mod

theorem three_pow_three_pow_mod_100₀ : 3 ^ (3 ^ 100) % 100 = 3 := by
  have h₁ : 3 ^ 20 % 100 =1 := by decide
  have h₂ : 3 ^ 100 % 20 = 1 := by decide
  have h₃ (q : ℕ) (hq : q % 20 =1): 3 ^ q % 100 = 3 := by
    rw [← Nat.div_add_mod' q 20, hq]
    have ff : 3 ^ (q / 20 * 20 + 1) = 3 ^ (q / 20 * 20) * 3 := by ring
    have fff : 3 ^ (q / 20 * 20) * 3 = 3 ^ (20 * (q / 20)) * 3 := by ring
    have ffff (n :ℕ) (hn : n = 20) : 3 ^ (n * (q / 20)) = (3 ^ n) ^ (q / 20) := by ring
    calc
      3 ^ (q / 20 * 20 + 1) % 100 = ( (3 ^ 20) ^ (q / 20) * 3) % 100 := by rw [mul_comm, pow_add, pow_one, pow_mul]
      _ = ((3 ^ 20) ^ (q / 20) % 100) * (3 % 100) % 100 := by rw [Nat.mul_mod]
      _ = 3 := by rw [Nat.pow_mod, h₁, one_pow]; norm_num
  exact h₃ (3 ^ 100) h₂
