import Mathlib

open Polynomial Classical

/-
Let $f(x) \\in \\mathbb{Q}[x]$ be a polynomial of degree $n$ ($n>4$)
and the splitting field $E$\nof $f(x)$ has Galois group $S_n$ over $\\mathbb{Q}$.
Let $\\alpha$ be a zero of $f(x)$ in $E$. Prove that for any other root $\\beta$ of $f(x)$,
there are precisely $(n-1)!$ elements in $\\mathrm{Gal}(E/\\mathbb{Q})$ that takes $\\alpha $ to $\\beta$ -/

theorem card_gal_map_eq_eq_factorial {n : Nat} (hn : n > 4) (f : ℚ[X]) (hf : f.degree = n)
    (hf' : Irreducible f) (h : f.Gal ≃* (Equiv.Perm <| Fin n))
        {a b : SplittingField f} (ha : f.aeval a = 0) (hb : f.aeval b = 0) (neq : a ≠ b) :
            Nat.card {h : f.Gal // h a = b} = Nat.factorial (n - 1) := by
  let K := SplittingField f
  have hf_ne : f ≠ 0 := hf'.ne_zero
  have h_sep : f.Separable := hf'.separable
  have h_split : f.Splits (algebraMap ℚ K) := SplittingField.splits f
  have card_root_set : Fintype.card (f.rootSet K) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree h_sep h_split]
    exact (degree_eq_iff_natDegree_eq hf_ne).mp hf
  have ha_mem : a ∈ f.rootSet K := Polynomial.mem_rootSet.mpr ⟨hf_ne, ha⟩
  have hb_mem : b ∈ f.rootSet K := Polynomial.mem_rootSet.mpr ⟨hf_ne, hb⟩
  set alphaRoot : f.rootSet K := ⟨a, ha_mem⟩
  have aux (g : f.Gal) (x : f.rootSet K) : (g • x).val = g x := by rfl
  haveI : Fact (Splits (algebraMap ℚ K) f) := ⟨h_split⟩
  haveI : MulAction.IsPretransitive f.Gal (f.rootSet K) := Gal.galAction_isPretransitive (p := f) (E := K) hf'
  have Gal_trans (y : f.rootSet K) (x : K) (hx : x ∈ f.rootSet K) : ∃ (g : f.Gal), g y = x := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (M := f.Gal)
        ((Gal.rootsEquivRoots f K) y) ((Gal.rootsEquivRoots f K) ⟨x, hx⟩)
    simp only [Gal.smul_def, Equiv.symm_apply_apply] at hg
    rw [Equiv.apply_eq_iff_eq] at hg
    have := congrArg Subtype.val hg
    rw [aux g y] at this; use g
  obtain ⟨g, hg⟩ := Gal_trans alphaRoot b hb_mem
  have g_map : g a = b := hg
  have g_inv_map : g⁻¹ b = a := by
    have := congrArg (fun (x : K) => g⁻¹ x) g_map
    change (g⁻¹ * g) a = g⁻¹ b at this
    rw [inv_mul_cancel] at this
    exact this.symm
  -- The fibre over `b` is a coset of the stabilizer of `a`.
  let fibreToStab :
      {h : f.Gal // h a = b} ≃ {h : f.Gal // h a = a} :=
    { toFun := fun sigma =>
        ⟨g⁻¹ * sigma.1, by
          have h1 := congrArg (fun x => g⁻¹ x) sigma.2
          have h2 : g⁻¹ (sigma.1 a) = a := by simpa [g_inv_map] using h1
          simpa using h2⟩
      , invFun := fun tau =>
          ⟨g * tau.1, by
            have h1 := congrArg g tau.2
            have h2 : g (tau.1 a) = b := by simpa [g_map] using h1
            simpa using h2⟩
      , left_inv := by
          intro σ; apply Subtype.eq
          simp
      , right_inv := by
          intro τ; apply Subtype.eq
          simp }
  have h_coset : Fintype.card {h : f.Gal // h a = b} = Fintype.card {h : f.Gal // h a = a} :=
    Fintype.card_congr fibreToStab
  -- by Orbit-Stabilizer Theorem : |Stabilizer a| = n!/n = (n-1)!
  have : Fintype.card {h : f.Gal // h a = a} = Nat.factorial (n - 1) := by
    have h1 : {h : f.Gal | h a = a} = MulAction.stabilizer f.Gal alphaRoot := by
      simp [MulAction.stabilizer, MulAction.stabilizerSubmonoid]
      ext g; simp; constructor
      · intro ha; apply Subtype.eq
        rw [aux g alphaRoot]; exact ha
      · intro ha
        have := congrArg Subtype.val ha
        rw [aux g alphaRoot] at this; exact this
    have : (MulAction.orbit f.Gal alphaRoot) = ⊤ := by
      simp [MulAction.orbit, Set.range]
      ext x; simp
      obtain ⟨g, hg⟩ := Gal_trans alphaRoot x.1 x.2
      use g; ext1; exact hg
    have h2 : Fintype.card (MulAction.orbit f.Gal alphaRoot) = n := by
      rw [(set_fintype_card_eq_univ_iff (MulAction.orbit f.Gal alphaRoot)).mpr this]
      exact card_root_set
    have h3 : Fintype.card f.Gal = Nat.factorial n := by
      rw [Fintype.card_congr h.toEquiv, Fintype.card_perm]
      simp
    have heq := MulAction.card_orbit_mul_card_stabilizer_eq_card_group f.Gal alphaRoot
    have zero_lt : 0 < n := lt_trans (by decide : 0 < 4) hn
    rw [h2, h3, ← Nat.mul_factorial_pred zero_lt, Nat.mul_right_inj (Nat.ne_of_gt zero_lt)] at heq
    rw [← heq]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivProp h1
  rw [Nat.card_eq_fintype_card, h_coset]
  exact this
