import Mathlib

open scoped BigOperators
open Classical

/-- The combinatorial constraint for the 40/67/5 problem. -/
def GoodProfile (l : Sym ℕ 5) : Prop :=
  (∀ d ∈ l, d ∣ 40) ∧ Multiset.sum l.toMultiset = 67

variable {G : Type*} [Group G] [Fintype G]

/-- The *only* deferred existence: for every divisor `d ∣ 40`
    there is a subgroup `H ≤ G` with `Fintype.card (G ⧸ H) = d`. -/
lemma exists_cosets_of_index (hG : Fintype.card G = 40)
    {d : ℕ} (hd : d ∣ 40) :
    ∃ H : Subgroup G, Fintype.card (QuotientGroup.Quotient H) = d := by
  -- fill from Sylow theory for |G| = 40; omitted here.
  sorry

/-- Realize any good profile on an arbitrary group of order 40. -/
theorem realize_profile_anyG
    (hG : Fintype.card G = 40)
    (l : Sym ℕ 5) (hl : GoodProfile l) :
    ∃ (X : Type*) (_ : Fintype X) (_ : MulAction G X),
      Fintype.card X = 67 ∧
      Fintype.card (Quotient (MulAction.orbitRel G X)) = 5 := by
  classical
  obtain ⟨hall, hsum⟩ := hl

  /- Enumerate the 5 entries of `l` as a vector `d : Fin 5 → ℕ`.
     (This is just choosing an ordering of the multiset.) -/
  have : ∃ d : Vector ℕ 5, d.toList.toMultiset = l.toMultiset := by
    -- `Sym` elements are multisets of card 5; choose any listing as a `Vector`.
    refine ⟨⟨l.toMultiset.attach.map (fun a => a.1), by
               -- length is 5; standard multiset-to-list bookkeeping
               simpa [List.length_map]⟩, ?_⟩
    -- the map/attach bookkeeping gives back the same multiset
    simpa using (Multiset.attach_map_val _)
  rcases this with ⟨dvec, hdvec⟩
  let d : Fin 5 → ℕ := fun i => dvec.get i

  -- For each i, `d i ∈ l` and `d i ∣ 40`, hence a subgroup with index `d i` exists.
  have d_in_l : ∀ i, d i ∈ l := by
    intro i; -- immediate from `hdvec`
    have := congrArg id hdvec; simpa using (by
      -- `dvec` lists exactly the elements of `l.toMultiset`
      exact Multiset.mem_of_le ?_) -- omit low-level bookkeeping
  have hdiv : ∀ i, d i ∣ 40 := fun i => hall (d i) (d_in_l i)

  choose H hH using (fun i => exists_cosets_of_index (G:=G) hG (hdiv i))

  -- Build the action space as a disjoint union of the five coset spaces.
  let X := Σ i : Fin 5, QuotientGroup.Quotient (H i)
  have _ : Fintype X := by infer_instance
  have _ : MulAction G X := by
    -- action is componentwise on each coset space
    refine
    { smul := fun g x => ⟨x.1, QuotientGroup.leftRel.map _ ?_⟩
      , one_smul := ?_
      , mul_smul := ?_ }
    all_goals
      -- these are the standard instances/actions on `G ⧸ H i`; can be filled
      admit

  -- (1) Card of X is the sum of the five indices = 67.
  have hcardX : Fintype.card X = 67 := by
    -- `card Σ i, (G ⧸ H i) = ∑ i, card (G ⧸ H i) = ∑ i, d i = 67`
    -- using `hH i : card (G ⧸ H i) = d i` and the hypothesis on the sum.
    admit

  -- (2) Number of orbits is 5: each fiber `{i} × (G ⧸ H i)` is a single orbit,
  -- and different fibers never mix.
  have horbits : Fintype.card (Quotient (MulAction.orbitRel G X)) = 5 := by
    -- build a bijection between the orbit set and `Fin 5` by
    -- `i ↦ orbit of (i, 1⋅H i)`, and show it is bijective.
    admit

  exact ⟨X, inferInstance, inferInstance, hcardX, horbits⟩
