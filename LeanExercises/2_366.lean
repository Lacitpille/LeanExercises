import Mathlib

/--
The fundamental group $\pi_1(\mathbb{R}\backslash\{0\},1)$ is trivial, i.e., $\pi_1(\mathbb{R}\backslash\{0\},1) = 0$.
-/

-- The fundamental group of a simply connected space is trivial
lemma FG_trivial_of_simp_conn {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) : Subsingleton (FundamentalGroup X x) := by
  refine ⟨?_⟩; intro a b
  -- simply connectedness implies that there is only one path from $x$ to itself up to homotopy
  have : Subsingleton (Path.Homotopic.Quotient x x) := by infer_instance
  -- hence any two elements of the fundamental group (automorphisms of $x$ in the fundamental groupoid)
  -- viewed as homotopy classes of paths (morphisms $x → x$ in the fundamental groupoid) are equal
  have h : FundamentalGroup.toPath (X := TopCat.of X) (x := x) a =
      FundamentalGroup.toPath (X := TopCat.of X) (x := x) b := Subsingleton.elim _ _
  exact CategoryTheory.Iso.ext h

theorem ex366 : Subsingleton (FundamentalGroup (Set.Ioi (0 : ℝ)) ⟨1 , by norm_num⟩) := by
  -- $(0,\infty)$ is simply connected
  have : SimplyConnectedSpace (Set.Ioi (0 : ℝ)) := by
    -- since $(0,\infty)$ is contractible, which is a consequence of its convexity
    have : ContractibleSpace (Set.Ioi (0 : ℝ)) := Convex.contractibleSpace (convex_Ioi 0) Set.nonempty_Ioi
    infer_instance
  -- apply the lemma
  exact FG_trivial_of_simp_conn _
