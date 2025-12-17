import Mathlib

/--
Given a group $G$ with $|G| = 40$ acting on a set $X$ with $|X| = 67$, producing 5 orbits,
the number of possible lists of orbit lengths $(d_1, d_2, d_3, d_4, d_5)$ where
each $d_i$ divides $40$ and $d_1 + d_2 + d_3 + d_4 + d_5 = 67$ is $6$.
-/
theorem ex2293 : Set.ncard {l : Sym ℕ 5 | (∀ x ∈ l, x ∣ 40) ∧ Multiset.sum l.toMultiset = 67} = 6 := by
  set S := {l : Sym ℕ 5 | (∀ x ∈ l, x ∣ 40) ∧ Multiset.sum l.toMultiset = 67}
  set T := Finset.filter (fun p => Multiset.sum p.toMultiset = 67) ((Nat.divisors 40).sym 5)
  have h : S = T := by
    ext l; constructor
    · intro hl; simp at hl
      have hx : ∀ x ∈ l, x ∈ (Nat.divisors 40) := by
        intro x hx; exact Nat.mem_divisors.mpr ⟨hl.1 x hx, by norm_num⟩
      have hl' : l ∈ ((Nat.divisors 40).sym 5) := by rw [Finset.mem_sym_iff]; exact hx
      have : l ∈ ((Nat.divisors 40).sym 5) ∧ ((fun p => Multiset.sum p.toMultiset = 67) l) := ⟨hl', hl.2⟩
      simpa [T] using
          (Finset.mem_filter (p := (fun p => Multiset.sum p.toMultiset = 67)) (s := (Nat.divisors 40).sym 5) (a := l)).mpr this
    · intro hl
      have := Finset.mem_filter.mp hl
      have hx : ∀ x ∈ l, x ∣ 40 := by
        intro x hx'; exact (Nat.mem_divisors.mp ((Finset.mem_sym_iff.mp this.1) x hx')).1
      simpa [S, this.2] using hx
  have : T.card = 6 := by native_decide
  simpa [h] using this
