import OMAReductions.R_oeis_a108068_R1

/-!
Step oeis-a108068.R1.H1: `6` is a value of the sequence.

`a n` counts the ordered pairs `(i, j)` of nonnegative integers with `i! * j! = n`, searched
over `range (n+1)` in both coordinates. At `n = 720 = 6!` the solutions are the six pairs
`(0,6) (1,6) (3,5) (5,3) (6,0) (6,1)`:

* `i >= 7` forces `i! >= 5040 > 720`, so `i! * j! > 720` — hence `i <= 6`, and likewise `j <= 6`;
* on `0 <= i, j <= 6` the kernel checks all 49 pairs and finds exactly those six.

The first point is the whole content of the step: without it the search space is 721^2 pairs.
-/

open OMA.S_oeis_a108068

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold a
  have big : ∀ k : ℕ, 7 ≤ k → 5040 ≤ Nat.factorial k := by
    intro k hk
    have h := Nat.factorial_le hk
    norm_num [Nat.factorial] at h ⊢
    exact h
  have key : ∀ i j : ℕ, i < 721 → j < 721 →
      Nat.factorial i * Nat.factorial j = 720 → i < 7 ∧ j < 7 := by
    intro i j hi hj hf
    constructor
    · by_contra hc
      have h7 : 7 ≤ i := by omega
      have h1 : 5040 ≤ Nat.factorial i := big i h7
      have h2 : 1 ≤ Nat.factorial j := Nat.factorial_pos j
      have h3 : 5040 ≤ Nat.factorial i * Nat.factorial j :=
        calc 5040 ≤ Nat.factorial i := h1
          _ = Nat.factorial i * 1 := by ring
          _ ≤ Nat.factorial i * Nat.factorial j := Nat.mul_le_mul_left _ h2
      rw [hf] at h3
      norm_num at h3
    · by_contra hc
      have h7 : 7 ≤ j := by omega
      have h1 : 5040 ≤ Nat.factorial j := big j h7
      have h2 : 1 ≤ Nat.factorial i := Nat.factorial_pos i
      have h3 : 5040 ≤ Nat.factorial i * Nat.factorial j :=
        calc 5040 ≤ Nat.factorial j := h1
          _ = Nat.factorial j * 1 := by ring
          _ ≤ Nat.factorial j * Nat.factorial i := Nat.mul_le_mul_left _ h2
          _ = Nat.factorial i * Nat.factorial j := by ring
      rw [hf] at h3
      norm_num at h3
  have hset : (Finset.range 721 ×ˢ Finset.range 721).filter
        (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)
      = (Finset.range 7 ×ˢ Finset.range 7).filter
        (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hf⟩
      exact ⟨key p.1 p.2 h1 h2 hf, hf⟩
    · rintro ⟨⟨h1, h2⟩, hf⟩
      exact ⟨⟨by omega, by omega⟩, hf⟩
  rw [hset]
  decide +kernel
