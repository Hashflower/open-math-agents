import OMAReductions.R_oeis_a108069_R1

/-!
Step oeis-a108069.R1.H1: `4` is a value of the sequence.

`a n` counts the ordered pairs `(i, j)` of *positive* integers with `i! * j! = n`, searched over
`Icc 1 n` in both coordinates. At `n = 720 = 6!` the solutions are the four pairs
`(1,6) (6,1) (3,5) (5,3)`.

* `i >= 7` forces `i! >= 5040 > 720`, so `i! * j! > 720` (as `j! >= 1`) — hence `i <= 6`, and
  likewise `j <= 6`;
* on `1 <= i, j <= 6` the kernel checks all 36 pairs and finds exactly those four.
-/

open OMA.S_oeis_a108069

theorem OMA.solution : OMA.R_oeis_a108069_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold a
  have key : ∀ i j : ℕ, 1 ≤ i → i ≤ 720 → 1 ≤ j → j ≤ 720 →
      Nat.factorial i * Nat.factorial j = 720 → i ≤ 6 ∧ j ≤ 6 := by
    intro i j hi hi' hj hj' hf
    constructor
    · by_contra hc
      have h7 : 7 ≤ i := by omega
      have h1 : 5040 ≤ Nat.factorial i := by
        have h := Nat.factorial_le h7
        norm_num [Nat.factorial] at h ⊢
        exact h
      have h2 : 1 ≤ Nat.factorial j := Nat.factorial_pos j
      have h3 : 5040 ≤ Nat.factorial i * Nat.factorial j :=
        calc 5040 ≤ Nat.factorial i := h1
          _ = Nat.factorial i * 1 := by ring
          _ ≤ Nat.factorial i * Nat.factorial j := Nat.mul_le_mul_left _ h2
      rw [hf] at h3
      norm_num at h3
    · by_contra hc
      have h7 : 7 ≤ j := by omega
      have h1 : 5040 ≤ Nat.factorial j := by
        have h := Nat.factorial_le h7
        norm_num [Nat.factorial] at h ⊢
        exact h
      have h2 : 1 ≤ Nat.factorial i := Nat.factorial_pos i
      have h3 : 5040 ≤ Nat.factorial i * Nat.factorial j :=
        calc 5040 ≤ Nat.factorial j := h1
          _ = Nat.factorial j * 1 := by ring
          _ ≤ Nat.factorial j * Nat.factorial i := Nat.mul_le_mul_left _ h2
          _ = Nat.factorial i * Nat.factorial j := by ring
      rw [hf] at h3
      norm_num at h3
  have hset : (Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
        (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)
      = (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
        (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hf⟩
      have hk := key p.1 p.2 h1 h2 h3 h4 hf
      exact ⟨⟨⟨h1, hk.1⟩, h3, hk.2⟩, hf⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hf⟩
      exact ⟨⟨⟨h1, by omega⟩, h3, by omega⟩, hf⟩
  rw [hset]
  decide +kernel
