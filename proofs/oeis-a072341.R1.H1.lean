import OMAReductions.R_oeis_a072341_R1

/-!
Step oeis-a072341.R1.H1: the finite range `n ≤ 60`.

`sigma n` is a divisor sum and `Nat.Prime` is decidable, so a single kernel evaluation over
`Finset.Icc 1 60` checks every case of the range; the hypothesis `1 ≤ n` supplies the left end.

The least witness is small throughout: the maximum over the range is k = 10, at n = 16 and
n = 25, far below the bound k ≤ n the statement asks for.
-/

open OMA.S_oeis_a072341

theorem OMA.solution : OMA.R_oeis_a072341_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 1 60, ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
    decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨h2, h1⟩)
