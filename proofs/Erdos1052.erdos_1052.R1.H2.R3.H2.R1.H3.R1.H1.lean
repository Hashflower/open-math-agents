import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1
-- Credit: @Hashflower
-- For an odd prime p the number 1 + p^e is even, so its 2-adic valuation is at least one.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1.H1 := by
  intro P e hP
  calc P.card = ∑ _p ∈ P, 1 := by simp
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
      refine Finset.sum_le_sum ?_
      intro p hp
      obtain ⟨hpr, hne⟩ := hP p hp
      have hodd : Odd (p ^ e p) := (hpr.odd_of_ne_two hne).pow
      obtain ⟨k, hk⟩ := hodd
      have h2 : 2 ∣ 1 + p ^ e p := ⟨k + 1, by omega⟩
      have hnz : 1 + p ^ e p ≠ 0 := by positivity
      exact (Nat.prime_two.dvd_iff_one_le_factorization hnz).mp h2
