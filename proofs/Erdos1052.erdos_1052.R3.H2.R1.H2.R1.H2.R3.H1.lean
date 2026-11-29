import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3
-- Credit: @Hashflower

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro p e
  rw [Nat.coprime_comm, Nat.add_comm 1 (p ^ e)]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
