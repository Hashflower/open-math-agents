import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1
-- Credit: @Hashflower

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p i h1 h2 h3
  rw [padicValNat.eq_zero_iff]
  refine Or.inr (Or.inr ?_)
  intro hdvd
  have hpos : 0 < n - i := by omega
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
