import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R3

/-!
Erdos1052, step: `2 ^ v₂(n) ≤ n ≤ B` forces `v₂(n) ≤ log₂ B` — take the base-2 logarithm of the
first inequality and use monotonicity of `Nat.log`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R3.H2: hypothesis of the reduction
-- Credit: @Hashflower

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R3.H2 := by
  intro n B hn hpow hnB
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans hpow hnB)
