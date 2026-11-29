import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R2
-- Credit: @Hashflower

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2.H1 := by
  intro x hx
  have h0 : (0 : ℝ) ≤ x := by linarith
  have h := Nat.ceil_lt_add_one h0
  have hc : (((⌈x⌉₊ + 1 : ℕ) : ℝ)) = ((⌈x⌉₊ : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc]
  linarith
