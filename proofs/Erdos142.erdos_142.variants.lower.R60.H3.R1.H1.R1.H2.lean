import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1

/-!
Erdos142 ...R60.H3.R1.H1.R1, step H2: (3m + C)^C <= 2^m for all large m.

For m >= C one has 3m + C <= 4m, so (3m+C)^C <= 4^C * m^C, and m^C is little-o of 2^m
(`isLittleO_pow_const_const_pow_of_one_lt`).
-/

-- Step Erdos142...R60.H3.R1.H1.R1.H2: hypothesis H2 of the reduction
-- Credit: @Hashflower

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1.H2 := by
  intro C
  have hbase : (fun m : ℕ => (m : ℝ) ^ C) =o[atTop] (fun m : ℕ => (2 : ℝ) ^ m) :=
    isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) C (by norm_num)
  have hmul : (fun m : ℕ => (4 : ℝ) ^ C * (m : ℝ) ^ C) =o[atTop]
      (fun m : ℕ => (2 : ℝ) ^ m) :=
    hbase.const_mul_left _
  obtain ⟨M, hM⟩ := eventually_atTop.1 hmul.eventuallyLE
  refine ⟨max M C, fun m hm => ?_⟩
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hmC : C ≤ m := le_trans (le_max_right _ _) hm
  have hstep : ((3 * m + C : ℕ) : ℝ) ^ C ≤ ((4 * m : ℕ) : ℝ) ^ C := by
    refine pow_le_pow_left₀ (by positivity) ?_ C
    have : 3 * m + C ≤ 4 * m := by omega
    exact_mod_cast this
  have hb : (0 : ℝ) ≤ (4 : ℝ) ^ C * (m : ℝ) ^ C := by positivity
  have hg : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hM' := hM m hmM
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hg] at hM'
  have h4 : ((4 * m : ℕ) : ℝ) ^ C = (4 : ℝ) ^ C * (m : ℝ) ^ C := by
    push_cast; ring
  have hfin : ((3 * m + C : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ m := by
    calc ((3 * m + C : ℕ) : ℝ) ^ C ≤ ((4 * m : ℕ) : ℝ) ^ C := hstep
      _ = (4 : ℝ) ^ C * (m : ℝ) ^ C := h4
      _ ≤ (2 : ℝ) ^ m := hM'
  exact_mod_cast hfin
