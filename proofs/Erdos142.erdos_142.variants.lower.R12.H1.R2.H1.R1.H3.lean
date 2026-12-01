import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1

/-!
Erdos142 …R12.H1.R2.H1.R1, step H3: `(3j)^C ≤ 2^j` for all large `j`.

`j ↦ j^C` is little-o of `j ↦ 2^j` (`isLittleO_pow_const_const_pow_of_one_lt`), so
`(3j)^C = 3^C · j^C` is too, hence below `2^j` eventually.
-/

-- Step Erdos142…R12.H1.R2.H1.R1.H3: hypothesis H3 of the reduction
-- Credit: @Hashflower

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1.H3 := by
  intro C
  have hbase : (fun j : ℕ => (j : ℝ) ^ C) =o[atTop] (fun j : ℕ => (2 : ℝ) ^ j) :=
    isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) C (by norm_num)
  have hmul : (fun j : ℕ => (3 : ℝ) ^ C * (j : ℝ) ^ C) =o[atTop] (fun j : ℕ => (2 : ℝ) ^ j) :=
    hbase.const_mul_left _
  have heq : (fun j : ℕ => (((3 * j : ℕ) : ℝ) ^ C)) =ᶠ[atTop]
      (fun j : ℕ => (3 : ℝ) ^ C * (j : ℝ) ^ C) := by
    filter_upwards with j
    push_cast
    ring
  have h1 : (fun j : ℕ => (((3 * j : ℕ) : ℝ) ^ C)) =o[atTop] (fun j : ℕ => (2 : ℝ) ^ j) :=
    heq.trans_isLittleO hmul
  filter_upwards [h1.eventuallyLE] with j hj
  have hf : (0 : ℝ) ≤ (((3 * j : ℕ) : ℝ)) ^ C := pow_nonneg (Nat.cast_nonneg _) C
  have hg : (0 : ℝ) ≤ (2 : ℝ) ^ j := pow_nonneg (by norm_num) j
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf, abs_of_nonneg hg] at hj
  exact_mod_cast hj
