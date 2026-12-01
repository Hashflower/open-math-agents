import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2

/-!
Erdos853 (ii) R2, step H1: the integer bound `n^K ≤ 2^(r n)` for every `K` gives
`r n / log n → ∞`.

Take logarithms of `n^(K+1) ≤ 2^(r n)`: `(K+1) log n ≤ r n · log 2 ≤ r n`, so `r n ≥ B log n`
as soon as `K ≥ B`.
-/

-- Step Erdos853.erdos_853.parts.ii.R2.H1: hypothesis H1 of the reduction
-- Credit: @Hashflower

open Filter

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R2.H1 := by
  intro h
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := h (Nat.ceil B + 1)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hb := hN n hnN
  have hbR : (n : ℝ) ^ (Nat.ceil B + 1) ≤ (2 : ℝ) ^ Erdos853.r n := by exact_mod_cast hb
  have h1 : Real.log ((n : ℝ) ^ (Nat.ceil B + 1)) ≤ Real.log ((2 : ℝ) ^ Erdos853.r n) :=
    Real.log_le_log (by positivity) hbR
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2 : (1 : ℝ) < n)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hrn : (0 : ℝ) ≤ (Erdos853.r n : ℝ) := by positivity
  have h2 : ((Nat.ceil B : ℝ) + 1) * Real.log n ≤ (Erdos853.r n : ℝ) := by
    have hmul : (Erdos853.r n : ℝ) * Real.log 2 ≤ (Erdos853.r n : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left hlog2le hrn
    linarith
  have hKB : B ≤ ((Nat.ceil B : ℝ) + 1) := by
    have hle := Nat.le_ceil B
    linarith
  have h3 : B * Real.log n ≤ (Erdos853.r n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hKB (le_of_lt hlogn)
    linarith
  rw [le_div_iff₀ hlogn]
  linarith
