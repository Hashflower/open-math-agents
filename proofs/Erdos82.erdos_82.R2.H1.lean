import OMAReductions.R_Erdos82_erdos_82_R2

/-!
Erdos82 R2, step H1: the integer core `M (⌊log₂ n⌋ + 1) ≤ F n` for every `M` gives
`F n / log n → ∞`.

`log n ≤ (⌊log₂ n⌋ + 1) log 2 ≤ ⌊log₂ n⌋ + 1`, so `F n ≥ M(⌊log₂ n⌋ + 1) ≥ B log n` as soon as
`M ≥ B`.
-/

-- Step Erdos82.erdos_82.R2.H1: hypothesis H1 of the reduction
-- Credit: @Hashflower

open Filter

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2.H1 := by
  intro h
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := h (Nat.ceil B + 1)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hb := hN n hnN
  have hbR : ((Nat.ceil B + 1 : ℕ) : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ≤ (Erdos82.F n : ℝ) := by
    exact_mod_cast hb
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2 : (1 : ℝ) < (n : ℝ))
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hloglt : Real.log n < (((Nat.log 2 n : ℕ) : ℝ) + 1) * Real.log 2 := by
    have h1 : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_lt_log hnpos (by exact_mod_cast hlt)
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLnonneg : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) + 1 := by positivity
  have hlog_le : Real.log n ≤ ((Nat.log 2 n : ℕ) : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_left hlog2le hLnonneg
    linarith
  have hKB : B ≤ ((Nat.ceil B + 1 : ℕ) : ℝ) := by
    have h := Nat.le_ceil B
    push_cast
    linarith
  rw [le_div_iff₀ hlogn]
  nlinarith [hbR, hlog_le, hKB]
