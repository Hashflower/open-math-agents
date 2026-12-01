import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2

/-!
Erdos142 …R13.H2.R1.H2.R2, step H2: a scale `m` with `j^3 + 1 ≤ 2^m` and `m^C ≤ j`.

Take `m = max M (3(log₂ j + 1))`. Then `j + 1 ≤ 2^(log₂ j + 1)` gives
`j^3 + 1 ≤ (j+1)^3 ≤ 2^(3(log₂ j + 1)) ≤ 2^m`, and `m ≤ (M+4)(log₂ j + 1) ≤ 2(M+4)·log₂ j`, so
`m^C ≤ (2(M+4))^C·L^C ≤ L^(C+1) ≤ j` once `L = log₂ j` exceeds `(2(M+4))^C`.
-/

-- Step Erdos142…R13.H2.R1.H2.R2.H2: hypothesis H2 of the reduction
-- Credit: @Hashflower

open Filter

/-- `k^C ≤ 2^k` for all large `k`. -/
private lemma pow_le_two_pow_eventually (C : ℕ) : ∀ᶠ k : ℕ in atTop, k ^ C ≤ 2 ^ k := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (r := 2) C (by norm_num)).eventuallyLE
  filter_upwards [h] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hk
  exact_mod_cast hk

/-- `(log₂ k)^C ≤ k` for all large `k`. -/
private lemma log_pow_le_eventually (C : ℕ) : ∀ᶠ k : ℕ in atTop, (Nat.log 2 k) ^ C ≤ k := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (pow_le_two_pow_eventually C)
  filter_upwards [eventually_ge_atTop (max K (K ^ C + 1))] with k hk
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : k ≠ 0 := by omega
  by_cases h : K ≤ Nat.log 2 k
  · exact le_trans (hK (Nat.log 2 k) h) (Nat.pow_log_le_self 2 hk1)
  · have hle : Nat.log 2 k ≤ K := by omega
    have hKc : K ^ C ≤ k := by
      have h1 : K ^ C ≤ K ^ C + 1 := Nat.le_succ _
      exact le_trans h1 (le_trans (le_max_right _ _) hk)
    exact le_trans (Nat.pow_le_pow_left hle C) hKc

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2.H2 := by
  intro C M
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (log_pow_le_eventually (C + 1))
  set D : ℕ := (2 * (M + 4)) ^ C with hD
  filter_upwards [eventually_ge_atTop (max M₀ (2 ^ (D + 4)))] with j hj
  have hjM₀ : M₀ ≤ j := le_trans (le_max_left _ _) hj
  have hj2 : 2 ^ (D + 4) ≤ j := le_trans (le_max_right _ _) hj
  set L : ℕ := Nat.log 2 j with hLdef
  have hL : D + 4 ≤ L := Nat.le_log_of_pow_le (by norm_num) hj2
  refine ⟨max M (3 * (L + 1)), le_max_left _ _, ?_, ?_⟩
  · -- `j^3 + 1 ≤ 2^m`
    have hlt : j < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    have hsucc : j + 1 ≤ 2 ^ (L + 1) := hlt
    have hcube : j ^ 3 + 1 ≤ (j + 1) ^ 3 := by nlinarith
    have hmono : (j + 1) ^ 3 ≤ (2 ^ (L + 1)) ^ 3 := Nat.pow_le_pow_left hsucc 3
    have hmul : (2 ^ (L + 1)) ^ 3 = 2 ^ (3 * (L + 1)) := by rw [← pow_mul, mul_comm]
    have hexp : 3 * (L + 1) ≤ max M (3 * (L + 1)) := le_max_right _ _
    calc j ^ 3 + 1 ≤ (j + 1) ^ 3 := hcube
      _ ≤ (2 ^ (L + 1)) ^ 3 := hmono
      _ = 2 ^ (3 * (L + 1)) := hmul
      _ ≤ 2 ^ max M (3 * (L + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
  · -- `m^C ≤ j`
    set m : ℕ := max M (3 * (L + 1)) with hmdef
    have hL4 : 4 ≤ L := by omega
    have hm : m ≤ 2 * (M + 4) * L := by
      have h1 : M ≤ 2 * (M + 4) * L := by
        have h2 : M ≤ M + 4 := by omega
        have h3 : M + 4 ≤ (M + 4) * L := Nat.le_mul_of_pos_right _ (by omega)
        have h4 : (M + 4) * L ≤ 2 * (M + 4) * L := by nlinarith
        linarith
      have h2 : 3 * (L + 1) ≤ 2 * (M + 4) * L := by
        have h3 : 3 * (L + 1) ≤ 4 * L := by omega
        have h4 : 4 * L ≤ 2 * (M + 4) * L := by nlinarith
        linarith
      exact max_le h1 h2
    have hconst : D ≤ L := by omega
    have hD2 : (2 * (M + 4)) ^ C = D := rfl
    have hLm : L ^ (C + 1) ≤ j := hM₀ j hjM₀
    calc m ^ C ≤ (2 * (M + 4) * L) ^ C := Nat.pow_le_pow_left hm C
      _ = (2 * (M + 4)) ^ C * L ^ C := by rw [Nat.mul_pow]
      _ = D * L ^ C := by rw [hD2]
      _ ≤ L * L ^ C := Nat.mul_le_mul_right _ hconst
      _ = L ^ (C + 1) := by rw [pow_succ, mul_comm]
      _ ≤ j := hLm
