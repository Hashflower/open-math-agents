import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2

/-!
Erdos142 …R32.H1.R1.H1.R2, step H2: a scale `j` with `m^3 ≤ 2^j` and `j^C ≤ m`.

Take `j = max J (3(log₂ m + 1))`. Then `m < 2^(log₂ m + 1)` gives `m^3 ≤ 2^(3(log₂ m + 1)) ≤ 2^j`,
and `j ≤ (J+3)(log₂ m + 1) ≤ 2(J+3)·log₂ m`, so `j^C ≤ (2(J+3))^C·L^C ≤ L^(C+1) ≤ m` once
`L = log₂ m` exceeds the constant `(2(J+3))^C`.
-/

-- Step Erdos142…R32.H1.R1.H1.R2.H2: hypothesis H2 of the reduction
-- Credit: @Hashflower

open Filter

/-- `k^C ≤ 2^k` for all large `k`. -/
private lemma pow_le_two_pow_eventually (C : ℕ) : ∀ᶠ k : ℕ in atTop, k ^ C ≤ 2 ^ k := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (r := 2) C (by norm_num)).eventuallyLE
  filter_upwards [h] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hk
  exact_mod_cast hk

/-- `(log₂ m)^C ≤ m` for all large `m`. -/
private lemma log_pow_le_eventually (C : ℕ) : ∀ᶠ m : ℕ in atTop, (Nat.log 2 m) ^ C ≤ m := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (pow_le_two_pow_eventually C)
  filter_upwards [eventually_ge_atTop (max K (K ^ C + 1))] with m hm
  have hmK : K ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : m ≠ 0 := by omega
  by_cases h : K ≤ Nat.log 2 m
  · exact le_trans (hK (Nat.log 2 m) h) (Nat.pow_log_le_self 2 hm1)
  · have hle : Nat.log 2 m ≤ K := by omega
    have hKc : K ^ C ≤ m := by
      have h1 : K ^ C ≤ K ^ C + 1 := Nat.le_succ _
      exact le_trans h1 (le_trans (le_max_right _ _) hm)
    exact le_trans (Nat.pow_le_pow_left hle C) hKc

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2.H2 := by
  intro C J
  obtain ⟨M, hM⟩ := eventually_atTop.1 (log_pow_le_eventually (C + 1))
  set D : ℕ := (2 * (J + 3)) ^ C with hD
  filter_upwards [eventually_ge_atTop (max M (2 ^ (D + 4)))] with m hm
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ^ (D + 4) ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : 0 < m := by
    have : 0 < 2 ^ (D + 4) := by positivity
    omega
  set L : ℕ := Nat.log 2 m with hLdef
  have hL : D + 4 ≤ L := Nat.le_log_of_pow_le (by norm_num) hm2
  refine ⟨max J (3 * (L + 1)), le_max_left _ _, ?_, ?_⟩
  · -- `m^3 ≤ 2^j`
    have hlt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hm3 : m ^ 3 ≤ (2 ^ (L + 1)) ^ 3 := Nat.pow_le_pow_left (le_of_lt hlt) 3
    have hmul : (2 ^ (L + 1)) ^ 3 = 2 ^ (3 * (L + 1)) := by rw [← pow_mul, mul_comm]
    have hexp : 3 * (L + 1) ≤ max J (3 * (L + 1)) := le_max_right _ _
    calc m ^ 3 ≤ (2 ^ (L + 1)) ^ 3 := hm3
      _ = 2 ^ (3 * (L + 1)) := hmul
      _ ≤ 2 ^ max J (3 * (L + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
  · -- `j^C ≤ m`
    set j : ℕ := max J (3 * (L + 1)) with hjdef
    have hL4 : 4 ≤ L := by omega
    have hj : j ≤ 2 * (J + 3) * L := by
      have h1 : J ≤ 2 * (J + 3) * L := by
        have h2 : J ≤ J + 3 := by omega
        have h3 : J + 3 ≤ (J + 3) * L := Nat.le_mul_of_pos_right _ (by omega)
        have h4 : (J + 3) * L ≤ 2 * (J + 3) * L := by nlinarith
        linarith
      have h2 : 3 * (L + 1) ≤ 2 * (J + 3) * L := by
        have h3 : 3 * (L + 1) ≤ 4 * L := by omega
        have h4 : 4 * L ≤ 2 * (J + 3) * L := by nlinarith
        linarith
      exact max_le h1 h2
    have hconst : D ≤ L := by omega
    have hD2 : (2 * (J + 3)) ^ C = D := rfl
    have hLm : L ^ (C + 1) ≤ m := hM m hmM
    calc j ^ C ≤ (2 * (J + 3) * L) ^ C := Nat.pow_le_pow_left hj C
      _ = (2 * (J + 3)) ^ C * L ^ C := by rw [Nat.mul_pow]
      _ = D * L ^ C := by rw [hD2]
      _ ≤ L * L ^ C := Nat.mul_le_mul_right _ hconst
      _ = L ^ (C + 1) := by rw [pow_succ, mul_comm]
      _ ≤ m := hLm
