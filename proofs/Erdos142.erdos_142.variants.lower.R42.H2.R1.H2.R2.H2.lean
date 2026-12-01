import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2

/-!
Erdos142 …R42.H2.R1.H2.R2, step H2: `(log₂(4j²(j+1)) + 2)^C ≤ 2j` for all large `j`.

Since `j ≤ 2^(log₂ j + 1)`, `4j²(j+1) ≤ 8j³ ≤ 2^(3(log₂ j + 1) + 3)`, so the logarithm is at most
`3L+6` with `L = log₂ j`. Then `(3L+8)^C ≤ (11L)^C = 11^C L^C ≤ L^(C+1) ≤ j` once `L ≥ 11^C`.
-/

-- Step Erdos142…R42.H2.R1.H2.R2.H2: hypothesis H2 of the reduction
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
    OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2.H2 := by
  intro C
  obtain ⟨M, hM⟩ := eventually_atTop.1 (log_pow_le_eventually (C + 1))
  set D : ℕ := 11 ^ C with hD
  filter_upwards [eventually_ge_atTop (max M (2 ^ (D + 4)))] with j hj
  have hjM : M ≤ j := le_trans (le_max_left _ _) hj
  have hj2 : 2 ^ (D + 4) ≤ j := le_trans (le_max_right _ _) hj
  have hjpos : 0 < j := lt_of_lt_of_le (by positivity : (0 : ℕ) < 2 ^ (D + 4)) hj2
  set L : ℕ := Nat.log 2 j with hLdef
  have hL : D + 4 ≤ L := Nat.le_log_of_pow_le (by norm_num) hj2
  have hL1 : 1 ≤ L := by
    have hD1 : 1 ≤ D := Nat.one_le_pow C 11 (by norm_num)
    omega
  have hjL : j ≤ 2 ^ (L + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) j)
  -- `4j²(j+1) ≤ 2^(3(L+1)+3)`
  have hj3 : j ^ 3 ≤ (2 ^ (L + 1)) ^ 3 := Nat.pow_le_pow_left hjL 3
  have hj3' : (2 ^ (L + 1)) ^ 3 = 2 ^ (3 * (L + 1)) := by rw [← pow_mul]; congr 1; ring
  have hprod : 4 * j ^ 2 * (j + 1) ≤ 2 ^ (3 * (L + 1) + 3) := by
    have h1 : 4 * j ^ 2 * (j + 1) ≤ 8 * j ^ 3 := by nlinarith
    have h2 : (8 : ℕ) * j ^ 3 = 2 ^ 3 * j ^ 3 := by norm_num
    have h3 : 2 ^ 3 * j ^ 3 ≤ 2 ^ 3 * 2 ^ (3 * (L + 1)) :=
      Nat.mul_le_mul_left _ (le_trans hj3 (le_of_eq hj3'))
    have h4 : 2 ^ 3 * 2 ^ (3 * (L + 1)) = 2 ^ (3 * (L + 1) + 3) := by
      rw [← pow_add]; congr 1; ring
    linarith [h1, h2, h3, h4]
  -- bound the logarithm
  have hne : 4 * j ^ 2 * (j + 1) ≠ 0 := by positivity
  have hlog : Nat.log 2 (4 * j ^ 2 * (j + 1)) ≤ 3 * (L + 1) + 3 := by
    have hlt : 4 * j ^ 2 * (j + 1) < 2 ^ (3 * (L + 1) + 3 + 1) := by
      have hmono : 2 ^ (3 * (L + 1) + 3) < 2 ^ (3 * (L + 1) + 3 + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact lt_of_le_of_lt hprod hmono
    have := Nat.log_lt_of_lt_pow (b := 2) hne hlt
    omega
  -- `(3L+8)^C ≤ 2j`
  have hconst : D ≤ L := by omega
  have hD2 : 11 ^ C = D := rfl
  have hstep : Nat.log 2 (4 * j ^ 2 * (j + 1)) + 2 ≤ 11 * L := by omega
  have hLm : L ^ (C + 1) ≤ j := hM j hjM
  calc (Nat.log 2 (4 * j ^ 2 * (j + 1)) + 2) ^ C ≤ (11 * L) ^ C := Nat.pow_le_pow_left hstep C
    _ = 11 ^ C * L ^ C := by rw [Nat.mul_pow]
    _ = D * L ^ C := by rw [hD2]
    _ ≤ L * L ^ C := Nat.mul_le_mul_right _ hconst
    _ = L ^ (C + 1) := by rw [pow_succ, mul_comm]
    _ ≤ j := hLm
    _ ≤ 2 * j := by omega
