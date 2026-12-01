import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1

/-!
Erdos142 …R50.H1.R1.H1.R1, step H2: a binary scale large enough to encode a polynomial palette
still keeps every fixed power bounded by the dyadic interval exponent.

`k^C ≤ 2^k` eventually (a power is little-o of an exponential), so with `L = log₂ m` we get
`L^(C+1) ≤ m`. Take `s = p·(log₂(m+1)+1) + 1`: then `(m+1)^p ≤ 2^s`, while `s ≤ 2(t+p+1)L`, so
`s^C ≤ (2(t+p+1))^C · L^C ≤ L · L^C = L^(C+1) ≤ m` once `L` exceeds the constant `(2(t+p+1))^C`.
-/

-- Step Erdos142…R50.H1.R1.H1.R1.H2: hypothesis H2 of the reduction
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
    OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1.H2 := by
  intro C p t
  obtain ⟨M, hM⟩ := eventually_atTop.1 (log_pow_le_eventually (C + 1))
  -- `L = log₂ m` must exceed the constant `(2(t+p+1))^C`, ensured by `m ≥ 2^(that + 4)`
  set D : ℕ := (2 * (t + p + 1)) ^ C with hD
  filter_upwards [eventually_ge_atTop (max M (2 ^ (D + 4)))] with m hm
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ^ (D + 4) ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : 0 < m := by
    have : 0 < 2 ^ (D + 4) := by positivity
    omega
  have hL : D + 4 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm2
  have hlogsucc : Nat.log 2 (m + 1) ≤ Nat.log 2 m + 1 := by
    have hle : m + 1 ≤ m * 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    rwa [Nat.log_mul_base (by norm_num) (by omega : m ≠ 0)] at h1
  refine ⟨max t (p * (Nat.log 2 (m + 1) + 1) + 1), le_max_left _ _, ?_, ?_⟩
  · -- `(m+1)^p ≤ 2^s`, because `s ≥ p·(log₂(m+1)+1)`
    have hlt : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (m + 1)
    have hstep : (m + 1) ^ p ≤ (2 ^ (Nat.log 2 (m + 1) + 1)) ^ p :=
      Nat.pow_le_pow_left (le_of_lt hlt) p
    have hmul : (2 ^ (Nat.log 2 (m + 1) + 1)) ^ p = 2 ^ (p * (Nat.log 2 (m + 1) + 1)) := by
      rw [← pow_mul, mul_comm]
    have hexp : p * (Nat.log 2 (m + 1) + 1) ≤ max t (p * (Nat.log 2 (m + 1) + 1) + 1) := by omega
    calc (m + 1) ^ p ≤ (2 ^ (Nat.log 2 (m + 1) + 1)) ^ p := hstep
      _ = 2 ^ (p * (Nat.log 2 (m + 1) + 1)) := hmul
      _ ≤ 2 ^ max t (p * (Nat.log 2 (m + 1) + 1) + 1) :=
          Nat.pow_le_pow_right (by norm_num) hexp
  · -- `s^C ≤ m`
    set s : ℕ := max t (p * (Nat.log 2 (m + 1) + 1) + 1) with hsdef
    set L : ℕ := Nat.log 2 m with hLdef
    have hL4 : 4 ≤ L := by omega
    -- `s ≤ 2(t+p+1)L`
    have hs1 : t ≤ 2 * (t + p + 1) * L := by
      have h1 : t ≤ t + p + 1 := by omega
      have h2 : t + p + 1 ≤ (t + p + 1) * L := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : (t + p + 1) * L ≤ 2 * (t + p + 1) * L := by
        have : (t + p + 1) * L * 1 ≤ (t + p + 1) * L * 2 :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith [this]
      linarith
    have hs2 : p * (Nat.log 2 (m + 1) + 1) + 1 ≤ 2 * (t + p + 1) * L := by
      have hstep1 : Nat.log 2 (m + 1) + 1 ≤ L + 2 := by omega
      have hstep2 : p * (Nat.log 2 (m + 1) + 1) ≤ p * (L + 2) := Nat.mul_le_mul_left p hstep1
      have hstep3 : p * (L + 2) + (L + 2) = (p + 1) * (L + 2) := by ring
      have hstep4 : L + 2 ≤ 2 * L := by omega
      have hstep5 : (p + 1) * (L + 2) ≤ (p + 1) * (2 * L) := Nat.mul_le_mul_left _ hstep4
      have hstep6 : (p + 1) * (2 * L) ≤ (t + p + 1) * (2 * L) :=
        Nat.mul_le_mul_right _ (by omega)
      have hstep7 : (t + p + 1) * (2 * L) = 2 * (t + p + 1) * L := by ring
      omega
    have hsle : s ≤ 2 * (t + p + 1) * L := max_le hs1 hs2
    -- the constant is below `L`
    have hconst : D ≤ L := by omega
    have hD2 : (2 * (t + p + 1)) ^ C = D := rfl
    have hLm : L ^ (C + 1) ≤ m := hM m hmM
    calc s ^ C ≤ (2 * (t + p + 1) * L) ^ C := Nat.pow_le_pow_left hsle C
      _ = (2 * (t + p + 1)) ^ C * L ^ C := by rw [Nat.mul_pow]
      _ = D * L ^ C := by rw [hD2]
      _ ≤ L * L ^ C := Nat.mul_le_mul_right _ hconst
      _ = L ^ (C + 1) := by rw [pow_succ, mul_comm]
      _ ≤ m := hLm
