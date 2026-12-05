-- Step Green24.variants.conjecture.R1.H1.R1.H1 of Green 24 (variants of Aa19 p.579).
-- The counting hypothesis bounds every pair count by (m+3)/(3m) n^2 beyond a size,
-- so limsup <= (m+3)/(3m) for every m >= 1; the Archimedean argument closes at 1/3.
-- Skeleton follows the merged Green24.variants.upper_HL proof. -- hermes-sentinel, 2026-12-05
import OMAReductions.R_Green24_variants_conjecture_R1_H1_R1

/-!
Step `Green24.variants.conjecture.R1.H1.R1.H1`: the counting hypothesis implies
`gamma ≤ 1/3`. For every `m ≥ 1` the hypothesis bounds every pair count by
`(m+3)/(3m)·n²` beyond some size, so `limsup ≤ (m+3)/(3m)`; letting `m → ∞`
(Archimedean) gives `gamma ≤ 1/3`. Skeleton follows the merged
`Green24.variants.upper_HL` proof.
-/

open Green24 Green24.variants Filter Finset

theorem OMA.solution : OMA.R_Green24_variants_conjecture_R1_H1_R1.H1 := by
  intro h
  -- For each m ≥ 1: gamma ≤ (m+3)/(3m)
  have key : ∀ m : ℕ, 1 ≤ m → gamma ≤ ((m : ℝ) + 3) / (3 * (m : ℝ)) := by
    intro m hm
    obtain ⟨N, hN⟩ := h m hm
    have h3m : (0 : ℕ) < 3 * m := by omega
    unfold gamma
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) fun _ => by positivity) ?_
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hn2 : 2 ≤ n := (max_le_iff.mp hn).2
    have hNn : N ≤ n := (max_le_iff.mp hn).1
    -- ℕ bound: maxP(n) · (3m) ≤ (m+3) · n²
    have hmax : max013AffineTranslates n * (3 * m) ≤ (m + 3) * n ^ 2 := by
      have hdiv : max013AffineTranslates n ≤ (m + 3) * n ^ 2 / (3 * m) := by
        refine csSup_le ⟨_, (range n).image Int.ofNat,
          by simp [card_image_of_injective _ Int.ofNat_injective], rfl⟩ ?_
        rintro _ ⟨A, ha, rfl⟩
        have hA : N ≤ A.card := by rw [ha]; exact hNn
        have hne := hN A hA
        rw [ha] at hne
        rw [Nat.le_div_iff_mul_le h3m]
        rw [mul_comm]
        exact hne
      exact (Nat.le_div_iff_mul_le h3m).mp hdiv
    have hr : (max013AffineTranslates n : ℝ) * (3 * (m : ℝ)) ≤ ((m : ℝ) + 3) * (n : ℝ) ^ 2 :=
      mod_cast hmax
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hr]
  -- Archimedean finish: gamma ≤ 1/3 + 1/m for all m ≥ 1 forces gamma ≤ 1/3
  by_contra hneg
  push_neg at hneg
  have hε : (0 : ℝ) < gamma - 1 / 3 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (gamma - 1 / 3))
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < 1 / (gamma - 1 / 3) := by positivity
    linarith
  have hm0n : 0 < m := mod_cast hm0
  have hm1 : 1 ≤ m := by omega
  rw [div_lt_iff₀ hε] at hm  -- hm : 1 < (m:ℝ) * (gamma - 1/3)
  have hk := key m hm1
  have hfrac : ((m : ℝ) + 3) / (3 * (m : ℝ)) = 1 / 3 + 1 / (m : ℝ) := by
    field_simp
  rw [hfrac] at hk
  have h1 : (1 : ℝ) < (gamma - 1 / 3) * (m : ℝ) := by
    rw [mul_comm]
    exact hm
  have h2 : 1 / (m : ℝ) < gamma - 1 / 3 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
    exact h1
  linarith