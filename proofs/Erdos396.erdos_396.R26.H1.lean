import OMAReductions.R_Erdos396_erdos_396_R26
import Mathlib

/-!
# Step `Erdos396.erdos_396.R26.H1`: Kummer carries, Legendre jumps, digit-sum duality

Every clause of `H1` is a consequence of three classical theorems that Mathlib already proves, so the
content here is the reduction of each clause to them, not new mathematics.

Let `b = Nat.log p (2 * n) + 1` and `s_p x = (p.digits x).sum` for a prime `p`.

* **Kummer half-interval carries.** `Nat.factorization_choose` at `n := 2 * n`, `k := n` reads
  `(n.centralBinom).factorization p = #{i ∈ Ico 1 b | p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i}`,
  and `2 * n - n = n` turns the filter into `p ^ i ≤ 2 * (n % p ^ i)`.
* **Legendre quotient-jump sum.** `Nat.factorization_mul` on `descFactorial (k + 1) * (n - (k + 1))! = n!`
  combines `Nat.factorization_factorial` at `n` and at `n - (k + 1)`; the two sums share the range
  `Ico 1 b`, and each term difference is `n / p ^ i - (n - (k + 1)) / p ^ i`.
* **`(p - 1)` digit-sum duality for `centralBinom`.** Kummer's theorem in digit form
  (`sub_one_mul_padicValNat_choose_eq_sub_sum_digits` at `k = n`) gives
  `(p - 1) * v = s_p n + s_p n - s_p (2 * n)`, and `s_p (2 * n) ≤ 2 * s_p n` — which follows from
  Legendre's formula applied to `centralBinom n * n! * n! = (2 * n)!` — removes the truncation.
* **`(p - 1)` digit-sum duality for `descFactorial`.** Legendre's formula on `n!` and on
  `(n - (k + 1))!` subtracted, then `omega` with `s_p x ≤ x`.
* **Divisibility equivalence.** `Nat.factorization_le_iff_dvd` turns `descFactorial (k + 1) ∣ centralBinom`
  into a pointwise comparison of factorizations; at a prime `p` the two duality identities above
  convert `(p - 1) * v_desc ≤ (p - 1) * v_central` into the digit-sum inequality and back, and at a
  non-prime the factorization is `0`.
-/

namespace OMA

open Nat

namespace S396

theorem carries (n p : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
  have h2n : 2 * n - n = n := by omega
  have h := Nat.factorization_choose (p := p) (n := 2 * n) (k := n)
      (b := Nat.log p (2 * n) + 1) hp (by omega) (Nat.lt_succ_self _)
  rw [Nat.centralBinom, h]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [h2n]
  omega

theorem jumps (k n : ℕ) (hkn : k < n) (p : ℕ) (hp : p.Prime) :
    (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i) := by
  have hkn1 : k + 1 ≤ n := by omega
  have hcle : n - (k + 1) ≤ n := by omega
  have hsplit : n.descFactorial (k + 1) * ((n - (k + 1))!) = (n)! := by
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial hkn1
  have hdesc0 : n.descFactorial (k + 1) ≠ 0 := by
    have hpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr hkn1
    omega
  have hf0 : ((n - (k + 1))!) ≠ 0 := Nat.factorial_ne_zero _
  have hlog : Nat.log p n < Nat.log p (2 * n) + 1 := by
    have := Nat.log_mono_right (b := p) (n := n) (m := 2 * n) (by omega)
    omega
  have hlog2 : Nat.log p (n - (k + 1)) < Nat.log p (2 * n) + 1 := by
    have h1 := Nat.log_mono_right (b := p) (n := n - (k + 1)) (m := n) hcle
    omega
  have hmul : (n.descFactorial (k + 1)).factorization p + ((n - (k + 1))!).factorization p
      = ((n)!).factorization p := by
    have h := Nat.factorization_mul (a := n.descFactorial (k + 1)) (b := ((n - (k + 1))!))
      hdesc0 hf0
    have h2 : (n.descFactorial (k + 1) * ((n - (k + 1))!)).factorization p
        = (n.descFactorial (k + 1)).factorization p + ((n - (k + 1))!).factorization p := by
      rw [h]; rfl
    rw [hsplit] at h2
    omega
  rw [Nat.factorization_factorial hp hlog, Nat.factorization_factorial hp hlog2] at hmul
  have hsum : ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ i
      = (∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n - (k + 1)) / p ^ i)
        + ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : (n - (k + 1)) / p ^ i ≤ n / p ^ i := Nat.div_le_div_right hcle
    omega
  omega

theorem digit_centralBinom (n p : ℕ) (hp : p.Prime) :
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum
      = 2 * (p.digits n).sum := by
  have hle : n ≤ 2 * n := by omega
  have hpI : Fact p.Prime := ⟨hp⟩
  have hc0 : n.centralBinom ≠ 0 := by
    have hpos : 0 < (n.centralBinom) := by
      rw [Nat.centralBinom]
      exact Nat.choose_pos hle
    omega
  have hf0 : ((n)!) ≠ 0 := Nat.factorial_ne_zero _
  have hprod : n.centralBinom * (n)! * (n)! = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) hle
    rw [show 2 * n - n = n from by omega] at h
    simpa [Nat.centralBinom] using h
  have hfac : ((2 * n)!).factorization p
      = (n.centralBinom).factorization p + 2 * ((n)!).factorization p := by
    have h1 : (n.centralBinom * (n)!).factorization p
        = (n.centralBinom).factorization p + ((n)!).factorization p := by
      rw [Nat.factorization_mul (a := n.centralBinom) (b := ((n)!)) hc0 hf0]; rfl
    have h2 : (n.centralBinom * (n)! * (n)!).factorization p
        = (n.centralBinom * (n)!).factorization p + ((n)!).factorization p := by
      rw [Nat.factorization_mul (a := n.centralBinom * (n)!) (b := ((n)!))
        (mul_ne_zero hc0 hf0) hf0]; rfl
    rw [hprod] at h2
    rw [h2, h1]
    omega
  have hL2 : (p - 1) * ((2 * n)!).factorization p = 2 * n - (p.digits (2 * n)).sum :=
    Nat.sub_one_mul_factorization_factorial (n := 2 * n) hp
  have hL1 : (p - 1) * ((n)!).factorization p = n - (p.digits n).sum :=
    Nat.sub_one_mul_factorization_factorial (n := n) hp
  have hs2 : (p.digits (2 * n)).sum ≤ 2 * (p.digits n).sum := by
    set V1 := ((n)!).factorization p with hV1
    set V2 := ((2 * n)!).factorization p with hV2
    set vc := (n.centralBinom).factorization p with hvc
    have hfac' : V2 = vc + 2 * V1 := by rw [hV2, hV1, hvc]; exact hfac
    have e2 : (p - 1) * V2 = 2 * n - (p.digits (2 * n)).sum := by rw [hV2]; exact hL2
    have e1 : (p - 1) * V1 = n - (p.digits n).sum := by rw [hV1]; exact hL1
    set A := (p - 1) * vc with hA
    have key : 2 * n - (p.digits (2 * n)).sum = A + 2 * (n - (p.digits n).sum) := by
      rw [← e2, hfac']
      rw [show (p - 1) * (vc + 2 * V1) = A + 2 * ((p - 1) * V1) by rw [hA]; ring]
      rw [e1]
    have b1 : (p.digits (2 * n)).sum ≤ 2 * n := Nat.digit_sum_le p (2 * n)
    have b2 : (p.digits n).sum ≤ n := Nat.digit_sum_le p n
    have h1 : 2 * (n - (p.digits n).sum) ≤ 2 * n - (p.digits (2 * n)).sum := by omega
    have h2 : 2 * (n - (p.digits n).sum) = 2 * n - 2 * (p.digits n).sum := by omega
    omega
  have hpad : (p - 1) * (n.centralBinom).factorization p
      = (p.digits n).sum + (p.digits n).sum - (p.digits (2 * n)).sum := by
    have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := n)
      (n := 2 * n) hle
    rw [show 2 * n - n = n from by omega] at h
    rw [← Nat.factorization_def ((2 * n).choose n) hp, ← Nat.centralBinom_eq_two_mul_choose n] at h
    exact h
  omega

theorem digit_descFactorial (k n : ℕ) (hkn : k < n) (p : ℕ) (hp : p.Prime) :
    (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum
      = (k + 1) + (p.digits (n - (k + 1))).sum := by
  have hkn1 : k + 1 ≤ n := by omega
  have hsplit : n.descFactorial (k + 1) * ((n - (k + 1))!) = (n)! := by
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial hkn1
  have hdesc0 : n.descFactorial (k + 1) ≠ 0 := by
    have hpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr hkn1
    omega
  have hf0 : ((n - (k + 1))!) ≠ 0 := Nat.factorial_ne_zero _
  have hmul : (n.descFactorial (k + 1)).factorization p + ((n - (k + 1))!).factorization p
      = ((n)!).factorization p := by
    have h := Nat.factorization_mul (a := n.descFactorial (k + 1)) (b := ((n - (k + 1))!))
      hdesc0 hf0
    have h2 : (n.descFactorial (k + 1) * ((n - (k + 1))!)).factorization p
        = (n.descFactorial (k + 1)).factorization p + ((n - (k + 1))!).factorization p := by
      rw [h]; rfl
    rw [hsplit] at h2
    omega
  have hL2 : (p - 1) * ((n)!).factorization p = n - (p.digits n).sum :=
    Nat.sub_one_mul_factorization_factorial (n := n) hp
  have hL1 : (p - 1) * ((n - (k + 1))!).factorization p
      = (n - (k + 1)) - (p.digits (n - (k + 1))).sum :=
    Nat.sub_one_mul_factorization_factorial (n := n - (k + 1)) hp
  have hkey : (p - 1) * (n.descFactorial (k + 1)).factorization p
      + (p - 1) * ((n - (k + 1))!).factorization p = (p - 1) * ((n)!).factorization p := by
    rw [← Nat.mul_add, hmul]
  rw [hL1, hL2] at hkey
  have b1 : (p.digits n).sum ≤ n := Nat.digit_sum_le p n
  have b2 : (p.digits (n - (k + 1))).sum ≤ n - (k + 1) := Nat.digit_sum_le p (n - (k + 1))
  omega

theorem divisibility (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime →
        (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum
          ≤ 3 * (p.digits n).sum) := by
  have hkn1 : k + 1 ≤ n := by omega
  have hdesc0 : n.descFactorial (k + 1) ≠ 0 := by
    have hpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr hkn1
    omega
  have hc0 : n.centralBinom ≠ 0 := by
    have hpos : 0 < n.centralBinom := by
      rw [Nat.centralBinom]
      exact Nat.choose_pos (by omega)
    omega
  rw [← Nat.factorization_le_iff_dvd hdesc0 hc0]
  constructor
  · intro h p hp
    have hv : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p :=
      Pi.le_def.mp h p
    have hC' := digit_centralBinom n p hp
    have hD' := digit_descFactorial k n hkn p hp
    have hmul : (p - 1) * (n.descFactorial (k + 1)).factorization p
        ≤ (p - 1) * (n.centralBinom).factorization p := Nat.mul_le_mul_left _ hv
    set a := (p - 1) * (n.descFactorial (k + 1)).factorization p
    set b := (p - 1) * (n.centralBinom).factorization p
    omega
  · intro h p
    by_cases hp : p.Prime
    · have hC' := digit_centralBinom n p hp
      have hD' := digit_descFactorial k n hkn p hp
      have hineq := h p hp
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      set a := (p - 1) * (n.descFactorial (k + 1)).factorization p with ha
      set b := (p - 1) * (n.centralBinom).factorization p with hb
      have hab : a ≤ b := by omega
      rw [ha, hb] at hab
      exact Nat.le_of_mul_le_mul_left hab hp1
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end S396

end OMA

/-- Step `Erdos396.erdos_396.R26.H1`. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R26.H1 := by
  intro k n hkn
  exact ⟨fun p hp => ⟨OMA.S396.carries n p hp, OMA.S396.jumps k n hkn p hp,
    OMA.S396.digit_centralBinom n p hp, OMA.S396.digit_descFactorial k n hkn p hp⟩,
    OMA.S396.divisibility k n hkn⟩
