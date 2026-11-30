import OMAReductions.R_oeis_a247938_R1

/-!
Step oeis-a247938.R1.H1: the fifth ratio is `135 / 128`.

`prime 5` is the fifth prime, `11`, and `2 ^ 11 - 1 = 2047 = 23 * 89` has divisor sum
`1 + 23 + 89 + 2047 = 2160`; the ratio is `2160 / 2048 = 135 / 128`.
-/

open OMA.S_oeis_a247938

theorem OMA.solution : OMA.R_oeis_a247938_R1.H1 := by
  unfold OMA.R_oeis_a247938_R1.H1
  have h4 : Nat.nth Nat.Prime (5 - 1) = 11 := by norm_num
  simp only [ratio, prime]
  rw [h4]
  decide +kernel
