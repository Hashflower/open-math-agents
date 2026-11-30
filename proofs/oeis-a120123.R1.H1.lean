import OMAReductions.R_oeis_a120123_R1

/-!
Step oeis-a120123.R1.H1: `139968` is a term of the sequence.

The digits of `139968` are 1 3 9 9 6 8, with product `11664` and sum `36`; A120123's defining
equation is `m = product * phi (sum)`, and `11664 * phi 36 = 11664 * 12 = 139968`. The kernel
evaluates the digit lists and the totient directly.
-/

open OMA.S_oeis_a120123

theorem OMA.solution : OMA.R_oeis_a120123_R1.H1 := by
  constructor
  · decide
  · unfold IsDigitProductTotientSumFixedPoint
    decide +kernel
