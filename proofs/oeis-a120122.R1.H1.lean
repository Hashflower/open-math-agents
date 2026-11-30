import OMAReductions.R_oeis_a120122_R1

/-!
Step oeis-a120122.R1.H1: `139968` is a term of the sequence.

The digits of `139968` are 1 3 9 9 6 8, with product `11664` and sum `36`; A120122's defining
equation is `m = phi (product) * sum`, and `phi 11664 * 36 = 3888 * 36 = 139968`. The kernel
evaluates the digit lists and the totient directly.
-/

open OMA.S_oeis_a120122

theorem OMA.solution : OMA.R_oeis_a120122_R1.H1 := by
  constructor
  · decide
  · unfold IsDigitTotientProductFixedPoint
    decide +kernel
