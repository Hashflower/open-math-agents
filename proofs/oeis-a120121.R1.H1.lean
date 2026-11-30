import OMAReductions.R_oeis_a120121_R1

/-!
Step oeis-a120121.R1.H1: `139968` is a term of the sequence.

The digits of `139968` are 1 3 9 9 6 8, so their product is `11664` and their sum is `36`; by
Firoozbakht's defining equation the term is `phi (11664 * 36) = phi 419904 = 139968`. The kernel
evaluates the digit lists and the totient directly.
-/

open OMA.S_oeis_a120121

theorem OMA.solution : OMA.R_oeis_a120121_R1.H1 := by
  constructor
  · decide
  · unfold IsDigitTotientFixedPoint
    decide +kernel
