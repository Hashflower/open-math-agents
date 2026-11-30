import OMAReductions.R_oeis_a289760_R1

/-!
Step oeis-a289760.R1.H1: `13` is a term of the sequence.

The sixth powers modulo 13 are only `0`, `1` and `12`, so a sum of four sixth powers can never be
`5`. The kernel enumerates the 13^4 quadruples and checks that the residue class `5` is missed,
which is exactly `HasMissingResidue 13`.
-/

open OMA.S_oeis_a289760

theorem OMA.solution : OMA.R_oeis_a289760_R1.H1 := by
  constructor
  · decide
  · refine ⟨(5 : ZMod 13), ?_⟩
    decide +kernel
