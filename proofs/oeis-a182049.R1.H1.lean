import OMAReductions.R_oeis_a182049_R1

/-!
Step oeis-a182049.R1.H1: `41` is a term of the sequence.

`41!` has 50 digits and none of them is a `9`, so `41!` omits a decimal digit — the kernel
computes the factorial and checks the ten digits in one evaluation.
-/

theorem OMA.solution : OMA.R_oeis_a182049_R1.H1 := by
  unfold OMA.R_oeis_a182049_R1.H1
  decide +kernel
