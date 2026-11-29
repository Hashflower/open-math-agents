import OMAReductions.R_oeis_a389835_R1

/-!
Step oeis-a389835.R1.H1: 4366 is a term of A389835.

`S` collects the positive `k` with `k < wt (Nat.fib k) * Real.exp 1`, where `wt` is the binary
weight.  For `k = 4366`, `Nat.fib 4366` has 913 decimal digits (3030 bits) and binary weight 1611,
so `4366 < 1611 * Real.exp 1` because `2.7182818283 < Real.exp 1` and `1611 * 2.7182818283 > 4366`.
The kernel evaluates the weight and the decimal expansion of `Real.exp 1` comes from
`Real.exp_one_gt_d9`.
-/

open OMA.S_oeis_a389835

theorem OMA.solution : OMA.R_oeis_a389835_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  have hw : wt (Nat.fib 4366) = 1611 := by decide +kernel
  rw [hw]
  push_cast
  nlinarith [Real.exp_one_gt_d9]
