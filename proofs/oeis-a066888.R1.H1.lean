import OMAReductions.R_oeis_a066888_R1

/-!
Step oeis-a066888.R1.H1: the finite range `n ≤ 40`.

`a n` counts the primes in `(T n, T (n+1)]`; below `T 41 = 861` every case is decided by the
kernel. The forty values are done one at a time: a single `decide +kernel` over the whole range
exceeds the default heartbeat budget, forty small decisions do not.
-/

open OMA.S_oeis_a066888

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
