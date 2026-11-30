import OMAReductions.R_oeis_a273003_R1

/-!
Step oeis-a273003.R1.H1: `987` is a term of the sequence.

`987` is the sixteenth Fibonacci number and its decimal digits 9, 8, 7 are in descending order,
so it is a value of the sequence. The kernel checks both the Fibonacci value and the digit order.
-/

open OMA.S_oeis_a273003

theorem OMA.solution : OMA.R_oeis_a273003_R1.H1 := by
  refine ⟨16, ?_, ?_⟩
  · decide +kernel
  · unfold IsDescendingDigits
    decide +kernel
