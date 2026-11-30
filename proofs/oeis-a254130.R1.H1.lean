import OMAReductions.R_oeis_a254130_R1

/-!
Step oeis-a254130.R1.H1: `16` is an exclusionary factorial index.

`16! = 20922789888000` uses only the digits 0 2 7 8 9, and `16` uses only 1 and 6, so no digit is
shared. The kernel writes out the two digit lists and checks both memberships: the only digits of
`16` are 6 and 1, and neither occurs in `16!`.
-/

open OMA.S_oeis_a254130

theorem OMA.solution : OMA.R_oeis_a254130_R1.H1 := by
  intro d hd
  have h16 : Nat.digits 10 16 = [6, 1] := by decide +kernel
  rw [h16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> decide +kernel
