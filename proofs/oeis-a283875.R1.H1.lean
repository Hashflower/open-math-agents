import OMAReductions.R_oeis_a283875_R1

/-!
oeis-a283875, step H1: every 8 < n <= 300 is a sum of at most four twin primes.

An explicit list per n; its length, the twin-primality of every member (after unfolding the
definition) and the sum are settled in the kernel.
-/

-- Step oeis-a283875.R1.H1: hypothesis H1 of reduction oeis-a283875.R1
-- Credit: @Hashflower

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a283875_R1.H1 := by
  intro n hN h8
  interval_cases n
  · refine ⟨[3, 5], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 3], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 5], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 7], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 7], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 7], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 11], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 13], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 13], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 13], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 17], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 17], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 17], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 19], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 29], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 29], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 29], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 41], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 31], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 41], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 41], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 41], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[13, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 41], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 41], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 59], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 43], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 59], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 59], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 59], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 61], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[13, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[19, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 17, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 19, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 17, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 19, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 19, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 19, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 17, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 71], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 101], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 73], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 101], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[13, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[19, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 101], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 19, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 101], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[31, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 31, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 107], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 137], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 109], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 137], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 137], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 137], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 139], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[13, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[19, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[71, 101], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 19, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[71, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 71, 101], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[73, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 71, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 73, 103], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 149], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 179], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 151], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 179], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 179], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 179], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 191], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 181], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 191], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[13, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[19, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 191], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 19, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 191], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[31, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 31, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 197], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 227], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 199], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 227], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 227], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 227], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 229], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[13, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[19, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 17, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[71, 191], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 19, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[71, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 71, 191], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[73, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 71, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 73, 193], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[29, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 239], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 269], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 29, 241], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 269], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 269], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 269], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 281], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 271], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 281], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[5, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 3, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[7, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 5, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 281], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 7, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[11, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 281], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[13, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 11, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 281], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[3, 13, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
  · refine ⟨[17, 283], by decide, ?_, by norm_num⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (unfold OMA.S_oeis_a283875.IsTwinPrime; norm_num)
