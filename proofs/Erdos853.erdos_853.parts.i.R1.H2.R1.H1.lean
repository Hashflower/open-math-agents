import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1

/-!
Erdos853 parts.i R1.H2.R1, step H1: every gap 2k with 37 <= k <= 53 occurs between consecutive primes.

One explicit gap starts at each p; `norm_num` proves p and p + 2k prime, and `interval_cases`
enumerates the 2k - 1 numbers strictly between them, each proved composite by `norm_num`.
-/

-- Step Erdos853.erdos_853.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction Erdos853.erdos_853.parts.i.R1.H2.R1
-- Credit: @Hashflower

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H1 := by
  intro k h37 h53
  interval_cases k
  · exact ⟨404597, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨212701, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨188029, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨542603, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨265621, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨461717, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨155921, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨544279, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨404851, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨927869, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨1100977, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨360653, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨604073, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨396733, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨1444309, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨1388483, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
  · exact ⟨1098847, by norm_num, by norm_num, fun m h1 h2 => by interval_cases m <;> norm_num⟩
