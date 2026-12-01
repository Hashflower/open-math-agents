import OMAReductions.R_oeis_a099501_R1

/-!
oeis-a099501, step H1: for 1 <= n <= 30 the interval [n^2+1, (n+1)^2-1] contains a nonempty
set of at most three numbers whose product is twice a square.

 The case n = 0 is vacuous; every other case is one explicit set, decided in the kernel.
-/

-- Step oeis-a099501.R1.H1: hypothesis H1 of reduction oeis-a099501.R1
-- Credit: @Hashflower

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a099501_R1.H1 := by
  intro n hN
  interval_cases n
  · intro h
    omega
  · intro _; refine ⟨{2}, by decide, by decide, by decide, ⟨1, by decide⟩⟩
  · intro _; refine ⟨{8}, by decide, by decide, by decide, ⟨2, by decide⟩⟩
  · intro _; refine ⟨{10, 12, 15}, by decide, by decide, by decide, ⟨30, by decide⟩⟩
  · intro _; refine ⟨{18}, by decide, by decide, by decide, ⟨3, by decide⟩⟩
  · intro _; refine ⟨{32}, by decide, by decide, by decide, ⟨4, by decide⟩⟩
  · intro _; refine ⟨{40, 45}, by decide, by decide, by decide, ⟨30, by decide⟩⟩
  · intro _; refine ⟨{50}, by decide, by decide, by decide, ⟨5, by decide⟩⟩
  · intro _; refine ⟨{72}, by decide, by decide, by decide, ⟨6, by decide⟩⟩
  · intro _; refine ⟨{98}, by decide, by decide, by decide, ⟨7, by decide⟩⟩
  · intro _; refine ⟨{104, 117}, by decide, by decide, by decide, ⟨78, by decide⟩⟩
  · intro _; refine ⟨{128}, by decide, by decide, by decide, ⟨8, by decide⟩⟩
  · intro _; refine ⟨{162}, by decide, by decide, by decide, ⟨9, by decide⟩⟩
  · intro _; refine ⟨{171, 180, 190}, by decide, by decide, by decide, ⟨1710, by decide⟩⟩
  · intro _; refine ⟨{200}, by decide, by decide, by decide, ⟨10, by decide⟩⟩
  · intro _; refine ⟨{242}, by decide, by decide, by decide, ⟨11, by decide⟩⟩
  · intro _; refine ⟨{288}, by decide, by decide, by decide, ⟨12, by decide⟩⟩
  · intro _; refine ⟨{294, 300}, by decide, by decide, by decide, ⟨210, by decide⟩⟩
  · intro _; refine ⟨{338}, by decide, by decide, by decide, ⟨13, by decide⟩⟩
  · intro _; refine ⟨{392}, by decide, by decide, by decide, ⟨14, by decide⟩⟩
  · intro _; refine ⟨{406, 420, 435}, by decide, by decide, by decide, ⟨6090, by decide⟩⟩
  · intro _; refine ⟨{450}, by decide, by decide, by decide, ⟨15, by decide⟩⟩
  · intro _; refine ⟨{512}, by decide, by decide, by decide, ⟨16, by decide⟩⟩
  · intro _; refine ⟨{539, 550}, by decide, by decide, by decide, ⟨385, by decide⟩⟩
  · intro _; refine ⟨{578}, by decide, by decide, by decide, ⟨17, by decide⟩⟩
  · intro _; refine ⟨{648}, by decide, by decide, by decide, ⟨18, by decide⟩⟩
  · intro _; refine ⟨{722}, by decide, by decide, by decide, ⟨19, by decide⟩⟩
  · intro _; refine ⟨{735, 750}, by decide, by decide, by decide, ⟨525, by decide⟩⟩
  · intro _; refine ⟨{800}, by decide, by decide, by decide, ⟨20, by decide⟩⟩
  · intro _; refine ⟨{882}, by decide, by decide, by decide, ⟨21, by decide⟩⟩
  · intro _; refine ⟨{931, 950}, by decide, by decide, by decide, ⟨665, by decide⟩⟩
