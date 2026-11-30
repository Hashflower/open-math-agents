import OMAReductions.R_oeis_a212487_R1

/-!
oeis-a212487, step H1: the finite range n <= 6

For every 1 <= n <= 6 there is k > 0 with (5^n + k) * 5^n - 1 and (5^n + k) * 5^n + 1 both prime.
The witnesses below were found by scanning k upwards from 1 with a primality test:

* n = 1: k = 1  gives 29 and 31
* n = 2: k = 17 gives 1049 and 1051
* n = 3: k = 85 gives 26249 and 26251
* n = 4: k = 47 gives 419999 and 420001
* n = 5: k = 19 gives 9824999 and 9825001
* n = 6: k = 71 gives 245249999 and 245250001

Primality of all twelve numbers is checked by norm_num in the elaborator.
-/

-- Step oeis-a212487.R1.H1: hypothesis H1 of reduction oeis-a212487.R1
-- Credit: @Hashflower

theorem OMA.solution : OMA.R_oeis_a212487_R1.H1 := by
  intro n hn6 hn0
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
