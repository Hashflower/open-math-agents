import OMAReductions.R_oeis_a307542_R1

/-!
Step oeis-a307542.R1.H1: `63274` is a term of the set.

`63274` is even and its least Goldbach prime is `293`: `63274 - 293 = 62981` is prime, no smaller
prime `q` leaves a prime, and `63274 - 293 = 62981 < 293^2 = 85849`.

The minimality is the only real work — 293 primality tests on numbers near 63 000. `norm_num`
factorises each `63274 - q` instead of asking the kernel to decide `Nat.Prime`, which keeps the
whole file at about six seconds (a `decide +kernel` version needs raised recursion depth and
heartbeats and runs for minutes).
-/

open OMA.S_oeis_a307542

theorem OMA.solution : OMA.R_oeis_a307542_R1.H1 := by
  constructor
  · decide
  · refine ⟨293, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
    intro b hb
    by_contra hlt
    push Not at hlt
    have hcheck : ∀ q < 293, ¬ (q.Prime ∧ (63274 - q).Prime) := by
      intro q hq
      interval_cases q <;> norm_num
    exact hcheck b hlt hb
