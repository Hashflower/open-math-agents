import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1

/-!
Erdos40 `weaker.R3.H1.R1`, step H1: a sequence with `2^j ≤ C F j` eventually has exponentially
large increments arbitrarily late.

Take `D = C + 1` and suppose some `t` bounds every increment from above: `D (F(j+1) - F j) < 2^j`
for all `j ≥ t`. Telescoping from `t` to a large `N` gives `D (F N - F t) < 2^N`, while the
hypothesis gives `2^N ≤ C F N`; hence `F N < D F t`, so `2^N ≤ C D F t`, contradicting the choice
of `N`.
-/

-- Step Erdos40.erdos_40.variants.weaker.R3.H1.R1.H1: hypothesis H1 of the reduction
-- Credit: @Hashflower

/-- `F j` grows like `2^j`, so its increments cannot all be small forever. -/
theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1.H1 := by
  intro F C J h
  rcases Nat.eq_zero_or_pos C with hC0 | hC
  · subst hC0
    have h1 := h J le_rfl
    simp only [Nat.zero_mul] at h1
    exact absurd h1 (Nat.not_le.mpr (by positivity))
  refine ⟨C + 1, by omega, fun t => ?_⟩
  by_contra hcon
  push_neg at hcon
  set D : ℕ := C + 1 with hD
  -- a target `N ≥ max t J` with `F t * C * D < 2^N`
  obtain ⟨N, hNt, hNJ, hNbig, hNeq⟩ : ∃ N : ℕ, t ≤ N ∧ J ≤ N ∧ (F t : ℝ) * ((C : ℝ) * (D : ℝ)) < (2 : ℝ) ^ N ∧ N = max t J + (F t * C * D + 1) := by
    have hpow : ∀ M : ℕ, (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
      intro M
      have h1 : (M : ℝ) + 1 ≤ (2 : ℝ) ^ M := by
        have h2 : M < 2 ^ M := Nat.lt_two_pow_self
        exact_mod_cast Nat.succ_le_of_lt h2
      have h3 : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by rw [pow_succ]; ring
      nlinarith [h1]
    have hcast : ((F t * C * D : ℕ) : ℝ) = (F t : ℝ) * ((C : ℝ) * (D : ℝ)) := by
      push_cast
      ring
    have hwit : t ≤ max t J + (F t * C * D + 1) :=
      le_trans (le_max_left t J) (Nat.le_add_right _ _)
    have hwit2 : J ≤ max t J + (F t * C * D + 1) :=
      le_trans (le_max_right t J) (Nat.le_add_right _ _)
    refine ⟨max t J + (F t * C * D + 1), hwit, hwit2, ?_, rfl⟩
    have h4 := hpow (max t J + F t * C * D)
    have hexp : max t J + (F t * C * D + 1) = max t J + F t * C * D + 1 := by ring
    have h6 : ((F t * C * D : ℕ) : ℝ) ≤ ((max t J + F t * C * D : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left (F t * C * D) (max t J)
    rw [hexp, ← hcast]
    linarith [h4, h6]
  -- cast of a truncated subtraction
  have hcastsub : ∀ a b : ℕ, (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
    intro a b
    rcases le_total b a with hle | hle
    · rw [Nat.cast_sub hle]
    · have h1 : (a : ℝ) - (b : ℝ) ≤ 0 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
        linarith
      exact le_trans h1 (by positivity)
  -- the increment bound, pointwise
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by omega
    exact_mod_cast this
  have hstep : ∀ j, t ≤ j → (D : ℝ) * ((F (j + 1) : ℝ) - (F j : ℝ)) < (2 : ℝ) ^ j := by
    intro j hj
    have hlt := hcon j hj
    have hcast : (D : ℝ) * ((F (j + 1) - F j : ℕ) : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have hcast2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
    have hle : (F (j + 1) : ℝ) - (F j : ℝ) ≤ ((F (j + 1) - F j : ℕ) : ℝ) := hcastsub _ _
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hDpos)
    linarith
  -- telescoping to `N`
  have htel : (D : ℝ) * ((F N : ℝ) - (F t : ℝ)) < (2 : ℝ) ^ N := by
    have hsum : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, ((F (t + i + 1) : ℝ) - (F (t + i) : ℝ))
          = (F (t + n) : ℝ) - (F t : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have : t + (n + 1) = t + n + 1 := by ring
        rw [this]
        ring
    have h1 : (D : ℝ) * ((F N : ℝ) - (F t : ℝ))
        = ∑ i ∈ Finset.range (N - t), (D : ℝ) * ((F (t + i + 1) : ℝ) - (F (t + i) : ℝ)) := by
      have h2 := hsum (N - t)
      rw [Nat.add_sub_cancel' hNt] at h2
      rw [← h2, Finset.mul_sum]
    rw [h1]
    have hbound : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 : ℝ) ^ (t + j) < (2 : ℝ) ^ (t + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hsucc : t + (n + 1) = (t + n) + 1 := by ring
        rw [hsucc, pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (t + n) := by positivity
        nlinarith [ih, hpos]
    have hstep' : ∀ j ∈ Finset.range (N - t),
        (D : ℝ) * ((F (t + j + 1) : ℝ) - (F (t + j) : ℝ)) < (2 : ℝ) ^ (t + j) := by
      intro j _
      exact hstep (t + j) (Nat.le_add_right t j)
    have hNgt : t < N := by
      rw [hNeq]
      exact Nat.lt_of_le_of_lt (le_max_left t J) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
    have hne : (Finset.range (N - t)).Nonempty :=
      Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.sub_pos_of_lt hNgt))
    calc ∑ i ∈ Finset.range (N - t), (D : ℝ) * ((F (t + i + 1) : ℝ) - (F (t + i) : ℝ))
        < ∑ j ∈ Finset.range (N - t), (2 : ℝ) ^ (t + j) := Finset.sum_lt_sum_of_nonempty hne hstep'
      _ < (2 : ℝ) ^ (t + (N - t)) := hbound (N - t)
      _ = (2 : ℝ) ^ N := by rw [Nat.add_sub_cancel' hNt]
  -- the hypothesis at `N`
  have hN' : (2 : ℝ) ^ N ≤ (C : ℝ) * (F N : ℝ) := by
    have := h N hNJ
    exact_mod_cast this
  have hDc : (D : ℝ) = (C : ℝ) + 1 := by
    rw [hD]; push_cast; ring
  have hFN : (F N : ℝ) < (D : ℝ) * (F t : ℝ) := by
    nlinarith [htel, hN', hDc]
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have h1 : (C : ℝ) * (F N : ℝ) < (C : ℝ) * ((D : ℝ) * (F t : ℝ)) :=
    mul_lt_mul_of_pos_left hFN hCpos
  have h2 : (C : ℝ) * ((D : ℝ) * (F t : ℝ)) < (2 : ℝ) ^ N := by
    have heq : (C : ℝ) * ((D : ℝ) * (F t : ℝ)) = (F t : ℝ) * ((C : ℝ) * (D : ℝ)) := by ring
    rw [heq]
    exact hNbig
  linarith [hN', h1, h2]
