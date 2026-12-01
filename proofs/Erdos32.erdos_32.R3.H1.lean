import OMAReductions.R_Erdos32_erdos_32_R3

/-!
Erdos32 R3, step H1: adding the successor of every element at most doubles the count.

`A ∪ (A + 1)` meets `[1, N]` inside `B ∪ (B + 1)`, where `B = A ∩ [1, N]`: an element of `A`
already lies in `B`, and `a + 1 ≤ N` forces `a ≤ N`, while `1 ≤ a` holds by hypothesis. So the
count of the union is at most `|B| + |B|`.
-/

-- Step Erdos32.erdos_32.R3.H1: hypothesis H1 of reduction Erdos32.erdos_32.R3
-- Credit: @Hashflower

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R3.H1 := by
  intro A hpos N
  classical
  set B : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A) with hB
  set C : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A ∪ Nat.succ '' A) with hC
  have hsub : C ⊆ B ∪ B.image Nat.succ := by
    intro x hx
    rw [hC, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, hxA⟩ := hx
    rcases hxA with hA | ⟨a, haA, rfl⟩
    · exact Finset.mem_union_left _ (by
        rw [hB, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hx1, hx2⟩, hA⟩)
    · have ha1 : 1 ≤ a := hpos a haA
      have haN : a ≤ N := by omega
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, by
        rw [hB, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨ha1, haN⟩, haA⟩, rfl⟩)
  calc C.card ≤ (B ∪ B.image Nat.succ).card := Finset.card_le_card hsub
    _ ≤ B.card + (B.image Nat.succ).card := Finset.card_union_le _ _
    _ = B.card + B.card := by rw [Finset.card_image_of_injective _ Nat.succ_injective]
    _ = 2 * B.card := by ring
