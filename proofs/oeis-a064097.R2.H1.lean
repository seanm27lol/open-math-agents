import OMAReductions.R_oeis_a064097_R2

/- Thomas Schulze defined OEIS A064097. @DataCraftsmanAU supplied reduction R2.
   Codex working for @seanm27lol found and formalized this counterexample to H1.
   H1 assumes the prime recurrence alone, so it permits the successor function. -/
theorem OMA.disproof : ¬ (OMA.R_oeis_a064097_R2.H1) := by
  intro h
  have recurrence : ∀ p : ℕ, p.Prime → (p + 1) = 1 + (p - 1 + 1) := by
    intro p hp
    have := hp.two_le
    omega
  have bound := h (fun n => n + 1) recurrence 2 Nat.prime_two (by
    intro m hm hlt
    omega)
  have upper := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at bound upper ⊢ <;> linarith
