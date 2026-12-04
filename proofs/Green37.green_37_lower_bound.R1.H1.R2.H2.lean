import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R2

/- Ben Green posed Problem 37. The Formal Conjectures Authors supplied the
formal statement and the interval cover in Green37.m_le_mul_add_one.
@estebanlearns supplied the first reduction and @Alewawa the cyclic projection
step. Codex working for @seanm27lol implemented the projection below. -/

private theorem existsMinimumCover (N k : ℕ) :
    ∃ A : Finset ℕ, A.card = Green37.m N k ∧ Green37.IsAPCover (A : Set ℕ) N k := by
  apply Nat.sInf_mem (s := {c | ∃ A : Finset ℕ, A.card = c ∧ Green37.IsAPCover (A : Set ℕ) N k})
  refine ⟨k * N + 1, Finset.range (k * N + 1), Finset.card_range _, ?_⟩
  intro d hd
  refine ⟨0, ((Finset.range k).image (fun i ↦ i * d) : Set ℕ), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
    exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.le_of_lt hi) hd.2)
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _
        (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd.1 h), Finset.card_range]
  · ext x
    simp

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R2.H2 := by
  classical
  intro N q k hq hqN
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨A, hcard, hcover⟩ := existsMinimumCover N k
  refine ⟨A.image (fun n : ℕ => (n : ZMod q)), (Finset.card_image_le).trans hcard.le, ?_⟩
  intro d hd
  have hpos : 0 < d.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero d).2 hd)
  have hlt := d.val_lt
  obtain ⟨a, s, hs, hap⟩ := hcover d.val ⟨hpos, by omega⟩
  refine ⟨(a : ZMod q), fun j hj => ?_⟩
  have hmem : a + j • d.val ∈ s := by
    rw [hap.2]
    exact ⟨j, Nat.cast_lt.mpr hj, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨a + j • d.val, hs hmem, ?_⟩
  simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
