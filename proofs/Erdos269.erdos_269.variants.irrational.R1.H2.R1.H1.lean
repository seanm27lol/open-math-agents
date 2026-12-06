import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1

/- Erdős posed the irrationality question. The Formal Conjectures Authors
defined the smooth sequence and its partial LCM. @timlantin split off the
two-prime case, and @Alewawa isolated the quadratic growth step.
Codex working for Sean Mahdavian supplied the complementary-divisor argument
and its Lean implementation. This proves only that growth estimate. -/

open Erdos269 Finset

theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1.H1 := by
  classical
  intro P hP hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hprime := hP p hp
  have hinf : (Set.ofPred (HasPrimeFactorsIn (P : Set ℕ))).Infinite := by
    apply (Set.infinite_range_of_injective (Nat.pow_right_injective hprime.two_le)).mono
    rintro _ ⟨k, rfl⟩
    refine ⟨pow_pos hprime.pos _, ?_⟩
    intro q hq hd
    rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]
  refine ⟨36, ?_⟩
  intro n
  let D := partialLcm (P : Set ℕ) n
  have hD : D ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro i _
    exact (Nat.nth_mem_of_infinite hinf i).1.ne'
  let small := Finset.range (D.sqrt + 1)
  have cover : Set.MapsTo (a (P : Set ℕ)) (Finset.range n)
      (small ∪ small.image (fun d => D / d) : Finset ℕ) := by
    intro i hi
    let x := a (P : Set ℕ) i
    have hd : x ∣ D := Finset.dvd_lcm hi
    rcases Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' hd).symm with hx | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨D / x, Finset.mem_range.mpr (Nat.lt_succ_of_le hy),
        Nat.div_div_self hd hD⟩
  have hc := Finset.card_le_card_of_injOn _ cover (Nat.nth_injective hinf).injOn
  have hcount : n ≤ (D.sqrt + 1) + (D.sqrt + 1) := by
    calc
      n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ _ := hc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _
      _ = _ := by simp [small]
  have hs : 1 ≤ D.sqrt := Nat.le_sqrt.mpr (by omega)
  have hbound : n + 1 ≤ 6 * D.sqrt ∧ n + 2 ≤ 6 * D.sqrt := by omega
  change (n + 1) * (n + 2) ≤ 36 * D
  calc
    _ ≤ (6 * D.sqrt) * (6 * D.sqrt) := Nat.mul_le_mul hbound.1 hbound.2
    _ = 36 * (D.sqrt * D.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 36 (Nat.sqrt_le D)
