import OMAStatements.S_mo_378207

/-! Vaisakh M posed the cube clustering question. Codex working for Sean
Mahdavian supplied the following argument and Lean implementation. For a
fixed part and coordinate choose the bit incurring the fewer mismatches.
For the pairwise-distance question compare a four-point star with the
four even-parity vertices of a three-cube. In each configuration, add a fifth
point obtained from its first point by flipping the same two new bits.
-/

open OMA.S_mo_378207

private theorem costByCoordinate {n m : ℕ} (X : Fin m → Fin n → Bool)
    (p : Fin m → Bool) (c : Bool → Fin n → Bool) :
    cost X p c = ∑ j, (mismatches X p j false (c false j) + mismatches X p j true (c true j)) := by
  unfold cost dist mismatches
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases p i <;> simp

private theorem optimalForPartition {n m : ℕ} (X : Fin m → Fin n → Bool)
    (p : Fin m → Bool) :
    (∃ c, cost X p c = minorityCost X p) ∧ ∀ c, minorityCost X p ≤ cost X p c := by
  let C := mismatches X p
  let c : Bool → Fin n → Bool := fun k j => if C j k false ≤ C j k true then false else true
  have best (j : Fin n) (k : Bool) : C j k (c k j) = min (C j k false) (C j k true) := by
    by_cases h : C j k false ≤ C j k true
    · simp [c, h]
    · simp [c, h, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
  have lower (j : Fin n) (k b : Bool) : min (C j k false) (C j k true) ≤ C j k b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  constructor
  · refine ⟨c, ?_⟩
    rw [costByCoordinate]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg₂ (· + ·) (best j false) (best j true)
  · intro v
    rw [costByCoordinate]
    apply Finset.sum_le_sum
    intro j _
    exact Nat.add_le_add (lower j false _) (lower j true _)

private def pts (xs : List ℕ) (i : Fin 5) (j : Fin 6) : Bool :=
  (xs[i.val]?.getD 0).testBit j.val

private def star := pts [1, 2, 4, 8, 49]
private def tetra := pts [0, 3, 5, 6, 48]
private def isolate (i : Fin 5) : Bool := decide (i.val = 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_378207.main := by
  refine ⟨fun _ _ => optimalForPartition, 6, 5, star, tetra, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · obtain ⟨⟨c, hc⟩, _⟩ := optimalForPartition star isolate
    refine ⟨isolate, c, ?_, ?_⟩
    · decide
    intro p v
    rw [hc]
    have hX : minorityCost star isolate = 4 := by decide
    have hY : ∀ q, 4 < minorityCost tetra q := by decide
    rw [hX]
    exact lt_of_lt_of_le (hY p) ((optimalForPartition tetra p).2 v)

