import OMAReductions.R_oeis_a375215_R1

/-!
The exponent obstruction for OEIS A375215. The elementary odd-power
factorization is formalized in Mathlib as `Odd.nat_add_dvd_pow_add_pow`.
The argument generalizes the one-base Fermat-prime lemma in Mathlib's
`NumberTheory.Fermat` (Moritz Firsching and Ralf Stephan). The R1
interface is due to @Ciphore. Lean adaptation by Codex for @seanm27lol.
-/

theorem OMA.solution : OMA.R_oeis_a375215_R1.H1 := by
  intro n hn h
  obtain ⟨⟨a, b, c⟩, ha, hb, hc, he⟩ := h
  change a ^ n + b ^ n = c at he
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [pow_mul, pow_mul] at he
  have hA : 1 < a ^ 2 ^ k := Nat.one_lt_pow (pow_ne_zero k two_ne_zero) ha.one_lt
  have hB : 1 < b ^ 2 ^ k := Nat.one_lt_pow (pow_ne_zero k two_ne_zero) hb.one_lt
  have hd := hm.nat_add_dvd_pow_add_pow (a ^ 2 ^ k) (b ^ 2 ^ k)
  rw [he] at hd
  have hsum : c = a ^ 2 ^ k + b ^ 2 ^ k := (hc.dvd_iff_eq (by omega)).mp hd
  refine ⟨k, ?_⟩
  have hmpos : 0 < m := hm.pos
  by_contra hne
  have hmgt : 1 < m := by
    by_contra hle
    have : m = 1 := by omega
    simp [this] at hne
  have hu := pow_lt_pow_right₀ hA hmgt
  have hv := pow_lt_pow_right₀ hB hmgt
  simp only [pow_one] at hu hv
  omega
