import OMAStatements.S_mo_129248
import Mathlib

/-!
Liviu Nicolaescu posed MathOverflow 129248 and gave the radial derivative criterion.
This Lean proof was developed by Codex for @seanm27lol. A smooth compactly supported
square-times-bump weight increases near zero, while its weighted cosine transform
has a strict two-sided bound in every positive dimension.
Source: https://mathoverflow.net/questions/129248/on-a-differential-inequality
-/

noncomputable section

open scoped ContDiff

namespace MO129248

/-- A nonnegative compactly supported Schwartz function which increases immediately
to the right of zero. -/
theorem exists_compact_schwartz_witness :
    ∃ w : SchwartzMap ℝ ℝ, (∀ t : ℝ, 0 ≤ w t) ∧ w 0 = 0 ∧
      (∀ t : ℝ, 0 < t → t < 1 → 0 < w t) ∧
      HasCompactSupport (w : ℝ → ℝ) ∧ (∃ t : ℝ, 0 < t ∧ 0 < deriv w t) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun t => t ^ 2 * b t
  have hcompact : HasCompactSupport f := b.hasCompactSupport.mul_left
  have hdiff : ContDiff ℝ ∞ f := (contDiff_id.pow 2).mul b.contDiff
  let w : SchwartzMap ℝ ℝ := hcompact.toSchwartzMap hdiff
  have hvalue (t : ℝ) : w t = t ^ 2 * b t := rfl
  have hnear {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : b t = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht]
    exact ht'
  have hp {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 0 < w t := by
    rw [hvalue, hnear ht.le ht'.le, mul_one]
    positivity
  have hz : w 0 = 0 := by simp [hvalue]
  refine ⟨w, (fun t => ?_), hz, (fun _ ht ht' => hp ht ht'), hcompact, ?_⟩
  · rw [hvalue]
    exact mul_nonneg (sq_nonneg t) b.nonneg
  · obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope (w : ℝ → ℝ) (show (0:ℝ) < 1/2 by norm_num)
      hdiff.continuous.continuousOn (hdiff.differentiable (by simp)).differentiableOn
    refine ⟨c, hc.1, ?_⟩
    rw [heq, hz, sub_zero, sub_zero]
    exact div_pos (hp (by norm_num) (by norm_num)) (by norm_num)

end MO129248

open Filter MeasureTheory
open scoped Topology

namespace MO129248

theorem radial_support {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : ℝ → ℝ} (hw : HasCompactSupport w) :
    HasCompactSupport (fun x : E => w (‖x‖ ^ 2 / 2)) := by
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hw ⊢
  have hnorm : Tendsto (fun x : E => ‖x‖) (cocompact E) atTop := tendsto_norm_cocompact_atTop
  have hg : Tendsto (fun x : E => ‖x‖ ^ 2 / 2) (cocompact E) atTop := by
    simpa [sq] using (hnorm.atTop_mul_atTop₀ hnorm).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  exact hw.comp_tendsto (hg.mono_right atTop_le_cocompact)

theorem integrable_radial_multiplier {m : ℕ} {w : ℝ → ℝ} (hc : Continuous w)
    (hw : HasCompactSupport w) {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Continuous u) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => u x * w (‖x‖ ^ 2 / 2)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hu.mul (hc.comp (by fun_prop))
  · exact (radial_support hw).mul_left

theorem integrable_weighted {m : ℕ} {w : ℝ → ℝ} (hc : Continuous w)
    (hw : HasCompactSupport w) (i : Fin m) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => (x i)^2 * w (‖x‖ ^ 2 / 2)) := by
  apply integrable_radial_multiplier hc hw
  exact (PiLp.continuous_apply 2 _ i).pow 2

theorem integrable_weighted_cos {m : ℕ} {w : ℝ → ℝ} (hc : Continuous w)
    (hw : HasCompactSupport w) (i : Fin m) (t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => (x i)^2 * w (‖x‖ ^ 2 / 2) * Real.cos (t*x i)) := by
  simp_rw [mul_right_comm ((_)^2) (w _) (Real.cos _)]
  apply integrable_radial_multiplier hc hw
  fun_prop


end MO129248

open MeasureTheory

namespace MO129248

private theorem strict_average {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} [Measure.IsOpenPosMeasure μ] {w c : E → ℝ}
    (hw : Continuous w) (hc : Continuous c) (hi : Integrable w μ)
    (hiwc : Integrable (fun x => w x * c x) μ)
    (hn : ∀ x, 0 ≤ w x) (hbound : ∀ x, |c x| ≤ 1)
    {y : E} (hy : 0 < w y) (hyc : |c y| < 1) :
    |∫ x, w x * c x ∂μ| < ∫ x, w x ∂μ := by
  let wc := fun x => w x * c x
  have hcont : Continuous wc := hw.mul hc
  have upper (x : E) : wc x ≤ w x := by
    simpa [wc] using mul_le_mul_of_nonneg_left (abs_le.mp (hbound x)).2 (hn x)
  have lower (x : E) : -(w x) ≤ wc x := by
    simpa [wc] using mul_le_mul_of_nonneg_left (abs_le.mp (hbound x)).1 (hn x)
  have strict_upper : wc y < w y := by
    simpa [wc] using mul_lt_mul_of_pos_left (abs_lt.mp hyc).2 hy
  have strict_lower : -(w y) < wc y := by
    simpa [wc] using mul_lt_mul_of_pos_left (abs_lt.mp hyc).1 hy
  have hsub : 0 < ∫ x, w x - wc x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (x := y) (hw.sub hcont) (hi.sub hiwc)
      (fun x => sub_nonneg.mpr (upper x)) (sub_pos.mpr strict_upper).ne'
  have hadd : 0 < ∫ x, w x + wc x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (x := y) (hw.add hcont) (hi.add hiwc)
      (fun x => by change 0 ≤ w x + wc x; linarith [lower x])
      (by linarith)
  change |∫ x, wc x ∂μ| < ∫ x, w x ∂μ
  rw [integral_sub hi hiwc] at hsub
  rw [integral_add hi hiwc] at hadd
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem radial_strict (w : ℝ → ℝ) (hw : Continuous w)
    (hn : ∀ z, 0 ≤ w z) (hp : ∀ z, 0 < z → z < 1 → 0 < w z)
    (n : ℕ) (t : ℝ) (ht : 0 < t)
    (hi : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (x 0)^2 * w (‖x‖^2/2)))
    (hic : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      (x 0)^2 * w (‖x‖^2/2) * Real.cos (t * x 0))) :
    |∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0)^2 * w (‖x‖^2/2) * Real.cos (t*x 0)| <
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0)^2 * w (‖x‖^2/2) := by
  let a : ℝ := 1 / (1 + t)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hta : 0 < t * a := mul_pos ht ha
  have hta1 : t * a < 1 := by
    dsimp [a]
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one (by positivity)).2 (by linarith)
  let y := EuclideanSpace.single (0 : Fin (n+1)) a
  have hcoord : y 0 = a := by simp [y]
  have hnorm : ‖y‖ = a := by simp [y, Real.norm_eq_abs, abs_of_pos ha]
  have hcf : Continuous (fun x : EuclideanSpace ℝ (Fin (n+1)) => x 0) :=
    PiLp.continuous_apply 2 _ _
  apply strict_average (w := fun x : EuclideanSpace ℝ (Fin (n+1)) => (x 0)^2 * w (‖x‖^2/2))
    (c := fun x => Real.cos (t * x 0)) (y := y)
  · exact (hcf.pow 2).mul (hw.comp (by fun_prop))
  · exact Real.continuous_cos.comp (continuous_const.mul hcf)
  · exact hi
  · exact hic
  · intro x; exact mul_nonneg (sq_nonneg _) (hn _)
  · intro x; exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · change 0 < (y 0)^2 * w (‖y‖^2/2)
    rw [hcoord, hnorm]
    refine mul_pos (sq_pos_of_pos ha) (hp _ (by positivity) ?_)
    nlinarith [mul_pos ha (sub_pos.mpr ha1)]
  · change |Real.cos (t * y 0)| < 1
    rw [hcoord]
    have hπ := Real.pi_gt_three
    have hc : 0 < Real.cos (t*a) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [abs_of_pos hc]
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (by norm_num)
      (show t*a ≤ Real.pi by linarith) hta

end MO129248

theorem OMA.solution : type_of% @OMA.S_mo_129248.main := by
  obtain ⟨w, hn, _, hp, hcomp, c, hc, hder⟩ := MO129248.exists_compact_schwartz_witness
  refine ⟨w, hn, ?_, ?_⟩
  · intro h
    have hneg := h 1 c hc
    simp only [pow_one, iteratedDeriv_one, neg_one_mul] at hneg
    linarith
  · intro n t ht
    exact MO129248.radial_strict w w.continuous hn hp n t ht
      (MO129248.integrable_weighted w.continuous hcomp 0)
      (MO129248.integrable_weighted_cos w.continuous hcomp 0 t)
