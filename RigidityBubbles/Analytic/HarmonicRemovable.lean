module

public import RigidityBubbles.Geometry.PohozaevAnalytic
public import RigidityBubbles.Topology.PuncturedDomainSeparation
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Removable singularities of bounded harmonic functions

A bounded harmonic function on a punctured disk extends to a harmonic function
on the disk. The proof of Theorem 1.1 uses this for `ψ ∘ Φ - log |ζ|` after the
inversion `ζ = 1 / z`.

The complex partial derivative of such a function is bounded near the
puncture, so Riemann's theorem extends it. The real part of a primitive differs
from the given function by a constant.
-/

@[expose] public section

noncomputable section

open Filter Set InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- The composition of a harmonic function with a holomorphic function is
harmonic. -/
theorem harmonicAt_comp_analyticAt {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (f z)) (hf : AnalyticAt ℂ f z) : HarmonicAt (fun w => u (f w)) z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt u) (f z) hu
  obtain ⟨F, hF, hFu⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun w hw => hball hw : HarmonicOnNhd u _)
  refine (harmonicAt_congr_nhds ?_).1
    ((hF (f z) (Metric.mem_ball_self hr)).comp hf).harmonicAt_re
  filter_upwards [hf.continuousAt (Metric.ball_mem_nhds _ hr)] with w hw using hFu hw

/-- Chain rule for the complex partial derivative. -/
theorem pohozaevComplexPartial_comp {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (f z)) (hf : AnalyticAt ℂ f z) :
    pohozaevComplexPartial (fun w => u (f w)) z =
      pohozaevComplexPartial u (f z) * deriv f z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt u) (f z) hu
  obtain ⟨F, hF, hFu⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun w hw => hball hw : HarmonicOnNhd u _)
  have hFz := (hF (f z) (Metric.mem_ball_self hr)).differentiableAt
  rw [rigidity_complex_partial_of_analytic_real_part u F (f z) hFz
      (by filter_upwards [Metric.ball_mem_nhds _ hr] with w hw using (hFu hw).symm),
    rigidity_complex_partial_of_analytic_real_part (fun w => u (f w)) (F ∘ f) z
      (hFz.comp z hf.differentiableAt)
      (by filter_upwards [hf.continuousAt (Metric.ball_mem_nhds _ hr)] with w hw using
        (hFu hw).symm),
    deriv_comp z hFz hf.differentiableAt]

/-- The complex partial derivative determines the real derivative. -/
theorem fderiv_eq_of_complexPartial_eq {u v : ℂ → ℝ} {z : ℂ}
    (h : pohozaevComplexPartial u z = pohozaevComplexPartial v z) :
    fderiv ℝ u z = fderiv ℝ v z := by
  have h1 : fderiv ℝ u z 1 = fderiv ℝ v z 1 := by
    simpa [pohozaevComplexPartial] using congrArg Complex.re h
  have hI : fderiv ℝ u z Complex.I = fderiv ℝ v z Complex.I := by
    simpa [pohozaevComplexPartial] using congrArg Complex.im h
  ext w
  rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.real_smul],
    map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, hI]

/-- Removable singularities: a bounded harmonic function on a punctured disk
extends to a harmonic function on the disk. -/
theorem harmonic_removable_singularity {u : ℂ → ℝ} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (Metric.ball 0 R \ {0}))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, |u z| ≤ M) :
    ∃ v : ℂ → ℝ, HarmonicOnNhd v (Metric.ball 0 R) ∧
      EqOn v u (Metric.ball 0 R \ {0}) := by
  have hmem {w : ℂ} (hw : R⁻¹ < ‖w‖) : w ≠ 0 ∧ w⁻¹ ∈ Metric.ball (0 : ℂ) R \ {0} := by
    have hpos : 0 < ‖w‖ := (inv_pos.mpr hR).trans hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp hpos
    refine ⟨hw0, ?_, inv_ne_zero hw0⟩
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hR hw
  have hM : 0 ≤ M := by
    have hh : ((R / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R \ {0} := by
      refine ⟨?_, by simpa using hR.ne'⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hR)]
      exact half_lt_self hR
    exact (abs_nonneg _).trans (hb _ hh)
  -- The complex partial derivative is bounded near the puncture.
  obtain ⟨C, S, hC, hS, hdecay⟩ := pohozaev_partial_decay_of_bounded
    (u := fun w => u w⁻¹) (inv_pos.mpr hR) hM
    (fun w hw => harmonicAt_comp_analyticAt (hu _ (hmem hw).2) (analyticAt_inv (hmem hw).1))
    (fun w hw => hb _ (hmem hw).2)
  let g := pohozaevComplexPartial u
  have hg {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R \ {0}) : AnalyticAt ℂ g z :=
    HarmonicAt.analyticAt_complex_partial (hu z hz)
  let r := min R S⁻¹
  have hr : 0 < r := lt_min hR (inv_pos.mpr hS)
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, ‖g z‖ ≤ C := by
    rintro z ⟨hz, hz0 : z ≠ 0⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzR : z ∈ Metric.ball (0 : ℂ) R \ {0} := by
      refine ⟨?_, hz0⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_le (min_le_left _ _)
    have hzS : S < ‖z⁻¹‖ := by
      rw [norm_inv]
      exact lt_inv_of_lt_inv₀ hzpos (hz.trans_le (min_le_right _ _))
    have hchain := pohozaevComplexPartial_comp (f := fun w : ℂ => w⁻¹) (z := z⁻¹)
      (by simpa using hu z hzR) (analyticAt_inv (inv_ne_zero hz0))
    have hd := hdecay z⁻¹ hzS
    simp only [inv_inv, deriv_inv] at hchain
    rw [hchain, norm_mul, norm_neg, norm_inv, norm_pow, norm_inv] at hd
    have h2 : 0 < ‖z‖ ^ 2 := pow_pos hzpos 2
    simp only [inv_pow, inv_inv, div_inv_eq_mul] at hd
    exact le_of_mul_le_mul_right hd h2
  have hdiff : DifferentiableOn ℂ (Function.update g 0 (limUnder (𝓝[≠] 0) g))
      (Metric.ball 0 R) := by
    have hsmall := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds (0 : ℂ) hr)
      (fun z hz => (hg ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1,
        hz.2⟩).differentiableAt.differentiableWithinAt)
      ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hbound z hz⟩
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact ((hsmall 0 (Metric.mem_ball_self hr)).differentiableAt
        (Metric.ball_mem_nhds _ hr)).differentiableWithinAt
    · refine ((hg ⟨hz, hz0⟩).differentiableAt.congr_of_eventuallyEq
        ?_).differentiableWithinAt
      filter_upwards [eventually_ne_nhds hz0] with w hw using Function.update_of_ne hw _ _
  obtain ⟨H, hH⟩ := hdiff.isExactOn_ball
  have hHa : AnalyticOnNhd ℂ H (Metric.ball 0 R) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (hH z hz).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
  have hopen : IsOpen (Metric.ball (0 : ℂ) R \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) R \ {0}) :=
    (punctured_complex_domain_isConnected Metric.isOpen_ball
      (Metric.isConnected_ball hR) (Metric.mem_ball_self hR)).isPreconnected
  obtain ⟨c, hc⟩ := hopen.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) hconn
    (f := fun z => u z - (H z).re)
    (fun z hz => ((hu z hz).1.differentiableAt (by norm_num)).differentiableWithinAt.sub
      ((hHa z hz.1).harmonicAt_re.1.differentiableAt (by norm_num)).differentiableWithinAt)
    (fun z hz => by
      rw [fderiv_fun_sub ((hu z hz).1.differentiableAt (by norm_num))
        ((hHa z hz.1).harmonicAt_re.1.differentiableAt (by norm_num))]
      apply sub_eq_zero.2
      apply fderiv_eq_of_complexPartial_eq
      rw [rigidity_complex_partial_of_analytic_real_part (fun w => (H w).re) H z
        (hHa z hz.1).differentiableAt (Filter.EventuallyEq.refl _ _), (hH z hz.1).deriv,
        Function.update_of_ne hz.2])
  refine ⟨fun z => (H z).re + c, fun z hz => ?_, fun z hz => ?_⟩
  · exact (hHa z hz).harmonicAt_re.add (harmonicAt_const c)
  · have := hc z hz
    dsimp only at this ⊢
    linarith

end RigidityBubbles
