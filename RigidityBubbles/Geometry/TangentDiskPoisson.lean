module

public import RigidityBubbles.Geometry.PohozaevAnalytic
public import RigidityBubbles.Geometry.TangentDiskSides
public import RigidityBubbles.Geometry.MinkowskiCurvature
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tangent disk Poisson estimates

Generic analytic ingredients for `thm:globalWe3` (Theorem 1.1). This
route uses the Poisson formula and makes no positivity assumption on the
harmonic function. The boundary regularity route differs from the paper's
free-boundary smoothness argument.
-/

@[expose] public section

noncomputable section

open Set Filter InnerProductSpace MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- Conversion of the Herglotz average into a normalized Cauchy integral. -/
private theorem rigidity_herglotz_average_eq_cauchy (v : ℂ → ℝ)
    (hcont : ContinuousOn v (Metric.closedBall 0 1))
    (w : ℂ) (hw : w ∈ Metric.ball 0 1) :
    Real.circleAverage (fun ζ : ℂ =>
      herglotzRieszKernel 0 w ζ * (v ζ : ℂ)) 0 1 =
      (Real.pi * Complex.I)⁻¹ *
        circleIntegral (fun ζ : ℂ => (ζ - w)⁻¹ * (v ζ : ℂ)) 0 1 -
      Real.circleAverage (fun ζ : ℂ => (v ζ : ℂ)) 0 1 := by
  have hsep : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ζ - w ≠ 0 := by
    intro ζ hζ hz
    have heq : ζ = w := sub_eq_zero.mp hz
    subst ζ
    simp only [Metric.mem_ball, Metric.mem_sphere] at *
    linarith
  have hfirst : CircleIntegrable
      (fun ζ : ℂ => 2 * ζ * (ζ - w)⁻¹ * (v ζ : ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    apply ContinuousOn.mul
    · apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.inv₀ (by fun_prop)
      exact hsep
    · exact (Complex.continuous_ofReal.comp_continuousOn hcont).mono
        Metric.sphere_subset_closedBall
  have hsecond : CircleIntegrable (fun ζ : ℂ => (v ζ : ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    exact (Complex.continuous_ofReal.comp_continuousOn hcont).mono
      Metric.sphere_subset_closedBall
  have heq : Set.EqOn (fun ζ : ℂ =>
      herglotzRieszKernel 0 w ζ * (v ζ : ℂ))
      (fun ζ : ℂ => 2 * ζ * (ζ - w)⁻¹ * (v ζ : ℂ) - (v ζ : ℂ))
      (Metric.sphere 0 |(1 : ℝ)|) := by
    intro ζ hζ
    have hζ' : ζ ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hζ
    simp only [herglotzRieszKernel_def, sub_zero]
    field_simp [hsep ζ hζ']
    ring
  have hcauchy : Real.circleAverage
      (fun ζ : ℂ => 2 * ζ * (ζ - w)⁻¹ * (v ζ : ℂ)) 0 1 =
      (Real.pi * Complex.I)⁻¹ *
        circleIntegral (fun ζ : ℂ => (ζ - w)⁻¹ * (v ζ : ℂ)) 0 1 := by
    rw [Real.circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
    have hscalar : ((2 * Real.pi * Complex.I : ℂ)⁻¹ * 2) =
        (Real.pi * Complex.I)⁻¹ := by
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp [hp, Complex.I_ne_zero]
    have hint : circleIntegral (fun ζ : ℂ => (ζ - 0)⁻¹ •
          (2 * ζ * (ζ - w)⁻¹ * (v ζ : ℂ))) 0 1 =
        2 * circleIntegral (fun ζ : ℂ => (ζ - w)⁻¹ * (v ζ : ℂ)) 0 1 := by
      rw [← circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr (by norm_num)
      intro ζ hζ
      have hz : ζ ≠ 0 := by
        intro hz
        subst ζ
        simp at hζ
      simp only [sub_zero, smul_eq_mul]
      have hcancel : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hz
      calc
        ζ⁻¹ * (2 * ζ * (ζ - w)⁻¹ * (v ζ : ℂ)) =
            2 * (ζ⁻¹ * ζ) * (ζ - w)⁻¹ * (v ζ : ℂ) := by ring
        _ = 2 * ((ζ - w)⁻¹ * (v ζ : ℂ)) := by rw [hcancel]; ring
    rw [hint]
    simp only [smul_eq_mul, ← mul_assoc, hscalar]
  rw [Real.circleAverage_congr_sphere heq,
    Real.circleAverage_fun_sub hfirst hsecond, hcauchy]

/-- Conversion of the differentiated Cauchy integral into an angular average. -/
private theorem rigidity_cauchy_derivative_eq_average (v : ℂ → ℝ)
    (w : ℂ) (_hw : w ∈ Metric.ball 0 1) :
    (Real.pi * Complex.I)⁻¹ *
        circleIntegral (fun ζ : ℂ => (ζ - w) ^ (-2 : ℤ) * (v ζ : ℂ)) 0 1 =
      Real.circleAverage (fun ζ : ℂ => 2 * ζ * (v ζ : ℂ) / (ζ - w)^2) 0 1 := by
  rw [Real.circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0)]
  have hscalar : ((2 * Real.pi * Complex.I : ℂ)⁻¹ * 2) =
      (Real.pi * Complex.I)⁻¹ := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hp, Complex.I_ne_zero]
  have hint :
      circleIntegral (fun ζ : ℂ => (ζ - 0)⁻¹ •
          (2 * ζ * (v ζ : ℂ) / (ζ - w)^2)) 0 1 =
      2 * circleIntegral (fun ζ : ℂ => (ζ - w) ^ (-2 : ℤ) * (v ζ : ℂ)) 0 1 := by
    rw [← circleIntegral.integral_const_mul]
    apply circleIntegral.integral_congr (by norm_num)
    intro ζ hζ
    have hz : ζ ≠ 0 := by
      intro hz
      subst ζ
      simp at hζ
    simp only [sub_zero, smul_eq_mul, zpow_neg, zpow_ofNat, div_eq_mul_inv]
    have hcancel : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hz
    calc
      ζ⁻¹ * (2 * ζ * (v ζ : ℂ) * ((ζ - w)^2)⁻¹) =
          2 * (ζ⁻¹ * ζ) * ((ζ - w)^2)⁻¹ * (v ζ : ℂ) := by ring
      _ = 2 * (((ζ - w)^2)⁻¹ * (v ζ : ℂ)) := by rw [hcancel]; ring
  rw [hint]
  simp only [smul_eq_mul, ← mul_assoc, hscalar]

/-- The real part of the Herglotz average reconstructs the harmonic function. -/
private theorem rigidity_herglotz_average_real (v : ℂ → ℝ)
    (hv : HarmonicOnNhd v (Metric.ball 0 1))
    (hcont : ContinuousOn v (Metric.closedBall 0 1))
    (w : ℂ) (hw : w ∈ Metric.ball 0 1) :
    (Real.circleAverage (fun ζ : ℂ =>
      herglotzRieszKernel 0 w ζ * (v ζ : ℂ)) 0 1).re = v w := by
  have hp := (InnerProductSpace.HarmonicContOnCl.mk_ball hv hcont).circleAverage_re_herglotzRieszKernel_smul hw
  let g : ℂ → ℂ := fun ζ => herglotzRieszKernel 0 w ζ * (v ζ : ℂ)
  have hsep : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ζ - w ≠ 0 := by
    intro ζ hζ hz
    have heq : ζ = w := sub_eq_zero.mp hz
    subst ζ
    simp only [Metric.mem_ball, Metric.mem_sphere] at *
    linarith
  have hg : CircleIntegrable g 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    dsimp only [g]
    simp only [herglotzRieszKernel_def, sub_zero]
    apply ContinuousOn.mul
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro ζ hζ
      exact hsep ζ hζ
    · exact (Complex.continuous_ofReal.comp_continuousOn hcont).mono
        Metric.sphere_subset_closedBall
  have hcomm := Complex.reCLM.circleAverage_comp_comm hg
  have heq : (Complex.reCLM ∘ g) =
      ((Complex.re ∘ herglotzRieszKernel 0 w) • v) := by
    ext ζ
    simp [g, Function.comp_def, Complex.mul_re]
  rw [heq] at hcomm
  simpa only [Complex.reCLM_apply] using hcomm.symm.trans hp

/-- Differentiated Poisson formula on the unit disk for `thm:globalWe3`
(Theorem 1.1). The boundary data may have either sign. -/
theorem rigidity_disk_poisson_complex_partial (v : ℂ → ℝ)
    (hv : HarmonicOnNhd v (Metric.ball 0 1))
    (hcont : ContinuousOn v (Metric.closedBall 0 1))
    (ξ : ℂ) (hξ : ξ ∈ Metric.ball 0 1) :
    pohozaevComplexPartial v ξ =
      Real.circleAverage (fun ζ : ℂ => 2 * ζ * (v ζ : ℂ) / (ζ - ξ)^2) 0 1 := by
  let A : ℂ → ℂ := fun w => (Real.pi * Complex.I)⁻¹ *
    circleIntegral (fun ζ : ℂ => (ζ - w)⁻¹ * (v ζ : ℂ)) 0 1 -
    Real.circleAverage (fun ζ : ℂ => (v ζ : ℂ)) 0 1
  have hf : CircleIntegrable (fun ζ : ℂ => (v ζ : ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    exact (Complex.continuous_ofReal.comp_continuousOn hcont).mono
      Metric.sphere_subset_closedBall
  have hnot : ξ ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    simp only [abs_one, Metric.mem_sphere, Metric.mem_ball] at *
    linarith
  have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul hf hnot
  have hA : HasDerivAt A
      (Real.circleAverage (fun ζ : ℂ => 2 * ζ * (v ζ : ℂ) / (ζ - ξ)^2) 0 1) ξ := by
    have hc := rigidity_cauchy_derivative_eq_average v ξ hξ
    rw [← hc]
    simpa only [A, smul_eq_mul] using
      ((hd.const_mul (Real.pi * Complex.I)⁻¹).sub_const
        (Real.circleAverage (fun ζ : ℂ => (v ζ : ℂ)) 0 1))
  have he : v =ᶠ[𝓝 ξ] fun w => (A w).re := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hξ] with w hw
    rw [← rigidity_herglotz_average_real v hv hcont w hw,
      rigidity_herglotz_average_eq_cauchy v hcont w hw]
  rw [rigidity_complex_partial_of_analytic_real_part v A ξ hA.differentiableAt he,
    hA.deriv]


#print axioms rigidity_disk_poisson_complex_partial

/-- Squared distance from a point on the unit circle to a radial point. -/
private theorem rigidity_unit_circle_radial_norm (ζ : ℂ) (r : ℝ) (hζ : ‖ζ‖ = 1) :
    ‖ζ - (r : ℂ)‖^2 = (1 - r)^2 + r * ‖ζ - 1‖^2 := by
  have hn := Complex.normSq_eq_norm_sq ζ
  rw [hζ] at hn
  simp only [Complex.normSq_apply, one_pow] at hn
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_zero]
  linear_combination (1 - r) * hn

/-- The quadratic contact condition uniformly bounds the radial kernel. -/
private theorem rigidity_quadratic_kernel_bound (ζ : ℂ) (r v K : ℝ)
    (hζ : ‖ζ‖ = 1) (hr : (1 / 2 : ℝ) ≤ r) (hv : |v| ≤ K * ‖ζ - 1‖^2) :
    ‖2 * ζ * (v : ℂ) / (ζ - (r : ℂ))^2‖ ≤ 4 * |K| := by
  by_cases hz : ζ - (r : ℂ) = 0
  · simp [hz]
  · have hdenpos : 0 < ‖ζ - (r : ℂ)‖^2 := pow_pos (norm_pos_iff.mpr hz) _
    have hdist := rigidity_unit_circle_radial_norm ζ r hζ
    have hden : (1 / 2 : ℝ) * ‖ζ - 1‖^2 ≤ ‖ζ - (r : ℂ)‖^2 := by
      nlinarith [sq_nonneg (1 - r), mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖ζ - 1‖)]
    have hv' : |v| ≤ |K| * ‖ζ - 1‖^2 :=
      hv.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _))
    have hm : 0 ≤ |K| * (‖ζ - (r : ℂ)‖^2 - (1 / 2 : ℝ) * ‖ζ - 1‖^2) :=
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hden)
    rw [norm_div, Complex.norm_mul, Complex.norm_mul, Complex.norm_two,
      hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_pow]
    apply (div_le_iff₀ hdenpos).2
    nlinarith [hv', hm]

/-- On the unit circle the endpoint kernel is real and negative. -/
private theorem rigidity_unit_circle_kernel_endpoint (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hζ1 : ζ ≠ 1) :
    2 * ζ / (ζ - 1)^2 = (-2 : ℂ) / ((‖ζ - 1‖^2 : ℝ) : ℂ) := by
  have hn := Complex.normSq_eq_norm_sq ζ
  rw [hζ] at hn
  simp only [Complex.normSq_apply, one_pow] at hn
  have hd : ‖ζ - 1‖^2 = (ζ.re - 1)^2 + ζ.im^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero]
    ring
  have hs : ((‖ζ - 1‖^2 : ℝ) : ℂ) * ζ = -(ζ - 1)^2 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        pow_two, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, hd]
      linear_combination (ζ.re - 1) * hn
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
        pow_two, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, hd]
      linear_combination ζ.im * hn
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ1
  have hr : ((‖ζ - 1‖^2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  apply (div_eq_div_iff (pow_ne_zero 2 hz) hr).mpr
  linear_combination 2 * hs

/-- Joint contact-point convergence for quadratic signed data in
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_quadratic_circle_kernel_trace
    (b : ℂ → ℂ → ℝ) (S : Set ℂ) (K : ℝ)
    (hb : ContinuousOn (fun p : ℂ × ℂ => b p.1 p.2)
      (S ×ˢ Metric.sphere (0 : ℂ) 1))
    (hK : ∀ p ∈ S, ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      |b p ζ| ≤ K * ‖ζ - 1‖^2)
    (p : ℂ) (hp : p ∈ S) :
    Tendsto
      (fun q : ℂ × ℝ => Real.circleAverage
        (fun ζ : ℂ => 2 * ζ * (b q.1 ζ : ℂ) / (ζ - (q.2 : ℂ))^2) 0 1)
      (𝓝[ S ×ˢ Icc (1 / 2 : ℝ) 1 ] (p, 1))
      (𝓝 ((-2 : ℂ) * Real.circleAverage
        (fun ζ : ℂ => ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) 0 1)) := by
  let Q : (ℂ × ℝ) → ℝ → ℂ := fun q t =>
    2 * circleMap 0 1 t * (b q.1 (circleMap 0 1 t) : ℂ) /
      (circleMap 0 1 t - (q.2 : ℂ))^2
  let H : ℝ → ℂ := fun t => (-2 : ℂ) *
    ((b p (circleMap 0 1 t) / ‖circleMap 0 1 t - 1‖^2 : ℝ) : ℂ)
  let l := 𝓝[ S ×ˢ Icc (1 / 2 : ℝ) 1 ] (p, 1)
  have hmeas : ∀ᶠ q in l, AEStronglyMeasurable (Q q)
      (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hbq : ContinuousOn (b q.1) (Metric.sphere (0 : ℂ) 1) := by
      apply hb.comp (continuousOn_const.prodMk continuousOn_id)
      intro ζ hζ
      exact ⟨hq.1, hζ⟩
    have hc : Continuous (fun t : ℝ => b q.1 (circleMap 0 1 t)) := by
      apply hbq.comp_continuous (continuous_circleMap 0 1)
      intro t
      simp
    have hnum : Continuous (fun t : ℝ => 2 * circleMap 0 1 t * (b q.1 (circleMap 0 1 t) : ℂ)) :=
      (continuous_const.mul (continuous_circleMap 0 1)).mul (Complex.continuous_ofReal.comp hc)
    have hden : Continuous (fun t : ℝ => (circleMap 0 1 t - (q.2 : ℂ))^2) := by fun_prop
    exact (hnum.measurable.div hden.measurable).aestronglyMeasurable
  have hbound : ∀ᶠ q in l, ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ uIoc (0 : ℝ) (2 * Real.pi) → ‖Q q t‖ ≤ 4 * |K| := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards with t _
    have hζ : circleMap 0 1 t ∈ Metric.sphere (0 : ℂ) 1 := by
      simp
    have hnorm : ‖circleMap 0 1 t‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hζ
    exact rigidity_quadratic_kernel_bound _ q.2 _ K hnorm hq.2.1 (hK q.1 hq.1 _ hζ)
  have hpoint : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      Tendsto (fun q => Q q t) l (𝓝 (H t)) := by
    filter_upwards with t _
    let ζ := circleMap 0 1 t
    have hζ : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [ζ]
    have hζnorm : ‖ζ‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hζ
    by_cases hζ1 : ζ = 1
    · have hbzero (z : ℂ) (hz : z ∈ S) : b z ζ = 0 := by
        have h := hK z hz ζ hζ
        apply abs_nonpos_iff.mp
        simpa [hζ1] using h
      have hzero : H t = 0 := by
        change (-2 : ℂ) * ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ) = 0
        simp [hbzero p hp]
      rw [hzero]
      have he : (fun q => Q q t) =ᶠ[l] (fun _ => (0 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with q hq
        change 2 * ζ * (b q.1 ζ : ℂ) / (ζ - (q.2 : ℂ))^2 = 0
        simp [hbzero q.1 hq.1]
      exact tendsto_const_nhds.congr' he.symm
    · have hpair : Tendsto (fun q : ℂ × ℝ => (q.1, ζ)) l
          (𝓝[S ×ˢ Metric.sphere (0 : ℂ) 1] (p, ζ)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have hc : Continuous (fun q : ℂ × ℝ => (q.1, ζ)) := by fun_prop
          exact hc.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with q hq
          exact ⟨hq.1, hζ⟩
      have hval : Tendsto (fun q : ℂ × ℝ => b q.1 ζ) l (𝓝 (b p ζ)) :=
        (hb (p, ζ) ⟨hp, hζ⟩).tendsto.comp hpair
      have hr : Tendsto (fun q : ℂ × ℝ => (q.2 : ℂ)) l (𝓝 (1 : ℂ)) := by
        have hc : Continuous (fun q : ℂ × ℝ => (q.2 : ℂ)) := by fun_prop
        have h : Tendsto (fun q : ℂ × ℝ => (q.2 : ℂ)) l (𝓝 ((1 : ℝ) : ℂ)) :=
          hc.continuousAt.continuousWithinAt
        simpa only [Complex.ofReal_one] using h
      have hqval := Complex.continuous_ofReal.continuousAt.tendsto.comp hval
      have hden : (ζ - (1 : ℂ))^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hζ1)
      have hlim : Tendsto (fun q => Q q t) l (𝓝 (2 * ζ * (b p ζ : ℂ) / (ζ - 1)^2)) :=
        (tendsto_const_nhds.mul hqval).div ((tendsto_const_nhds.sub hr).pow 2) hden
      have hend := rigidity_unit_circle_kernel_endpoint ζ hζnorm hζ1
      have halgebra : 2 * ζ * (b p ζ : ℂ) / (ζ - 1)^2 =
          (-2 : ℂ) * ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, ← div_mul_eq_mul_div, hend]
        ring
      rw [halgebra] at hlim
      exact hlim
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 4 * |K|) hmeas hbound intervalIntegrable_const hpoint
  have hscale := (tendsto_const_nhds : Tendsto
    (fun _ : ℂ × ℝ => (2 * Real.pi)⁻¹) l (𝓝 ((2 * Real.pi)⁻¹ : ℝ))).smul hdct
  have heq : (-2 : ℂ) * Real.circleAverage
      (fun ζ : ℂ => ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) 0 1 =
      ((2 * Real.pi)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..2 * Real.pi, H t := by
    simpa only [smul_eq_mul, Real.circleAverage_def, H] using
      (Real.circleAverage_fun_smul (a := (-2 : ℂ))
        (f := fun ζ : ℂ => ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) (c := 0) (R := 1)).symm
  rw [heq]
  with_unfolding_all exact hscale

#print axioms rigidity_unit_circle_radial_norm
#print axioms rigidity_quadratic_kernel_bound
#print axioms rigidity_unit_circle_kernel_endpoint
#print axioms rigidity_quadratic_circle_kernel_trace

end RigidityBubbles

namespace RigidityBubbles

/-- Uniform normal and tangent-disk data for a domain. The smaller closed
outer disks meet the boundary only at their contact point. -/
structure RigidityTangentGeometry (D : JordanInterior) where
  /-- Common smaller tangent radius. -/
  radius : ℝ
  /-- The radius is strictly positive. -/
  radius_pos : 0 < radius
  /-- The outward unit normal on the boundary. -/
  normal : ℂ → ℂ
  /-- The normal is continuous on the boundary. -/
  normal_continuous : ContinuousOn normal (range D.curve)
  /-- The normal has unit norm. -/
  normal_unit : ∀ p ∈ range D.curve, ‖normal p‖ = 1
  /-- The descended normal agrees with the original parametrized normal. -/
  normal_curve : ∀ t, normal (D.curve t) = D.normal t
  /-- The open interior tangent disk is inside the obstacle. -/
  inner_disk : ∀ p ∈ range D.curve,
    Metric.ball (p - (radius : ℂ) * normal p) radius ⊆ D.interior
  /-- The closed exterior tangent disk away from contact lies in the exterior. -/
  outer_disk : ∀ p ∈ range D.curve, ∀ w ∈
    Metric.closedBall (p + (radius : ℂ) * normal p) radius,
    w ≠ p → w ∈ D.exterior
  /-- Every nearby exterior point has a nearest boundary point on its normal. -/
  nearest : ∀ w ∈ D.exterior, (∃ p ∈ range D.curve, dist w p < radius) →
    ∃ p ∈ range D.curve, ∃ r : ℝ, 0 < r ∧ r < radius ∧
      w = p + (r : ℂ) * normal p ∧ dist w p = r ∧
      ∀ q ∈ range D.curve, dist w p ≤ dist w q

/-- Descend the normal and choose smaller tangent disks for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_boundary_normal_on_frontier (D : JordanInterior) :
    Nonempty (RigidityTangentGeometry D) := by
  classical
  have hdisks : ∃ R : ℝ, 0 < R ∧
      (∀ t, Metric.ball (D.curve t - (R : ℂ) * D.normal t) R ⊆ D.interior) ∧
      (∀ t, Metric.ball (D.curve t + (R : ℂ) * D.normal t) R ⊆ D.exterior) := by
    obtain ⟨R, hR, hin, hout⟩ := D.pohozaev_tangent_disks_avoid_frontier
    have ho := D.pohozaev_outer_tangent_disk_subset hR hout
    have hm := D.pohozaev_interior_meets_inner_tangent_disk hR ho
    exact ⟨R, hR, D.pohozaev_inner_tangent_disk_subset hR hin hm, ho⟩
  obtain ⟨R, hR, hin, hout⟩ := hdisks
  have hnormal : ∃ n : ℂ → ℂ, ContinuousOn n (range D.curve) ∧
      ∀ t, n (D.curve t) = D.normal t := by
    have hper : Function.Periodic (fun t => (D.curve t, D.normal t)) D.length := by
      intro t
      simp only [D.periodic, JordanInterior.normal, D.deriv_periodic]
    have hfiber : ∀ s t, D.curve s = D.curve t → D.normal s = D.normal t := by
      intro s t hst
      obtain ⟨u, hu, hs⟩ := hper.exists_mem_Ico₀ D.length_pos s
      obtain ⟨v, hv, ht⟩ := hper.exists_mem_Ico₀ D.length_pos t
      have hc : D.curve u = D.curve v := by
        have hs' := congrArg Prod.fst hs
        have ht' := congrArg Prod.fst ht
        exact hs'.symm.trans (hst.trans ht')
      have huv := D.simple u hu v hv hc
      have hs' := congrArg Prod.snd hs
      have ht' := congrArg Prod.snd ht
      subst v
      exact hs'.trans ht'.symm
    let f : Icc (0 : ℝ) D.length → range D.curve := fun t =>
      ⟨D.curve t, ⟨t, rfl⟩⟩
    let g : range D.curve → ℂ := fun p => D.normal (Classical.choose p.property)
    have hg : ∀ t, g ⟨D.curve t, ⟨t, rfl⟩⟩ = D.normal t := by
      intro t
      apply hfiber
      exact Classical.choose_spec (show D.curve t ∈ range D.curve from ⟨t, rfl⟩)
    have hsurj : Function.Surjective f := by
      rintro ⟨p, t, rfl⟩
      obtain ⟨u, hu, heq⟩ := hper.exists_mem_Ico₀ D.length_pos t
      refine ⟨⟨u, Ico_subset_Icc_self hu⟩, ?_⟩
      apply Subtype.ext
      exact (congrArg Prod.fst heq).symm
    have hfcont : Continuous f :=
      (D.curve_C1.continuous.comp continuous_subtype_val).subtype_mk _
    have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj hfcont
    have hgcont : Continuous g := by
      apply hquot.continuous_iff.mpr
      have heq : g ∘ f = fun t : Icc (0 : ℝ) D.length => D.normal t := by
        funext t
        exact hg t
      rw [heq]
      change Continuous (fun t : Icc (0 : ℝ) D.length => -(Complex.I * deriv D.curve t))
      exact (((continuous_const : Continuous (fun _ : Icc (0 : ℝ) D.length => Complex.I)).mul
        (D.curve_C1.continuous_deriv_one.comp continuous_subtype_val))).neg
    let n : ℂ → ℂ := fun p => if hp : p ∈ range D.curve then g ⟨p, hp⟩ else 0
    refine ⟨n, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (fun p : range D.curve => n p) = g := by
        funext p
        exact dite_eq_left p.property
      change Continuous (fun p : range D.curve => n p)
      rw [heq]
      exact hgcont
    · intro t
      dsimp only [n]
      rw [dite_eq_left (show D.curve t ∈ range D.curve from ⟨t, rfl⟩)]
      exact hg t
  obtain ⟨n, hncont, hncurve⟩ := hnormal
  have hunit : ∀ p ∈ range D.curve, ‖n p‖ = 1 := by
    rintro p ⟨t, rfl⟩
    rw [hncurve, D.pohozaev_normal_norm]
  let ρ : ℝ := R / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hinner : ∀ p ∈ range D.curve,
      Metric.ball (p - (ρ : ℂ) * n p) ρ ⊆ D.interior := by
    rintro p ⟨t, rfl⟩
    rw [hncurve]
    apply Set.Subset.trans _ (hin t)
    apply Metric.ball_subset_ball'
    have hd : dist (D.curve t - (ρ : ℂ) * D.normal t)
        (D.curve t - (R : ℂ) * D.normal t) = R - ρ := by
      rw [dist_eq_norm]
      have heq : D.curve t - (ρ : ℂ) * D.normal t -
          (D.curve t - (R : ℂ) * D.normal t) =
          ((R - ρ : ℝ) : ℂ) * D.normal t := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by dsimp [ρ]; linarith), D.pohozaev_normal_norm, mul_one]
    rw [hd]
    linarith
  have houter : ∀ p ∈ range D.curve, ∀ w ∈
      Metric.closedBall (p + (ρ : ℂ) * n p) ρ,
      w ≠ p → w ∈ D.exterior := by
    rintro p ⟨t, rfl⟩ w hw hne
    rw [hncurve] at hw
    apply hout t
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm]
    have hs : Complex.normSq (w - (D.curve t + (ρ : ℂ) * D.normal t)) ≤ ρ^2 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (w - (D.curve t + (ρ : ℂ) * D.normal t))]
    have hn : Complex.normSq (D.normal t) = 1 := by
      rw [Complex.normSq_eq_norm_sq, D.pohozaev_normal_norm]
      norm_num
    have hx : 0 < Complex.normSq (w - D.curve t) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
    have hid : Complex.normSq (w - (D.curve t + (R : ℂ) * D.normal t)) =
        2 * Complex.normSq (w - (D.curve t + (ρ : ℂ) * D.normal t)) -
        Complex.normSq (w - D.curve t) + 2 * ρ^2 * Complex.normSq (D.normal t) := by
      dsimp [ρ]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hn] at hid
    have hs' : Complex.normSq (w - (D.curve t + (R : ℂ) * D.normal t)) < R^2 := by
      dsimp [ρ] at hs hid
      nlinarith
    rw [Complex.normSq_eq_norm_sq] at hs'
    nlinarith [norm_nonneg (w - (D.curve t + (R : ℂ) * D.normal t))]
  have hnearest : ∀ w ∈ D.exterior, (∃ p ∈ range D.curve, dist w p < ρ) →
      ∃ p ∈ range D.curve, ∃ r : ℝ, 0 < r ∧ r < ρ ∧
        w = p + (r : ℂ) * n p ∧ dist w p = r ∧
        ∀ q ∈ range D.curve, dist w p ≤ dist w q := by
    rintro w hw ⟨p, ⟨s, rfl⟩, hp⟩
    obtain ⟨t, ht⟩ := D.pohozaev_boundary_nearest_parameter w
    have hmin : ∀ q ∈ range D.curve, dist w (D.curve t) ≤ dist w q := by
      rintro q ⟨v, rfl⟩
      have hv := ht v
      simp only [dist_eq_norm] 
      rw [norm_sub_rev w (D.curve t), norm_sub_rev w (D.curve v)]
      nlinarith [norm_nonneg (D.curve t - w), norm_nonneg (D.curve v - w)]
    have hclose : dist w (D.curve t) < ρ := lt_of_le_of_lt (hmin _ ⟨s, rfl⟩) hp
    obtain ⟨r, hr⟩ := D.pohozaev_nearest_parameter_normal ht
    have hdist : dist w (D.curve t) = |r| := by
      rw [dist_eq_norm, hr]
      have heq : D.curve t + (r : ℂ) * D.normal t - D.curve t =
          (r : ℂ) * D.normal t := by ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        D.pohozaev_normal_norm, mul_one]
    have habs : |r| < ρ := by simpa [hdist] using hclose
    have hrne : r ≠ 0 := by
      intro hzero
      have heq : w = D.curve t := by simpa [hzero] using hr
      have hb : w ∈ frontier D.interior := by
        rw [heq, D.boundary_eq]
        exact ⟨t, rfl⟩
      exact hw (frontier_subset_closure hb)
    have hrpos : 0 < r := by
      by_contra h
      have hrneg : r < 0 := lt_of_le_of_ne (le_of_not_gt h) hrne
      have hmem := (D.pohozaev_normal_point_mem_tangent_disk t (ρ := R) (neg_pos.mpr hrneg)
        (by have := habs; rw [abs_of_neg hrneg] at this; dsimp [ρ] at this; linarith)).1
      have hwi : w ∈ D.interior := by
        apply hin t
        convert hmem using 1
        simp [hr]
      exact hw (subset_closure hwi)
    have hrl : r < ρ := by simpa [abs_of_pos hrpos] using habs
    refine ⟨D.curve t, ⟨t, rfl⟩, r, hrpos, hrl, ?_, ?_, hmin⟩
    · simpa [hncurve] using hr
    · simpa [abs_of_pos hrpos] using hdist
  exact ⟨⟨ρ, hρ, n, hncont, hunit, hncurve, hinner, houter, hnearest⟩⟩

#print axioms rigidity_boundary_normal_on_frontier

/-- Quadratic estimate on each exterior tangent circle for signed data in
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_exterior_tangent_circle_quadratic (D : JordanInterior)
    (T : RigidityTangentGeometry D) (u : ℂ → ℝ)
    (hu : ∀ p ∈ range D.curve, ∀ w ∈ closure D.exterior,
      |u w| ≤ 2 * Real.log
        (‖w - (p - (T.radius : ℂ) * T.normal p)‖ / T.radius)) :
    ∀ p ∈ range D.curve, ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      |u (p + (T.radius : ℂ) * T.normal p * (1 - ζ))| ≤ 2 * ‖ζ - 1‖^2 := by
  intro p hp ζ hζ
  have hζnorm : ‖ζ‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hζ
  have hζsq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζnorm]
    norm_num
  have hsquare : ‖(2 : ℂ) - ζ‖^2 = 1 + 2 * ‖ζ - 1‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at *
    norm_num at *
    nlinarith
  have hpos : 0 < ‖(2 : ℂ) - ζ‖^2 := by
    nlinarith [sq_nonneg ‖ζ - 1‖]
  have hclosed : p + (T.radius : ℂ) * T.normal p * (1 - ζ) ∈
      closure D.exterior := by
    by_cases heq : p + (T.radius : ℂ) * T.normal p * (1 - ζ) = p
    · rw [heq, JordanInterior.exterior, closure_compl, D.interior_closure_eq]
      have hfront : p ∈ frontier D.interior := by
        rw [D.boundary_eq]
        exact hp
      rw [D.interior_open.frontier_eq] at hfront
      exact hfront.2
    · apply subset_closure
      apply T.outer_disk p hp _ _ heq
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hd : p + (T.radius : ℂ) * T.normal p * (1 - ζ) -
          (p + (T.radius : ℂ) * T.normal p) =
          -((T.radius : ℂ) * T.normal p * ζ) := by ring
      rw [hd, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos T.radius_pos, T.normal_unit p hp, hζnorm]
      simp
  have hratio :
      ‖p + (T.radius : ℂ) * T.normal p * (1 - ζ) -
        (p - (T.radius : ℂ) * T.normal p)‖ / T.radius = ‖(2 : ℂ) - ζ‖ := by
    have heq : p + (T.radius : ℂ) * T.normal p * (1 - ζ) -
        (p - (T.radius : ℂ) * T.normal p) =
        (T.radius : ℂ) * T.normal p * (2 - ζ) := by ring
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos T.radius_pos, T.normal_unit p hp, mul_one, mul_div_cancel_left₀ _
        (ne_of_gt T.radius_pos)]
  have hlog : 2 * Real.log ‖(2 : ℂ) - ζ‖ ≤ 2 * ‖ζ - 1‖^2 := by
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_pow] at h
    rw [hsquare] at h
    norm_num at h
    linarith
  have hb := hu p hp _ hclosed
  rw [hratio] at hb
  exact le_trans hb hlog

#print axioms rigidity_exterior_tangent_circle_quadratic

open scoped Classical in
/-- A joint radial limit gives an unrestricted continuous extension by passing
through a nearest boundary point. -/
private theorem rigidity_tangent_disk_trace_continuous (D : JordanInterior)
    (T : RigidityTangentGeometry D) (u a : ℂ → ℝ)
    (hharm : HarmonicOnNhd u D.exterior)
    (hacont : ContinuousOn a (range D.curve))
    (hradial : ∀ p ∈ range D.curve, Tendsto
      (fun q : ℂ × ℝ => pohozaevComplexPartial u
        (q.1 + (q.2 : ℂ) * T.normal q.1))
      (𝓝[(range D.curve) ×ˢ Ioc (0 : ℝ) (T.radius / 2)] (p, 0))
      (𝓝 ((a p : ℂ) * star (T.normal p)))) :
    ContinuousOn (fun z => if z ∈ D.exterior then pohozaevComplexPartial u z
      else (a z : ℂ) * star (T.normal z)) (closure D.exterior) := by
  let P : ℂ → ℂ := fun z => if z ∈ D.exterior then pohozaevComplexPartial u z
    else (a z : ℂ) * star (T.normal z)
  change ContinuousOn P (closure D.exterior)
  have hinterior : ∀ z ∈ D.exterior, ContinuousAt (pohozaevComplexPartial u) z := by
    intro z hz
    exact (HarmonicAt.analyticAt_complex_partial (hharm z hz)).continuousAt
  have hboundary : ∀ z ∈ closure D.exterior, z ∉ D.exterior → z ∈ range D.curve := by
    intro z hz hnot
    have hcl : z ∈ closure D.interior := by
      by_contra hc
      exact hnot hc
    have hout : z ∉ D.interior := by
      rw [JordanInterior.exterior, closure_compl, D.interior_closure_eq] at hz
      exact hz
    rw [← D.boundary_eq, D.interior_open.frontier_eq]
    exact ⟨hcl, hout⟩
  have hboundary_cont : ContinuousOn
      (fun z : ℂ => (a z : ℂ) * star (T.normal z)) (range D.curve) := by
    exact (Complex.continuous_ofReal.comp_continuousOn hacont).mul
      (Complex.continuous_conj.comp_continuousOn T.normal_continuous)
  intro z hz
  by_cases hext : z ∈ D.exterior
  · have heq : P =ᶠ[𝓝 z] pohozaevComplexPartial u := by
      filter_upwards [D.exterior_isOpen.mem_nhds hext] with w hw
      simp [P, hw]
    exact ((hinterior z hext).congr_of_eventuallyEq heq).continuousWithinAt
  · have hzboundary := hboundary z hz hext
    have hnear : ∀ w ∈ D.exterior, dist w z < T.radius / 2 →
        ∃ p ∈ range D.curve, ∃ r : ℝ, 0 < r ∧ r ≤ T.radius / 2 ∧
          w = p + (r : ℂ) * T.normal p ∧ r ≤ dist w z ∧
          dist p z ≤ 2 * dist w z := by
      intro w hw hwclose
      have hwclose' : dist w z < T.radius := by linarith [T.radius_pos]
      obtain ⟨p, hp, r, hr, hrR, hwp, hdist, hmin⟩ :=
        T.nearest w hw ⟨z, hzboundary, hwclose'⟩
      have hrle : r ≤ dist w z := by
        rw [← hdist]
        exact hmin z hzboundary
      have hpclose : dist p z ≤ 2 * dist w z := by
        have htriangle := dist_triangle p w z
        rw [dist_comm p w, hdist] at htriangle
        linarith
      exact ⟨p, hp, r, hr, le_of_lt (lt_of_le_of_lt hrle hwclose), hwp, hrle, hpclose⟩
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hrad⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hradial z hzboundary) ε hε
    obtain ⟨η, hη, hbd⟩ :=
      Metric.continuousWithinAt_iff.mp (hboundary_cont z hzboundary) ε hε
    have hR := T.radius_pos
    refine ⟨min (T.radius / 2) (min (δ / 2) η), by positivity, ?_⟩
    intro w hw hwz
    obtain ⟨hdR, hdδ, hdη⟩ := (show dist w z < T.radius / 2 ∧
        dist w z < δ / 2 ∧ dist w z < η by simpa only [lt_min_iff] using hwz)
    by_cases hwext : w ∈ D.exterior
    · obtain ⟨p, hp, r, hr, hrR, hwp, hrle, hpclose⟩ := hnear w hwext hdR
      have hd : dist (p, r) (z, (0 : ℝ)) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        change dist p z < δ ∧ dist r 0 < δ
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        constructor <;> linarith
      simp only [P, ite_eq_left hwext, ite_eq_right hext]
      rw [hwp]
      exact @hrad (p, r) ⟨hp, hr, hrR⟩ hd
    · simp only [P, ite_eq_right hwext, ite_eq_right hext]
      exact hbd (hboundary w hw hwext) hdη

/-- Joint radial and unrestricted complex-gradient trace for signed data in
`thm:globalWe3` (Theorem 1.1). No positivity is assumed. -/
theorem rigidity_tangent_disk_gradient_trace (D : JordanInterior)
    (T : RigidityTangentGeometry D) (u : ℂ → ℝ)
    (hcont : Continuous u) (hharm : HarmonicOnNhd u D.exterior)
    (_hzero : ∀ p ∈ range D.curve, u p = 0)
    (hbarrier : ∀ p ∈ range D.curve, ∀ w ∈ closure D.exterior,
      |u w| ≤ 2 * Real.log
        (‖w - (p - (T.radius : ℂ) * T.normal p)‖ / T.radius)) :
    ∃ a : ℂ → ℝ, ∃ P : ℂ → ℂ,
      ContinuousOn a (range D.curve) ∧
      ContinuousOn P (closure D.exterior) ∧
      EqOn P (pohozaevComplexPartial u) D.exterior ∧
      (∀ p ∈ range D.curve, P p = (a p : ℂ) * star (T.normal p)) ∧
      (∀ p ∈ range D.curve, a p = (2 / T.radius) *
        Real.circleAverage (fun ζ : ℂ =>
          u (p + (T.radius : ℂ) * T.normal p * (1 - ζ)) / ‖ζ - 1‖^2) 0 1) ∧
      (∀ p ∈ range D.curve, Tendsto
        (fun q : ℂ × ℝ => pohozaevComplexPartial u
          (q.1 + (q.2 : ℂ) * T.normal q.1))
        (𝓝[(range D.curve) ×ˢ Ioc (0 : ℝ) (T.radius / 2)] (p, 0))
        (𝓝 (P p))) := by
  classical
  let b : ℂ → ℂ → ℝ := fun p ζ =>
    u (p + (T.radius : ℂ) * T.normal p * (1 - ζ))
  let a : ℂ → ℝ := fun p => (2 / T.radius) *
    Real.circleAverage (fun ζ : ℂ => b p ζ / ‖ζ - 1‖^2) 0 1
  let P : ℂ → ℂ := fun z => if z ∈ D.exterior then pohozaevComplexPartial u z
    else (a z : ℂ) * star (T.normal z)
  have hb : ContinuousOn (fun q : ℂ × ℂ => b q.1 q.2)
      ((range D.curve) ×ˢ Metric.sphere (0 : ℂ) 1) := by
    have hn : ContinuousOn (fun q : ℂ × ℂ => T.normal q.1)
        ((range D.curve) ×ˢ Metric.sphere (0 : ℂ) 1) :=
      T.normal_continuous.comp continuousOn_fst (by intro q hq; exact hq.1)
    apply hcont.comp_continuousOn
    exact continuousOn_fst.add ((continuousOn_const.mul hn).mul
      (continuousOn_const.sub continuousOn_snd))
  have hquad : ∀ p ∈ range D.curve, ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      |b p ζ| ≤ 2 * ‖ζ - 1‖^2 := by
    exact rigidity_exterior_tangent_circle_quadratic D T u hbarrier
  have hkernel (p : ℂ) (hp : p ∈ range D.curve) :=
    rigidity_quadratic_circle_kernel_trace b (range D.curve) 2 hb hquad p hp
  have hkernel_boundary (p : ℂ) (hp : p ∈ range D.curve) :
      Tendsto (fun q : ℂ => Real.circleAverage
        (fun ζ : ℂ => 2 * ζ * (b q ζ : ℂ) / (ζ - 1)^2) 0 1)
        (𝓝[range D.curve] p)
        (𝓝 ((-2 : ℂ) * Real.circleAverage
          (fun ζ : ℂ => ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) 0 1)) := by
    have hmap : Tendsto (fun q : ℂ => (q, (1 : ℝ))) (𝓝[range D.curve] p)
        (𝓝[(range D.curve) ×ˢ Icc (1 / 2 : ℝ) 1] (p, 1)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : Continuous (fun q : ℂ => (q, (1 : ℝ))) := by fun_prop
        exact hc.continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact ⟨hq, by norm_num⟩
    simpa only [Function.comp_def, Complex.ofReal_one] using (hkernel p hp).comp hmap
  have hcast (p : ℂ) : Real.circleAverage
      (fun ζ : ℂ => ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) 0 1 =
      ((Real.circleAverage (fun ζ : ℂ => b p ζ / ‖ζ - 1‖^2) 0 1 : ℝ) : ℂ) := by
    simp only [Real.circleAverage_def, intervalIntegral.integral_ofReal,
      Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul]
  have hendpoint (p : ℂ) :
      Real.circleAverage (fun ζ : ℂ => 2 * ζ * (b p ζ : ℂ) / (ζ - 1)^2) 0 1 =
        (-2 : ℂ) * ((Real.circleAverage
          (fun ζ : ℂ => b p ζ / ‖ζ - 1‖^2) 0 1 : ℝ) : ℂ) := by
    have heq : Real.circleAverage
        (fun ζ : ℂ => 2 * ζ * (b p ζ : ℂ) / (ζ - 1)^2) 0 1 =
        Real.circleAverage (fun ζ : ℂ => (-2 : ℂ) *
          ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro ζ hζ
      have hζnorm : ‖ζ‖ = 1 := by
        simpa only [abs_one, Metric.mem_sphere, dist_zero_right] using hζ
      by_cases hζ1 : ζ = 1
      · simp [hζ1]
      · have hend := rigidity_unit_circle_kernel_endpoint ζ hζnorm hζ1
        dsimp only
        rw [Complex.ofReal_div, ← div_mul_eq_mul_div, hend]
        ring
    rw [heq, ← hcast p]
    simpa only [smul_eq_mul] using
      (Real.circleAverage_fun_smul (a := (-2 : ℂ))
        (f := fun ζ : ℂ => ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) (c := 0) (R := 1))
  have hacont : ContinuousOn a (range D.curve) := by
    let E : ℂ → ℂ := fun q => Real.circleAverage
      (fun ζ : ℂ => 2 * ζ * (b q ζ : ℂ) / (ζ - 1)^2) 0 1
    have hE : ContinuousOn E (range D.curve) := by
      intro p hp
      have h := hkernel_boundary p hp
      rw [hcast p, ← hendpoint p] at h
      exact h
    have hreal : ContinuousOn (fun q : ℂ => (-1 / T.radius) * (E q).re)
        (range D.curve) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hE)
    apply hreal.congr
    intro p hp
    dsimp only [a, E]
    rw [hendpoint]
    norm_num [Complex.mul_re]
    ring
  have hradial : ∀ p ∈ range D.curve, Tendsto
      (fun q : ℂ × ℝ => pohozaevComplexPartial u
        (q.1 + (q.2 : ℂ) * T.normal q.1))
      (𝓝[(range D.curve) ×ˢ Ioc (0 : ℝ) (T.radius / 2)] (p, 0))
      (𝓝 ((a p : ℂ) * star (T.normal p))) := by
    intro p hp
    have hmap : Tendsto (fun q : ℂ × ℝ => (q.1, 1 - q.2 / T.radius))
        (𝓝[(range D.curve) ×ˢ Ioc (0 : ℝ) (T.radius / 2)] (p, 0))
        (𝓝[(range D.curve) ×ˢ Icc (1 / 2 : ℝ) 1] (p, 1)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : Continuous (fun q : ℂ × ℝ => (q.1, 1 - q.2 / T.radius)) := by
          fun_prop
        apply Tendsto.mono_left _ nhdsWithin_le_nhds
        simpa using (hc.tendsto (p, (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with q hq
        refine ⟨hq.1, ?_, ?_⟩
        · have hd : q.2 / T.radius ≤ 1 / 2 := by
            apply (div_le_iff₀ T.radius_pos).2
            linarith [hq.2.2]
          linarith
        · have hd : 0 ≤ q.2 / T.radius :=
            div_nonneg (le_of_lt hq.2.1) (le_of_lt T.radius_pos)
          linarith
    have hlim := (hkernel p hp).comp hmap
    have hformula : ∀ q ∈ range D.curve, ∀ r : ℝ,
        0 < r → r ≤ T.radius / 2 →
        -((T.radius : ℂ) * T.normal q) *
            pohozaevComplexPartial u (q + (r : ℂ) * T.normal q) =
          Real.circleAverage (fun ζ : ℂ =>
            2 * ζ * (b q ζ : ℂ) / (ζ - ((1 - r / T.radius : ℝ) : ℂ))^2) 0 1 := by
      intro q hq r hr hrl
      have hvcont : ContinuousOn (b q) (Metric.closedBall 0 1) := by
        have hc : Continuous (fun ζ : ℂ =>
            q + (T.radius : ℂ) * T.normal q * (1 - ζ)) := by fun_prop
        exact (hcont.comp hc).continuousOn
      have hratio_pos : 0 < r / T.radius := div_pos hr T.radius_pos
      have hratio_le : r / T.radius ≤ 1 / 2 := by
        apply (div_le_iff₀ T.radius_pos).2
        linarith
      have hξ : ((1 - r / T.radius : ℝ) : ℂ) ∈ Metric.ball 0 1 := by
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith)]
        linarith
      have himage : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
          q + (T.radius : ℂ) * T.normal q * (1 - ζ) ∈ D.exterior := by
        intro ζ hζ
        have hζnorm : ‖ζ‖ < 1 := by
          simpa only [Metric.mem_ball, dist_zero_right] using hζ
        have hn : T.normal q ≠ 0 := by
          intro hn
          have hu := T.normal_unit q hq
          simp [hn] at hu
        have hR : (T.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt T.radius_pos
        have hζne : 1 - ζ ≠ 0 := by
          intro hz
          have hz' : ζ = 1 := by linear_combination -hz
          simp [hz'] at hζnorm
        apply T.outer_disk q hq
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have heq : q + (T.radius : ℂ) * T.normal q * (1 - ζ) -
              (q + (T.radius : ℂ) * T.normal q) =
              -((T.radius : ℂ) * T.normal q * ζ) := by ring
          rw [heq, norm_neg, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos T.radius_pos, T.normal_unit q hq, mul_one]
          nlinarith [T.radius_pos, norm_nonneg ζ]
        · intro heq
          have heq' : (T.radius : ℂ) * T.normal q * (1 - ζ) = 0 := by
            linear_combination heq
          exact (mul_ne_zero (mul_ne_zero hR hn) hζne) heq'
      have hvharm : HarmonicOnNhd (b q) (Metric.ball 0 1) := by
        intro ζ hζ
        let f : ℂ → ℂ := fun w => q + (T.radius : ℂ) * T.normal q * (1 - w)
        have hfa : AnalyticAt ℂ f ζ := by
          dsimp [f]
          exact analyticAt_const.add (analyticAt_const.mul
            (analyticAt_const.sub analyticAt_id))
        have hfext : f ζ ∈ D.exterior := himage ζ hζ
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp D.exterior_isOpen (f ζ) hfext
        obtain ⟨F, hF, hFu⟩ :=
          (hharm.mono hsub).exists_analyticOnNhd_ball_re_eq
        have hevent : ∀ᶠ w in 𝓝 ζ, f w ∈ Metric.ball (f ζ) ε :=
          hfa.continuousAt.tendsto (Metric.ball_mem_nhds _ hε)
        have heq : b q =ᶠ[𝓝 ζ] fun w => (F (f w)).re := by
          filter_upwards [hevent] with w hw
          exact (hFu hw).symm
        exact (harmonicAt_congr_nhds heq).2
          (((hF (f ζ) (Metric.mem_ball_self hε)).comp hfa).harmonicAt_re)
      have hpoisson := rigidity_disk_poisson_complex_partial (b q) hvharm hvcont _ hξ
      let f : ℂ → ℂ := fun w => q + (T.radius : ℂ) * T.normal q * (1 - w)
      let ξ : ℂ := ((1 - r / T.radius : ℝ) : ℂ)
      have hfpoint : f ξ = q + (r : ℂ) * T.normal q := by
        dsimp [f, ξ]
        push_cast
        have hR : (T.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt T.radius_pos
        field_simp
        ring
      have hfderiv : HasDerivAt f (-((T.radius : ℂ) * T.normal q)) ξ := by
        simpa only [f, id, mul_neg, mul_one] using
          ((((hasDerivAt_id ξ).const_sub (1 : ℂ)).const_mul
            ((T.radius : ℂ) * T.normal q)).const_add q)
      have hfext : f ξ ∈ D.exterior := himage ξ hξ
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp D.exterior_isOpen (f ξ) hfext
      obtain ⟨F, hF, hFu⟩ := (hharm.mono hsub).exists_analyticOnNhd_ball_re_eq
      have hFa := hF (f ξ) (Metric.mem_ball_self hε)
      have heqF : u =ᶠ[𝓝 (f ξ)] fun w => (F w).re := by
        filter_upwards [Metric.ball_mem_nhds (f ξ) hε] with w hw
        exact (hFu hw).symm
      have heqB : b q =ᶠ[𝓝 ξ] fun w => (F (f w)).re := by
        filter_upwards [hfderiv.continuousAt.tendsto
          (Metric.ball_mem_nhds (f ξ) hε)] with w hw
        exact (hFu hw).symm
      have hpF := rigidity_complex_partial_of_analytic_real_part u F (f ξ)
        hFa.differentiableAt heqF
      have hpB := rigidity_complex_partial_of_analytic_real_part (b q) (F ∘ f) ξ
        (hFa.differentiableAt.comp ξ hfderiv.differentiableAt) heqB
      have hchain : pohozaevComplexPartial (b q) ξ =
          -((T.radius : ℂ) * T.normal q) * pohozaevComplexPartial u (f ξ) := by
        rw [hpB, hpF]
        rw [deriv_comp ξ hFa.differentiableAt hfderiv.differentiableAt, hfderiv.deriv]
        ring
      rw [← hfpoint, ← hchain]
      exact hpoisson
    have hproj : Tendsto (fun q : ℂ × ℝ => q.1)
        (𝓝[(range D.curve) ×ˢ Ioc (0 : ℝ) (T.radius / 2)] (p, 0))
        (𝓝[range D.curve] p) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact hq.1
    have hnlim := (T.normal_continuous p hp).tendsto.comp hproj
    have hnne : T.normal p ≠ 0 := by
      intro hz
      have hu := T.normal_unit p hp
      simp [hz] at hu
    have hRne : (T.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt T.radius_pos
    have hscalar := (((tendsto_const_nhds : Tendsto
        (fun _ : ℂ × ℝ => (T.radius : ℂ)) _ (𝓝 (T.radius : ℂ))).mul hnlim).inv₀
      (mul_ne_zero hRne hnne)).neg.mul hlim
    have htarget : -(((T.radius : ℂ) * T.normal p)⁻¹) *
        ((-2 : ℂ) * Real.circleAverage
          (fun ζ : ℂ => ((b p ζ / ‖ζ - 1‖^2 : ℝ) : ℂ)) 0 1) =
        (a p : ℂ) * star (T.normal p) := by
      rw [hcast, mul_inv_rev, Complex.inv_eq_conj (T.normal_unit p hp)]
      dsimp [a]
      push_cast
      ring
    rw [← htarget]
    apply hscalar.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hnq : T.normal q.1 ≠ 0 := by
      intro hz
      have hu := T.normal_unit q.1 hq.1
      simp [hz] at hu
    have hf := hformula q.1 hq.1 q.2 hq.2.1 hq.2.2
    have hne := mul_ne_zero hRne hnq
    dsimp only [Function.comp_apply]
    rw [← hf, neg_mul ((T.radius : ℂ) * T.normal q.1), neg_mul_neg, inv_mul_cancel_left₀ hne]
  have hPcont : ContinuousOn P (closure D.exterior) :=
    rigidity_tangent_disk_trace_continuous D T u a hharm hacont hradial
  refine ⟨a, P, hacont, hPcont, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp [P, hz]
  · intro p hp
    have hfront : p ∈ frontier D.interior := by rwa [D.boundary_eq]
    have hnot : p ∉ D.exterior := by
      intro hext
      exact hext (frontier_subset_closure hfront)
    simp [P, hnot]
  · intro p hp
    rfl
  · intro p hp
    have hfront : p ∈ frontier D.interior := by rwa [D.boundary_eq]
    have hnot : p ∉ D.exterior := by
      intro hext
      exact hext (frontier_subset_closure hfront)
    simpa [P, hnot] using hradial p hp

#print axioms rigidity_tangent_disk_gradient_trace

/-- Strict positivity of the signed trace under strict interior positivity,
for `thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_tangent_disk_gradient_positive (D : JordanInterior)
    (T : RigidityTangentGeometry D) (u a : ℂ → ℝ)
    (hpos : ∀ w ∈ D.exterior, 0 < u w)
    (hquad : ∀ p ∈ range D.curve, ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      |u (p + (T.radius : ℂ) * T.normal p * (1 - ζ))| ≤ 2 * ‖ζ - 1‖^2)
    (ha : ∀ p ∈ range D.curve, a p = (2 / T.radius) *
      Real.circleAverage (fun ζ : ℂ =>
        u (p + (T.radius : ℂ) * T.normal p * (1 - ζ)) / ‖ζ - 1‖^2) 0 1)
    (hcont : Continuous u) : ∀ p ∈ range D.curve, 0 < a p := by
  intro p hp
  let z : ℂ → ℂ := fun ζ => p + (T.radius : ℂ) * T.normal p * (1 - ζ)
  let F : ℝ → ℝ := fun t => u (z (circleMap 0 1 t)) / ‖circleMap 0 1 t - 1‖^2
  have hint : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    have hc : Continuous z := by unfold z; fun_prop
    have hnum : Continuous (fun t : ℝ => u (z (circleMap 0 1 t))) :=
      hcont.comp (hc.comp (continuous_circleMap 0 1))
    have hden : Continuous (fun t : ℝ => ‖circleMap 0 1 t - 1‖^2) := by fun_prop
    have hm : Measurable F := hnum.measurable.div hden.measurable
    have htwo : IntervalIntegrable (fun _ => (2 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    apply intervalIntegrable_iff.mpr
    apply Integrable.mono' htwo.def' hm.aestronglyMeasurable
    filter_upwards with t
    change ‖u (z (circleMap 0 1 t)) / ‖circleMap 0 1 t - 1‖^2‖ ≤ 2
    by_cases hz : circleMap 0 1 t = 1
    · simp [hz]
    have hd : 0 < ‖circleMap 0 1 t - 1‖^2 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) 2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hquad p hp _ (circleMap_mem_sphere 0 (by norm_num) t)
  have houter : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ≠ 1 → z ζ ∈ D.exterior := by
    intro ζ hζ hne
    apply T.outer_disk p hp
    · have hd : z ζ - (p + (T.radius : ℂ) * T.normal p) =
          -((T.radius : ℂ) * T.normal p * ζ) := by unfold z; ring
      rw [Metric.mem_closedBall, dist_eq_norm, hd, norm_neg, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos T.radius_pos,
        T.normal_unit p hp, hζ, mul_one, mul_one]
    · have hR : (T.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt T.radius_pos
      have hn : T.normal p ≠ 0 := by
        intro hz
        have hu := T.normal_unit p hp
        simp [hz] at hu
      intro heq
      unfold z at heq
      apply mul_ne_zero (mul_ne_zero hR hn) (sub_ne_zero.mpr hne.symm)
      linear_combination heq
  have hstrict : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi), 0 < F t := by
    intro t ht
    have hne : circleMap 0 1 t ≠ 1 := by
      intro he
      have hd : |t - 0| < 2 * Real.pi := by
        rw [sub_zero, abs_of_pos ht.1]
        exact ht.2
      have heq : circleMap 0 1 t = circleMap 0 1 0 := by simp [he, circleMap_zero]
      exact ht.1.ne' (eq_of_circleMap_eq (by norm_num) hd heq)
    have hnorm : ‖circleMap 0 1 t‖ = 1 := by simp
    exact div_pos (hpos _ (houter _ hnorm hne))
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  rw [ha p hp, Real.circleAverage_def, smul_eq_mul]
  exact mul_pos (div_pos (by norm_num) T.radius_pos)
    (mul_pos (inv_pos.mpr Real.two_pi_pos)
      (intervalIntegral.intervalIntegral_pos_of_pos_on hint hstrict Real.two_pi_pos))

#print axioms rigidity_tangent_disk_gradient_positive

end RigidityBubbles
