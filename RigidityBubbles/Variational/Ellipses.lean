module

public import RigidityBubbles.Variational.EllipseGeometry
public import RigidityBubbles.Variational.EllipseCapacity
public import RigidityBubbles.Variational.Minimality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Ellipses above the variational threshold

Proposition 5.7 (`prop:localvar`). The statement `ellipse_lowers_energy`
compares the deformed ellipses with the unit disk for Weber number above
three. The paper expands the perimeter and logarithmic capacity at zero.
Here a harmonic majorant for the reciprocal derivative norm bounds the
Hardy mean. The inequality `1 - 1 / c ≤ log c` then gives a sufficient
condition for energy decrease whose left side tends to three.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- A harmonic majorant for the norm of the reciprocal derivative. -/
private theorem ellipse_norm_le {k : ℝ} (hk : |k| < 1) {w : ℂ} (hw : ‖w‖ ≤ |k|) :
    ‖1 - w‖ ≤ 1 - w.re + (k ^ 2 - (w ^ 2).re) / (4 * (1 - |k|)) := by
  have h₁ : 1 - w.re ≤ ‖1 - w‖ := by
    simpa only [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (1 - w)
  have h₂ : w.re ≤ |k| := (Complex.re_le_norm w).trans hw
  have hprod := mul_nonneg (sub_nonneg.mpr h₁)
    (show 0 ≤ ‖1 - w‖ + (1 - w.re) - 2 * (1 - |k|) by linarith only [h₁, h₂])
  have hnorm : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hw2 := (sq_le_sq₀ (norm_nonneg w) (abs_nonneg k)).mpr hw
  rw [sq_abs, Complex.sq_norm, Complex.normSq_apply] at hw2
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 4 * (1 - |k|)),
    pow_two w, Complex.mul_re]
  linarith only [hnorm, hw2, hprod]

/-- For continuous data the radial first mean is the ordinary circle average. -/
private theorem ellipse_radial_mean {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) :
    radialMean 1 f r = ENNReal.ofReal (Real.circleAverage (fun z => ‖f z‖) 0 r) := by
  let u : ℝ → ℝ := fun t => ‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖
  have hu : Continuous u := by unfold u; fun_prop
  have hui : IntegrableOn u (Set.Ioc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hu.intervalIntegrable _ _)
  have hu0 : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] u :=
    Filter.Eventually.of_forall (fun t => norm_nonneg _)
  have hnorm : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  simp only [radialMean, pow_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hui hu0, ← ENNReal.ofReal_mul hnorm]
  congr 1
  simp [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    circleMap, u, one_div, smul_eq_mul]

/-- The mean-value property removes the nonconstant terms of the majorant. -/
private theorem ellipse_hardy_bound {k : ℝ} (hk : |k| < 1) :
    (hardyH1 (fun z => 1 - (k : ℂ) * z ^ 2)).toReal ≤
      1 + k ^ 2 / (4 * (1 - |k|)) := by
  let w : ℂ → ℂ := fun z => (k : ℂ) * z ^ 2
  let d : ℝ := 4 * (1 - |k|)
  have hd : 0 < d := by unfold d; linarith
  let f : ℂ → ℂ := fun z => 1 - w z + (↑(k ^ 2 : ℝ) - w z ^ 2) * (↑(d⁻¹) : ℂ)
  have hf : Differentiable ℂ f := by unfold f w; fun_prop
  have hre (z : ℂ) : (f z).re = 1 - (w z).re + (k ^ 2 - (w z ^ 2).re) / d := by
    simp only [f, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  have hle : hardyH1 (fun z => 1 - w z) ≤ ENNReal.ofReal (1 + k ^ 2 / d) := by
    unfold hardyH1 hardyPower
    refine iSup_le fun r => ?_
    have hr := r.2.1
    have hg : Continuous (fun z => 1 - w z) := by unfold w; fun_prop
    rw [ellipse_radial_mean hg]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.circleAverage (Complex.reCLM ∘ f) 0 r.1 := by
        apply Real.circleAverage_mono (hg.norm.continuousOn.circleIntegrable hr.le)
          ((Complex.reCLM.continuous.comp hf.continuous).continuousOn.circleIntegrable hr.le)
        intro z hz
        rw [Function.comp_apply, Complex.reCLM_apply, hre]
        apply ellipse_norm_le hk
        have hz1 : ‖z‖ < 1 := by
          rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] at hz
          exact hz.trans_lt r.2.2
        rw [show w z = (k : ℂ) * z ^ 2 from rfl, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1.le)
      _ = 1 + k ^ 2 / d := by
        rw [Complex.reCLM.circleAverage_comp_comm
          (hf.continuous.continuousOn.circleIntegrable hr.le),
          hf.diffContOnCl.circleAverage, Complex.reCLM_apply, hre]
        simp [w]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

/-- The ratio of the two Laurent coefficients has modulus strictly below one. -/
private theorem ellipse_ratio_lt_one (t : ℝ) : |Real.sinh t / Real.cosh t| < 1 := by
  rw [abs_div, abs_of_pos (Real.cosh_pos t), div_lt_one (Real.cosh_pos t)]
  refine abs_lt.mpr ⟨?_, Real.sinh_lt_cosh t⟩
  linarith only [Real.cosh_add_sinh t, Real.exp_pos t]

/-- The ellipse perimeter is controlled by the first Hardy mean of a quadratic. -/
private theorem ellipse_perimeter_bound (t : ℝ) :
    deGiorgiPerimeter (ellipse t) < ⊤ ∧
    (deGiorgiPerimeter (ellipse t)).toReal / (2 * Real.pi * Real.cosh t) ≤
      1 + (Real.sinh t / Real.cosh t) ^ 2 /
        (4 * (1 - |Real.sinh t / Real.cosh t|)) := by
  have hE := (ellipse_admissible t).toJordanAreaAdmissible
  have harea : (volume (ellipse t)).toReal = Real.pi := by
    rw [hE.2.2, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hzero : (0 : ℂ) ∈ interior (ellipse t) := by
    let q : ℂ → ℝ := fun z => Real.exp (-2 * t) * z.re ^ 2 + Real.exp (2 * t) * z.im ^ 2
    have hq : IsOpen {z | q z < 1} := isOpen_lt (by unfold q; fun_prop) continuous_const
    have hsub : {z | q z < 1} ⊆ ellipse t := by
      intro z hz
      change q z ≤ 1
      exact le_of_lt hz
    apply interior_mono hsub
    rw [hq.interior_eq]
    simp [q]
  obtain ⟨_, _, _, _, _, _, _, hfin, _, _, _, hP⟩ :=
    perimeter_hardy _ hE.toFilledRectifiableJordanSet harea hzero (ellipseExteriorMap t)
  have hq : exteriorCoefficientFunction (ellipseExteriorMap t) =
      fun z => ((Real.sinh t / Real.cosh t : ℝ) : ℂ) * z ^ 2 := by
    funext z
    unfold exteriorCoefficientFunction
    rw [tsum_eq_single 0]
    · simp [ellipseExteriorMap, Complex.ofReal_div]
    · intro n hn
      simp [ellipseExteriorMap, hn]
  rw [hq] at hP
  exact ⟨hfin, hP.trans_le (ellipse_hardy_bound (ellipse_ratio_lt_one t))⟩

/-- A sufficient strict inequality for the energy gap after dividing by pi. -/
private theorem ellipse_scalar_gap {We c k : ℝ} (hWe : 3 < We) (hc : 1 < c)
    (hk : |k| < 1) (hk2 : k ^ 2 = (c ^ 2 - 1) / c ^ 2)
    (h : 2 * c + (c + 1) / (2 * (1 - |k|)) < We) :
    2 * c * (1 + k ^ 2 / (4 * (1 - |k|))) - 2 < We * Real.log c := by
  have hc0 : 0 < c := by linarith
  have hd : 0 < 1 - |k| := by linarith
  have hlog : (c - 1) / c ≤ Real.log c := by
    have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr hc0)
    rw [Real.log_inv] at hbound
    rw [sub_div, div_self hc0.ne', one_div]
    linarith
  calc
    _ = (2 * c + (c + 1) / (2 * (1 - |k|))) * ((c - 1) / c) := by
      rw [hk2]
      field_simp
      ring
    _ < We * ((c - 1) / c) := mul_lt_mul_of_pos_right h (div_pos (by linarith) hc0)
    _ ≤ We * Real.log c := mul_le_mul_of_nonneg_left hlog (by linarith)

/-- For Weber number above three, sufficiently small nonzero deformations
lower the energy of the disk (Proposition 5.7, `prop:localvar`). -/
theorem ellipse_lowers_energy (We : ℝ) (h : 3 < We) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| < δ →
      bubbleFunctional We (ellipse t) < bubbleFunctional We unitClosedDisk := by
  let B : ℝ → ℝ := fun t => 2 * Real.cosh t +
    (Real.cosh t + 1) / (2 * (1 - |Real.sinh t / Real.cosh t|))
  have hB : ContinuousAt B 0 := by
    unfold B
    fun_prop (disch := norm_num)
  have h0 : B 0 < We := by
    norm_num [B]
    linarith
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (hB.tendsto.eventually_lt_const h0)
  refine ⟨δ, hδ, ?_⟩
  intro t ht htδ
  have hbt : B t < We := hsmall (by simpa [Metric.mem_ball, Real.dist_eq] using htδ)
  have hc : 1 < Real.cosh t := by
    simpa using (Real.cosh_lt_cosh.mpr (show |(0 : ℝ)| < |t| by simpa using ht))
  have hk := ellipse_ratio_lt_one t
  have hgap := ellipse_scalar_gap h hc hk (by rw [div_pow, Real.sinh_sq]) hbt
  obtain ⟨hfin, hP⟩ := ellipse_perimeter_bound t
  have hpos : 0 < logCapacity (ellipse t) := by
    rw [logCapacity_ellipse]
    exact ENNReal.ofReal_pos.mpr (Real.cosh_pos t)
  have hcap : logCapacity (ellipse t) < ⊤ := by
    rw [logCapacity_ellipse]
    exact ENNReal.ofReal_lt_top
  rw [bubbleFunctional_eq_real_of_finite _ We hpos hcap hfin, bubbleFunctional_unitClosedDisk,
    EReal.coe_lt_coe_iff, logCapacity_ellipse, ENNReal.toReal_ofReal (Real.cosh_pos t).le]
  have hp := (div_le_iff₀ (mul_pos Real.two_pi_pos (Real.cosh_pos t))).mp hP
  linarith only [hp, mul_lt_mul_of_pos_left hgap Real.pi_pos]

#print axioms ellipse_lowers_energy

end RigidityBubbles
