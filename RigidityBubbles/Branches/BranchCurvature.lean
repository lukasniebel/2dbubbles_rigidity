module

public import RigidityBubbles.Branches.BranchArclength
public import RigidityBubbles.Branches.BranchNormal
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Tangent and signed curvature of the conformal boundary

We use the complex logarithmic derivative of the radial vector. Its
angular velocity is the real part of `1 + z f'' / f'` divided by speed.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- Complex logarithmic derivative of the radial vector, in arc length and divided by `i`. -/
def cwTurn (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 + z * deriv (deriv f) z / deriv f z) / ↑‖deriv f z‖

/-- Signed curvature as a function of the circle point. -/
def cwCurvature (f : ℂ → ℂ) (z : ℂ) : ℝ := (cwTurn f z).re

variable {f : ℂ → ℂ}

/-- The circle lift rotates with reciprocal speed. -/
theorem CWRegular.point_deriv (hf : CWRegular f) (s : ℝ) :
    HasDerivAt (cwPoint f) (Complex.I * cwPoint f s / ↑‖deriv f (cwPoint f s)‖) s := by
  apply ((hasDerivAt_circleMap 0 1 (cwAngle f s)).scomp s (hf.angle_deriv s)).congr_deriv
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv]
  unfold cwPoint unitCircleCurve
  ring

/-- The tangent is the positive quarter turn of the transported radial direction. -/
theorem CWRegular.curve_deriv (hf : CWRegular f) (s : ℝ) :
    HasDerivAt (cwCurve f) (Complex.I * cwNormal f (cwPoint f s)) s := by
  have ha := hf.analytic _ (cwPoint_norm f s).ge
  apply (ha.differentiableAt.hasDerivAt.comp s (hf.point_deriv s)).congr_deriv
  unfold cwNormal
  ring

/-- The transported normal is a unit complex number. -/
theorem CWRegular.normal_unit (hf : CWRegular f) (s : ℝ) :
    ‖cwNormal f (cwPoint f s)‖ = 1 := by
  have hne := hf.regular _ (cwPoint_norm f s).ge
  rw [cwNormal, norm_div, norm_mul, cwPoint_norm, one_mul, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.mpr hne)]

/-- The chosen parametrisation has unit speed. -/
theorem CWRegular.unit_speed (hf : CWRegular f) (s : ℝ) :
    ‖deriv (cwCurve f) s‖ = 1 := by
  rw [(hf.curve_deriv s).deriv, norm_mul, Complex.norm_I, hf.normal_unit, one_mul]

/-- Rotating the unit tangent to the right recovers the radial normal. -/
theorem CWRegular.normal_eq (hf : CWRegular f) (s : ℝ) :
    -(Complex.I * deriv (cwCurve f) s) = cwNormal f (cwPoint f s) := by
  rw [(hf.curve_deriv s).deriv, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

/-- Product rule for the unnormalised radial vector along the arc-length path. -/
theorem CWRegular.radial_deriv (hf : CWRegular f) (s : ℝ) :
    HasDerivAt (fun t => cwPoint f t * deriv f (cwPoint f t))
      ((cwPoint f s * deriv f (cwPoint f s)) * Complex.I * cwTurn f (cwPoint f s)) s := by
  have ha := hf.analytic _ (cwPoint_norm f s).ge
  have hn := hf.regular _ (cwPoint_norm f s).ge
  have h := hf.point_deriv s
  apply (h.mul (ha.deriv.differentiableAt.hasDerivAt.comp s h)).congr_deriv
  simp only [Function.comp_apply, cwTurn]
  field_simp

/-- Differentiating a unit direction removes the real dilation of the original vector. -/
theorem cw_unit_direction_deriv {u : ℝ → ℂ} {s : ℝ} {d : ℂ} (hu : u s ≠ 0)
    (hd : HasDerivAt u (u s * Complex.I * d) s) :
    HasDerivAt (fun t => u t / ↑‖u t‖) (u s / ↑‖u s‖ * Complex.I * ↑d.re) s := by
  have hn : ‖u s‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hinner : inner ℝ (u s) (u s * Complex.I * d) = ‖u s‖ ^ 2 * (-d.im) := by
    rw [Complex.inner, show u s * Complex.I * d * (starRingEnd ℂ) (u s) =
      u s * (starRingEnd ℂ) (u s) * (Complex.I * d) by ring, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.I_mul_re]
  have hnorm : HasDerivAt (fun t => ‖u t‖) (‖u s‖ * (-d.im)) s := by
    have h := hd.norm_sq.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _), hinner] at h
    apply h.congr_deriv
    field_simp
  have hc : (↑‖u s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  apply (hd.div hnorm.ofReal_comp hc).congr_deriv
  rw [Complex.ofReal_mul, Complex.ofReal_neg]
  have hI : Complex.I * d + ↑d.im = Complex.I * ↑d.re := by
    linear_combination -Complex.I * Complex.re_add_im d + ↑d.im * Complex.I_sq
  field_simp
  linear_combination hI

/-- The derivative of the tangent is minus signed curvature times the normal. -/
theorem CWRegular.tangent_deriv (hf : CWRegular f) (s : ℝ) :
    HasDerivAt (deriv (cwCurve f))
      (-(cwCurvature f (cwPoint f s) : ℂ) * cwNormal f (cwPoint f s)) s := by
  have hn := hf.regular _ (cwPoint_norm f s).ge
  have hz : cwPoint f s ≠ 0 := norm_ne_zero_iff.mp (by rw [cwPoint_norm]; norm_num)
  have h := cw_unit_direction_deriv (u := fun t => cwPoint f t * deriv f (cwPoint f t))
    (mul_ne_zero hz hn) (hf.radial_deriv s)
  simp only [norm_mul, cwPoint_norm, one_mul] at h
  have he : deriv (cwCurve f) = fun t => Complex.I * cwNormal f (cwPoint f t) :=
    funext fun t => (hf.curve_deriv t).deriv
  rw [he]
  apply (h.const_mul Complex.I).congr_deriv
  unfold cwCurvature cwNormal
  linear_combination cwPoint f s * deriv f (cwPoint f s) / ↑‖deriv f (cwPoint f s)‖ *
    ↑(cwTurn f (cwPoint f s)).re * Complex.I_sq

/-- The boundary tangent is continuous, hence the curve is `C¹`. -/
theorem CWRegular.curve_C1 (hf : CWRegular f) : ContDiff ℝ 1 (cwCurve f) := by
  exact contDiff_one_iff_deriv.mpr ⟨fun s => (hf.curve_deriv s).differentiableAt,
    continuous_iff_continuousAt.mpr fun s => (hf.tangent_deriv s).continuousAt⟩

/-- The curvature is bounded by compactness of the unit circle. -/
theorem CWRegular.curvature_bounded (hf : CWRegular f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ = 1 → |cwCurvature f z| ≤ C := by
  have hc : ContinuousOn (cwCurvature f) (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    have hm : 1 ≤ ‖z‖ := (show ‖z‖ = 1 by simpa using hz).ge
    have hd := (hf.analytic z hm).deriv
    have hn := hf.regular z hm
    have ht : ContinuousAt (cwTurn f) z := by
      have h := (continuousAt_id.mul hd.deriv.continuousAt).div hd.continuousAt hn
      exact (continuousAt_const.add h).div
        (Complex.continuous_ofReal.continuousAt.comp hd.continuousAt.norm)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
    exact (Complex.continuous_re.continuousAt.comp ht).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine ⟨max 0 C, le_max_left _ _, fun z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC z (by simpa using hz)).trans (le_max_right _ _)

/-- Bounded curvature gives the global Lipschitz condition on the tangent. -/
theorem CWRegular.tangent_lipschitz (hf : CWRegular f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t,
      ‖deriv (cwCurve f) s - deriv (cwCurve f) t‖ ≤ C * |s - t| := by
  obtain ⟨C, hC, hb⟩ := hf.curvature_bounded
  have hl : LipschitzWith ⟨C, hC⟩ (deriv (cwCurve f)) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun s => (hf.tangent_deriv s).differentiableAt)
    intro s
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm, (hf.tangent_deriv s).deriv, norm_mul, hf.normal_unit, mul_one,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact hb _ (cwPoint_norm f s)
  refine ⟨C, hC, fun s t => ?_⟩
  have h := hl.dist_le_mul s t
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
  exact h

end RigidityBubbles
