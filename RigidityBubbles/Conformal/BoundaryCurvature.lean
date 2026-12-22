module

public import RigidityBubbles.Analytic.FourierMultiplier
public import RigidityBubbles.Conformal.BoundarySmoothness
public import RigidityBubbles.Geometry.PressureFormula

/-!
# The curvature of the conformal parametrisation

For a solution of the free-boundary problem the logarithm `L` of
`G (z) = Φ' (1 / z)`, normalised by `L 0 = log c`, has a continuously differentiable
trace on the unit circle (`rigidity_logarithm_data`). The parametrisation
`γ (t) = Φ (e^{it})` therefore has a second derivative, given in terms of
`e^{it} Φ'' (e^{it}) / Φ' (e^{it})`. This module proves the curvature formula
(3.5) `eq:curvature-conformal-global-three`,

`κ (γ t) = (1 - Λ log |Φ' (e^{it})|) / |Φ' (e^{it})|`,

and inserts it into the jump condition.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The normalised logarithm of `G (z) = Φ' (1 / z)` with its Taylor coefficients,
regular up to the unit circle. -/
structure RigidityLogarithm {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) where
  /-- The logarithm. -/
  L : ℂ → ℂ
  /-- Its Taylor coefficients. -/
  l : ℕ → ℂ
  /-- The Taylor series in the open disk. -/
  series : DiskSeries L l
  /-- The logarithm is continuous on the closed disk. -/
  continuousOn : ContinuousOn L (Metric.closedBall (0 : ℂ) 1)
  /-- It is a logarithm of `G` on the closed disk. -/
  exp_eq : EqOn (fun z => Complex.exp (L z)) tr.G (Metric.closedBall (0 : ℂ) 1)
  /-- The normalisation at the origin. -/
  map_zero : L 0 = Real.log F.c
  /-- The derivative is regular up to the circle. -/
  summable : Summable fun n : ℕ => (n : ℝ) * ‖l n‖

/-- The value of the reciprocal derivative at the origin is `c = Φ' (∞)`. -/
theorem RigidityExteriorTrace.G_zero {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F) :
    tr.G 0 = F.c := by
  have h := rigidity_exterior_derivative_series tr 0 (by simp [unitDisk])
  refine h.unique ((hasSum_ite_eq 0 (F.c : ℂ)).congr_fun fun n => ?_)
  by_cases hn : n = 0 <;> simp [hn, exteriorDerivativeCoeff]

/-- On a bounded range the function `v ↦ p v + w / (2 v) - 1` of the boundary speed is
Lipschitz in `log v`. -/
private theorem phase_slope_lipschitz (p w M : ℝ) {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(p * Real.exp x + w / (2 * Real.exp x) - 1) -
        (p * Real.exp y + w / (2 * Real.exp y) - 1)| ≤
      (|p| + |w| / 2) * Real.exp M * |x - y| := by
  have key {a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
      |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
    have := (convex_Iic M).norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
      (fun x _ => Real.differentiableAt_exp) (C := Real.exp M) (fun x hx => by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.2 hx) hb ha
    simpa only [Real.norm_eq_abs] using this
  have h₁ := key (abs_le.1 hx).2 (abs_le.1 hy).2
  have h₂ := key (a := -x) (b := -y) (by linarith [(abs_le.1 hx).1])
    (by linarith [(abs_le.1 hy).1])
  rw [show -x - -y = -(x - y) by ring, abs_neg] at h₂
  have he : (p * Real.exp x + w / (2 * Real.exp x) - 1) -
      (p * Real.exp y + w / (2 * Real.exp y) - 1) =
      p * (Real.exp x - Real.exp y) + w / 2 * (Real.exp (-x) - Real.exp (-y)) := by
    rw [Real.exp_neg, Real.exp_neg]
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_two]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg p)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ |w| / 2)
  linarith

/-- The normalised logarithm exists for every solution, and it is regular up to the
unit circle. -/
theorem rigidity_logarithm_data (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr)
    (hq : ∀ᵐ t ∂(volume : Measure ℝ),
      b.normalDerivative (coord.s t) = (rigidityBoundarySpeed tr t)⁻¹) :
    Nonempty (RigidityLogarithm tr) := by
  obtain ⟨L, hL, hLc, hexp, h0⟩ :=
    rigidity_logarithm_exists tr.G_analytic tr.G_continuous tr.G_nonzero
  obtain ⟨hAC, hκ⟩ := rigidity_phase_curvature b coord hLc hexp
  obtain ⟨hk, hkp⟩ := rigidity_phase_slope_continuous b tr
  have hd := rigidity_phase_hasDerivAt hAC hk
    (rigidity_phase_jump b coord hκ hq (rigidity_arc_ae coord b.jump_ae))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hLc
  have hu (t : ℝ) : |(L (rigidityRadialPoint 1 t)).re| ≤ M :=
    (Complex.abs_re_le_norm _).trans (hM _ (rigidityRadialPoint_one_mem t))
  have hv (t : ℝ) : rigidityBoundarySpeed tr t =
      Real.exp (L (rigidityRadialPoint 1 t)).re := by
    rw [rigidityBoundarySpeed, ← hexp (rigidityRadialPoint_one_mem t), Complex.norm_exp]
  obtain ⟨K, hK⟩ : ∃ K, ∀ t, |rigidityPhaseSlope b tr t| ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)
      ).exists_bound_of_continuousOn hk.continuousOn
    refine ⟨K, fun t => ?_⟩
    obtain ⟨y, hy, hty⟩ := hkp.exists_mem_Ico₀ Real.two_pi_pos t
    rw [hty]
    exact hK y (Ico_subset_Icc_self hy)
  refine ⟨⟨L, _, (diskTaylorCoeff_spec hL).1, hLc, hexp, ?_, ?_⟩⟩
  · rw [h0, tr.G_zero, Complex.ofReal_log F.positive.le]
  · refine rigidity_summable_degree (C := (|b.pressure| + |b.weber| / 2) * Real.exp M)
      (diskTaylorCoeff_spec hL).1 hLc hk hK hd fun s t => ?_
    simp only [rigidityPhaseSlope, hv]
    exact phase_slope_lipschitz _ _ M (hu s) (hu t)

namespace RigidityLogarithm

variable {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
  {tr : RigidityExteriorTrace D F} (ℓ : RigidityLogarithm tr)

/-- `log |Φ' (e^{it})| = Re L (e^{-it})`. -/
theorem log_speed (t : ℝ) :
    Real.log (rigidityBoundarySpeed tr t) = (ℓ.L (rigidityRadialPoint 1 t)).re := by
  rw [rigidityBoundarySpeed, ← ℓ.exp_eq (rigidityRadialPoint_one_mem t), Complex.norm_exp,
    Real.log_exp]

/-- The boundary value of `ζ Φ'' (ζ) / Φ' (ζ)` at `ζ = e^{it}`. -/
def secondDerivativeRatio (t : ℝ) : ℂ :=
  -rigidityEuler ℓ.l (rigidityRadialPoint 1 t)

theorem continuous_secondDerivativeRatio : Continuous ℓ.secondDerivativeRatio :=
  (rigidity_boundary_continuous (rigidityEuler_continuousOn ℓ.summable)).neg

/-- In the exterior disk `ζ Φ'' (ζ) / Φ' (ζ) = -z L' (z)` with `z = 1 / ζ`. -/
theorem second_derivative_exterior {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) :
    ζ * deriv (deriv F.φ) ζ / deriv F.φ ζ = -rigidityEuler ℓ.l ζ⁻¹ := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact absurd hζ (by simp [exteriorDisk])
  have hin {w : ℂ} (hw : w ∈ exteriorDisk) : w⁻¹ ∈ unitDisk := by
    change ‖w⁻¹‖ < 1
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have hcl {w : ℂ} (hw : w ∈ exteriorDisk) : w⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (hin hw).le
  have he : deriv F.φ =ᶠ[𝓝 ζ] fun w => Complex.exp (ℓ.L w⁻¹) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hζ] with w hw
    rw [← tr.G_eq w hw, ← ℓ.exp_eq (hcl hw)]
  have hd : HasDerivAt (fun w => Complex.exp (ℓ.L w⁻¹))
      (Complex.exp (ℓ.L ζ⁻¹) * (deriv ℓ.L ζ⁻¹ * -(ζ ^ 2)⁻¹)) ζ :=
    (((diskSeries_analytic ℓ.series _ (hin hζ)).differentiableAt.hasDerivAt).comp ζ
      (hasDerivAt_inv hζ0)).cexp
  rw [he.deriv_eq, hd.deriv, he.eq_of_nhds, rigidityEuler_eq ℓ.series (hin hζ)]
  have := Complex.exp_ne_zero (ℓ.L ζ⁻¹)
  field_simp

/-- `ζ Φ'' (ζ) / Φ' (ζ)` extends continuously to the unit circle. -/
theorem second_derivative_tendsto (t : ℝ) :
    Tendsto (fun ζ => ζ * deriv (deriv F.φ) ζ / deriv F.φ ζ)
      (𝓝[exteriorDisk] hardyCirclePoint t) (𝓝 (ℓ.secondDerivativeRatio t)) := by
  have hz : (hardyCirclePoint t)⁻¹ = rigidityRadialPoint 1 t := by
    rw [rigidityRadialPoint_one, hardyCirclePoint, hardyCirclePoint, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hne : hardyCirclePoint t ≠ 0 := Complex.exp_ne_zero _
  have hc := (rigidityEuler_continuousOn ℓ.summable _ (rigidityRadialPoint_one_mem t)).neg
  rw [← hz] at hc
  have hi : Tendsto (fun ζ : ℂ => ζ⁻¹) (𝓝[exteriorDisk] hardyCirclePoint t)
      (𝓝[Metric.closedBall 0 1] (hardyCirclePoint t)⁻¹) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_inv₀ hne).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [mem_closedBall_zero_iff, norm_inv]
    exact (inv_lt_one_of_one_lt₀ hζ).le
  have h := hc.tendsto.comp hi
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ using (ℓ.second_derivative_exterior hζ).symm

/-- The second derivative of `γ (t) = Φ (e^{it})`:
`γ'' / γ' = i (1 + e^{it} Φ'' (e^{it}) / Φ' (e^{it}))`. -/
theorem second_derivative_curve (t : ℝ) :
    HasDerivAt (deriv fun y => tr.Φ (hardyCirclePoint y))
      (deriv (fun y => tr.Φ (hardyCirclePoint y)) t *
        (Complex.I * (1 + ℓ.secondDerivativeRatio t))) t := by
  have h₁ : (deriv fun y => tr.Φ (hardyCirclePoint y)) = fun y =>
      Complex.I * (hardyCirclePoint y * Complex.exp (ℓ.L (rigidityRadialPoint 1 y))) := by
    funext y
    rw [(rigidity_angular_trace_deriv tr y).deriv,
      ← ℓ.exp_eq (rigidityRadialPoint_one_mem y)]
  have hc : HasDerivAt hardyCirclePoint (hardyCirclePoint t * Complex.I) t := by
    unfold hardyCirclePoint
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
  have hL := rigidity_boundary_log_hasDerivAt ℓ.series ℓ.continuousOn ℓ.summable t
  rw [h₁]
  refine ((hc.mul hL.cexp).const_mul Complex.I).congr_deriv ?_
  simp only [secondDerivativeRatio]
  ring

/-- `Λ log |Φ' (e^{it})| = -Re (e^{it} Φ'' (e^{it}) / Φ' (e^{it}))`. -/
theorem lambda_log_speed (t : ℝ) :
    fourierLambda (fun s => (Real.log (rigidityBoundarySpeed tr s) : ℂ)) t =
      ((-(ℓ.secondDerivativeRatio t).re : ℝ) : ℂ) := by
  have hmode (n : ℕ) (t : ℝ) : angleMode (-n) t = rigidityRadialPoint 1 t ^ n := by
    rw [rigidityRadialPoint_one, hardyCirclePoint, ← Complex.exp_nat_mul, angleMode]
    congr 1
    push_cast
    ring
  simp only [ℓ.log_speed]
  rw [fourierLambda_re_series ℓ.summable (f := fun s => ℓ.L (rigidityRadialPoint 1 s))
    (g := fun s => rigidityEuler ℓ.l (rigidityRadialPoint 1 s))
    (fun s => by
      simp only [hmode]
      exact rigidity_series_closed ℓ.series ℓ.continuousOn ℓ.summable
        (norm_rigidityRadialPoint_one s).le)
    (fun s => by
      simp only [hmode]
      exact rigidityEuler_hasSum ℓ.summable (norm_rigidityRadialPoint_one s).le)]
  simp [secondDerivativeRatio]

end RigidityLogarithm

/-- `Λ log |Φ' (e^{it})|`, a real number. -/
def rigidityLambdaLogSpeed {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) (t : ℝ) : ℝ :=
  (fourierLambda (fun s => (Real.log (rigidityBoundarySpeed tr s) : ℂ)) t).re

theorem RigidityLogarithm.lambdaLogSpeed_eq {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} {tr : RigidityExteriorTrace D F}
    (ℓ : RigidityLogarithm tr) (t : ℝ) :
    rigidityLambdaLogSpeed tr t = (rigidityEuler ℓ.l (rigidityRadialPoint 1 t)).re := by
  rw [rigidityLambdaLogSpeed, ℓ.lambda_log_speed, Complex.ofReal_re,
    RigidityLogarithm.secondDerivativeRatio, Complex.neg_re, neg_neg]

theorem RigidityLogarithm.continuous_lambdaLogSpeed {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} {tr : RigidityExteriorTrace D F}
    (ℓ : RigidityLogarithm tr) : Continuous (rigidityLambdaLogSpeed tr) := by
  rw [show rigidityLambdaLogSpeed tr = _ from funext ℓ.lambdaLogSpeed_eq]
  exact Complex.continuous_re.comp
    (rigidity_boundary_continuous (rigidityEuler_continuousOn ℓ.summable))

/-- The signed curvature in the parametrisation `γ (t) = Φ (e^{it})`:
`κ = Im (γ'' / γ') / |γ'|`. -/
theorem rigidity_curvature_parametrisation (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr) (ℓ : RigidityLogarithm tr) :
    ∀ᵐ t ∂(volume : Measure ℝ), b.curvature (coord.s t) =
      (deriv (deriv fun y => tr.Φ (hardyCirclePoint y)) t /
        deriv (fun y => tr.Φ (hardyCirclePoint y)) t).im / rigidityBoundarySpeed tr t := by
  filter_upwards [(rigidity_phase_curvature b coord ℓ.continuousOn ℓ.exp_eq).2] with t ht
  have hv := ((rigidity_speed_regular tr).2 t).ne'
  have hne : deriv (fun y => tr.Φ (hardyCirclePoint y)) t ≠ 0 := by
    rw [(rigidity_angular_trace_deriv tr t).deriv]
    exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (tr.G_nonzero _ (rigidityRadialPoint_one_mem t)))
  have him : HasDerivAt (rigidityBoundaryPhase ℓ.L)
      (-Complex.I * rigidityEuler ℓ.l (rigidityRadialPoint 1 t)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (rigidity_boundary_log_hasDerivAt ℓ.series ℓ.continuousOn ℓ.summable t)
  have h := ht.unique him
  rw [(ℓ.second_derivative_curve t).deriv, mul_div_cancel_left₀ _ hne, eq_div_iff hv]
  simp [RigidityLogarithm.secondDerivativeRatio] at h ⊢
  linarith

/-- The curvature of the conformal parametrisation, (3.5)
`eq:curvature-conformal-global-three`. -/
theorem rigidity_curvature_formula (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr) (ℓ : RigidityLogarithm tr) :
    ∀ᵐ t ∂(volume : Measure ℝ), b.curvature (coord.s t) =
      (1 - rigidityLambdaLogSpeed tr t) / rigidityBoundarySpeed tr t := by
  filter_upwards [rigidity_curvature_parametrisation b coord ℓ] with t ht
  have hne : deriv (fun y => tr.Φ (hardyCirclePoint y)) t ≠ 0 := by
    rw [(rigidity_angular_trace_deriv tr t).deriv]
    exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (tr.G_nonzero _ (rigidityRadialPoint_one_mem t)))
  rw [ht, (ℓ.second_derivative_curve t).deriv, mul_div_cancel_left₀ _ hne,
    ℓ.lambdaLogSpeed_eq]
  simp [RigidityLogarithm.secondDerivativeRatio, sub_eq_add_neg]

/-- The jump condition in the exterior conformal coordinate, with the pressure
constant from Proposition 2.1. -/
theorem rigidity_jump_conformal (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr) (ℓ : RigidityLogarithm tr)
    (hq : ∀ᵐ t ∂(volume : Measure ℝ),
      b.normalDerivative (coord.s t) = (rigidityBoundarySpeed tr t)⁻¹) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (1 - rigidityLambdaLogSpeed tr t) / rigidityBoundarySpeed tr t -
        b.weber / 2 * (rigidityBoundarySpeed tr t)⁻¹ ^ 2 =
      b.domain.length / (2 * Real.pi) - b.weber / 2 := by
  filter_upwards [rigidity_curvature_formula b coord ℓ, hq, rigidity_arc_ae coord b.jump_ae]
    with t hκ hn hj
  rw [← hκ, ← hn, hj, b.pressure_formula]

end RigidityBubbles
