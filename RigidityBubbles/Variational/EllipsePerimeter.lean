module

public import RigidityBubbles.Variational.EllipseCapacity
public import RigidityBubbles.Conformal.HardyPerimeter
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Perimeter of the area-preserving ellipses

The integral formula `eq:P-integral` for the perimeter of the ellipse `E_t` in
Proposition 5.7 (`prop:localvar`). The boundary is parametrised by
`θ ↦ (exp t * cos θ, exp (-t) * sin θ)`, the trace of the exterior conformal map on the
unit circle, and the De Giorgi perimeter is the integral of its speed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace RigidityBubbles

/-- On the unit circle the exterior map of the ellipse is the coordinate scaling. -/
private theorem ellipseExteriorMap_circle (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (ellipseExteriorMap t).φ z = ellipseLinearEquiv t z := by
  change (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * z⁻¹ =
    (⟨Real.exp t * z.re, Real.exp (-t) * z.im⟩ : ℂ)
  rw [Complex.inv_eq_conj hz]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, ← Real.cosh_add_sinh]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_im, ← Real.cosh_sub_sinh]
    ring

/-- The exterior map carries the unit circle bijectively onto the boundary of the ellipse. -/
private theorem ellipse_boundary_bijOn (t : ℝ) :
    Set.BijOn (ellipseExteriorMap t).φ (Metric.sphere (0 : ℂ) 1) (frontier (ellipse t)) := by
  let L : ℂ ≃L[ℝ] ℂ := (ellipseLinearEquiv t).toContinuousLinearEquiv
  have hfront : frontier (ellipse t) = L '' Metric.sphere (0 : ℂ) 1 := by
    rw [ellipse_eq_image_unitClosedDisk]
    change frontier (L.toHomeomorph '' unitClosedDisk) = _
    rw [← L.toHomeomorph.image_frontier, unitClosedDisk, frontier_closedBall _ one_ne_zero]
    rfl
  rw [hfront]
  refine (L.injective.injOn.bijOn_image).congr fun z hz => ?_
  exact (ellipseExteriorMap_circle t (by simpa using hz)).symm

/-- The velocity of the boundary parametrisation of the ellipse. -/
private def ellipseVelocity (t θ : ℝ) : ℂ :=
  Complex.I * ((Real.cosh t : ℂ) * hardyCirclePoint θ -
    (Real.sinh t : ℂ) * (hardyCirclePoint θ)⁻¹)

/-- The angular derivative of the exterior map of the ellipse on a larger circle. -/
private theorem ellipse_circle_deriv (t : ℝ) {r : ℝ} (hr : 1 < r) (θ : ℝ) :
    deriv (hardyExteriorCircle (ellipseExteriorMap t).φ r) θ =
      Complex.I * ((Real.cosh t : ℂ) * (r * hardyCirclePoint θ) -
        (Real.sinh t : ℂ) * (r * hardyCirclePoint θ)⁻¹) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hp : hardyCirclePoint θ ≠ 0 := Complex.exp_ne_zero _
  have hz : (r : ℂ) * hardyCirclePoint θ ≠ 0 := mul_ne_zero hr0 hp
  rw [(hardyExteriorCircle_hasDerivAt (ellipseExteriorMap t) hr θ).deriv]
  have hd : HasDerivAt (ellipseExteriorMap t).φ
      ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * (((r : ℂ) * hardyCirclePoint θ) ^ 2)⁻¹)
      ((r : ℂ) * hardyCirclePoint θ) := by
    have h := ((hasDerivAt_id ((r : ℂ) * hardyCirclePoint θ)).const_mul (Real.cosh t : ℂ)).add
      ((hasDerivAt_inv hz).const_mul (Real.sinh t : ℂ))
    refine h.congr_deriv ?_
    ring
  rw [hd.deriv]
  field_simp

/-- The circle point has unit modulus. -/
private theorem norm_hardyCirclePoint (θ : ℝ) : ‖hardyCirclePoint θ‖ = 1 := by
  simp [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I]

/-- The velocities on the approximating circles converge uniformly to the boundary velocity. -/
private theorem ellipse_velocity_limit (t : ℝ) :
    Tendsto (fun n =>
      ∫ θ, ‖deriv (hardyExteriorCircle (ellipseExteriorMap t).φ (exteriorLevelRadius n)) θ -
        ellipseVelocity t θ‖ ∂hardyAngleMeasure) atTop (𝓝 0) := by
  let ε : ℝ → ℝ := fun r => |Real.cosh t| * |r - 1| + |Real.sinh t| * |r⁻¹ - 1|
  have hε : Tendsto (fun n => ε (exteriorLevelRadius n) * (2 * Real.pi)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun r => ε r * (2 * Real.pi)) 1 := by
      unfold ε
      fun_prop (disch := norm_num)
    have h := hc.tendsto.comp exteriorLevelRadius_decreases.2
    simpa [ε, Function.comp_def] using h
  refine squeeze_zero_norm (fun n => ?_) hε
  have hr := exteriorLevelRadius_one_lt n
  have hr0 : ((exteriorLevelRadius n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hbound (θ : ℝ) :
      ‖‖deriv (hardyExteriorCircle (ellipseExteriorMap t).φ (exteriorLevelRadius n)) θ -
        ellipseVelocity t θ‖‖ ≤ ε (exteriorLevelRadius n) := by
    rw [norm_norm, ellipse_circle_deriv t hr θ]
    have heq : Complex.I * ((Real.cosh t : ℂ) * (exteriorLevelRadius n * hardyCirclePoint θ) -
          (Real.sinh t : ℂ) * (exteriorLevelRadius n * hardyCirclePoint θ)⁻¹) -
        ellipseVelocity t θ =
      Complex.I * ((Real.cosh t : ℂ) * (((exteriorLevelRadius n - 1 : ℝ) : ℂ) *
          hardyCirclePoint θ) -
        (Real.sinh t : ℂ) * ((((exteriorLevelRadius n)⁻¹ - 1 : ℝ) : ℂ) *
          (hardyCirclePoint θ)⁻¹)) := by
      unfold ellipseVelocity
      push_cast
      rw [mul_inv]
      ring
    rw [heq, norm_mul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_inv, norm_hardyCirclePoint, Complex.norm_real, Real.norm_eq_abs,
      inv_one, mul_one, ε]
  have : IsFiniteMeasure hardyAngleMeasure := by unfold hardyAngleMeasure; infer_instance
  have h := norm_integral_le_of_norm_le_const (μ := hardyAngleMeasure)
    (Eventually.of_forall hbound)
  refine h.trans (le_of_eq ?_)
  simp [hardyAngleMeasure, Measure.real, Real.pi_pos.le]

/-- The squared boundary speed of the ellipse. -/
private theorem norm_ellipseVelocity (t θ : ℝ) :
    ‖ellipseVelocity t θ‖ =
      Real.sqrt (Real.exp (2 * t) * Real.sin θ ^ 2 + Real.exp (-2 * t) * Real.cos θ ^ 2) := by
  have hp : hardyCirclePoint θ = (⟨Real.cos θ, Real.sin θ⟩ : ℂ) := by
    apply Complex.ext
    · simp [hardyCirclePoint, Complex.exp_ofReal_mul_I_re]
    · simp [hardyCirclePoint, Complex.exp_ofReal_mul_I_im]
  have hv : (Real.cosh t : ℂ) * hardyCirclePoint θ - (Real.sinh t : ℂ) * (hardyCirclePoint θ)⁻¹ =
      (⟨Real.exp (-t) * Real.cos θ, Real.exp t * Real.sin θ⟩ : ℂ) := by
    rw [Complex.inv_eq_conj (norm_hardyCirclePoint θ), hp]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, ← Real.cosh_sub_sinh]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_im, ← Real.cosh_add_sinh]
      ring
  have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
  have h2' : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  unfold ellipseVelocity
  rw [norm_mul, Complex.norm_I, one_mul, hv, Complex.norm_def, Complex.normSq_apply, h2, h2']
  congr 1
  ring

/-- The perimeter integral `eq:P-integral` of the ellipse `E_t`. -/
theorem deGiorgiPerimeter_ellipse (t : ℝ) :
    deGiorgiPerimeter (ellipse t) = ENNReal.ofReal
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.sqrt (Real.exp (2 * t) * Real.sin θ ^ 2 +
          Real.exp (-2 * t) * Real.cos θ ^ 2)) := by
  let F := ellipseExteriorMap t
  have hcont : ContinuousOn F.φ {z : ℂ | 1 ≤ ‖z‖} := by
    change ContinuousOn (fun z : ℂ => (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * z⁻¹) _
    have hne : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖}, z ≠ 0 := fun z hz =>
      norm_pos_iff.mp (zero_lt_one.trans_le hz)
    exact (continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (continuousOn_id.inv₀ hne))
  have hvc : Continuous (ellipseVelocity t) := by
    unfold ellipseVelocity hardyCirclePoint
    simp only [← Complex.exp_neg]
    fun_prop
  have hv : Integrable (ellipseVelocity t) hardyAngleMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hvc.intervalIntegrable _ _)
  rw [exterior_perimeter_eq_boundary_speed (ellipse_admissible t).1 F hcont (fun _ _ => rfl)
    (ellipse_boundary_bijOn t) hv (ellipse_velocity_limit t),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [norm_ellipseVelocity, hardyAngleMeasure]

end RigidityBubbles
