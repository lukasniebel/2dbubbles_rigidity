module

public import RigidityBubbles.Geometry.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Geometry of the unit-circle candidate

Auxiliary geometry and the explicit unit-disk `JordanInterior` for the circular
witness. `Geometry.UnitCirclePotential` verifies the stream-function
properties used in `circular_solution_exists`.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace RigidityBubbles

/-- The anticlockwise unit-speed parametrisation of the unit circle. -/
def unitCircleCurve : ℝ → ℂ := circleMap 0 1

/-- The circle has the required period. -/
theorem unitCircleCurve_periodic : ∀ t : ℝ,
    unitCircleCurve (t + 2 * Real.pi) = unitCircleCurve t :=
  periodic_circleMap 0 1

/-- The circle parametrisation is injective on one half-open period. -/
theorem unitCircleCurve_simple : Set.InjOn unitCircleCurve (Set.Ico 0 (2 * Real.pi)) := by
  apply injOn_circleMap_of_abs_sub_le' (by norm_num : (1 : ℝ) ≠ 0)
  simp

/-- Its tangent has unit speed. -/
theorem unitCircleCurve_speed (t : ℝ) : ‖deriv unitCircleCurve t‖ = 1 := by
  simp [unitCircleCurve, deriv_circleMap]

/-- The parametrisation is continuously differentiable. -/
theorem unitCircleCurve_C1 : ContDiff ℝ 1 unitCircleCurve := by
  exact contDiff_circleMap 0 1

/-- Its image is the boundary of the open unit disk. -/
theorem unitCircleCurve_boundary :
    frontier (Metric.ball (0 : ℂ) 1) = Set.range unitCircleCurve := by
  rw [frontier_ball (0 : ℂ) (by norm_num)]
  simp [unitCircleCurve]

/-- The open unit disk is connected. -/
theorem unitCircleInterior_connected : IsConnected (Metric.ball (0 : ℂ) 1) :=
  Metric.isConnected_ball (by norm_num)

/-- The derivative of the unit tangent. -/
theorem unitCircleCurve_tangent_deriv (t : ℝ) :
    HasDerivAt (deriv unitCircleCurve) (-unitCircleCurve t) t := by
  have ht : deriv unitCircleCurve = fun x : ℝ => circleMap 0 1 x * Complex.I := by
    funext x
    simp [unitCircleCurve, deriv_circleMap]
  rw [ht]
  simpa [unitCircleCurve, mul_assoc, Complex.I_mul_I] using
    (hasDerivAt_circleMap 0 1 t).mul_const Complex.I

/-- The tangent is globally one-Lipschitz. -/
theorem unitCircleCurve_tangent_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t,
      ‖deriv unitCircleCurve s - deriv unitCircleCurve t‖ ≤ C * |s - t| := by
  have hlip : LipschitzWith 1 (deriv unitCircleCurve) := by
    apply lipschitzWith_of_nnNorm_deriv_le
    · intro t
      exact (unitCircleCurve_tangent_deriv t).differentiableAt
    · intro t
      rw [(unitCircleCurve_tangent_deriv t).deriv]
      apply NNReal.coe_le_coe.mp
      simp [unitCircleCurve]
  refine ⟨1, by norm_num, ?_⟩
  intro s t
  simpa [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul s t

/-- Rightward rotation of the unit tangent is the outward radial vector. -/
theorem unitCircleCurve_normal (t : ℝ) :
    -(Complex.I * deriv unitCircleCurve t) = unitCircleCurve t := by
  rw [show deriv unitCircleCurve t = unitCircleCurve t * Complex.I by
    simp [unitCircleCurve, deriv_circleMap]]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -unitCircleCurve t * hI

/-- The unit disk, equipped with its anticlockwise arc-length parametrisation. -/
def unitCircleDomain : JordanInterior where
  interior := Metric.ball 0 1
  length := 2 * Real.pi
  curve := unitCircleCurve
  length_pos := by positivity
  curve_C1 := unitCircleCurve_C1
  tangent_lipschitz := unitCircleCurve_tangent_lipschitz
  unit_speed := unitCircleCurve_speed
  periodic := unitCircleCurve_periodic
  simple := unitCircleCurve_simple
  interior_open := Metric.isOpen_ball
  interior_connected := unitCircleInterior_connected
  interior_bounded := by
    refine ⟨1, ?_⟩
    intro z hz
    exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  boundary_eq := unitCircleCurve_boundary
  outward := by
    intro t
    refine ⟨1, by norm_num, ?_⟩
    intro r hr _
    rw [closure_ball (0 : ℂ) (by norm_num)]
    rw [unitCircleCurve_normal]
    have heq : unitCircleCurve t + (r : ℂ) * unitCircleCurve t =
        ((1 + r : ℝ) : ℂ) * unitCircleCurve t := by push_cast; ring
    rw [heq, Metric.mem_closedBall, dist_zero_right, norm_mul]
    simp only [unitCircleCurve, norm_circleMap_zero, abs_one, mul_one, Complex.norm_real]
    have hp : 0 < 1 + r := by linarith
    rw [Real.norm_eq_abs, abs_of_pos hp]
    linarith

/-- The outward normal of the unit circle is its radial vector. -/
theorem unitCircleDomain_normal (t : ℝ) :
    unitCircleDomain.normal t = unitCircleCurve t := unitCircleCurve_normal t

/-- The unit circle has curvature one in the outward-normal sign convention. -/
theorem unitCircleDomain_curvature (t : ℝ) :
    HasDerivAt (deriv unitCircleDomain.curve) (-(1 : ℂ) * unitCircleDomain.normal t) t := by
  change HasDerivAt (deriv unitCircleCurve) (-(1 : ℂ) * unitCircleDomain.normal t) t
  simpa only [unitCircleDomain_normal, neg_one_mul] using unitCircleCurve_tangent_deriv t

end RigidityBubbles
