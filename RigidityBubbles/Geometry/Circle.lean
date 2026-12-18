module

public import RigidityBubbles.Geometry.Basic
public import RigidityBubbles.Geometry.UnitCirclePotential
public import RigidityBubbles.Main
public import RigidityBubbles.Variational.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Circular witnesses

The introduction gives the unit circle as a solution for every nonnegative
Weber number, with stream function `log ‖z‖`, curvature and outward normal
derivative equal to one, and pressure constant `1 - We/2`. The first statement
constructs a witness in the `BubbleSolution` trace model, using the
arc-length parametrisation and potential in the companion modules. The second
statement separately records admissibility of the closed unit disk for the
variational problem. No additional regularity is assumed.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- For every nonnegative Weber number the unit circular bubble exists. -/
theorem circular_solution_exists (We : ℝ) (h : 0 ≤ We) :
    ∃ b : BubbleSolution, b.weber = We ∧
      b.domain.interior = Metric.ball (0 : ℂ) 1 ∧ b.pressure = 1 - We / 2 := by
  let b : BubbleSolution :=
    { domain := unitCircleDomain
      ψ := unitCirclePotential
      weber := We
      pressure := 1 - We / 2
      curvature := fun _ => 1
      normalDerivative := fun _ => 1
      area := by
        change planarArea (Metric.ball (0 : ℂ) 1) = ENNReal.ofReal Real.pi
        simp [planarArea, ← NNReal.coe_real_pi]
      weber_nonneg := h
      ψ_C2 := unitCirclePotential_C2
      harmonic := by
        intro z hz
        exact harmonicAt_coordinate_sum unitCirclePotential z
          (unitCirclePotential_harmonicAt (unitCircleDomain_exterior_ne_zero hz))
      zero_trace := by
        change ∀ t ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ z ∈ unitCircleDomain.exterior, ‖z - unitCircleCurve t‖ < δ →
            |unitCirclePotential z| < ε
        exact unitCirclePotential_zero_trace
      infinity := unitCirclePotential_infinity
      curvature_ae := by
        filter_upwards [] with t
        simpa using unitCircleDomain_curvature t
      normal_trace_ae := by
        exact Filter.Eventually.of_forall unitCirclePotential_normal_trace
      jump_ae := by
        filter_upwards [] with t
        simp }
  exact ⟨b, rfl, rfl, rfl⟩

/-- The closed unit disk belongs to the variational admissible class. -/
theorem unit_disk_admissible : ConvexAdmissible unitClosedDisk := by
  unfold ConvexAdmissible unitClosedDisk
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  simp [← NNReal.coe_real_pi]

end RigidityBubbles

#print axioms RigidityBubbles.circular_solution_exists
