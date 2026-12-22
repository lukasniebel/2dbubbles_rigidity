module

public import RigidityBubbles.Geometry.Winding.Analysis.CompletionSquare
public import RigidityBubbles.Geometry.Winding.Analysis.CircularImage
public import RigidityBubbles.Geometry.Winding.Statement
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Separation
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Orientation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength
public import Mathlib.Analysis.ConstantSpeed
public import RigidityBubbles.Geometry.Winding.StieltjesDensity
public import RigidityBubbles.Geometry.Green.Curve.Area
public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Continuous
public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.DensityIntegration
public import RigidityBubbles.Geometry.Green.Curve.Jordan.SignedArea
/-!
# Isoperimetric inequality: analytic core

This supplies the signed-area estimate used for Proposition 2.1.  It is stated
for an absolutely continuous loop and either orientation.
`Geometry.IsoperimetricDomain` transfers the estimate to Jordan domains.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real Interval

namespace RigidityBubbles.Winding

/-- The energy of an absolutely continuous loop bounds its oriented area,
with the sharp isoperimetric constant. -/
theorem ACLoop.signedArea_le_energy {η : ℝ → Plane} (h : ACLoop η)
    (ε : ℝ) (hε : ε ^ 2 = 1) :
    4 * Real.pi * ε * signedBoundaryArea η ≤ loopEnergy η := by
  let ω := ε * (2 * Real.pi)
  have hω : ω ^ 2 = (2 * Real.pi) ^ 2 := by
    dsimp [ω]
    rw [mul_pow, hε, one_mul]
  have hR : 0 ≤ ∫ t in (0 : ℝ)..1,
      ‖deriv η t - ω • quarterTurn (η t - loopMean η)‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ ↦ sq_nonneg _)
  have hi := h.complete_square (loopMean η) ω
  rw [hω] at hi
  have hg := h.wirtinger_gap_nonneg
  dsimp [ω] at hi
  linarith

end RigidityBubbles.Winding
