module

public import RigidityBubbles.Geometry.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exterior Pohozaev identity

The boundary integral uses the unit-speed parameter of the model.
`JordanInterior.arclength_map_eq_hausdorffMeasure` identifies the resulting
measure with boundary length. The proof of `pohozaev_identity` in
`Geometry.Pohozaev` uses the holomorphic stress on exterior contours
and its limit on the boundary.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- The Euclidean scalar product on the complex plane viewed as `ℝ²`. -/
def planarDot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- Integration of a function along the boundary in arc-length coordinates. -/
def boundaryIntegral (D : JordanInterior) (f : ℝ → ℝ) : ℝ :=
  ∫ t in 0..D.length, f t

/-- The boundary integral in the exterior Pohozaev identity. -/
def boundaryFluxIntegral (b : BubbleSolution) : ℝ :=
  boundaryIntegral b.domain (fun t =>
    planarDot (b.domain.curve t) (b.domain.normal t) * (b.normalDerivative t)^2)

end RigidityBubbles
