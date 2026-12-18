module

public import RigidityBubbles.Geometry.Green.Curve.Area
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Orientation

/-!
# Green signed-area source port: Curve/Jordan/Area

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Curve/Jordan/Area.lean (Git blob d4b067551208b380d33036f6571e4bc2e372c2c6). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles.Green

/-- Source-port declaration `ArcBVParametrization`. -/
structure ArcBVParametrization (Γ : OrientedJordanArc) where
  /-- Parameter of the initial endpoint of the arc. -/
  a : ℝ
  /-- Parameter of the final endpoint of the arc. -/
  b : ℝ
  ordered : a ≤ b
  /-- The continuous path of bounded variation that traverses the arc. -/
  path : ContinuousBVPaths a b
  injective : Function.Injective path.val
  range_eq : Set.range path.val = Γ.carrier
  start_eq : path.val ⟨a, le_rfl, ordered⟩ = Γ.startPoint
  end_eq : path.val ⟨b, ordered, le_rfl⟩ = Γ.endPoint

/-- Source-port declaration `ClosedBVParametrization`. -/
structure ClosedBVParametrization (Γ : OrientedJordanCurve) where
  /-- Initial parameter of the closed path. -/
  a : ℝ
  /-- Final parameter at which the path returns to its starting point. -/
  b : ℝ
  ordered : a ≤ b
  /-- The continuous path of bounded variation that traverses the oriented curve. -/
  path : ContinuousBVPaths a b
  oriented : IsOrientedJordanParametrization ordered Γ.carrier Γ.counterclockwise path.val

/-- Source-port declaration `RectifiableOrientedArc`. -/
abbrev RectifiableOrientedArc :=
  {Γ : OrientedJordanArc // Nonempty (ArcBVParametrization Γ)}

/-- Source-port declaration `RectifiableOrientedCurve`. -/
abbrev RectifiableOrientedCurve :=
  {Γ : OrientedJordanCurve // Nonempty (ClosedBVParametrization Γ)}

/-- Source-port declaration `jordanArcArea`. -/
def jordanArcArea (Γ : RectifiableOrientedArc) : ℝ :=
  curveAreaFunctional (Classical.choice Γ.property).path

/-- Source-port declaration `jordanClosedCurveArea`. -/
def jordanClosedCurveArea (Γ : RectifiableOrientedCurve) : ℝ :=
  curveAreaFunctional (Classical.choice Γ.property).path

/-- Source-port declaration `jordanArea`. -/
def jordanArea : (RectifiableOrientedArc → ℝ) × (RectifiableOrientedCurve → ℝ) :=
  (jordanArcArea, jordanClosedCurveArea)

end RigidityBubbles.Green
