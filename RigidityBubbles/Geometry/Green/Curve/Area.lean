module

public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Integral
public import RigidityBubbles.Geometry.Green.Analysis.MeasureProducts

/-!
# Green signed-area source port: Curve/Area

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Curve/Area.lean (Git blob bdeac2a2f1de01644b91712760206edcdca2c880). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles.Green

/-- The constant planar path, as a continuous path of bounded variation. -/
def constBVPath (a b : ℝ) (p : Point) : ContinuousBVPaths a b :=
  ⟨fun _ ↦ p, continuous_const, fun i ↦ by
    simp [IsIntervalBoundedVariation, BoundedVariationOn, eVariationOn]⟩

/-- Source-port declaration `continuousBVCoordinate`. -/
def continuousBVCoordinate {a b : ℝ} (x : ContinuousBVPaths a b) (i : Fin 2) :
    RightContinuousIntervalBV a b where
  toFun t := x.val t i
  boundedVariation := x.property.2 i
  right_continuous _ :=
    ((PiLp.continuous_apply 2 _ i).comp x.property.1).continuousAt.continuousWithinAt

/-- Source-port declaration `curveAreaFunctional`. -/
def curveAreaFunctional {a b : ℝ} (x : ContinuousBVPaths a b) : ℝ :=
  (intervalStieltjesIntegral (continuousBVCoordinate x 1) (fun t ↦ x.val t 0) Set.univ -
    intervalStieltjesIntegral (continuousBVCoordinate x 0) (fun t ↦ x.val t 1) Set.univ) / 2

end RigidityBubbles.Green
