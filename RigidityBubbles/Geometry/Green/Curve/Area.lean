module

public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import RigidityBubbles.Geometry.Green.Geometry.Plane
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-!
# Green signed-area source port: Curve/Area

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Curve/Area.lean (Git blob bdeac2a2f1de01644b91712760206edcdca2c880). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles.Green

/-- A coordinate of a continuous path of bounded variation, as a Stieltjes integrator. -/
def continuousBVCoordinate {a b : ℝ} (x : ContinuousBVPaths a b) (i : Fin 2) :
    RightContinuousIntervalBV a b where
  toFun t := x.val t i
  boundedVariation := x.property.2 i
  right_continuous _ :=
    ((PiLp.continuous_apply 2 _ i).comp x.property.1).continuousAt.continuousWithinAt

/-- The signed area `½ ∫ (x dy - y dx)` of a continuous path of bounded variation. -/
def curveAreaFunctional {a b : ℝ} (x : ContinuousBVPaths a b) : ℝ :=
  (intervalStieltjesIntegral (continuousBVCoordinate x 1) (fun t ↦ x.val t 0) Set.univ -
    intervalStieltjesIntegral (continuousBVCoordinate x 0) (fun t ↦ x.val t 1) Set.univ) / 2

end RigidityBubbles.Green
