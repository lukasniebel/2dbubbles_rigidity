module

public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Integral
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.StieltjesTransport
public import RigidityBubbles.Geometry.Green.ForMathlib.Order.IntervalPartition
/-!
# Green signed-area source port: Analysis/Stieltjes/Continuous

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Analysis/Stieltjes/Continuous.lean (Git blob ee5a88e56c40d6c9b5eb71df9481744eece5fc45). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace RigidityBubbles.Green

/-- A continuous function is integrable against a BV Stieltjes measure on a compact interval. -/
theorem RightContinuousIntervalBV.integrable_of_continuous {a b : ℝ} (F : RightContinuousIntervalBV a b)
    {g : Set.Icc a b → ℝ} (hg : Continuous g) : (intervalStieltjesMeasure F).Integrable g := by
  let _ : IsFiniteMeasure (intervalStieltjesMeasure F).variation :=
    BoundedVariationOn.instIsFiniteMeasureVariationVectorMeasure F.boundedVariation
  exact hg.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

end RigidityBubbles.Green
