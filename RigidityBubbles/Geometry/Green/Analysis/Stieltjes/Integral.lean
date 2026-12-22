module

public import RigidityBubbles.Geometry.Green.ForMathlib.Topology.Order.Interval
public import RigidityBubbles.Geometry.Green.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Green signed-area source port: Analysis/Stieltjes/Integral

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Analysis/Stieltjes/Integral.lean (Git blob de960eb7d1d98c75f4a698901bd6e1c741a0bf7c). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles.Green

/-- A right-continuous real BV function on its actual closed-interval domain. -/
structure RightContinuousIntervalBV (a b : ℝ) where
  /-- The real-valued function on the closed interval from `a` to `b`. -/
  toFun : Set.Icc a b → ℝ
  boundedVariation : IsIntervalBoundedVariation a b toFun
  right_continuous : ∀ t, ContinuousWithinAt toFun (Set.Ici t) t

/-- The finite signed Stieltjes measure on the interval, with zero initial atom. -/
def intervalStieltjesMeasure {a b : ℝ} (f : RightContinuousIntervalBV a b) :
    SignedMeasure (Set.Icc a b) :=
  f.boundedVariation.vectorMeasure

/-- The Stieltjes integral, used for bounded measurable integrands and Borel subsets. -/
def intervalStieltjesIntegral {a b : ℝ} (f : RightContinuousIntervalBV a b)
    (g : Set.Icc a b → ℝ) (X : Set (Set.Icc a b)) : ℝ :=
  ∫ᵛ t in X, g t ∂[ContinuousLinearMap.mul ℝ ℝ; intervalStieltjesMeasure f]

/-- Over the whole parameter interval, the interval Stieltjes integral is the unrestricted
vector-measure integral. -/
theorem intervalStieltjesIntegral_univ {a b : ℝ} (f : RightContinuousIntervalBV a b)
    (g : Set.Icc a b → ℝ) :
    intervalStieltjesIntegral f g Set.univ =
      VectorMeasure.integral (intervalStieltjesMeasure f) g (ContinuousLinearMap.mul ℝ ℝ) := by
  simp only [intervalStieltjesIntegral, VectorMeasure.restrict_univ]

end RigidityBubbles.Green
