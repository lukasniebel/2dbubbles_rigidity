module

public import Mathlib.MeasureTheory.SetSemiring

public import RigidityBubbles.Geometry.Green.ForMathlib.Topology.Order.Interval
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Green signed-area source port: ForMathlib/MeasureTheory/StieltjesTransport

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/ForMathlib/MeasureTheory/StieltjesTransport.lean (Git blob 159ad09e249621c2f09deb1dd4d0c76605c329a3). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

/-- The Stieltjes measure of a continuous BV function has no point masses. -/
theorem BoundedVariationOn.vectorMeasure_singleton_eq_zero_of_continuous
    {a b : ℝ} {f : Set.Icc a b → ℝ} (hf : BoundedVariationOn f Set.univ)
    (hfc : Continuous f) (x : Set.Icc a b) : hf.vectorMeasure {x} = 0 := by
  rw [hf.vectorMeasure_singleton,
    hfc.continuousAt.continuousWithinAt.rightLim_eq,
    hfc.continuousAt.continuousWithinAt.leftLim_eq, sub_self]

