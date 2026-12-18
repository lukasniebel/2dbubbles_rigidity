module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Green signed-area source port: Classical/Area

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Classical/Area.lean (Git blob 9bc9f72f81563247c819ac59914362d606c17f68). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

/-!
# Planar area

The real-valued Lebesgue area of a planar set, and its invariance under translation.
-/

noncomputable section

open MeasureTheory Set

namespace RigidityBubbles.Green.ClassicalResults

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The real-valued Lebesgue area of a planar set. -/
def area (s : Set Plane) : ℝ := (volume s).toReal

/-- Planar area is invariant under translation. -/
theorem area_image_add (S : Set Plane) (v : Plane) :
    area ((fun p ↦ p + v) '' S) = area S := by
  change (MeasureTheory.volume ((fun p ↦ p + v) '' S)).toReal =
    (MeasureTheory.volume S).toReal
  rw [Set.image_add_right]
  have hf : (fun x : Plane ↦ x + -v) = fun x ↦ -v + x := by
    funext x
    exact add_comm x (-v)
  rw [hf, MeasureTheory.measure_preimage_add]

end RigidityBubbles.Green.ClassicalResults
