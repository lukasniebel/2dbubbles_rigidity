module

public import RigidityBubbles.Geometry.Green.Geometry.Plane
public import Mathlib.Analysis.Complex.Circle

/-!
# Green signed-area source port: Curve/Jordan/Basic

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Curve/Jordan/Basic.lean (Git blob b4e6a9d088227411e87f29a064c989b72786e05d). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

namespace RigidityBubbles.Green

/-- A Jordan curve is the image of a continuous injective map of the circle. -/
def IsJordanCurve (Γ : Set Point) : Prop :=
  ∃ x : Circle → Point, Continuous x ∧ Function.Injective x ∧ Set.range x = Γ

end RigidityBubbles.Green
