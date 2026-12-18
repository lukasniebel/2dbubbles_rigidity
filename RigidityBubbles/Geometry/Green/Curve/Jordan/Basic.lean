module

public import RigidityBubbles.Geometry.Green.Geometry.Plane
public import Mathlib.Analysis.Complex.Circle

/-!
# Green signed-area source port: Curve/Jordan/Basic

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Curve/Jordan/Basic.lean (Git blob b4e6a9d088227411e87f29a064c989b72786e05d). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

namespace RigidityBubbles.Green

/-- Source-port declaration `IsJordanArc`. -/
def IsJordanArc (Γ : Set Point) : Prop :=
  ∃ (a b : ℝ) (_ : a ≤ b) (x : Set.Icc a b → Point),
    Continuous x ∧ Function.Injective x ∧ Set.range x = Γ

/-- Source-port declaration `IsJordanCurve`. -/
def IsJordanCurve (Γ : Set Point) : Prop :=
  ∃ x : Circle → Point, Continuous x ∧ Function.Injective x ∧ Set.range x = Γ

/-- Source-port declaration `jordanSets`. -/
def jordanSets : (Set Point → Prop) × (Set Point → Prop) :=
  (IsJordanArc, IsJordanCurve)

/-- Source-port declaration `IsOrientedJordanArc`. -/
def IsOrientedJordanArc (Γ : Set Point) (p q : Point) : Prop :=
  ∃ (a b : ℝ) (hab : a ≤ b) (x : Set.Icc a b → Point),
    Continuous x ∧ Function.Injective x ∧ Set.range x = Γ ∧
    x ⟨a, le_rfl, hab⟩ = p ∧ x ⟨b, hab, le_rfl⟩ = q

/-- Source-port declaration `OrientedJordanArc`. -/
structure OrientedJordanArc where
  /-- The set of points on the arc. -/
  carrier : Set Point
  /-- The first point in the chosen orientation. -/
  startPoint : Point
  /-- The last point in the chosen orientation. -/
  endPoint : Point
  parametrizable : IsOrientedJordanArc carrier startPoint endPoint

end RigidityBubbles.Green
