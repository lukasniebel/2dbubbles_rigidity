module

public import RigidityBubbles.Geometry.Green.Curve.Jordan.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Green signed-area source port: Curve/Jordan/Orientation

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Curve/Jordan/Orientation.lean (Git blob c5bd498bf0b3ec69f7eb5c5cfc384562bf21978e). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles.Green

/-- Source-port declaration `jordanInterior`. -/
def jordanInterior (Γ : Set Point) : Set Point :=
  {p | p ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ p)}

/-- Source-port declaration `IsCurveAngleLift`. -/
def IsCurveAngleLift {a b : ℝ} (x : Set.Icc a b → Point) (p : Point)
    (θ : Set.Icc a b → ℝ) : Prop :=
  Continuous θ ∧ ∀ t,
    Real.cos (θ t) = (x t - p) 0 / ‖x t - p‖ ∧
    Real.sin (θ t) = (x t - p) 1 / ‖x t - p‖

/-- Source-port declaration `curveWinding`. -/
def curveWinding {a b : ℝ} (hab : a ≤ b) (x : Set.Icc a b → Point) (p : Point) : ℝ := by
  classical
  exact if h : ∃ θ, IsCurveAngleLift x p θ then
    (h.choose ⟨b, hab, le_rfl⟩ - h.choose ⟨a, le_rfl, hab⟩) / (2 * Real.pi)
  else 0

/-- Source-port declaration `IsOrientedJordanParametrization`. -/
def IsOrientedJordanParametrization {a b : ℝ} (hab : a ≤ b)
    (Γ : Set Point) (counterclockwise : Bool) (x : Set.Icc a b → Point) : Prop :=
  a < b ∧ IsJordanCurve Γ ∧ Continuous x ∧ Set.range x = Γ ∧
    x ⟨a, le_rfl, hab⟩ = x ⟨b, hab, le_rfl⟩ ∧
    Set.InjOn x {t | (t : ℝ) < b} ∧
    ∀ p ∈ jordanInterior Γ, curveWinding hab x p = if counterclockwise then 1 else -1

/-- Source-port declaration `OrientedJordanCurve`. -/
structure OrientedJordanCurve where
  /-- The set of points on the Jordan curve. -/
  carrier : Set Point
  isJordan : IsJordanCurve carrier
  /-- True when the chosen orientation gives winding number one about interior points. -/
  counterclockwise : Bool

/-- Source-port declaration `jordanCurveOrientation`. -/
def jordanCurveOrientation :
    (∀ (a b : ℝ), a ≤ b → (Set.Icc a b → Point) → Point → ℝ) ×
    (∀ (a b : ℝ), a ≤ b → Set Point → Bool → (Set.Icc a b → Point) → Prop) :=
  (fun _ _ hab ↦ curveWinding hab, fun _ _ hab ↦ IsOrientedJordanParametrization hab)

end RigidityBubbles.Green
