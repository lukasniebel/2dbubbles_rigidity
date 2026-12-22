module

public import RigidityBubbles.Geometry.Green.Curve.Jordan.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Green signed-area source port: Curve/Jordan/Orientation

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Curve/Jordan/Orientation.lean (Git blob c5bd498bf0b3ec69f7eb5c5cfc384562bf21978e). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles.Green

/-- The points off `Γ` whose connected component in the complement of `Γ` is bounded. -/
def jordanInterior (Γ : Set Point) : Set Point :=
  {p | p ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ p)}

/-- `θ` is a continuous choice of the polar angle of `x t - p` along the curve `x`. -/
def IsCurveAngleLift {a b : ℝ} (x : Set.Icc a b → Point) (p : Point)
    (θ : Set.Icc a b → ℝ) : Prop :=
  Continuous θ ∧ ∀ t,
    Real.cos (θ t) = (x t - p) 0 / ‖x t - p‖ ∧
    Real.sin (θ t) = (x t - p) 1 / ‖x t - p‖

/-- The winding number of `x` about `p`: the increment of an angle lift divided by `2π`,
and zero if no lift exists. -/
def curveWinding {a b : ℝ} (hab : a ≤ b) (x : Set.Icc a b → Point) (p : Point) : ℝ := by
  classical
  exact if h : ∃ θ, IsCurveAngleLift x p θ then
    (h.choose ⟨b, hab, le_rfl⟩ - h.choose ⟨a, le_rfl, hab⟩) / (2 * Real.pi)
  else 0

/-- `x` traverses the Jordan curve `Γ` once and winds around its interior points
once, anticlockwise if `counterclockwise` is true and clockwise otherwise. -/
def IsOrientedJordanParametrization {a b : ℝ} (hab : a ≤ b)
    (Γ : Set Point) (counterclockwise : Bool) (x : Set.Icc a b → Point) : Prop :=
  a < b ∧ IsJordanCurve Γ ∧ Continuous x ∧ Set.range x = Γ ∧
    x ⟨a, le_rfl, hab⟩ = x ⟨b, hab, le_rfl⟩ ∧
    Set.InjOn x {t | (t : ℝ) < b} ∧
    ∀ p ∈ jordanInterior Γ, curveWinding hab x p = if counterclockwise then 1 else -1

end RigidityBubbles.Green
