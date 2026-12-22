module

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
public import RigidityBubbles.Geometry.Winding.Topology.NormalWindingJump
public import RigidityBubbles.Geometry.Winding.Analysis.CircularImage
public import RigidityBubbles.Geometry.Winding.Statement
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Separation
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Orientation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength
public import Mathlib.Analysis.ConstantSpeed
public import RigidityBubbles.Geometry.Winding.StieltjesDensity
public import RigidityBubbles.Geometry.Green.Curve.Area
public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Continuous
public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.DensityIntegration
public import RigidityBubbles.Geometry.Green.Curve.Jordan.SignedArea
/-!
# Winding source port: Isoperimetric/Topology/Orientation.lean

Ported from kim-em/isoperimetric revision 919aa52aca02625e4525d67d688940261ab5d459, `Isoperimetric/Topology/Orientation.lean` (Git blob `94e93bbd1d23a9c15139fbf0b97151b69b6fc846`).
Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed. It belongs to the orientation of
Jordan boundaries used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

/-!
# Winding orientation from Jordan geometry

Winding is constant on each complement component and vanishes on the unbounded one. A local
unit jump forces winding to be uniformly positive or negative one on the interior. Transport
this orientation through the endpoint-preserving length coordinate to the original loop.
-/

noncomputable section

open Set

namespace RigidityBubbles.Winding

/-- Winding is constant on every preconnected subset of the complement of a
continuous closed loop. This uses RigidityBubbles.Green's local constancy theorem. -/
theorem curveWinding_eq_on_preconnected_complement {a b : ℝ} (hab : a ≤ b)
    {x : Icc a b → Plane} (hx : Continuous x)
    (hclosed : x ⟨a, le_rfl, hab⟩ = x ⟨b, hab, le_rfl⟩)
    {S : Set Plane} (hS : IsPreconnected S) (havoid : S ⊆ (range x)ᶜ)
    {p q : Plane} (hp : p ∈ S) (hq : q ∈ S) :
    RigidityBubbles.Green.curveWinding hab x p = RigidityBubbles.Green.curveWinding hab x q := by
  let _ : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hlc : IsLocallyConstant (fun z : S ↦ RigidityBubbles.Green.curveWinding hab x z.val) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    obtain ⟨W, hW, hzW, heq⟩ := RigidityBubbles.Green.curveWinding_locally_constant_off_range
      hab hx hclosed (havoid z.property)
    exact ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hzW,
      fun z' hz' ↦ heq z'.val hz'⟩
  exact hlc.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩

end RigidityBubbles.Winding
