module

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
public import RigidityBubbles.Geometry.Winding.Topology.NormalWindingJump
public import RigidityBubbles.Geometry.Winding.GeometricArea

/-!
# Winding source port: Isoperimetric/Topology/Orientation.lean

Ported from kim-em/isoperimetric revision 919aa52aca02625e4525d67d688940261ab5d459, `Isoperimetric/Topology/Orientation.lean` (Git blob `94e93bbd1d23a9c15139fbf0b97151b69b6fc846`).
Apache-2.0; upstream authors retain attribution. This module supplies upstream
results, not the project JordanInterior orientation bridge.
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

/-- The four geometric hypotheses imply a genuine winding orientation for the
arclength loop. No orientation is supplied as an additional assumption. -/
theorem RectifiableJordan.exists_orientation_arclength {γ : ℝ → Plane} (h : RectifiableJordan γ) :
    ∃ b : Bool, RigidityBubbles.Green.IsOrientedJordanParametrization (by norm_num : (0 : ℝ) ≤ 1)
      (trace (arclengthParam γ)) b h.arclengthParam_isRectifiableJordan.bvPath.val := by
  let ha := h.arclengthParam_isRectifiableJordan
  let x := ha.bvPath.val
  have hx : Continuous x := ha.bvPath.property.1
  have hxclosed : x ⟨0, by norm_num⟩ = x ⟨1, by norm_num⟩ := ha.closed
  have hrange : range x = trace (arclengthParam γ) := ha.range_bvPath
  obtain ⟨U, V, hUopen, hVopen, hUconn, hVconn, hUb, hVb, hdisj, hcover,
    hfrontU, hfrontV, hcompU, hcompV⟩ := RigidityBubbles.Green.jordan_separation ha.isJordanCurve
  have hUavoid : U ⊆ (range x)ᶜ := by
    rw [hrange]
    exact subset_union_left.trans hcover.subset
  have hVavoid : V ⊆ (range x)ᶜ := by
    rw [hrange]
    exact subset_union_right.trans hcover.subset
  have hUconst {p q : Plane} (hp : p ∈ U) (hq : q ∈ U) :
      RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x p =
        RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x q :=
    curveWinding_eq_on_preconnected_complement (by norm_num) hx hxclosed
      hUconn.isPreconnected hUavoid hp hq
  have hVzero {p : Plane} (hp : p ∈ V) :
      RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x p = 0 := by
    apply RigidityBubbles.Green.curveWinding_eq_zero_of_unbounded_component (by norm_num) hx hxclosed
      (hVavoid hp)
    rw [hrange, hcompV p hp]
    exact hVb
  have hIntU : RigidityBubbles.Green.jordanInterior (trace (arclengthParam γ)) ⊆ U := by
    intro z hz
    have hzout := hz.1
    have hzUV : z ∈ U ∪ V := by rw [hcover]; exact hzout
    rcases hzUV with hzU | hzV
    · exact hzU
    · exact False.elim (hVb (by simpa only [hcompV z hzV] using hz.2))
  obtain ⟨p, q, hp, hq, hjump⟩ := h.exists_winding_jump
  change RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x p -
    RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x q = 1 at hjump
  have hpUV : p ∈ U ∪ V := by rw [hcover, ← hrange]; exact hp
  have hqUV : q ∈ U ∪ V := by rw [hcover, ← hrange]; exact hq
  have hwind : ∃ b : Bool, ∀ z ∈ RigidityBubbles.Green.jordanInterior (trace (arclengthParam γ)),
      RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x z = if b then 1 else -1 := by
    rcases hpUV with hpU | hpV <;> rcases hqUV with hqU | hqV
    · have heq := hUconst hpU hqU
      rw [heq, sub_self] at hjump
      norm_num at hjump
    · refine ⟨true, fun z hz ↦ ?_⟩
      rw [hVzero hqV, sub_zero] at hjump
      exact (hUconst (hIntU hz) hpU).trans hjump
    · refine ⟨false, fun z hz ↦ ?_⟩
      rw [hVzero hpV, zero_sub] at hjump
      have hqm : RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) x q = -1 := by linarith
      exact (hUconst (hIntU hz) hqU).trans hqm
    · rw [hVzero hpV, hVzero hqV] at hjump
      norm_num at hjump
  obtain ⟨b, hb⟩ := hwind
  refine ⟨b, by norm_num, ha.isJordanCurve, hx, hrange, hxclosed, ?_, hb⟩
  intro s hs t ht heq
  apply Subtype.ext
  exact ha.injectiveOn ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩ heq

/-- Arclength normalization preserves winding around every point off the trace. -/
theorem RectifiableJordan.curveWinding_arclengthParam {γ : ℝ → Plane}
    (h : RectifiableJordan γ) {p : Plane} (hp : p ∉ trace γ) :
    RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1)
      h.arclengthParam_isRectifiableJordan.bvPath.val p =
    RigidityBubbles.Green.curveWinding (by norm_num : (0 : ℝ) ≤ 1) h.bvPath.val p := by
  let ha := h.arclengthParam_isRectifiableJordan
  have hp' : p ∉ range ha.bvPath.val := by
    rw [ha.range_bvPath, h.trace_arclengthParam]
    exact hp
  obtain ⟨θ, hθ⟩ := RigidityBubbles.Green.exists_curveAngleLift_of_avoids
    (by norm_num : (0 : ℝ) < 1) ha.bvPath.property.1 hp'
  have hfactor : h.bvPath.val = ha.bvPath.val ∘ h.normalizedLengthMap := by
    funext t
    exact (h.arclengthParam_normalizedLength t.property).symm
  rw [hfactor, RigidityBubbles.Green.curveWinding_comp_of_endpoints
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    ⟨θ, hθ⟩ h.continuous_normalizedLengthMap
    h.normalizedLengthMap_zero h.normalizedLengthMap_one]

/-- Every continuous rectifiable simple loop has a winding orientation, including
parametrizations with singular, non-AC speed. -/
theorem RectifiableJordan.exists_orientation {γ : ℝ → Plane} (h : RectifiableJordan γ) :
    ∃ b : Bool, RigidityBubbles.Green.IsOrientedJordanParametrization (by norm_num : (0 : ℝ) ≤ 1)
      (trace γ) b h.bvPath.val := by
  obtain ⟨b, _, _, _, _, _, _, hwind⟩ := h.exists_orientation_arclength
  refine ⟨b, by norm_num, h.isJordanCurve, h.bvPath.property.1, h.range_bvPath,
    h.closed, ?_, ?_⟩
  · intro s hs t ht heq
    apply Subtype.ext
    exact h.injectiveOn ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩ heq
  · intro p hp
    rw [← h.curveWinding_arclengthParam hp.1]
    apply hwind p
    rwa [h.trace_arclengthParam]

end RigidityBubbles.Winding
