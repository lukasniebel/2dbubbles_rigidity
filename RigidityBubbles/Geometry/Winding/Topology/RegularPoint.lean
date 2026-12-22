module

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
public import RigidityBubbles.Geometry.Winding.Analysis.Rotation
public import RigidityBubbles.Geometry.Winding.Statement
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Separation
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Orientation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength
public import Mathlib.Analysis.ConstantSpeed
/-!
# Winding source port: Isoperimetric/Topology/RegularPoint.lean

Ported from kim-em/isoperimetric revision 919aa52aca02625e4525d67d688940261ab5d459, `Isoperimetric/Topology/RegularPoint.lean` (Git blob `10c84c6312a3cd64e786bbf161f5b6368820f448`).
Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed. It belongs to the orientation of
Jordan boundaries used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

/-!
# A regular point and an isolated normal crossing

Almost-everywhere constant positive speed supplies an interior parameter with nonzero
velocity. Differentiability there and simplicity isolate a short normal segment that meets
the loop exactly once.
-/

noncomputable section

open Set MeasureTheory Filter Complex
open scoped Topology

namespace RigidityBubbles.Winding

variable {γ : ℝ → Plane}

/-- Near a regular parameter, projection along its velocity has positive secant slope. -/
theorem positive_secant_near_regular_parameter {η : ℝ → Plane} {t : ℝ} {v : Plane}
    (hd : HasDerivAt η v t) (hv : v ≠ 0) :
    ∃ δ > 0, ∀ s : ℝ, |s - t| < δ → s ≠ t →
      0 < (planeComplex (η s - η t) / planeComplex v).re / (s - t) := by
  let z : ℝ → ℂ := fun s ↦ planeComplex (η s - η t) / planeComplex v
  have hvC : planeComplex v ≠ 0 := fun hz ↦ hv (planeComplex.map_eq_zero_iff.mp hz)
  have hzD : HasDerivAt z 1 t := by
    have hD := (planeComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hd.sub_const (η t))).div_const (planeComplex v)
    change HasDerivAt z (planeComplex v / planeComplex v) t at hD
    rwa [div_self hvC] at hD
  have hfD : HasDerivAt (fun s ↦ (z s).re) 1 t :=
    (reCLM.hasFDerivAt.comp_hasDerivAt t hzD)
  have hf0 : (z t).re = 0 := by simp [z]
  have he : ∀ᶠ s in 𝓝[≠] t, 0 < slope (fun s ↦ (z s).re) t s :=
    hfD.tendsto_slope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at he
  obtain ⟨δ, hδ, hclose⟩ := he
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  have hp := hclose (y := s) (by simpa only [Real.dist_eq] using hs) hst
  simpa only [slope_def_field, hf0, sub_zero] using hp

end RigidityBubbles.Winding
