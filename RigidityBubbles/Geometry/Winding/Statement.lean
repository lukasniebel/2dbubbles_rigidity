module

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Winding source port: Isoperimetric/Statement.lean

Ported from kim-em/isoperimetric revision 919aa52aca02625e4525d67d688940261ab5d459, `Isoperimetric/Statement.lean` (Git blob `46f288c5c9660c7c916ee0bb7153eca4c50266dc`).
Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed. It belongs to the orientation of
Jordan boundaries used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

/-!
The geometric objects and the intended public proposition. No analytic identities,
orientation choice, or area formula are included in the curve hypotheses.
-/

noncomputable section

open Set MeasureTheory

namespace RigidityBubbles.Winding

/-- The Euclidean plane, with its standard norm and Lebesgue volume. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

end RigidityBubbles.Winding
