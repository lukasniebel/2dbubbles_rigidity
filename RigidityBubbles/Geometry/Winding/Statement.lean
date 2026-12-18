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
Apache-2.0; upstream authors retain attribution. This module supplies upstream
results, not the project JordanInterior orientation bridge.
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

/-- A continuous rectifiable once-traversal, with the two endpoints identified. -/
structure RectifiableJordan (γ : ℝ → Plane) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  closed : γ 0 = γ 1
  injectiveOn : InjOn γ (Ico 0 1)
  boundedVariationOn : BoundedVariationOn γ (Icc 0 1)

/-- The geometric trace, including the identified endpoints. -/
def trace (γ : ℝ → Plane) : Set Plane := γ '' Icc 0 1

/-- The bounded connected components of the complement of the trace. -/
def enclosed (γ : ℝ → Plane) : Set Plane :=
  {p | p ∉ trace γ ∧ Bornology.IsBounded (connectedComponentIn (trace γ)ᶜ p)}

/-- Geometric length; its finiteness must be proved before using `toReal`. -/
def length (γ : ℝ → Plane) : ℝ := (eVariationOn γ (Icc 0 1)).toReal

/-- Actual Lebesgue area; its finiteness must be proved before using `toReal`. -/
def area (γ : ℝ → Plane) : ℝ := (volume (enclosed γ)).toReal

/-- The geometric target proposition,
proved by `classical_isoperimetric_specification` in `Main.lean`. -/
def ClassicalIsoperimetric : Prop :=
  ∀ (γ : ℝ → Plane), RectifiableJordan γ →
    4 * Real.pi * area γ ≤ length γ ^ 2 ∧
    (4 * Real.pi * area γ = length γ ^ 2 ↔
      ∃ (c : Plane) (r : ℝ), 0 < r ∧ trace γ = Metric.sphere c r)

end RigidityBubbles.Winding
