module

public import RigidityBubbles.Potential.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Connected.Basic

/-! # Exterior conformal map and area formula

The input is a filled compact Jordan set with a rectifiable boundary.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- A continuous periodic Jordan parametrization with finite Hausdorff length. -/
def RectifiableJordanBoundary (S : Set ℂ) : Prop :=
  (∃ γ : ℝ → ℂ, Continuous γ ∧
    (∀ t, γ (t + 1) = γ t) ∧
    Set.InjOn γ (Set.Ico (0 : ℝ) 1) ∧ Set.range γ = S) ∧
  (Measure.hausdorffMeasure 1 : Measure ℂ) S < ⊤

/-- A filled compact set whose interior is a Jordan domain with rectifiable boundary. -/
def FilledRectifiableJordanSet (E : Set ℂ) : Prop :=
  IsCompact E ∧ E = closure (interior E) ∧ IsConnected (interior E) ∧
    RectifiableJordanBoundary (frontier E)

/-- The open exterior of the unit disk. -/
def exteriorDisk : Set ℂ := {z | 1 < ‖z‖}

/-- A normalized exterior map and its Laurent coefficients, indexed from `β₀`. -/
structure ExteriorMap (E : Set ℂ) where
  /-- The map on the finite part of the exterior domain. -/
  φ : ℂ → ℂ
  /-- The positive real leading coefficient. -/
  c : ℝ
  /-- Normalized Laurent coefficients, with `β 0` the constant term. -/
  β : ℕ → ℂ
  /-- Analyticity on the exterior disk. -/
  analytic : AnalyticOnNhd ℂ φ exteriorDisk
  /-- The exterior disk maps bijectively onto the complement of the set. -/
  bijective : Set.BijOn φ exteriorDisk Eᶜ
  /-- Normalization at infinity. -/
  positive : 0 < c
  /-- Laurent expansion; the sum is indexed by `n + 1`. -/
  laurent : ∀ z ∈ exteriorDisk,
    HasSum (fun n : ℕ => β (n + 1) * z⁻¹ ^ (n + 1))
      (φ z / (c : ℂ) - z - β 0)

end RigidityBubbles
