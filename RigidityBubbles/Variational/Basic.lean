module

public import RigidityBubbles.Potential.Perimeter
public import Mathlib.Analysis.Convex.Basic

/-! Definitions for the variational threshold. -/

@[expose] public section

noncomputable section

namespace RigidityBubbles

open MeasureTheory

/-- The paper's compact convex sets of planar area π. -/
def ConvexAdmissible (E : Set ℂ) : Prop :=
  IsCompact E ∧ Convex ℝ E ∧ volume E = ENNReal.ofReal Real.pi

/-- The closed unit disk in the real plane represented by `ℂ`. -/
def unitClosedDisk : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The unit disk minimizes the functional, uniquely up to translation. -/
def UniqueDiskMinimiser (We : ℝ) : Prop :=
  (∀ E : Set ℂ, ConvexAdmissible E →
    bubbleFunctional We unitClosedDisk ≤ bubbleFunctional We E) ∧
  (∀ E : Set ℂ, ConvexAdmissible E →
    bubbleFunctional We E = bubbleFunctional We unitClosedDisk →
    ∃ c : ℂ, E = Metric.closedBall c 1)

/-- Exact variational threshold, with the paper's nonnegative Weber convention. -/
def ExactVariationalThreshold : Prop :=
  ∀ We : ℝ, 0 ≤ We → (UniqueDiskMinimiser We ↔ We ≤ 3)

end RigidityBubbles
