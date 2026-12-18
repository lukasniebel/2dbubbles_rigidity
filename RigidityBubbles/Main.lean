module

public import RigidityBubbles.Geometry.Basic

/-!
# Global rigidity statement

This module defines `IsCircle` and the statement `GlobalRigidity` of Theorem 1.1
(`thm:globalWe3`) for the free-boundary model in `Geometry.Basic`. See
`Conventions` for the trace convention and `global_rigidity_holds` in
`MainTheorem` for the proof.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- A circle is a positive-radius metric sphere in the complex plane. -/
def IsCircle (S : Set ℂ) : Prop :=
  ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ S = Metric.sphere c r

/-- Theorem 1.1: every noncircular solution has Weber number greater than 3. -/
def GlobalRigidity : Prop :=
  ∀ b : BubbleSolution, ¬ IsCircle (Set.range b.domain.curve) → 3 < b.weber

end RigidityBubbles
