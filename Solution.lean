module

public import RigidityBubbles.ChallengeStatement.Main

/-!
# Solution of the rigidity challenge

Theorems 1.1 and 1.2 (`thm:globalWe3` and `thm:exact-threshold`) are
proved together by `rigidity_bubbles_main` using the library's transfer
to the independent definitions of the challenge.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RigidityBubblesChallenge

/-- The paper’s global rigidity and exact variational threshold. -/
theorem rigidity_bubbles_main : GlobalRigidity ∧ ExactVariationalThreshold := by
  exact RigidityBubbles.ChallengeStatement.rigidity_bubbles_main

end RigidityBubblesChallenge
