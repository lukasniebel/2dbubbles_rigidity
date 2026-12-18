module

public import RigidityBubbles.Branches.Basic
public import RigidityBubbles.Branches.Threshold
public import RigidityBubbles.Branches.BoundaryCollision
public import RigidityBubbles.Branches.ExteriorContinuation

/-!
# Crowdy–Wegmann univalence

The unchanged statement of Lemma 4.1 (`lem:CW-univalence`). The formulas
and elementary analytic facts are in `Branches.Basic`, and the strict
threshold estimates are in `Branches.Threshold`.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- Lemma 4.1 (`lem:CW-univalence`): before the threshold the map is
holomorphic and injective on the exterior and injective on the unit circle;
at the threshold two distinct unit-circle points collide. -/
theorem crowdy_wegmann_univalent (m : ℕ) (hm : 2 ≤ m) :
    (∀ b : ℝ, 0 ≤ b → b < branchThreshold m →
      DifferentiableOn ℂ (crowdyWegmannMap m b) {z | 1 < ‖z‖} ∧
      Set.InjOn (crowdyWegmannMap m b) {z | 1 < ‖z‖} ∧
      Set.InjOn (crowdyWegmannMap m b) {z | ‖z‖ = 1}) ∧
    (∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ≠ w ∧
      crowdyWegmannMap m (branchThreshold m) z =
        crowdyWegmannMap m (branchThreshold m) w) := by
  refine ⟨?_, crowdyWegmann_circle_collision_at_threshold m hm⟩
  intro b hb hbt
  have hc := crowdyWegmann_closedExterior_inj_of_circle_inj m hm hb
    (hbt.trans (branchThreshold_bounds m hm).2) (fun b' hb' =>
      crowdyWegmann_circle_inj_of_lt_threshold m hm hb'.1 (hb'.2.trans_lt hbt))
  exact ⟨crowdyWegmann_differentiableOn_of_small m b hm hb (branch_small m hm b hb hbt),
    hc.mono (by
      intro z hz
      change 1 < ‖z‖ at hz
      change 1 ≤ ‖z‖
      exact le_of_lt hz), crowdyWegmann_circle_inj_of_lt_threshold m hm hb hbt⟩

end RigidityBubbles

#print axioms RigidityBubbles.crowdy_wegmann_univalent
