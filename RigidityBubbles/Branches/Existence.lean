module

public import RigidityBubbles.Main
public import RigidityBubbles.Branches.Univalence
public import RigidityBubbles.Branches.WeberRange
public import RigidityBubbles.Branches.TestThreshold
public import RigidityBubbles.Branches.BranchSolution
public import RigidityBubbles.Branches.BranchNoncircle

/-! # Large-Weber-number Crowdy–Wegmann bubbles

Proposition 4.2 (`prop:CW-large-Weber`). The real test
interval selects a parameter strictly before pinching. The branch
construction then supplies the normalised solution with the prescribed
boundary, whose two distinct radii rule out a circle by rotation symmetry.
-/

@[expose] public section

namespace RigidityBubbles

/-- Every Weber number at least ten admits a noncircular solution on a
normalised Crowdy–Wegmann branch, with an explicit positive interior branch
parameter. -/
theorem large_weber_solution (We : ℝ) (hWe : 10 ≤ We) :
    ∃ sol : BubbleSolution, sol.weber = We ∧
      ¬ IsCircle (Set.range sol.domain.curve) ∧
      ∃ (m : ℕ) (b : ℝ), 2 ≤ m ∧ 0 < b ∧ b < branchThreshold m ∧
        branchWeber m b = We ∧
        Set.range sol.domain.curve =
          normalisedBranchMap m b '' Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨m, hm, b, hb, he⟩ := branchWeber_cover hWe
  have hm' : 2 ≤ m := by omega
  have ht := hb.2.trans_lt (branch_test_lt_threshold m (by omega))
  have ha := branchArea_pos_test m hm b ⟨hb.1.le, hb.2⟩
  have hw : 0 ≤ branchWeber m b := by rw [he]; linarith
  obtain ⟨sol, hs, hr⟩ := cw_branch_solution m hm' b hb.1.le ht ha hw
  refine ⟨sol, hs.trans he, ?_, m, b, hm', hb.1, ht, he, hr⟩
  rw [hr]
  exact cw_not_circle m hm b hb ha

end RigidityBubbles

#print axioms RigidityBubbles.large_weber_solution
