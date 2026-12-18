module

public import RigidityBubbles.Branches.Collision
public import RigidityBubbles.Branches.Threshold
public import RigidityBubbles.Branches.CircleCollision
public import RigidityBubbles.Branches.PinchThreshold
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Boundary collisions and the first pinching parameter -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace RigidityBubbles

/-- The boundary trace is injective before the pinching threshold. -/
theorem crowdyWegmann_circle_inj_of_lt_threshold (m : ℕ) (hm : 2 ≤ m) {b : ℝ}
    (hb : 0 ≤ b) (hbt : b < branchThreshold m) :
    Set.InjOn (crowdyWegmannMap m b) {z | ‖z‖ = 1} := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · exact (crowdyWegmann_univalent_zero m).2.2
  · intro z hz w hw heq
    by_contra hne
    have hbounds := branchThreshold_bounds m hm
    have hsmall := hbt.trans hbounds.2
    obtain ⟨θ, _, hθ⟩ := branch_pinch_equation_of_circle_collision m hm hbpos hsmall hz hw hne heq
    have hle := branchD_abs_le_maximum m ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hlt := branch_pinch_expression_strictAnti m ⟨hbpos, hsmall⟩ ⟨hbounds.1, hbounds.2⟩ hbt
    change (branchThreshold m)⁻¹ + ((m : ℝ) + 1) ^ 2 * branchThreshold m <
      b⁻¹ + ((m : ℝ) + 1) ^ 2 * b at hlt
    rw [branchThreshold_pinch_equation m hm, ← hθ] at hlt
    exact (not_lt_of_ge hle) hlt

/-- There is a boundary collision at the pinching threshold. -/
theorem crowdyWegmann_circle_collision_at_threshold (m : ℕ) (hm : 2 ≤ m) :
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ≠ w ∧
      crowdyWegmannMap m (branchThreshold m) z = crowdyWegmannMap m (branchThreshold m) w := by
  obtain ⟨x, hx, hmax⟩ := branchMaximum_attained_interior m hm
  have hbounds := branchThreshold_bounds m hm
  apply branch_circle_collision_of_pinch_equation m hm hbounds.1 hbounds.2
    ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  rw [Real.cos_arccos hx.1.le hx.2.le, hmax, branchThreshold_pinch_equation m hm]

end RigidityBubbles
