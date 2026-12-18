module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Scalar reduction for the Weber-number threshold

The proof of `global_rigidity_holds` in `MainTheorem` combines strict
isoperimetry and a bound on the Laurent coefficients to estimate the Weber
number in terms of the normalised perimeter. The scalar implication
`weber_gt_three_of_perimeter_bound` finishes Theorem 1.1 (`thm:globalWe3`)
by polynomial arithmetic.
-/

@[expose] public section

namespace RigidityBubbles

/-- Scalar reduction in the proof of `thm:globalWe3` (printed Theorem 1.1),
where `p` denotes the normalised perimeter. -/
theorem weber_gt_three_of_perimeter_bound (p We : ℝ)
    (hp : 1 < p) (hbound : p + 1 / (2 * p) ≤ We / 2) : 3 < We := by
  have hden : 0 < 2 * p := by linarith
  have hfrac : 1 / (2 * p) ≤ We / 2 - p := by linarith [hbound]
  have hmul : 1 ≤ (We / 2 - p) * (2 * p) := (div_le_iff₀ hden).mp hfrac
  have hpos : 0 < (p - 1) * (2 * p - 1) :=
    mul_pos (by linarith) (by linarith)
  by_contra h
  have hWe : We ≤ 3 := le_of_not_gt h
  have hprod : 0 ≤ (3 - We) * p := mul_nonneg (by linarith) (by linarith)
  nlinarith

end RigidityBubbles
