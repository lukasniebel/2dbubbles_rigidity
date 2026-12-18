module

public import RigidityBubbles.Variational.Admissible
public import RigidityBubbles.Conformal.Exterior
public import RigidityBubbles.Geometry.JordanFill
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Unit-area capacity bound

Lemma 5.2 for compact sets with rectifiable Jordan boundary and area π.
The assembly uses the proved exterior capacity and area identity.
-/

@[expose] public section

open MeasureTheory

namespace RigidityBubbles

/-- A Jordan set of area π has logarithmic capacity at least one. -/
theorem one_le_capacity (E : Set ℂ) (hE : JordanAreaAdmissible E) :
    1 ≤ logCapacity E := by
  let hFilled := hE.toFilledRectifiableJordanSet
  obtain ⟨F⟩ := exteriorMap_exists E hFilled
  obtain ⟨hcap, hsum, harea⟩ := exterior_area E hFilled F
  have hareaπ : (volume E).toReal = Real.pi := by
    rw [hE.2.2, ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hareaπ] at harea
  let S : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2
  have hS : 0 ≤ S := by
    apply tsum_nonneg
    intro n
    positivity
  have hunit : 1 = F.c ^ 2 * (1 - S) := by
    apply mul_left_cancel₀ (ne_of_gt Real.pi_pos)
    dsimp [S]
    nlinarith [harea]
  have hproduct : 0 ≤ F.c ^ 2 * S := mul_nonneg (sq_nonneg _) hS
  have hsquare : 1 ≤ F.c ^ 2 := by nlinarith [hunit, hproduct]
  have hc : 1 ≤ F.c := by
    by_contra h
    have hc1 : F.c < 1 := lt_of_not_ge h
    have hprod : 0 < (1 - F.c) * (1 + F.c) :=
      mul_pos (by linarith) (by linarith [F.positive])
    nlinarith [hsquare, hprod]
  rw [hcap, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hc

#print axioms one_le_capacity

end RigidityBubbles
