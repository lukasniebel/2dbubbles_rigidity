module

public import RigidityBubbles.Geometry.Winding.Analysis.CompletionSquare
public import RigidityBubbles.Geometry.Winding.GeometricArea

/-!
# Isoperimetric inequality: analytic core

This supplies the signed-area estimate used for Proposition 2.1.  It is stated
for an absolutely continuous loop and either orientation.
`Geometry.IsoperimetricDomain` transfers the estimate to Jordan domains.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real Interval

namespace RigidityBubbles.Winding

/-- The energy of an absolutely continuous loop bounds its oriented area,
with the sharp isoperimetric constant. -/
theorem ACLoop.signedArea_le_energy {η : ℝ → Plane} (h : ACLoop η)
    (ε : ℝ) (hε : ε ^ 2 = 1) :
    4 * Real.pi * ε * signedBoundaryArea η ≤ loopEnergy η := by
  let ω := ε * (2 * Real.pi)
  have hω : ω ^ 2 = (2 * Real.pi) ^ 2 := by
    dsimp [ω]
    rw [mul_pow, hε, one_mul]
  have hR : 0 ≤ ∫ t in (0 : ℝ)..1,
      ‖deriv η t - ω • quarterTurn (η t - loopMean η)‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ ↦ sq_nonneg _)
  have hi := h.complete_square (loopMean η) ω
  rw [hω] at hi
  have hg := h.wirtinger_gap_nonneg
  dsimp [ω] at hi
  linarith

/-- The sharp geometric inequality for a rectifiable Jordan loop, given its
winding orientation. -/
theorem RectifiableJordan.area_le_length_sq_of_orientation {γ : ℝ → Plane}
    (h : RectifiableJordan γ) (b : Bool)
    (hori : RigidityBubbles.Green.IsOrientedJordanParametrization
      (by norm_num : (0 : ℝ) ≤ 1) (trace γ) b h.bvPath.val) :
    4 * Real.pi * area γ ≤ length γ ^ 2 := by
  cases b
  · have hi := h.arclengthParam_isACLoop.signedArea_le_energy (-1) (by norm_num)
    unfold loopEnergy signedBoundaryArea at hi
    rw [h.energy_arclengthParam, ← h.signedArea_eq_determinant_integral,
      h.signedArea_arclengthParam, h.signedArea_eq_neg_area_of_clockwise hori] at hi
    linarith
  · have hi := h.arclengthParam_isACLoop.signedArea_le_energy 1 (by norm_num)
    unfold loopEnergy signedBoundaryArea at hi
    rw [h.energy_arclengthParam, ← h.signedArea_eq_determinant_integral,
      h.signedArea_arclengthParam, h.signedArea_eq_area_of_counterclockwise hori] at hi
    linarith

#print axioms ACLoop.signedArea_le_energy
#print axioms RectifiableJordan.area_le_length_sq_of_orientation

end RigidityBubbles.Winding
