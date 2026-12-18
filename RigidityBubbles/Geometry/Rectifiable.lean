module

public import RigidityBubbles.Geometry.Basic
public import RigidityBubbles.Conformal.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Field.Periodic

/-! # Rectifiability of the solution boundary

Rescale the unit-speed Jordan parametrisation to period one, and use its
Lipschitz bound to control the Hausdorff measure of a period. This uses no
area hypothesis, perimeter identity, or Jordan separation theorem.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Function

namespace RigidityBubbles

/-- The original unit-speed parametrisation is globally one-Lipschitz. -/
theorem JordanInterior.curve_lipschitz (D : JordanInterior) : LipschitzWith 1 D.curve := by
  apply lipschitzWith_of_nnNorm_deriv_le
  · exact D.curve_C1.differentiable (by norm_num)
  · intro t
    apply NNReal.coe_le_coe.mp
    simpa using le_of_eq (D.unit_speed t)

/-- One period of the original parametrisation has finite Hausdorff length. -/
theorem JordanInterior.curve_range_finite (D : JordanInterior) :
    (Measure.hausdorffMeasure 1 : Measure ℂ) (range D.curve) < ⊤ := by
  have hp : Function.Periodic D.curve D.length := D.periodic
  have hr : D.curve '' Icc (0 : ℝ) D.length = range D.curve := by
    simpa using hp.image_Icc D.length_pos 0
  rw [← hr]
  have hbound := D.curve_lipschitz.hausdorffMeasure_image_le (d := (1 : ℝ)) (by norm_num)
    (Icc (0 : ℝ) D.length)
  apply lt_of_le_of_lt hbound
  rw [MeasureTheory.hausdorffMeasure_real]
  simp [Real.volume_Icc]

/-- Every modelled Jordan interior has rectifiable Jordan boundary. -/
theorem JordanInterior.frontier_rectifiable (D : JordanInterior) :
    RectifiableJordanBoundary (frontier D.interior) := by
  let γ : ℝ → ℂ := fun t => D.curve (t * D.length)
  have hγrange : range γ = range D.curve := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨x * D.length, rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨x / D.length, ?_⟩
      simp [γ, D.length_pos.ne']
  refine ⟨⟨γ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact D.curve_C1.continuous.comp (continuous_id.mul continuous_const)
  · intro t
    change D.curve ((t + 1) * D.length) = D.curve (t * D.length)
    simpa [add_mul] using D.periodic (t * D.length)
  · intro x hx y hy hxy
    have hx' : x * D.length ∈ Ico (0 : ℝ) D.length := by
      constructor <;> nlinarith [hx.1, hx.2, D.length_pos]
    have hy' : y * D.length ∈ Ico (0 : ℝ) D.length := by
      constructor <;> nlinarith [hy.1, hy.2, D.length_pos]
    have heq : x * D.length = y * D.length := D.simple _ hx' _ hy' hxy
    exact mul_right_cancel₀ D.length_pos.ne' heq
  · rw [hγrange, D.boundary_eq]
  · rw [D.boundary_eq]
    exact D.curve_range_finite

end RigidityBubbles
