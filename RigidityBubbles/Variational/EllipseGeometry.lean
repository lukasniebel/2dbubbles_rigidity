module

public import RigidityBubbles.Variational.Basic
public import RigidityBubbles.Variational.EllipseMap
public import RigidityBubbles.Geometry.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Geometry of the area-preserving ellipse family

For Proposition 5.7 (`prop:localvar`), `ellipse` is the closed ellipse of
semiaxes `exp t` and `exp (-t)`. The reciprocal linear scaling preserves
area, so `ellipse_admissible` holds for every real parameter.
-/

@[expose] public section

namespace RigidityBubbles

/-- The closed ellipse with semiaxes `exp t` and `exp (-t)`. -/
def ellipse (t : ℝ) : Set ℂ :=
  {z | Real.exp (-2 * t) * z.re ^ 2 + Real.exp (2 * t) * z.im ^ 2 ≤ 1}

/-- The squared norm after inverse scaling is the ellipse quadratic form. -/
theorem ellipse_inverse_norm_sq (t : ℝ) (z : ℂ) :
    ‖(ellipseLinearEquiv t).symm z‖ ^ 2 =
      Real.exp (-2 * t) * z.re ^ 2 + Real.exp (2 * t) * z.im ^ 2 := by
  change ‖(⟨Real.exp (-t) * z.re, Real.exp t * z.im⟩ : ℂ)‖ ^ 2 = _
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp only
  have hn : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hn, hp]
  ring

/-- Each ellipse is the image of the closed unit disk by reciprocal scaling. -/
theorem ellipse_eq_image_unitClosedDisk (t : ℝ) :
    ellipse t = ellipseLinearEquiv t '' unitClosedDisk := by
  ext z
  have hnorm : ‖(ellipseLinearEquiv t).symm z‖ ≤ 1 ↔
      Real.exp (-2 * t) * z.re ^ 2 + Real.exp (2 * t) * z.im ^ 2 ≤ 1 := by
    have hsq := ellipse_inverse_norm_sq t z
    have hn := norm_nonneg ((ellipseLinearEquiv t).symm z)
    constructor <;> intro h <;> nlinarith
  constructor
  · intro hz
    refine ⟨(ellipseLinearEquiv t).symm z, ?_, (ellipseLinearEquiv t).apply_symm_apply z⟩
    have hz' : Real.exp (-2 * t) * z.re ^ 2 + Real.exp (2 * t) * z.im ^ 2 ≤ 1 := hz
    simpa [unitClosedDisk, Metric.mem_closedBall, dist_zero_right] using hnorm.mpr hz'
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖w‖ ≤ 1 := by
      simpa [unitClosedDisk, Metric.mem_closedBall, dist_zero_right] using hw
    have hz' := hnorm.mp (by simpa using hw')
    exact hz'

/-- Every ellipse in the family is compact, convex, and has area π. -/
theorem ellipse_admissible (t : ℝ) : ConvexAdmissible (ellipse t) := by
  rw [ellipse_eq_image_unitClosedDisk]
  rcases unit_disk_admissible with ⟨hcompact, hconvex, hvolume⟩
  refine ⟨hcompact.image (ellipseLinearEquiv t).toLinearMap.continuous_of_finiteDimensional,
    hconvex.linear_image (ellipseLinearEquiv t).toLinearMap, ?_⟩
  change MeasureTheory.volume ((ellipseLinearEquiv t).toLinearMap '' unitClosedDisk) = _
  rw [MeasureTheory.Measure.addHaar_image_linearMap,
    ellipseLinearEquiv_det]
  simpa using hvolume

end RigidityBubbles
