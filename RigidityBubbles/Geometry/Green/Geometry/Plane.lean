module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Green signed-area source port: Geometry/Plane

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Geometry/Plane.lean (Git blob ed360a81cef159559f55b74f12fad0d359237b1a). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

namespace RigidityBubbles.Green

/-- The Euclidean plane in coordinates. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The squared norm of a planar point in coordinates. -/
theorem Point.norm_sq_eq (z : Point) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Cauchy-Schwarz for the coordinate form of the planar inner product. -/
theorem Point.abs_inner_coords_le (w d : Point) :
    |w 0 * d 0 + w 1 * d 1| ≤ ‖w‖ * ‖d‖ := by
  have hinner : (inner ℝ w d : ℝ) = w 0 * d 0 + w 1 * d 1 := by
    simp [inner, Fin.sum_univ_two]
    ring
  rw [← hinner]
  exact abs_real_inner_le_norm w d

end RigidityBubbles.Green
