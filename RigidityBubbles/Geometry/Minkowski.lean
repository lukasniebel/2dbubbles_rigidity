module

public import RigidityBubbles.Geometry.Integrals
public import RigidityBubbles.Geometry.GreenMinkowskiArea
public import RigidityBubbles.Geometry.MinkowskiCurvature

/-! # Minkowski identities

The boundary is parametrised by arc length, so the right side of the second
identity is the model's period `length`. The theorem
`JordanInterior.hausdorffMeasure_frontier_eq_length` identifies this period
with the Hausdorff length of the frontier. The area identity follows from
the positively oriented Green integral. The curvature identity follows
by differentiating the tangential support function over a period.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- Lemma 2.3 (`lem:minkowski`): the area and curvature Minkowski identities
for the normalised interior. -/
theorem minkowski_identities (b : BubbleSolution) :
    boundaryIntegral b.domain (fun t =>
      planarDot (b.domain.curve t) (b.domain.normal t)) = 2 * Real.pi ∧
    boundaryIntegral b.domain (fun t =>
      b.curvature t * planarDot (b.domain.curve t) (b.domain.normal t)) =
        b.domain.length := by
  constructor
  · rw [b.domain.minkowski_area_identity]
    have harea : (MeasureTheory.volume b.domain.interior).toReal = Real.pi := by
      simpa only [planarArea, ENNReal.toReal_ofReal Real.pi_pos.le] using
        congrArg ENNReal.toReal b.area
    rw [harea]
  · exact minkowski_curvature_identity b

end RigidityBubbles

#print axioms RigidityBubbles.minkowski_identities
