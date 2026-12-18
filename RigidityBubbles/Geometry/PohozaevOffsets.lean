module

public import RigidityBubbles.Geometry.PohozaevAnalytic

/-! # Normal offsets and their contour integrals

These definitions support the offset-contour proof of `lem:pohozaev`
(Lemma 2.2). They preserve the original arc-length parametrisation and
imaginary-part convention of the Pohozaev boundary calculation.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- The boundary shifted by a fixed distance along the outward unit normals. -/
def JordanInterior.pohozaevOffset (D : JordanInterior) (r t : ℝ) : ℂ :=
  D.curve t + (r : ℂ) * D.normal t

/-- Imaginary part of a complex line integral along one period of an offset. -/
def JordanInterior.pohozaevLineIntegral (D : JordanInterior) (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ t in 0..D.length, (f (D.pohozaevOffset r t) * deriv (D.pohozaevOffset r) t).im

end RigidityBubbles
