module

public import RigidityBubbles.Conformal.Basic
public import RigidityBubbles.Variational.Basic

/-! Jordan sets with prescribed area. -/

@[expose] public section

open MeasureTheory

namespace RigidityBubbles

/-- Compact sets with rectifiable Jordan boundary and planar area π. -/
def JordanAreaAdmissible (E : Set ℂ) : Prop :=
  IsCompact E ∧ RectifiableJordanBoundary (frontier E) ∧
    volume E = ENNReal.ofReal Real.pi

end RigidityBubbles
