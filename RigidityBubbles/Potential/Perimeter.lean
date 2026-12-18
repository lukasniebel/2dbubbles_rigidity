module

public import RigidityBubbles.Potential.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! De Giorgi perimeter and the variational functional.

The variational definitions in Section 1 of the paper use perimeter.
Here we define it by distributional variation. For filled rectifiable Jordan
sets, `FilledRectifiableJordanSet.deGiorgiPerimeter_eq_hausdorffMeasure` in
`Conformal.BoundaryLength` identifies it with the Hausdorff length of the
frontier.
-/

@[expose] public section

namespace RigidityBubbles

open MeasureTheory

/-- The real divergence of a vector field on the plane represented by `ℂ`. -/
noncomputable def planarDivergence (V : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ V z 1).re + (fderiv ℝ V z Complex.I).im

/-- Compactly supported continuously differentiable fields of norm at most one. -/
def PerimeterTestField (V : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 V ∧ HasCompactSupport V ∧ ∀ z, ‖V z‖ ≤ 1

/-- De Giorgi perimeter, the total variation of the indicator of `E`.

The supremum is taken in `ENNReal`, so it also represents infinite perimeter.
-/
noncomputable def deGiorgiPerimeter (E : Set ℂ) : ENNReal :=
  ⨆ (V : ℂ → ℂ) (_ : PerimeterTestField V),
    ENNReal.ofReal (∫ z in E, planarDivergence V z)

/-- Extended variational functional from the paper for nonnegative Weber number.

At zero Weber number the energy term is omitted explicitly, including when
energy is infinite. Under the finiteness hypotheses,
`bubbleFunctional_eq_real_of_finite` recovers the real-valued formula.
-/
noncomputable def bubbleFunctional (We : ℝ) (E : Set ℂ) : EReal :=
  if We = 0 then (deGiorgiPerimeter E : EReal)
  else (deGiorgiPerimeter E : EReal) + ((We * Real.pi : ℝ) : EReal) * logEnergy E

end RigidityBubbles
