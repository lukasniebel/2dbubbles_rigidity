module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Extended logarithmic energy on the real plane, represented by `ℂ`.

The kernel is shifted to be nonnegative on a bounded set and has value `⊤`
on the diagonal. Its lower integral therefore does not discard atomic mass.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

open MeasureTheory

/-- A finite scale bounding all pairwise distances on a bounded set. -/
noncomputable def energyScale (E : Set ℂ) : ℝ :=
  max 1 (sSup {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, r = dist x y})

/-- Nonnegative shifted logarithmic kernel, including the singular diagonal. -/
noncomputable def shiftedLogKernel (E : Set ℂ) (x y : ℂ) : ENNReal :=
  if x = y then ⊤ else ENNReal.ofReal (Real.log (energyScale E / dist x y))

/-- Probability measures assigning full mass to the set. -/
def supportedProbabilities (E : Set ℂ) : Set (ProbabilityMeasure ℂ) :=
  {μ | (μ : Measure ℂ) E = 1}

/-- Energy of a probability measure, with a finite shift and extended values. -/
noncomputable def measureLogEnergy (E : Set ℂ) (μ : ProbabilityMeasure ℂ) : EReal :=
  ((∫⁻ x, ∫⁻ y, shiftedLogKernel E x y ∂(μ : Measure ℂ) ∂(μ : Measure ℂ) : ENNReal) : EReal) -
    (Real.log (energyScale E) : EReal)

/-- Infimum of logarithmic energy; the empty family has infimum `⊤`. -/
noncomputable def logEnergy (E : Set ℂ) : EReal :=
  sInf (measureLogEnergy E '' supportedProbabilities E)

/-- Logarithmic capacity, including zero capacity when energy is infinite. -/
noncomputable def logCapacity (E : Set ℂ) : ENNReal :=
  EReal.exp (-logEnergy E)

end RigidityBubbles
