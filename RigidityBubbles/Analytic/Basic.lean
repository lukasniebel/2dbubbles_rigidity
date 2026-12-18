module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Hardy–Bergman estimate

Normalised radial Hardy quantities and the disk Bergman quantity used in
`lem:hardy-bergman-estimate` (Lemma 5.4).
The values are extended nonnegative reals so that finiteness is explicit.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- The open unit disk. -/
def unitDisk : Set ℂ := {z | ‖z‖ < 1}

/-- The normalized radial angular integral of the `p`th power. -/
def radialMean (p : ℕ) (u : ℂ → ℂ) (r : ℝ) : ENNReal :=
  ENNReal.ofReal (1 / (2 * Real.pi)) *
    ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (‖u ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ p)

/-- The normalized Hardy quantity, equal to the norm to the power `p`. -/
def hardyPower (p : ℕ) (u : ℂ → ℂ) : ENNReal :=
  ⨆ r : {r : ℝ // 0 < r ∧ r < 1}, radialMean p u r.1

/-- The normalized Hardy `H¹` norm. -/
def hardyH1 (u : ℂ → ℂ) : ENNReal := hardyPower 1 u

/-- The normalized square of the Hardy `H²` norm. -/
def hardyH2Sq (u : ℂ → ℂ) : ENNReal := hardyPower 2 u

/-- The normalized square of the Bergman `A²` norm. -/
def bergmanA2Sq (u : ℂ → ℂ) : ENNReal :=
  ENNReal.ofReal (1 / Real.pi) *
    ∫⁻ z in unitDisk, ENNReal.ofReal (‖u z‖ ^ 2)

/-- Membership in `H¹` includes analyticity and finiteness. -/
def MemHardyH1 (u : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ u unitDisk ∧ hardyH1 u < ⊤

/-- Membership in `A²` includes analyticity and finiteness. -/
def MemBergmanA2 (u : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ u unitDisk ∧ bergmanA2Sq u < ⊤

/-- Division by `z²`, with the removable value prescribed by the second derivative. -/
def quadraticQuotient (q : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then deriv (deriv q) 0 / 2 else q z / z ^ 2

end RigidityBubbles
