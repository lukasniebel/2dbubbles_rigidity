module

public import RigidityBubbles.Analytic.Basic
public import RigidityBubbles.Analytic.SquareRoot
public import RigidityBubbles.Analytic.HardyProduct
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal


/-! Coefficient infrastructure for the Hardy–Bergman estimate. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace RigidityBubbles

/-- Coefficients representing a function at every point of the open disk. -/
def DiskSeries (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z ∈ unitDisk, HasSum (fun n => a n * z ^ n) (f z)

/-- Taylor coefficients at the origin. -/
def diskTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Adding a constant to a power series changes only its constant coefficient. -/
def addConstantCoeff (a : ℕ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then a 0 + c else a n

/-- The unweighted sum of squared coefficient norms. -/
def coeffSqSum (a : ℕ → ℂ) : ENNReal :=
  ∑' n, ENNReal.ofReal (‖a n‖ ^ 2)

/-- The sum of squared coefficient norms weighted by normalized disk area. -/
def weightedCoeffSqSum (a : ℕ → ℂ) : ENNReal :=
  ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 / ((n : ℝ) + 1))

/-- Coefficients of the Cauchy product. -/
def diskConvolution (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), a j * b (n - j)

/-- Sum of squared products on the degree-`n` antidiagonal. -/
def convolutionDegreeMass (a b : ℕ → ℂ) (n : ℕ) : ENNReal :=
  ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (‖a j * b (n - j)‖ ^ 2)

end RigidityBubbles
