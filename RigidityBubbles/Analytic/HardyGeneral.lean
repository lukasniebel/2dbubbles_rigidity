module

public import RigidityBubbles.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Hardy spaces for real exponents

The manuscript uses real `1 ≤ p < ∞`. These definitions extend the
natural-exponent quantities in `HardyBergman`; their equality at natural
exponents is recorded below. The extended nonnegative values make infinite
norms explicit.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- The normalized angular mean of the real `p`th power at radius `r`. -/
def radialMeanReal (p : ℝ) (u : ℂ → ℂ) (r : ℝ) : ENNReal :=
  ENNReal.ofReal (1 / (2 * Real.pi)) *
    ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (Real.rpow (‖u ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖) p)

/-- Supremum of radial means, i.e. the `p`th power of the Hardy norm. -/
def hardyPowerReal (p : ℝ) (u : ℂ → ℂ) : ENNReal :=
  ⨆ r : {r : ℝ // 0 < r ∧ r < 1}, radialMeanReal p u r.1

/-- The extended Hardy norm for a real exponent in the paper's range. -/
def hardyNormReal (p : ℝ) (u : ℂ → ℂ) : ENNReal :=
  ENNReal.rpow (hardyPowerReal p u) (1 / p)

/-- Analyticity and finite Hardy norm for `1 ≤ p < ∞`. -/
def MemHardyReal (p : ℝ) (u : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ AnalyticOnNhd ℂ u unitDisk ∧ hardyNormReal p u < ⊤

/-- The real-exponent and natural-exponent power quantities agree when the
exponent is a positive natural number. -/
theorem hardyPowerReal_nat (n : ℕ) (_hn : 1 ≤ n) (u : ℂ → ℂ) :
    hardyPowerReal (n : ℝ) u = hardyPower n u := by
  unfold hardyPowerReal hardyPower
  apply iSup_congr
  intro r
  unfold radialMeanReal radialMean
  congr 1
  apply lintegral_congr
  intro t
  rw [Real.rpow_eq_pow, Real.rpow_natCast]

end RigidityBubbles
