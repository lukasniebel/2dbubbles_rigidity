module

public import RigidityBubbles.Analytic.Series
public import RigidityBubbles.Analytic.CoefficientNorms
public import RigidityBubbles.Analytic.CoefficientTail
public import RigidityBubbles.Analytic.Convolution
public import RigidityBubbles.Analytic.CoefficientLimits
public import RigidityBubbles.Analytic.CoefficientIntegral
public import RigidityBubbles.Analytic.BergmanIntegral

/-!
# Hardy and Bergman coefficient identities

The radial Parseval, supremum, and polar integral lemmas assemble the
two coefficient norm identities used in Lemma 5.4
(`lem:hardy-bergman-estimate`). All component modules are publicly imported.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace RigidityBubbles

/-- Hardy's squared norm is the unweighted coefficient sum. -/
theorem hardyH2Sq_eq_coeffSqSum {f : ℂ → ℂ} {a : ℕ → ℂ} (h : DiskSeries f a) :
    hardyH2Sq f = coeffSqSum a := by
  unfold hardyH2Sq hardyPower
  calc
    _ = (⨆ r : {r : ℝ // 0 < r ∧ r < 1},
        ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * r.1 ^ (2 * n))) := by
      congr 1
      funext r
      exact radialMean_two_eq_coeffSqSum h r.2.1 r.2.2
    _ = _ := iSup_radial_coeffSqSum a

/-- The Bergman coefficient formula for an arbitrary extended norm. -/
theorem bergmanA2Sq_eq_weightedCoeffSqSum {f : ℂ → ℂ} {a : ℕ → ℂ} (h : DiskSeries f a) :
    bergmanA2Sq f = weightedCoeffSqSum a := by
  rw [bergmanA2Sq_eq_radialMean_integral (diskSeries_analytic h), ← radial_coeffSqSum_integral a]
  refine setLIntegral_congr_fun measurableSet_Ioo ?_
  intro r hr
  change ENNReal.ofReal (2 * r) * radialMean 2 f r =
    ENNReal.ofReal (2 * r) * (∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n)))
  rw [radialMean_two_eq_coeffSqSum h hr.1 hr.2]

end RigidityBubbles
