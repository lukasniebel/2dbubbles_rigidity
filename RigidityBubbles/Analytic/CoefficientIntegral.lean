module

public import RigidityBubbles.Analytic.CoefficientBasics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Radial integrals of coefficient sums

`radial_coeffSqSum_integral` supplies the monomial weights in the Bergman
coefficient formula for Lemma 5.4 (`lem:hardy-bergman-estimate`). The identity
uses extended nonnegative integrals, so no finiteness is assumed.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace RigidityBubbles

/-- The nonnegative lower integral of a monomial over the unit interval. -/
theorem lintegral_unitInterval_pow (k : ℕ) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ k)) =
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  have hcont : Continuous (fun r : ℝ => r ^ k) := by fun_prop
  have hint : IntegrableOn (fun r : ℝ => r ^ k) (Set.Ioo 0 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[Measure.restrict volume (Set.Ioo (0 : ℝ) 1)]
      (fun r : ℝ => r ^ k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact pow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  simp

/-- Tonelli and the monomial radial integral give the Bergman coefficient weights. -/
theorem radial_coeffSqSum_integral (a : ℕ → ℂ) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) *
      (∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n)))) = weightedCoeffSqSum a := by
  let F : ℕ → ℝ → ENNReal := fun n r => ENNReal.ofReal (2 * r) *
    ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n))
  have hmeas (n : ℕ) : Measurable (F n) := by
    dsimp [F]
    have h₁ : Measurable (fun r : ℝ => ENNReal.ofReal (2 * r)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have h₂ : Measurable (fun r : ℝ => ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    exact h₁.mul h₂
  have hterm (n : ℕ) :
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, F n r) =
        ENNReal.ofReal (‖a n‖ ^ 2 / ((n : ℝ) + 1)) := by
    have heq : (∫⁻ r in Set.Ioo (0 : ℝ) 1, F n r) =
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖a n‖ ^ 2) *
            (ENNReal.ofReal 2 * ENNReal.ofReal (r ^ (2 * n + 1))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      dsimp [F]
      have hr0 : 0 ≤ r := hr.1.le
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul (sq_nonneg ‖a n‖)]
      congr 1
      rw [pow_succ]
      ring
    rw [heq]
    have hpow : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (2 * n + 1))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_const_mul (ENNReal.ofReal (‖a n‖ ^ 2))
      (f := fun r : ℝ => ENNReal.ofReal 2 * ENNReal.ofReal (r ^ (2 * n + 1)))
      (measurable_const.mul hpow), lintegral_const_mul _ hpow,
      lintegral_unitInterval_pow]
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul (sq_nonneg ‖a n‖)]
    congr 1
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    field_simp
    ring
  calc
    (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) *
        (∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n)))) =
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∑' n, F n r := by
          apply lintegral_congr
          intro r
          exact (ENNReal.tsum_mul_left).symm
    _ = ∑' n, ∫⁻ r in Set.Ioo (0 : ℝ) 1, F n r := by
          exact lintegral_tsum (fun n => (hmeas n).aemeasurable)
    _ = weightedCoeffSqSum a := by
          exact tsum_congr hterm

end RigidityBubbles
