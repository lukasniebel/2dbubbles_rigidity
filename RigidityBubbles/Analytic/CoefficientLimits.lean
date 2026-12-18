module

public import RigidityBubbles.Analytic.CoefficientBasics
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Radial limits of coefficient sums

The extended supremum identity `iSup_radial_coeffSqSum` supplies the
Hardy coefficient norm in Lemma 5.4 (`lem:hardy-bergman-estimate`).
It includes coefficient sequences with infinite squared sum.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open MeasureTheory

namespace RigidityBubbles

/-- The radial factors tend to one and recover the full extended coefficient sum. -/
theorem iSup_radial_coeffSqSum (a : ℕ → ℂ) :
    (⨆ r : {r : ℝ // 0 < r ∧ r < 1},
      ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * r.1 ^ (2 * n))) = coeffSqSum a := by
  let R : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hR : ∀ k, 0 < R k ∧ R k < 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hd : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiv : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one hd).2 (by linarith)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    dsimp [R]
    constructor <;> linarith
  have hRt : Filter.Tendsto R Filter.atTop (𝓝 1) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have ht' : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2))
        Filter.atTop (𝓝 0) := by
      convert ht using 1
      funext k
      norm_num [Function.comp_def, Nat.cast_add, add_assoc]
    simpa [R] using (tendsto_const_nhds.sub ht')
  apply le_antisymm
  · refine iSup_le fun r => ?_
    unfold coeffSqSum
    apply tsum_le_tsum
    intro n
    apply ENNReal.ofReal_le_ofReal
    simpa using mul_le_of_le_one_right (sq_nonneg ‖a n‖)
      (pow_le_one₀ r.2.1.le r.2.2.le : r.1 ^ (2 * n) ≤ 1)
  · unfold coeffSqSum
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have ht : Filter.Tendsto
        (fun k => ∑ n ∈ Finset.range N, ENNReal.ofReal (‖a n‖ ^ 2 * R k ^ (2 * n)))
        Filter.atTop (𝓝 (∑ n ∈ Finset.range N, ENNReal.ofReal (‖a n‖ ^ 2))) := by
      apply tendsto_finsetSum
      intro n hn
      have hterm : Filter.Tendsto (fun k => ‖a n‖ ^ 2 * R k ^ (2 * n))
          Filter.atTop (𝓝 (‖a n‖ ^ 2)) := by
        simpa using (tendsto_const_nhds.mul (hRt.pow (2 * n)))
      exact (ENNReal.continuous_ofReal.tendsto _).comp hterm
    apply le_of_tendsto' ht
    intro k
    calc
      _ ≤ ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * R k ^ (2 * n)) :=
        sum_le_tsum _
      _ ≤ _ := le_iSup (fun r : {r : ℝ // 0 < r ∧ r < 1} =>
        ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * r.1 ^ (2 * n))) ⟨R k, hR k⟩

end RigidityBubbles

#print axioms RigidityBubbles.iSup_radial_coeffSqSum
