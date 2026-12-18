module

public import RigidityBubbles.Analytic.CoefficientBasics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Constant terms and coefficient tails

This module provides the finite Hardy-factor arithmetic used in Lemma 5.4
(`lem:hardy-bergman-estimate`). It keeps the coefficient formulation of the
proof, without changing the manuscript's Hardy or Bergman norms. Its main
declaration is `coeffSqSum_addConst_tail`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace RigidityBubbles

/-- Removing the first two coefficients and changing the constant term give
the two finite Hardy factors. -/
theorem coeffSqSum_addConst_tail (c : ℕ → ℂ) (hc0 : c 0 = 1) (hc1 : c 1 = 0)
    (hc : coeffSqSum c < ⊤) :
    1 ≤ (coeffSqSum c).toReal ∧
    coeffSqSum (addConstantCoeff c 1) = ENNReal.ofReal ((coeffSqSum c).toReal + 3) ∧
    coeffSqSum (fun n => c (n + 2)) = ENNReal.ofReal ((coeffSqSum c).toReal - 1) := by
  let T : ENNReal := coeffSqSum (fun n => c (n + 2))
  have hsplit : coeffSqSum c = 1 + T := by
    unfold coeffSqSum T
    rw [tsum_eq_zero_add' CompleteLattice.summable,
      tsum_eq_zero_add' CompleteLattice.summable]
    simp [coeffSqSum, hc0, hc1, Nat.add_assoc]
  have hnew : coeffSqSum (addConstantCoeff c 1) = 4 + T := by
    unfold coeffSqSum T
    rw [tsum_eq_zero_add' CompleteLattice.summable,
      tsum_eq_zero_add' CompleteLattice.summable]
    norm_num [coeffSqSum, addConstantCoeff, hc0, hc1, Nat.add_assoc]
  have ht : T ≠ ⊤ := by
    have h : 1 + T < ⊤ := hsplit ▸ hc
    exact ne_of_lt (ENNReal.add_lt_top.mp h).2
  have hreal : (coeffSqSum c).toReal = 1 + T.toReal := by
    rw [hsplit, ENNReal.toReal_add (by simp) ht]
    simp
  have hnonneg : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  constructor
  · rw [hreal]
    linarith
  constructor
  · rw [hnew, hreal]
    have heq : 1 + T.toReal + 3 = 4 + T.toReal := by ring
    rw [heq, ENNReal.ofReal_add (by norm_num) hnonneg, ENNReal.ofReal_toReal ht]
    norm_num
  · change T = _
    rw [hreal]
    have heq : 1 + T.toReal - 1 = T.toReal := by ring
    rw [heq, ENNReal.ofReal_toReal ht]

end RigidityBubbles
