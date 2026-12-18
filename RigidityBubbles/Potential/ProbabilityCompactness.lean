module

public import RigidityBubbles.Potential.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactly supported probability measures

This auxiliary for Lemma 3.1 (`lem:exterior-area`) treats compactness in the
weak topology for the actual supported probability family. It is separated
from the Gaussian approximation module so the measure-topology proof can be
checked independently. The main declaration is `supportedProbabilities_isCompact`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace RigidityBubbles

/-- Probabilities giving full mass to a compact set form a compact family. -/
theorem supportedProbabilities_isCompact {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (supportedProbabilities K) := by
  have hc : IsCompact {μ : ProbabilityMeasure ℂ | ∀ _n : ℕ, μ Kᶜ ≤ (0 : ℝ≥0)} := by
    exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : ℝ≥0)) (K := fun _ : ℕ => K)
      tendsto_const_nhds (fun _ => hK) (Or.inr monotone_const)
  have heq : supportedProbabilities K =
      {μ : ProbabilityMeasure ℂ | ∀ _n : ℕ, μ Kᶜ ≤ (0 : ℝ≥0)} := by
    ext μ
    change (μ : Measure ℂ) K = 1 ↔ ∀ _n : ℕ, μ Kᶜ ≤ (0 : ℝ≥0)
    constructor
    · intro hfull n
      have hzero : (μ : Measure ℂ) Kᶜ = 0 := by
        rw [measure_compl hK.measurableSet (measure_ne_top _ _), measure_univ, hfull, tsub_self]
      exact le_of_eq ((μ.null_iff_toMeasure_null Kᶜ).2 hzero)
    · intro h
      have hzero : (μ : Measure ℂ) Kᶜ = 0 :=
        (μ.null_iff_toMeasure_null Kᶜ).1 (le_antisymm (h 0) bot_le)
      simpa using measure_of_measure_compl_eq_zero hzero
  rw [heq]
  exact hc

end RigidityBubbles

#print axioms RigidityBubbles.supportedProbabilities_isCompact
