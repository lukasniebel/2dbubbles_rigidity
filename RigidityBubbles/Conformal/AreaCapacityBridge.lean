module

public import RigidityBubbles.Potential.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Elementary logarithmic-energy facts for the exterior capacity bridge.

We derive logarithmic-energy estimates from the shifted kernel for
Lemma 3.1 (`lem:exterior-area`). The theorem `exteriorMap_logEnergy` in
`Conformal.ExteriorAreaDecomposition` expresses the energy in terms of
the exterior leading coefficient.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- An atom forces infinite logarithmic energy: its diagonal contributes
infinite mass to both iterated lower integrals. -/
theorem measureLogEnergy_eq_top_of_atom (E : Set ℂ) (μ : ProbabilityMeasure ℂ)
    (x : ℂ) (hμ : (μ : Measure ℂ) {x} ≠ 0) :
    measureLogEnergy E μ = ⊤ := by
  have hinner : (∫⁻ y, shiftedLogKernel E x y ∂(μ : Measure ℂ)) = ⊤ := by
    apply top_unique
    calc
      ⊤ = ∫⁻ y in {x}, shiftedLogKernel E x y ∂(μ : Measure ℂ) := by
        rw [lintegral_singleton]
        simp [shiftedLogKernel, hμ]
      _ ≤ ∫⁻ y, shiftedLogKernel E x y ∂(μ : Measure ℂ) :=
        setLIntegral_le_lintegral _ _
  have houter : (∫⁻ z, ∫⁻ y, shiftedLogKernel E z y ∂(μ : Measure ℂ)
      ∂(μ : Measure ℂ)) = ⊤ := by
    apply top_unique
    calc
      ⊤ = ∫⁻ z in {x}, ∫⁻ y, shiftedLogKernel E z y ∂(μ : Measure ℂ)
          ∂(μ : Measure ℂ) := by
        rw [lintegral_singleton, hinner, ENNReal.top_mul hμ]
      _ ≤ ∫⁻ z, ∫⁻ y, shiftedLogKernel E z y ∂(μ : Measure ℂ)
          ∂(μ : Measure ℂ) := setLIntegral_le_lintegral _ _
  unfold measureLogEnergy
  rw [houter]
  simp

#print axioms measureLogEnergy_eq_top_of_atom

end RigidityBubbles
