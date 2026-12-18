module

public import RigidityBubbles.Conformal.Basic
public import RigidityBubbles.Analytic.DiskSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic reduction for the exterior area formula

An auxiliary step towards Lemma 3.1 (`lem:exterior-area`). The Laurent
coefficients of an arbitrary exterior map define an analytic function on
the disk after removing the pole at infinity. The main declaration is
`ExteriorMap.exists_analytic_laurent_regular_part`.

The theorems `exteriorMap_logEnergy` and `exteriorMap_gronwall_area` in
`Conformal.ExteriorAreaDecomposition` give the corresponding logarithmic
energy and area formulas.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

set_option maxHeartbeats 800000 in
/-- The Laurent coefficients of an exterior map form an analytic power series
on the disk, whose value is the normalized exterior map with its pole removed. -/
theorem ExteriorMap.exists_analytic_laurent_regular_part {E : Set ℂ} (F : ExteriorMap E) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R unitDisk ∧ DiskSeries R F.β ∧
      ∀ z ∈ exteriorDisk, R z⁻¹ = F.φ z / (F.c : ℂ) - z := by
  let R : ℂ → ℂ := fun w => if w = 0 then F.β 0 else F.φ w⁻¹ / (F.c : ℂ) - w⁻¹
  have hseries : DiskSeries R F.β := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      have hs : HasSum (fun n : ℕ => F.β n * (0 : ℂ) ^ n) (F.β 0) := by
        convert hasSum_single 0 (fun n hn => ?_) using 1
        · simp
        · simp [zero_pow hn]
      simpa [R] using hs
    · have hw1 : ‖w‖ < 1 := hw
      have hz : w⁻¹ ∈ exteriorDisk := by
        change 1 < ‖w⁻¹‖
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).2 hw1
      have hs := F.laurent w⁻¹ hz
      simp only [inv_inv] at hs
      have hf := (hasSum_nat_add_iff (f := fun n : ℕ => F.β n * w ^ n) 1).mp hs
      simpa [R, hw0, Finset.sum_range_one] using hf
  refine ⟨R, diskSeries_analytic hseries, hseries, ?_⟩
  intro z hz
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hz1))
  simp [R, inv_ne_zero hz0]

#print axioms ExteriorMap.exists_analytic_laurent_regular_part

end RigidityBubbles
