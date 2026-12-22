module

public import RigidityBubbles.Variational.PerimeterCapacity
public import RigidityBubbles.Conformal.CapacityBound
public import RigidityBubbles.Algebra.LogCapacityBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Logarithmic perimeter–capacity bound

The sharp estimate and equality case of Lemma 5.5 (`lem:critical-three-log`).
Proposition 5.1 and the scalar inequality `log_capacity_scalar_bound` give the
estimate. Equality forces capacity one and perimeter `2π`, hence equality in
Proposition 5.1.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- A unit-area rectifiable Jordan set satisfies the logarithmic bound,
with equality precisely for a translated closed unit disk. -/
theorem perimeter_capacity_log (E : Set ℂ) (hE : JordanAreaAdmissible E) :
    (deGiorgiPerimeter E).toReal - 2 * Real.pi ≥
      3 * Real.pi * Real.log ((logCapacity E).toReal) ∧
    ((deGiorgiPerimeter E).toReal - 2 * Real.pi =
      3 * Real.pi * Real.log ((logCapacity E).toReal) ↔
      ∃ c : ℂ, E = Metric.closedBall c 1) := by
  obtain ⟨hpos, hfin, hpfin, hper, heq⟩ := perimeter_capacity_estimate E hE
  have hc : 1 ≤ (logCapacity E).toReal := by
    have h := (ENNReal.toReal_le_toReal (by simp) (ne_of_lt hfin)).2
      (one_le_capacity E hE)
    simpa only [ENNReal.toReal_one] using h
  obtain ⟨hs, hseq⟩ := log_capacity_scalar_bound _ hc
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * Real.pi by positivity)
  have hineq : 3 * Real.pi * Real.log ((logCapacity E).toReal) ≤
      2 * Real.pi * (Real.sqrt (5 * (logCapacity E).toReal ^ 2 - 1) -
        (logCapacity E).toReal - 1) := by
    nlinarith [hmul]
  refine ⟨hineq.trans hper, ?_, ?_⟩
  · intro h
    -- Equality forces capacity one and perimeter `2π`, hence equality in Proposition 5.1.
    have hc1 : (logCapacity E).toReal = 1 := by
      apply hseq.mp
      apply mul_left_cancel₀ Real.two_pi_pos.ne'
      linarith
    have hP : (deGiorgiPerimeter E).toReal = 2 * Real.pi := by
      rw [hc1, Real.log_one, mul_zero] at h
      linarith
    apply heq.mp
    have hroot : Real.sqrt (5 * (1 : ℝ) ^ 2 - 1) = 2 := by
      rw [show (5 * (1 : ℝ) ^ 2 - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hc1, hP, hroot]
    ring
  · rintro ⟨a, rfl⟩
    rw [logCapacity_unit_disk, deGiorgiPerimeter_unit_disk, ENNReal.toReal_one, Real.log_one,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
    ring

end RigidityBubbles
