module

public import RigidityBubbles.Variational.PerimeterCapacity
public import RigidityBubbles.Conformal.CapacityBound
public import RigidityBubbles.Algebra.LogCapacityBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Logarithmic perimeter–capacity bound

The sharp estimate and equality case of Lemma 5.5.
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
  constructor
  · exact le_trans hineq hper
  · constructor
    · intro h
      apply heq.mp
      linarith
    · intro hdisk
      have hp := heq.mpr hdisk
      obtain ⟨a, rfl⟩ := hdisk
      let F : ExteriorMap (Metric.closedBall a 1) :=
        { φ := fun z => z + a
          c := 1
          β := Function.update (fun _ => (0 : ℂ)) 0 a
          analytic := by fun_prop
          bijective := by
            constructor
            · intro z hz
              change 1 < ‖z‖ at hz
              simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm]
              simpa [exteriorDisk, add_sub_cancel_right] using not_le_of_gt hz
            · constructor
              · intro x hx y hy hxy
                exact add_right_cancel hxy
              · intro y hy
                refine ⟨y - a, ?_, by simp⟩
                simpa [exteriorDisk, Metric.mem_closedBall, dist_eq_norm, not_le] using hy
          positive := by norm_num
          laurent := by
            intro z hz
            simp [Function.update] }
      have hcap := (exterior_area _ hE.toFilledRectifiableJordanSet F).1
      have hc1 : (logCapacity (Metric.closedBall a 1)).toReal = 1 := by
        simpa [F] using congrArg ENNReal.toReal hcap
      have hs_eq := hseq.mpr hc1
      have hscalar := congrArg (fun x : ℝ => 2 * Real.pi * x) hs_eq
      nlinarith [hscalar]

#print axioms perimeter_capacity_log

end RigidityBubbles
