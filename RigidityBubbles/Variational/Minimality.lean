module

public import RigidityBubbles.Variational.LogBound
public import RigidityBubbles.Variational.Basic
public import RigidityBubbles.Geometry.Circle
public import RigidityBubbles.Geometry.Rectifiable
public import RigidityBubbles.Potential.FiniteEnergy

/-! # Minimality of the disk up to the critical value

Proposition 5.6 (`prop:disk-minimiser-up-to-three`) for compact sets with
rectifiable Jordan boundary. The translated exterior map gives unit capacity,
and the equality case of Lemma 5.5 gives the disk perimeter. The finite-value
formula for the extended functional includes the zero Weber number.
-/

@[expose] public section

namespace RigidityBubbles

/-- The energy of any admissible translated unit disk is twice pi. -/
private theorem bubbleFunctional_eq_two_pi_of_disk (We : ℝ) (E : Set ℂ)
    (hE : JordanAreaAdmissible E) (hdisk : ∃ c : ℂ, E = Metric.closedBall c 1) :
    bubbleFunctional We E = ((2 * Real.pi : ℝ) : EReal) := by
  obtain ⟨hpos, hfin, hpfin, _⟩ := perimeter_capacity_estimate E hE
  have hp := (perimeter_capacity_log E hE).2.mpr hdisk
  have hc : (logCapacity E).toReal = 1 := by
    obtain ⟨a, rfl⟩ := hdisk
    let F : ExteriorMap (Metric.closedBall a 1) :=
      { φ := fun z => z + a
        c := 1
        β := Function.update (fun _ => (0 : ℂ)) 0 a
        analytic := by fun_prop
        bijective := by
          refine ⟨?_, ?_, ?_⟩
          · intro z hz
            simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using
              (show 1 < ‖z‖ from hz)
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
    simpa [F] using congrArg ENNReal.toReal hcap
  rw [hc, Real.log_one, mul_zero, sub_eq_zero] at hp
  rw [bubbleFunctional_eq_real_of_finite E We hpos hfin hpfin, hc, Real.log_one, mul_zero,
    sub_zero, hp]

/-- The closed unit disk has energy twice pi at every Weber number. -/
theorem bubbleFunctional_unitClosedDisk (We : ℝ) :
    bubbleFunctional We unitClosedDisk = ((2 * Real.pi : ℝ) : EReal) := by
  have hD : JordanAreaAdmissible unitClosedDisk := by
    refine ⟨unit_disk_admissible.1, ?_, unit_disk_admissible.2.2⟩
    rw [unitClosedDisk, frontier_closedBall _ (by norm_num), ← frontier_ball _ (by norm_num)]
    exact unitCircleDomain.frontier_rectifiable
  exact bubbleFunctional_eq_two_pi_of_disk We unitClosedDisk hD ⟨0, rfl⟩

/-- For `0 ≤ We ≤ 3`, the unit disk minimizes the functional, and equality
holds exactly for its translates among all admissible Jordan sets. -/
theorem disk_minimiser (We : ℝ) (hWe : 0 ≤ We) (hWe3 : We ≤ 3)
    (E : Set ℂ) (hE : JordanAreaAdmissible E) :
    bubbleFunctional We unitClosedDisk ≤ bubbleFunctional We E ∧
    (bubbleFunctional We E = bubbleFunctional We unitClosedDisk ↔
      ∃ c : ℂ, E = Metric.closedBall c 1) := by
  obtain ⟨hpos, hfin, hpfin, _⟩ := perimeter_capacity_estimate E hE
  obtain ⟨hper, heq⟩ := perimeter_capacity_log E hE
  have hlog : 0 ≤ Real.log (logCapacity E).toReal := by
    apply Real.log_nonneg
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp) (ne_of_lt hfin)).2 (one_le_capacity E hE)
  have hweight := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hWe3 Real.pi_pos.le) hlog
  have hreal : bubbleFunctional We E =
      (((deGiorgiPerimeter E).toReal - We * Real.pi *
        Real.log (logCapacity E).toReal : ℝ) : EReal) := by
    rcases hWe.eq_or_lt with hzero | _
    · subst We
      simp [bubbleFunctional, ennreal_toEReal_eq_toReal _ hpfin.ne]
    · exact bubbleFunctional_eq_real_of_finite E We hpos hfin hpfin
  rw [bubbleFunctional_unitClosedDisk]
  refine ⟨?_, ?_, bubbleFunctional_eq_two_pi_of_disk We E hE⟩
  · rw [hreal, EReal.coe_le_coe_iff]
    linarith
  · intro h
    rw [hreal, EReal.coe_eq_coe_iff] at h
    apply heq.mp
    linarith

#print axioms disk_minimiser

end RigidityBubbles
