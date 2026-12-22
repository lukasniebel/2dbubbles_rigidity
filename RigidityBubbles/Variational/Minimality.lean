module

public import RigidityBubbles.Variational.LogBound
public import RigidityBubbles.Variational.Basic
public import RigidityBubbles.Geometry.Circle
public import RigidityBubbles.Geometry.Rectifiable
public import RigidityBubbles.Potential.FiniteEnergy

/-! # Minimality of the disk up to the critical value

Proposition 5.6 (`prop:disk-minimiser-up-to-three`) for compact sets with
rectifiable Jordan boundary. As in the paper the functional is split as
`(P - 3π log c) + (3 - We) π log c`, where Lemma 5.5 bounds the first term and
Lemma 5.2 the second. The energy of a unit disk is computed directly from its
perimeter and capacity.
-/

@[expose] public section

namespace RigidityBubbles

/-- A closed unit disk has perimeter `2π` and capacity one, so its energy is `2π`
at every Weber number. -/
theorem bubbleFunctional_unit_disk (We : ℝ) (a : ℂ) :
    bubbleFunctional We (Metric.closedBall a 1) = ((2 * Real.pi : ℝ) : EReal) := by
  rw [bubbleFunctional_eq_real_of_finite _ We (by simp [logCapacity_unit_disk])
    (by simp [logCapacity_unit_disk])
    (by rw [deGiorgiPerimeter_unit_disk]; exact ENNReal.ofReal_lt_top),
    logCapacity_unit_disk, deGiorgiPerimeter_unit_disk, ENNReal.toReal_one, Real.log_one,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, mul_zero, sub_zero]

/-- The closed unit disk has energy twice pi at every Weber number. -/
theorem bubbleFunctional_unitClosedDisk (We : ℝ) :
    bubbleFunctional We unitClosedDisk = ((2 * Real.pi : ℝ) : EReal) :=
  bubbleFunctional_unit_disk We 0

/-- For `We ≤ 3`, in particular in the paper's range `0 ≤ We ≤ 3`, the unit disk
minimizes the functional, and equality holds exactly for its translates among all
admissible Jordan sets. The argument does not use the sign of `We`. -/
theorem disk_minimiser (We : ℝ) (hWe3 : We ≤ 3)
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
  have hrest : 0 ≤ (3 - We) * Real.pi * Real.log (logCapacity E).toReal :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hWe3) Real.pi_pos.le) hlog
  -- The decomposition `F = (P - 3π log c) + (3 - We) π log c` used in the paper.
  have hreal : bubbleFunctional We E =
      ((((deGiorgiPerimeter E).toReal - 3 * Real.pi * Real.log (logCapacity E).toReal) +
        (3 - We) * Real.pi * Real.log (logCapacity E).toReal : ℝ) : EReal) := by
    rw [bubbleFunctional_eq_real_of_finite E We hpos hfin hpfin]
    congr 1
    ring
  rw [bubbleFunctional_unitClosedDisk]
  refine ⟨?_, ?_, ?_⟩
  · rw [hreal, EReal.coe_le_coe_iff]
    linarith
  · intro h
    rw [hreal, EReal.coe_eq_coe_iff] at h
    apply heq.mp
    linarith
  · rintro ⟨a, rfl⟩
    exact bubbleFunctional_unit_disk We a

end RigidityBubbles
