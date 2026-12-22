module

public import RigidityBubbles.Variational.EllipseExpansion

/-! # Ellipses above the variational threshold

Proposition 5.7 (`prop:localvar`). The expansion
`F(E_t) - F(E_0) = -(π / 2) (We - 3) t² + O(t⁴)` from
`ellipse_energy_expansion` makes the energy of `E_t` smaller than that of the unit
disk for all sufficiently small nonzero `t` once `We > 3`.
-/

@[expose] public section

open Asymptotics
open scoped Topology

namespace RigidityBubbles

/-- For Weber number above three, sufficiently small nonzero deformations
lower the energy of the disk (Proposition 5.7, `prop:localvar`). -/
theorem ellipse_lowers_energy (We : ℝ) (h : 3 < We) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| < δ →
      bubbleFunctional We (ellipse t) < bubbleFunctional We unitClosedDisk := by
  have hκ : 0 < Real.pi / 2 * (We - 3) := mul_pos (half_pos Real.pi_pos) (sub_pos.mpr h)
  have hsmall : (fun t : ℝ => t ^ 4) =o[𝓝 0] (fun t => t ^ 2) :=
    isLittleO_pow_pow (by norm_num)
  have hrem := ((ellipse_energy_expansion We).trans_isLittleO hsmall).bound (half_pos hκ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hrem
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have hb := hball (y := t) (by simpa [Real.dist_eq] using htδ)
  have ht2 : 0 < t ^ 2 := by
    rw [← sq_abs]
    exact pow_pos ht 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht2] at hb
  have hupper := (abs_le.mp hb).2
  rw [bubbleFunctional_ellipse, bubbleFunctional_unitClosedDisk, EReal.coe_lt_coe_iff]
  rw [bubbleFunctional_ellipse, bubbleFunctional_unitClosedDisk, EReal.toReal_coe,
    EReal.toReal_coe] at hupper
  have hpos := mul_pos (half_pos hκ) ht2
  linarith

end RigidityBubbles
