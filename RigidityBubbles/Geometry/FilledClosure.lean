module

public import RigidityBubbles.Geometry.Rectifiable
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Filled closure of a bubble interior

The outward-ray condition excludes boundary points from the interior of the
closure. Consequently the original open interior is regular open, and its
closure has the same boundary; no Jordan separation theorem is used.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace RigidityBubbles

/-- Boundary points cannot be interior points of the closure: an outward
normal ray enters the complement at arbitrarily small positive distances. -/
theorem JordanInterior.frontier_not_mem_interior_closure (D : JordanInterior)
    {z : ℂ} (hz : z ∈ frontier D.interior) : z ∉ _root_.interior (closure D.interior) := by
  intro hzint
  obtain ⟨t, rfl⟩ := D.boundary_eq ▸ hz
  obtain ⟨ε, hε, hout⟩ := D.outward t
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hzint)
  let r : ℝ := min ε δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := by dsimp [r]; have := min_le_left ε δ; linarith
  have hrd : r < δ := by dsimp [r]; have := min_le_right ε δ; linarith
  have hn : ‖-(Complex.I * deriv D.curve t)‖ = 1 := by
    simp [D.unit_speed]
  have hmem : D.curve t + (r : ℂ) * (-(Complex.I * deriv D.curve t)) ∈
      Metric.ball (D.curve t) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, hn, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact hrd
  exact hout r hr hre (interior_subset (hball hmem))

/-- The interior of the closure is the original open interior. -/
theorem JordanInterior.interior_closure_eq (D : JordanInterior) :
    _root_.interior (closure D.interior) = D.interior := by
  apply Subset.antisymm
  · intro z hz
    have hcl : z ∈ closure D.interior := interior_subset hz
    have hnot : z ∉ frontier D.interior := fun h => D.frontier_not_mem_interior_closure h hz
    have : z ∈ closure D.interior \ frontier D.interior := ⟨hcl, hnot⟩
    rwa [closure_sdiff_frontier, D.interior_open.interior_eq] at this
  · exact D.interior_open.subset_interior_closure

/-- The closure is a filled compact set with rectifiable Jordan boundary. -/
theorem JordanInterior.filled_rectifiable_closure (D : JordanInterior) :
    FilledRectifiableJordanSet (closure D.interior) := by
  have hb : Bornology.IsBounded D.interior := isBounded_iff_forall_norm_le.mpr D.interior_bounded
  have hfront : frontier (closure D.interior) = frontier D.interior := by
    change closure (closure D.interior) \ _root_.interior (closure D.interior) =
      closure D.interior \ _root_.interior D.interior
    rw [closure_closure, D.interior_closure_eq, D.interior_open.interior_eq]
  refine ⟨hb.isCompact_closure, ?_, ?_, ?_⟩
  · rw [D.interior_closure_eq]
  · rw [D.interior_closure_eq]
    exact D.interior_connected
  · rw [hfront]
    exact D.frontier_rectifiable

#print axioms JordanInterior.filled_rectifiable_closure

end RigidityBubbles
