module

public import RigidityBubbles.Variational.Admissible
public import RigidityBubbles.Geometry.Circle
public import RigidityBubbles.Geometry.Rectifiable
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Rectifiable boundaries of planar convex bodies

For Theorem 1.2 (`thm:exact-threshold`), the paper invokes rectifiability
of compact planar convex sets with positive area.
`ConvexAdmissible.toJordanAreaAdmissible` transports the unit circle by
the gauge homeomorphism of a translated convex body. Its restriction to the
circle is Lipschitz, so the frontier has finite length.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The radial gauge map to a convex body is Lipschitz on the unit circle. -/
private theorem lipschitzOn_unit_frontier_gauge {S : Set ℂ} (hc : Convex ℝ S)
    (h0 : S ∈ 𝓝 0) (hb : Bornology.IsVonNBounded ℝ S) :
    ∃ K, LipschitzOnWith K (gaugeRescale unitClosedDisk S) (frontier unitClosedDisk) := by
  have hD0 : unitClosedDisk ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds _ zero_lt_one
  obtain ⟨K, hK⟩ := unit_disk_admissible.2.1.lipschitz_gauge hD0
  obtain ⟨L, hL⟩ := hc.lipschitz_gauge h0
  let g : ℂ → ℝ × ℝ × ℂ := fun z => (gauge unitClosedDisk z, gauge S z, z)
  have hg : LipschitzWith (max K (max L 1)) g :=
    hK.prodMk (hL.prodMk LipschitzWith.id)
  let f : ℝ × ℝ × ℂ → ℂ := fun q => (q.1 / q.2.1) • q.2.2
  have hf : LocallyLipschitzOn (g '' frontier unitClosedDisk) f := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz.2 (mem_interior_iff_mem_nhds.mpr hD0)
    have hne : (g z).2.1 ≠ 0 := ((gauge_pos (absorbent_nhds_zero h0) hb).2 hz0).ne'
    have hdiff : ContDiffAt ℝ 1 f (g z) := by
      unfold f
      fun_prop (disch := exact hne)
    obtain ⟨C, t, ht, hlip⟩ := hdiff.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  have hcompact : IsCompact (frontier unitClosedDisk) := by
    rw [unitClosedDisk, frontier_closedBall _ (by norm_num)]
    exact isCompact_sphere _ _
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact (hcompact.image hg.continuous)
  exact ⟨_, hC.comp hg.lipschitzOnWith (Set.mapsTo_image g _)⟩

/-- Moving an interior point to zero and rescaling gives a homeomorphism from
the disk to the body, Lipschitz on the circle. -/
private theorem convex_disk_homeomorph {E : Set ℂ} (hE : ConvexAdmissible E) :
    ∃ T : ℂ ≃ₜ ℂ, T '' unitClosedDisk = E ∧
      ∃ K, LipschitzOnWith K T (frontier unitClosedDisk) := by
  have harea : volume (interior E) ≠ 0 := by
    rw [measure_interior_of_null_frontier (hE.2.1.addHaar_frontier volume), hE.2.2]
    exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  obtain ⟨p, hp⟩ := nonempty_of_measure_ne_zero harea
  let S := (fun z => -p + z) '' E
  have hc : Convex ℝ S := hE.2.1.translate (-p)
  have h0 : S ∈ 𝓝 (0 : ℂ) := by
    apply mem_interior_iff_mem_nhds.mp
    change (0 : ℂ) ∈ interior (Homeomorph.addLeft (-p) '' E)
    rw [← Homeomorph.image_interior]
    exact ⟨p, hp, neg_add_cancel p⟩
  have hcompact : IsCompact S := hE.1.image (by fun_prop)
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ hcompact.isBounded
  have hD0 : unitClosedDisk ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds _ zero_lt_one
  have hDb := NormedSpace.isVonNBounded_of_isBounded ℝ unit_disk_admissible.1.isBounded
  let T := gaugeRescaleHomeomorph unitClosedDisk S unit_disk_admissible.2.1 hD0 hDb hc h0 hb
  have hT : T '' unitClosedDisk = S := by
    simpa only [unit_disk_admissible.1.isClosed.closure_eq, hcompact.isClosed.closure_eq] using
      image_gaugeRescaleHomeomorph_closure unit_disk_admissible.2.1 hD0 hDb hc h0 hb
  refine ⟨T.trans (Homeomorph.addLeft p), ?_, ?_⟩
  · change ((fun z => p + z) ∘ T) '' unitClosedDisk = E
    rw [Set.image_comp, hT]
    simp only [S, Set.image_image, add_neg_cancel_left, Set.image_id']
  · obtain ⟨K, hK⟩ := lipschitzOn_unit_frontier_gauge hc h0 hb
    exact ⟨_, (IsometryEquiv.addLeft p).isometry.lipschitzWith.comp_lipschitzOnWith hK⟩

/-- Every compact convex set of area pi has a rectifiable Jordan boundary. -/
theorem ConvexAdmissible.toJordanAreaAdmissible {E : Set ℂ} (hE : ConvexAdmissible E) :
    JordanAreaAdmissible E := by
  obtain ⟨T, hT, K, hK⟩ := convex_disk_homeomorph hE
  have hD : RectifiableJordanBoundary (frontier unitClosedDisk) := by
    rw [unitClosedDisk, frontier_closedBall _ (by norm_num), ← frontier_ball _ (by norm_num)]
    exact unitCircleDomain.frontier_rectifiable
  refine ⟨hE.1, ?_, hE.2.2⟩
  rw [← hT, ← T.image_frontier]
  obtain ⟨⟨γ, hγ, hperiod, hinj, hrange⟩, hlen⟩ := hD
  refine ⟨⟨T ∘ γ, T.continuous.comp hγ, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    simp only [Function.comp_apply, hperiod]
  · intro x hx y hy hxy
    exact hinj hx hy (T.injective hxy)
  · rw [Set.range_comp, hrange]
  · apply lt_of_le_of_lt (hK.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1))
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hlen

#print axioms ConvexAdmissible.toJordanAreaAdmissible

end RigidityBubbles
