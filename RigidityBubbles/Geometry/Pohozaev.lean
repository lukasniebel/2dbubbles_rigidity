module

public import RigidityBubbles.Geometry.PohozaevBoundary
public import RigidityBubbles.Geometry.PohozaevContours
public import RigidityBubbles.Geometry.PohozaevPrimitive
public import RigidityBubbles.Geometry.PohozaevStress
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Exterior Pohozaev identity

This module assembles `lem:pohozaev` (Lemma 2.2) using the holomorphic
Pohozaev stress and the arc-length boundary integral.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace RigidityBubbles

/-- Pointwise inner-boundary calculation for the two-dimensional Pohozaev field,
when the gradient has normal component `q` and the normal has unit length. -/
theorem pohozaev_normal_flux_algebra (x y nr ni q : ℝ) (hn : nr ^ 2 + ni ^ 2 = 1) :
    (((x * (q * nr) + y * (q * ni)) * (q * nr) -
        ((q * nr) ^ 2 + (q * ni) ^ 2) / 2 * x) * (-nr) +
      ((x * (q * nr) + y * (q * ni)) * (q * ni) -
        ((q * nr) ^ 2 + (q * ni) ^ 2) / 2 * y) * (-ni)) =
      -(x * nr + y * ni) * q ^ 2 / 2 := by
  linear_combination -(q ^ 2 * (x * nr + y * ni) / 2) * hn

/-- Lemma 2.2 (`lem:pohozaev`): the exterior Pohozaev boundary integral is `2π`. -/
theorem pohozaev_identity (b : BubbleSolution) :
    boundaryFluxIntegral b = 2 * Real.pi := by
  obtain ⟨p, hp⟩ := b.domain.interior_connected.nonempty
  obtain ⟨ρ, hρ, hin, hout⟩ := b.domain.pohozaev_tangent_disks
  have hext := b.domain.pohozaev_offset_exterior hout
  have hbarrier := b.pohozaev_log_barrier hρ hin
  have hbound := b.pohozaev_offset_partial_bound hout hbarrier pohozaev_harmonic_disk_partial_bound
  have htrace := b.pohozaev_offset_partial_trace hρ hout hbarrier pohozaev_halfPlane_deriv
  have hboundary := (b.pohozaev_offset_stress_limit hρ hext hbound htrace).2
  have hfirst := b.pohozaev_remainder_partial_bound pohozaev_harmonic_disk_partial_bound
  have hdecay := b.pohozaev_remainder_partial_decay hfirst
  have hstress := b.pohozaev_stress_analytic
  obtain ⟨F, hF⟩ := b.pohozaev_stress_primitive hp hstress (b.pohozaev_stress_sub_pole_bound hdecay)
  have hsub : Continuous (fun z : ℂ => z - p) := continuous_id.sub continuous_const
  have hpole : ContinuousOn (fun z : ℂ => (z - p)⁻¹) b.domain.exterior := by
    refine hsub.continuousOn.inv₀ ?_
    intro z hz h
    have hzp := sub_eq_zero.mp h
    apply hz
    rw [hzp]
    exact subset_closure hp
  have heq : (fun r => b.domain.pohozaevLineIntegral r (pohozaevStress b)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r => b.domain.pohozaevLineIntegral r (fun z => (z - p)⁻¹)) := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact b.domain.pohozaev_offset_integral_eq_of_primitive (hext r hr) hF hstress.continuousOn hpole
  have hwinding := b.domain.pohozaev_offset_winding_limit hp
  rw [b.domain.pohozaev_boundary_winding hp] at hwinding
  exact tendsto_nhds_unique hboundary ((Filter.tendsto_congr' heq).2 hwinding)

end RigidityBubbles

#print axioms RigidityBubbles.pohozaev_identity
