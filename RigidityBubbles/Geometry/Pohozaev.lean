module

public import RigidityBubbles.Geometry.ExteriorFlux

/-!
# Exterior Pohozaev identity

Lemma 2.2 (`lem:pohozaev`). The Pohozaev field (2.4) of the potential is
divergence free in the exterior by (2.5). Its flux through the boundary is
`½ ∫ (x · n) (∂ₙψ)²` and its flux at infinity is `π`. Both sides are computed
for `2 X`, whose conjugate is the holomorphic stress `z (∂ψ)²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module

namespace RigidityBubbles

/-- The Pohozaev field of the potential is divergence free in the exterior. -/
theorem BubbleSolution.pohozaev_field_divergence_eq_zero (b : BubbleSolution) {z : ℂ}
    (hz : z ∈ b.domain.exterior) : vectorDivergence (pohozaevField b.ψ) z = 0 :=
  RigidityBubbles.pohozaev_field_divergence_eq_zero Complex.finrank_real_complex
    (b.harmonicAt_exterior hz).1 (b.harmonicAt_exterior hz).2.self_of_nhds

/-- Lemma 2.2 (`lem:pohozaev`) with the integrability of the boundary
integrand. -/
theorem BubbleSolution.pohozaev_flux (b : BubbleSolution) :
    IntervalIntegrable (fun t =>
      planarDot (b.domain.curve t) (b.domain.normal t) * (b.normalDerivative t)^2)
      volume 0 b.domain.length ∧
    boundaryFluxIntegral b = 2 * Real.pi := by
  obtain ⟨ρ, hρ, hext, hbound, htrace⟩ := b.pohozaev_offset_data
  obtain ⟨hi, hlim⟩ := b.pohozaev_offset_stress_limit hρ hext hbound htrace
  exact ⟨hi, tendsto_nhds_unique hlim (b.domain.pohozaev_offset_flux_limit hρ hext
    b.pohozaev_stress_analytic b.pohozaev_stress_far_field)⟩

/-- Lemma 2.2 (`lem:pohozaev`): `∫_S (x · n) (∂ₙψ)² dℋ¹ = 2π`. -/
theorem pohozaev_identity (b : BubbleSolution) :
    boundaryFluxIntegral b = 2 * Real.pi :=
  b.pohozaev_flux.2

end RigidityBubbles
