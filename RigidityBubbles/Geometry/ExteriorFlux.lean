module

public import RigidityBubbles.Geometry.PohozaevBoundary
public import RigidityBubbles.Geometry.PohozaevContours
public import RigidityBubbles.Geometry.PohozaevPrimitive
public import RigidityBubbles.Geometry.PohozaevStress

/-! # Flux of the exterior potential

The first identities of Section 2. The far field (2.1)
`eq:far-field-derivatives` is stated for the radial derivative and the squared
gradient. The flux identity (2.2) `eq:fluxL1`, `∫_S ∂ₙψ dℋ¹ = 2π`, follows from
harmonicity and the far field.

The divergence theorem in the exterior is used in its complex form. For a
harmonic function the conjugate of the gradient is holomorphic, the imaginary
part of its line integral over a closed curve is the outward flux, and the
integral is the same for all curves around the bubble. The only contribution
of infinity is that of the pole `1 / z`, which is `2π`
(`JordanInterior.pohozaev_offset_flux_limit`). The same statement for the
Pohozaev field gives Lemma 2.2 in `Geometry.Pohozaev`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Gradient

namespace RigidityBubbles

/-- The far field (2.1) `eq:far-field-derivatives`: uniformly in the angle,
`∂ᵣψ = 1 / r + O(r⁻²)` and `|∇ψ|² = 1 / r² + O(r⁻³)`. -/
theorem BubbleSolution.far_field_derivatives (b : BubbleSolution) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ →
      |fderiv ℝ b.ψ z ((‖z‖⁻¹ : ℝ) • z) - 1 / ‖z‖| ≤ C / ‖z‖ ^ 2 ∧
      |‖∇ b.ψ z‖ ^ 2 - 1 / ‖z‖ ^ 2| ≤ C / ‖z‖ ^ 3 := by
  obtain ⟨C, R, hC, hR, hfar⟩ := b.pohozaev_partial_far_field
  refine ⟨2 * C + C ^ 2, R, by positivity, hR, fun z hz => ?_⟩
  have hr1 : 1 < ‖z‖ := hR.trans_lt hz
  have hr : 0 < ‖z‖ := zero_lt_one.trans hr1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hr
  let g := pohozaevComplexPartial b.ψ z
  have hE : ‖g - z⁻¹‖ ≤ C / ‖z‖ ^ 2 := hfar z hz
  constructor
  · have hv : (‖z‖⁻¹ : ℝ) • z = (‖z‖⁻¹ * z.re) • (1 : ℂ) + (‖z‖⁻¹ * z.im) • Complex.I := by
      apply Complex.ext <;> simp
    have hd : fderiv ℝ b.ψ z ((‖z‖⁻¹ : ℝ) • z) = ‖z‖⁻¹ * (z * g).re := by
      rw [hv, map_add, map_smul, map_smul]
      simp [g, pohozaevComplexPartial]
      ring
    have hid : fderiv ℝ b.ψ z ((‖z‖⁻¹ : ℝ) • z) - 1 / ‖z‖ =
        ‖z‖⁻¹ * (z * (g - z⁻¹)).re := by
      rw [hd, mul_sub, mul_inv_cancel₀ hz0, Complex.sub_re, Complex.one_re]
      ring
    calc
      _ = ‖z‖⁻¹ * |(z * (g - z⁻¹)).re| := by rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      _ ≤ ‖z‖⁻¹ * (‖z‖ * ‖g - z⁻¹‖) := by
        rw [← norm_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr hr.le)
      _ = ‖g - z⁻¹‖ := inv_mul_cancel_left₀ hr.ne' _
      _ ≤ C / ‖z‖ ^ 2 := hE
      _ ≤ _ := by gcongr; nlinarith
  · have hg : ‖∇ b.ψ z‖ = ‖g‖ := by
      rw [gradient_eq_star_pohozaevComplexPartial, norm_star]
    have hzinv : ‖z⁻¹‖ = 1 / ‖z‖ := by rw [norm_inv, one_div]
    have h₁ : |‖g‖ - 1 / ‖z‖| ≤ C / ‖z‖ ^ 2 := by
      rw [← hzinv]
      exact (abs_norm_sub_norm_le _ _).trans hE
    have hle : C / ‖z‖ ^ 2 ≤ C / ‖z‖ :=
      div_le_div_of_nonneg_left hC hr (by nlinarith)
    have h₂ : |‖g‖ + 1 / ‖z‖| ≤ (2 + C) / ‖z‖ := by
      rw [abs_of_nonneg (by positivity)]
      have := (abs_le.mp h₁).2
      rw [add_div, show (2 : ℝ) / ‖z‖ = 1 / ‖z‖ + 1 / ‖z‖ by ring]
      linarith
    calc
      _ = |‖g‖ - 1 / ‖z‖| * |‖g‖ + 1 / ‖z‖| := by
        rw [hg, ← abs_mul]
        congr 1
        ring
      _ ≤ (C / ‖z‖ ^ 2) * ((2 + C) / ‖z‖) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
      _ = _ := by
        field_simp

/-- The divergence theorem in the exterior, in complex form: a holomorphic
function with far field `1 / z + O(|z|⁻²)` has flux `2π` through the exterior
offsets, in the limit at the boundary. -/
theorem JordanInterior.pohozaev_offset_flux_limit (D : JordanInterior) {ρ : ℝ}
    (hρ : 0 < ρ) (hext : ∀ r ∈ Ioo (0 : ℝ) ρ, ∀ t, D.pohozaevOffset r t ∈ D.exterior)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D.exterior)
    (hfar : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ → ‖f z - z⁻¹‖ ≤ C / ‖z‖ ^ 2) :
    Tendsto (fun r => D.pohozaevLineIntegral r f) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
  obtain ⟨p, hp⟩ := D.interior_connected.nonempty
  obtain ⟨F, hF⟩ := D.pohozaev_primitive_sub_pole hp hf (pohozaev_far_field_shift p hfar)
  have hpole : ContinuousOn (fun z : ℂ => (z - p)⁻¹) D.exterior := by
    refine (continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz h => hz ?_
    rw [show z = p from sub_eq_zero.mp h]
    exact subset_closure hp
  have hwinding := D.pohozaev_offset_winding_limit hp
  rw [D.pohozaev_boundary_winding hp] at hwinding
  refine hwinding.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  exact (D.pohozaev_offset_integral_eq_of_primitive (hext r hr) hF hf.continuousOn hpole).symm

/-- The flux identity (2.2) `eq:fluxL1`: the normal derivative is integrable
over one period and integrates to `2π`. -/
theorem BubbleSolution.normal_flux (b : BubbleSolution) :
    IntervalIntegrable b.normalDerivative volume 0 b.domain.length ∧
      ∫ s in 0..b.domain.length, b.normalDerivative s = 2 * Real.pi := by
  obtain ⟨ρ, hρ, hext, ⟨C, hC, hbound⟩, htrace⟩ := b.pohozaev_offset_data
  have hg : AnalyticOnNhd ℂ (pohozaevComplexPartial b.ψ) b.domain.exterior := fun z hz =>
    HarmonicAt.analyticAt_complex_partial (b.harmonicAt_exterior hz)
  obtain ⟨hi, hlim⟩ := b.domain.pohozaev_offset_integral_limit hρ hext hg.continuousOn
    ⟨C, hC, fun r hr t _ => hbound r hr t⟩ htrace
  have heq (t : ℝ) : ((b.normalDerivative t : ℂ) * star (b.domain.normal t) *
      deriv b.domain.curve t).im = b.normalDerivative t := by
    rw [b.domain.deriv_curve_eq_I_mul_normal,
      show (b.normalDerivative t : ℂ) * star (b.domain.normal t) *
        (Complex.I * b.domain.normal t) = (b.normalDerivative t : ℂ) *
          (star (b.domain.normal t) * b.domain.normal t) * Complex.I by ring,
      Complex.star_def, Complex.conj_mul', b.domain.pohozaev_normal_norm]
    simp
  simp only [heq] at hi hlim
  exact ⟨hi, tendsto_nhds_unique hlim
    (b.domain.pohozaev_offset_flux_limit hρ hext hg b.pohozaev_partial_far_field)⟩

/-- The normal derivative is bounded almost everywhere. -/
theorem BubbleSolution.normalDerivative_bounded (b : BubbleSolution) :
    ∃ C : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), |b.normalDerivative t| ≤ C := by
  obtain ⟨ρ, hρ, -, ⟨C, -, hbound⟩, htrace⟩ := b.pohozaev_offset_data
  refine ⟨C, ?_⟩
  filter_upwards [htrace] with t ht
  have h : ‖(b.normalDerivative t : ℂ) * star (b.domain.normal t)‖ ≤ C := by
    refine le_of_tendsto ht.norm ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr using hbound r hr t
  rwa [norm_mul, norm_star, b.domain.pohozaev_normal_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h

/-- The squared normal derivative is integrable over one period. -/
theorem BubbleSolution.normal_flux_sq_integrable (b : BubbleSolution) :
    IntervalIntegrable (fun s => b.normalDerivative s ^ 2) volume 0 b.domain.length := by
  obtain ⟨C, hC⟩ := b.normalDerivative_bounded
  have h := b.normal_flux.1
  rw [intervalIntegrable_iff] at h ⊢
  simp only [pow_two]
  exact h.bdd_mul h.aestronglyMeasurable (ae_restrict_of_ae hC)

end RigidityBubbles
