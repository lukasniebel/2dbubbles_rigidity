module

public import RigidityBubbles.Geometry.PohozaevAnalytic

/-! # Holomorphic stress and its translated pole

The logarithmic far field fixes the coefficient of the simple pole of the
complex stress. Subtracting a pole at any fixed center leaves an error with
inverse-square decay.
-/

@[expose] public section

noncomputable section

open InnerProductSpace

namespace RigidityBubbles

/-- Harmonicity makes the complex stress holomorphic throughout the exterior. -/
theorem BubbleSolution.pohozaev_stress_analytic (b : BubbleSolution) :
    AnalyticOnNhd ℂ (pohozaevStress b) b.domain.exterior := by
  intro z hz
  have hp : AnalyticAt ℂ (pohozaevComplexPartial b.ψ) z := by
    exact HarmonicAt.analyticAt_complex_partial (b.harmonicAt_exterior hz)
  have hi : AnalyticAt ℂ (id : ℂ → ℂ) z := analyticAt_id
  with_unfolding_all exact hi.mul (hp.pow 2)

/-- The two real derivatives of the logarithmic norm away from zero. -/
private theorem pohozaev_fderiv_log_norm_coordinates {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ => Real.log ‖w‖) z 1 = z.re / Complex.normSq z ∧
    fderiv ℝ (fun w : ℂ => Real.log ‖w‖) z Complex.I = z.im / Complex.normSq z := by
  have hfun : (fun w : ℂ => Real.log ‖w‖) =
      (fun w : ℂ => (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2)) := by
    funext w
    rw [Real.log_pow]
    ring
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hd := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log hn).const_mul (1 / 2 : ℝ)).fderiv
  rw [hfun, hd]
  constructor <;>
    simp only [smul_apply, smul_eq_mul, two_smul,
      add_apply, innerSL_apply_apply, Complex.inner,
      Complex.normSq_eq_norm_sq, div_eq_mul_inv, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;>
    ring

/-- The complex partial of the logarithmic norm is the reciprocal. -/
private theorem pohozaev_complex_partial_log_norm {z : ℂ} (hz : z ≠ 0) :
    pohozaevComplexPartial (fun w : ℂ => Real.log ‖w‖) z = z⁻¹ := by
  obtain ⟨hre, him⟩ := pohozaev_fderiv_log_norm_coordinates hz
  rw [pohozaevComplexPartial, hre, him]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
      neg_zero, sub_zero, Complex.inv_re]
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re,
      zero_sub, Complex.inv_im, neg_div]

/-- A remainder of inverse-square size yields an inverse-square stress error. -/
private theorem pohozaev_stress_error_bound {z E : ℂ} {C : ℝ}
    (hz : 1 < ‖z‖) (hC : 0 ≤ C) (hE : ‖E‖ ≤ C / ‖z‖ ^ 2) :
    ‖2 * E + z * E ^ 2‖ ≤ (2 * C + C ^ 2) / ‖z‖ ^ 2 := by
  have hr : 0 < ‖z‖ := by linarith
  have hr2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hr
  have he : 0 ≤ ‖E‖ := norm_nonneg E
  have hbound : ‖E‖ * ‖z‖ ^ 2 ≤ C := (le_div_iff₀ hr2).mp hE
  have hsquare : 0 ≤ (C - ‖E‖ * ‖z‖ ^ 2) * (C + ‖E‖ * ‖z‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hC (mul_nonneg he (le_of_lt hr2)))
  have hpower : 0 ≤ ‖E‖ ^ 2 * (‖z‖ ^ 3 * (‖z‖ - 1)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (le_of_lt hr) _) (by linarith))
  have htri : ‖2 * E + z * E ^ 2‖ ≤ 2 * ‖E‖ + ‖z‖ * ‖E‖ ^ 2 := by
    have hn₁ : ‖(2 : ℂ) * E‖ = 2 * ‖E‖ := by
      rw [Complex.norm_mul, Complex.norm_two]
    have hn₂ : ‖z * E ^ 2‖ = ‖z‖ * ‖E‖ ^ 2 := by
      rw [Complex.norm_mul, Complex.norm_pow]
    calc
      ‖2 * E + z * E ^ 2‖ ≤ ‖(2 : ℂ) * E‖ + ‖z * E ^ 2‖ :=
        norm_add_le (2 * E) (z * E ^ 2)
      _ = 2 * ‖E‖ + ‖z‖ * ‖E‖ ^ 2 := by rw [hn₁, hn₂]
  calc
    ‖2 * E + z * E ^ 2‖ ≤ 2 * ‖E‖ + ‖z‖ * ‖E‖ ^ 2 := htri
    _ ≤ (2 * C + C ^ 2) / ‖z‖ ^ 2 := by
      apply (le_div_iff₀ hr2).2
      nlinarith only [hbound, hsquare, hpower]

/-- Translating the center of the reciprocal pole creates an inverse-square error. -/
private theorem pohozaev_shifted_pole_bound {p z : ℂ} (hz : 2 * ‖p‖ < ‖z‖) :
    ‖z⁻¹ - (z - p)⁻¹‖ ≤ (2 * ‖p‖) / ‖z‖ ^ 2 := by
  have hp : 0 ≤ ‖p‖ := norm_nonneg p
  have hzpos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hzpos)
  have htri := norm_sub_norm_le z p
  have hsub : ‖z‖ / 2 ≤ ‖z - p‖ := by linarith
  have hsubpos : 0 < ‖z - p‖ := by linarith
  have hsub0 : z - p ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hsubpos)
  have hid : z⁻¹ - (z - p)⁻¹ = -p / (z * (z - p)) := by
    field_simp
    ring
  rw [hid, norm_div, norm_neg, norm_mul]
  apply (div_le_div_iff₀ (mul_pos hzpos hsubpos) (sq_pos_of_pos hzpos)).2
  nlinarith [mul_nonneg hp (show 0 ≤ 2 * ‖z - p‖ - ‖z‖ by linarith)]

/-- The far field (2.1) `eq:far-field-derivatives` in complex form: the complex
partial derivative of the potential is `1 / z + O(|z|⁻²)`. -/
theorem BubbleSolution.pohozaev_partial_far_field (b : BubbleSolution) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevComplexPartial b.ψ z - z⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨C, R, hC, -, hdecay⟩ := b.pohozaev_remainder_partial_decay
  obtain ⟨S, -, hext⟩ := b.domain.exists_exterior_norm_bound
  refine ⟨C, max R (max S 1), hC, (le_max_right S 1).trans (le_max_right R _), ?_⟩
  intro z hz
  have hzR : R < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hzS : S < ‖z‖ := ((le_max_left S 1).trans (le_max_right R _)).trans_lt hz
  have hzpos : 0 < ‖z‖ :=
    zero_lt_one.trans (((le_max_right S 1).trans (le_max_right R _)).trans_lt hz)
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hψ : DifferentiableAt ℝ b.ψ z :=
    (b.ψ_C2.contDiffAt (b.domain.exterior_isOpen.mem_nhds (hext z hzS))).differentiableAt
      (by norm_num)
  have hlog : DifferentiableAt ℝ (fun w : ℂ => Real.log ‖w‖) z :=
    (differentiableAt_id.norm ℝ hz0).log hzpos.ne'
  have hsplit : pohozaevComplexPartial b.ψ z - z⁻¹ =
      pohozaevComplexPartial (fun w => b.ψ w - Real.log ‖w‖) z := by
    rw [← pohozaev_complex_partial_log_norm hz0]
    simp only [pohozaevComplexPartial, fderiv_fun_sub hψ hlog, sub_apply, Complex.ofReal_sub]
    ring
  rw [hsplit]
  exact hdecay z hzR

/-- The far field of the complex stress is `1 / z + O(|z|⁻²)`. -/
theorem BubbleSolution.pohozaev_stress_far_field (b : BubbleSolution) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevStress b z - z⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨C, R, hC, hR, hfar⟩ := b.pohozaev_partial_far_field
  refine ⟨2 * C + C ^ 2, R, by positivity, hR, fun z hz => ?_⟩
  have hz1 : 1 < ‖z‖ := hR.trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  have hid : pohozaevStress b z - z⁻¹ = 2 * (pohozaevComplexPartial b.ψ z - z⁻¹) +
      z * (pohozaevComplexPartial b.ψ z - z⁻¹) ^ 2 := by
    unfold pohozaevStress
    field_simp
    ring
  rw [hid]
  exact pohozaev_stress_error_bound hz1 hC (hfar z hz)

/-- The far field `1 / z + O(|z|⁻²)` is unchanged when the pole is moved to any
fixed point. -/
theorem pohozaev_far_field_shift {f : ℂ → ℂ} (p : ℂ)
    (hf : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ → ‖f z - z⁻¹‖ ≤ C / ‖z‖ ^ 2) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖f z - (z - p)⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨C, R, hC, hR, hfar⟩ := hf
  refine ⟨C + 2 * ‖p‖, max R (2 * ‖p‖), by positivity,
    zero_lt_one.trans_le (hR.trans (le_max_left _ _)), fun z hz => ?_⟩
  have hsum : f z - (z - p)⁻¹ = (f z - z⁻¹) + (z⁻¹ - (z - p)⁻¹) := by ring
  rw [hsum, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hfar z ((le_max_left _ _).trans_lt hz))
    (pohozaev_shifted_pole_bound ((le_max_right _ _).trans_lt hz)))

end RigidityBubbles
