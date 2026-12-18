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

/-- The complex stress has the same leading term as a simple pole centered at
any fixed interior point. -/
theorem BubbleSolution.pohozaev_stress_sub_pole_bound (b : BubbleSolution) {p : ℂ}
    (hdecay : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevComplexPartial (fun w => b.ψ w - Real.log ‖w‖) z‖ ≤ C / ‖z‖ ^ 2) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevStress b z - (z - p)⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨C, R, hC, hR, hdecay⟩ := hdecay
  obtain ⟨S, _, hext⟩ := b.domain.exists_exterior_norm_bound
  let T := max R (max S (max 1 (2 * ‖p‖)))
  have hT : 0 < T := hR.trans_le (le_max_left _ _)
  have hsplit (z : ℂ) (hz : T < ‖z‖) :
      pohozaevComplexPartial b.ψ z = z⁻¹ +
        pohozaevComplexPartial (fun w => b.ψ w - Real.log ‖w‖) z := by
    have hzR : S < ‖z‖ := by
      dsimp [T] at hz
      exact lt_of_le_of_lt (le_trans (le_max_left S _) (le_max_right R _)) hz
    have hzext : z ∈ b.domain.exterior := hext z hzR
    have hzpos : 0 < ‖z‖ := hT.trans hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hzpos)
    have hψ : DifferentiableAt ℝ b.ψ z :=
      (b.ψ_C2.contDiffAt (b.domain.exterior_isOpen.mem_nhds hzext)).differentiableAt (by norm_num)
    have hlog : DifferentiableAt ℝ (fun w : ℂ => Real.log ‖w‖) z := by
      exact (differentiableAt_id.norm ℝ hz0).log (ne_of_gt hzpos)
    rw [← pohozaev_complex_partial_log_norm hz0]
    simp only [pohozaevComplexPartial, fderiv_fun_sub hψ hlog, sub_apply, Complex.ofReal_sub]
    ring
  have hstress (z : ℂ) (hz : T < ‖z‖) :
      ‖pohozaevStress b z - z⁻¹‖ ≤ (2 * C + C ^ 2) / ‖z‖ ^ 2 := by
    have hzR : R < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hz
    have hzlarge : 1 < ‖z‖ := by
      dsimp [T] at hz
      exact lt_of_le_of_lt (le_trans (le_max_left 1 (2 * ‖p‖))
        (le_trans (le_max_right S _) (le_max_right R _))) hz
    have hzpos : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hzpos)
    let E := pohozaevComplexPartial (fun w => b.ψ w - Real.log ‖w‖) z
    have hE : ‖E‖ ≤ C / ‖z‖ ^ 2 := hdecay z hzR
    have hid : pohozaevStress b z - z⁻¹ = 2 * E + z * E ^ 2 := by
      unfold pohozaevStress
      rw [hsplit z hz]
      dsimp [E]
      field_simp
      ring
    rw [hid]
    exact pohozaev_stress_error_bound hzlarge hC hE
  have hpole (z : ℂ) (hz : T < ‖z‖) :
      ‖z⁻¹ - (z - p)⁻¹‖ ≤ (2 * ‖p‖) / ‖z‖ ^ 2 := by
    have hzlarge : 2 * ‖p‖ < ‖z‖ := by
      dsimp [T] at hz
      exact lt_of_le_of_lt (le_trans (le_max_right 1 (2 * ‖p‖))
        (le_trans (le_max_right S _) (le_max_right R _))) hz
    exact pohozaev_shifted_pole_bound hzlarge
  refine ⟨2 * C + C ^ 2 + 2 * ‖p‖, T, ?_, hT, ?_⟩
  · positivity
  · intro z hz
    have htriangle := norm_add_le (pohozaevStress b z - z⁻¹) (z⁻¹ - (z - p)⁻¹)
    have hsum : pohozaevStress b z - (z - p)⁻¹ =
        (pohozaevStress b z - z⁻¹) + (z⁻¹ - (z - p)⁻¹) := by ring
    rw [hsum]
    calc
      _ ≤ ‖pohozaevStress b z - z⁻¹‖ + ‖z⁻¹ - (z - p)⁻¹‖ := htriangle
      _ ≤ (2 * C + C ^ 2) / ‖z‖ ^ 2 + (2 * ‖p‖) / ‖z‖ ^ 2 :=
        add_le_add (hstress z hz) (hpole z hz)
      _ = _ := by ring

#print axioms BubbleSolution.pohozaev_stress_analytic
#print axioms pohozaev_fderiv_log_norm_coordinates
#print axioms pohozaev_stress_error_bound
#print axioms BubbleSolution.pohozaev_stress_sub_pole_bound

end RigidityBubbles
