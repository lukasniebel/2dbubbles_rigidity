module

public import RigidityBubbles.Main
public import RigidityBubbles.Geometry.TangentDisks
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Closed curves of constant curvature

A Jordan curve of constant signed curvature is a circle. This is the case
`We = 0` in the proof of Proposition 2.1 (`prop:globalWe2`), where the jump
condition reads `κ = λ`.

By the Frenet formula `γ'' = -κ n` the unit normal solves `n' = i κ n`, so it
rotates with constant speed. For `κ = 0` the curve is a line, which is not
closed. For `κ ≠ 0` the point `γ - n / κ` is constant and the curve covers the
circle of radius `1 / |κ|` around it.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RigidityBubbles

/-- Along a curve of constant curvature the normal rotates with constant speed. -/
theorem JordanInterior.normal_eq_of_constant_curvature (D : JordanInterior) {κ : ℝ}
    (hκ : ∀ᵐ t ∂(volume : Measure ℝ),
      HasDerivAt (deriv D.curve) (-(κ : ℂ) * D.normal t) t) (t : ℝ) :
    D.normal t = D.normal 0 * Complex.exp ((κ * t : ℝ) * Complex.I) := by
  let e : ℝ → ℂ := fun s => Complex.exp ((-(κ * s) : ℝ) * Complex.I)
  have he (s : ℝ) : HasDerivAt e (e s * (-κ * Complex.I)) s := by
    have h := ((((hasDerivAt_id' s).const_mul κ).neg).ofReal_comp.mul_const Complex.I).cexp
    simpa [e] using h
  obtain ⟨K, hK, hLip⟩ := D.pohozaev_normal_lipschitz
  have hn : LipschitzWith K.toNNReal D.normal := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal K hK] using hLip x y
  have hec : ContDiff ℝ 1 e :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).neg).mul
      contDiff_const).cexp
  have hac : AbsolutelyContinuousOnInterval (fun s => D.normal s • e s) 0 t :=
    hn.lipschitzOnWith.absolutelyContinuousOnInterval.fun_smul
      hec.contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hκ] with s hs _
    have hns : HasDerivAt D.normal (-(Complex.I * (-(κ : ℂ) * D.normal s))) s :=
      (hs.const_mul Complex.I).neg
    refine (hns.mul (he s)).congr_deriv ?_
    ring)
  have h := (hC t right_mem_uIcc).trans (hC 0 left_mem_uIcc).symm
  have hinv : e t * Complex.exp ((κ * t : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  simp only [smul_eq_mul] at h
  calc
    D.normal t = D.normal t * e t * Complex.exp ((κ * t : ℝ) * Complex.I) := by
      rw [mul_assoc, hinv, mul_one]
    _ = _ := by
      rw [h, show e 0 = 1 by simp [e], mul_one]

/-- A Jordan curve of constant signed curvature is a circle. -/
theorem JordanInterior.isCircle_of_constant_curvature (D : JordanInterior) {κ : ℝ}
    (hκ : ∀ᵐ t ∂(volume : Measure ℝ),
      HasDerivAt (deriv D.curve) (-(κ : ℂ) * D.normal t) t) :
    IsCircle (range D.curve) := by
  have hnormal := D.normal_eq_of_constant_curvature hκ
  have hcurve (t : ℝ) : HasDerivAt D.curve (Complex.I * D.normal t) t := by
    have h := (D.curve_C1.differentiable_one t).hasDerivAt
    refine h.congr_deriv ?_
    rw [JordanInterior.normal, mul_neg, ← mul_assoc, Complex.I_mul_I]
    ring
  have hn0 : ‖D.normal 0‖ = 1 := D.pohozaev_normal_norm 0
  have hne : D.normal 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn0]; exact one_ne_zero)
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    have hconst (t : ℝ) : D.normal t = D.normal 0 := by simpa using hnormal t
    have hline : ∀ t, D.curve t - (t : ℂ) * (Complex.I * D.normal 0) =
        D.curve 0 - ((0 : ℝ) : ℂ) * (Complex.I * D.normal 0) := by
      intro t
      refine is_const_of_deriv_eq_zero (f := fun t : ℝ =>
        D.curve t - (t : ℂ) * (Complex.I * D.normal 0)) (fun s => ?_) (fun s => ?_) t 0
      · exact ((hcurve s).sub ((hasDerivAt_id' s).ofReal_comp.mul_const _)).differentiableAt
      · refine ((hcurve s).sub ((hasDerivAt_id' s).ofReal_comp.mul_const _)).deriv.trans ?_
        simp [hconst s]
    have h := hline D.length
    have hp := D.periodic 0
    rw [zero_add] at hp
    rw [hp] at h
    have hz : (D.length : ℂ) * (Complex.I * D.normal 0) = 0 := by simpa using h
    simp [D.length_pos.ne', hne] at hz
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0
  let c := D.curve 0 - D.normal 0 / κ
  have hcenter (t : ℝ) : D.curve t = c + D.normal t / κ := by
    have hnd (s : ℝ) : HasDerivAt D.normal (D.normal s * (κ * Complex.I)) s := by
      have h := ((((hasDerivAt_id' s).const_mul κ).ofReal_comp.mul_const
        Complex.I).cexp).const_mul (D.normal 0)
      rw [show D.normal = fun s => D.normal 0 * Complex.exp ((κ * s : ℝ) * Complex.I) from
        funext hnormal]
      refine h.congr_deriv ?_
      simp only [mul_one]
      ring
    have hd (s : ℝ) : HasDerivAt (fun s => D.curve s - D.normal s / κ) 0 s := by
      refine ((hcurve s).sub ((hnd s).div_const (κ : ℂ))).congr_deriv ?_
      field_simp
      ring
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    have h' : D.curve t - D.normal t / κ = c := h
    rw [← h', sub_add_cancel]
  refine ⟨c, |κ|⁻¹, inv_pos.mpr (abs_pos.mpr hκ0), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [mem_sphere_iff_norm, hcenter t, add_sub_cancel_left, norm_div,
      D.pohozaev_normal_norm, Complex.norm_real, Real.norm_eq_abs, one_div]
  · intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hunit : ‖(κ : ℂ) * (w - c) / D.normal 0‖ = 1 := by
      rw [norm_div, norm_mul, hw, hn0, Complex.norm_real, Real.norm_eq_abs,
        mul_inv_cancel₀ (abs_pos.mpr hκ0).ne', div_one]
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hunit
    refine ⟨θ / κ, ?_⟩
    rw [hcenter, hnormal, mul_div_cancel₀ θ hκ0, hθ]
    field_simp
    ring

end RigidityBubbles
