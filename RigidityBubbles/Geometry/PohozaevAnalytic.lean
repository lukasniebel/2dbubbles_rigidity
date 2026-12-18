module

public import RigidityBubbles.Geometry.PohozaevProof
public import RigidityBubbles.Conformal.Exterior
public import RigidityBubbles.Geometry.FilledClosure
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Holomorphic stress and its pole at infinity

The complex stress is holomorphic on the exterior. Subtracting its simple
pole gives a differential with a primitive, using inversion and a disk map.
-/

@[expose] public section

noncomputable section

open Set InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- Complex encoding of the two real partial derivatives of a potential. -/
def pohozaevComplexPartial (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) - Complex.I * (fderiv ℝ u z Complex.I : ℂ)

/-- Complex partial of the real part of a holomorphic function, for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_complex_partial_of_analytic_real_part
    (u : ℂ → ℝ) (A : ℂ → ℂ) (w : ℂ)
    (hA : DifferentiableAt ℂ A w)
    (hu : u =ᶠ[𝓝 w] fun z => (A z).re) :
    pohozaevComplexPartial u w = deriv A w := by
  have hAReal : DifferentiableAt ℝ A w :=
    hA.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ)
  have he : u =ᶠ[𝓝 w] (Complex.reCLM ∘ A) := hu
  have hpartial (v : ℂ) : fderiv ℝ u w v = (deriv A w * v).re := by
    rw [he.fderiv_eq (𝕜 := ℝ),
      fderiv_comp w Complex.reCLM.differentiableAt hAReal,
      ContinuousLinearMap.fderiv, hA.fderiv_restrictScalars (𝕜 := ℝ)]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply,
      fderiv_eq_deriv_mul]
  rw [pohozaevComplexPartial, hpartial 1, hpartial Complex.I, mul_one, Complex.mul_I_re]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add, neg_neg]

#print axioms rigidity_complex_partial_of_analytic_real_part

/-- Twice the conjugate of the planar Pohozaev field in complex coordinates. -/
def pohozaevStress (b : BubbleSolution) (z : ℂ) : ℂ :=
  z * pohozaevComplexPartial b.ψ z ^ 2

/-- A function vanishing throughout an open disk has zero complex partial at
its center. This covers the zero-bound case of the disk estimate. -/
theorem pohozaevComplexPartial_eq_zero_of_zero_on_disk (u : ℂ → ℝ)
    {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ∀ w ∈ Metric.ball z R, u w = 0) : pohozaevComplexPartial u z = 0 := by
  have he : u =ᶠ[nhds z] (fun _ : ℂ => (0 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds z hR] with w hw
    exact hu w hw
  have hd : fderiv ℝ u z = 0 := by
    simpa using he.fderiv_eq (𝕜 := ℝ)
  simp [pohozaevComplexPartial, hd]

/-- A bounded harmonic function with positive bound has an analytic primitive
whose real part is normalized to have absolute value at most one. -/
theorem pohozaev_normalized_harmonic_primitive (u : ℂ → ℝ) {z : ℂ} {R M : ℝ}
    (hM : 0 < M) (hu : HarmonicOnNhd u (Metric.ball z R))
    (hbound : ∀ w ∈ Metric.ball z R, |u w| ≤ M) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (Metric.ball z R) ∧
      (∀ w ∈ Metric.ball z R, (A w).re = u w / M) ∧
      ∀ w ∈ Metric.ball z R, |(A w).re| ≤ 1 := by
  have hscaled : HarmonicOnNhd (M⁻¹ • u) (Metric.ball z R) := hu.const_smul
  obtain ⟨A, hA, hreal⟩ := hscaled.exists_analyticOnNhd_ball_re_eq
  refine ⟨A, hA, ?_, ?_⟩
  · intro w hw
    simpa [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hreal hw
  · intro w hw
    have he : (A w).re = u w / M := by
      simpa [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hreal hw
    rw [he, abs_div, abs_of_pos hM]
    exact (div_le_one₀ hM).2 (hbound w hw)

/-- A bounded harmonic function has a quantitative derivative estimate at the
center of a disk. The same estimate applies at large radii and near the boundary. -/
theorem pohozaev_harmonic_disk_partial_bound (u : ℂ → ℝ) {z : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hu : HarmonicOnNhd u (Metric.ball z R))
    (hbound : ∀ w ∈ Metric.ball z R, |u w| ≤ M) :
    ‖pohozaevComplexPartial u z‖ ≤ (2 * Real.exp 2) * M / R := by
  by_cases hM0 : M = 0
  · subst M
    have hzero : ∀ w ∈ Metric.ball z R, u w = 0 := by
      intro w hw
      have hw' := abs_le.mp (hbound w hw)
      linarith [hw'.1, hw'.2]
    rw [pohozaevComplexPartial_eq_zero_of_zero_on_disk u hR hzero]
    simp
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    obtain ⟨A, hA, hreal, hbounded⟩ :=
      pohozaev_normalized_harmonic_primitive u hMpos hu hbound
    have hz : z ∈ Metric.ball z R := Metric.mem_ball_self hR
    have hAz : DifferentiableAt ℂ A z := (hA z hz).differentiableAt
    have hAzReal : DifferentiableAt ℝ A z :=
      hAz.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ)
    have hrealDiff : DifferentiableAt ℝ (Complex.reCLM ∘ A) z :=
      Complex.reCLM.differentiableAt.comp z hAzReal
    have he : u =ᶠ[nhds z] (M • (Complex.reCLM ∘ A)) := by
      filter_upwards [Metric.ball_mem_nhds z hR] with w hw
      change u w = M * (A w).re
      rw [hreal w hw, mul_div_cancel₀ _ hM0]
    have hpartial (v : ℂ) : fderiv ℝ u z v = M * (deriv A z * v).re := by
      rw [he.fderiv_eq (𝕜 := ℝ), fderiv_const_smul hrealDiff M,
        fderiv_comp z Complex.reCLM.differentiableAt hAzReal,
        ContinuousLinearMap.fderiv, hAz.fderiv_restrictScalars (𝕜 := ℝ)]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, smul_eq_mul,
        fderiv_eq_deriv_mul]
    have hgradient : pohozaevComplexPartial u z = (M : ℂ) * deriv A z := by
      rw [pohozaevComplexPartial, hpartial 1, hpartial Complex.I, mul_one, Complex.mul_I_re]
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add, add_zero, mul_neg, neg_neg]
      ring
    let B : ℂ → ℂ := fun w => Complex.exp (A w - A z)
    have hB : DifferentiableOn ℂ B (Metric.ball z R) :=
      (hA.differentiableOn.sub_const (A z)).cexp
    have hclosed : Metric.closedBall z (R / 2) ⊆ Metric.ball z R :=
      Metric.closedBall_subset_ball (by linarith)
    have hBbound : ∀ w ∈ Metric.sphere z (R / 2), ‖B w‖ ≤ Real.exp 2 := by
      intro w hw
      have hw' := hclosed (Metric.sphere_subset_closedBall hw)
      change ‖Complex.exp (A w - A z)‖ ≤ Real.exp 2
      rw [Complex.norm_exp, Real.exp_le_exp, Complex.sub_re]
      linarith [(abs_le.mp (hbounded w hw')).2, (abs_le.mp (hbounded z hz)).1]
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (half_pos hR) (hB.diffContOnCl_ball hclosed) hBbound
    have hdB : HasDerivAt B (deriv A z) z := by
      simpa only [B, sub_self, Complex.exp_zero, one_mul] using
        (hAz.hasDerivAt.sub_const (A z)).cexp
    rw [hdB.deriv] at hC
    rw [hgradient, Complex.norm_mul, Complex.norm_of_nonneg hM]
    calc
      M * ‖deriv A z‖ ≤ M * (Real.exp 2 / (R / 2)) :=
        mul_le_mul_of_nonneg_left hC hM
      _ = (2 * Real.exp 2) * M / R := by
        rw [div_div_eq_mul_div, ← mul_div_assoc]
        ring

/-- The complex derivative of the bounded logarithmic remainder is initially
controlled by the inverse radius. -/
theorem BubbleSolution.pohozaev_remainder_partial_bound (b : BubbleSolution)
    (hdisk : ∀ (u : ℂ → ℝ) {z : ℂ} {R M : ℝ},
      0 < R → 0 ≤ M → HarmonicOnNhd u (Metric.ball z R) →
      (∀ w ∈ Metric.ball z R, |u w| ≤ M) →
      ‖pohozaevComplexPartial u z‖ ≤ (2 * Real.exp 2) * M / R) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevComplexPartial (fun w => b.ψ w - Real.log ‖w‖) z‖ ≤ C / ‖z‖ := by
  obtain ⟨M, T, hM, hT, hbound⟩ := b.log_remainder_bounded_at_infinity
  obtain ⟨S, hS, hext⟩ := b.domain.exists_exterior_norm_bound
  refine ⟨(4 * Real.exp 2) * M, 2 * max T S, by positivity, by positivity, ?_⟩
  intro z hz
  have hzpos : 0 < ‖z‖ := by
    have hm : 0 < max T S := lt_of_lt_of_le hT (le_max_left T S)
    linarith
  have hfar : ∀ w ∈ Metric.ball z (‖z‖ / 2), max T S < ‖w‖ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have htri := norm_sub_norm_le z w
    rw [norm_sub_rev] at htri
    linarith
  have hharm : HarmonicOnNhd (fun w => b.ψ w - Real.log ‖w‖)
      (Metric.ball z (‖z‖ / 2)) := by
    intro w hw
    have hwfar := hfar w hw
    have hwS : S < ‖w‖ := lt_of_le_of_lt (le_max_right T S) hwfar
    have hwpos : 0 < ‖w‖ := lt_trans hS hwS
    have hwne : w ≠ 0 := by
      intro heq
      simp [heq] at hwpos
    exact b.log_remainder_harmonicAt (hext w hwS) hwne
  have hbounded : ∀ w ∈ Metric.ball z (‖z‖ / 2),
      |b.ψ w - Real.log ‖w‖| ≤ M := by
    intro w hw
    exact hbound w (lt_of_le_of_lt (le_max_left T S) (hfar w hw))
  have h := hdisk (fun w => b.ψ w - Real.log ‖w‖) (half_pos hzpos) hM hharm hbounded
  calc
    _ ≤ (2 * Real.exp 2) * M / (‖z‖ / 2) := h
    _ = ((4 * Real.exp 2) * M) / ‖z‖ := by ring


/-- A uniform bound for the twice rescaled derivative is equivalent to the
inverse-square estimate needed at infinity. -/
theorem pohozaev_inverse_square_of_rescaled_bound (f : ℂ → ℂ) {C R : ℝ}
    (hR : 0 < R) (hbound : ∀ z : ℂ, R < ‖z‖ → ‖z ^ 2 * f z‖ ≤ C) :
    ∀ z : ℂ, R < ‖z‖ → ‖f z‖ ≤ C / ‖z‖ ^ 2 := by
  intro z hz
  have hzpos : 0 < ‖z‖ := lt_trans hR hz
  apply (le_div_iff₀ (sq_pos_of_pos hzpos)).2
  have h := hbound z hz
  rw [norm_mul, norm_pow] at h
  simpa [mul_comm] using h

/-- An analytic function with inverse-radius decay has a differentiable
extension at zero after inversion and multiplication by the inverse variable. -/
theorem pohozaev_inverted_rescaling_extension (f : ℂ → ℂ) {C R : ℝ}
    (hR : 0 < R) (hf : ∀ z : ℂ, R < ‖z‖ → AnalyticAt ℂ f z)
    (hbound : ∀ z : ℂ, R < ‖z‖ → ‖f z‖ ≤ C / ‖z‖) :
    ∃ A : ℂ → ℂ, DifferentiableAt ℂ A 0 ∧
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < R⁻¹ → A w = w⁻¹ * f w⁻¹ := by
  let F : ℂ → ℂ := fun w => w⁻¹ * f w⁻¹
  let s : Set ℂ := Metric.ball 0 R⁻¹
  have hs : s ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds _ (inv_pos.mpr hR)
  have hpoint : ∀ w ∈ s \ {0}, w ≠ 0 ∧ R < ‖w⁻¹‖ := by
    intro w hw
    have hwne : w ≠ 0 := by simpa using hw.2
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    have hwlt : ‖w‖ < R⁻¹ := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hw.1
    refine ⟨hwne, ?_⟩
    rw [norm_inv]
    exact (lt_inv_comm₀ hR hwpos).2 hwlt
  have hd : DifferentiableOn ℂ F (s \ {0}) := by
    intro w hw
    obtain ⟨hwne, hwlarge⟩ := hpoint w hw
    have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) w :=
      analyticAt_id.inv hwne
    exact (hi.mul ((hf w⁻¹ hwlarge).comp hi)).differentiableAt.differentiableWithinAt
  have hb : BddAbove (norm ∘ F '' (s \ {0})) := by
    refine ⟨C, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨hwne, hwlarge⟩ := hpoint w hw
    have hn : ‖w⁻¹‖ ≠ 0 := ne_of_gt (lt_trans hR hwlarge)
    change ‖w⁻¹ * f w⁻¹‖ ≤ C
    rw [norm_mul]
    calc
      ‖w⁻¹‖ * ‖f w⁻¹‖ ≤ ‖w⁻¹‖ * (C / ‖w⁻¹‖) :=
        mul_le_mul_of_nonneg_left (hbound _ hwlarge) (norm_nonneg _)
      _ = C := mul_div_cancel₀ C hn
  let A := Function.update F 0 (Filter.limUnder (nhdsWithin 0 {0}ᶜ) F)
  have hdiff : DifferentiableOn ℂ A s :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hb
  refine ⟨A, hdiff.differentiableAt hs, ?_⟩
  intro w hwpos hwlt
  have hwne : w ≠ 0 := norm_pos_iff.mp hwpos
  simp [A, F, hwne]

/-- Differentiability at zero gives a uniform inverse-radius error for the
once-rescaled function at infinity. -/
theorem pohozaev_rescaling_error_at_infinity (f A : ℂ → ℂ) {R : ℝ}
    (hR : 0 < R) (hA : DifferentiableAt ℂ A 0)
    (hagree : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < R⁻¹ → A w = w⁻¹ * f w⁻¹) :
    ∃ K S : ℝ, 0 ≤ K ∧ R ≤ S ∧ ∀ z : ℂ, S < ‖z‖ →
      ‖z * f z - A 0‖ ≤ K / ‖z‖ := by
  obtain ⟨C, hC⟩ := hA.isBigO_sub.bound
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff_ball.mp hC
  refine ⟨max C 0, max R δ⁻¹, le_max_right _ _, le_max_left _ _, ?_⟩
  intro z hz
  have hzR : R < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hz
  have hzδ : δ⁻¹ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
  have hzpos : 0 < ‖z‖ := lt_trans hR hzR
  have hwpos : 0 < ‖z⁻¹‖ := by simpa [norm_inv] using inv_pos.mpr hzpos
  have hwR : ‖z⁻¹‖ < R⁻¹ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ hzpos hR).2 hzR
  have hwδ : ‖z⁻¹‖ < δ := by
    rw [norm_inv]
    exact (inv_lt_comm₀ hzpos hδ).2 hzδ
  have hwball : z⁻¹ ∈ Metric.ball (0 : ℂ) δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hwδ
  have hb := hδbound z⁻¹ hwball
  rw [hagree z⁻¹ hwpos hwR] at hb
  simp only [inv_inv, sub_zero, norm_inv] at hb
  calc
    ‖z * f z - A 0‖ ≤ C * ‖z‖⁻¹ := hb
    _ ≤ max C 0 * ‖z‖⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hzpos.le)
    _ = max C 0 / ‖z‖ := by rw [div_eq_mul_inv]

/-- Along a real parameter, the differential of a real potential is the
real part of its complex partial times the curve velocity. -/
theorem pohozaev_complex_partial_hasDerivAt_comp (u : ℂ → ℝ)
    {γ : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hu : DifferentiableAt ℝ u (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (u ∘ γ) ((pohozaevComplexPartial u (γ t) * v).re) t := by
  let L := fderiv ℝ u (γ t)
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hL : L v = v.re * L 1 + v.im * L Complex.I := by
    rw [← hv, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hc : (pohozaevComplexPartial u (γ t) * v).re =
      v.re * L 1 + v.im * L Complex.I := by
    simp [pohozaevComplexPartial, L, Complex.mul_re, Complex.mul_im]
    ring
  rw [← hc] at hL
  simpa [L, hL] using hu.hasFDerivAt.comp_hasDerivAt t hγ

/-- If a bounded real function has a derivative converging at positive
infinity, that limit is zero. -/
theorem pohozaev_real_derivative_limit_eq_zero (g d : ℝ → ℝ) {M a : ℝ}
    (hM : 0 ≤ M)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      |g t| ≤ M ∧ HasDerivAt g (d t) t ∧ |d t - a| ≤ ε) :
    a = 0 := by
  by_contra ha
  let ε : ℝ := |a| / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T, hT⟩ := htail ε hε
  let L : ℝ := 2 * M / ε + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hab : T < T + L := by linarith
  have hcont : ContinuousOn g (Set.Icc T (T + L)) := by
    intro x hx
    exact (hT x hx.1).2.1.continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo T (T + L), HasDerivAt g (d x) x := by
    intro x hx
    exact (hT x hx.1.le).2.1
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g d hab hcont hderiv
  have hnum : |g (T + L) - g T| ≤ 2 * M := by
    calc
      |g (T + L) - g T| ≤ |g (T + L)| + |g T| := abs_sub _ _
      _ ≤ 2 * M := by linarith [(hT (T + L) hab.le).1, (hT T le_rfl).1]
  have hLbound : 2 * M ≤ ε * L := by
    dsimp [L]
    have heq : ε * (2 * M / ε) = 2 * M := mul_div_cancel₀ _ hε.ne'
    nlinarith
  have hd : |d c| ≤ ε := by
    rw [hceq, abs_div, abs_of_pos (by linarith : 0 < T + L - T)]
    apply (div_le_iff₀ (by linarith : 0 < T + L - T)).2
    nlinarith
  have ht : |d c - a| ≤ ε := (hT c hc.1.le).2.2
  have haabs : |a| ≤ |d c| + |d c - a| := by
    have := abs_sub (d c) (d c - a)
    simpa using this
  dsimp [ε] at *
  linarith

/-- A bounded potential forces the real part of the rescaled coefficient
to vanish by differentiation along the positive logarithmic ray. -/
theorem pohozaev_rescaled_partial_re_eq_zero (u : ℂ → ℝ) {a : ℂ} {K M R : ℝ}
    (_hK : 0 ≤ K) (hM : 0 ≤ M) (hR : 0 < R)
    (hdiff : ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℝ u z)
    (hbound : ∀ z : ℂ, R < ‖z‖ → |u z| ≤ M)
    (happrox : ∀ z : ℂ, R < ‖z‖ → ‖z * pohozaevComplexPartial u z - a‖ ≤ K / ‖z‖) :
    a.re = 0 := by
  let γ : ℝ → ℂ := fun t => (Real.exp t : ℂ)
  let g : ℝ → ℝ := u ∘ γ
  let d : ℝ → ℝ := fun t => (γ t * pohozaevComplexPartial u (γ t)).re
  apply pohozaev_real_derivative_limit_eq_zero g d hM
  intro ε hε
  let q : ℝ := max R (K / ε) + 1
  have hqR : R < q := by dsimp [q]; linarith [le_max_left R (K / ε)]
  have hqK : K / ε < q := by dsimp [q]; linarith [le_max_right R (K / ε)]
  have hq : 0 < q := lt_trans hR hqR
  refine ⟨Real.log q, ?_⟩
  intro t ht
  have hqt : q ≤ Real.exp t := by
    rw [← Real.exp_log hq]
    exact Real.exp_le_exp.mpr ht
  have hnorm : ‖γ t‖ = Real.exp t := Complex.norm_of_nonneg (Real.exp_pos t).le
  have hlarge : R < ‖γ t‖ := by rw [hnorm]; linarith
  have hpos : 0 < ‖γ t‖ := lt_trans hR hlarge
  have hγ : HasDerivAt γ (γ t) t := by
    simpa [γ] using (Real.hasDerivAt_exp t).ofReal_comp
  refine ⟨?_, ?_, ?_⟩
  · exact hbound (γ t) hlarge
  · simpa [g, d, mul_comm] using
      pohozaev_complex_partial_hasDerivAt_comp u (hdiff (γ t) hlarge) hγ
  · have hdiv : K / ‖γ t‖ ≤ ε := by
      apply (div_le_iff₀ hpos).2
      have hk : K ≤ ε * q := by
        simpa only [mul_comm] using (div_le_iff₀ hε).1 hqK.le
      rw [hnorm]
      nlinarith
    calc
      |d t - a.re| = |(γ t * pohozaevComplexPartial u (γ t) - a).re| := by simp [d]
      _ ≤ ‖γ t * pohozaevComplexPartial u (γ t) - a‖ := Complex.abs_re_le_norm _
      _ ≤ K / ‖γ t‖ := happrox (γ t) hlarge
      _ ≤ ε := hdiv

/-- A single-valued differentiable potential has a tangential critical point
on each circle in its differentiability region. -/
theorem pohozaev_circle_partial_im_eq_zero (u : ℂ → ℝ) {r : ℝ}
    (hr : 0 < r) (hdiff : ∀ z : ℂ, ‖z‖ = r → DifferentiableAt ℝ u z) :
    ∃ z : ℂ, ‖z‖ = r ∧ (z * pohozaevComplexPartial u z).im = 0 := by
  let γ : ℝ → ℂ := circleMap 0 r
  let g : ℝ → ℝ := u ∘ γ
  let d : ℝ → ℝ := fun t => -(γ t * pohozaevComplexPartial u (γ t)).im
  have hn : ∀ t, ‖γ t‖ = r := by
    intro t
    simp [γ, abs_of_pos hr]
  have hderiv : ∀ t, HasDerivAt g (d t) t := by
    intro t
    have h := pohozaev_complex_partial_hasDerivAt_comp u (hdiff (γ t) (hn t))
      (hasDerivAt_circleMap 0 r t)
    simpa [g, γ, d, mul_assoc, mul_comm, mul_left_comm, Complex.mul_I_re] using h
  have hcont : ContinuousOn g (Set.Icc 0 (2 * Real.pi)) := by
    intro t ht
    exact (hderiv t).continuousAt.continuousWithinAt
  have hend : g 0 = g (2 * Real.pi) := by
    have h := periodic_circleMap 0 r 0
    simpa [g, γ] using congrArg u h.symm
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero Real.two_pi_pos hcont hend
    (fun t _ => hderiv t)
  exact ⟨γ t, hn t, neg_eq_zero.mp hz⟩

/-- A tangential critical point on every large circle forces the imaginary
part of the rescaled coefficient to vanish. -/
theorem pohozaev_rescaled_partial_im_eq_zero (u : ℂ → ℝ) {a : ℂ} {K R : ℝ}
    (_hK : 0 ≤ K) (hR : 0 < R)
    (hdiff : ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℝ u z)
    (happrox : ∀ z : ℂ, R < ‖z‖ → ‖z * pohozaevComplexPartial u z - a‖ ≤ K / ‖z‖) :
    a.im = 0 := by
  by_contra ha
  have ha' : 0 < |a.im| := abs_pos.mpr ha
  let r : ℝ := max R (K / |a.im|) + 1
  have hrR : R < r := by dsimp [r]; linarith [le_max_left R (K / |a.im|)]
  have hrK : K / |a.im| < r := by
    dsimp [r]; linarith [le_max_right R (K / |a.im|)]
  have hr : 0 < r := lt_trans hR hrR
  obtain ⟨z, hz, hzero⟩ := pohozaev_circle_partial_im_eq_zero u hr (by
    intro z hz
    apply hdiff z
    rw [hz]
    exact hrR)
  have hlarge : R < ‖z‖ := by rw [hz]; exact hrR
  have hbound : |a.im| ≤ K / r := by
    calc
      |a.im| = |(z * pohozaevComplexPartial u z - a).im| := by
        simp [Complex.sub_im, hzero]
      _ ≤ ‖z * pohozaevComplexPartial u z - a‖ := Complex.abs_im_le_norm _
      _ ≤ K / ‖z‖ := happrox z hlarge
      _ = K / r := by rw [hz]
  have hlt : K / r < |a.im| := by
    apply (div_lt_iff₀ hr).2
    have := (div_lt_iff₀ ha').1 hrK
    nlinarith
  linarith

/-- The inverse-radius coefficient of the derivative of a bounded single-valued
harmonic remainder vanishes, giving inverse-square decay. -/
theorem BubbleSolution.pohozaev_remainder_partial_decay (b : BubbleSolution)
    (hfirst : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevComplexPartial (fun w => b.ψ w - Real.log ‖w‖) z‖ ≤ C / ‖z‖) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevComplexPartial (fun w => b.ψ w - Real.log ‖w‖) z‖ ≤ C / ‖z‖ ^ 2 := by
  let u : ℂ → ℝ := fun w => b.ψ w - Real.log ‖w‖
  obtain ⟨C, R, _, hR, hfirst⟩ := hfirst
  obtain ⟨M, T, hM, _, hbound⟩ := b.log_remainder_bounded_at_infinity
  obtain ⟨S, _, hext⟩ := b.domain.exists_exterior_norm_bound
  let Q := max R (max T S)
  have hQ : 0 < Q := hR.trans_le (le_max_left R (max T S))
  have hSQ : S ≤ Q := (le_max_right T S).trans (le_max_right R (max T S))
  have hTQ : T ≤ Q := (le_max_left T S).trans (le_max_right R (max T S))
  have hanalytic (z : ℂ) (hz : Q < ‖z‖) :
      AnalyticAt ℂ (pohozaevComplexPartial u) z :=
    b.log_remainder_complex_partial_analytic (hext z (hSQ.trans_lt hz))
      (norm_pos_iff.mp (hQ.trans hz))
  obtain ⟨A, hA, hagree⟩ := pohozaev_inverted_rescaling_extension (C := C)
    (pohozaevComplexPartial u) hQ hanalytic
    (fun z hz => hfirst z ((le_max_left R (max T S)).trans_lt hz))
  obtain ⟨K, U, hK, hQU, happrox⟩ :=
    pohozaev_rescaling_error_at_infinity (pohozaevComplexPartial u) A hQ hA hagree
  have hU : 0 < U := hQ.trans_le hQU
  have hdiff (z : ℂ) (hz : U < ‖z‖) : DifferentiableAt ℝ u z :=
    (b.log_remainder_harmonicAt (hext z ((hSQ.trans hQU).trans_lt hz))
      (norm_pos_iff.mp (hU.trans hz))).1.differentiableAt (by norm_num)
  have hre : (A 0).re = 0 := pohozaev_rescaled_partial_re_eq_zero u hK hM hU hdiff
    (fun z hz => hbound z ((hTQ.trans hQU).trans_lt hz)) happrox
  have him : (A 0).im = 0 := pohozaev_rescaled_partial_im_eq_zero u hK hU hdiff happrox
  have hzero : A 0 = 0 := Complex.ext (by simpa using hre) (by simpa using him)
  refine ⟨K, U, hK, hU, pohozaev_inverse_square_of_rescaled_bound
    (pohozaevComplexPartial u) hU ?_⟩
  intro z hz
  have hn : 0 < ‖z‖ := hU.trans hz
  have h := happrox z hz
  rw [hzero, sub_zero] at h
  rw [pow_two, mul_assoc, norm_mul]
  calc
    ‖z‖ * ‖z * pohozaevComplexPartial u z‖ ≤ ‖z‖ * (K / ‖z‖) :=
      mul_le_mul_of_nonneg_left h hn.le
    _ = K := mul_div_cancel₀ K hn.ne'

#print axioms pohozaevComplexPartial_eq_zero_of_zero_on_disk
#print axioms pohozaev_normalized_harmonic_primitive
#print axioms pohozaev_harmonic_disk_partial_bound
#print axioms BubbleSolution.pohozaev_remainder_partial_bound
#print axioms pohozaev_circle_partial_im_eq_zero
#print axioms pohozaev_rescaled_partial_im_eq_zero
#print axioms BubbleSolution.pohozaev_remainder_partial_decay
#print axioms pohozaev_complex_partial_hasDerivAt_comp
#print axioms pohozaev_real_derivative_limit_eq_zero
#print axioms pohozaev_rescaled_partial_re_eq_zero
#print axioms pohozaev_inverted_rescaling_extension
#print axioms pohozaev_rescaling_error_at_infinity
#print axioms pohozaev_inverse_square_of_rescaled_bound

end RigidityBubbles
