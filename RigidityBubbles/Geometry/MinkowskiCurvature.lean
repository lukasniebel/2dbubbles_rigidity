module

public import RigidityBubbles.Geometry.Integrals
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The tangential derivative underlying the curvature Minkowski identity. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- The planar scalar product obeys the ordinary product rule. -/
theorem hasDerivAt_planarDot {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => planarDot (f s) (g s))
      (planarDot f' (g t) + planarDot (f t) g') t := by
  have hfr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hfi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hgr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hgi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hfun : (fun s => planarDot (f s) (g s)) =
      (Complex.reCLM ∘ f) * (Complex.reCLM ∘ g) +
        (Complex.imCLM ∘ f) * (Complex.imCLM ∘ g) := by
    funext s
    simp only [planarDot, Function.comp_apply, Pi.mul_apply, Pi.add_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
  rw [hfun]
  convert (hfr.mul hgr).add (hfi.mul hgi) using 1
  simp only [planarDot, Function.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]
  ring

/-- The dot product of a unit vector with itself is one. -/
theorem planarDot_self_of_norm_one {z : ℂ} (h : ‖z‖ = 1) : planarDot z z = 1 := by
  have hn := Complex.normSq_eq_norm_sq z
  rw [h] at hn
  simpa [planarDot, Complex.normSq_apply, pow_two] using hn

/-- The scalar product with a negative real multiple distributes as expected. -/
theorem planarDot_neg_real_mul (z w : ℂ) (c : ℝ) :
    planarDot z (-(c : ℂ) * w) = -c * planarDot z w := by
  simp only [planarDot, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The derivative of the support-tangent product exists almost everywhere. -/
theorem curvature_support_derivative_ae (b : BubbleSolution) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      HasDerivAt (fun s => planarDot (b.domain.curve s) (deriv b.domain.curve s))
        (1 - b.curvature t * planarDot (b.domain.curve t) (b.domain.normal t)) t := by
  filter_upwards [b.curvature_ae] with t ht
  have hcurve := (b.domain.curve_C1.differentiable_one t).hasDerivAt
  have h := hasDerivAt_planarDot hcurve ht
  rw [planarDot_self_of_norm_one (b.domain.unit_speed t), planarDot_neg_real_mul] at h
  simpa [sub_eq_add_neg] using h

/-- A periodic curve has a periodic derivative. -/
theorem JordanInterior.deriv_periodic (D : JordanInterior) (t : ℝ) :
    deriv D.curve (t + D.length) = deriv D.curve t := by
  have h : (fun s => D.curve (s + D.length)) = D.curve := funext D.periodic
  have h' := deriv_comp_add_const D.curve D.length t
  rw [h] at h'
  exact h'.symm

/-- The support-tangent product has matching values at the period endpoints. -/
theorem JordanInterior.support_tangent_period (D : JordanInterior) :
    planarDot (D.curve D.length) (deriv D.curve D.length) =
      planarDot (D.curve 0) (deriv D.curve 0) := by
  have hc := D.periodic 0
  have hd := D.deriv_periodic 0
  simpa using congrArg₂ planarDot hc hd

/-- The support-tangent product is absolutely continuous over one period. -/
theorem JordanInterior.support_tangent_absolutelyContinuous (D : JordanInterior) :
    AbsolutelyContinuousOnInterval
      (fun t => planarDot (D.curve t) (deriv D.curve t)) 0 D.length := by
  have hc : AbsolutelyContinuousOnInterval D.curve 0 D.length :=
    D.curve_C1.contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨K, hK, hLip⟩ := D.tangent_lipschitz
  have hl : LipschitzWith (Real.toNNReal K) (deriv D.curve) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal K hK] using hLip x y
  have ht : AbsolutelyContinuousOnInterval (deriv D.curve) 0 D.length :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  have hcr := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have hci := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have htr := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval ht
  have hti := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval ht
  simpa [planarDot, Function.comp_def] using (hcr.fun_mul htr).fun_add (hci.fun_mul hti)

/-- The curvature identity follows from absolute continuity and matching endpoint
values of the support-tangent product. -/
theorem curvature_identity_of_support_ac (b : BubbleSolution)
    (hAC : AbsolutelyContinuousOnInterval
      (fun t => planarDot (b.domain.curve t) (deriv b.domain.curve t))
      0 b.domain.length)
    (hperiod : planarDot (b.domain.curve b.domain.length)
      (deriv b.domain.curve b.domain.length) =
      planarDot (b.domain.curve 0) (deriv b.domain.curve 0)) :
    boundaryIntegral b.domain (fun t =>
      b.curvature t * planarDot (b.domain.curve t) (b.domain.normal t)) =
        b.domain.length := by
  let g : ℝ → ℝ := fun t => planarDot (b.domain.curve t) (deriv b.domain.curve t)
  have heq : ∀ᵐ t ∂(volume : Measure ℝ),
      b.curvature t * planarDot (b.domain.curve t) (b.domain.normal t) = 1 - deriv g t := by
    filter_upwards [curvature_support_derivative_ae b] with t ht
    dsimp [g]
    linarith [ht.deriv]
  unfold boundaryIntegral
  calc
    (∫ t in 0..b.domain.length,
      b.curvature t * planarDot (b.domain.curve t) (b.domain.normal t)) =
        ∫ t in 0..b.domain.length, (1 : ℝ) - deriv g t := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [heq] with t ht _
          exact ht
    _ = (∫ _ in 0..b.domain.length, (1 : ℝ)) -
        ∫ t in 0..b.domain.length, deriv g t := by
          exact intervalIntegral.integral_sub intervalIntegrable_const hAC.intervalIntegrable_deriv
    _ = b.domain.length := by
          rw [hAC.integral_deriv_eq_sub]
          simp [hperiod]

/-- The curvature Minkowski identity for the unit-speed boundary. -/
theorem minkowski_curvature_identity (b : BubbleSolution) :
    boundaryIntegral b.domain (fun t =>
      b.curvature t * planarDot (b.domain.curve t) (b.domain.normal t)) =
        b.domain.length :=
  curvature_identity_of_support_ac b b.domain.support_tangent_absolutelyContinuous
    b.domain.support_tangent_period

#print axioms minkowski_curvature_identity

end RigidityBubbles
