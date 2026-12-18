module

public import RigidityBubbles.Conformal.HardyTrace
public import RigidityBubbles.Potential.Perimeter
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # De Giorgi perimeter of the exterior boundary trace

The geometric part of Lemma 5.3 (`lem:perimeter-hardy`). The divergence
functional is identified with boundary flux by smooth exterior levels.
We apply Green's formula in logarithmic coordinates and use the conformal
Jacobian to transfer the divergence integral from a rectangle to an annulus.
The flux supremum recovers length by approximating the unit normal in
the pushforward of angular measure and smoothly rescaling the test fields
into the unit disk before applying dominated convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace RigidityBubbles

/-- Pair a test field on a positive boundary trace with its clockwise-rotated
angular velocity, the outward normal multiplied by speed. -/
def hardyBoundaryFlux (V : ℂ → ℂ) (γ v : ℝ → ℂ) : ℝ :=
  ∫ t, (V (γ t) * star (-Complex.I * v t)).re ∂hardyAngleMeasure

/-- The divergence of a perimeter test field is continuous. -/
private theorem hardyDivergence_continuous {V : ℂ → ℂ} (hV : PerimeterTestField V) :
    Continuous (planarDivergence V) := by
  have h := hV.1.continuous_fderiv one_ne_zero
  exact (Complex.continuous_re.comp (h.clm_apply continuous_const)).add
    (Complex.continuous_im.comp (h.clm_apply continuous_const))

/-- The angular parametrization on each smooth exterior level is C¹. -/
private theorem hardyLevel_contDiff {E : Set ℂ} (F : ExteriorMap E) {r : ℝ} (hr : 1 < r) :
    ContDiff ℝ 1 (hardyExteriorCircle F.φ r) := by
  let z := fun t => (r : ℂ) * hardyCirclePoint t
  have hz : ContDiff ℝ 1 z :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have ht : z t ∈ exteriorDisk := by
    simpa [exteriorDisk, z, hardyCirclePoint, norm_mul, Complex.norm_exp,
      abs_of_pos (zero_lt_one.trans hr)] using hr
  exact ((F.analytic _ ht).contDiffAt.restrict_scalars ℝ).comp t (hz.contDiffAt)

section

open Complex Set

/-- The pullback of the complex differential form representing flux. -/
private def hardyGreenForm (V W : ℂ → ℂ) (z : ℂ) : ℂ :=
  star (V (W z)) * deriv W z

/-- The real derivative of a complex-valued function, paired as in Green's theorem. -/
private def hardyGreenDensity (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  I • fderiv ℝ f z 1 - fderiv ℝ f z I

/-- A real-linear calculation for the divergence after a conformal change of variables. -/
private theorem hardyGreen_linear (L : ℂ →L[ℝ] ℂ) (d : ℂ) :
    (I * (d * star (L d)) - d * star (L (d * I))).im =
      ‖d‖ ^ 2 * ((L 1).re + (L I).im) := by
  have hex (w : ℂ) : L w = w.re • L 1 + w.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add, real_smul, real_smul, mul_one, re_add_im]
  rw [hex d, hex (d * I)]
  simp only [star_def, mul_im, mul_re, conj_im, conj_re, smul_im, smul_re,
    add_im, add_re, sub_im, I_re, I_im, Complex.sq_norm, normSq_apply, smul_eq_mul]
  ring

/-- The conformal pullback multiplies divergence by the area Jacobian. -/
private theorem hardyGreen_im {V W : ℂ → ℂ} (hV : PerimeterTestField V)
    {z : ℂ} (hw : AnalyticAt ℂ W z) :
    (hardyGreenDensity (hardyGreenForm V W) z).im =
      ‖deriv W z‖ ^ 2 * planarDivergence V (W z) := by
  have hw' := hw.differentiableAt.hasDerivAt.complexToReal_fderiv
  have hJ := hw.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv
  have hVW := ((hV.1.differentiable one_ne_zero _).hasFDerivAt.comp z hw')
  have h := ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hVW).mul hJ).fderiv
  unfold hardyGreenDensity
  change fderiv ℝ (hardyGreenForm V W) z = _ at h
  rw [h, ← show ((fderiv ℝ V (W z)) 1).re + ((fderiv ℝ V (W z)) I).im =
      planarDivergence V (W z) from rfl, ← hardyGreen_linear]
  have hconj (w : ℂ) : conjCLE.toContinuousLinearMap w = star w := rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    smul_eq_mul, mul_one, Function.comp_apply, hconj]
  congr 1
  ring

/-- Iterated integration over a rectangle agrees with planar Lebesgue integration. -/
private theorem hardyGreen_rect_integral {a b c d : ℝ} {f : ℂ → ℂ}
    (hf : IntegrableOn f (Ioc a b ×ℂ Ioc c d)) :
    (∫ z in Ioc a b ×ℂ Ioc c d, f z) =
      ∫ x in Ioc a b, ∫ y in Ioc c d, f (x + y * I) := by
  let e := measurableEquivRealProd
  let g := f ∘ e.symm
  have he := e.measurableEmbedding
  have hm := volume_preserving_equiv_real_prod.restrict_preimage_emb he
    (Ioc a b ×ˢ Ioc c d)
  have heq : g ∘ e = f := by ext z; simp [g]
  have hg : IntegrableOn g (Ioc a b ×ˢ Ioc c d) (volume.prod volume) := by
    apply (hm.integrable_comp_emb he).mp
    change Integrable (g ∘ e) _
    rw [heq]
    exact hf
  calc
    _ = ∫ z in Ioc a b ×ˢ Ioc c d, g z := by
      rw [← hm.integral_comp he g]
      simp only [g, e, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      rfl
    _ = _ := by
      have hx (x y : ℝ) : g (x, y) = f (x + y * I) := by
        exact congrArg f (equivRealProd_symm_apply (x, y))
      simpa only [hx] using! setIntegral_prod g hg

/-- Green's formula on a conformally parametrized rectangle. If the horizontal
edges cancel and the right edge vanishes, only the left edge contributes. -/
private theorem hardyGreen_rectangle {V W : ℂ → ℂ} (hV : PerimeterTestField V)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hW : AnalyticOnNhd ℂ W (Icc a b ×ℂ Icc c d))
    (hinj : InjOn W (Ioc a b ×ℂ Ioc c d))
    (hper : ∀ x ∈ Ioc a b, hardyGreenForm V W (x + c * I) = hardyGreenForm V W (x + d * I))
    (hzero : ∀ y ∈ Ioc c d, V (W (b + y * I)) = 0) :
    (∫ z in W '' (Ioc a b ×ℂ Ioc c d), planarDivergence V z) =
      -(∫ y in Ioc c d, (hardyGreenForm V W (a + y * I)).re) := by
  let f := hardyGreenForm V W
  let g := hardyGreenDensity f
  have hf : ∀ z ∈ Icc a b ×ℂ Icc c d, ContDiffAt ℝ 1 f z := by
    intro z hz
    have h := hW z hz
    exact (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z
      (hV.1.contDiffAt.comp z (h.contDiffAt.restrict_scalars ℝ))).mul
      (h.deriv.contDiffAt.restrict_scalars ℝ)
  have hg : IntegrableOn g (Icc a b ×ℂ Icc c d) := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    intro z hz
    have h := (hf z hz).continuousAt_fderiv one_ne_zero
    exact ((continuousAt_const.mul (h.clm_apply continuousAt_const)).sub
      (h.clm_apply continuousAt_const)).continuousWithinAt
  have hs : (Ioc a b ×ℂ Ioc c d) ⊆ (Icc a b ×ℂ Icc c d) :=
    fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩
  have hgi := hg.mono_set hs
  have hgreen : (∫ z in Ioc a b ×ℂ Ioc c d, g z) =
      -(I * ∫ y in Ioc c d, f (a + y * I)) := by
    have hd : DifferentiableOn ℝ f (Icc a b ×ℂ Icc c d) :=
      fun z hz => ((hf z hz).differentiableAt one_ne_zero).differentiableWithinAt
    have h := integral_boundary_rect_of_differentiableOn_real f ⟨a, c⟩ ⟨b, d⟩
      (by simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hd)
      (by simpa only [uIcc_of_le hab, uIcc_of_le hcd] using! hg)
    have hh : (∫ x in Ioc a b, f (x + c * I)) = ∫ x in Ioc a b, f (x + d * I) :=
      setIntegral_congr_fun measurableSet_Ioc hper
    have hv : (∫ y in Ioc c d, f (b + y * I)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      simp [f, hardyGreenForm, hzero y hy]
    rw [hardyGreen_rect_integral hgi]
    simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
      hh, hv, sub_self, mul_zero, zero_add, zero_sub, smul_eq_mul] using! h.symm
  have harea : (∫ z in W '' (Ioc a b ×ℂ Ioc c d), planarDivergence V z) =
      (∫ z in Ioc a b ×ℂ Ioc c d, g z).im := by
    have hm : MeasurableSet (Ioc a b ×ℂ Ioc c d) :=
      measurableEquivRealProd.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
    have hd : ∀ z ∈ Ioc a b ×ℂ Ioc c d, HasFDerivWithinAt W
        (fderiv ℝ W z) (Ioc a b ×ℂ Ioc c d) z :=
      fun z hz => ((hW z (hs hz)).differentiableAt.restrictScalars ℝ).hasFDerivAt
        |>.hasFDerivWithinAt
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hinj]
    refine Eq.trans ?_ (integral_im hgi)
    apply setIntegral_congr_fun hm
    intro z hz
    have hw := hW z (hs hz)
    change |LinearMap.det (fderiv ℝ W z).toLinearMap| • _ = _
    rw [complex_hasDerivAt_real_det hw.differentiableAt.hasDerivAt,
      abs_of_nonneg (sq_nonneg _)]
    exact (hardyGreen_im hV hw).symm
  have hfi : IntegrableOn (fun y : ℝ => f (a + y * I)) (Ioc c d) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro y hy
    have hz : (a : ℂ) + y * I ∈ Icc a b ×ℂ Icc c d := by
      simpa [mem_reProdIm, hab] using hy
    exact ((hf _ hz).continuousAt.comp (f := fun y : ℝ => (a : ℂ) + y * I)
      (by fun_prop)).continuousWithinAt
  rw [harea, hgreen, neg_im, I_mul_im]
  exact congrArg Neg.neg (integral_re hfi).symm

/-- Both the field and its divergence vanish beyond one fixed radius. -/
private theorem hardyGreen_support {V : ℂ → ℂ} (hV : PerimeterTestField V) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, B ≤ ‖z‖ → V z = 0 ∧ planarDivergence V z = 0 := by
  have hs : IsCompact (tsupport V) := hV.2.1
  obtain ⟨A, ha⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨|A| + 1, by positivity, fun z hz => ?_⟩
  have hn : z ∉ tsupport V := fun h => by
    have : ‖z‖ ≤ A := ha z h
    linarith [le_abs_self A]
  have hd : fderiv ℝ V z = 0 := by
    by_contra h
    exact hn (tsupport_fderiv_subset ℝ (subset_tsupport _ h))
  exact ⟨by by_contra h; exact hn (subset_tsupport _ h), by simp [planarDivergence, hd]⟩

/-- The integral of the divergence on the whole plane vanishes, by applying
the rectangle formula around the support. -/
private theorem hardyGreen_total {V : ℂ → ℂ} (hV : PerimeterTestField V) :
    (∫ z, planarDivergence V z) = 0 := by
  obtain ⟨B, hB, hb⟩ := hardyGreen_support hV
  have hbox : (∫ z in Ioc (-B) B ×ℂ Ioc (-B) B, planarDivergence V z) = 0 := by
    have hv (z : ℂ) (hz : |z.re| = B ∨ |z.im| = B) : V z = 0 := by
      apply (hb z _).1
      rcases hz with h | h
      · exact h.ge.trans (abs_re_le_norm z)
      · exact h.ge.trans (abs_im_le_norm z)
    have hle : -B ≤ B := by linarith
    have hh (x : ℝ) (_ : x ∈ Ioc (-B) B) :
        hardyGreenForm V id (x + ((-B : ℝ) : ℂ) * I) =
          hardyGreenForm V id (x + B * I) := by
      have hlo : V (x + ((-B : ℝ) : ℂ) * I) = 0 := hv _ (Or.inr (by simp [abs_of_pos hB]))
      have hhi : V (x + B * I) = 0 := hv _ (Or.inr (by simp [abs_of_pos hB]))
      simp only [hardyGreenForm, id_eq, hlo, hhi, star_zero, zero_mul]
    have h := hardyGreen_rectangle hV hle hle (fun _ _ => analyticAt_id) (injOn_id _)
      hh (fun y _ => hv _ (Or.inl (by simp [abs_of_pos hB])))
    rw [image_id] at h
    rw [h, neg_eq_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y _
    have hleft : V (((-B : ℝ) : ℂ) + y * I) = 0 :=
      hv _ (Or.inl (by simp [abs_of_pos hB]))
    simp only [hardyGreenForm, id_eq, hleft, star_zero, zero_mul, zero_re]
  rw [← hbox]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  apply (hb z _).2
  by_contra! hlt
  have hx := abs_lt.mp ((abs_re_le_norm z).trans_lt hlt)
  have hy := abs_lt.mp ((abs_im_le_norm z).trans_lt hlt)
  exact hz ⟨⟨hx.1, hx.2.le⟩, ⟨hy.1, hy.2.le⟩⟩

/-- Exponentiation parameterizes a half-open annulus once, without a missing ray. -/
private theorem hardyGreen_exp_bij {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    BijOn exp (Ioc (Real.log r) (Real.log R) ×ℂ Ioc (-Real.pi) Real.pi)
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R} := by
  have hr₀ := zero_lt_one.trans hr
  have hR := hr₀.trans hrR
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change r < ‖exp z‖ ∧ ‖exp z‖ ≤ R
    rw [norm_exp]
    exact ⟨(Real.exp_log hr₀).symm.trans_lt (Real.exp_lt_exp.mpr hz.1.1),
      (Real.exp_le_exp.mpr hz.1.2).trans_eq (Real.exp_log hR)⟩
  · intro z hz w hw h
    have hh := congrArg log h
    rwa [log_exp hz.2.1 hz.2.2, log_exp hw.2.1 hw.2.2] at hh
  · intro z hz
    have hpos := hr₀.trans hz.1
    refine ⟨log z, ⟨?_, ?_⟩, exp_log (norm_pos_iff.mp hpos)⟩
    · rw [mem_preimage, log_re]
      exact ⟨(Real.log_lt_log_iff hr₀ hpos).mpr hz.1, (Real.log_le_log_iff hpos hR).mpr hz.2⟩
    · rw [mem_preimage, log_im]
      exact ⟨neg_pi_lt_arg z, arg_le_pi z⟩

/-- On the logarithmic cylinder the flux form is periodic in the imaginary direction. -/
private theorem hardyGreen_periodic {V : ℂ → ℂ} {E : Set ℂ} (F : ExteriorMap E)
    (x : ℝ) :
    Function.Periodic
      (fun t : ℝ => hardyGreenForm V (F.φ ∘ exp) (x + t * I)) (2 * Real.pi) := by
  let W := F.φ ∘ exp
  let P : ℂ := 2 * Real.pi * I
  have hW : Function.Periodic W P := exp_periodic.comp _
  have hD : Function.Periodic (deriv W) P := by
    intro z
    rw [← deriv_comp_add_const W P z, show (fun w => W (w + P)) = W from funext hW]
  intro t
  have hx : (x : ℂ) + ((t + 2 * Real.pi : ℝ) : ℂ) * I = x + t * I + P := by
    simp [P, add_mul, add_assoc]
  dsimp only [hardyGreenForm]
  rw [hx, hD _, (exp_periodic.comp F.φ) _]

/-- A vertical edge of the logarithmic cylinder computes the circular flux. -/
private theorem hardyGreen_flux {V : ℂ → ℂ} {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    (∫ y in Ioc (-Real.pi) Real.pi, (hardyGreenForm V (F.φ ∘ exp)
      ((Real.log r : ℂ) + y * I)).re) =
      hardyBoundaryFlux V (hardyExteriorCircle F.φ r) (deriv (hardyExteriorCircle F.φ r)) := by
  let W := F.φ ∘ exp
  let g := fun t : ℝ => (hardyGreenForm V W ((Real.log r : ℂ) + t * I)).re
  have hshift : (∫ t in Ioc (-Real.pi) Real.pi, g t) = ∫ t in Ioc 0 (2 * Real.pi), g t := by
    have hp : Function.Periodic g (2 * Real.pi) :=
      (hardyGreen_periodic (V := V) F (Real.log r)).comp re
    have h := hp.intervalIntegral_add_eq (-Real.pi) 0
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  refine hshift.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  have hexp (y : ℝ) : exp ((Real.log r : ℂ) + y * I) = (r : ℂ) * hardyCirclePoint y := by
    rw [exp_add, ← ofReal_exp, Real.exp_log (zero_lt_one.trans hr)]
    rfl
  have hd : deriv (hardyExteriorCircle F.φ r) t =
      deriv W ((Real.log r : ℂ) + t * I) * I := by
    let u : ℂ → ℂ := fun y => (Real.log r : ℂ) + y * I
    have hu : HasDerivAt u I (t : ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (t : ℂ)).mul_const I).const_add
        (Real.log r : ℂ))
    have hmem : exp (u t) ∈ exteriorDisk := by
      simpa [u, exteriorDisk, norm_exp, Real.exp_log (zero_lt_one.trans hr)] using hr
    have hW : AnalyticAt ℂ W (u t) := (F.analytic _ hmem).comp analyticAt_cexp
    have heq : hardyExteriorCircle F.φ r = fun y : ℝ => (W ∘ u) y := by
      funext y
      simp only [W, u, Function.comp_apply, hexp, hardyExteriorCircle]
    rw [heq]
    exact (hW.differentiableAt.hasDerivAt.comp _ hu).comp_ofReal.deriv
  have hi (w : ℂ) : -I * (w * I) = w := by
    rw [mul_comm w, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  dsimp only
  rw [hd, hi]
  simp only [g, hardyGreenForm, hardyExteriorCircle, W, Function.comp_apply, hexp,
    mul_re, star_def, conj_re, conj_im]
  ring

/-- The divergence integral on a smooth exterior level equals its positively
oriented boundary flux. -/
theorem exteriorLevel_integral_divergence_eq_flux {E : Set ℂ} (hE : IsCompact E)
    (F : ExteriorMap E) {r : ℝ} (hr : 1 < r)
    {V : ℂ → ℂ} (hV : PerimeterTestField V) :
    (∫ z in exteriorLevel F r, planarDivergence V z) =
      hardyBoundaryFlux V (hardyExteriorCircle F.φ r) (deriv (hardyExteriorCircle F.φ r)) := by
  obtain ⟨B, _, hb⟩ := hardyGreen_support hV
  obtain ⟨M, hm⟩ := exteriorMap_large_preimage_bound F
  let R := max (r + 1) (B / F.c + M)
  have hrR : r < R := lt_of_lt_of_le (lt_add_one r) (le_max_left _ _)
  have hlarge (z : ℂ) (hz : R ≤ ‖z‖) : V (F.φ z) = 0 ∧ planarDivergence V (F.φ z) = 0 := by
    apply hb
    have hz₁ : r + 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hz₂ : B / F.c + M ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hz₃ := hm z (by linarith)
    exact (div_le_div_iff_of_pos_right F.positive).mp (by linarith)
  have htotal : (∫ z in exteriorLevel F R, planarDivergence V z) = 0 := by
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) (hardyGreen_total hV)
    intro z hz
    have him : z ∈ F.φ '' {w : ℂ | R < ‖w‖} := by simpa [exteriorLevel] using hz
    obtain ⟨w, hw, rfl⟩ := him
    exact (hlarge w (le_of_lt hw)).2
  let W := F.φ ∘ exp
  let S := Ioc (Real.log r) (Real.log R) ×ℂ Ioc (-Real.pi) Real.pi
  have hbije := hardyGreen_exp_bij hr hrR
  have hw : AnalyticOnNhd ℂ W
      (Icc (Real.log r) (Real.log R) ×ℂ Icc (-Real.pi) Real.pi) := by
    intro z hz
    have hmem : exp z ∈ exteriorDisk := by
      change 1 < ‖exp z‖
      rw [norm_exp]
      exact hr.trans_le ((Real.exp_log (zero_lt_one.trans hr)).symm.trans_le
        (Real.exp_le_exp.mpr hz.1.1))
    exact (F.analytic _ hmem).comp analyticAt_cexp
  have hinj : InjOn W S := F.bijective.injOn.comp hbije.injOn
    (fun _ hz => hr.trans (hbije.mapsTo hz).1)
  have himage : W '' S = exteriorLevel F R \ exteriorLevel F r := by
    rw [exteriorLevel_sdiff_eq_image_annulus F hr hrR, ← hbije.image_eq]
    exact image_comp F.φ exp S
  have hrect : (∫ z in W '' S, planarDivergence V z) =
      -(hardyBoundaryFlux V (hardyExteriorCircle F.φ r) (deriv (hardyExteriorCircle F.φ r))) := by
    have hr₀ := zero_lt_one.trans hr
    have hR := hr₀.trans hrR
    rw [← hardyGreen_flux F hr]
    apply hardyGreen_rectangle hV ((Real.log_le_log_iff hr₀ hR).mpr hrR.le)
      (by linarith [Real.pi_pos]) hw hinj
    · intro x _
      have h := hardyGreen_periodic (V := V) F x (-Real.pi)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
      exact h.symm
    · intro y _
      apply (hlarge _ _).1
      simp [norm_exp, Real.exp_log hR]
  have hsub : exteriorLevel F r ⊆ exteriorLevel F R := by
    rintro z hz ⟨w, hw', rfl⟩
    exact hz ⟨w, hrR.trans hw', rfl⟩
  have hgi := (hardyDivergence_continuous hV).continuousOn.integrableOn_compact
    (μ := volume) (exteriorLevel_isCompact hE F (hr.trans hrR))
  rw [himage, setIntegral_sdiff (exteriorLevel_isCompact hE F hr).measurableSet hgi hsub,
    htotal, zero_sub] at hrect
  exact neg_injective hrect

end

/-- The magnitude of the flux density is bounded by speed. -/
private theorem hardyFluxDensity_le {V : ℂ → ℂ} (hV : PerimeterTestField V) (z w : ℂ) :
    ‖(V z * star (-Complex.I * w)).re‖ ≤ ‖w‖ := by
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_star, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg w) (hV.2.2 z)

/-- An integrable velocity gives an integrable flux along a continuous curve. -/
private theorem hardyFluxDensity_integrable {V : ℂ → ℂ} (hV : PerimeterTestField V)
    {γ v : ℝ → ℂ} (hγ : Continuous γ) (hv : Integrable v hardyAngleMeasure) :
    Integrable (fun t => (V (γ t) * star (-Complex.I * v t)).re) hardyAngleMeasure := by
  apply hv.norm.mono' _ (Eventually.of_forall fun t => hardyFluxDensity_le hV _ (v t))
  apply Complex.continuous_re.comp_aestronglyMeasurable
  exact (hV.1.continuous.comp hγ).aestronglyMeasurable.mul
    ((aestronglyMeasurable_const.mul hv.aestronglyMeasurable).star)

/-- The smooth flux formula passes to the original filled set by pointwise position
convergence and strong integrable convergence of the angular velocities. -/
theorem exterior_integral_divergence_eq_boundary_flux {E : Set ℂ} (hE : IsCompact E)
    (F : ExteriorMap E) {Φ : ℂ → ℂ}
    (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖}) (heq : Set.EqOn Φ F.φ exteriorDisk)
    {v : ℝ → ℂ} (hv : Integrable v hardyAngleMeasure)
    (hlim : Tendsto (fun n =>
      ∫ t, ‖deriv (hardyExteriorCircle F.φ (exteriorLevelRadius n)) t - v t‖
        ∂hardyAngleMeasure) atTop (𝓝 0))
    {V : ℂ → ℂ} (hV : PerimeterTestField V) :
    (∫ z in E, planarDivergence V z) = hardyBoundaryFlux V (hardyExteriorCircle Φ 1) v := by
  let γ := fun n => hardyExteriorCircle F.φ (exteriorLevelRadius n)
  have hc (n) : ContDiff ℝ 1 (γ n) := hardyLevel_contDiff F (exteriorLevelRadius_one_lt n)
  have hleft : Tendsto (fun n => ∫ z in exteriorLevel F (exteriorLevelRadius n),
      planarDivergence V z) atTop (𝓝 (∫ z in E, planarDivergence V z)) := by
    have hk (n : ℕ) := exteriorLevel_isCompact hE F (exteriorLevelRadius_one_lt n)
    simpa only [exteriorLevel_iInter_eq] using
      tendsto_setIntegral_of_antitone (μ := volume) (fun n => (hk n).measurableSet)
        (exteriorLevel_antitone_radius_sequence F)
        ⟨0, (hardyDivergence_continuous hV).continuousOn.integrableOn_compact (hk 0)⟩
  have hγ (t : ℝ) : Tendsto (fun n => γ n t) atTop (𝓝 (hardyExteriorCircle Φ 1 t)) := by
    let z := fun r : ℝ => (r : ℂ) * hardyCirclePoint t
    have hz (n) : z (exteriorLevelRadius n) ∈ exteriorDisk := by
      have hr := exteriorLevelRadius_one_lt n
      simpa [z, exteriorDisk, hardyCirclePoint, norm_mul, Complex.norm_exp,
        abs_of_pos (zero_lt_one.trans hr)] using hr
    have hz₁ : z 1 ∈ {w : ℂ | 1 ≤ ‖w‖} := by
      simp [z, hardyCirclePoint, Complex.norm_exp]
    have hzt : Tendsto (z ∘ exteriorLevelRadius) atTop (𝓝[{w : ℂ | 1 ≤ ‖w‖}] z 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
        (show 1 < ‖z (exteriorLevelRadius n)‖ from hz n).le⟩
      exact ((Complex.continuous_ofReal.mul continuous_const).tendsto _).comp
        exteriorLevelRadius_decreases.2
    exact ((hΦ _ hz₁).tendsto.comp hzt).congr'
      (Eventually.of_forall fun n => heq (hz n))
  have hfixed : Tendsto (fun n => hardyBoundaryFlux V (γ n) v) atTop
      (𝓝 (hardyBoundaryFlux V (hardyExteriorCircle Φ 1) v)) := by
    unfold hardyBoundaryFlux
    apply tendsto_integral_of_dominated_convergence (fun t => ‖v t‖)
      (fun n => (hardyFluxDensity_integrable hV (hc n).continuous hv).aestronglyMeasurable)
      hv.norm
    · exact fun n => Eventually.of_forall fun t => hardyFluxDensity_le hV _ (v t)
    · exact Eventually.of_forall fun t => Complex.continuous_re.continuousAt.tendsto.comp
        (((hV.1.continuous.tendsto _).comp (hγ t)).mul
          (tendsto_const_nhds (x := star (-Complex.I * v t))))
  have hdiff : Tendsto (fun n =>
      hardyBoundaryFlux V (γ n) (deriv (γ n)) - hardyBoundaryFlux V (γ n) v)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    have hd : Integrable (deriv (γ n)) hardyAngleMeasure :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        (((hc n).continuous_deriv le_rfl).intervalIntegrable _ _)
    unfold hardyBoundaryFlux
    rw [← integral_sub (hardyFluxDensity_integrable hV (hc n).continuous hd)
      (hardyFluxDensity_integrable hV (hc n).continuous hv)]
    apply norm_integral_le_of_norm_le (hd.sub hv).norm
    exact Eventually.of_forall fun t => by
      simpa only [mul_sub, star_sub, Complex.sub_re, Pi.sub_apply] using
        hardyFluxDensity_le hV (γ n t) (deriv (γ n) t - v t)
  apply tendsto_nhds_unique hleft
  simpa only [zero_add, sub_add_cancel,
    exteriorLevel_integral_divergence_eq_flux hE F (exteriorLevelRadius_one_lt _) hV, γ]
      using hdiff.add hfixed

/-- Normalize a nonzero velocity, assigning zero to zero velocity. -/
private def hardyFluxDirection (w : ℂ) : ℂ := ‖w‖⁻¹ • w

/-- A smooth map into the closed unit disk fixing zero and every unit vector. -/
private def hardyFluxRescale (w : ℂ) : ℂ := (2 / (1 + ‖w‖ ^ 2) : ℝ) • w

/-- The smooth normalization is continuously differentiable at the origin too. -/
private theorem hardyFluxRescale_contDiff : ContDiff ℝ 1 hardyFluxRescale := by
  have hsq : ContDiff ℝ 1 (fun w : ℂ => ‖w‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact (contDiff_const.div (contDiff_const.add hsq) (fun w => by positivity)).smul contDiff_id

/-- Composing a smooth compactly supported field with this normalization gives
an admissible perimeter test field. -/
private theorem hardyFluxRescale_test {U : ℂ → ℂ} (hu : ContDiff ℝ 1 U)
    (hs : HasCompactSupport U) : PerimeterTestField (hardyFluxRescale ∘ U) := by
  refine ⟨hardyFluxRescale_contDiff.comp hu,
    hs.comp_left (g := hardyFluxRescale) (by simp [hardyFluxRescale]), ?_⟩
  intro z
  rw [Function.comp_apply, hardyFluxRescale, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖U z‖ - 1)]

/-- Pairing the rescaled unit direction with the original vector gives its length. -/
private theorem hardyFluxRescale_pair (w : ℂ) :
    (hardyFluxRescale (hardyFluxDirection w) * star w).re = ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  have hn : ‖hardyFluxDirection w‖ = 1 := by
    simpa [hardyFluxDirection] using norm_smul_inv_norm (𝕜 := ℝ) hw
  have hfix : hardyFluxRescale (hardyFluxDirection w) = hardyFluxDirection w := by
    norm_num [hardyFluxRescale, hn]
  rw [hfix, hardyFluxDirection, smul_mul_assoc, Complex.star_def, Complex.mul_conj,
    ← Complex.sq_norm, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp

/-- The unit normal along a simple trace is represented by a measurable field
of norm at most one on the plane. -/
private theorem hardyFluxDirection_extend {γ v : ℝ → ℂ} (hγ : Continuous γ)
    (hi : Set.InjOn γ (Set.Ioc 0 (2 * Real.pi))) (hv : Integrable v hardyAngleMeasure) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ᵐ t ∂hardyAngleMeasure, f (γ t) = hardyFluxDirection (-Complex.I * v t) := by
  let I := Set.Ioc (0 : ℝ) (2 * Real.pi)
  have he : MeasurableEmbedding (I.domRestrict γ) :=
    hγ.continuousOn.measurableEmbedding measurableSet_Ioc hi
  have hm := hv.aemeasurable
  obtain ⟨u, hu, huγ⟩ := he.exists_measurable_extend
    (hm.measurable_mk.comp (measurable_subtype_coe (p := fun t => t ∈ I)))
    (fun _ => ⟨0⟩)
  let w : ℂ → ℂ := fun z => -Complex.I * u z
  have hw : Measurable w := by unfold w; fun_prop
  refine ⟨fun z => hardyFluxDirection (w z), hw.norm.inv.smul hw, ?_, ?_⟩
  · intro z
    by_cases hz : w z = 0
    · simp [hardyFluxDirection, hz]
    · exact le_of_eq (by
        simpa [hardyFluxDirection] using norm_smul_inv_norm (𝕜 := ℝ) hz)
  · have hI : ∀ᵐ t ∂hardyAngleMeasure, t ∈ I := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hI, hm.ae_eq_mk] with t ht hv'
    have hval : u (γ t) = hm.mk v t := congrFun huγ ⟨t, ht⟩
    simp only [w, hval, hv']

/-- Approximation by smooth compactly supported fields, followed by normalization. -/
private theorem hardyFluxRescale_approx {ν : Measure ℂ} [IsFiniteMeasure ν] {f : ℂ → ℂ}
    (hf : MemLp f 1 ν) :
    ∃ V : ℕ → ℂ → ℂ, (∀ n, PerimeterTestField (V n)) ∧
      ∀ᵐ z ∂ν, Tendsto (fun n => V n z) atTop (𝓝 (hardyFluxRescale (f z))) := by
  have happrox (n : ℕ) := hf.exist_eLpNorm_sub_le (by simp) le_rfl
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose U hs hu he using happrox
  have hε : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnorm : Tendsto (fun n => eLpNorm (U n - f) 1 ν) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact he n
  obtain ⟨σ, _, hσ⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hnorm).exists_seq_tendsto_ae
  refine ⟨fun n => hardyFluxRescale ∘ U (σ n), fun n =>
    hardyFluxRescale_test ((hu _).of_le (by decide)) (hs _), ?_⟩
  filter_upwards [hσ] with z hz
  exact (hardyFluxRescale_contDiff.continuous.tendsto _).comp hz

/-- The fluxes of a sequence of admissible test fields approach integrated speed. -/
private theorem hardyBoundaryFlux_approx {γ v : ℝ → ℂ} (hγ : Continuous γ)
    (hi : Set.InjOn γ (Set.Ioc 0 (2 * Real.pi))) (hv : Integrable v hardyAngleMeasure) :
    ∃ V : ℕ → ℂ → ℂ, (∀ n, PerimeterTestField (V n)) ∧
      Tendsto (fun n => hardyBoundaryFlux (V n) γ v) atTop
        (𝓝 (∫ t, ‖v t‖ ∂hardyAngleMeasure)) := by
  obtain ⟨f, hf, hbound, heq⟩ := hardyFluxDirection_extend hγ hi hv
  let : IsFiniteMeasure hardyAngleMeasure := by unfold hardyAngleMeasure; infer_instance
  have hmem : MemLp f 1 (hardyAngleMeasure.map γ) :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hbound)
  obtain ⟨V, hV, hlim⟩ := hardyFluxRescale_approx hmem
  have hlim' := ae_of_ae_map hγ.measurable.aemeasurable hlim
  refine ⟨V, hV, ?_⟩
  unfold hardyBoundaryFlux
  apply tendsto_integral_of_dominated_convergence (fun t => ‖v t‖) _ hv.norm
  · exact fun n => Eventually.of_forall (fun t => hardyFluxDensity_le (hV n) (γ t) (v t))
  · filter_upwards [hlim', heq] with t ht he
    rw [he] at ht
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (ht.mul (tendsto_const_nhds (x := star (-Complex.I * v t))))
    rw [hardyFluxRescale_pair, norm_mul, norm_neg, Complex.norm_I, one_mul] at h
    exact h
  · intro n
    apply Complex.continuous_re.comp_aestronglyMeasurable
    exact (((hV n).1.continuous.comp hγ).aestronglyMeasurable).mul
      ((aestronglyMeasurable_const.mul hv.aestronglyMeasurable).star)

/-- Bounded compactly supported smooth test fields recover integrated speed
from boundary flux along a bijective circular parametrisation. -/
theorem exterior_boundary_flux_sup_eq_speed {E : Set ℂ} {Φ : ℂ → ℂ}
    (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (hb : Set.BijOn Φ (Metric.sphere (0 : ℂ) 1) (frontier E))
    {v : ℝ → ℂ} (hv : Integrable v hardyAngleMeasure) :
    (⨆ (V : ℂ → ℂ) (_ : PerimeterTestField V),
      ENNReal.ofReal (hardyBoundaryFlux V (hardyExteriorCircle Φ 1) v)) =
      ENNReal.ofReal (∫ t, ‖v t‖ ∂hardyAngleMeasure) := by
  have htrace : hardyExteriorCircle Φ 1 = Φ ∘ circleMap 0 1 := by
    funext t
    simp [hardyExteriorCircle, hardyCirclePoint, circleMap]
  rw [htrace]
  have hγ : Continuous (Φ ∘ circleMap 0 1) := by
    apply hΦ.comp_continuous (by fun_prop)
    intro t
    simp
  have hi : Set.InjOn (Φ ∘ circleMap 0 1) (Set.Ioc 0 (2 * Real.pi)) := by
    apply hb.injOn.comp
    · rw [← Set.uIoc_of_le Real.two_pi_pos.le]
      exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)
    · exact fun t _ => circleMap_mem_sphere 0 zero_le_one t
  refine le_antisymm (iSup₂_le fun V hV => ?_) ?_
  · apply ENNReal.ofReal_le_ofReal
    unfold hardyBoundaryFlux
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hv.norm
      (Eventually.of_forall fun t => hardyFluxDensity_le hV _ (v t))
  · obtain ⟨V, hV, hlim⟩ := hardyBoundaryFlux_approx hγ hi hv
    exact le_of_tendsto (ENNReal.tendsto_ofReal hlim)
      (Eventually.of_forall fun n => le_iSup₂_of_le (V n) (hV n) le_rfl)

/-- The De Giorgi perimeter of the filled set equals the integrated boundary
speed of its conformal trace. -/
theorem exterior_perimeter_eq_boundary_speed {E : Set ℂ} (hE : IsCompact E)
    (F : ExteriorMap E) {Φ : ℂ → ℂ}
    (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖}) (heq : Set.EqOn Φ F.φ exteriorDisk)
    (hb : Set.BijOn Φ (Metric.sphere (0 : ℂ) 1) (frontier E))
    {v : ℝ → ℂ} (hv : Integrable v hardyAngleMeasure)
    (hlim : Tendsto (fun n =>
      ∫ t, ‖deriv (hardyExteriorCircle F.φ (exteriorLevelRadius n)) t - v t‖
        ∂hardyAngleMeasure) atTop (𝓝 0)) :
    deGiorgiPerimeter E = ENNReal.ofReal (∫ t, ‖v t‖ ∂hardyAngleMeasure) := by
  unfold deGiorgiPerimeter
  refine Eq.trans (iSup_congr fun V => iSup_congr fun hV => ?_)
    (exterior_boundary_flux_sup_eq_speed hΦ hb hv)
  rw [exterior_integral_divergence_eq_boundary_flux hE F hΦ heq hv hlim hV]

/-- The exterior derivative's radial Hardy norm gives the actual perimeter.
The square root is supplied by the analytic coefficient part of Lemma 5.3. -/
theorem exterior_perimeter_hardy_of_square {E : Set ℂ}
    (hE : FilledRectifiableJordanSet E) (hzero : (0 : ℂ) ∈ interior E)
    (F : ExteriorMap E) {D g : ℂ → ℂ} (hD : AnalyticOnNhd ℂ D unitDisk)
    (hg : AnalyticOnNhd ℂ g unitDisk)
    (hsq : Set.EqOn (fun z => g z ^ 2) D unitDisk)
    (hderiv : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹) :
    MemHardyH1 D ∧ deGiorgiPerimeter E < ⊤ ∧
      (deGiorgiPerimeter E).toReal / (2 * Real.pi * F.c) = (hardyH1 D).toReal := by
  obtain ⟨Φ, hΦ, heq, hb⟩ := exterior_jordan_extension hE hzero F
  have hBV := exterior_boundary_variation_finite hE hΦ hb
  have hH := exterior_hardy_of_boundary_variation F hΦ heq hBV hD hg hsq hderiv
  obtain ⟨v, hv, hlim, hnorm⟩ := exterior_tangent_L1_limit F hH hg hsq hderiv
  have hP := exterior_perimeter_eq_boundary_speed hE.1 F hΦ heq hb hv hlim
  have hp : 0 < 2 * Real.pi * F.c := mul_pos Real.two_pi_pos F.positive
  refine ⟨hH, ?_, ?_⟩
  · rw [hP]
    exact ENNReal.ofReal_lt_top
  · rw [hP, hnorm, ENNReal.toReal_ofReal (mul_nonneg hp.le ENNReal.toReal_nonneg),
      mul_div_cancel_left₀ _ (ne_of_gt hp)]

end RigidityBubbles

#print axioms RigidityBubbles.exteriorLevel_integral_divergence_eq_flux
#print axioms RigidityBubbles.exterior_integral_divergence_eq_boundary_flux
#print axioms RigidityBubbles.exterior_boundary_flux_sup_eq_speed
