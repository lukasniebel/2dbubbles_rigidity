module

public import RigidityBubbles.Geometry.PohozaevOffsets
public import RigidityBubbles.Geometry.PohozaevStress
public import RigidityBubbles.Geometry.GreenMinkowskiArea
public import RigidityBubbles.Geometry.Rectifiable
public import RigidityBubbles.Geometry.TangentDisks
public import RigidityBubbles.Geometry.MinkowskiCurvature
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Pohozaev contour limits and winding

For `lem:pohozaev` (Lemma 2.2), we prove the stress integral limit,
equality of integrals differing by a primitive, positive boundary winding,
and the limit of the offset pole integrals. The contours approach the
boundary from the exterior.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- The unit normal converts the limiting complex stress to boundary flux. -/
private theorem pohozaev_trace_stress_algebra (z n : ℂ) (q : ℝ) (hn : ‖n‖ = 1) :
    (z * ((q : ℂ) * star n)^2 * (Complex.I * n)).im = planarDot z n * q^2 := by
  have hn' : n.re ^ 2 + n.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq n
    rw [hn] at h
    simp only [Complex.normSq_apply, one_pow] at h
    nlinarith [h]
  have hsre : (star n).re = n.re := by rw [Complex.star_def, Complex.conj_re]
  have hsim : (star n).im = -n.im := by rw [Complex.star_def, Complex.conj_im]
  simp only [pow_two, planarDot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hsre, hsim, Complex.I_re, Complex.I_im]
  linear_combination (z.re * n.re + z.im * n.im) * q^2 * hn'

/-- The bounded complex trace gives the integrable real Pohozaev boundary
integrand and identifies the limit of the offset stress integrals. -/
theorem BubbleSolution.pohozaev_offset_stress_limit (b : BubbleSolution) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hext : ∀ r ∈ Ioo (0 : ℝ) ρ, ∀ t, b.domain.pohozaevOffset r t ∈ b.domain.exterior)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo (0 : ℝ) ρ, ∀ t,
      ‖pohozaevComplexPartial b.ψ (b.domain.pohozaevOffset r t)‖ ≤ C)
    (htrace : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun r => pohozaevComplexPartial b.ψ (b.domain.pohozaevOffset r t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((b.normalDerivative t : ℂ) * star (b.domain.normal t)))) :
    IntervalIntegrable (fun t =>
      planarDot (b.domain.curve t) (b.domain.normal t) * (b.normalDerivative t)^2)
      volume 0 b.domain.length ∧
    Tendsto (fun r => b.domain.pohozaevLineIntegral r (pohozaevStress b))
      (𝓝[>] (0 : ℝ)) (𝓝 (boundaryFluxIntegral b)) := by
  let Q : ℝ → ℝ → ℝ := fun r t =>
    (pohozaevStress b (b.domain.pohozaevOffset r t) *
      deriv (b.domain.pohozaevOffset r) t).im
  let H : ℝ → ℝ := fun t =>
    planarDot (b.domain.curve t) (b.domain.normal t) * (b.normalDerivative t)^2
  have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (Q r)
      (volume.restrict (uIoc (0 : ℝ) b.domain.length)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with r hr hrρ
    have hn : Continuous b.domain.normal := by
      unfold JordanInterior.normal
      exact (continuous_const.mul b.domain.curve_C1.continuous_deriv_one).neg
    have hoff : Continuous (b.domain.pohozaevOffset r) := by
      unfold JordanInterior.pohozaevOffset
      exact b.domain.curve_C1.continuous.add (continuous_const.mul hn)
    have hs := b.pohozaev_stress_analytic.continuousOn.comp_continuous hoff
      (hext r ⟨hr, hrρ⟩)
    have hm : Measurable (fun t => pohozaevStress b (b.domain.pohozaevOffset r t) *
        deriv (b.domain.pohozaevOffset r) t) :=
      hs.measurable.mul (measurable_deriv _)
    exact (Complex.measurable_im.comp hm).aestronglyMeasurable
  have hbound' : ∃ B : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) b.domain.length → ‖Q r t‖ ≤ B := by
    obtain ⟨C, hC, hpartial⟩ := hbound
    obtain ⟨N, hN, hnormal⟩ := b.domain.pohozaev_normal_lipschitz
    let K : NNReal := ⟨N, hN⟩
    have hNL : LipschitzWith K b.domain.normal := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, Real.dist_eq]
      with_unfolding_all exact hnormal x y
    let M := ‖b.domain.curve 0‖ + b.domain.length + 1
    have hM : 0 ≤ M := by
      have hlen := b.domain.length_pos
      dsimp [M]
      positivity
    refine ⟨M * C^2 * (1 + N), ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < min ρ 1 from lt_min hρ zero_lt_one))] with r hr hrsmall
    have hrρ : r ∈ Ioo (0 : ℝ) ρ := ⟨hr, lt_of_lt_of_le hrsmall (min_le_left _ _)⟩
    have hr1 : r < 1 := lt_of_lt_of_le hrsmall (min_le_right _ _)
    filter_upwards [hNL.ae_differentiableAt_real] with t ht hti
    have hti' : t ∈ Ioc (0 : ℝ) b.domain.length := by
      simpa only [uIoc_of_le b.domain.length_pos.le] using hti
    have hcurve : ‖b.domain.curve t‖ ≤ ‖b.domain.curve 0‖ + b.domain.length := by
      have hc := b.domain.curve_lipschitz.dist_le_mul t 0
      rw [dist_eq_norm, Real.dist_eq] at hc
      simp only [NNReal.coe_one, one_mul, sub_zero, abs_of_nonneg hti'.1.le] at hc
      have htri := norm_add_le (b.domain.curve t - b.domain.curve 0) (b.domain.curve 0)
      simp only [sub_add_cancel] at htri
      linarith [hti'.2]
    have hoff : ‖b.domain.pohozaevOffset r t‖ ≤ M := by
      unfold JordanInterior.pohozaevOffset
      calc
        _ ≤ ‖b.domain.curve t‖ + ‖(r : ℂ) * b.domain.normal t‖ := norm_add_le _ _
        _ = ‖b.domain.curve t‖ + r := by
          rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr, b.domain.pohozaev_normal_norm, mul_one]
        _ ≤ M := by dsimp [M]; linarith
    have hd : deriv (b.domain.pohozaevOffset r) t =
        deriv b.domain.curve t + (r : ℂ) * deriv b.domain.normal t := by
      have hc := (b.domain.curve_C1.differentiable_one t).hasDerivAt
      have h := (hc.add (ht.hasDerivAt.const_mul (r : ℂ))).deriv
      with_unfolding_all exact h
    have hnd : ‖deriv b.domain.normal t‖ ≤ N := by
      with_unfolding_all exact norm_deriv_le_of_lipschitz hNL (x₀ := t)
    have hvel : ‖deriv (b.domain.pohozaevOffset r) t‖ ≤ 1 + N := by
      rw [hd]
      calc
        _ ≤ ‖deriv b.domain.curve t‖ + ‖(r : ℂ) * deriv b.domain.normal t‖ := norm_add_le _ _
        _ = 1 + r * ‖deriv b.domain.normal t‖ := by
          rw [b.domain.unit_speed, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        _ ≤ 1 + N := by
          nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hnd),
            mul_nonneg hN (show 0 ≤ 1 - r by linarith)]
    have hp := hpartial r hrρ t
    have hstress : ‖pohozaevStress b (b.domain.pohozaevOffset r t)‖ ≤ M * C^2 := by
      unfold pohozaevStress
      rw [Complex.norm_mul, norm_pow]
      exact mul_le_mul hoff (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _) hM
    calc
      ‖Q r t‖ = |(pohozaevStress b (b.domain.pohozaevOffset r t) *
          deriv (b.domain.pohozaevOffset r) t).im| := by simp only [Q, Real.norm_eq_abs]
      _ ≤ ‖pohozaevStress b (b.domain.pohozaevOffset r t) *
          deriv (b.domain.pohozaevOffset r) t‖ := Complex.abs_im_le_norm _
      _ = ‖pohozaevStress b (b.domain.pohozaevOffset r t)‖ *
          ‖deriv (b.domain.pohozaevOffset r) t‖ := Complex.norm_mul _ _
      _ ≤ M * C^2 * (1 + N) := mul_le_mul hstress hvel (norm_nonneg _) (by positivity)
  have hpoint : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) b.domain.length →
      Tendsto (fun r => Q r t) (𝓝[>] (0 : ℝ)) (𝓝 (H t)) := by
    obtain ⟨C, hC, hn⟩ := b.domain.pohozaev_normal_lipschitz
    let N : NNReal := ⟨C, hC⟩
    have hNL : LipschitzWith N b.domain.normal := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, Real.dist_eq]
      with_unfolding_all exact hn x y
    filter_upwards [htrace, hNL.ae_differentiableAt_real] with t ht hd _
    have hder (r : ℝ) : deriv (b.domain.pohozaevOffset r) t =
        deriv b.domain.curve t + (r : ℂ) * deriv b.domain.normal t := by
      have hc := (b.domain.curve_C1.differentiable_one t).hasDerivAt
      have h := (hc.add (hd.hasDerivAt.const_mul (r : ℂ))).deriv
      with_unfolding_all exact h
    have hoff : Tendsto (fun r : ℝ => b.domain.pohozaevOffset r t)
        (𝓝[>] (0 : ℝ)) (𝓝 (b.domain.curve t)) := by
      have hh : ContinuousAt (fun r : ℝ => b.domain.pohozaevOffset r t) 0 := by
        unfold JordanInterior.pohozaevOffset
        fun_prop
      simpa [JordanInterior.pohozaevOffset] using hh.tendsto.mono_left nhdsWithin_le_nhds
    have hvel : Tendsto (fun r : ℝ => deriv (b.domain.pohozaevOffset r) t)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv b.domain.curve t)) := by
      have hh : ContinuousAt (fun r : ℝ => deriv b.domain.curve t + (r : ℂ) * deriv b.domain.normal t) 0 := by fun_prop
      simpa only [hder, Complex.ofReal_zero, zero_mul, add_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
    have htan : deriv b.domain.curve t = Complex.I * b.domain.normal t := by
      simp only [JordanInterior.normal]
      ring_nf
      simp [Complex.I_sq]
    have hlimit := Complex.continuous_im.continuousAt.tendsto.comp ((hoff.mul (ht.pow 2)).mul hvel)
    have halgebra := pohozaev_trace_stress_algebra (b.domain.curve t) (b.domain.normal t)
      (b.normalDerivative t) (b.domain.pohozaev_normal_norm t)
    rw [← htan] at halgebra
    dsimp only [H]
    rw [← halgebra]
    simp only [Q, pohozaevStress] 
    with_unfolding_all exact hlimit
  have hi : IntervalIntegrable H volume 0 b.domain.length := by
    obtain ⟨B, hB⟩ := hbound'
    obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (𝓝[>] (0 : ℝ))
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hu.eventually (hmeas.and hB))
    let v : ℕ → ℝ := fun n => u (n + n₀)
    have hv : Tendsto v atTop (𝓝[>] (0 : ℝ)) := hu.comp (tendsto_add_atTop_nat n₀)
    have hgood (n : ℕ) := hn₀ (n + n₀) (by omega)
    let μ := volume.restrict (uIoc (0 : ℝ) b.domain.length)
    have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
    have hseq : ∀ᵐ t ∂μ, Tendsto (fun n => Q (v n) t) atTop (𝓝 (H t)) := by
      have hp := (ae_restrict_iff' measurableSet_uIoc).2 hpoint
      filter_upwards [hp] with t ht
      exact ht.comp hv
    have hseqmeas (n : ℕ) : AEStronglyMeasurable (Q (v n)) μ := (hgood n).1
    have hseqbound (n : ℕ) : ∀ᵐ t ∂μ, ‖Q (v n) t‖ ≤ B :=
      (ae_restrict_iff' measurableSet_uIoc).2 (hgood n).2
    have hm : AEStronglyMeasurable H μ := aestronglyMeasurable_of_tendsto_ae atTop hseqmeas hseq
    have hb : HasFiniteIntegral H μ :=
      hasFiniteIntegral_of_dominated_convergence (integrable_const B).hasFiniteIntegral hseqbound hseq
    exact intervalIntegrable_iff.mpr ⟨hm, hb⟩
  refine ⟨hi, ?_⟩
  obtain ⟨B, hB⟩ := hbound'
  change Tendsto (fun r => ∫ t in (0 : ℝ)..b.domain.length, Q r t)
    (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..b.domain.length, H t))
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) hmeas hB intervalIntegrable_const hpoint

/-- Along each exterior offset, an exact differential gives equal integrals
for the stress and its simple pole. -/
theorem JordanInterior.pohozaev_offset_integral_eq_of_primitive (D : JordanInterior)
    {r : ℝ} (hext : ∀ t, D.pohozaevOffset r t ∈ D.exterior) {f g F : ℂ → ℂ}
    (hF : ∀ z ∈ D.exterior, HasDerivAt F (f z - g z) z)
    (hf : ContinuousOn f D.exterior) (hg : ContinuousOn g D.exterior) :
    D.pohozaevLineIntegral r f = D.pohozaevLineIntegral r g := by
  let γ := D.pohozaevOffset r
  have hγ : ∃ K : NNReal, LipschitzWith K γ := by
    obtain ⟨C, hC, hnormal⟩ := D.pohozaev_normal_lipschitz
    let K : NNReal := ⟨1 + ‖(r : ℂ)‖ * C, by positivity⟩
    refine ⟨K, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have hc : ‖D.curve x - D.curve y‖ ≤ |x - y| := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        D.curve_lipschitz.dist_le_mul x y
    have hn := hnormal x y
    dsimp only [γ, K, NNReal.coe_mk]
    rw [dist_eq_norm, Real.dist_eq]
    have heq : D.pohozaevOffset r x - D.pohozaevOffset r y =
        (D.curve x - D.curve y) + (r : ℂ) * (D.normal x - D.normal y) := by
      simp only [JordanInterior.pohozaevOffset]
      ring
    rw [heq]
    calc
      _ ≤ ‖D.curve x - D.curve y‖ + ‖(r : ℂ) * (D.normal x - D.normal y)‖ := norm_add_le _ _
      _ = ‖D.curve x - D.curve y‖ + ‖(r : ℂ)‖ * ‖D.normal x - D.normal y‖ := by rw [Complex.norm_mul]
      _ ≤ (1 + ‖(r : ℂ)‖ * C) * |x - y| := by
        nlinarith [mul_nonneg (norm_nonneg (r : ℂ)) (sub_nonneg.mpr hn)]
  obtain ⟨K, hK⟩ := hγ
  have hperiod : γ D.length = γ 0 := by
    dsimp [γ, JordanInterior.pohozaevOffset, JordanInterior.normal]
    have hc := D.periodic 0
    have hd := D.deriv_periodic 0
    simpa using congrArg₂ (fun z v : ℂ => z + (r : ℂ) * (-(Complex.I * v))) hc hd
  have hA : AnalyticOnNhd ℂ F D.exterior := by
    apply DifferentiableOn.analyticOnNhd _ D.exterior_isOpen
    intro z hz
    exact (hF z hz).differentiableAt.differentiableWithinAt
  let S := γ '' uIcc (0 : ℝ) D.length
  have hS : IsCompact S := isCompact_uIcc.image hK.continuous
  have hSloc : LocallyLipschitzOn S F := by
    intro z hz
    have hzext : z ∈ D.exterior := by
      obtain ⟨t, _, rfl⟩ := hz
      exact hext t
    have ha : AnalyticAt ℝ F z := (hA z hzext).restrictScalars
    obtain ⟨L, U, hU, hL⟩ := ha.contDiffAt.exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hSloc.exists_lipschitzOnWith_of_compact hS
  have hγac : AbsolutelyContinuousOnInterval γ 0 D.length :=
    hK.lipschitzOnWith.absolutelyContinuousOnInterval
  have hFac : AbsolutelyContinuousOnInterval (fun t => (F (γ t)).im) 0 D.length := by
    have hcomp := hL.comp_absolutelyContinuousOnInterval
      (show MapsTo γ (uIcc (0 : ℝ) D.length) S from fun t ht => ⟨t, ht, rfl⟩) hγac
    exact Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hcomp
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      deriv (fun t => (F (γ t)).im) t = ((f (γ t) - g (γ t)) * deriv γ t).im := by
    filter_upwards [hK.ae_differentiableAt_real] with t ht
    have hd := ((hF (γ t) (hext t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ht.hasDerivAt
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
    have hfun : (Complex.imCLM ∘ F ∘ γ) = (fun t => (F (γ t)).im) := by
      funext s
      with_unfolding_all rfl
    have he := him.deriv
    rw [hfun] at he
    simpa only [Complex.imCLM_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using he
  have hint (v : ℂ → ℂ) (hv : ContinuousOn v D.exterior) : IntervalIntegrable
      (fun t => (v (γ t) * deriv γ t).im) volume 0 D.length := by
    have hd : IntervalIntegrable (deriv γ) volume 0 D.length := by
      apply MeasureTheory.IntegrableOn.intervalIntegrable
      apply Measure.integrableOn_of_bounded (isCompact_uIcc.measure_lt_top.ne)
        (stronglyMeasurable_deriv γ).aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun t => norm_deriv_le_of_lipschitz hK)
    have hvγ : ContinuousOn (fun t => v (γ t)) (uIcc (0 : ℝ) D.length) :=
      hv.comp' hK.continuous.continuousOn (fun t _ => hext t)
    have hm := hd.continuousOn_mul hvγ
    exact intervalIntegrable_iff.mpr (Complex.imCLM.integrable_comp hm.def')
  have hzero : (∫ t in (0 : ℝ)..D.length,
      ((f (γ t) - g (γ t)) * deriv γ t).im) = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..D.length, deriv (fun t => (F (γ t)).im) t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae] with t ht _
        exact ht.symm
      _ = (F (γ D.length)).im - (F (γ 0)).im := hFac.integral_deriv_eq_sub
      _ = 0 := by rw [hperiod, sub_self]
  have hsub := intervalIntegral.integral_sub (hint f hf) (hint g hg)
  simp only [← sub_mul, ← Complex.sub_im] at hsub
  change (∫ t in (0 : ℝ)..D.length, (f (γ t) * deriv γ t).im) =
    ∫ t in (0 : ℝ)..D.length, (g (γ t) * deriv γ t).im
  linarith


/-- A continuous weight has the ordinary density integral along a Green coordinate. -/
private theorem green_stieltjes_weight (D : JordanInterior) (i : Fin 2) (q : ℝ → ℝ)
    (hq : Continuous (fun t : Icc (0 : ℝ) D.length => q t)) :
    Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath i)
      (fun t => q t) univ =
      ∫ t in (0 : ℝ)..D.length, q t * deriv (fun s => D.greenCurve s i) t := by
  have hd := Winding.hasIntervalStieltjesDensity_of_absolutelyContinuous D.length_pos.le
    (Green.continuousBVCoordinate D.greenBVPath i)
    (fun t => D.greenCurve t i) (fun _ => rfl) (D.greenCurve_coordinate_ac i)
  rw [Green.intervalStieltjesIntegral_eq_integral_mul_of_density _ hd hq univ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have hsub := integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) D.length)
    measurableSet_Icc (f := fun t : ℝ => q t * deriv (fun s => D.greenCurve s i) t)
  calc
    _ = ∫ t in Icc (0 : ℝ) D.length,
        q t * deriv (fun s => D.greenCurve s i) t := hsub
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le D.length_pos.le]

/-- The pole integral on the original boundary is `2π` times its positive winding. -/
theorem JordanInterior.pohozaev_boundary_winding (D : JordanInterior) {p : ℂ}
    (hp : p ∈ D.interior) :
    D.pohozaevLineIntegral 0 (fun z => (z - p)⁻¹) = 2 * Real.pi := by
  let P := greenPlaneHomeomorph p
  have hpI : P ∈ Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior) := by
    rw [← D.greenInterior_eq]
    exact ⟨p, hp, rfl⟩
  obtain ⟨_, _, _, hrange, hclosed, hinj, horient⟩ := D.green_positive_orientation
  have hpnot : P ∉ Set.range D.greenPeriod := by
    rw [hrange]
    exact hpI.1
  have hw : Green.curveWinding D.length_pos.le D.greenPeriod P = 1 := by
    simpa using horient P hpI
  have hwinding := (Green.jordanBV_winding_integral 0 D.length D.length_pos
    D.greenBVPath hclosed hinj).2.1 P hpnot
  have hformula := hwinding.2
  change Green.curveWinding D.length_pos.le D.greenBVPath.val P = 1 at hw
  rw [hw] at hformula
  have hcoordinate : D.pohozaevLineIntegral 0 (fun z => (z - p)⁻¹) =
      Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath 1)
        (fun t => Green.windingKernel (D.greenPeriod t) P 0) univ -
      Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath 0)
        (fun t => Green.windingKernel (D.greenPeriod t) P 1) univ := by
    let q (j : Fin 2) (t : ℝ) := Green.windingKernel (D.greenCurve t) P j
    have hq (j : Fin 2) : Continuous (fun t : Icc (0 : ℝ) D.length => q j t) := by
      simpa only [q, JordanInterior.greenBVPath, JordanInterior.greenPeriod, Function.comp_apply]
        using (hwinding.1 j).1
    have hi (i j : Fin 2) : IntervalIntegrable
        (fun t => q j t * deriv (fun s => D.greenCurve s i) t) volume 0 D.length := by
      have hc : ContinuousOn (q j) (uIcc (0 : ℝ) D.length) := by
        rw [uIcc_of_le D.length_pos.le]
        exact continuousOn_iff_continuous_domRestrict.mpr (hq j)
      have h := (D.greenCurve_coordinate_ac i).intervalIntegrable_deriv.continuousOn_mul hc
      simpa only [mul_comm] using h
    change D.pohozaevLineIntegral 0 (fun z => (z - p)⁻¹) =
      Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath 1)
        (fun t => q 0 t) univ -
      Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath 0)
        (fun t => q 1 t) univ
    rw [green_stieltjes_weight D 1 (q 0) (hq 0),
      green_stieltjes_weight D 0 (q 1) (hq 1),
      ← intervalIntegral.integral_sub (hi 1 0) (hi 0 1)]
    unfold JordanInterior.pohozaevLineIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have hnorm : ‖D.greenCurve t - P‖ = ‖D.curve t - p‖ := by
      rw [← Winding.planeComplex.norm_map, map_sub]
      simp only [JordanInterior.greenCurve, Function.comp_apply, P,
        planeComplex_greenPlaneHomeomorph]
    have hp0 : P 0 = p.re := by
      rw [← Winding.planeComplex_re]
      change (Winding.planeComplex (greenPlaneHomeomorph p)).re = p.re
      rw [planeComplex_greenPlaneHomeomorph]
    have hp1 : P 1 = p.im := by
      rw [← Winding.planeComplex_im]
      change (Winding.planeComplex (greenPlaneHomeomorph p)).im = p.im
      rw [planeComplex_greenPlaneHomeomorph]
    have hoff : D.pohozaevOffset 0 = D.curve := by
      funext u
      simp [JordanInterior.pohozaevOffset]
    rw [hoff]
    dsimp only
    rw [(D.greenCurve_coordinate_derivatives t).1,
      (D.greenCurve_coordinate_derivatives t).2]
    simp only [q, Green.windingKernel, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      D.greenCurve_coordinates,
      hp0, hp1, hnorm, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
    ring
  rw [hcoordinate]
  rw [mul_one] at hformula
  with_unfolding_all exact hformula.symm

/-- The pole integrals on outward offsets converge to the integral on the original boundary. -/
theorem JordanInterior.pohozaev_offset_winding_limit (D : JordanInterior) {p : ℂ}
    (hp : p ∈ D.interior) :
    Tendsto (fun r => D.pohozaevLineIntegral r (fun z => (z - p)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 (D.pohozaevLineIntegral 0 (fun z => (z - p)⁻¹))) := by
  let Q : ℝ → ℝ → ℝ := fun r t =>
    (((D.pohozaevOffset r t - p)⁻¹) * deriv (D.pohozaevOffset r) t).im
  obtain ⟨C, hC, hnormalLip⟩ := D.pohozaev_normal_lipschitz
  let N : NNReal := ⟨C, hC⟩
  have hNL : LipschitzWith N D.normal := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Real.dist_eq]
    with_unfolding_all exact hnormalLip x y
  have hne (t : ℝ) : D.curve t - p ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hb : D.curve t ∈ frontier D.interior := by
      rw [D.boundary_eq]
      exact ⟨t, rfl⟩
    have hpi : p ∈ _root_.interior D.interior := by simpa only [D.interior_open.interior_eq] using hp
    exact (Set.disjoint_left.mp disjoint_interior_frontier) hpi (h ▸ hb)
  have hnormal : Continuous D.normal := by
    unfold JordanInterior.normal
    exact (continuous_const.mul D.curve_C1.continuous_deriv_one).neg
  have hmeas (r : ℝ) : AEStronglyMeasurable (Q r)
      (volume.restrict (uIoc (0 : ℝ) D.length)) := by
    have hoff : Continuous (D.pohozaevOffset r) := by
      unfold JordanInterior.pohozaevOffset
      exact D.curve_C1.continuous.add (continuous_const.mul hnormal)
    have hm : Measurable (fun t =>
        ((D.pohozaevOffset r t - p)⁻¹) * deriv (D.pohozaevOffset r) t) :=
      ((hoff.measurable.sub measurable_const).inv).mul (measurable_deriv _)
    exact (Complex.measurable_im.comp hm).aestronglyMeasurable
  have hbound : ∃ B δ : ℝ, 0 < δ ∧ ∀ r, |r| < δ →
      ∀ᵐ t ∂(volume : Measure ℝ), ‖Q r t‖ ≤ B := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp D.interior_open p hp
    have hdist (t : ℝ) : ε ≤ ‖D.curve t - p‖ := by
      apply le_of_not_gt
      intro ht
      have hc : D.curve t ∈ D.interior := hball (by simpa only [Metric.mem_ball, dist_eq_norm] using ht)
      have hb : D.curve t ∈ frontier D.interior := by
        rw [D.boundary_eq]
        exact ⟨t, rfl⟩
      exact (Set.disjoint_left.mp disjoint_interior_frontier)
        (by simpa only [D.interior_open.interior_eq] using hc) hb
    refine ⟨(ε / 2)⁻¹ * (1 + C), min (ε / 2) 1, lt_min (by positivity) zero_lt_one, ?_⟩
    intro r hr
    have hrε : |r| < ε / 2 := lt_of_lt_of_le hr (min_le_left _ _)
    have hr1 : |r| < 1 := lt_of_lt_of_le hr (min_le_right _ _)
    filter_upwards [hNL.ae_differentiableAt_real] with t ht
    have hd : deriv (D.pohozaevOffset r) t =
        deriv D.curve t + (r : ℂ) * deriv D.normal t := by
      have hc := (D.curve_C1.differentiable_one t).hasDerivAt
      have h := (hc.add (ht.hasDerivAt.const_mul (r : ℂ))).deriv
      with_unfolding_all exact h
    have hnormalder : ‖deriv D.normal t‖ ≤ C := by
      with_unfolding_all exact norm_deriv_le_of_lipschitz hNL (x₀ := t)
    have hvel : ‖deriv (D.pohozaevOffset r) t‖ ≤ 1 + C := by
      rw [hd]
      calc
        _ ≤ ‖deriv D.curve t‖ + ‖(r : ℂ) * deriv D.normal t‖ := norm_add_le _ _
        _ = 1 + |r| * ‖deriv D.normal t‖ := by
          rw [D.unit_speed, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + C := by
          nlinarith [mul_nonneg (abs_nonneg r) (sub_nonneg.mpr hnormalder),
            mul_nonneg hC (show 0 ≤ 1 - |r| by linarith)]
    have hsep : ε / 2 ≤ ‖D.pohozaevOffset r t - p‖ := by
      have htri := norm_sub_le (D.pohozaevOffset r t - p) ((r : ℂ) * D.normal t)
      have hid : (D.pohozaevOffset r t - p) - (r : ℂ) * D.normal t = D.curve t - p := by
        simp only [JordanInterior.pohozaevOffset]
        ring
      rw [hid, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        D.pohozaev_normal_norm, mul_one] at htri
      linarith [hdist t]
    have hrec : ‖(D.pohozaevOffset r t - p)⁻¹‖ ≤ (ε / 2)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hsep
    calc
      ‖Q r t‖ = |(((D.pohozaevOffset r t - p)⁻¹) * deriv (D.pohozaevOffset r) t).im| := by
        simp only [Q, Real.norm_eq_abs]
      _ ≤ ‖((D.pohozaevOffset r t - p)⁻¹) * deriv (D.pohozaevOffset r) t‖ := Complex.abs_im_le_norm _
      _ = ‖(D.pohozaevOffset r t - p)⁻¹‖ * ‖deriv (D.pohozaevOffset r) t‖ := Complex.norm_mul _ _
      _ ≤ (ε / 2)⁻¹ * (1 + C) := mul_le_mul hrec hvel (norm_nonneg _) (by positivity)
  have hpoint : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun r => Q r t) (𝓝[>] (0 : ℝ)) (𝓝 (Q 0 t)) := by
    filter_upwards [hNL.ae_differentiableAt_real] with t ht
    have hd (r : ℝ) : deriv (D.pohozaevOffset r) t =
        deriv D.curve t + (r : ℂ) * deriv D.normal t := by
      have hc := (D.curve_C1.differentiable_one t).hasDerivAt
      have h := (hc.add (ht.hasDerivAt.const_mul (r : ℂ))).deriv
      with_unfolding_all exact h
    have hcont : ContinuousAt (fun r : ℝ => D.pohozaevOffset r t - p) 0 := by
      unfold JordanInterior.pohozaevOffset
      fun_prop
    have hinv : Tendsto (fun r : ℝ => (D.pohozaevOffset r t - p)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((D.pohozaevOffset 0 t - p)⁻¹)) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).inv₀ (by simpa [JordanInterior.pohozaevOffset] using hne t)
    have hder : Tendsto (fun r : ℝ => deriv D.curve t + (r : ℂ) * deriv D.normal t)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv D.curve t)) := by
      have hh : ContinuousAt (fun r : ℝ => deriv D.curve t + (r : ℂ) * deriv D.normal t) 0 := by fun_prop
      simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
    have him := Complex.continuous_im.continuousAt.tendsto.comp (hinv.mul hder)
    simp only [Q, hd, JordanInterior.pohozaevOffset, Complex.ofReal_zero, zero_mul,
      add_zero] at him ⊢
    with_unfolding_all exact him
  obtain ⟨B, δ, hδ, hB⟩ := hbound
  change Tendsto (fun r => ∫ t in (0 : ℝ)..D.length, Q r t)
    (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..D.length, Q 0 t))
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Filter.Eventually.of_forall hmeas
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)] with r hr
    filter_upwards [hB r (abs_lt.mpr hr)] with t ht _
    exact ht
  · exact intervalIntegrable_const
  · filter_upwards [hpoint] with t ht _
    exact ht


#print axioms pohozaev_trace_stress_algebra
#print axioms BubbleSolution.pohozaev_offset_stress_limit
#print axioms green_stieltjes_weight
#print axioms JordanInterior.pohozaev_boundary_winding
#print axioms JordanInterior.pohozaev_offset_winding_limit

end RigidityBubbles
