module

public import RigidityBubbles.Conformal.RigidityBoundary
public import RigidityBubbles.Analytic.Coefficients
public import RigidityBubbles.Conformal.HardyCoefficientLeaves
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The conformal boundary energy for global rigidity

This module supplies the weighted boundary energy for `thm:globalWe3`
(Theorem 1.1).
The imaginary part of an analytic logarithm gives the tangent phase after
the angular rotation is removed. Its real angular derivative is determined
almost everywhere by the jump condition. Harmonic comparison of rotational
difference quotients gives the radial limits in the weighted Parseval identity.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace RigidityBubbles

/-- A continuous logarithm of a zero-free closed-disk function is analytic
on the open disk when the function is analytic there. -/
theorem rigidity_logarithm_exists {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G unitDisk)
    (hcont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, G z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L unitDisk ∧
      ContinuousOn L (Metric.closedBall (0 : ℂ) 1) ∧
      EqOn (fun z => Complex.exp (L z)) G (Metric.closedBall (0 : ℂ) 1) := by
  classical
  let D := Metric.closedBall (0 : ℂ) 1
  have hzero : (0 : ℂ) ∈ D := by simp [D]
  have : ContractibleSpace D := Metric.contractibleSpace_closedBall (by norm_num)
  have : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
  have : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let x₀ : D := ⟨0, hzero⟩
  have hg0 : G x₀ ≠ 0 := hne _ x₀.property
  let g : C(D, ℂ) := ⟨D.domRestrict G, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  obtain ⟨f, ⟨-, hf⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    g (Complex.exp_log hg0) (fun x => hne _ x.property)
  let L : ℂ → ℂ := fun z => if hz : z ∈ D then f ⟨z, hz⟩ else 0
  have hLc : ContinuousOn L D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert f.continuous using 1
    ext z
    simp [L]
  have hLe : EqOn (fun z => Complex.exp (L z)) G D := by
    intro z hz
    have he := congrFun hf ⟨z, hz⟩
    simpa [L, hz, g, Function.comp_def] using he
  have hsub : unitDisk ⊆ D := by
    intro z hz
    simp only [unitDisk, mem_ofPred_eq] at hz
    simp only [D, Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt hz
  have hopen : IsOpen unitDisk := by
    simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
      IsOpen {z : ℂ | ‖z‖ < 1})
  have hLa : AnalyticOnNhd ℂ L unitDisk := by
    intro z hz
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hwD : D ∈ 𝓝 w := mem_of_superset (hopen.mem_nhds hw) hsub
    have hc : ContinuousAt L w := hLc.continuousAt hwD
    have he : (Complex.exp ∘ L) =ᶠ[𝓝 w] G := by
      filter_upwards [hwD] with x hx
      exact hLe hx
    exact (HasDerivAt.of_comp_left hc (Complex.hasDerivAt_exp (L w))
      (hG w hw).differentiableAt.hasDerivAt (Complex.exp_ne_zero _) he).differentiableAt
  exact ⟨L, hLa, hLc, hLe⟩

/-- The phase of the reciprocal derivative, in the positive exterior angle. -/
def rigidityBoundaryPhase (L : ℂ → ℂ) (t : ℝ) : ℝ :=
  (L (rigidityRadialPoint 1 t)).im

/-- A continuous lift through the exponential inherits local Lipschitz
regularity from its projection by using local inverses of the exponential. -/
private theorem rigidity_lift_locallyLipschitz {g : ℝ → ℂ} (hg : Continuous g)
    (he : LocallyLipschitz (Complex.exp ∘ g)) : LocallyLipschitz g := by
  intro x
  have hd := Complex.hasStrictDerivAt_exp (g x)
  have hne := Complex.exp_ne_zero (g x)
  have hinv := hd.to_localInverse hne
  obtain ⟨K, U, hU, hK⟩ := hinv.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨M, V, hV, hM⟩ := he x
  have hleft := (hg.tendsto x).eventually (hd.eventually_left_inverse hne)
  have hpre : (Complex.exp ∘ g) ⁻¹' U ∈ 𝓝 x := he.continuous.continuousAt hU
  refine ⟨K * M, _, inter_mem hV (inter_mem hpre hleft), ?_⟩
  intro y hy z hz
  have hy' := hy.2.2
  have hz' := hz.2.2
  change edist (g y) (g z) ≤ _
  rw [← hy', ← hz']
  have hmap : MapsTo (Complex.exp ∘ g) (V ∩ (Complex.exp ∘ g) ⁻¹' U) U :=
    fun _ h => h.2
  exact (hK.comp (hM.mono inter_subset_left) hmap) ⟨hy.1, hy.2.1⟩ ⟨hz.1, hz.2.1⟩

/-- The boundary phase is locally absolutely continuous, since its unit
complex exponential is the Lipschitz unit tangent with the angular factor
removed. Differentiation gives signed curvature times speed minus one. -/
theorem rigidity_phase_curvature (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr) {L : ℂ → ℂ}
    (hL : ContinuousOn L (Metric.closedBall (0 : ℂ) 1))
    (hexp : EqOn (fun z => Complex.exp (L z)) tr.G (Metric.closedBall (0 : ℂ) 1)) :
    (∀ u v : ℝ, AbsolutelyContinuousOnInterval (rigidityBoundaryPhase L) u v) ∧
    (∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt (rigidityBoundaryPhase L)
      (b.curvature (coord.s t) * rigidityBoundarySpeed tr t - 1) t) := by
  let φ : ℝ → ℝ := fun t => t + rigidityBoundaryPhase L t
  let g : ℝ → ℂ := fun t => (φ t : ℂ) * Complex.I
  obtain ⟨hc, hv⟩ := rigidity_speed_regular tr
  have hmem (t : ℝ) : rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, rigidityRadialPoint, hardyCirclePoint,
      -Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hg : Continuous g := by
    have hp : Continuous (rigidityRadialPoint 1) := by
      unfold rigidityRadialPoint hardyCirclePoint
      fun_prop
    have hθ : Continuous (rigidityBoundaryPhase L) :=
      Complex.continuous_im.comp (hL.comp_continuous hp hmem)
    exact (Complex.continuous_ofReal.comp (continuous_id.add hθ)).mul continuous_const
  have hnormal : Complex.exp ∘ g = b.domain.normal ∘ coord.s := by
    funext t
    have hne : (rigidityBoundarySpeed tr t : ℂ) ≠ 0 := by exact_mod_cast (hv t).ne'
    have hpolar (w : ℂ) : Complex.exp (w.im * Complex.I) * (‖Complex.exp w‖ : ℂ) =
        Complex.exp w := by
      rw [Complex.norm_exp, Complex.ofReal_exp, mul_comm, ← Complex.exp_add, Complex.re_add_im]
    change Complex.exp (g t) = b.domain.normal (coord.s t)
    rw [coord.normal_eq, eq_div_iff hne]
    dsimp only [g, φ, rigidityBoundaryPhase, rigidityBoundarySpeed, hardyCirclePoint]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc, ← hexp (hmem t), hpolar]
  have hLip : LocallyLipschitz (b.domain.normal ∘ coord.s) := by
    obtain ⟨K, hK, hbound⟩ := b.domain.tangent_lipschitz
    have hn : LipschitzWith K.toNNReal b.domain.normal := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      have hsub : b.domain.normal s - b.domain.normal t =
          -(Complex.I * (deriv b.domain.curve s - deriv b.domain.curve t)) := by
        unfold JordanInterior.normal
        ring
      rw [dist_eq_norm, hsub, norm_neg, norm_mul, Complex.norm_I, one_mul, Real.dist_eq,
        Real.coe_toNNReal K hK]
      exact hbound s t
    have hs : ContDiff ℝ 1 coord.s := by
      apply contDiff_one_iff_deriv.mpr
      refine ⟨fun t => (coord.s_deriv t).differentiableAt, ?_⟩
      rw [show deriv coord.s = rigidityBoundarySpeed tr from funext fun t =>
        (coord.s_deriv t).deriv]
      exact hc
    exact hn.locallyLipschitz.comp hs.locallyLipschitz
  have hφac : ∀ u v : ℝ, AbsolutelyContinuousOnInterval φ u v := by
    intro u v
    have hl : LocallyLipschitz g :=
      rigidity_lift_locallyLipschitz hg (by rw [hnormal]; exact hLip)
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc (a := u) (b := v)) hl.locallyLipschitzOn
    have h := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
      hK.absolutelyContinuousOnInterval
    simpa only [Function.comp_def, Complex.imCLM_apply, g, Complex.mul_I_im,
      Complex.ofReal_re] using h
  have hθ : rigidityBoundaryPhase L = φ - id := by
    funext t
    change rigidityBoundaryPhase L t = t + rigidityBoundaryPhase L t - t
    ring
  have hφd : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ φ t := by
    have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n : ℕ,
        t ∈ uIcc (-(n : ℝ)) (n : ℝ) → DifferentiableAt ℝ φ t :=
      ae_all_iff.mpr fun n => (hφac (-(n : ℝ)) (n : ℝ)).ae_differentiableAt
    filter_upwards [hall] with t ht
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact ht n (mem_uIcc_of_le (abs_le.mp hn).1 (abs_le.mp hn).2)
  constructor
  · intro u v
    rw [hθ]
    exact (hφac u v).sub LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  · filter_upwards [rigidity_arc_ae coord b.curvature_ae, hφd] with t ht hdt
    have hder : deriv φ t = b.curvature (coord.s t) * rigidityBoundarySpeed tr t := by
      have h₁ : HasDerivAt (Complex.exp ∘ g)
          (Complex.exp (g t) * (((deriv φ t : ℝ) : ℂ) * Complex.I)) t :=
        (hdt.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp
      have h₂ : HasDerivAt (b.domain.normal ∘ coord.s)
          (-(Complex.I * (rigidityBoundarySpeed tr t •
            (-(b.curvature (coord.s t) : ℂ) * b.domain.normal (coord.s t))))) t :=
        ((ht.scomp t (coord.s_deriv t)).const_mul Complex.I).neg
      rw [hnormal] at h₁
      have h := h₁.unique h₂
      have hn : Complex.exp (g t) = b.domain.normal (coord.s t) := congrFun hnormal t
      rw [Complex.real_smul, ← hn] at h
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ Complex.I_ne_zero
      apply mul_left_cancel₀ (Complex.exp_ne_zero (g t))
      rw [h, Complex.ofReal_mul]
      ring
    rw [hθ, ← hder]
    exact hdt.hasDerivAt.sub (hasDerivAt_id t)

/-- The continuous function furnished by the jump for the angular phase derivative. -/
def rigidityPhaseSlope (b : BubbleSolution) {F : ExteriorMap (closure b.domain.interior)}
    (tr : RigidityExteriorTrace b.domain F) (t : ℝ) : ℝ :=
  b.pressure * rigidityBoundarySpeed tr t + b.weber / (2 * rigidityBoundarySpeed tr t) - 1

/-- The arc-length jump and reciprocal normal derivative identify the derivative
of the phase in angular coordinates almost everywhere. -/
theorem rigidity_phase_jump (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr) {L : ℂ → ℂ}
    (hκ : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt (rigidityBoundaryPhase L)
      (b.curvature (coord.s t) * rigidityBoundarySpeed tr t - 1) t)
    (hq : ∀ᵐ t ∂(volume : Measure ℝ),
      b.normalDerivative (coord.s t) = (rigidityBoundarySpeed tr t)⁻¹)
    (hjump : ∀ᵐ t ∂(volume : Measure ℝ),
      b.curvature (coord.s t) - b.weber / 2 * (b.normalDerivative (coord.s t))^2 =
        b.pressure) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      HasDerivAt (rigidityBoundaryPhase L) (rigidityPhaseSlope b tr t) t := by
  filter_upwards [hκ, hq, hjump] with t hk hq' hj
  have hz : rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, rigidityRadialPoint,
      hardyCirclePoint, -Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hv : rigidityBoundarySpeed tr t ≠ 0 := by
    exact norm_ne_zero_iff.mpr (tr.G_nonzero _ hz)
  have heq : b.curvature (coord.s t) * rigidityBoundarySpeed tr t - 1 =
      rigidityPhaseSlope b tr t := by
    rw [hq'] at hj
    dsimp [rigidityPhaseSlope]
    field_simp at hj ⊢
    nlinarith
  simpa only [← heq] using hk

/-- The function from the jump is a continuous periodic angular density. -/
theorem rigidity_phase_slope_continuous (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} (tr : RigidityExteriorTrace b.domain F) :
    Continuous (rigidityPhaseSlope b tr) ∧
      Function.Periodic (rigidityPhaseSlope b tr) (2 * Real.pi) := by
  have hpoint : Continuous (rigidityRadialPoint 1) := by
    unfold rigidityRadialPoint hardyCirclePoint
    fun_prop
  have hmem : ∀ t, rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro t
    simp [Metric.mem_closedBall, dist_zero_right, rigidityRadialPoint,
      hardyCirclePoint, -Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hspeed : Continuous (rigidityBoundarySpeed tr) := by
    have h := tr.G_continuous.comp_continuous hpoint hmem
    exact h.norm
  have hne : ∀ t, rigidityBoundarySpeed tr t ≠ 0 := by
    intro t
    exact norm_ne_zero_iff.mpr (tr.G_nonzero _ (hmem t))
  have hperiod : Function.Periodic (rigidityRadialPoint 1) (2 * Real.pi) := by
    intro t
    have h := congrArg (fun z : Circle => (z : ℂ)) (Circle.periodic_exp.sub_eq (-t))
    rw [rigidityRadialPoint, rigidityRadialPoint,
      show -(t + 2 * Real.pi) = -t - 2 * Real.pi by ring]
    exact congrArg (fun z => ((1 : ℝ) : ℂ) * z) h
  constructor
  · unfold rigidityPhaseSlope
    exact ((continuous_const.mul hspeed).add
      (continuous_const.div₀ (continuous_const.mul hspeed)
        (fun t => mul_ne_zero (by norm_num) (hne t)))).sub continuous_const
  · intro t
    simp only [rigidityPhaseSlope, rigidityBoundarySpeed, hperiod t]

/-- The rotational difference quotient of the harmonic phase in the disk,
with angle increasing in the positive exterior orientation. -/
private def rigidityPhaseQuotient (L : ℂ → ℂ) (h : ℝ) (z : ℂ) : ℝ :=
  h⁻¹ • ((L (z * hardyCirclePoint (-h))).im - (L z).im)

/-- An absolutely continuous phase with a continuous derivative representative
has that derivative everywhere. -/
private theorem rigidity_phase_hasDerivAt {θ k : ℝ → ℝ}
    (hAC : ∀ u v : ℝ, AbsolutelyContinuousOnInterval θ u v) (hk : Continuous k)
    (hd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt θ (k t) t) :
    ∀ t, HasDerivAt θ (k t) t := by
  have heq : θ = (fun t => (∫ x in (0 : ℝ)..t, k x) + θ 0) := by
    funext t
    have h : (∫ x in (0 : ℝ)..t, k x) = ∫ x in (0 : ℝ)..t, deriv θ x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with x hx _
      exact hx.deriv.symm
    rw [h, (hAC 0 t).integral_deriv_eq_sub]
    ring
  intro t
  have h := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
    (hk.stronglyMeasurableAtFilter volume (𝓝 t)) hk.continuousAt
  rw [heq]
  exact h.add_const (θ 0)

/-- Uniform approximation on the boundary follows from the mean value theorem
on a single period, enlarged to include the angular displacements. -/
private theorem rigidity_phase_quotient_boundary {L : ℂ → ℂ} {k : ℝ → ℝ}
    (hk : Continuous k) (hperiod : Function.Periodic k (2 * Real.pi))
    (hd : ∀ t, HasDerivAt (rigidityBoundaryPhase L) (k t) t) :
    TendstoUniformly (fun h t => rigidityPhaseQuotient L h (rigidityRadialPoint 1 t))
      k (𝓝[>] (0 : ℝ)) := by
  have hpair : Function.Periodic (fun t => (k t, rigidityRadialPoint 1 t)) (2 * Real.pi) := by
    intro t
    have h := congrArg (fun z : Circle => (z : ℂ)) (Circle.periodic_exp.sub_eq (-t))
    dsimp only
    rw [hperiod t, rigidityRadialPoint, rigidityRadialPoint,
      show -(t + 2 * Real.pi) = -t - 2 * Real.pi by ring]
    exact congrArg (fun z => (k t, ((1 : ℝ) : ℂ) * z)) h
  have hshift (u h : ℝ) : rigidityRadialPoint 1 u * hardyCirclePoint (-h) =
      rigidityRadialPoint 1 (u + h) := by
    simp only [rigidityRadialPoint, hardyCirclePoint, Complex.ofReal_one, one_mul,
      ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_add]
    congr 1
    ring
  have hc : Continuous (rigidityBoundaryPhase L) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hu : UniformContinuousOn k (Icc 0 (2 * Real.pi + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hk.continuousOn
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (by norm_num : (0 : ℝ) < 1))] with h hh
  intro t
  obtain ⟨u, hu, he⟩ := hpair.exists_mem_Ico₀ Real.two_pi_pos t
  have hk' : k t = k u := congrArg Prod.fst he
  have hp' : rigidityRadialPoint 1 t = rigidityRadialPoint 1 u := congrArg Prod.snd he
  have hpos : u < u + h := by linarith [hh.1]
  obtain ⟨c, hcu, hkc⟩ := exists_hasDerivAt_eq_slope (rigidityBoundaryPhase L) k
    hpos hc.continuousOn (fun x _ => hd x)
  rw [add_sub_cancel_left] at hkc
  have hvalue : rigidityPhaseQuotient L h (rigidityRadialPoint 1 u) = k c := by
    rw [rigidityPhaseQuotient, hshift, hkc, div_eq_inv_mul, smul_eq_mul]
    rfl
  rw [hk', hp', hvalue]
  have hh' := lt_min_iff.mp hh.2
  apply hclose
  · exact ⟨hu.1, by linarith [hu.2]⟩
  · constructor <;> linarith [hu.1, hu.2, hcu.1, hcu.2, hh'.2]
  · rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hcu.1)]
    linarith [hh'.1, hcu.2]

open InnerProductSpace in
/-- Rotations preserve the disk, so phase quotients are harmonic and
continuous up to the circle. -/
private theorem rigidity_phase_quotient_regular {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L unitDisk)
    (hcont : ContinuousOn L (Metric.closedBall (0 : ℂ) 1)) (h : ℝ) :
    ContinuousOn (rigidityPhaseQuotient L h) (Metric.closedBall (0 : ℂ) 1) ∧
    HarmonicOnNhd (rigidityPhaseQuotient L h) (Metric.ball (0 : ℂ) 1) := by
  let R : ℂ → ℂ := fun z => z * hardyCirclePoint (-h)
  have hnorm (z : ℂ) : ‖R z‖ = ‖z‖ := by
    rw [show R z = z * hardyCirclePoint (-h) from rfl, norm_mul,
      hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmap : MapsTo R (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right, hnorm] using hz
  constructor
  · have hR : Continuous R := by unfold R; fun_prop
    have hc := Complex.continuous_im.comp_continuousOn hcont
    exact ((hc.comp hR.continuousOn hmap).sub hc).const_smul h⁻¹
  · intro z hz
    have hz' : z ∈ unitDisk := by simpa [unitDisk, Metric.mem_ball] using hz
    have hr : R z ∈ unitDisk := by simpa only [unitDisk, mem_ofPred_eq, hnorm] using hz'
    have ha : AnalyticAt ℂ R z := analyticAt_id.mul analyticAt_const
    exact (((hL (R z) hr).comp ha).harmonicAt_im.sub
      (hL z hz').harmonicAt_im).const_smul

open InnerProductSpace in
/-- Harmonic comparison propagates the boundary distance estimate to the disk. -/
private theorem rigidity_phase_disk_distance {f g : ℂ → ℝ} {ε : ℝ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hf' : HarmonicOnNhd f (Metric.ball 0 1))
    (hg' : HarmonicOnNhd g (Metric.ball 0 1))
    (hb : ∀ t, dist (f (rigidityRadialPoint 1 t)) (g (rigidityRadialPoint 1 t)) ≤ ε)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) : dist (f z) (g z) ≤ ε := by
  have hs (w : ℂ) (hw : w ∈ frontier (Metric.ball (0 : ℂ) 1)) : |f w - g w| ≤ ε := by
    rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
    have he : rigidityRadialPoint 1 (-w.arg) = w := by
      simpa only [rigidityRadialPoint, hardyCirclePoint, neg_neg, hw] using
        Complex.norm_mul_exp_arg_mul_I w
    have h := hb (-w.arg)
    rw [he, Real.dist_eq] at h
    exact h
  let u := f - g
  have hc : ContinuousOn u (closure (Metric.ball (0 : ℂ) 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact hf.sub hg
  have hu : HarmonicOnNhd u (Metric.ball 0 1) := hf'.sub hg'
  have hpos : u z - ε ≤ 0 := pohozaev_harmonic_nonpos_of_frontier
    Metric.isOpen_ball Metric.isBounded_ball (hc.sub continuousOn_const)
    (hu.sub (harmonicOnNhd_const ε))
    (fun w hw => sub_nonpos.mpr ((le_abs_self _).trans (hs w hw))) hz
  have hneg : -u z - ε ≤ 0 := pohozaev_harmonic_nonpos_of_frontier
    Metric.isOpen_ball Metric.isBounded_ball (hc.neg.sub continuousOn_const)
    (hu.neg.sub (harmonicOnNhd_const ε))
    (fun w hw => sub_nonpos.mpr ((neg_le_abs _).trans (hs w hw))) hz
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨neg_le.mp (sub_nonpos.mp hneg), sub_nonpos.mp hpos⟩

/-- The angular derivative in the open disk has the sign of the reciprocal
coordinate, which rotates by minus the exterior angle. -/
private theorem rigidity_phase_quotient_interior {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L unitDisk) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    Tendsto (fun h => rigidityPhaseQuotient L h z) (𝓝[>] (0 : ℝ))
      (𝓝 (-(z * deriv L z).re)) := by
  let f : ℝ → ℂ := fun t => z * hardyCirclePoint (-t)
  have hf0 : f 0 = z := by simp [f, hardyCirclePoint]
  have hf : HasDerivAt f (-(z * Complex.I)) 0 := by
    simpa [f, hardyCirclePoint] using
      (((hasDerivAt_id' (0 : ℝ)).fun_neg.ofReal_comp.mul_const Complex.I).cexp.const_mul z)
  have hdL : HasDerivAt L (deriv L z) (f 0) := by
    rw [hf0]
    exact (hL z (by simpa [unitDisk, Metric.mem_ball] using hz)).differentiableAt.hasDerivAt
  have him : HasDerivAt (fun t => (L (f t)).im) (-(z * deriv L z).re) 0 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdL.comp 0 hf)
    have heq : deriv L z * -(z * Complex.I) = -(z * deriv L z * Complex.I) := by ring
    simpa only [Function.comp_def, Complex.imCLM_apply, heq, Complex.neg_im,
      Complex.mul_I_im] using h
  have hs := him.tendsto_slope_zero_right
  simp only [zero_add, hf0] at hs
  exact hs

/-- The radial limit of the negative angular phase derivative is uniform.
Rotational difference quotients converge uniformly on the boundary by the
mean value theorem and remain uniformly close throughout the disk by the
harmonic maximum principle. -/
theorem rigidity_radial_phase_limit {L : ℂ → ℂ} {k : ℝ → ℝ}
    (hL : AnalyticOnNhd ℂ L unitDisk)
    (hcont : ContinuousOn L (Metric.closedBall (0 : ℂ) 1))
    (hAC : ∀ u v : ℝ, AbsolutelyContinuousOnInterval (rigidityBoundaryPhase L) u v)
    (hk : Continuous k) (hperiod : Function.Periodic k (2 * Real.pi))
    (hderiv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt (rigidityBoundaryPhase L) (k t) t) :
    TendstoUniformly
      (fun (r t : ℝ) => (rigidityRadialPoint r t * deriv L (rigidityRadialPoint r t)).re)
      (fun t => -k t) (𝓝[<] (1 : ℝ)) := by
  have hd := rigidity_phase_hasDerivAt hAC hk hderiv
  have hb := rigidity_phase_quotient_boundary hk hperiod hd
  have hreg := rigidity_phase_quotient_regular hL hcont
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hsmall : 0 < ε / 5 := by positivity
  have hgood := Metric.tendstoUniformly_iff.mp hb (ε / 5) hsmall
  obtain ⟨h, hh⟩ := hgood.exists
  have hint : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dist (rigidityPhaseQuotient L h z) (-(z * deriv L z).re) ≤ 2 * (ε / 5) := by
    intro z hz
    have hlim := rigidity_phase_quotient_interior hL hz
    apply le_of_tendsto (tendsto_const_nhds.dist hlim)
    filter_upwards [hgood] with h' hh'
    apply rigidity_phase_disk_distance (hreg h).1 (hreg h').1 (hreg h).2 (hreg h').2 _ hz
    intro t
    have ht := dist_triangle_left (rigidityPhaseQuotient L h (rigidityRadialPoint 1 t))
      (rigidityPhaseQuotient L h' (rigidityRadialPoint 1 t)) (k t)
    linarith [hh t, hh' t]
  have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous (hreg h).1
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 5) hsmall
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1),
    Ioo_mem_nhdsLT (by linarith : 1 - δ < 1)] with r hr hr'
  intro t
  have hnorm : ‖hardyCirclePoint (-t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz : rigidityRadialPoint r t ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, rigidityRadialPoint, norm_mul, hnorm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have hw : rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, rigidityRadialPoint, hnorm]
  have hdw : dist (rigidityRadialPoint 1 t) (rigidityRadialPoint r t) < δ := by
    rw [dist_eq_norm, rigidityRadialPoint, rigidityRadialPoint, ← sub_mul,
      ← Complex.ofReal_sub, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr.2)]
    linarith [hr'.1]
  have hdq := hclose _ hw _ (Metric.ball_subset_closedBall hz) hdw
  rw [← dist_neg_neg, neg_neg]
  apply lt_of_le_of_lt (dist_triangle4 _ (rigidityPhaseQuotient L h (rigidityRadialPoint 1 t))
    (rigidityPhaseQuotient L h (rigidityRadialPoint r t)) _)
  linarith [hh t, hint _ hz]

/-- The analytic square root associated with a logarithm of the reciprocal
exterior derivative has a zero linear coefficient. -/
theorem rigidity_square_root_series {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L unitDisk)
    (hexp : EqOn (fun z => Complex.exp (L z)) tr.G (Metric.closedBall (0 : ℂ) 1)) :
    ∃ a : ℕ → ℂ, DiskSeries (fun z => Complex.exp (L z / 2)) a ∧ a 1 = 0 := by
  obtain ⟨Q, hQ, hd⟩ := exteriorDerivative_diskSeries F
  obtain ⟨hA, _, hA', _⟩ := exteriorCoefficientFunction_analytic_data F hQ hd
  have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hL0 := (hL 0 h0).differentiableAt.hasDerivAt
  have hA0 := (((hA 0 h0).differentiableAt.hasDerivAt).const_sub (1 : ℂ)).const_mul (F.c : ℂ)
  have heq : (fun w => Complex.exp (L w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => (F.c : ℂ) * (1 - exteriorCoefficientFunction F w)) := by
    apply (hL0.cexp.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hA0.continuousAt).mp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ)
      (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with w hw hw0
    have hn : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hz : w⁻¹ ∈ exteriorDisk := by
      change 1 < ‖w⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).2 hn
    have h := (tr.G_eq w⁻¹ hz).trans (exteriorDerivative_eq_one_sub_coeff F hQ hd w⁻¹ hz)
    rw [inv_inv] at h
    exact (hexp (Metric.ball_subset_closedBall hw)).trans h
  have hder : deriv L 0 = 0 := by
    have h := heq.deriv_eq
    rw [hL0.cexp.deriv, hA0.deriv, hA', neg_zero, mul_zero] at h
    exact (mul_eq_zero_iff_left (Complex.exp_ne_zero _)).mp h
  have hs : AnalyticOnNhd ℂ (fun z => Complex.exp (L z / 2)) unitDisk := by
    intro z hz
    exact ((hL z hz).div_const (c := 2)).cexp'
  obtain ⟨ha, _, ha1⟩ := diskTaylorCoeff_spec hs
  refine ⟨_, ha, ?_⟩
  rw [ha1, (hL0.div_const 2).cexp.deriv, hder, zero_div, mul_zero]

/-- Ordinary Parseval at the boundary of the disk, obtained by radial
limits from the disk series. -/
theorem rigidity_boundary_parseval {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : DiskSeries f a)
    (hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    HasSum (fun n => ‖a n‖ ^ 2)
      (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)) := by
  have hradial : hardyH2Sq f = coeffSqSum a := by
    exact hardyH2Sq_eq_coeffSqSum ha
  have hboundary : hardyH2Sq f = ENNReal.ofReal
      (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)) := by
    let R : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hR : ∀ k, 0 < R k ∧ R k < 1 := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hd : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one hd).2 (by linarith)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      dsimp [R]
      constructor <;> linarith
    have hRt : Tendsto R atTop (𝓝 1) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      have ht' : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        convert ht using 1
        funext k
        norm_num [Function.comp_def, Nat.cast_add, add_assoc]
      simpa [R] using (tendsto_const_nhds.sub ht')
    have hsq : EqOn (fun z => f z ^ 2) (fun z => f z ^ 2) unitDisk := by
      intro z hz
      rfl
    have hfirst : Tendsto (fun n => radialMean 1 (fun z => f z ^ 2) (R n))
        atTop (𝓝 (hardyH2Sq f)) := by
      have ht := disk_square_radialMean_tendsto (diskSeries_analytic ha) hsq hR hRt
      rwa [hardyH2Sq_eq_hardyH1_of_diskSquare hsq]
    have hsecond : Tendsto (fun n => radialMean 1 (fun z => f z ^ 2) (R n))
        atTop (𝓝 (ENNReal.ofReal
          (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)))) := by
      let q : ℝ → ℝ := fun t => ‖f (hardyCirclePoint t)‖ ^ 2
      have hper : Function.Periodic q (2 * Real.pi) := by
        intro t
        have he := congrArg (fun z : Circle => (z : ℂ)) (Circle.periodic_exp t)
        have hp : hardyCirclePoint (t + 2 * Real.pi) = hardyCirclePoint t := by
          exact he
        simp only [q, hp]
      have hangle : (∫ t in (0 : ℝ)..(2 * Real.pi), q (-t)) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), q t := by
        rw [intervalIntegral.integral_comp_neg]
        have hi := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
        simpa using hi
      obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ ^ 2 ≤ B := by
        obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) 1).bddAbove_image (hcont.norm.pow 2))
        exact ⟨B, fun z hz => hB ⟨z, hz, rfl⟩⟩
      let p : ℝ → ℝ → ℂ := fun r t => (r : ℂ) * hardyCirclePoint t
      have hp_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℝ) :
          p r t ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [p, Metric.mem_closedBall, dist_zero_right, hardyCirclePoint,
          Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_of_nonneg hr0, hr1]
      have hp_cont (r : ℝ) : Continuous (p r) := by
        dsimp [p, hardyCirclePoint]
        fun_prop
      let V : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (‖f (p (R n) t)‖ ^ 2)
      let W : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖f (p 1 t)‖ ^ 2)
      let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
      have hv (n : ℕ) : Measurable (V n) := by
        have hc := hcont.comp_continuous (hp_cont (R n)) (hp_mem (R n) (hR n).1.le (hR n).2.le)
        exact (ENNReal.continuous_ofReal.comp (hc.norm.pow 2)).measurable
      have hb (n : ℕ) : V n ≤ᵐ[μ] fun _ => ENNReal.ofReal B := by
        exact Filter.Eventually.of_forall (fun t => ENNReal.ofReal_le_ofReal
          (hB _ (hp_mem (R n) (hR n).1.le (hR n).2.le t)))
      have hfin : (∫⁻ _ : ℝ, ENNReal.ofReal B ∂μ) ≠ ⊤ := by
        rw [lintegral_const]
        apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        simpa [μ] using (measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ))
          (b := 2 * Real.pi)).ne
      have hpoint : ∀ᵐ t ∂μ, Tendsto (fun n => V n t) atTop (𝓝 (W t)) := by
        apply Filter.Eventually.of_forall
        intro t
        have hp : Tendsto (fun n => p (R n) t) atTop (𝓝 (p 1 t)) := by
          exact ((Complex.continuous_ofReal.tendsto 1).comp hRt).mul_const _
        have hf := (hcont (p 1 t) (hp_mem 1 (by norm_num) (by norm_num) t)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
            (Filter.Eventually.of_forall (fun n => hp_mem (R n) (hR n).1.le (hR n).2.le t)))
        exact (ENNReal.continuous_ofReal.tendsto _).comp (hf.norm.pow 2)
      have hi := tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal B)
        hv hb hfin hpoint
      have hi' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (2 * Real.pi)))
        hi (Or.inr ENNReal.ofReal_ne_top)
      have hq : Continuous q := by
        have hc := hcont.comp_continuous (hp_cont 1) (hp_mem 1 (by norm_num) (by norm_num))
        simpa only [q, p, Pi.pow_def, Function.comp_def, Complex.ofReal_one, one_mul] using
          hc.norm.pow 2
      have hqi : IntegrableOn q (Set.Ioc 0 (2 * Real.pi)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (hq.intervalIntegrable 0 (2 * Real.pi))
      have hq0 : 0 ≤ᵐ[μ] q := Filter.Eventually.of_forall (fun _ => sq_nonneg _)
      have hW : (∫⁻ t, W t ∂μ) = ENNReal.ofReal (∫ t, q t ∂μ) := by
        simpa [W, p, q] using (ofReal_integral_eq_lintegral_ofReal hqi hq0).symm
      convert hi' using 1
      · funext n
        simp [radialMean, V, μ, p, hardyCirclePoint, norm_pow]
      · rw [hW, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
        congr 1
        simp only [rigidityAngleMean, rigidityRadialPoint, Complex.ofReal_one, one_mul]
        dsimp only [q] at hangle
        rw [hangle, intervalIntegral.integral_of_le Real.two_pi_pos.le]
        simp [μ, q, div_eq_mul_inv, mul_comm]
    exact tendsto_nhds_unique hfirst hsecond
  have hsum : Summable (fun n => ‖a n‖ ^ 2) := by
    have hc : coeffSqSum a ≠ ⊤ := by
      rw [← hradial, hboundary]
      exact ENNReal.ofReal_ne_top
    unfold coeffSqSum at hc
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hc
  have hnonneg : 0 ≤ rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2) := by
    unfold rigidityAngleMean
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall Real.two_pi_pos.le
      (fun _ => sq_nonneg _)) Real.two_pi_pos.le
  have heq : (∑' n, ‖a n‖ ^ 2) =
      rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2) := by
    have he : ENNReal.ofReal (∑' n, ‖a n‖ ^ 2) = ENNReal.ofReal
        (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsum]
      exact hradial.symm.trans hboundary
    have ht := congrArg ENNReal.toReal he
    simpa [ENNReal.toReal_ofReal (tsum_nonneg (fun n => sq_nonneg _)),
      ENNReal.toReal_ofReal hnonneg] using ht
  simpa only [heq] using hsum.hasSum

/-- The boundary modulus squared of the exponential half-logarithm is the
exterior speed, so ordinary Parseval gives the angular perimeter average. -/
theorem rigidity_perimeter_parseval {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F)
    {L : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : DiskSeries (fun z => Complex.exp (L z / 2)) a)
    (hcont : ContinuousOn L (Metric.closedBall (0 : ℂ) 1))
    (hexp : EqOn (fun z => Complex.exp (L z)) tr.G (Metric.closedBall (0 : ℂ) 1)) :
    HasSum (fun n => ‖a n‖ ^ 2) (rigidityAngleMean (rigidityBoundarySpeed tr)) := by
  have hc : ContinuousOn (fun z => Complex.exp (L z / 2))
      (Metric.closedBall (0 : ℂ) 1) := (hcont.div_const 2).cexp
  have hnorm : (fun t => ‖Complex.exp (L (rigidityRadialPoint 1 t) / 2)‖ ^ 2) =
      rigidityBoundarySpeed tr := by
    funext t
    have hz : rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, rigidityRadialPoint, hardyCirclePoint,
        -Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have hs : ∀ w : ℂ, Complex.exp (w / 2) ^ 2 = Complex.exp w := by
      intro w
      rw [pow_two, ← Complex.exp_add, show w / 2 + w / 2 = w by ring]
    rw [← Complex.norm_pow, hs, rigidityBoundarySpeed, ← hexp hz]
  simpa only [hnorm] using rigidity_boundary_parseval ha hc

/-- Apply boundary Parseval to a disk series after rescaling by an interior radius. -/
private theorem rigidity_interior_parseval {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : DiskSeries f a) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasSum (fun n => ‖a n‖ ^ 2 * r ^ (2 * n))
      (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint r t)‖ ^ 2)) := by
  let g : ℂ → ℂ := fun w => f ((r : ℂ) * w)
  have hmap : MapsTo (fun w => (r : ℂ) * w) (Metric.closedBall 0 1) unitDisk := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    change ‖(r : ℂ) * w‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le hw) hr'
  have hg : DiskSeries g (fun n => a n * (r : ℂ) ^ n) := by
    intro w hw
    have hw' : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (show ‖w‖ < 1 from hw)
    apply (ha _ (hmap hw')).congr_fun
    intro n
    rw [mul_pow, mul_assoc]
  have hc : ContinuousOn g (Metric.closedBall 0 1) :=
    (diskSeries_analytic ha).continuousOn.comp (by fun_prop) hmap
  have h := rigidity_boundary_parseval hg hc
  have he (t : ℝ) : g (rigidityRadialPoint 1 t) = f (rigidityRadialPoint r t) := by
    simp [g, rigidityRadialPoint]
  simp only [he] at h
  apply h.congr_fun
  intro n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow,
    Nat.mul_comm 2 n, pow_mul]

/-- Polarization for a multiple of a complex number. -/
private theorem rigidity_norm_polarization (u c : ℂ) :
    ‖u + c * u‖^2 - ‖u - c * u‖^2 = 4 * c.re * ‖u‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Multiplying a disk series derivative by its variable weights each coefficient
by its degree. -/
private theorem rigidity_euler_series {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : DiskSeries f a) :
    DiskSeries (fun z => z * deriv f z) (fun n => (n : ℂ) * a n) := by
  intro z hz
  apply (hasSum_nat_add_iff' 1).mp
  convert (diskSeries_deriv ha z hz).mul_left z using 1
  · funext n
    simp only [pow_succ]
    ring
  · simp

/-- The exact degree-weighted Parseval identity on an interior circle. -/
private theorem rigidity_weighted_interior {a : ℕ → ℂ} {L : ℂ → ℂ}
    (ha : DiskSeries (fun z => Complex.exp (L z / 2)) a)
    (hL : AnalyticOnNhd ℂ L unitDisk) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ‖a n‖^2 * r ^ (2 * n))
      (rigidityAngleMean (fun t => ‖Complex.exp (L (rigidityRadialPoint r t))‖ *
        (rigidityRadialPoint r t * deriv L (rigidityRadialPoint r t)).re) / 2) := by
  let f : ℂ → ℂ := fun z => Complex.exp (L z / 2)
  let g : ℂ → ℂ := fun z => z * deriv f z
  have hg : DiskSeries g (fun n => (n : ℂ) * a n) := rigidity_euler_series ha
  have hp : DiskSeries (f + g) (fun n => a n + (n : ℂ) * a n) := by
    intro z hz
    apply ((ha z hz).add (hg z hz)).congr_fun
    intro n
    rw [add_mul]
  have hm : DiskSeries (f - g) (fun n => a n - (n : ℂ) * a n) := by
    intro z hz
    apply ((ha z hz).sub (hg z hz)).congr_fun
    intro n
    rw [sub_mul]
  let P : ℝ → ℝ := fun t => ‖(f + g) (rigidityRadialPoint r t)‖^2
  let M : ℝ → ℝ := fun t => ‖(f - g) (rigidityRadialPoint r t)‖^2
  have hs : HasSum (fun n : ℕ => (n : ℝ) * ‖a n‖^2 * r ^ (2 * n))
      ((1/4 : ℝ) * (rigidityAngleMean P - rigidityAngleMean M)) := by
    apply (((rigidity_interior_parseval hp hr hr').sub
      (rigidity_interior_parseval hm hr hr')).mul_left (1/4 : ℝ)).congr_fun
    intro n
    rw [← sub_mul, rigidity_norm_polarization, Complex.natCast_re]
    ring
  have hmem (t : ℝ) : rigidityRadialPoint r t ∈ unitDisk := by
    change ‖rigidityRadialPoint r t‖ < 1
    simpa [rigidityRadialPoint, hardyCirclePoint, -Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr'
  have hdiff : (fun t => P t - M t) = fun t =>
      2 * (‖Complex.exp (L (rigidityRadialPoint r t))‖ *
        (rigidityRadialPoint r t * deriv L (rigidityRadialPoint r t)).re) := by
    have hfg (z : ℂ) (hz : z ∈ unitDisk) : g z = (z * deriv L z / 2) * f z := by
      have hd := (((hL z hz).differentiableAt.hasDerivAt).div_const 2).cexp.deriv
      dsimp only [g, f]
      rw [hd]
      ring
    have hnorm (z : ℂ) : ‖f z‖^2 = ‖Complex.exp (L z)‖ := by
      unfold f
      rw [← Complex.norm_pow, pow_two, ← Complex.exp_add, show L z / 2 + L z / 2 = L z by ring]
    funext t
    dsimp only [P, M, Pi.add_apply, Pi.sub_apply]
    rw [hfg _ (hmem t), rigidity_norm_polarization, hnorm, Complex.div_ofNat_re]
    ring
  have hrp : Continuous (rigidityRadialPoint r) := by
    unfold rigidityRadialPoint hardyCirclePoint
    fun_prop
  have hP : Continuous P :=
    ((diskSeries_analytic hp).continuousOn.comp_continuous hrp hmem).norm.pow 2
  have hM : Continuous M :=
    ((diskSeries_analytic hm).continuousOn.comp_continuous hrp hmem).norm.pow 2
  have heq : rigidityAngleMean P - rigidityAngleMean M =
      2 * rigidityAngleMean (fun t => ‖Complex.exp (L (rigidityRadialPoint r t))‖ *
        (rigidityRadialPoint r t * deriv L (rigidityRadialPoint r t)).re) := by
    unfold rigidityAngleMean
    rw [← sub_div, ← intervalIntegral.integral_sub (hP.intervalIntegrable _ _)
      (hM.intervalIntegrable _ _), hdiff, intervalIntegral.integral_const_mul]
    ring
  convert hs using 1
  rw [heq]
  ring

/-- Passage to the limit in a family of power series with nonnegative terms. -/
private theorem rigidity_nonnegative_radial_limit {b : ℕ → ℝ} {A : ℝ → ℝ} {B : ℝ}
    (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun n => b n * r ^ (2 * n)) (A r))
    (ht : Tendsto A (𝓝[<] 1) (𝓝 B)) : HasSum b B := by
  have hup : ∀ s : Finset ℕ, ∑ n ∈ s, b n ≤ B := by
    intro s
    have hlim : Tendsto (fun r : ℝ => ∑ n ∈ s, b n * r ^ (2 * n)) (𝓝[<] 1)
        (𝓝 (∑ n ∈ s, b n)) := by
      apply tendsto_finsetSum
      intro n _
      have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (hid.pow (2 * n)).const_mul (b n)
    apply le_of_tendsto_of_tendsto hlim ht
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hh := hs r hr.1 hr.2
    rw [← hh.tsum_eq]
    exact hh.summable.sum_le_tsum s (fun n _ => mul_nonneg (hb n) (pow_nonneg hr.1.le _))
  have hsum := summable_of_sum_le (f := b) hb hup
  have hlo : B ≤ ∑' n, b n := by
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hh := hs r hr.1 hr.2
    rw [← hh.tsum_eq]
    exact hh.summable.tsum_le_tsum
      (fun n => mul_le_of_le_one_right (hb n) (pow_le_one₀ hr.1.le hr.2.le)) hsum
  rw [le_antisymm hlo (hsum.tsum_le_of_sum_le hup)]
  exact hsum.hasSum

/-- Pair the radial angular derivative with the squared boundary modulus
of the analytic square root and take the radial limit. -/
theorem rigidity_weighted_parseval {a : ℕ → ℂ} {L : ℂ → ℂ} {k : ℝ → ℝ}
    (ha : DiskSeries (fun z => Complex.exp (L z / 2)) a)
    (hL : AnalyticOnNhd ℂ L unitDisk)
    (hcont : ContinuousOn L (Metric.closedBall (0 : ℂ) 1))
    (hk : Continuous k)
    (hrad : TendstoUniformly
      (fun (r t : ℝ) => (rigidityRadialPoint r t * deriv L (rigidityRadialPoint r t)).re)
      (fun t => -k t) (𝓝[<] (1 : ℝ))) :
    HasSum (fun n : ℕ => (n : ℝ) * ‖a n‖ ^ 2)
      (-rigidityAngleMean (fun t => ‖Complex.exp (L (rigidityRadialPoint 1 t))‖ * k t) / 2) := by
  let w : ℂ → ℝ := fun z => ‖Complex.exp (L z)‖
  let d : ℝ → ℝ → ℝ := fun r t => (rigidityRadialPoint r t * deriv L (rigidityRadialPoint r t)).re
  let F : ℝ → ℝ → ℝ := fun r t => w (rigidityRadialPoint r t) * d r t
  let v : ℝ → ℝ := fun t => w (rigidityRadialPoint 1 t) * k t
  refine rigidity_nonnegative_radial_limit (A := fun r => rigidityAngleMean (F r) / 2)
    (fun n => by positivity) (fun _ hr hr' => rigidity_weighted_interior ha hL hr hr') ?_
  have hw : ContinuousOn w (Metric.closedBall (0 : ℂ) 1) := hcont.cexp.norm
  have hmem (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (t : ℝ) :
      rigidityRadialPoint r t ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, rigidityRadialPoint, hardyCirclePoint, -Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr'
  have hopen : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 := Ioo_mem_nhdsLT (by norm_num)
  have hm : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (F r)
      (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
    filter_upwards [hopen] with r hr
    have hrp : Continuous (rigidityRadialPoint r) := by
      unfold rigidityRadialPoint hardyCirclePoint
      fun_prop
    have hinside (t : ℝ) : rigidityRadialPoint r t ∈ unitDisk := by
      change ‖rigidityRadialPoint r t‖ < 1
      simpa [rigidityRadialPoint, hardyCirclePoint, -Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] using hr.2
    have hd : Continuous (d r) :=
      Complex.continuous_re.comp (hrp.mul (hL.deriv.continuousOn.comp_continuous hrp hinside))
    exact ((hw.comp_continuous hrp (hmem r hr.1 hr.2.le)).mul hd).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hw
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hk.continuousOn
  have hb : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ uIoc (0 : ℝ) (2 * Real.pi) → ‖F r t‖ ≤ |C| * (|K| + 1) := by
    filter_upwards [hopen, Metric.tendstoUniformly_iff.mp hrad 1 (by norm_num)] with r hr hd
    filter_upwards with t ht
    dsimp only [F]
    rw [norm_mul]
    apply mul_le_mul ((hC _ (hmem r hr.1 hr.2.le t)).trans (le_abs_self _)) _
      (norm_nonneg _) (abs_nonneg _)
    have h1 : dist (-k t) (d r t) < 1 := hd t
    have h2 := hK t (uIoc_subset_uIcc ht)
    have h3 := dist_triangle_left (d r t) 0 (-k t)
    rw [dist_zero_right, dist_zero_right, norm_neg] at h3
    linarith [le_abs_self K]
  have hlim : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      Tendsto (fun r => F r t) (𝓝[<] (1 : ℝ)) (𝓝 (-v t)) := by
    filter_upwards with t _
    have hr : Continuous (fun r => rigidityRadialPoint r t) := by
      unfold rigidityRadialPoint
      fun_prop
    have hpt := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hr.tendsto 1).mono_left nhdsWithin_le_nhds) (hopen.mono
        (fun r hr => hmem r hr.1 hr.2.le t))
    have hwt := (hw _ (hmem 1 (by norm_num) le_rfl t)).tendsto.comp hpt
    have hdt : Tendsto (fun r => d r t) (𝓝[<] 1) (𝓝 (-k t)) := hrad.tendsto_at t
    simpa only [F, v, Function.comp_def, mul_neg] using hwt.mul hdt
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (f := fun t => -v t) (fun _ => |C| * (|K| + 1)) hm hb intervalIntegrable_const hlim
  rw [intervalIntegral.integral_neg] at ht
  simpa only [rigidityAngleMean, F, d, w, v, neg_div] using (ht.div_const (2 * Real.pi)).div_const 2

/-- Pair the angular jump density with the speed and use the pressure
identity to express that average in terms of the squared-speed gap. -/
theorem rigidity_boundary_energy (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} (tr : RigidityExteriorTrace b.domain F)
    {L : ℂ → ℂ}
    (hexp : EqOn (fun z => Complex.exp (L z)) tr.G (Metric.closedBall (0 : ℂ) 1))
    (hp : rigidityAngleMean (rigidityBoundarySpeed tr) = b.domain.length / (2 * Real.pi))
    (hpressure : b.pressure = b.domain.length / (2 * Real.pi) - b.weber / 2) :
    -rigidityAngleMean (fun t =>
      ‖Complex.exp (L (rigidityRadialPoint 1 t))‖ * rigidityPhaseSlope b tr t) =
      (b.weber / 2 - b.domain.length / (2 * Real.pi)) *
        (rigidityAngleMean (fun t => (rigidityBoundarySpeed tr t)^2) - 1) := by
  obtain ⟨hc, hv⟩ := rigidity_speed_regular tr
  have heq : (fun t => ‖Complex.exp (L (rigidityRadialPoint 1 t))‖ *
      rigidityPhaseSlope b tr t) =
      (fun t => b.pressure * (rigidityBoundarySpeed tr t)^2 + b.weber / 2 -
        rigidityBoundarySpeed tr t) := by
    funext t
    have hz : rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, rigidityRadialPoint, hardyCirclePoint,
        -Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have hspeed : ‖Complex.exp (L (rigidityRadialPoint 1 t))‖ =
        rigidityBoundarySpeed tr t := congrArg norm (hexp hz)
    rw [hspeed, rigidityPhaseSlope]
    field_simp [(hv t).ne']
  have havg : rigidityAngleMean (fun t =>
      b.pressure * (rigidityBoundarySpeed tr t)^2 + b.weber / 2 -
        rigidityBoundarySpeed tr t) =
      b.pressure * rigidityAngleMean (fun t => (rigidityBoundarySpeed tr t)^2) +
        b.weber / 2 - rigidityAngleMean (rigidityBoundarySpeed tr) := by
    have hsq : Continuous (fun t => b.pressure * (rigidityBoundarySpeed tr t)^2) :=
      continuous_const.mul (hc.pow 2)
    have hsum : Continuous (fun t =>
        b.pressure * (rigidityBoundarySpeed tr t)^2 + b.weber / 2) :=
      hsq.add continuous_const
    unfold rigidityAngleMean
    rw [intervalIntegral.integral_sub (hsum.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add (hsq.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    field_simp [Real.pi_ne_zero]
  rw [heq, havg, hp, hpressure]
  ring

end RigidityBubbles

#print axioms RigidityBubbles.rigidity_logarithm_exists
#print axioms RigidityBubbles.rigidity_phase_curvature
#print axioms RigidityBubbles.rigidity_phase_jump
#print axioms RigidityBubbles.rigidity_phase_slope_continuous
#print axioms RigidityBubbles.rigidity_radial_phase_limit
#print axioms RigidityBubbles.rigidity_square_root_series
#print axioms RigidityBubbles.rigidity_boundary_parseval
#print axioms RigidityBubbles.rigidity_perimeter_parseval
#print axioms RigidityBubbles.rigidity_weighted_parseval
#print axioms RigidityBubbles.rigidity_boundary_energy
