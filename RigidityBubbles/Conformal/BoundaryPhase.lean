module

public import RigidityBubbles.Conformal.RigidityBoundary
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The boundary phase of the exterior conformal map

The function `G (z) = Φ' (1 / z)` has an analytic logarithm `L` which is continuous
on the closed disk. In the exterior angle `t`, with `z = e^{-it}`, the angle
`t + Im L` is the direction of the outward normal, so its derivative is the
curvature times the boundary speed. This gives the total curvature in the proof of
Proposition 2.1. With the jump condition it identifies the derivative of the phase
with a continuous function of the boundary speed, which is the starting point for
the regularity in `Conformal.BoundarySmoothness`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace RigidityBubbles

/-- A zero-free function on the closed disk which is analytic inside has a continuous
logarithm which is analytic inside. It is normalised by the principal value at the
centre. -/
theorem rigidity_logarithm_exists {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G unitDisk)
    (hcont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, G z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L unitDisk ∧
      ContinuousOn L (Metric.closedBall (0 : ℂ) 1) ∧
      EqOn (fun z => Complex.exp (L z)) G (Metric.closedBall (0 : ℂ) 1) ∧
      L 0 = Complex.log (G 0) := by
  classical
  let D := Metric.closedBall (0 : ℂ) 1
  have hzero : (0 : ℂ) ∈ D := by simp [D]
  have : ContractibleSpace D := Metric.contractibleSpace_closedBall (by norm_num)
  have : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
  have : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let x₀ : D := ⟨0, hzero⟩
  have hg0 : G x₀ ≠ 0 := hne _ x₀.property
  let g : C(D, ℂ) := ⟨D.domRestrict G, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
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
  refine ⟨L, hLa, hLc, hLe, ?_⟩
  simp only [L, dite_eq_left hzero]
  exact hf0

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
  have hg : Continuous g := by
    have hθ : Continuous (rigidityBoundaryPhase L) :=
      Complex.continuous_im.comp (hL.comp_continuous (continuous_rigidityRadialPoint 1)
        rigidityRadialPoint_one_mem)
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
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc, ← hexp (rigidityRadialPoint_one_mem t), hpolar]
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
  have hv : rigidityBoundarySpeed tr t ≠ 0 := ((rigidity_speed_regular tr).2 t).ne'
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
  obtain ⟨hc, hv⟩ := rigidity_speed_regular tr
  refine ⟨((continuous_const.mul hc).add (continuous_const.div₀ (continuous_const.mul hc)
    fun t => mul_ne_zero two_ne_zero (hv t).ne')).sub continuous_const, fun t => ?_⟩
  simp only [rigidityPhaseSlope, rigidityBoundarySpeed, rigidityRadialPoint_one_periodic t]

/-- An absolutely continuous phase with a continuous derivative representative
has that derivative everywhere. -/
theorem rigidity_phase_hasDerivAt {θ k : ℝ → ℝ}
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

end RigidityBubbles
