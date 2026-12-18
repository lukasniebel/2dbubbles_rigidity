module

public import RigidityBubbles.Euler.Model
public import RigidityBubbles.Conformal.RigidityBoundary
public import RigidityBubbles.Conformal.ExteriorBoundaryPotential
public import RigidityBubbles.Geometry.UnitCirclePotential
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax

/-! # The stream function of a stationary bubble

For a stationary bubble the conjugate velocity `U₁ − iU₂` is holomorphic in
the fluid, because the flow is incompressible and irrotational. The fluid
domain is not simply connected, so a stream function `ψ` with `U = ∇⊥ψ`
exists only if the flux of `U` around the bubble vanishes. Here this follows
from the kinematic condition `U·n = 0`.

Let `Φ` be the exterior conformal map of the bubble. The function
`ζ ↦ ζ · conj(U(Φ(ζ))) · Φ′(ζ)` is holomorphic outside the unit disc,
continuous up to the circle, and tends to `−iα` at infinity. On the circle
its real part is the normal velocity times the boundary speed, which
vanishes. The maximum principle forces it to be the constant `−iα`; its real
part, the flux, is zero. Hence `ψ = α log |Φ⁻¹|` is a single-valued stream
function: `∇⊥ψ = U` in the fluid, `ψ` vanishes on the interface and
`ψ = α log|x| + O(1)` at infinity.
-/

@[expose] public section

noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- The fluid domain of a Jordan interior is connected. -/
theorem JordanInterior.exterior_isConnected (D : JordanInterior) : IsConnected D.exterior := by
  have hE : FilledRectifiableJordanSet (closure D.interior) := D.filled_rectifiable_closure
  obtain ⟨γ, hγ, hperiod, hinj, hγrange⟩ := hE.2.2.2.1
  have hregions := jordan_curve_compl_two_regions hγ hperiod hinj
  rw [hγrange] at hregions
  obtain ⟨A, B, hA, hAc, hB, hBc, hAB, hcover⟩ := hregions
  exact isConnected_exterior_of_two_regions hE.1.isClosed hE.2.2.1 hA hAc hB hBc hAB hcover

/-- The interface lies in the closure of the fluid domain. -/
theorem JordanInterior.curve_mem_closure_exterior (D : JordanInterior) (s : ℝ) :
    D.curve s ∈ closure D.exterior := by
  rw [JordanInterior.exterior, closure_compl]
  apply D.frontier_not_mem_interior_closure
  rw [D.boundary_eq]
  exact mem_range_self s

/-- The interface does not meet the fluid domain. -/
theorem JordanInterior.curve_not_mem_exterior (D : JordanInterior) (s : ℝ) :
    D.curve s ∉ D.exterior := by
  intro h
  apply h
  apply frontier_subset_closure
  rw [D.boundary_eq]
  exact mem_range_self s

/-- `Re (conj a · b)` is the Euclidean scalar product. -/
theorem planarDot_eq_re (a b : ℂ) : planarDot a b = (star a * b).re := by
  simp [planarDot, Complex.mul_re]

namespace StationaryBubbleFlow

variable (f : StationaryBubbleFlow)

/-- The velocity is differentiable in the fluid. -/
theorem U_hasFDerivAt {z : ℂ} (hz : z ∈ f.domain.exterior) :
    HasFDerivAt f.U (fderiv ℝ f.U z) z :=
  ((f.U_C1.differentiableOn (by norm_num)).differentiableAt
    (f.domain.exterior_isOpen.mem_nhds hz)).hasFDerivAt

/-- A real-linear map of the plane is determined by its values at `1` and `i`. -/
theorem real_linear_apply (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [show (v.re : ℂ) + v.im * Complex.I = v.re • (1 : ℂ) + v.im • Complex.I by
    simp [Complex.real_smul], map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- The conjugate velocity `U₁ − iU₂` is holomorphic in the fluid
(Cauchy–Riemann equations from `∇·U = 0` and `curl U = 0`). -/
theorem conj_velocity_hasDerivAt {z : ℂ} (hz : z ∈ f.domain.exterior) :
    HasDerivAt (fun w => star (f.U w)) (star (fderiv ℝ f.U z 1)) z := by
  have hU := f.U_hasFDerivAt hz
  have hconj : HasFDerivAt (fun w => star (f.U w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f.U z)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hU
  have hdiv := f.incompressible z hz
  have hcurl := f.irrotational z hz
  simp only [planarDivergence] at hdiv
  simp only [planarCurl] at hcurl
  have hB : fderiv ℝ f.U z Complex.I = -Complex.I * fderiv ℝ f.U z 1 := by
    apply Complex.ext <;> simp <;> linarith
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ hconj ?_
  ext1 v
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.comp_apply, real_linear_apply (fderiv ℝ f.U z) v, hB]
  apply Complex.ext <;> simp

/-- Far from the bubble, `z · conj(U z)` is close to `−iα`. -/
theorem far_field_conj (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z ∈ f.domain.exterior, R ≤ ‖z‖ →
      ‖z * star (f.U z) + Complex.I * f.circulation‖ ≤ ε := by
  obtain ⟨R, hR⟩ := f.far_field ε hε
  refine ⟨max R 1, fun z hz hRz => ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hRz)
  have h := hR z hz ((le_max_left _ _).trans hRz)
  have hz0' : z ≠ 0 := norm_pos_iff.mp hz0
  have hkey : z * star (f.U z) + Complex.I * f.circulation =
      z * star (f.U z - ((f.circulation / ‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z)) := by
    have hn : (z * star z : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn0 : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hz0 2).ne'
    simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_sub]
    have : z * ((f.circulation / ‖z‖ ^ 2 : ℝ) * (-Complex.I * (starRingEnd ℂ) z)) =
        -Complex.I * f.circulation * (z * starRingEnd ℂ z) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [this, ← Complex.star_def, hn, mul_div_assoc, div_self hn0]
    ring
  rw [hkey, norm_mul]
  calc ‖z‖ * ‖star (f.U z - ((f.circulation / ‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z))‖
      = ‖z‖ * ‖f.U z - ((f.circulation / ‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z)‖ := by
        rw [norm_star]
    _ ≤ ‖z‖ * (ε / ‖z‖) := mul_le_mul_of_nonneg_left h hz0.le
    _ = ε := by field_simp

/-- The pulled-back complex velocity is the point vortex: for every exterior
map `F` of the bubble, `ζ · conj(U(F ζ)) · F′(ζ) = −iα` outside the unit disc.
In particular the flux of `U` around the bubble vanishes. -/
theorem pullback_velocity (F : ExteriorMap (closure f.domain.interior)) :
    ∀ ζ ∈ exteriorDisk,
      ζ * star (f.U (F.φ ζ)) * deriv F.φ ζ = -(Complex.I * f.circulation) := by
  obtain ⟨tr⟩ := rigidity_exterior_trace_exists f.domain F
  obtain ⟨coord⟩ := rigidity_arc_coordinate_exists tr
  obtain ⟨Rr, hRa, hRs, hR⟩ := F.exists_analytic_laurent_regular_part
  have hc := F.positive
  have hc' : (F.c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hext := f.domain.exterior_isOpen
  -- the function on the punctured closed disc
  let Ψ : ℂ → ℂ := fun w => w⁻¹ * star (f.U (tr.Φ w⁻¹)) * tr.G w
  let a : ℂ := -(Complex.I * f.circulation)
  let H : ℂ → ℂ := Function.update Ψ 0 a
  have hinv : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → w⁻¹ ∈ exteriorDisk := by
    intro w hw0 hw
    simp only [exteriorDisk, mem_ofPred_eq, norm_inv]
    exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw0, hw⟩
  have hinvle : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → w⁻¹ ∈ {z : ℂ | 1 ≤ ‖z‖} := by
    intro w hw0 hw
    simp only [mem_ofPred_eq, norm_inv]
    exact one_le_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw0, hw⟩
  have hΦmaps : MapsTo tr.Φ {z : ℂ | 1 ≤ ‖z‖} (closure f.domain.exterior) := by
    intro z hz
    rcases (show 1 ≤ ‖z‖ from hz).lt_or_eq with h1 | h1
    · rw [tr.Φ_eq (show z ∈ exteriorDisk from h1)]
      exact subset_closure (F.bijective.mapsTo (show z ∈ exteriorDisk from h1))
    · obtain ⟨s, hs⟩ := tr.Φ_boundary.mapsTo (show z ∈ Metric.sphere (0 : ℂ) 1 by
        simp [h1.symm])
      rw [← hs]
      exact f.domain.curve_mem_closure_exterior s
  have hGcont := tr.G_continuous
  -- continuity on the punctured closed disc
  have hΨcont : ContinuousOn Ψ (closedBall (0 : ℂ) 1 \ {0}) := by
    have hi : ContinuousOn (fun w : ℂ => w⁻¹) (closedBall (0 : ℂ) 1 \ {0}) :=
      continuousOn_inv₀.mono (fun w hw => hw.2)
    have hmaps : MapsTo (fun w : ℂ => w⁻¹) (closedBall (0 : ℂ) 1 \ {0}) {z : ℂ | 1 ≤ ‖z‖} :=
      fun w hw => hinvle w hw.2 (by simpa using hw.1)
    have hΦ := tr.Φ_continuous.comp hi hmaps
    have hU := (f.U_continuous.comp hΦ (hΦmaps.comp hmaps)).star
    exact (hi.mul hU).mul (hGcont.mono sdiff_subset)
  -- differentiability on the punctured open disc
  have hΨdiff : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → DifferentiableAt ℂ Ψ w := by
    intro w hw0 hw
    have hwe := hinv w hw0 hw
    have hz := F.bijective.mapsTo hwe
    have h1 : DifferentiableAt ℂ (fun v : ℂ => v⁻¹) w := differentiableAt_inv hw0
    have h2 : DifferentiableAt ℂ F.φ w⁻¹ := (F.analytic _ hwe).differentiableAt
    have h3 : DifferentiableAt ℂ (fun v => star (f.U v)) (F.φ w⁻¹) :=
      (f.conj_velocity_hasDerivAt hz).differentiableAt
    have h4 : DifferentiableAt ℂ tr.G w :=
      (tr.G_analytic w (by simpa [unitDisk] using hw)).differentiableAt
    have h6 : DifferentiableAt ℂ (fun v : ℂ => F.φ v⁻¹) w := h2.comp w h1
    have h5 : DifferentiableAt ℂ (fun v => star (f.U (F.φ v⁻¹))) w :=
      DifferentiableAt.comp (g := fun v => star (f.U v)) w h3 h6
    have hd : DifferentiableAt ℂ (fun v => v⁻¹ * star (f.U (F.φ v⁻¹)) * tr.G v) w :=
      (h1.mul h5).mul h4
    apply hd.congr_of_eventuallyEq
    have hopen : IsOpen {v : ℂ | v ≠ 0 ∧ ‖v‖ < 1} :=
      isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hw0, hw⟩] with v hv
    show v⁻¹ * star (f.U (tr.Φ v⁻¹)) * tr.G v = _
    rw [tr.Φ_eq (hinv v hv.1 hv.2)]
  -- the limit at the centre
  have hG0 : tr.G 0 = F.c := by
    have hs := rigidity_exterior_derivative_series tr 0 (by simp [unitDisk])
    have h0 := hasSum_single
      (f := fun n : ℕ => (F.c : ℂ) * exteriorDerivativeCoeff F n * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [zero_pow hn])
    simp only [pow_zero, mul_one] at h0
    rw [hs.unique h0]
    simp [exteriorDerivativeCoeff]
  have hlim : Tendsto Ψ (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
    -- far-field limit of `z conj(U z)` along `z = F(1/w)`
    obtain ⟨M, hM⟩ := exteriorMap_large_preimage_bound F
    have hfar : Tendsto (fun w => F.φ w⁻¹ * star (f.U (F.φ w⁻¹))) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨R₀, hR₀⟩ := f.far_field_conj (ε / 2) (half_pos hε)
      set T : ℝ := max 2 (|R₀| / F.c + M + 1)
      have hT : 0 < T := lt_of_lt_of_le two_pos (le_max_left _ _)
      refine ⟨min 1 (1 / T), by positivity, fun w hw0 hw => ?_⟩
      rw [dist_zero_right] at hw
      have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
      have hwe := hinv w hw0 hw1
      have hwT : T < ‖w⁻¹‖ := by
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have h1 : ‖w‖ < T⁻¹ := by
          rw [← one_div]
          exact lt_of_lt_of_le hw (min_le_right _ _)
        rw [norm_inv]
        exact (lt_inv_comm₀ hpos hT).mp h1
      have h2 : 2 ≤ ‖w⁻¹‖ := (le_max_left _ _).trans hwT.le
      have hb := hM _ h2
      have hbig : R₀ ≤ ‖F.φ w⁻¹‖ := by
        have : |R₀| / F.c + M + 1 < ‖w⁻¹‖ := lt_of_le_of_lt (le_max_right _ _) hwT
        have h3 : |R₀| / F.c < ‖F.φ w⁻¹‖ / F.c := by linarith
        rw [div_lt_div_iff_of_pos_right hc] at h3
        exact (le_abs_self R₀).trans h3.le
      have h := hR₀ _ (F.bijective.mapsTo hwe) hbig
      rw [dist_eq_norm]
      simp only [a, sub_neg_eq_add]
      linarith
    have hRc : ContinuousAt Rr 0 := (hRa 0 (by simp [unitDisk])).continuousAt
    have hden : Tendsto (fun w => (F.c : ℂ) * (1 + w * Rr w)) (𝓝[≠] (0 : ℂ))
        (𝓝 ((F.c : ℂ) * (1 + 0 * Rr 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_id.mul hRc.tendsto))).mono_left nhdsWithin_le_nhds
    have hG : Tendsto tr.G (𝓝[≠] (0 : ℂ)) (𝓝 (tr.G 0)) :=
      (tr.G_analytic 0 (by simp [unitDisk])).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htot := (hfar.mul hG).div hden (by simp [hc'])
    · simp only [zero_mul, add_zero, mul_one, hG0] at htot
      have ha : a * (F.c : ℂ) / F.c = a := by field_simp
      rw [ha] at htot
      apply htot.congr'
      have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 ∧ ‖w‖ < 1 ∧ 1 + w * Rr w ≠ 0 := by
        have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w * Rr w ≠ 0 :=
          (continuousAt_const.add (continuousAt_id.mul hRc)).eventually_ne (by simp)
        have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 1 := by
          filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
          simpa using hw
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
          with w hw0 h1w h2w
        exact ⟨hw0, h2w, h1w⟩
      filter_upwards [hev] with w ⟨hw0, hw1, hden0⟩
      have hwe := hinv w hw0 hw1
      have hφ : F.φ w⁻¹ = F.c * (w⁻¹ + Rr w) := by
        have := hR _ hwe
        rw [inv_inv] at this
        rw [this]
        field_simp
        ring
      show F.φ w⁻¹ * star (f.U (F.φ w⁻¹)) * tr.G w / (F.c * (1 + w * Rr w)) =
        w⁻¹ * star (f.U (tr.Φ w⁻¹)) * tr.G w
      rw [tr.Φ_eq hwe]
      have hq : F.φ w⁻¹ / (F.c * (1 + w * Rr w)) = w⁻¹ := by
        rw [hφ]
        field_simp
      calc F.φ w⁻¹ * star (f.U (F.φ w⁻¹)) * tr.G w / (F.c * (1 + w * Rr w))
          = (F.φ w⁻¹ / (F.c * (1 + w * Rr w))) * star (f.U (F.φ w⁻¹)) * tr.G w := by ring
        _ = w⁻¹ * star (f.U (F.φ w⁻¹)) * tr.G w := by rw [hq]
  -- the extended function: holomorphic on the open disc, continuous on the closed disc
  have hHeq : ∀ w, w ≠ 0 → H w = Ψ w := fun w hw => Function.update_of_ne hw a Ψ
  have hH0 : H 0 = a := Function.update_self 0 a Ψ
  have hHcont0 : ContinuousAt H 0 := continuousAt_update_same.mpr hlim
  have hHdiff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa using hw
    apply DifferentiableAt.differentiableWithinAt
    by_cases hw0 : w = 0
    · subst hw0
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
        hHcont0).differentiableAt
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
        with v hv0 hv1
      have hv1' : ‖v‖ < 1 := by simpa using hv1
      apply (hΨdiff v hv0 hv1').congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hv0] with u hu
      exact hHeq u hu
    · apply (hΨdiff w hw0 hw1).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
      exact hHeq u hu
  have hHcontOn : ContinuousOn H (closedBall (0 : ℂ) 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      exact hHcont0.continuousWithinAt
    · have h1 : ContinuousWithinAt Ψ (closedBall 0 1 \ {0}) w := hΨcont w ⟨hw, hw0⟩
      have h2 : ContinuousWithinAt H (closedBall 0 1 ∩ {0}ᶜ) w :=
        h1.congr (fun u hu => hHeq u hu.2) (hHeq w hw0)
      exact (continuousWithinAt_inter (isOpen_compl_singleton.mem_nhds hw0)).mp h2
  -- the real part vanishes on the circle: the kinematic condition
  have hre : ∀ w ∈ sphere (0 : ℂ) 1, (H w).re = 0 := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw1
    have harg : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw1, Complex.ofReal_one, one_mul] at this
    set t : ℝ := -Complex.arg w with ht
    have hwt : hardyCirclePoint t = w⁻¹ := by
      unfold hardyCirclePoint
      rw [ht, Complex.ofReal_neg, neg_mul, Complex.exp_neg, harg]
    have hrad : rigidityRadialPoint 1 t = w := by
      unfold rigidityRadialPoint hardyCirclePoint
      rw [ht, neg_neg, Complex.ofReal_one, one_mul, harg]
    have hk := f.kinematic (coord.s t)
    rw [coord.curve_eq t, coord.normal_eq t, hwt, hrad, planarDot_eq_re] at hk
    have hspeed := (rigidity_speed_regular tr).2 t
    rw [hHeq w hw0]
    have hrw : star (f.U (tr.Φ w⁻¹)) * (w⁻¹ * tr.G w / (rigidityBoundarySpeed tr t : ℂ)) =
        (w⁻¹ * star (f.U (tr.Φ w⁻¹)) * tr.G w) / (rigidityBoundarySpeed tr t : ℂ) := by ring
    rw [hrw, Complex.div_ofReal_re] at hk
    exact (div_eq_zero_iff.mp hk).resolve_right hspeed.ne'
  -- maximum principle for `exp (± H)`
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have key : ∀ σ : ℝ, ∀ w ∈ ball (0 : ℂ) 1, σ * (H w).re ≤ 0 := by
    intro σ w hw
    let g : ℂ → ℂ := fun v => Complex.exp ((σ : ℂ) * H v)
    have hd : DiffContOnCl ℂ g (ball (0 : ℂ) 1) := by
      refine ⟨(hHdiff.const_mul (σ : ℂ)).cexp, ?_⟩
      rw [hcl]
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hHcontOn)
    have hbound : ∀ v ∈ frontier (ball (0 : ℂ) 1), ‖g v‖ ≤ 1 := by
      intro v hv
      rw [hfr] at hv
      simp only [g, Complex.norm_exp, Complex.re_ofReal_mul, hre v hv, mul_zero, Real.exp_zero,
        le_refl]
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbound
      (subset_closure hw)
    simp only [g, Complex.norm_exp, Complex.re_ofReal_mul] at h
    exact Real.exp_le_one_iff.mp h
  have hball : ∀ w ∈ ball (0 : ℂ) 1, (H w).re = 0 := by
    intro w hw
    have h1 := key 1 w hw
    have h2 := key (-1) w hw
    linarith
  -- a holomorphic function with zero real part is constant
  have hconst : ∀ w ∈ ball (0 : ℂ) 1, H w = H 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hexp : ∀ w ∈ ball (0 : ℂ) 1, ‖Complex.exp (H w)‖ = 1 := by
      intro w hw
      rw [Complex.norm_exp, hball w hw, Real.exp_zero]
    have hmax : IsMaxOn (norm ∘ fun v => Complex.exp (H v)) (ball (0 : ℂ) 1) 0 := by
      intro w hw
      show ‖Complex.exp (H w)‖ ≤ ‖Complex.exp (H 0)‖
      rw [hexp w hw, hexp 0 h0]
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hHdiff.cexp h0 hmax
    have hderiv : ∀ w ∈ ball (0 : ℂ) 1, deriv H w = 0 := by
      intro w hw
      have hdw : DifferentiableAt ℂ H w := hHdiff.differentiableAt (isOpen_ball.mem_nhds hw)
      have h1 : HasDerivAt (fun v => Complex.exp (H v)) (Complex.exp (H w) * deriv H w) w :=
        hdw.hasDerivAt.cexp
      have h2 : HasDerivAt (fun v => Complex.exp (H v)) 0 w := by
        apply (hasDerivAt_const w (Complex.exp (H 0))).congr_of_eventuallyEq
        filter_upwards [isOpen_ball.mem_nhds hw] with v hv
        exact heq hv
      exact (mul_eq_zero.mp (h1.unique h2)).resolve_left (Complex.exp_ne_zero _)
    intro w hw
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hHdiff
      (fun v hv => hderiv v hv) hw h0
  intro ζ hζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num [exteriorDisk] at hζ
  have hw : ζ⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have h1 := hconst _ hw
  rw [hHeq _ (inv_ne_zero hζ0), hH0] at h1
  change ζ⁻¹⁻¹ * star (f.U (tr.Φ ζ⁻¹⁻¹)) * tr.G ζ⁻¹ = a at h1
  rw [inv_inv, tr.Φ_eq hζ, tr.G_eq ζ hζ] at h1
  exact h1

/-- A stationary bubble has a single-valued stream function: `ψ` is
continuous, harmonic in the fluid, zero off the fluid (in particular on the
interface), `α log|x| + O(1)` at infinity, and `∇⊥ψ = U` in the fluid. -/
theorem exists_stream_function :
    ∃ ψ : ℂ → ℝ, Continuous ψ ∧ HarmonicOnNhd ψ f.domain.exterior ∧
      (∀ z ∉ f.domain.exterior, ψ z = 0) ∧
      (∃ C R : ℝ, ∀ z ∈ f.domain.exterior, R ≤ ‖z‖ →
        |ψ z - f.circulation * Real.log ‖z‖| ≤ C) ∧
      (∀ z ∈ f.domain.exterior, DifferentiableAt ℝ ψ z ∧ skewGradient ψ z = f.U z) := by
  obtain ⟨F⟩ := exteriorMap_exists _ f.domain.filled_rectifiable_closure
  obtain ⟨J, u, hJa, hJl, hJr, hc, hh, hu, h0, hi⟩ :=
    rigidity_exterior_inverse_log_potential f.domain F
  have hpcp := (rigidity_inverse_log_complex_partial f.domain F J u hJa hJl
    (fun w hw => (hJr w hw).2) (fun w hw => (hu w hw).1)).2
  have hpull := f.pullback_velocity F
  obtain ⟨C, R, hCR⟩ := hi
  refine ⟨fun z => f.circulation * u z, continuous_const.mul hc,
    fun z hz => (hh z hz).const_smul, fun z hz => by simp [h0 z hz],
    ⟨|f.circulation| * C, R, fun z hz hRz => ?_⟩, fun z hz => ?_⟩
  · have := hCR z hz hRz
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  · have hdu : DifferentiableAt ℝ u z := (hh z hz).1.differentiableAt (by norm_num)
    have hdψ : DifferentiableAt ℝ (fun z => f.circulation * u z) z :=
      hdu.const_mul _
    refine ⟨hdψ, ?_⟩
    obtain ⟨hFJ, hJe⟩ := hJr z hz
    have hp := hpcp (J z) hJe
    have hv := hpull (J z) hJe
    rw [hFJ] at hp hv
    set K : ℂ := J z * deriv F.φ (J z) with hK
    have hp' : pohozaevComplexPartial u z * K = 1 := by rw [hK, ← mul_assoc]; exact hp
    have hv' : star (f.U z) * K = -(Complex.I * f.circulation) := by
      rw [hK, ← hv]
      ring
    have hK0 : K ≠ 0 := by
      intro h
      rw [h, mul_zero] at hp'
      exact zero_ne_one hp'
    have hfd : fderiv ℝ (fun z => f.circulation * u z) z = f.circulation • fderiv ℝ u z :=
      fderiv_const_mul hdu _
    have hpsi : pohozaevComplexPartial (fun z => f.circulation * u z) z =
        Complex.I * star (f.U z) := by
      have h1 : pohozaevComplexPartial (fun z => f.circulation * u z) z =
          f.circulation * pohozaevComplexPartial u z := by
        simp only [pohozaevComplexPartial, hfd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have h2 : pohozaevComplexPartial u z = K⁻¹ := eq_inv_of_mul_eq_one_left hp'
      have h3 : star (f.U z) = -(Complex.I * f.circulation) * K⁻¹ := by
        rw [← hv']
        field_simp
      rw [h1, h2, h3]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp only [pohozaevComplexPartial] at hpsi
    have hre := congrArg Complex.re hpsi
    have him := congrArg Complex.im hpsi
    simp at hre him
    unfold skewGradient
    apply Complex.ext <;> simp <;> linarith

end StationaryBubbleFlow

end RigidityBubbles
