module

public import RigidityBubbles.Analytic.Basic
public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import RigidityBubbles.Geometry.Green.ForMathlib.BoundedVariation
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength
public import Mathlib.Analysis.Complex.Poisson

/-! # Functions on the disk with boundary values of bounded variation

For Lemma 5.3 (`lem:perimeter-hardy`) this file proves the rectifiable-boundary
theorem [Duren, *Theory of H^p spaces*, Thm. 3.12] in the form needed there:
`memHardyH1_deriv_of_boundedVariation` shows that a function which is analytic in the
disk, continuous on its closure and of bounded variation on the unit circle has
derivative in `H¹`. The trace on a smaller circle is the Poisson average of the
rotated boundary values, and averaging does not increase variation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Interval BigOperators

namespace RigidityBubbles

/-- The positive angular coordinate on the complex unit circle. -/
def hardyCirclePoint (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- A circular trace of an exterior function, parametrised counterclockwise. -/
def hardyExteriorCircle (Φ : ℂ → ℂ) (r t : ℝ) : ℂ :=
  Φ ((r : ℂ) * hardyCirclePoint t)

/-- The angular measure for one period of the Hardy and exterior boundary traces. -/
def hardyAngleMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

/-- The angular derivative of an exterior circle, with counterclockwise orientation. -/
theorem hardyExteriorCircle_hasDerivAt {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) (t : ℝ) :
    HasDerivAt (hardyExteriorCircle F.φ r)
      ((r : ℂ) * hardyCirclePoint t * Complex.I * deriv F.φ ((r : ℂ) * hardyCirclePoint t)) t := by
  have hz : (r : ℂ) * hardyCirclePoint t ∈ exteriorDisk := by
    change 1 < ‖(r : ℂ) * hardyCirclePoint t‖
    simpa [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] using hr
  have h := (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp.const_mul (r : ℂ))
  apply ((F.analytic _ hz).differentiableAt.hasDerivAt.scomp t h).congr_deriv
  simp [hardyCirclePoint, smul_eq_mul, mul_assoc]

/-- The variation of a continuously differentiable closed trace is its integrated speed. -/
theorem hardy_variation_smooth {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ) :
    eVariationOn γ (Icc 0 (2 * Real.pi)) =
      ENNReal.ofReal (∫ t, ‖deriv γ t‖ ∂hardyAngleMeasure) := by
  obtain ⟨K, hl⟩ := hc.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc 0 (2 * Real.pi)) isCompact_Icc
  let e := Complex.orthonormalBasisOneI.repr
  have hv := eVariationOn_eq_ofReal_integral_norm_deriv Real.two_pi_pos.le
    (e.lipschitzWith.comp_lipschitzOnWith hl)
  have he : eVariationOn (e ∘ γ) (Icc 0 (2 * Real.pi)) =
      eVariationOn γ (Icc 0 (2 * Real.pi)) := by
    simp only [eVariationOn, Function.comp_apply, e.isometry.edist_eq]
  rw [← he, hv, hardyAngleMeasure, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(e.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by norm_num) t).hasDerivAt).deriv]
  exact e.norm_map _

/-- Shifting a periodic trace does not change its variation over one period. -/
private theorem hardy_variation_shift {T a : ℝ} {f : ℝ → ℂ}
    (hp : Function.Periodic f T) (ha : a ∈ Icc 0 T) :
    eVariationOn (fun t => f (t + a)) (Icc 0 T) = eVariationOn f (Icc 0 T) := by
  have hA := eVariationOn.Icc_add_Icc f ha.1 ha.2 (mem_univ a)
  have hB := eVariationOn.Icc_add_Icc f ha.2 (show T ≤ a + T by linarith [ha.1]) (mem_univ T)
  simp only [univ_inter] at hA hB
  have hC := eVariationOn.comp_eq_of_monotoneOn f (fun x => x + T)
    ((monotone_id.add_const T).monotoneOn (Icc 0 a))
  rw [image_add_const_Icc, zero_add, show f ∘ (fun x => x + T) = f from funext hp] at hC
  have hD := eVariationOn.comp_eq_of_monotoneOn f (fun x => x + a)
    ((monotone_id.add_const a).monotoneOn (Icc 0 T))
  rw [image_add_const_Icc, zero_add, add_comm T a, ← hB, ← hC, add_comm, hA] at hD
  exact hD

/-- An average of traces against a probability density has at most the common
variation bound. -/
private theorem hardy_variation_average {K : ℂ → ℝ} {B : ℝ → ℂ → ℂ}
    (hK : ContinuousOn K (Metric.sphere 0 1))
    (hpos : ∀ z ∈ Metric.sphere 0 1, 0 ≤ K z)
    (hmean : Real.circleAverage K 0 1 = 1)
    (hB : ∀ t, ContinuousOn (B t) (Metric.sphere 0 1))
    {V : ENNReal} (hV : V < ⊤)
    (hshift : ∀ z ∈ Metric.sphere 0 1,
      eVariationOn (fun t => B t z) (Icc 0 (2 * Real.pi)) ≤ V) :
    eVariationOn (fun t => Real.circleAverage (K • B t) 0 1) (Icc 0 (2 * Real.pi)) ≤ V := by
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  let A := fun t => K • B t
  have hc (t) : ContinuousOn (A t) (Metric.sphere 0 1) := hK.smul (hB t)
  let W := fun (i : ℕ) z => ‖A (u (i + 1)) z - A (u i) z‖
  have hW (i) : CircleIntegrable (W i) 0 1 :=
    ((hc _).sub (hc _)).norm.circleIntegrable zero_le_one
  change ∑ i ∈ Finset.range n, edist (Real.circleAverage (A (u (i + 1))) 0 1)
    (Real.circleAverage (A (u i)) 0 1) ≤ V
  simp only [edist_dist, dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply (ENNReal.ofReal_le_iff_le_toReal hV.ne).mpr
  calc
    _ ≤ ∑ i ∈ Finset.range n, Real.circleAverage (W i) 0 1 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.circleAverage_fun_sub ((hc _).circleIntegrable zero_le_one)
        ((hc _).circleIntegrable zero_le_one)]
      exact Real.norm_circleAverage_le_circleAverage_norm
    _ = Real.circleAverage (fun z => ∑ i ∈ Finset.range n, W i z) 0 1 :=
      (Real.circleAverage_fun_sum (f := W) (fun i _ => hW i)).symm
    _ ≤ Real.circleAverage (fun z => V.toReal • K z) 0 1 := by
      apply Real.circleAverage_mono (CircleIntegrable.fun_sum _ (f := W) (fun i _ => hW i))
        ((continuousOn_const (c := V.toReal)).smul hK |>.circleIntegrable zero_le_one)
      rw [abs_one]
      intro z hz
      have hpart : ∑ i ∈ Finset.range n, ‖B (u (i + 1)) z - B (u i) z‖ ≤ V.toReal := by
        apply (ENNReal.ofReal_le_iff_le_toReal hV.ne).mp
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simpa only [edist_dist, dist_eq_norm] using
          ((eVariationOn.sum_le (f := fun t => B t z) (n := n) hu hus).trans (hshift z hz))
      change ∑ i ∈ Finset.range n, ‖K z • B (u (i + 1)) z - K z • B (u i) z‖ ≤ V.toReal * K z
      simp only [← smul_sub, norm_smul, Real.norm_of_nonneg (hpos z hz), ← Finset.mul_sum]
      rw [mul_comm V.toReal]
      exact mul_le_mul_of_nonneg_left hpart (hpos z hz)
    _ = V.toReal := by rw [Real.circleAverage_fun_smul, hmean, smul_eq_mul, mul_one]

/-- Rotating the boundary values of a function does not change their variation. -/
private theorem hardy_variation_rotation (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    eVariationOn (fun t => f (hardyCirclePoint t * z)) (Icc 0 (2 * Real.pi)) =
      eVariationOn (fun t => f (hardyCirclePoint t)) (Icc 0 (2 * Real.pi)) := by
  have hp : Function.Periodic hardyCirclePoint (2 * Real.pi) := by
    intro t
    unfold hardyCirclePoint
    push_cast
    rw [add_mul, Complex.exp_periodic]
  obtain ⟨a, ha, he⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z)
  have hza : z = hardyCirclePoint a := by
    have hn : ‖z‖ = 1 := by simpa using hz
    rw [← he]
    simpa only [hn, Complex.ofReal_one, one_mul, hardyCirclePoint] using
      (Complex.norm_mul_exp_arg_mul_I z).symm
  have hrot : (fun t => f (hardyCirclePoint t * z)) = fun t => f (hardyCirclePoint (t + a)) := by
    funext t
    simp [hza, hardyCirclePoint, add_mul, Complex.exp_add]
  rw [hrot]
  exact hardy_variation_shift (f := fun t => f (hardyCirclePoint t)) (fun t => congrArg f (hp t))
    (Ico_subset_Icc_self ha)

/-- The Poisson kernel at a point of the disk is a continuous probability density. -/
private theorem hardy_poisson_data {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 1) ∧
    (∀ z ∈ Metric.sphere 0 1, 0 ≤ poissonKernel 0 w z) ∧
    Real.circleAverage (poissonKernel 0 w) 0 1 = 1 := by
  have hwn : ‖w‖ < 1 := by simpa using hw
  have hK : ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 1) := by
    rw [show poissonKernel 0 w = fun z => (‖z‖ ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 by
        funext z
        rw [poissonKernel_def, sub_zero, sub_zero] ]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    intro z hz
    have h : z ≠ w := by
      rintro rfl
      exact hwn.ne (by simpa using hz)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  refine ⟨hK, ?_, ?_⟩
  · intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz
    rw [poissonKernel_def, sub_zero, sub_zero, hn]
    exact div_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg w]) hwn.le))
      (sq_nonneg _)
  · have hc : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 1) := diffContOnCl_const
    have h := Complex.reCLM.circleAverage_comp_comm
      ((hK.smul (continuousOn_const (c := (1 : ℂ)))).circleIntegrable zero_le_one)
    rw [hc.circleAverage_poissonKernel_smul hw] at h
    simpa [Function.comp_def, Complex.real_smul] using h

/-- Poisson averaging: the trace on an interior circle has at most the variation of
the boundary values. -/
private theorem hardy_interior_variation_le {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1))
    (hBV : eVariationOn (fun t => f (hardyCirclePoint t)) (Icc 0 (2 * Real.pi)) < ⊤)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    eVariationOn (fun t => f ((r : ℂ) * hardyCirclePoint t)) (Icc 0 (2 * Real.pi)) ≤
      eVariationOn (fun t => f (hardyCirclePoint t)) (Icc 0 (2 * Real.pi)) := by
  have hr : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  obtain ⟨hK, hpos, hmean⟩ := hardy_poisson_data hr
  have ha (t : ℝ) : ‖hardyCirclePoint t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hrot (t : ℝ) : DiffContOnCl ℂ (fun z => f (hardyCirclePoint t * z)) (Metric.ball 0 1) := by
    refine hf.comp (differentiable_id.const_mul (hardyCirclePoint t)).diffContOnCl ?_
    intro z hz
    simpa [ha t] using hz
  have hcont (t : ℝ) : ContinuousOn (fun z => f (hardyCirclePoint t * z))
      (Metric.sphere 0 1) := by
    refine (hrot t).continuousOn.mono ?_
    rw [closure_ball _ one_ne_zero]
    exact Metric.sphere_subset_closedBall
  have hrep : (fun t => f ((r : ℂ) * hardyCirclePoint t)) = fun t =>
      Real.circleAverage (poissonKernel 0 (r : ℂ) • fun z => f (hardyCirclePoint t * z)) 0 1 := by
    funext t
    rw [(hrot t).circleAverage_poissonKernel_smul hr, mul_comm]
  rw [hrep]
  exact hardy_variation_average hK hpos hmean hcont hBV
    (fun z hz => (hardy_variation_rotation f hz).le)

/-- The length of the image of an interior circle is a radial mean of the derivative. -/
private theorem hardy_interior_length {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f unitDisk)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    eVariationOn (fun t => f ((r : ℂ) * hardyCirclePoint t)) (Icc 0 (2 * Real.pi)) =
      ENNReal.ofReal (2 * Real.pi * r) * radialMean 1 (deriv f) r := by
  have hmem (t : ℝ) : (r : ℂ) * hardyCirclePoint t ∈ unitDisk := by
    change ‖(r : ℂ) * hardyCirclePoint t‖ < 1
    simpa [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f ((r : ℂ) * hardyCirclePoint t))
      ((r : ℂ) * hardyCirclePoint t * Complex.I * deriv f ((r : ℂ) * hardyCirclePoint t)) t := by
    have h := (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp.const_mul (r : ℂ))
    apply ((hf _ (hmem t)).differentiableAt.hasDerivAt.scomp t h).congr_deriv
    simp [hardyCirclePoint, smul_eq_mul, mul_assoc]
  have hcircle : ContDiff ℝ 1 (fun y : ℝ => (r : ℂ) * hardyCirclePoint y) :=
    contDiff_const.mul (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hsmooth : ContDiff ℝ 1 (fun t : ℝ => f ((r : ℂ) * hardyCirclePoint t)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact ((hf _ (hmem t)).contDiffAt.restrict_scalars ℝ).comp t hcircle.contDiffAt
  have hspeed : (fun t => ‖deriv (fun t : ℝ => f ((r : ℂ) * hardyCirclePoint t)) t‖) =
      fun t => r * ‖deriv f ((r : ℂ) * hardyCirclePoint t)‖ := by
    funext t
    rw [(hd t).deriv]
    simp [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
  have hc : Continuous fun t => ‖deriv f ((r : ℂ) * hardyCirclePoint t)‖ :=
    (hf.deriv.continuousOn.comp_continuous hcircle.continuous hmem).norm
  have hi : Integrable (fun t => ‖deriv f ((r : ℂ) * hardyCirclePoint t)‖) hardyAngleMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hc.intervalIntegrable 0 (2 * Real.pi))
  have hmean : radialMean 1 (deriv f) r = ENNReal.ofReal (1 / (2 * Real.pi)) *
      ENNReal.ofReal (∫ t, ‖deriv f ((r : ℂ) * hardyCirclePoint t)‖ ∂hardyAngleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [radialMean, pow_one, hardyCirclePoint, hardyAngleMeasure]
  rw [hardy_variation_smooth hsmooth, hspeed, integral_const_mul, hmean, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr0.le]
  congr 2
  field_simp

/-- The rectifiable-boundary theorem: a function analytic in the disk and continuous on
its closure whose boundary values have bounded variation has derivative in `H¹`. -/
theorem memHardyH1_deriv_of_boundedVariation {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1))
    (hBV : eVariationOn (fun t => f (hardyCirclePoint t)) (Icc 0 (2 * Real.pi)) < ⊤) :
    MemHardyH1 (deriv f) := by
  have hball : Metric.ball (0 : ℂ) 1 = unitDisk := by
    ext z
    simp [unitDisk]
  have hfa : AnalyticOnNhd ℂ f unitDisk := by
    rw [← hball]
    exact hf.differentiableOn.analyticOnNhd Metric.isOpen_ball
  refine ⟨hfa.deriv, ?_⟩
  -- On small circles the derivative is bounded.
  have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ unitDisk := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 2 := by simpa using hz
    exact hz'.trans_lt (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hfa.deriv.continuousOn.mono hsub)
  let V := eVariationOn (fun t => f (hardyCirclePoint t)) (Icc 0 (2 * Real.pi))
  have hbound : hardyH1 (deriv f) ≤ max (ENNReal.ofReal C) (V / ENNReal.ofReal Real.pi) := by
    refine iSup_le fun r => ?_
    obtain ⟨r, hr0, hr1⟩ := r
    rcases le_or_gt r (1 / 2) with hr | hr
    · refine le_trans ?_ (le_max_left _ _)
      unfold radialMean
      calc
        _ ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
            ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal C := by
          gcongr with t
          rw [pow_one]
          apply hC
          simpa [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr0] using hr
        _ = ENNReal.ofReal C := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm (ENNReal.ofReal C),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_cancel Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
    · refine le_trans ?_ (le_max_right _ _)
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      calc
        _ ≤ ENNReal.ofReal (2 * Real.pi * r) * radialMean 1 (deriv f) r := by
          gcongr
          nlinarith [Real.pi_pos]
        _ ≤ V := by
          rw [← hardy_interior_length hfa hr0 hr1]
          exact hardy_interior_variation_le hf hBV hr0 hr1
  exact hbound.trans_lt (max_lt ENNReal.ofReal_lt_top
    (ENNReal.div_lt_top hBV.ne (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'))

end RigidityBubbles
