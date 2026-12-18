module

public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import RigidityBubbles.Geometry.Green.ForMathlib.BoundedVariation
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength
public import Mathlib.Analysis.Complex.Poisson

/-! # Poisson smoothing of an exterior trace

For Lemma 5.3 (`lem:perimeter-hardy`), the reciprocal coordinate turns the
regular Laurent part into a disk function. The Poisson averages of rotated
boundary values contract variation. Restoring the pole gives the explicit
correction in `exterior_circle_speed_le_boundary_variation`.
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


private theorem hardy_variation_smooth {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ) :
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

private theorem hardy_variation_rotation (Φ : ℂ → ℂ) {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    eVariationOn (fun t => Φ (hardyCirclePoint t * z⁻¹)) (Icc 0 (2 * Real.pi)) =
      eVariationOn (hardyExteriorCircle Φ 1) (Icc 0 (2 * Real.pi)) := by
  have hp : Function.Periodic hardyCirclePoint (2 * Real.pi) := by
    intro t
    unfold hardyCirclePoint
    push_cast
    rw [add_mul, Complex.exp_periodic]
  have hΦ : Function.Periodic (hardyExteriorCircle Φ 1) (2 * Real.pi) :=
    hp.comp (fun w => Φ (((1 : ℝ) : ℂ) * w))
  obtain ⟨a, ha, he⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z⁻¹)
  have hinv : z⁻¹ = hardyCirclePoint a := by
    have hn : ‖z⁻¹‖ = 1 := by simp [show ‖z‖ = 1 by simpa using hz]
    rw [← he]
    simpa only [hn, Complex.ofReal_one, one_mul, hardyCirclePoint] using
      (Complex.norm_mul_exp_arg_mul_I z⁻¹).symm
  have hrot : (fun t => Φ (hardyCirclePoint t * z⁻¹)) =
      fun t => hardyExteriorCircle Φ 1 (t + a) := by
    funext t
    simp [hinv, hardyExteriorCircle, hardyCirclePoint, add_mul, Complex.exp_add]
  rw [hrot, hardy_variation_shift hΦ (Ico_subset_Icc_self ha)]

private theorem hardy_regular_part {E : Set ℂ} (F : ExteriorMap E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : EqOn Φ F.φ exteriorDisk) :
    ∃ H : ℂ → ℂ, DiffContOnCl ℂ H (Metric.ball 0 1) ∧
      ∀ w : ℂ, w ≠ 0 → H w = Φ w⁻¹ - (F.c : ℂ) * w⁻¹ := by
  obtain ⟨R, hR, _, hreg⟩ := F.exists_analytic_laurent_regular_part
  let H := fun w : ℂ => if w = 0 then (F.c : ℂ) * R 0 else Φ w⁻¹ - (F.c : ℂ) * w⁻¹
  have he (w : ℂ) (hw : w ≠ 0) : H w = Φ w⁻¹ - (F.c : ℂ) * w⁻¹ := ite_eq_right hw
  have hd : DifferentiableOn ℂ H (Metric.ball 0 1) := by
    apply DifferentiableOn.congr (f := fun w => (F.c : ℂ) * R w)
    · intro w hw
      have hw' : w ∈ unitDisk := by simpa [unitDisk] using hw
      exact ((hR _ hw').differentiableAt.const_mul _).differentiableWithinAt
    intro w hw
    by_cases hw0 : w = 0
    · simp [H, hw0]
    have hi : w⁻¹ ∈ exteriorDisk := by
      change 1 < ‖w⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hw0)]
      simpa using hw
    have h := hreg _ hi
    rw [inv_inv] at h
    rw [he w hw0, heq hi, h, mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr F.positive.ne')]
  refine ⟨H, ⟨hd, ?_⟩, he⟩
  rw [closure_ball _ one_ne_zero]
  let K := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | z ≠ 0}
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) K :=
    continuousOn_id.inv₀ (fun _ hz => hz.2)
  have hmap : MapsTo (fun z : ℂ => z⁻¹) K {z | 1 ≤ ‖z‖} := by
    intro z hz
    change 1 ≤ ‖z⁻¹‖
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hz.2)).mpr (mem_closedBall_zero_iff.mp hz.1)
  have hK : ContinuousOn H K := by
    apply ((hΦ.comp' hi hmap).sub (continuousOn_const.mul hi)).congr
    exact fun z hz => he z hz.2
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    exact (hd.continuousOn.continuousAt (Metric.ball_mem_nhds 0 zero_lt_one)).continuousWithinAt
  exact (continuousWithinAt_inter (isOpen_ne.mem_nhds hz0)).mp (hK z ⟨hz, hz0⟩)

private theorem hardy_poisson_data {s : ℝ} (hs : (s : ℂ) ∈ Metric.ball 0 1) :
    ContinuousOn (poissonKernel 0 s) (Metric.sphere 0 1) ∧
    (∀ z ∈ Metric.sphere 0 1, 0 ≤ poissonKernel 0 s z) ∧
    Real.circleAverage (poissonKernel 0 s) 0 1 = 1 ∧
    Real.circleAverage (poissonKernel 0 s • (fun z : ℂ => z⁻¹)) 0 1 = (s : ℂ) := by
  have hsn : ‖(s : ℂ)‖ < 1 := by simpa using hs
  have hK : ContinuousOn (poissonKernel 0 (s : ℂ)) (Metric.sphere 0 1) := by
    rw [show poissonKernel 0 (s : ℂ) =
      fun z => (‖z‖ ^ 2 - ‖(s : ℂ)‖ ^ 2) / ‖z - (s : ℂ)‖ ^ 2 by
        funext z
        rw [poissonKernel_def, sub_zero, sub_zero] ]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    intro z hz
    have h : z ≠ (s : ℂ) := by
      rintro rfl
      exact hsn.ne (by simpa using hz)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  refine ⟨hK, ?_, ?_, ?_⟩
  · intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz
    rw [poissonKernel_def, sub_zero, sub_zero, hn]
    exact div_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg (s : ℂ)]) hsn.le))
      (sq_nonneg _)
  · have hc : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 1) := diffContOnCl_const
    have h := Complex.reCLM.circleAverage_comp_comm
      ((hK.smul (continuousOn_const (c := (1 : ℂ)))).circleIntegrable zero_le_one)
    rw [hc.circleAverage_poissonKernel_smul hs] at h
    simpa [Function.comp_def, Complex.real_smul] using h
  · have hd : DiffContOnCl ℂ (id : ℂ → ℂ) (Metric.ball 0 1) :=
      differentiable_id.diffContOnCl
    have h := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm
      ((hK.smul continuousOn_id).circleIntegrable zero_le_one)
    rw [hd.circleAverage_poissonKernel_smul hs] at h
    refine (Real.circleAverage_congr_sphere ?_).trans
      (h.trans (Complex.conj_ofReal s))
    intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz
    change poissonKernel 0 (s : ℂ) z • z⁻¹ =
      Complex.conjCLE (poissonKernel 0 (s : ℂ) z • z)
    rw [Complex.inv_eq_conj hn, map_smul, Complex.conjCLE_apply]

private theorem hardy_poisson_decomposition {E : Set ℂ} (F : ExteriorMap E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : EqOn Φ F.φ exteriorDisk) {r : ℝ} (hr : 1 < r) :
    ∃ A : ℝ → ℂ, hardyExteriorCircle F.φ r = A + circleMap 0 (F.c * (r - r⁻¹)) ∧
      (eVariationOn (hardyExteriorCircle Φ 1) (Icc 0 (2 * Real.pi)) < ⊤ →
       eVariationOn A (Icc 0 (2 * Real.pi)) ≤
       eVariationOn (hardyExteriorCircle Φ 1) (Icc 0 (2 * Real.pi))) := by
  let s := (↑(r⁻¹) : ℂ)
  let K := poissonKernel 0 s
  let B := fun t (z : ℂ) => Φ (hardyCirclePoint t * z⁻¹)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs : s ∈ Metric.ball 0 1 := by
    simpa [s, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using inv_lt_one_of_one_lt₀ hr
  obtain ⟨hK, hpos, hmean, hinv⟩ := hardy_poisson_data hs
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) (Metric.sphere 0 1) := by
    apply continuousOn_id.inv₀
    intro z hz
    exact norm_ne_zero_iff.mp (by simp [show ‖z‖ = 1 by simpa using hz])
  have hB (t) : ContinuousOn (B t) (Metric.sphere 0 1) := by
    apply hΦ.comp' (f := fun z => hardyCirclePoint t * z⁻¹) (continuousOn_const.mul hi)
    intro z hz
    change 1 ≤ ‖hardyCirclePoint t * z⁻¹‖
    simp [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, show ‖z‖ = 1 by simpa using hz]
  refine ⟨fun t => Real.circleAverage (K • B t) 0 1, ?_, fun hBV =>
    hardy_variation_average hK hpos hmean hB hBV (fun z hz => (hardy_variation_rotation Φ hz).le)⟩
  obtain ⟨H, hH, hHe⟩ := hardy_regular_part F hΦ heq
  funext t
  let a := hardyCirclePoint t
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have haz : a ≠ 0 := Complex.exp_ne_zero _
  let J := H ∘ (fun z => a⁻¹ * z)
  have hJ : DiffContOnCl ℂ J (Metric.ball 0 1) := by
    apply hH.comp (differentiable_id.const_mul a⁻¹).diffContOnCl
    intro z hz
    simpa [ha] using hz
  have hinner : J s = F.φ ((r : ℂ) * a) - (F.c : ℂ) * ((r : ℂ) * a) := by
    have hout : (r : ℂ) * a ∈ exteriorDisk := by
      change 1 < ‖(r : ℂ) * a‖
      simpa [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr
    have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr0.ne')
    have hin : (a⁻¹ * s)⁻¹ = (r : ℂ) * a := by
      rw [mul_inv_rev, inv_inv, show s = (r : ℂ)⁻¹ from Complex.ofReal_inv r, inv_inv]
    rw [show J s = H (a⁻¹ * s) from rfl, hHe _ (mul_ne_zero (inv_ne_zero haz) hs0),
      hin, heq hout]
  have hav : Real.circleAverage (K • J) 0 1 =
      Real.circleAverage (K • B t) 0 1 - ((F.c : ℂ) * a) * s := by
    let L := K • (fun z : ℂ => z⁻¹)
    have hL : ContinuousOn L (Metric.sphere 0 1) := hK.smul hi
    have hLe : Real.circleAverage L 0 1 = s := hinv
    calc
      _ = Real.circleAverage ((K • B t) - ((F.c : ℂ) * a) • L) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by simp [show ‖z‖ = 1 by simpa using hz])
        change K z • H (a⁻¹ * z) = K z • Φ (a * z⁻¹) - ((F.c : ℂ) * a) * (K z • z⁻¹)
        rw [hHe _ (mul_ne_zero (inv_ne_zero haz) hz0), mul_inv, inv_inv, smul_sub]
        simp only [Complex.real_smul]
        ring
      _ = _ := by
        rw [Real.circleAverage_sub ((hK.smul (hB t)).circleIntegrable zero_le_one)
          ((hL.const_smul _).circleIntegrable zero_le_one), Real.circleAverage_smul, hLe,
          smul_eq_mul]
  rw [hJ.circleAverage_poissonKernel_smul hs, hinner] at hav
  change F.φ ((r : ℂ) * a) = Real.circleAverage (K • B t) 0 1 +
    (0 + (↑(F.c * (r - r⁻¹)) : ℂ) * a)
  rw [zero_add, Complex.ofReal_mul, Complex.ofReal_sub]
  change F.φ ((r : ℂ) * a) = Real.circleAverage (K • B t) 0 1 +
    (F.c : ℂ) * ((r : ℂ) - s) * a
  linear_combination hav

/-- Poisson smoothing contracts boundary variation, with the explicit correction
for the simple Laurent pole in the reciprocal coordinate. -/
theorem exterior_circle_speed_le_boundary_variation {E : Set ℂ} (F : ExteriorMap E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : Set.EqOn Φ F.φ exteriorDisk)
    (hBV : eVariationOn (hardyExteriorCircle Φ 1) (Set.Icc 0 (2 * Real.pi)) < ⊤)
    {r : ℝ} (hr : 1 < r) :
    (∫ t, ‖deriv (hardyExteriorCircle F.φ r) t‖ ∂hardyAngleMeasure) ≤
      (eVariationOn (hardyExteriorCircle Φ 1) (Set.Icc 0 (2 * Real.pi))).toReal +
        (2 * Real.pi * F.c) * (r - r⁻¹) := by
  have hγ : ContDiff ℝ 1 (hardyExteriorCircle F.φ r) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hz : (r : ℂ) * hardyCirclePoint t ∈ exteriorDisk := by
      change 1 < ‖(r : ℂ) * hardyCirclePoint t‖
      simpa [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] using hr
    have h : ContDiff ℝ 1 (fun y => (r : ℂ) * hardyCirclePoint y) :=
      contDiff_const.mul (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
    exact ((F.analytic _ hz).contDiffAt.restrict_scalars ℝ).comp t h.contDiffAt
  let q := F.c * (r - r⁻¹)
  have hq : 0 ≤ q := mul_nonneg F.positive.le (sub_nonneg.mpr
    ((inv_lt_one_of_one_lt₀ hr).trans hr).le)
  have hl : eVariationOn (circleMap 0 q) (Icc 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (2 * Real.pi * q) := by
    have h := (lipschitzWith_circleMap 0 q).lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_id (Icc 0 (2 * Real.pi)))
    rw [eVariationOn_id_Icc, sub_zero, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_nnabs, abs_of_nonneg hq, ← ENNReal.ofReal_mul hq, mul_comm q] at h
    exact h
  obtain ⟨A, he, hA⟩ := hardy_poisson_decomposition F hΦ heq hr
  rw [mul_assoc (2 * Real.pi) F.c]
  have hl0 : 0 ≤ 2 * Real.pi * q := mul_nonneg Real.two_pi_pos.le hq
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hl0)).mp
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hl0, ENNReal.ofReal_toReal hBV.ne,
    ← hardy_variation_smooth hγ, he]
  exact (eVariationOn.add_le _ _ _).trans (add_le_add (hA hBV) hl)

#print axioms exterior_circle_speed_le_boundary_variation

end RigidityBubbles
