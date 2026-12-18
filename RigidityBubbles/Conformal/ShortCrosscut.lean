module

public import RigidityBubbles.Analytic.Basic
public import RigidityBubbles.Conformal.ExteriorAnalytic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Short circular crosscuts of the disk

Polar coordinates based at a boundary point give radial energy bounds for circular
crosscuts. The source angle is measured from the inward radius. The velocity of the
image curve is integrated on its open angular interval to obtain its closed trace.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RigidityBubbles

/-- The polar point at radius `r` from `ζ`, with angle measured from the inward radius. -/
def diskCrosscutPoint (ζ : ℂ) (r t : ℝ) : ℂ :=
  ζ - ζ * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))

/-- The positive endpoint angle of a circular crosscut for `0 < r < 2`. -/
def diskCrosscutAngle (r : ℝ) : ℝ := Real.arccos (r / 2)

/-- Angular energy with zero contribution from outside the open disk. -/
def diskCrosscutEnergy (F : ℂ → ℝ≥0∞) (ζ : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, unitDisk.indicator F (diskCrosscutPoint ζ r t)

/-- Rotate and translate the polar integral without changing planar volume. -/
theorem lintegral_affine_polar (ζ : ℂ) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (F : ℂ → ℝ≥0∞) :
    (∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 * F (ζ + e (Complex.polarCoord.symm p))) = ∫⁻ z, F z := by
  have hm := (measurePreserving_add_left volume ζ).comp e.measurePreserving
  have he : MeasurableEmbedding ((fun z => ζ + z) ∘ e) := by
    exact (e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft ζ)).measurableEmbedding
  exact (Complex.lintegral_comp_polarCoord_symm (fun w => F (ζ + e w))).trans
    (hm.lintegral_comp_emb he F)

/-- The radial integral of the disk-supported angular energy is the energy
on the disk portion of the ball centred at `ζ`. -/
theorem lintegral_diskCrosscutEnergy {F : ℂ → ℝ≥0∞} (hF : Measurable F)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (R : ℝ) :
    (∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal r * diskCrosscutEnergy F ζ r) =
      ∫⁻ z in unitDisk ∩ Metric.ball ζ R, F z := by
  have hn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let v : Circle := ⟨-ζ, mem_sphere_zero_iff_norm.mpr ((norm_neg ζ).trans hn)⟩
  let A := Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
  let X : ℝ × ℝ → ℂ := fun p => diskCrosscutPoint ζ p.1 p.2
  let H : ℂ → ℝ≥0∞ := (Metric.ball ζ R).indicator (unitDisk.indicator F)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * unitDisk.indicator F (X p)
  have hD : MeasurableSet unitDisk :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : A ⊆ Complex.polarCoord.target := fun _ hp => ⟨hp.1.1, hp.2⟩
  have hX (p : ℝ × ℝ) : ζ + rotation v (Complex.polarCoord.symm p) = X p := by
    rw [rotation_apply, Complex.polarCoord_symm_apply]
    change ζ + -ζ * _ = diskCrosscutPoint ζ p.1 p.2
    rw [diskCrosscutPoint, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hdist (p : ℝ × ℝ) (hp : 0 < p.1) : dist (X p) ζ = p.1 := by
    simp [X, diskCrosscutPoint, hn, Real.norm_eq_abs, abs_of_pos hp]
  have hcut : Set.EqOn (fun p => ENNReal.ofReal p.1 * H (ζ + rotation v
      (Complex.polarCoord.symm p))) (A.indicator G) Complex.polarCoord.target := by
    intro p hp
    have hball : X p ∈ Metric.ball ζ R ↔ p.1 < R := by
      rw [Metric.mem_ball, hdist p hp.1]
    simp only [hX]
    by_cases hr : p.1 < R
    · have hpA : p ∈ A := ⟨⟨hp.1, hr⟩, hp.2⟩
      rw [Set.indicator_of_mem hpA]
      simp only [H, G, Set.indicator_of_mem (hball.mpr hr)]
    · have hpA : p ∉ A := fun h => hr h.1.2
      have hnball : X p ∉ Metric.ball ζ R := fun h => hr (hball.mp h)
      rw [Set.indicator_of_notMem hpA]
      simp only [H, Set.indicator_of_notMem hnball, mul_zero]
  have hG : Measurable G := by
    have hc : Continuous X := by
      unfold X diskCrosscutPoint
      fun_prop
    exact measurable_fst.ennreal_ofReal.mul ((hF.indicator hD).comp hc.measurable)
  have hpolar := lintegral_affine_polar ζ (rotation v) H
  have hH : (∫⁻ z, H z) = ∫⁻ z in unitDisk ∩ Metric.ball ζ R, F z := by
    unfold H
    rw [Set.indicator_indicator, Set.inter_comm]
    exact lintegral_indicator (hD.inter Metric.isOpen_ball.measurableSet) F
  have hrect : (∫⁻ p in A, G p) = ∫⁻ z, H z := by
    have ht : MeasurableSet Complex.polarCoord.target := measurableSet_Ioi.prod measurableSet_Ioo
    rw [setLIntegral_congr_fun ht hcut, setLIntegral_indicator hA,
      Set.inter_eq_self_of_subset_left hsub] at hpolar
    exact hpolar
  rw [← hH, ← hrect]
  unfold A
  rw [Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod G hG.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r _
  exact (lintegral_const_mul' (ENNReal.ofReal r)
    (fun t => unitDisk.indicator F (diskCrosscutPoint ζ r t)) ENNReal.ofReal_ne_top).symm

/-- The logarithmic radial weight has infinite mass near zero. -/
theorem lintegral_inv_radius_eq_top {R : ℝ} (hR : 0 < R) :
    (∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (r⁻¹)) = ∞ := by
  by_contra hn
  have heq : (∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal ‖r⁻¹‖) =
      ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (r⁻¹) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr.1)]
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioo 0 R) := by
    refine ⟨measurable_inv.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [heq]
    exact lt_top_iff_ne_top.mpr hn
  have hpow : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Set.Ioo 0 R) := by
    simpa only [Real.rpow_neg_one] using hi
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hpow)

/-- Finite polar energy forces some radius with small angular energy after
scaling by the square of the circle's arclength factor. -/
theorem exists_radius_small_crosscut_energy {E : ℝ → ℝ≥0∞} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (henergy : (∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal r * E r) < ∞) :
    ∃ r ∈ Set.Ioo 0 R,
      ENNReal.ofReal (2 * Real.pi * r ^ 2) * E r < ENNReal.ofReal (ε ^ 2) := by
  by_contra! h
  let c := ENNReal.ofReal (ε ^ 2 / (2 * Real.pi))
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hbound : (∫⁻ r in Set.Ioo 0 R, c * ENNReal.ofReal (r⁻¹)) ≤
      ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal r * E r := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hrpos := hr.1
    have hk : 0 < (2 * Real.pi * r)⁻¹ := by positivity
    have hscale : (2 * Real.pi * r)⁻¹ * (2 * Real.pi * r ^ 2) = r := by
      field_simp
    calc
      c * ENNReal.ofReal (r⁻¹) =
          ENNReal.ofReal ((2 * Real.pi * r)⁻¹) * ENNReal.ofReal (ε ^ 2) := by
        unfold c
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk.le]
        congr 1
        field_simp
      _ ≤ ENNReal.ofReal ((2 * Real.pi * r)⁻¹) *
          (ENNReal.ofReal (2 * Real.pi * r ^ 2) * E r) := mul_le_mul_right (h r hr) _
      _ = ENNReal.ofReal r * E r := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le, hscale]
  rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top, lintegral_inv_radius_eq_top hR,
    ENNReal.mul_top hc] at hbound
  exact not_lt_of_ge hbound henergy


#print axioms lintegral_affine_polar
#print axioms lintegral_diskCrosscutEnergy
#print axioms lintegral_inv_radius_eq_top
#print axioms exists_radius_small_crosscut_energy

/-- The squared norm of an inward polar point, written in terms of its real angle. -/
theorem diskCrosscutPoint_norm_sq {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    (r t : ℝ) :
    ‖diskCrosscutPoint ζ r t‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos t := by
  have hζnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hfactor : diskCrosscutPoint ζ r t =
      ζ * (1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    simp only [diskCrosscutPoint, mul_sub, mul_one]
  rw [hfactor, norm_mul, hζnorm, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have htrig := Real.cos_sq_add_sin_sq t
  nlinarith [sq_nonneg (r * Real.cos t), sq_nonneg (r * Real.sin t),
    mul_nonneg (sq_nonneg r) (sq_nonneg (Real.cos t)),
    mul_nonneg (sq_nonneg r) (sq_nonneg (Real.sin t)),
    congrArg (fun x : ℝ => r ^ 2 * x) htrig]

/-- The angular interval inside the disk and its two sphere endpoints. -/
theorem diskCrosscutPoint_disk_angles {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    0 < diskCrosscutAngle r ∧ diskCrosscutAngle r < Real.pi ∧
      (∀ t ∈ Set.Ioo (-Real.pi) Real.pi,
        diskCrosscutPoint ζ r t ∈ unitDisk ↔
          t ∈ Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r)) ∧
      diskCrosscutPoint ζ r (-diskCrosscutAngle r) ∈ Metric.sphere (0 : ℂ) 1 ∧
      diskCrosscutPoint ζ r (diskCrosscutAngle r) ∈ Metric.sphere (0 : ℂ) 1 := by
  have hθpos : 0 < diskCrosscutAngle r := by
    apply Real.arccos_pos.mpr
    linarith
  have hθpi : diskCrosscutAngle r < Real.pi := by
    apply Real.arccos_lt_pi.mpr
    linarith
  have hcos : Real.cos (diskCrosscutAngle r) = r / 2 := by
    apply Real.cos_arccos <;> linarith
  have hangle : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi,
      diskCrosscutPoint ζ r t ∈ unitDisk ↔
        t ∈ Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r) := by
    intro t ht
    have habspi : |t| ≤ Real.pi := (abs_lt.mpr ⟨ht.1, ht.2⟩).le
    have hcosiff : r / 2 < Real.cos t ↔ |t| < diskCrosscutAngle r := by
      rw [← Real.cos_abs t, ← hcos]
      constructor
      · intro h
        by_contra hn
        have hle : diskCrosscutAngle r ≤ |t| := le_of_not_gt hn
        have hc := Real.antitoneOn_cos ⟨hθpos.le, hθpi.le⟩
          ⟨abs_nonneg t, habspi⟩ hle
        linarith
      · intro h
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) hθpi.le h
    have hsq := diskCrosscutPoint_norm_sq hζ r t
    have hnorm := norm_nonneg (diskCrosscutPoint ζ r t)
    change (‖diskCrosscutPoint ζ r t‖ < 1 ↔
      -diskCrosscutAngle r < t ∧ t < diskCrosscutAngle r)
    rw [← abs_lt, ← hcosiff]
    constructor
    · intro h
      have hp : 0 < r * (2 * Real.cos t - r) := by nlinarith
      have hp' := (mul_pos_iff_of_pos_left hr).mp hp
      linarith
    · intro h
      have hp : 0 < r * (2 * Real.cos t - r) :=
        mul_pos hr (by linarith)
      nlinarith
  refine ⟨hθpos, hθpi, hangle, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have hsq := diskCrosscutPoint_norm_sq hζ r (-diskCrosscutAngle r)
    have hn := norm_nonneg (diskCrosscutPoint ζ r (-diskCrosscutAngle r))
    simp only [Real.cos_neg, hcos] at hsq
    nlinarith
  · rw [mem_sphere_zero_iff_norm]
    have hsq := diskCrosscutPoint_norm_sq hζ r (diskCrosscutAngle r)
    have hn := norm_nonneg (diskCrosscutPoint ζ r (diskCrosscutAngle r))
    simp only [hcos] at hsq
    nlinarith


/-- The angular parametrisation is continuous, injective on the open arc,
and covers the full circular crosscut. -/
theorem diskCrosscutPoint_image {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    Continuous (diskCrosscutPoint ζ r) ∧
      Set.InjOn (diskCrosscutPoint ζ r) (Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r)) ∧
      diskCrosscutPoint ζ r '' Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r) =
        unitDisk ∩ Metric.sphere ζ r := by
  refine ⟨?_, ?_, ?_⟩
  · unfold diskCrosscutPoint
    fun_prop
  · intro x hx y hy hxy
    have hθ := (diskCrosscutPoint_disk_angles hζ hr hr₂).2.1
    have hζnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hζne : ζ ≠ 0 := by
      intro h
      simp [h] at hζnorm
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    have hexp : Complex.exp ((x : ℂ) * Complex.I) =
        Complex.exp ((y : ℂ) * Complex.I) := by
      apply mul_left_cancel₀ (mul_ne_zero hζne hrne)
      unfold diskCrosscutPoint at hxy
      linear_combination -hxy
    have hxarg : Complex.arg (Complex.exp ((x : ℂ) * Complex.I)) = x := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
      constructor <;> linarith [hx.1, hx.2]
    have hyarg : Complex.arg (Complex.exp ((y : ℂ) * Complex.I)) = y := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
      constructor <;> linarith [hy.1, hy.2]
    rw [← hxarg, ← hyarg, hexp]
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hθ := (diskCrosscutPoint_disk_angles hζ hr hr₂).2.1
      have htpi : t ∈ Set.Ioo (-Real.pi) Real.pi := by
        constructor <;> linarith [ht.1, ht.2]
      refine ⟨((diskCrosscutPoint_disk_angles hζ hr hr₂).2.2.1 t htpi).2 ht, ?_⟩
      have hζnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [diskCrosscutPoint, hζnorm, Real.norm_eq_abs, abs_of_pos hr]
    · rintro ⟨hz, hzr⟩
      let w : ℂ := (ζ - z) / ζ
      have hζnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hζne : ζ ≠ 0 := by
        intro h
        simp [h] at hζnorm
      have hw : ‖w‖ = r := by
        have hdist : ‖z - ζ‖ = r := by
          simpa [dist_eq_norm] using (Metric.mem_sphere.mp hzr)
        dsimp [w]
        rw [norm_div, hζnorm, div_one, norm_sub_rev, hdist]
      have hzrep : diskCrosscutPoint ζ r (Complex.arg w) = z := by
        have hpolar := Complex.norm_mul_exp_arg_mul_I w
        rw [hw] at hpolar
        unfold diskCrosscutPoint
        rw [hpolar]
        dsimp [w]
        field_simp
        ring
      have htpi : Complex.arg w ∈ Set.Ioo (-Real.pi) Real.pi := by
        constructor
        · exact Complex.neg_pi_lt_arg w
        · have hle := Complex.arg_le_pi w
          by_contra hn
          have heq : Complex.arg w = Real.pi := by linarith
          have hsq := diskCrosscutPoint_norm_sq hζ r (Complex.arg w)
          rw [hzrep, heq, Real.cos_pi] at hsq
          change ‖z‖ < 1 at hz
          have hnz := norm_nonneg z
          nlinarith
      refine ⟨Complex.arg w, ?_, hzrep⟩
      apply ((diskCrosscutPoint_disk_angles hζ hr hr₂).2.2.1 _ htpi).1
      rwa [hzrep]

/-- The conformal angular velocity has squared integral controlled by the
polar disk energy times the squared arclength factor. -/
theorem diskCrosscut_velocity_energy {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f unitDisk)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    ∃ v : ℝ → ℂ,
      (∀ t ∈ Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r),
        HasDerivAt (f ∘ diskCrosscutPoint ζ r) (v t) t) ∧
      ContinuousOn v (Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r)) ∧
      ENNReal.ofReal (diskCrosscutAngle r - (-diskCrosscutAngle r)) *
          (∫⁻ t in Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r),
            ENNReal.ofReal (‖v t‖ ^ 2)) ≤
        ENNReal.ofReal (2 * Real.pi * r ^ 2) *
          diskCrosscutEnergy (fun z => ENNReal.ofReal (‖deriv f z‖ ^ 2)) ζ r := by
  let γ := diskCrosscutPoint ζ r
  let u := fun t => -(ζ * (circleMap 0 r t * Complex.I))
  let v := fun t => deriv f (γ t) * u t
  let I := Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r)
  let F := fun z => ENNReal.ofReal (‖deriv f z‖ ^ 2)
  obtain ⟨_, hθ, hangles, _⟩ := diskCrosscutPoint_disk_angles hζ hr hr₂
  have hsub : I ⊆ Set.Ioo (-Real.pi) Real.pi :=
    Set.Ioo_subset_Ioo (neg_le_neg hθ.le) hθ.le
  have hmap : Set.MapsTo γ I unitDisk := fun t ht => (hangles t (hsub ht)).mpr ht
  have hd (t : ℝ) : HasDerivAt γ (u t) t := by
    unfold γ diskCrosscutPoint
    simpa only [u, circleMap, zero_add] using
      ((hasDerivAt_circleMap 0 r t).const_mul ζ).const_sub ζ
  have hu (t : ℝ) : ‖u t‖ = r := by
    unfold u
    rw [norm_neg, norm_mul, mem_sphere_zero_iff_norm.mp hζ, one_mul, norm_mul,
      Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr]
  have hderiv : ∀ t ∈ I, HasDerivAt (f ∘ γ) (v t) t := by
    intro t ht
    exact (hf _ (hmap ht)).differentiableAt.hasDerivAt.comp t (hd t)
  have hcont : ContinuousOn v I := by
    have hc : Continuous γ := (diskCrosscutPoint_image hζ hr hr₂).1
    have hcu : Continuous u :=
      (continuous_const.mul ((continuous_circleMap 0 r).mul continuous_const)).neg
    exact (hf.deriv.continuousOn.comp' hc.continuousOn hmap).mul hcu.continuousOn
  have heq : (∫⁻ t in I, ENNReal.ofReal (‖v t‖ ^ 2)) =
      ENNReal.ofReal (r ^ 2) * ∫⁻ t in I, unitDisk.indicator F (γ t) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change ENNReal.ofReal (‖deriv f (γ t) * u t‖ ^ 2) =
      ENNReal.ofReal (r ^ 2) * unitDisk.indicator F (γ t)
    rw [Set.indicator_of_mem (hmap ht), norm_mul, hu, mul_pow, mul_comm,
      ENNReal.ofReal_mul (sq_nonneg r)]
  have hle : (∫⁻ t in I, unitDisk.indicator F (γ t)) ≤ diskCrosscutEnergy F ζ r :=
    lintegral_mono_set hsub
  have hlen : diskCrosscutAngle r - (-diskCrosscutAngle r) ≤ 2 * Real.pi := by linarith
  refine ⟨v, hderiv, hcont, ?_⟩
  rw [heq, ENNReal.ofReal_mul Real.two_pi_pos.le, mul_assoc]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hlen) (mul_le_mul_right hle _)

#print axioms diskCrosscut_velocity_energy

/-- Cauchy–Schwarz bounds the total speed by the square root of the interval
length times the squared speed integral. -/
theorem integrableOn_speed_of_small_square {a b ε : ℝ} (_hab : a < b) (hε : 0 < ε)
    {v : ℝ → ℂ} (hv : ContinuousOn v (Set.Ioo a b))
    (henergy : ENNReal.ofReal (b - a) *
      (∫⁻ t in Set.Ioo a b, ENNReal.ofReal (‖v t‖ ^ 2)) < ENNReal.ofReal (ε ^ 2)) :
    IntegrableOn v (Set.Ioo a b) ∧ (∫ t in Set.Ioo a b, ‖v t‖) < ε := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioo a b)
  let W := fun t => ENNReal.ofReal ‖v t‖
  let L := ENNReal.ofReal (b - a)
  let Q := ∫⁻ t, W t ^ 2 ∂μ
  have hm : AEStronglyMeasurable v μ := hv.aestronglyMeasurable measurableSet_Ioo
  have hW : AEMeasurable W μ := hm.norm.aemeasurable.ennreal_ofReal
  have hL : (∫⁻ _t, (1 : ℝ≥0∞) ∂μ) = L := by
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
  have hQ : L * Q < ENNReal.ofReal ε ^ 2 := by
    simpa only [L, Q, μ, W, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow hε.le]
      using henergy
  have hcs : (∫⁻ t, W t ∂μ) ≤ L ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hW
    simpa only [Pi.mul_apply, one_mul, ENNReal.rpow_two, one_pow, hL, Q] using h
  have hsq : (∫⁻ t, W t ∂μ) ^ 2 ≤ L * Q := by
    have hsqrt (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← ENNReal.rpow_mul_natCast]
      norm_num
    have h := pow_le_pow_left' hcs 2
    rwa [mul_pow, hsqrt L, hsqrt Q] at h
  have hlt : (∫⁻ t, W t ∂μ) < ENNReal.ofReal ε := by
    by_contra! h
    exact not_lt_of_ge (pow_le_pow_left' h 2) (lt_of_le_of_lt hsq hQ)
  have hi : Integrable v μ := ⟨hm, (hasFiniteIntegral_iff_norm v).mpr
    (lt_trans hlt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (Eventually.of_forall fun t => norm_nonneg (v t))]
  exact hlt

#print axioms integrableOn_speed_of_small_square

/-- An integrable velocity on an open interval supplies the continuous closed
trace by its primitive, with the usual increment formula also at the endpoints. -/
theorem continuous_extension_of_integrable_velocity {a b : ℝ} (hab : a < b)
    {γ v : ℝ → ℂ} (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (v t) t)
    (hv : IntegrableOn v (Set.Ioo a b)) :
    ∃ η : ℝ → ℂ, ContinuousOn η (Set.Icc a b) ∧ Set.EqOn η γ (Set.Ioo a b) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
        η t - η s = ∫ x in s..t, v x := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have hm : m ∈ Set.Ioo a b := ⟨ham, hmb⟩
  have hinterval : IntervalIntegrable v volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hv
  have hsub : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      IntervalIntegrable v volume s t := by
    intro s hs t ht
    apply hinterval.mono_set
    apply Set.uIcc_subset_uIcc
    · simpa [Set.uIcc_of_le hab.le] using hs
    · simpa [Set.uIcc_of_le hab.le] using ht
  let P : ℝ → ℂ := fun t => ∫ x in a..t, v x
  have hP : ContinuousOn P (Set.Icc a b) := by
    simpa [P, Set.uIcc_of_le hab.le] using
      (intervalIntegral.continuousOn_primitive_interval' hinterval
        (Set.left_mem_uIcc : a ∈ Set.uIcc a b))
  have hPinc : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      P t - P s = ∫ x in s..t, v x := by
    intro s hs t ht
    exact intervalIntegral.integral_interval_sub_left
      (hsub a ⟨le_rfl, hab.le⟩ t ht) (hsub a ⟨le_rfl, hab.le⟩ s hs)
  refine ⟨fun t => γ m + (P t - P m), ?_, ?_, ?_⟩
  · exact continuousOn_const.add (hP.sub continuousOn_const)
  · intro t ht
    have hmt : Set.uIcc m t ⊆ Set.Ioo a b := by
      intro u hu
      rcases le_total m t with h | h
      · rw [Set.uIcc_of_le h] at hu
        exact ⟨lt_of_lt_of_le ham hu.1, lt_of_le_of_lt hu.2 ht.2⟩
      · rw [Set.uIcc_of_ge h] at hu
        exact ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 hmb⟩
    have hftc : (∫ x in m..t, v x) = γ t - γ m :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hγ u (hmt hu))
        (hsub m (Set.Ioo_subset_Icc_self hm) t (Set.Ioo_subset_Icc_self ht))
    have hinc := hPinc m (Set.Ioo_subset_Icc_self hm) t (Set.Ioo_subset_Icc_self ht)
    rw [hftc] at hinc
    change γ m + (P t - P m) = γ t
    linear_combination hinc
  · intro s hs t ht _
    change (γ m + (P t - P m)) - (γ m + (P s - P m)) = _
    rw [← hPinc s hs t ht]
    abel

/-- The increment formula bounds the closed trace diameter by the total speed. -/
theorem diam_image_le_integral_velocity {a b : ℝ} {v η : ℝ → ℂ}
    (hv : IntegrableOn v (Set.Ioo a b))
    (hinc : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      η t - η s = ∫ x in s..t, v x) :
    Metric.diam (η '' Set.Icc a b) ≤ ∫ t in Set.Ioo a b, ‖v t‖ := by
  have hspeed : IntegrableOn (fun t => ‖v t‖) (Set.Ioo a b) := hv.norm
  have hbound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      dist (η s) (η t) ≤ ∫ x in Set.Ioo a b, ‖v x‖ := by
    intro s hs t ht hst
    have hsubset : Set.Ioo s t ⊆ Set.Ioo a b := by
      intro x hx
      exact ⟨lt_of_le_of_lt hs.1 hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hmono : (∫ x in Set.Ioo s t, ‖v x‖) ≤ ∫ x in Set.Ioo a b, ‖v x‖ :=
      setIntegral_mono_set hspeed (Filter.Eventually.of_forall fun x => norm_nonneg (v x))
        (Filter.Eventually.of_forall fun x hx => hsubset hx)
    calc
      dist (η s) (η t) = ‖η t - η s‖ := by rw [dist_comm, dist_eq_norm]
      _ = ‖∫ x in s..t, v x‖ := by rw [hinc s hs t ht hst]
      _ ≤ ∫ x in s..t, ‖v x‖ := intervalIntegral.norm_integral_le_integral_norm hst
      _ = ∫ x in Set.Ioo s t, ‖v x‖ := by
        rw [intervalIntegral.integral_of_le hst, ← restrict_Ioo_eq_restrict_Ioc]
      _ ≤ ∫ x in Set.Ioo a b, ‖v x‖ := hmono
  apply Metric.diam_le_of_forall_dist_le (integral_nonneg fun x => norm_nonneg (v x))
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rcases le_total s t with hst | hts
  · exact hbound s hs t ht hst
  · rw [dist_comm]
    exact hbound t ht s hs hts

/-- The restriction of an injective analytic disk map is open. -/
theorem analytic_injOn_unitDisk_isOpenMap {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) (hinj : Set.InjOn f unitDisk) :
    IsOpenMap (fun z : unitDisk => f z) := by
  have hopen : IsOpen unitDisk := by
    simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
      IsOpen {z : ℂ | ‖z‖ < (1 : ℝ)})
  have hd := deriv_ne_zero_of_analyticOnNhd_injOn hopen hf hinj
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨z, hz, rfl⟩
  have hzS : Subtype.val '' S ∈ nhds (z : ℂ) :=
    (hopen.isOpenMap_subtype_val S hS).mem_nhds ⟨z, hz, rfl⟩
  have hi : f '' (Subtype.val '' S) ∈ nhds (f z) := by
    rw [← (hf z z.property).hasStrictDerivAt.map_nhds_eq (hd z z.property)]
    exact Filter.image_mem_map hzS
  simpa [Set.image_image, Function.comp_def] using hi

/-- The endpoint of an image trace lies on the target frontier if its source
endpoint lies outside the open disk. -/
theorem disk_arc_endpoint_mem_frontier {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hb : Set.BijOn f unitDisk U) (hf : IsOpenMap (fun z : unitDisk => f z))
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) {γ η : ℝ → ℂ}
    (hγ : Continuous γ) (hη : ContinuousOn η (Set.Icc a b))
    (hmap : Set.MapsTo γ (Set.Ioo a b) unitDisk)
    (heq : Set.EqOn η (f ∘ γ) (Set.Ioo a b)) (hz : γ x ∉ unitDisk) :
    η x ∈ frontier U := by
  have hxcl : x ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact hx
  let : NeBot (𝓝[Set.Ioo a b] x) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hηlim : Tendsto η (𝓝[Set.Ioo a b] x) (𝓝 (η x)) :=
    (hη x hx).mono Set.Ioo_subset_Icc_self
  have hγlim : Tendsto γ (𝓝[Set.Ioo a b] x) (𝓝 (γ x)) :=
    (hγ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hclosure : η x ∈ closure U := by
    apply mem_closure_of_tendsto hηlim
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [heq ht]
    exact hb.mapsTo (hmap ht)
  have hnot : η x ∉ U := by
    intro hxU
    obtain ⟨z, hzD, hzf⟩ := hb.surjOn hxU
    have hne : z ≠ γ x := by
      intro h
      exact hz (h ▸ hzD)
    have hd : 0 < dist z (γ x) := dist_pos.mpr hne
    let S : Set unitDisk := {w | (w : ℂ) ∈ Metric.ball z (dist z (γ x) / 2)}
    have hS : IsOpen S := Metric.isOpen_ball.preimage continuous_subtype_val
    have hSimage : IsOpen ((fun w : unitDisk => f w) '' S) := hf S hS
    have hmem : η x ∈ (fun w : unitDisk => f w) '' S := by
      refine ⟨⟨z, hzD⟩, ?_, hzf⟩
      simp [S, Metric.mem_ball, hd]
    have hevent₁ : ∀ᶠ t in 𝓝[Set.Ioo a b] x,
        η t ∈ (fun w : unitDisk => f w) '' S :=
      hηlim (hSimage.mem_nhds hmem)
    have hevent₂ : ∀ᶠ t in 𝓝[Set.Ioo a b] x,
        γ t ∈ Metric.ball (γ x) (dist z (γ x) / 2) :=
      hγlim (Metric.ball_mem_nhds _ (by linarith))
    obtain ⟨t, ht, ht₁, ht₂⟩ :=
      (eventually_mem_nhdsWithin.and (hevent₁.and hevent₂)).exists
    obtain ⟨w, hw, hwf⟩ := ht₁
    have hwγ : (w : ℂ) = γ t := by
      apply hb.injOn w.property (hmap ht)
      calc
        f w = η t := hwf
        _ = f (γ t) := heq ht
    have hdist : dist (γ t) z < dist z (γ x) / 2 := by
      simpa [S, Metric.mem_ball, hwγ] using hw
    have hdist' : dist (γ t) (γ x) < dist z (γ x) / 2 := ht₂
    have htri := dist_triangle z (γ t) (γ x)
    rw [dist_comm z (γ t)] at htri
    linarith
  rw [hU.frontier_eq]
  exact ⟨hclosure, hnot⟩

/-- Affine reparametrisation preserves both trace images and orders the endpoints
at zero and one. -/
theorem rescale_crosscut_to_unitInterval {a b : ℝ} (hab : a < b) {η : ℝ → ℂ}
    (hη : ContinuousOn η (Set.Icc a b)) (hinj : Set.InjOn η (Set.Ioo a b)) :
    ∃ η' : ℝ → ℂ, ContinuousOn η' (Set.Icc 0 1) ∧ Set.InjOn η' (Set.Ioo 0 1) ∧
      η' '' Set.Ioo 0 1 = η '' Set.Ioo a b ∧ η' '' Set.Icc 0 1 = η '' Set.Icc a b ∧
      η' 0 = η a ∧ η' 1 = η b := by
  let φ : ℝ → ℝ := fun t => a + (b - a) * t
  have hba : 0 < b - a := sub_pos.mpr hab
  have hφcont : Continuous φ := by
    dsimp [φ]
    fun_prop
  have hopen : Set.MapsTo φ (Set.Ioo 0 1) (Set.Ioo a b) := by
    intro t ht
    dsimp [φ]
    constructor
    · nlinarith [mul_pos hba ht.1]
    · nlinarith [mul_pos hba (sub_pos.mpr ht.2)]
  have hclosed : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc a b) := by
    intro t ht
    dsimp [φ]
    constructor
    · nlinarith [mul_nonneg hba.le ht.1]
    · nlinarith [mul_nonneg hba.le (sub_nonneg.mpr ht.2)]
  have hinv (x : ℝ) : φ ((x - a) / (b - a)) = x := by
    dsimp [φ]
    field_simp [ne_of_gt hba]
    ring
  have hopen_image : φ '' Set.Ioo 0 1 = Set.Ioo a b := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hopen ht
    · intro hx
      refine ⟨(x - a) / (b - a), ⟨div_pos (sub_pos.mpr hx.1) hba, ?_⟩, hinv x⟩
      exact (div_lt_one hba).2 (by linarith [hx.2])
  have hclosed_image : φ '' Set.Icc 0 1 = Set.Icc a b := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hclosed ht
    · intro hx
      refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, ?_⟩, hinv x⟩
      exact (div_le_one hba).2 (by linarith [hx.2])
  refine ⟨η ∘ φ, hη.comp hφcont.continuousOn hclosed, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have heq : φ x = φ y := hinj (hopen hx) (hopen hy) hxy
    have hm : (b - a) * x = (b - a) * y := by
      dsimp [φ] at heq
      linarith
    exact mul_left_cancel₀ (ne_of_gt hba) hm
  · rw [Set.image_comp, hopen_image]
  · rw [Set.image_comp, hclosed_image]
  · simp [φ]
  · simp [φ]

#print axioms rescale_crosscut_to_unitInterval

#print axioms diam_image_le_integral_velocity
#print axioms continuous_extension_of_integrable_velocity
#print axioms analytic_injOn_unitDisk_isOpenMap
#print axioms disk_arc_endpoint_mem_frontier

end RigidityBubbles
