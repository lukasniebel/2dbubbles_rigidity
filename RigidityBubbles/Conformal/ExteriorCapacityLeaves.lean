module

public import RigidityBubbles.Conformal.ExteriorLevelSets
public import RigidityBubbles.Potential.Basic
public import RigidityBubbles.Potential.LogEnergyApproximation
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! Constant logarithmic potential on each analytic exterior level. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The image of normalized angle measure on the reciprocal circle. -/
def exteriorLevelCircleMeasure {E : Set ℂ} (F : ExteriorMap E) (r : ℝ) : Measure ℂ :=
  Measure.map (fun t : ℝ => F.φ ((circleMap 0 r⁻¹ t)⁻¹))
    (ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ioc 0 (2 * Real.pi)))

theorem exteriorLevelCircleMeasure_probability {E : Set ℂ} (hE : IsCompact E)
    (F : ExteriorMap E) {r : ℝ} (hr : 1 < r) :
    ∃ μ : ProbabilityMeasure ℂ, (μ : Measure ℂ) = exteriorLevelCircleMeasure F r ∧
      μ ∈ supportedProbabilities (exteriorLevel F r) := by
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  let a : ℝ → ℂ := fun t => (circleMap 0 r⁻¹ t)⁻¹
  let f : ℝ → ℂ := fun t => F.φ (a t)
  let ν : Measure ℝ := ENNReal.ofReal ((2 * Real.pi)⁻¹) •
    volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hanorm (t : ℝ) : ‖a t‖ = r := by
    dsimp [a]
    rw [norm_inv, norm_circleMap_zero, abs_of_pos (inv_pos.mpr hrpos), inv_inv]
  have haext (t : ℝ) : a t ∈ exteriorDisk := by
    change 1 < ‖a t‖
    rw [hanorm]
    exact hr
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousAt (circleMap (0 : ℂ) r⁻¹) t := (continuous_circleMap 0 r⁻¹).continuousAt
    have hn : circleMap (0 : ℂ) r⁻¹ t ≠ 0 := by
      exact circleMap_ne_center (inv_ne_zero (ne_of_gt hrpos))
    exact hc.inv₀ hn
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (F.analytic (a t) (haext t)).continuousAt.comp (ha.continuousAt)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hν : ν Set.univ = 1 := by
    dsimp [ν]
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc]
    simp only [sub_zero, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hπ.le), inv_mul_cancel₀ (ne_of_gt hπ)]
    simp
  have hm : (exteriorLevelCircleMeasure F r) Set.univ = 1 := by
    change (Measure.map f ν) Set.univ = 1
    rw [Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hν
  let μ : ProbabilityMeasure ℂ := ⟨exteriorLevelCircleMeasure F r,
    isProbabilityMeasure_iff.mpr hm⟩
  refine ⟨μ, rfl, ?_⟩
  change (exteriorLevelCircleMeasure F r) (exteriorLevel F r) = 1
  have hclosed : IsClosed (exteriorLevel F r) := (exteriorLevel_isCompact hE F hr).isClosed
  have hin (t : ℝ) : f t ∈ exteriorLevel F r := by
    apply hclosed.frontier_subset
    rw [exteriorLevel_frontier hE F hr]
    refine ⟨a t, ?_, rfl⟩
    simpa [Metric.mem_sphere, dist_zero_right] using hanorm t
  change (Measure.map f ν) (exteriorLevel F r) = 1
  rw [Measure.map_apply hf.measurable hclosed.measurableSet]
  have hpre : f ⁻¹' exteriorLevel F r = Set.univ := Set.eq_univ_iff_forall.mpr hin
  rw [hpre]
  exact hν

theorem exteriorLevelCircleMeasure_singleton {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) (x : ℂ) : exteriorLevelCircleMeasure F r {x} = 0 := by
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  let a : ℝ → ℂ := fun t => (circleMap 0 r⁻¹ t)⁻¹
  let f : ℝ → ℂ := fun t => F.φ (a t)
  have hanorm (t : ℝ) : ‖a t‖ = r := by
    dsimp [a]
    rw [norm_inv, norm_circleMap_zero, abs_of_pos (inv_pos.mpr hrpos), inv_inv]
  have haext (t : ℝ) : a t ∈ exteriorDisk := by
    change 1 < ‖a t‖
    rw [hanorm]
    exact hr
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousAt (circleMap (0 : ℂ) r⁻¹) t := (continuous_circleMap 0 r⁻¹).continuousAt
    have hn : circleMap (0 : ℂ) r⁻¹ t ≠ 0 :=
      circleMap_ne_center (inv_ne_zero (ne_of_gt hrpos))
    exact hc.inv₀ hn
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (F.analytic (a t) (haext t)).continuousAt.comp ha.continuousAt
  have hinj : Set.InjOn f (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    intro s hs t ht heq
    have hae : a s = a t := F.bijective.2.1 (haext s) (haext t) heq
    have hcircle : circleMap (0 : ℂ) r⁻¹ s = circleMap 0 r⁻¹ t := by
      have hh := congrArg Inv.inv hae
      simpa [a] using hh
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    exact eq_of_circleMap_eq (inv_ne_zero (ne_of_gt hrpos)) hdist hcircle
  have hsub : (f ⁻¹' ({x} : Set ℂ) ∩ Set.Ioc (0 : ℝ) (2 * Real.pi)).Subsingleton := by
    intro s hs t ht
    apply hinj hs.2 ht.2
    exact (Set.mem_singleton_iff.mp hs.1).trans (Set.mem_singleton_iff.mp ht.1).symm
  have hzero : volume (f ⁻¹' ({x} : Set ℂ) ∩ Set.Ioc (0 : ℝ) (2 * Real.pi)) = 0 :=
    hsub.countable.measure_zero volume
  unfold exteriorLevelCircleMeasure
  change (Measure.map f (ENNReal.ofReal ((2 * Real.pi)⁻¹) •
    volume.restrict (Set.Ioc 0 (2 * Real.pi)))) {x} = 0
  rw [Measure.map_apply hf.measurable (measurableSet_singleton x), smul_apply,
    Measure.restrict_apply (hf.measurable (measurableSet_singleton x)), hzero]
  simp

/-- Multiplication by the reciprocal variable cancels the pole of the map. -/
theorem exists_exteriorMap_pole_removed {E : Set ℂ} (F : ExteriorMap E) (x : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g unitDisk ∧ g 0 = (F.c : ℂ) ∧
      ∀ w ∈ unitDisk, w ≠ 0 → g w = w * (F.φ w⁻¹ - x) := by
  obtain ⟨R, hR, _, hregular⟩ := F.exists_analytic_laurent_regular_part
  let g : ℂ → ℂ := fun w => (F.c : ℂ) * (1 + w * R w) - w * x
  refine ⟨g, ?_, ?_, ?_⟩
  · intro w hw
    dsimp [g]
    exact (analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul (hR w hw)))).sub
      (analyticAt_id.mul analyticAt_const)
  · simp [g]
  · intro w hw hw0
    have hwlt : ‖w‖ < 1 := hw
    have hext : w⁻¹ ∈ exteriorDisk := by
      change 1 < ‖w⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).2 hwlt
    have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
    have hreg : R w = F.φ w⁻¹ / (F.c : ℂ) - w⁻¹ := by
      simpa only [inv_inv] using hregular w⁻¹ hext
    dsimp [g]
    rw [hreg]
    field_simp [hw0, hc]
    ring

/-- The pole-removed function has no zeros in the open reciprocal level disk. -/
theorem exteriorLevel_pole_removed_ne_zero {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) {x : ℂ} (hx : x ∈ exteriorLevel F r)
    (g : ℂ → ℂ) (hg0 : g 0 = (F.c : ℂ))
    (hg : ∀ w ∈ unitDisk, w ≠ 0 → g w = w * (F.φ w⁻¹ - x))
    {w : ℂ} (hw : ‖w‖ < r⁻¹) : g w ≠ 0 := by
  by_cases hw0 : w = 0
  · subst w
    rw [hg0]
    exact_mod_cast (ne_of_gt F.positive)
  · have hwunit : w ∈ unitDisk := by
      change ‖w‖ < 1
      exact lt_trans hw (inv_lt_one_of_one_lt₀ hr)
    have hinv : r < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr hw0) hw
    intro hzero
    have hφ : F.φ w⁻¹ = x := by
      have hprod : w * (F.φ w⁻¹ - x) = 0 := (hg w hwunit hw0).symm.trans hzero
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hw0)
    apply hx
    exact ⟨w⁻¹, hinv, hφ⟩

/-- Jensen's correction vanishes when an analytic function has no zero in
the open disk, even if zeros occur on its boundary. -/
theorem circleAverage_log_norm_of_no_zero_open_ball {g : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 R))
    (hg0 : g 0 ≠ 0) (hnz : ∀ z : ℂ, ‖z‖ < R → g z ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖g z‖) 0 R = Real.log ‖g 0‖ := by
  have hg' : AnalyticOnNhd ℂ g (Metric.closedBall 0 |R|) := by
    simpa [abs_of_pos hR] using hg
  have hj := hg'.circleAverage_log_norm hg0
  rw [abs_of_pos hR] at hj
  have hsum : (∑ᶠ u, (MeromorphicOn.divisor g (Metric.closedBall 0 R) u : ℝ) *
      Real.log (R * ‖(0 : ℂ) - u‖⁻¹)) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) R
    · have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      by_cases huin : ‖u‖ < R
      · have hne := hnz u huin
        have hord := (hg u hu).analyticOrderAt_eq_zero.mpr hne
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg hu, hord]
        simp
      · have heq : ‖u‖ = R := le_antisymm huR (le_of_not_gt huin)
        have hnorm : ‖u‖ ≠ 0 := by rw [heq]; exact ne_of_gt hR
        simp [norm_neg, heq, ne_of_gt hR]
    · have hdiv : MeromorphicOn.divisor g (Metric.closedBall 0 R) u = 0 := by
        by_contra h
        exact hu ((MeromorphicOn.divisor g (Metric.closedBall 0 R)).supportWithinDomain h)
      simp [hdiv]
  rw [hsum] at hj
  simpa using hj

theorem exteriorLevel_circle_log_dist {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) {x : ℂ} (hx : x ∈ exteriorLevel F r) :
    CircleIntegrable (fun w : ℂ => Real.log (dist x (F.φ w⁻¹))) 0 r⁻¹ ∧
      Real.circleAverage (fun w : ℂ => Real.log (dist x (F.φ w⁻¹))) 0 r⁻¹ =
        Real.log (F.c * r) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hR : 0 < r⁻¹ := inv_pos.mpr hr0
  have hR1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  obtain ⟨g, hg, hg0, hgprod⟩ := exists_exteriorMap_pole_removed F x
  have hg0' : g 0 ≠ 0 := by rw [hg0]; exact_mod_cast (ne_of_gt F.positive)
  have hclosed : Metric.closedBall (0 : ℂ) r⁻¹ ⊆ unitDisk := by
    intro w hw
    change ‖w‖ < 1
    have hw' : ‖w‖ ≤ r⁻¹ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact lt_of_le_of_lt hw' hR1
  have hgclosed := hg.mono hclosed
  have hmean := circleAverage_log_norm_of_no_zero_open_ball hR hgclosed hg0'
    (fun w hw => exteriorLevel_pole_removed_ne_zero F hr hx g hg0 hgprod hw)
  have hball : IsPreconnected unitDisk := by
    have heq : unitDisk = Metric.ball (0 : ℂ) 1 := by
      ext z
      change ‖z‖ < 1 ↔ dist z 0 < 1
      rw [dist_zero_right]
    rw [heq]
    exact Metric.isPreconnected_ball
  have hnz : ∀ᶠ w in Filter.codiscreteWithin unitDisk, g w ≠ 0 := by
    rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected hball with hz | hz
    · exfalso
      apply hg0'
      exact hz (by simp [unitDisk])
    · exact hz
  have hsphere : Metric.sphere (0 : ℂ) |r⁻¹| ⊆ unitDisk := by
    intro w hw
    have hw' : ‖w‖ = r⁻¹ := by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] using hw
    change ‖w‖ < 1
    linarith
  have hcod := hnz.filter_mono (Filter.codiscreteWithin_mono hsphere)
  have hident : (fun w : ℂ => Real.log (dist x (F.φ w⁻¹))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r⁻¹|)]
      (fun w => Real.log ‖g w‖ - Real.log r⁻¹) := by
    filter_upwards [hcod, Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r⁻¹|)] with w hwg hw
    have hwnorm : ‖w‖ = r⁻¹ := by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] using hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwnorm]; exact ne_of_gt hR)
    have hwunit : w ∈ unitDisk := hsphere hw
    have hprod := hgprod w hwunit hw0
    have hd : F.φ w⁻¹ - x ≠ 0 := by
      intro h
      apply hwg
      rw [hprod, h, mul_zero]
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hdnorm : ‖F.φ w⁻¹ - x‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    rw [hprod, norm_mul, Real.log_mul hnorm hdnorm, hwnorm]
    rw [dist_eq_norm, norm_sub_rev]
    ring
  have hgsphere : AnalyticOnNhd ℂ g (Metric.sphere (0 : ℂ) |r⁻¹|) := by
    apply hgclosed.mono
    simpa only [abs_of_pos hR] using (Metric.sphere_subset_closedBall :
      Metric.sphere (0 : ℂ) r⁻¹ ⊆ Metric.closedBall 0 r⁻¹)
  have hgi : CircleIntegrable (fun w : ℂ => Real.log ‖g w‖) 0 r⁻¹ :=
    hgsphere.meromorphicOn.circleIntegrable_log_norm
  have hci : CircleIntegrable (fun _ : ℂ => Real.log r⁻¹) 0 r⁻¹ := circleIntegrable_const _ _ _
  have hsub := hgi.sub hci
  constructor
  · exact hsub.congr_codiscreteWithin hident.symm
  · rw [Real.circleAverage_congr_codiscreteWithin hident (ne_of_gt hR),
      Real.circleAverage_fun_sub hgi hci, Real.circleAverage_const, hmean, hg0]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos F.positive, Real.log_inv]
    rw [Real.log_mul (ne_of_gt F.positive) (ne_of_gt hr0)]
    ring

/-- A supported atomless probability with a known logarithmic distance average
has the corresponding shifted potential and scale bound. -/
theorem shiftedPotential_of_log_distance_average {K : Set ℂ} (hK : IsCompact K)
    (μ : ProbabilityMeasure ℂ) (hμ : μ ∈ supportedProbabilities K)
    {x : ℂ} (hx : x ∈ K) (hzero : (μ : Measure ℂ) {x} = 0)
    {q : ℝ} (hq : 0 < q)
    (hint : Integrable (fun y : ℂ => Real.log (dist x y)) (μ : Measure ℂ))
    (hmean : (∫ y, Real.log (dist x y) ∂(μ : Measure ℂ)) = Real.log q) :
    q ≤ energyScale K ∧
      (∫⁻ y, shiftedLogKernel K x y ∂(μ : Measure ℂ)) =
        ENNReal.ofReal (Real.log (energyScale K / q)) := by
  have hscale : 0 < energyScale K := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hsupport := supportedProbability_ae_mem hK μ hμ
  have hne : ∀ᵐ y ∂(μ : Measure ℂ), x ≠ y := by
    rw [ae_iff]
    simpa [eq_comm] using hzero
  have hle : ∀ᵐ y ∂(μ : Measure ℂ), Real.log (dist x y) ≤ Real.log (energyScale K) := by
    filter_upwards [hsupport, hne] with y hy hxy
    exact Real.log_le_log (dist_pos.mpr hxy) (dist_le_energyScale_of_isCompact hK hx hy)
  have hlogle : Real.log q ≤ Real.log (energyScale K) := by
    have h := integral_mono_ae hint (integrable_const _) hle
    simpa [hmean] using h
  have hqscale : q ≤ energyScale K := (Real.log_le_log_iff hq hscale).mp hlogle
  let f : ℂ → ℝ := fun y => Real.log (energyScale K) - Real.log (dist x y)
  have hf : Integrable f (μ : Measure ℂ) := (integrable_const _).sub hint
  have hf0 : 0 ≤ᵐ[(μ : Measure ℂ)] f := hle.mono fun y hy => sub_nonneg.mpr hy
  have hker : shiftedLogKernel K x =ᵐ[(μ : Measure ℂ)] fun y => ENNReal.ofReal (f y) := by
    filter_upwards [hne] with y hxy
    have hd : dist x y ≠ 0 := ne_of_gt (dist_pos.mpr hxy)
    simp [shiftedLogKernel, hxy, f, Real.log_div hscale.ne' hd]
  refine ⟨hqscale, ?_⟩
  rw [lintegral_congr_ae hker, ← ofReal_integral_eq_lintegral_ofReal hf hf0]
  have hval : (∫ y, f y ∂(μ : Measure ℂ)) = Real.log (energyScale K / q) := by
    dsimp [f]
    rw [integral_sub (integrable_const _) hint, hmean, Real.log_div hscale.ne' hq.ne']
    simp
  rw [hval]

/-- The pushed circle probability has the integrable logarithmic distance
and mean prescribed by the reciprocal-circle formula. -/
theorem exteriorLevelCircleMeasure_log_average {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) {x : ℂ} (hx : x ∈ exteriorLevel F r) :
    Integrable (fun y : ℂ => Real.log (dist x y)) (exteriorLevelCircleMeasure F r) ∧
      (∫ y, Real.log (dist x y) ∂exteriorLevelCircleMeasure F r) = Real.log (F.c * r) := by
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  let a : ℝ → ℂ := fun t => (circleMap 0 r⁻¹ t)⁻¹
  let f : ℝ → ℂ := fun t => F.φ (a t)
  let ν : Measure ℝ := ENNReal.ofReal ((2 * Real.pi)⁻¹) •
    volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hanorm (t : ℝ) : ‖a t‖ = r := by
    dsimp [a]
    rw [norm_inv, norm_circleMap_zero, abs_of_pos (inv_pos.mpr hrpos), inv_inv]
  have haext (t : ℝ) : a t ∈ exteriorDisk := by
    change 1 < ‖a t‖
    rw [hanorm]
    exact hr
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousAt (circleMap (0 : ℂ) r⁻¹) t := (continuous_circleMap 0 r⁻¹).continuousAt
    have hn : circleMap (0 : ℂ) r⁻¹ t ≠ 0 := circleMap_ne_center (inv_ne_zero (ne_of_gt hrpos))
    exact hc.inv₀ hn
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (F.analytic (a t) (haext t)).continuousAt.comp ha.continuousAt
  let L : ℂ → ℝ := fun y => Real.log (dist x y)
  have hLm : Measurable L := by
    dsimp [L]
    exact Real.measurable_log.comp ((continuous_const.dist continuous_id).measurable)
  obtain ⟨hcircle, hmean⟩ := exteriorLevel_circle_log_dist F hr hx
  have hi : Integrable (L ∘ f) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    simpa [CircleIntegrable, L, f, a, Function.comp_def] using hcircle
  have his : Integrable (L ∘ f) ν := hi.smul_measure ENNReal.ofReal_ne_top
  have him : Integrable L (exteriorLevelCircleMeasure F r) := by
    change Integrable L (Measure.map f ν)
    exact (integrable_map_measure hLm.aestronglyMeasurable hfc.measurable.aemeasurable).2 his
  refine ⟨him, ?_⟩
  change (∫ y, L y ∂Measure.map f ν) = _
  rw [integral_map hfc.measurable.aemeasurable hLm.aestronglyMeasurable]
  dsimp [ν]
  rw [integral_smul_measure]
  have hcoef : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr Real.two_pi_pos.le
  rw [ENNReal.toReal_ofReal hcoef]
  simpa [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    L, f, a, smul_eq_mul] using hmean

theorem exteriorLevel_const_shiftedPotential {E : Set ℂ} (hE : IsCompact E)
    (F : ExteriorMap E) {r : ℝ} (hr : 1 < r) (μ : ProbabilityMeasure ℂ)
    (hμ : (μ : Measure ℂ) = exteriorLevelCircleMeasure F r) :
    F.c * r ≤ energyScale (exteriorLevel F r) ∧
      ∀ x ∈ exteriorLevel F r,
        (∫⁻ y, shiftedLogKernel (exteriorLevel F r) x y ∂(μ : Measure ℂ)) =
          ENNReal.ofReal (Real.log (energyScale (exteriorLevel F r) / (F.c * r))) := by
  have hK : IsCompact (exteriorLevel F r) := exteriorLevel_isCompact hE F hr
  obtain ⟨ν, hνeq, hνsupport⟩ := exteriorLevelCircleMeasure_probability hE F hr
  have hsupport : μ ∈ supportedProbabilities (exteriorLevel F r) := by
    change (μ : Measure ℂ) (exteriorLevel F r) = 1
    rw [hμ, ← hνeq]
    exact hνsupport
  have hq : 0 < F.c * r := mul_pos F.positive (lt_trans zero_lt_one hr)
  have hpoint (x : ℂ) (hx : x ∈ exteriorLevel F r) :
      F.c * r ≤ energyScale (exteriorLevel F r) ∧
      (∫⁻ y, shiftedLogKernel (exteriorLevel F r) x y ∂(μ : Measure ℂ)) =
        ENNReal.ofReal (Real.log (energyScale (exteriorLevel F r) / (F.c * r))) := by
    have hlog := exteriorLevelCircleMeasure_log_average F hr hx
    have hzero : (μ : Measure ℂ) {x} = 0 := by
      rw [hμ]
      exact exteriorLevelCircleMeasure_singleton F hr x
    apply shiftedPotential_of_log_distance_average hK μ hsupport hx hzero hq
    · simpa [hμ] using hlog.1
    · simpa [hμ] using hlog.2
  obtain ⟨x, hx⟩ := (supportedProbability_ae_mem hK μ hsupport).exists
  exact ⟨(hpoint x hx).1, fun y hy => (hpoint y hy).2⟩

theorem iSup_neg_log_exteriorLevelRadius {c : ℝ} (hc : 0 < c) :
    (⨆ n : ℕ, ((-Real.log (c * exteriorLevelRadius n) : ℝ) : EReal)) =
      ((-Real.log c : ℝ) : EReal) := by
  have hmul : Filter.Tendsto (fun n : ℕ => c * exteriorLevelRadius n)
      Filter.atTop (𝓝 c) := by
    simpa using (Filter.Tendsto.const_mul c exteriorLevelRadius_decreases.2)
  have hreal : Filter.Tendsto (fun n : ℕ => -Real.log (c * exteriorLevelRadius n))
      Filter.atTop (𝓝 (-Real.log c)) :=
    ((Real.continuousAt_log (ne_of_gt hc)).tendsto.comp hmul).neg
  have hereal : Filter.Tendsto
      (fun n : ℕ => ((-Real.log (c * exteriorLevelRadius n) : ℝ) : EReal))
      Filter.atTop (𝓝 ((-Real.log c : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  apply le_antisymm
  · apply iSup_le
    intro n
    apply EReal.coe_le_coe
    apply neg_le_neg
    apply Real.log_le_log hc
    calc
      c = c * 1 := by simp
      _ ≤ c * exteriorLevelRadius n := mul_le_mul_of_nonneg_left
        (exteriorLevelRadius_one_lt n).le hc.le
  · exact le_of_tendsto hereal (Filter.Eventually.of_forall fun n =>
      le_iSup (fun j : ℕ => ((-Real.log (c * exteriorLevelRadius j) : ℝ) : EReal)) n)

#print axioms exteriorLevel_pole_removed_ne_zero
#print axioms iSup_neg_log_exteriorLevelRadius
#print axioms exteriorLevelCircleMeasure_singleton
#print axioms exteriorLevelCircleMeasure_probability
#print axioms exists_exteriorMap_pole_removed

end RigidityBubbles
#print axioms RigidityBubbles.exteriorLevel_circle_log_dist

#print axioms RigidityBubbles.exteriorLevel_const_shiftedPotential
