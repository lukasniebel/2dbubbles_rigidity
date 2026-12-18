module

public import RigidityBubbles.Conformal.HardyBoundary
public import RigidityBubbles.Conformal.HardyPoisson
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import RigidityBubbles.Analytic.Series
public import RigidityBubbles.Analytic.Coefficients
public import RigidityBubbles.Analytic.DiskSeries
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Radial Hardy norm and boundary velocity

The analytic part of Lemma 5.3 (`lem:perimeter-hardy`). Poisson smoothing
with the exterior pole removed gives an upper bound on radial length.
The analytic square root and Parseval then supply a strong boundary limit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology Interval BigOperators

namespace RigidityBubbles

/-- For a simple complex arc the Hausdorff length bounds variation, by the
linear isometry from the complex plane to the Euclidean plane. -/
private theorem hardy_simple_arc_variation {γ : ℝ → ℂ} {a b : ℝ}
    (hc : ContinuousOn γ (Set.Icc a b)) (hi : Set.InjOn γ (Set.Icc a b)) :
    eVariationOn γ (Set.Icc a b) ≤ Measure.hausdorffMeasure 1 (γ '' Set.Icc a b) := by
  let e := Complex.orthonormalBasisOneI.repr
  have hinj : Set.InjOn (e ∘ γ) (Set.Icc a b) := by
    intro x hx y hy h
    exact hi hx hy (e.injective h)
  have h := eVariationOn_le_hausdorffMeasure_image_Icc_of_injectiveOn (e ∘ γ)
    (e.continuous.comp_continuousOn hc) hinj
  rw [Set.image_comp, e.isometry.hausdorffMeasure_image (Or.inl (by norm_num))] at h
  simpa only [eVariationOn, Function.comp_apply, e.isometry.edist_eq] using h

/-- A continuous injective circular trace of a finite-Hausdorff-length frontier
has bounded variation over its full angular period. -/
theorem exterior_boundary_variation_finite {E : Set ℂ} (hE : FilledRectifiableJordanSet E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (hb : Set.BijOn Φ (Metric.sphere (0 : ℂ) 1) (frontier E)) :
    eVariationOn (hardyExteriorCircle Φ 1) (Set.Icc 0 (2 * Real.pi)) < ⊤ := by
  have hs (t : ℝ) : hardyCirclePoint t ∈ Metric.sphere (0 : ℂ) 1 := by
    simp [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I]
  have hc : Continuous (Φ ∘ hardyCirclePoint) := by
    apply hΦ.comp_continuous
    · unfold hardyCirclePoint
      fun_prop
    · intro t
      change 1 ≤ ‖hardyCirclePoint t‖
      simp [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I]
  have harc (a b : ℝ) (hab : b - a < 2 * Real.pi) :
      eVariationOn (Φ ∘ hardyCirclePoint) (Set.Icc a b) < ⊤ := by
    have hi : Set.InjOn (Φ ∘ hardyCirclePoint) (Set.Icc a b) := by
      intro x hx y hy hxy
      apply Circle.exp_injOn_Icc hab hx hy
      apply Circle.ext
      rw [Circle.coe_exp, Circle.coe_exp]
      exact hb.injOn (hs x) (hs y) hxy
    have hm : Set.MapsTo (Φ ∘ hardyCirclePoint) (Set.Icc a b) (frontier E) :=
      fun t _ => hb.mapsTo (hs t)
    exact lt_of_le_of_lt (hardy_simple_arc_variation hc.continuousOn hi)
      (lt_of_le_of_lt (measure_mono hm.image_subset) hE.2.2.2.2)
  have heq : hardyExteriorCircle Φ 1 = Φ ∘ hardyCirclePoint := by
    funext t
    simp [hardyExteriorCircle]
  have hsum := eVariationOn.Icc_add_Icc (Φ ∘ hardyCirclePoint) Real.pi_pos.le
    (show Real.pi ≤ 2 * Real.pi by linarith [Real.pi_pos]) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsum
  rw [heq, ← hsum, ENNReal.add_lt_top]
  exact ⟨harc _ _ (by linarith [Real.pi_pos]), harc _ _ (by linarith [Real.pi_pos])⟩

/-- Angular speed on an exterior circle is its radius times the derivative norm.
Reciprocation changes the angular sign and gives the actual radial Hardy mean. -/
theorem exterior_circle_speed_eq_radialMean {E : Set ℂ} (F : ExteriorMap E)
    {D : ℂ → ℂ} (hD : AnalyticOnNhd ℂ D unitDisk)
    (hderiv : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹)
    {r : ℝ} (hr : 1 < r) :
    (∫ t, ‖deriv (hardyExteriorCircle F.φ r) t‖ ∂hardyAngleMeasure) =
      (2 * Real.pi * F.c * r) * (radialMean 1 D r⁻¹).toReal ∧
    radialMean 1 D r⁻¹ < ⊤ := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  let u : ℝ → ℝ := fun t => ‖D ((↑(r⁻¹) : ℂ) * hardyCirclePoint t)‖
  have hc : Continuous u := by
    apply hD.continuousOn.norm.comp_continuous
      (f := fun t => (↑(r⁻¹) : ℂ) * hardyCirclePoint t)
    · unfold hardyCirclePoint
      fun_prop
    · intro t
      change ‖(↑(r⁻¹) : ℂ) * hardyCirclePoint t‖ < 1
      simpa [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr0] using inv_lt_one_of_one_lt₀ hr
  have hu : Integrable u hardyAngleMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hc.intervalIntegrable 0 (2 * Real.pi))
  have hrad : radialMean 1 D r⁻¹ =
      ENNReal.ofReal ((1 / (2 * Real.pi)) * ∫ t, u t ∂hardyAngleMeasure) := by
    have hu0 : 0 ≤ᵐ[hardyAngleMeasure] u := Eventually.of_forall (fun _ => norm_nonneg _)
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hu hu0]
    simp only [radialMean, pow_one, u, hardyCirclePoint, hardyAngleMeasure]
  have hinv : (∫ t, ‖D ((r : ℂ) * hardyCirclePoint t)⁻¹‖ ∂hardyAngleMeasure) =
      ∫ t, u t ∂hardyAngleMeasure := by
    have h := circleAverage_inv_reciprocal (fun z => ‖D z‖) r
    simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      circleMap, zero_add, one_div] at h
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi)⁻¹ ≠ 0) h
  have hv : (fun t => ‖deriv (hardyExteriorCircle F.φ r) t‖) =
      fun t => r * F.c * ‖D ((r : ℂ) * hardyCirclePoint t)⁻¹‖ := by
    funext t
    have hz : (r : ℂ) * hardyCirclePoint t ∈ exteriorDisk := by
      change 1 < ‖(r : ℂ) * hardyCirclePoint t‖
      simpa [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr0] using hr
    rw [(hardyExteriorCircle_hasDerivAt F hr t).deriv, hderiv _ hz]
    simp [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0, abs_of_pos F.positive, mul_assoc]
  rw [hrad]
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  have hu0 : 0 ≤ ∫ t, u t ∂hardyAngleMeasure :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [hv, integral_const_mul, hinv, ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_ne_zero]

/-- Damped nonnegative coefficient sums converge even when the full sum is infinite. -/
theorem radial_coeffSqSum_tendsto (a : ℕ → ℂ) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n ∧ s n < 1) (hlim : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k => ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * s k ^ (2 * n)))
      atTop (𝓝 (coeffSqSum a)) := by
  let u : ℕ → ENNReal := fun k => ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * s k ^ (2 * n))
  have hu : ∀ k, u k ≤ coeffSqSum a := by
    intro k
    unfold u coeffSqSum
    apply tsum_le_tsum
    intro n
    apply ENNReal.ofReal_le_ofReal
    simpa using mul_le_of_le_one_right (sq_nonneg ‖a n‖)
      (pow_le_one₀ (hs k).1.le (hs k).2.le : s k ^ (2 * n) ≤ 1)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · unfold coeffSqSum
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have ht : Tendsto
        (fun k => ∑ n ∈ Finset.range N, ENNReal.ofReal (‖a n‖ ^ 2 * s k ^ (2 * n)))
        atTop (𝓝 (∑ n ∈ Finset.range N, ENNReal.ofReal (‖a n‖ ^ 2))) := by
      apply tendsto_finsetSum
      intro n hn
      have hterm : Tendsto (fun k => ‖a n‖ ^ 2 * s k ^ (2 * n))
          atTop (𝓝 (‖a n‖ ^ 2)) := by
        simpa using (tendsto_const_nhds.mul (hlim.pow (2 * n)))
      exact (ENNReal.continuous_ofReal.tendsto _).comp hterm
    rw [← ht.liminf_eq]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall (fun k => sum_le_tsum _))
  · exact Filter.limsup_le_of_le (h := Filter.Eventually.of_forall hu)

/-- Parseval makes the squared radial means monotone, with their Hardy supremum
attained as a limit along any sequence of interior radii tending to one. -/
theorem disk_square_radialMean_tendsto {D g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g unitDisk)
    (hsq : Set.EqOn (fun z => g z ^ 2) D unitDisk)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n ∧ s n < 1) (hlim : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => radialMean 1 D (s n)) atTop (𝓝 (hardyH1 D)) := by
  let a := diskTaylorCoeff g
  have ha : DiskSeries g a := (diskTaylorCoeff_spec hg).1
  have heq (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
      radialMean 1 D r = radialMean 2 g r := by
    unfold radialMean
    apply congrArg (fun x => ENNReal.ofReal (1 / (2 * Real.pi)) * x)
    apply lintegral_congr
    intro t
    have hz : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ unitDisk := by
      change ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        Complex.norm_exp_ofReal_mul_I] using hr1
    rw [← hsq hz, norm_pow, pow_one]
  have hnorm : hardyH1 D = coeffSqSum a := by
    rw [← hardyH2Sq_eq_hardyH1_of_diskSquare hsq, hardyH2Sq_eq_coeffSqSum ha]
  rw [hnorm]
  convert radial_coeffSqSum_tendsto a hs hlim using 1
  funext n
  rw [heq _ (hs n).1 (hs n).2, radialMean_two_eq_coeffSqSum ha (hs n).1 (hs n).2]

/-- Apply Parseval to the difference of two radial rescalings, on the
larger of the two circles. -/
private theorem hardy_radial_difference {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : DiskSeries g a) {r s : ℝ} (hr : 0 < r ∧ r < 1) (hs : 0 < s ∧ s < 1) :
    ENNReal.ofReal (1 / (2 * Real.pi)) *
        (∫⁻ t, ENNReal.ofReal (‖g ((r : ℂ) * hardyCirclePoint t) -
          g ((s : ℂ) * hardyCirclePoint t)‖^2) ∂hardyAngleMeasure) =
      ∑' n, ENNReal.ofReal (‖a n‖^2 * (r^n - s^n)^2) := by
  let R := max r s
  have hR : 0 < R := hr.1.trans_le (le_max_left _ _)
  have hR1 : R < 1 := max_lt hr.2 hs.2
  let f : ℝ → ℂ → ℂ := fun q z => g (((q / R : ℝ) : ℂ) * z)
  have hscale (q : ℝ) (hq : 0 < q) (hqR : q ≤ R) :
      DiskSeries (f q) (fun n => a n * (((q / R)^n : ℝ) : ℂ)) := by
    intro z hz
    have hz' : ((q / R : ℝ) : ℂ) * z ∈ unitDisk := by
      change ‖((q / R : ℝ) : ℂ) * z‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hq hR)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one hR).mpr hqR)) (show ‖z‖ < 1 from hz)
    apply (hg _ hz').congr_fun
    intro n
    simp only [Complex.ofReal_pow, mul_pow, mul_assoc]
  let b : ℕ → ℂ := fun n => a n * (((r / R)^n - (s / R)^n : ℝ) : ℂ)
  have hd : DiskSeries (f r - f s) b := by
    intro z hz
    apply ((hscale r hr.1 (le_max_left _ _) z hz).sub
      (hscale s hs.1 (le_max_right _ _) z hz)).congr_fun
    intro n
    simp only [b, Complex.ofReal_sub, mul_sub, sub_mul]
  have hpoint (q t : ℝ) :
      f q ((R : ℂ) * hardyCirclePoint t) = g ((q : ℂ) * hardyCirclePoint t) := by
    dsimp only [f]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ q hR.ne']
  have he (n : ℕ) : ‖b n‖^2 * R^(2*n) = ‖a n‖^2 * (r^n - s^n)^2 := by
    dsimp only [b]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Nat.mul_comm 2 n,
      pow_mul, mul_assoc, ← mul_pow, sub_mul, ← mul_pow (r / R) R, ← mul_pow (s / R) R,
      div_mul_cancel₀ r hR.ne', div_mul_cancel₀ s hR.ne']
  have h := radialMean_two_eq_coeffSqSum hd hR hR1
  unfold radialMean at h
  unfold hardyCirclePoint at hpoint
  simp only [Pi.sub_apply, hpoint, he] at h
  exact h

/-- Square-summable analytic coefficients give a strong angular `L²` limit
along interior radii tending to one. -/
theorem diskSeries_radial_L2_limit {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : DiskSeries g a) (hfin : coeffSqSum a < ⊤)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n ∧ s n < 1) (hlim : Tendsto s atTop (𝓝 1)) :
    ∃ G : ℝ → ℂ, MemLp G 2 hardyAngleMeasure ∧
      Tendsto
        (fun n => eLpNorm (fun t => g ((s n : ℂ) * hardyCirclePoint t) - G t)
          2 hardyAngleMeasure) atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℂ := fun n t => g ((s n : ℂ) * hardyCirclePoint t)
  have hf (n : ℕ) : MemLp (f n) 2 hardyAngleMeasure := by
    have : IsFiniteMeasure hardyAngleMeasure :=
      isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top (μ := volume)
        (a := (0 : ℝ)) (b := 2 * Real.pi)).ne
    have hc : Continuous (f n) := by
      apply (diskSeries_analytic hg).continuousOn.comp_continuous
        (f := fun t => (s n : ℂ) * hardyCirclePoint t)
      · unfold hardyCirclePoint
        fun_prop
      · intro t
        change ‖(s n : ℂ) * hardyCirclePoint t‖ < 1
        simpa [hardyCirclePoint, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs n).1,
          Complex.norm_exp_ofReal_mul_I] using (hs n).2
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ))
      (b := 2 * Real.pi)).exists_bound_of_continuousOn hc.continuousOn
    apply MemLp.of_bound hc.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * Real.pi))] with t ht
    exact hC t (Set.Ioc_subset_Icc_self ht)
  let u : ℕ → Lp ℂ 2 hardyAngleMeasure := fun n => (hf n).toLp (f n)
  let B : ℕ × ℕ → ℕ → ℝ := fun p k => ‖a k‖^2 * (s p.1 ^ k - s p.2 ^ k)^2
  have hsum : Summable (fun k => ‖a k‖^2) := by
    unfold coeffSqSum at hfin
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin.ne
  have hbound (p : ℕ × ℕ) (k : ℕ) : ‖B p k‖ ≤ ‖a k‖^2 := by
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [sq_le_one_iff_abs_le_one, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (pow_nonneg (hs p.2).1.le k)).trans
      (pow_le_one₀ (hs p.1).1.le (hs p.1).2.le),
      (sub_le_self _ (pow_nonneg (hs p.1).1.le k)).trans
        (pow_le_one₀ (hs p.2).1.le (hs p.2).2.le)⟩
  have hlimB : Tendsto (fun p => ∑' k, B p k) atTop (𝓝 0) := by
    have hpt (k : ℕ) : Tendsto (fun p : ℕ × ℕ => B p k) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have h := ((hlim.comp tendsto_fst).pow k).sub ((hlim.comp tendsto_snd).pow k)
      simpa [B, Function.comp_def] using (h.pow 2).const_mul (‖a k‖^2)
    simpa using tendsto_tsum_of_dominated_convergence (f := B) (g := fun _ => 0)
      hsum hpt (Eventually.of_forall hbound)
  have hdist (p : ℕ × ℕ) : dist (u p.1) (u p.2) ^ 2 = (2 * Real.pi) * ∑' k, B p k := by
    have hnonneg (k : ℕ) : 0 ≤ B p k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsumB : Summable (B p) := hsum.of_nonneg_of_le hnonneg
      (fun k => (le_abs_self _).trans (hbound p k))
    have hp := hardy_radial_difference hg (hs p.1) (hs p.2)
    change ENNReal.ofReal (1 / (2 * Real.pi)) *
      (∫⁻ t, ENNReal.ofReal (‖(f p.1 - f p.2) t‖^2) ∂hardyAngleMeasure) =
        ∑' k, ENNReal.ofReal (B p k) at hp
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumB] at hp
    have hp' := congrArg ENNReal.toReal hp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (tsum_nonneg hnonneg)] at hp'
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hp'
    dsimp only [u]
    rw [dist_edist, Lp.edist_toLp_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        ((hf p.1).sub (hf p.2)).aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show 1 / (2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    simp only [ENNReal.rpow_two]
    rw [← hp']
    field_simp [Real.pi_ne_zero]
  have hc : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h : Tendsto (fun p : ℕ × ℕ => dist (u p.1) (u p.2) ^ 2) atTop (𝓝 0) := by
      simp only [hdist]
      simpa using hlimB.const_mul (2 * Real.pi)
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using h.sqrt
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨G, Lp.memLp G, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf G (Lp.memLp G)).mp
  rw [Lp.toLp_coeFn]
  exact hG

/-- The variation bound and the square-root radial limit prove finiteness
of the original radial Hardy norm. -/
theorem exterior_hardy_of_boundary_variation {E : Set ℂ} (F : ExteriorMap E)
    {Φ D g : ℂ → ℂ}
    (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : Set.EqOn Φ F.φ exteriorDisk)
    (hBV : eVariationOn (hardyExteriorCircle Φ 1) (Set.Icc 0 (2 * Real.pi)) < ⊤)
    (hD : AnalyticOnNhd ℂ D unitDisk) (hg : AnalyticOnNhd ℂ g unitDisk)
    (hsq : Set.EqOn (fun z => g z ^ 2) D unitDisk)
    (hderiv : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹) :
    MemHardyH1 D := by
  let s : ℕ → ℝ := fun n => (exteriorLevelRadius n)⁻¹
  have hs (n : ℕ) : 0 < s n ∧ s n < 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans (exteriorLevelRadius_one_lt n)),
      inv_lt_one_of_one_lt₀ (exteriorLevelRadius_one_lt n)⟩
  have hr := exteriorLevelRadius_decreases.2
  have hlim : Tendsto s atTop (𝓝 1) := by
    simpa only [inv_one] using hr.inv₀ one_ne_zero
  let L := (eVariationOn (hardyExteriorCircle Φ 1) (Set.Icc 0 (2 * Real.pi))).toReal
  let K := 2 * Real.pi * F.c
  have hK : 0 < K := mul_pos Real.two_pi_pos F.positive
  let b : ℕ → ℝ := fun n =>
    (L + K * (exteriorLevelRadius n - s n)) / (K * exteriorLevelRadius n)
  have hb (n : ℕ) : radialMean 1 D (s n) ≤ ENNReal.ofReal (b n) := by
    have hnr := exteriorLevelRadius_one_lt n
    obtain ⟨he, hfin⟩ := exterior_circle_speed_eq_radialMean F hD hderiv hnr
    have hle := exterior_circle_speed_le_boundary_variation F hΦ heq hBV hnr
    rw [he] at hle
    have hbn : (radialMean 1 D (s n)).toReal ≤ b n :=
      (le_div_iff₀' (mul_pos hK (zero_lt_one.trans hnr))).mpr hle
    exact (ENNReal.ofReal_toReal hfin.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hbn)
  have ht : Tendsto b atTop (𝓝 (L / K)) := by
    have hnum := ((hr.sub hlim).const_mul K).const_add L
    have hden := hr.const_mul K
    simp only [sub_self, mul_zero, add_zero] at hnum
    simp only [mul_one] at hden
    exact hnum.div hden hK.ne'
  have hrad := disk_square_radialMean_tendsto hg hsq hs hlim
  exact ⟨hD, lt_of_le_of_lt (le_of_tendsto_of_tendsto hrad (ENNReal.tendsto_ofReal ht)
    (Eventually.of_forall hb)) ENNReal.ofReal_lt_top⟩

open scoped ComplexConjugate in
/-- Reflection of the disk series conjugates its coefficients. Its strong
radial limit therefore also gives the trace with the angular sign reversed. -/
private theorem hardy_reflected_L2 {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : DiskSeries g a) (hfin : coeffSqSum a < ⊤)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n ∧ s n < 1) (hlim : Tendsto s atTop (𝓝 1)) :
    ∃ (u : ℕ → Lp ℂ 2 hardyAngleMeasure) (U : Lp ℂ 2 hardyAngleMeasure),
      Tendsto u atTop (𝓝 U) ∧ ∀ n, (u n : ℝ → ℂ) =ᵐ[hardyAngleMeasure]
        fun t => g ((s n : ℂ) * (hardyCirclePoint t)⁻¹) := by
  let h : ℂ → ℂ := fun z => conj (g (conj z))
  have hseries : DiskSeries h (fun k => conj (a k)) := by
    intro z hz
    have hz' : conj z ∈ unitDisk := by
      change ‖conj z‖ < 1
      rw [Complex.norm_conj]
      exact hz
    apply ((hg _ hz').map (starRingEnd ℂ) Complex.continuous_conj).congr_fun
    intro k
    simp only [Function.comp_apply, map_mul, map_pow, Complex.conj_conj]
  have hfinite : coeffSqSum (fun k => conj (a k)) < ⊤ := by
    simpa only [coeffSqSum, Complex.norm_conj] using hfin
  obtain ⟨G, hG, ht⟩ := diskSeries_radial_L2_limit hseries hfinite hs hlim
  let f : ℕ → ℝ → ℂ := fun n t => h ((s n : ℂ) * hardyCirclePoint t)
  have hf (n : ℕ) : MemLp (f n) 2 hardyAngleMeasure := by
    have hc : Continuous (f n) := by
      apply (diskSeries_analytic hseries).continuousOn.comp_continuous
        (f := fun t => (s n : ℂ) * hardyCirclePoint t)
      · unfold hardyCirclePoint
        fun_prop
      · intro t
        change ‖(s n : ℂ) * hardyCirclePoint t‖ < 1
        simpa [hardyCirclePoint, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs n).1,
          Complex.norm_exp_ofReal_mul_I] using (hs n).2
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((hc.norm.pow 2).intervalIntegrable _ _)
  let J := Complex.conjCLE.toContinuousLinearMap
  let C := J.compLpL 2 hardyAngleMeasure
  refine ⟨fun n => C ((hf n).toLp (f n)), C (hG.toLp G), ?_, ?_⟩
  · exact (C.continuous.tendsto _).comp
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf G hG).mpr ht)
  · intro n
    filter_upwards [J.coeFn_compLp ((hf n).toLp (f n)), (hf n).coeFn_toLp] with t hJ ht'
    refine hJ.trans ?_
    rw [ht']
    change conj (h ((s n : ℂ) * hardyCirclePoint t)) = _
    simp [h, hardyCirclePoint, ← Complex.exp_conj, Complex.exp_neg]

/-- Continuous Hölder multiplication sends strong L² convergence to
strong L¹ convergence of the squares with a bounded angular factor. -/
private theorem hardy_square_L1 {u : ℕ → Lp ℂ 2 hardyAngleMeasure}
    {U : Lp ℂ 2 hardyAngleMeasure} (hu : Tendsto u atTop (𝓝 U))
    {A : ℝ → ℂ} (hA : MemLp A ⊤ hardyAngleMeasure) :
    ∃ (v : ℕ → Lp ℂ 1 hardyAngleMeasure) (V : Lp ℂ 1 hardyAngleMeasure),
      Tendsto v atTop (𝓝 V) ∧ ∀ n, (v n : ℝ → ℂ) =ᵐ[hardyAngleMeasure]
        fun t => (exteriorLevelRadius n : ℂ) * A t * (u n t)^2 := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let S := B.holderL hardyAngleMeasure 2 2 1
  let M := B.holderL hardyAngleMeasure ⊤ 1 1 (hA.toLp A)
  have ht : Tendsto (fun n => M (S (u n) (u n))) atTop (𝓝 (M (S U U))) := by
    have hc : Continuous (fun z => M (S z z)) :=
      M.continuous.comp (S.continuous.clm_apply continuous_id)
    exact (hc.tendsto U).comp hu
  refine ⟨fun n => (exteriorLevelRadius n : ℂ) • M (S (u n) (u n)), M (S U U), ?_, ?_⟩
  · have hr : Tendsto (fun n => (exteriorLevelRadius n : ℂ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 1).comp exteriorLevelRadius_decreases.2
    simpa only [one_smul] using hr.smul ht
  · intro n
    have hS : (S (u n) (u n) : ℝ → ℂ) =ᵐ[hardyAngleMeasure] fun t => u n t * u n t :=
      B.coeFn_holder (r := 1) (u n) (u n)
    have hM : (M (S (u n) (u n)) : ℝ → ℂ) =ᵐ[hardyAngleMeasure]
        fun t => (hA.toLp A) t * S (u n) (u n) t :=
      B.coeFn_holder (r := 1) (hA.toLp A) (S (u n) (u n))
    filter_upwards [Lp.coeFn_smul (exteriorLevelRadius n : ℂ) (M (S (u n) (u n))),
      hM, hA.coeFn_toLp, hS] with t hr hm ha hs
    rw [hr]
    simp only [Pi.smul_apply, smul_eq_mul, hm, ha, hs, pow_two, mul_assoc]

/-- Squaring the radial `L²` limit gives the strong `L¹` limit of the
exterior angular velocities, with its integrated magnitude fixed by the Hardy norm. -/
theorem exterior_tangent_L1_limit {E : Set ℂ} (F : ExteriorMap E)
    {D g : ℂ → ℂ} (hH : MemHardyH1 D) (hg : AnalyticOnNhd ℂ g unitDisk)
    (hsq : Set.EqOn (fun z => g z ^ 2) D unitDisk)
    (hderiv : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹) :
    ∃ v : ℝ → ℂ, Integrable v hardyAngleMeasure ∧
      Tendsto (fun n => ∫ t, ‖deriv (hardyExteriorCircle F.φ (exteriorLevelRadius n)) t - v t‖
        ∂hardyAngleMeasure) atTop (𝓝 0) ∧
      (∫ t, ‖v t‖ ∂hardyAngleMeasure) = 2 * Real.pi * F.c * (hardyH1 D).toReal := by
  let s : ℕ → ℝ := fun n => (exteriorLevelRadius n)⁻¹
  have hs (n : ℕ) : 0 < s n ∧ s n < 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans (exteriorLevelRadius_one_lt n)),
      inv_lt_one_of_one_lt₀ (exteriorLevelRadius_one_lt n)⟩
  have hlim : Tendsto s atTop (𝓝 1) := by
    simpa only [inv_one] using exteriorLevelRadius_decreases.2.inv₀ one_ne_zero
  have ha := (diskTaylorCoeff_spec hg).1
  have hfin : coeffSqSum (diskTaylorCoeff g) < ⊤ := by
    rw [← hardyH2Sq_eq_coeffSqSum ha, hardyH2Sq_eq_hardyH1_of_diskSquare hsq]
    exact hH.2
  obtain ⟨u, U, hu, he⟩ := hardy_reflected_L2 ha hfin hs hlim
  let A : ℝ → ℂ := fun t => (F.c : ℂ) * hardyCirclePoint t * Complex.I
  have hA : MemLp A ⊤ hardyAngleMeasure := by
    have hc : Continuous A := by
      unfold A hardyCirclePoint
      fun_prop
    apply memLp_top_of_bound hc.aestronglyMeasurable F.c
    apply Eventually.of_forall
    intro t
    simp [A, hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos F.positive]
  obtain ⟨v, V, hv, he'⟩ := hardy_square_L1 hu hA
  have hd (n : ℕ) : deriv (hardyExteriorCircle F.φ (exteriorLevelRadius n)) =ᵐ[hardyAngleMeasure]
      (v n : ℝ → ℂ) := by
    filter_upwards [he n, he' n] with t ht ht'
    have hr := exteriorLevelRadius_one_lt n
    have hz : (exteriorLevelRadius n : ℂ) * hardyCirclePoint t ∈ exteriorDisk := by
      change 1 < ‖(exteriorLevelRadius n : ℂ) * hardyCirclePoint t‖
      simpa [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] using hr
    have hi : ((exteriorLevelRadius n : ℂ) * hardyCirclePoint t)⁻¹ ∈ unitDisk := by
      change ‖((exteriorLevelRadius n : ℂ) * hardyCirclePoint t)⁻¹‖ < 1
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hz
    rw [ht', ht, (hardyExteriorCircle_hasDerivAt F hr t).deriv, hderiv _ hz, ← hsq hi]
    dsimp only [s, A]
    rw [Complex.ofReal_inv, mul_inv]
    ring
  refine ⟨V, memLp_one_iff_integrable.mp (Lp.memLp V), ?_, ?_⟩
  · have ht : Tendsto (fun n => ‖v n - V‖) atTop (𝓝 0) := by
      simpa using (hv.sub (tendsto_const_nhds (x := V))).norm
    convert ht using 1
    funext n
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hd n, Lp.coeFn_sub (v n) V] with t heq hsub
    rw [hsub, Pi.sub_apply, heq]
  · rw [← L1.norm_eq_integral_norm]
    have hrad := disk_square_radialMean_tendsto hg hsq hs hlim
    have hval := (ENNReal.tendsto_toReal hH.2.ne).comp hrad
    have hl := (exteriorLevelRadius_decreases.2.const_mul (2 * Real.pi * F.c)).mul hval
    apply tendsto_nhds_unique hv.norm
    simp only [mul_one] at hl
    convert hl using 1
    funext n
    rw [L1.norm_eq_integral_norm]
    refine Eq.trans ?_ (exterior_circle_speed_eq_radialMean F hH.1 hderiv
      (exteriorLevelRadius_one_lt n)).1
    apply integral_congr_ae
    filter_upwards [hd n] with t heq
    rw [heq]

/-- Angular velocities are continuous on every exterior circle. -/
theorem hardyExteriorCircle_continuous_deriv {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    Continuous (deriv (hardyExteriorCircle F.φ r)) := by
  let p : ℝ → ℂ := fun t => (r : ℂ) * hardyCirclePoint t
  have hp : Continuous p := by unfold p hardyCirclePoint; fun_prop
  have hm (t : ℝ) : p t ∈ exteriorDisk := by
    change 1 < ‖p t‖
    simpa [p, hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] using hr
  have hder : deriv (hardyExteriorCircle F.φ r) =
      fun t => p t * Complex.I * deriv F.φ (p t) := by
    funext t
    exact (hardyExteriorCircle_hasDerivAt F hr t).deriv
  rw [hder]
  exact (hp.mul continuous_const).mul (F.analytic.deriv.continuousOn.comp_continuous hp hm)

/-- The primitive of an integrable complex velocity is controlled by the
real primitive of its speed, both for absolute continuity and for variation. -/
private theorem hardy_primitive_variation {γ v : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hγ : ∀ x ∈ Set.uIcc a b, γ x - γ a = ∫ t in a..x, v t) :
    AbsolutelyContinuousOnInterval γ a b ∧
    eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖v t‖) := by
  let L := fun x => ∫ t in a..x, ‖v t‖
  have hi (x) (hx : x ∈ Set.uIcc a b) :=
    hv.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx)
  have hL (x) (hx : x ∈ Set.uIcc a b) (y) (hy : y ∈ Set.uIcc a b) :
      dist (γ x) (γ y) ≤ dist (L x) (L y) := by
    unfold L
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (γ a), hγ _ hx, hγ _ hy,
      intervalIntegral.integral_interval_sub_left (hi x hx) (hi y hy), Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hi x hx).norm (hi y hy).norm,
      intervalIntegral.abs_intervalIntegral_eq]
    exact le_trans intervalIntegral.norm_integral_le_integral_norm_uIoc (le_abs_self _)
  constructor
  · have hc := hv.norm.absolutelyContinuousOnInterval_intervalIntegral
      (Set.left_mem_uIcc (a := a) (b := b))
    rw [absolutelyContinuousOnInterval_iff] at hc ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hc ε hε
    refine ⟨δ, hδ, fun E he he' => lt_of_le_of_lt ?_ (h E he he')⟩
    exact Finset.sum_le_sum fun i hi => hL _ (he.1 i hi).1 _ (he.1 i hi).2
  · have hm : MonotoneOn L (Set.uIcc a b) := by
      intro x hx y hy hxy
      apply sub_nonneg.mp
      unfold L
      rw [intervalIntegral.integral_interval_sub_left (hi y hy).norm (hi x hx).norm]
      exact intervalIntegral.integral_nonneg hxy fun _ _ => norm_nonneg _
    rw [Set.uIcc_of_le hab] at hm hL
    have he := hm.eVariationOn_eq (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    simp only [Set.inter_self, show L a = 0 from intervalIntegral.integral_same, sub_zero] at he
    refine le_trans ?_ he.le
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    refine le_trans ?_ (eVariationOn.sum_le (n := n) (f := L) hu hus)
    apply Finset.sum_le_sum
    intro i _
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hL _ (hus _) _ (hus _))

/-- The uniform limit of exterior positions is the primitive of the `L¹`
velocity limit. Its variation is the integral of its speed. -/
theorem exterior_boundary_velocity {E : Set ℂ} (F : ExteriorMap E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : Set.EqOn Φ F.φ exteriorDisk) {v : ℝ → ℂ}
    (hv : Integrable v hardyAngleMeasure)
    (hlim : Tendsto (fun n =>
      ∫ t, ‖deriv (hardyExteriorCircle F.φ (exteriorLevelRadius n)) t - v t‖
        ∂hardyAngleMeasure) atTop (𝓝 0)) :
    AbsolutelyContinuousOnInterval (hardyExteriorCircle Φ 1) 0 (2 * Real.pi) ∧
      (∀ᵐ t ∂hardyAngleMeasure, HasDerivAt (hardyExteriorCircle Φ 1) (v t) t) ∧
      eVariationOn (hardyExteriorCircle Φ 1) (Set.Icc 0 (2 * Real.pi)) =
        ENNReal.ofReal (∫ t, ‖v t‖ ∂hardyAngleMeasure) := by
  let γ := hardyExteriorCircle Φ 1
  let p : ℕ → ℝ → ℂ := fun n => hardyExteriorCircle F.φ (exteriorLevelRadius n)
  have hd (n : ℕ) : Continuous (deriv (p n)) :=
    hardyExteriorCircle_continuous_deriv F (exteriorLevelRadius_one_lt n)
  have hvi : IntervalIntegrable v volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hv
  have hpos (t : ℝ) : Tendsto (fun n => p n t) atTop (𝓝 (γ t)) := by
    let z : ℝ → ℂ := fun r => (r : ℂ) * hardyCirclePoint t
    have hz (n : ℕ) : z (exteriorLevelRadius n) ∈ exteriorDisk := by
      have hr := exteriorLevelRadius_one_lt n
      change 1 < ‖z (exteriorLevelRadius n)‖
      simpa [z, hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] using hr
    have h0 : 1 ≤ ‖z 1‖ := by
      simp [z, hardyCirclePoint, Complex.norm_exp_ofReal_mul_I]
    have ht : Tendsto (fun n => z (exteriorLevelRadius n)) atTop (𝓝 (z 1)) :=
      ((Complex.continuous_ofReal.tendsto 1).comp exteriorLevelRadius_decreases.2).mul_const _
    have ht' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (s := {w : ℂ | 1 ≤ ‖w‖}) ht (Eventually.of_forall
        (fun n => (show 1 < ‖z (exteriorLevelRadius n)‖ from hz n).le))
    exact ((hΦ (z 1) h0).tendsto.comp ht').congr' (Eventually.of_forall (fun n => heq (hz n)))
  have hγ : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), γ x - γ 0 = ∫ t in (0 : ℝ)..x, v t := by
    intro x hx
    have hix := hvi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx)
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx
    apply tendsto_nhds_unique ((hpos x).sub (hpos 0))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    have hdiff (y : ℝ) : DifferentiableAt ℝ (p n) y :=
      (hardyExteriorCircle_hasDerivAt F (exteriorLevelRadius_one_lt n) y).differentiableAt
    rw [← intervalIntegral.integral_deriv_eq_sub (fun y _ => hdiff y)
      ((hd n).intervalIntegrable _ _),
      ← intervalIntegral.integral_sub ((hd n).intervalIntegrable _ _) hix]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    have hle := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall (fun _ => norm_nonneg _))
      (((hd n).intervalIntegrable _ _).sub hvi).norm
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at hle
    exact hle
  obtain ⟨hac, hup⟩ := hardy_primitive_variation Real.two_pi_pos.le hvi hγ
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at hup
  have hBV : eVariationOn γ (Set.Icc 0 (2 * Real.pi)) < ⊤ :=
    lt_of_le_of_lt hup ENNReal.ofReal_lt_top
  refine ⟨hac, ?_, le_antisymm hup ?_⟩
  · unfold hardyAngleMeasure
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hvi.ae_hasDerivAt_integral] with t ht hmem
    have ht' : t ∈ Set.uIcc 0 (2 * Real.pi) := by
      rw [Set.uIcc_of_le Real.two_pi_pos.le]
      exact Set.Ioo_subset_Icc_self hmem
    apply ((ht ht' 0 Set.left_mem_uIcc).const_add (γ 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with x hx
    exact sub_eq_iff_eq_add'.mp (hγ x (by rwa [Set.uIcc_of_le Real.two_pi_pos.le]))
  · have hspeed : Tendsto (fun n => ∫ t, ‖deriv (p n) t‖ ∂hardyAngleMeasure)
        atTop (𝓝 (∫ t, ‖v t‖ ∂hardyAngleMeasure)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      have hi : Integrable (deriv (p n)) hardyAngleMeasure :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          ((hd n).intervalIntegrable _ _)
      rw [← integral_sub hi.norm hv.norm]
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono (hi.norm.sub hv.norm).norm (hi.sub hv).norm
      intro t
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _
    apply (ENNReal.ofReal_le_iff_le_toReal hBV.ne).mpr
    have hr := exteriorLevelRadius_decreases.2
    have ht := ((hr.sub (hr.inv₀ one_ne_zero)).const_mul (2 * Real.pi * F.c)).const_add
      (eVariationOn γ (Set.Icc 0 (2 * Real.pi))).toReal
    simp only [inv_one, sub_self, mul_zero, add_zero] at ht
    apply le_of_tendsto_of_tendsto hspeed ht
    exact Eventually.of_forall (fun n => exterior_circle_speed_le_boundary_variation F hΦ heq
      hBV (exteriorLevelRadius_one_lt n))

end RigidityBubbles

#print axioms RigidityBubbles.exterior_boundary_variation_finite
#print axioms RigidityBubbles.exterior_circle_speed_eq_radialMean
#print axioms RigidityBubbles.disk_square_radialMean_tendsto
#print axioms RigidityBubbles.diskSeries_radial_L2_limit
#print axioms RigidityBubbles.exterior_hardy_of_boundary_variation
#print axioms RigidityBubbles.exterior_tangent_L1_limit
#print axioms RigidityBubbles.exterior_boundary_velocity
