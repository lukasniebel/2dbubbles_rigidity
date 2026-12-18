module

public import RigidityBubbles.Conformal.ExteriorLevelSets
public import RigidityBubbles.Analytic.CoefficientNorms
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Annular Jacobian, Parseval, and real limit steps for the area formula. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology Interval

namespace RigidityBubbles

/-- The coefficient of order `n+1` in the area correction. -/
def exteriorWeightedCoeff {E : Set ℂ} (F : ExteriorMap E) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2

/-- At an exterior radius the coefficient has the corresponding radial factor. -/
def exteriorDampedCoeff {E : Set ℂ} (F : ExteriorMap E) (r : ℝ) (n : ℕ) : ℝ :=
  exteriorWeightedCoeff F n / r ^ (2 * (n + 1))

/-- Taylor coefficients of the exterior derivative in the reciprocal variable. -/
def exteriorDerivativeCoeff {E : Set ℂ} (F : ExteriorMap E) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n + 2 => -((n + 1 : ℕ) : ℂ) * F.β (n + 1)

/-- The exterior derivative in terms of any analytic Laurent regular part. -/
theorem exteriorDerivative_from_regular_part {E : Set ℂ} (F : ExteriorMap E)
    (R : ℂ → ℂ) (hR : AnalyticOnNhd ℂ R unitDisk)
    (hregular : ∀ z ∈ exteriorDisk, R z⁻¹ = F.φ z / (F.c : ℂ) - z)
    {z : ℂ} (hz : z ∈ exteriorDisk) :
    deriv F.φ z = (F.c : ℂ) * (1 - (z⁻¹) ^ 2 * deriv R z⁻¹) := by
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hz1))
  have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
  have hinv : z⁻¹ ∈ unitDisk := by
    change ‖z⁻¹‖ < 1
    rw [norm_inv]
    exact (inv_lt_one₀ (norm_pos_iff.mpr hz0)).2 hz1
  have hlocal : F.φ =ᶠ[𝓝 z] (fun w => (F.c : ℂ) * (w + R w⁻¹)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    have h := hregular w hw
    have hd : F.φ w / (F.c : ℂ) = w + R w⁻¹ := by
      linear_combination -h
    simpa [mul_comm] using (div_eq_iff hc).mp hd
  have hd := ((hasDerivAt_id z).add
    (((hR z⁻¹ hinv).differentiableAt.hasDerivAt).comp z (hasDerivAt_inv hz0))).const_mul (F.c : ℂ)
  have hφ := hd.congr_of_eventuallyEq hlocal
  rw [hφ.deriv]
  field_simp [hz0]
  ring

#print axioms exteriorDerivative_from_regular_part

/-- Termwise differentiation of a convergent scalar disk series. -/
theorem diskSeries_deriv {f : ℂ → ℂ} {a : ℕ → ℂ} (h : DiskSeries f a) :
    DiskSeries (deriv f) (fun n => ((n + 1 : ℕ) : ℂ) * a (n + 1)) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  let U : Set ℂ := Metric.ball 0 r
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by simpa [U, Metric.mem_ball, dist_zero_right] using hzr
  have hbound : ∀ n : ℕ, ∀ w ∈ U, ‖a n * w ^ n‖ ≤ ‖a n‖ * r ^ n := by
    intro n w hw
    have hw' : ‖w‖ ≤ r := le_of_lt (by simpa [U, Metric.mem_ball, dist_zero_right] using hw)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw' n) (norm_nonneg _)
  have hs := Complex.hasSum_deriv_of_summable_norm
    (summable_of_diskSeries_radius h hr hr1)
    (F := fun n w => a n * w ^ n) (U := U)
    (fun n => ((differentiable_const (a n)).mul (differentiable_id.pow n)).differentiableOn)
    hU hbound hzU
  have heq : (fun w : ℂ => ∑' n : ℕ, a n * w ^ n) =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    have hw' : w ∈ unitDisk := by
      have : ‖w‖ < r := by simpa [U, Metric.mem_ball, dist_zero_right] using hw
      exact lt_trans this hr1
    exact (h w hw').tsum_eq
  rw [heq.deriv_eq] at hs
  have ht := (hasSum_nat_add_iff' 1).2 hs
  convert ht using 1
  · funext n
    simp [Nat.cast_add, mul_assoc, mul_comm, mul_left_comm]
  · simp

theorem exteriorDerivative_diskSeries {E : Set ℂ} (F : ExteriorMap E) :
    ∃ D : ℂ → ℂ, DiskSeries D (exteriorDerivativeCoeff F) ∧
      ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹ := by
  obtain ⟨R, hR, hseries, hregular⟩ := F.exists_analytic_laurent_regular_part
  let D : ℂ → ℂ := fun w => 1 - w ^ 2 * deriv R w
  refine ⟨D, ?_, ?_⟩
  · intro w hw
    have hs := (diskSeries_deriv hseries w hw).mul_left (-(w ^ 2))
    apply (hasSum_nat_add_iff' 2).1
    convert hs using 1
    · funext n
      simp [exteriorDerivativeCoeff, pow_add]
      ring
    · simp [D, exteriorDerivativeCoeff, Finset.sum_range_succ]
  · intro z hz
    simpa [D] using exteriorDerivative_from_regular_part F R hR hregular hz

#print axioms exteriorDerivative_diskSeries

/-- On a smaller disk the squared coefficient terms form a summable real series. -/
theorem diskSeries_squared_summable {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun n => ‖a n‖ ^ 2 * s ^ (2 * n)) := by
  let q : ℕ → ℝ := fun n => ‖a n‖ * s ^ n
  have hq : Summable q := summable_of_diskSeries_radius h hs hs1
  have hq0 : ∀ n, 0 ≤ q n := fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs n)
  have hbound : ∀ n, q n ≤ ∑' k, q k := fun n => hq.le_tsum n (fun k _ => hq0 k)
  have hsum : Summable (fun n => (∑' k, q k) * q n) := hq.mul_left _
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hsum
  intro n
  have hh := mul_le_mul_of_nonneg_right (hbound n) (hq0 n)
  have heq : ‖a n‖ ^ 2 * s ^ (2 * n) = q n * q n := by
    dsimp [q]
    rw [Nat.mul_comm 2 n, pow_mul]
    ring
  rw [heq]
  exact hh

/-- The radial mean equals the real circle average for a disk series on an interior circle. -/
theorem diskSeries_radialMean_eq_circleAverage {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    radialMean 2 f s = ENNReal.ofReal (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 s) := by
  let p : ℝ → ℂ := fun t => (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let u : ℝ → ℝ := fun t => ‖f (p t)‖ ^ 2
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hmem : Set.MapsTo p (Set.Icc 0 (2 * Real.pi)) unitDisk := by
    intro t ht
    change ‖p t‖ < 1
    simpa [p, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using hs1
  have hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi)) := by
    dsimp [u]
    exact (((diskSeries_analytic h).continuousOn.comp hp.continuousOn hmem).norm).pow 2
  have hui : IntegrableOn u (Set.Ioc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hu.intervalIntegrable_of_Icc Real.two_pi_pos.le)
  have hu0 : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))] u :=
    Filter.Eventually.of_forall (fun t => sq_nonneg _)
  have hnorm : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  rw [radialMean, ← ofReal_integral_eq_lintegral_ofReal hui hu0,
    ← ENNReal.ofReal_mul hnorm]
  congr 1
  simp [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    circleMap, u, p, one_div, smul_eq_mul]

/-- Real Parseval for the derivative coefficients at reciprocal radius. -/
theorem exteriorDerivative_real_parseval {E : Set ℂ} (F : ExteriorMap E)
    (D : ℂ → ℂ) (hD : DiskSeries D (exteriorDerivativeCoeff F))
    {r : ℝ} (hr : 1 < r) :
    Real.circleAverage (fun z : ℂ => ‖D z‖ ^ 2) 0 (1 / r) =
      1 + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 /
        r ^ (2 * (n + 2)) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hs : 0 < 1 / r := by positivity
  have hs1 : 1 / r < 1 := by simpa using (one_div_lt_one_div_of_lt zero_lt_one hr)
  let q : ℕ → ℝ := fun n => ‖exteriorDerivativeCoeff F n‖ ^ 2 * (1 / r) ^ (2 * n)
  have hq0 : ∀ n, 0 ≤ q n := fun n => by dsimp [q]; positivity
  have hq : Summable q := diskSeries_squared_summable hD hs.le hs1
  have hp := radialMean_two_eq_coeffSqSum hD hs hs1
  rw [diskSeries_radialMean_eq_circleAverage hD hs hs1,
    ← ENNReal.ofReal_tsum_of_nonneg hq0 hq] at hp
  have havg : 0 ≤ Real.circleAverage (fun z : ℂ => ‖D z‖ ^ 2) 0 (1 / r) :=
    Real.circleAverage_nonneg_of_nonneg (fun z hz => sq_nonneg _)
  have hreal := congrArg ENNReal.toReal hp
  simp only [ENNReal.toReal_ofReal havg, ENNReal.toReal_ofReal (tsum_nonneg hq0)] at hreal
  have hsplit := hq.sum_add_tsum_nat_add 2
  have htail : (∑' n : ℕ, q (n + 2)) = ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 / r ^ (2 * (n + 2)) := by
    apply tsum_congr
    intro n
    simp only [q, exteriorDerivativeCoeff, norm_mul, norm_neg, Complex.norm_natCast]
    simp [div_eq_mul_inv, mul_pow, mul_comm]
  rw [htail] at hsplit
  simpa [q, exteriorDerivativeCoeff, Finset.sum_range_succ] using hreal.trans hsplit.symm

/-- Inversion sends the average on a circle to the average on its reciprocal circle. -/
theorem circleAverage_inv_reciprocal (g : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage (fun z => g z⁻¹) 0 r =
      Real.circleAverage g 0 (1 / r) := by
  calc
    Real.circleAverage (fun z => g z⁻¹) 0 r =
        Real.circleAverage (fun z : ℂ => g (((r : ℂ) * z)⁻¹)) 0 1 := by
          simpa using (Real.circleAverage_eq_circleAverage_zero_one
            (f := fun z : ℂ => g z⁻¹) (c := 0) (R := r))
    _ = Real.circleAverage (fun z : ℂ => g ((1 / r : ℝ) * z)) 0 1 := by
          simpa [mul_inv_rev, div_eq_mul_inv, mul_comm] using
            (Real.circleAverage_zero_one_congr_inv (f := fun z : ℂ => g ((1 / r : ℝ) * z)))
    _ = Real.circleAverage g 0 (1 / r) := by
          simpa using (Real.circleAverage_eq_circleAverage_zero_one
            (f := g) (c := 0) (R := 1 / r)).symm

/-- Reciprocal circles have the same normalized average after scaling by the capacity. -/
theorem exteriorDerivative_circleAverage_reciprocal {E : Set ℂ} (F : ExteriorMap E)
    (D : ℂ → ℂ)
    (hD : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹)
    {r : ℝ} (hr : 1 < r) :
    Real.circleAverage (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 r =
      F.c ^ 2 * Real.circleAverage (fun z : ℂ => ‖D z‖ ^ 2) 0 (1 / r) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have havg : Real.circleAverage (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 r =
      Real.circleAverage (fun z : ℂ => F.c ^ 2 * ‖D z⁻¹‖ ^ 2) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = r := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr0] using hz
    have hzext : z ∈ exteriorDisk := by change 1 < ‖z‖; linarith
    dsimp only
    rw [hD z hzext, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos F.positive,
      mul_pow]
  calc
    _ = Real.circleAverage (fun z : ℂ => F.c ^ 2 * ‖D z⁻¹‖ ^ 2) 0 r := havg
    _ = F.c ^ 2 * Real.circleAverage (fun z : ℂ => ‖D z⁻¹‖ ^ 2) 0 r := by
      simpa only [smul_eq_mul] using
        (Real.circleAverage_fun_smul (a := F.c ^ 2)
          (f := fun z : ℂ => ‖D z⁻¹‖ ^ 2) (c := 0) (R := r))
    _ = _ := by
      congr 1
      exact circleAverage_inv_reciprocal (fun z => ‖D z‖ ^ 2) r

theorem exteriorDerivative_circleAverage {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    Real.circleAverage (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 r =
      F.c ^ 2 * (1 + ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 / r ^ (2 * (n + 2))) := by
  obtain ⟨D, hseries, hD⟩ := exteriorDerivative_diskSeries F
  rw [exteriorDerivative_circleAverage_reciprocal F D hD hr,
    exteriorDerivative_real_parseval F D hseries hr]

theorem exteriorDampedCoeff_summable {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) : Summable (exteriorDampedCoeff F r) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hs : 0 < 1 / r := by positivity
  have hs1 : 1 / r < 1 := by simpa using (one_div_lt_one_div_of_lt zero_lt_one hr)
  obtain ⟨D, hD, _⟩ := exteriorDerivative_diskSeries F
  have hq := diskSeries_squared_summable hD hs.le hs1
  have ht := ((summable_nat_add_iff 2).2 hq).mul_left (r ^ 2)
  apply Summable.of_nonneg_of_le (fun n => by
    simp [exteriorDampedCoeff, exteriorWeightedCoeff]; positivity) _ ht
  intro n
  have hk : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hk2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hden : 0 ≤ ‖F.β (n + 1)‖ ^ 2 / r ^ (2 * (n + 1)) := by positivity
  have hi := mul_le_mul_of_nonneg_right hk2 hden
  have heq : r ^ 2 * (‖exteriorDerivativeCoeff F (n + 2)‖ ^ 2 *
      (1 / r) ^ (2 * (n + 2))) =
      ((n + 1 : ℕ) : ℝ) ^ 2 * (‖F.β (n + 1)‖ ^ 2 / r ^ (2 * (n + 1))) := by
    have hexp : 2 * (n + 2) = 2 * (n + 1) + 2 := by omega
    simp only [exteriorDerivativeCoeff, norm_mul, norm_neg, Complex.norm_natCast,
      mul_pow, one_div, inv_pow, hexp, pow_add]
    field_simp [ne_of_gt hr0]
  rw [heq]
  simpa [exteriorDampedCoeff, exteriorWeightedCoeff, div_eq_mul_inv, mul_assoc] using hi

/-- Complex multiplication, viewed as a real-linear map, has determinant
`‖d‖²`. -/
theorem complex_mul_real_det (d : ℂ) :
    LinearMap.det (d • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = ‖d‖ ^ 2 := by
  have hmatrix : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (d • (1 : ℂ →L[ℝ] ℂ)).toLinearMap =
        !![d.re, -d.im; d.im, d.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
        Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmatrix, Matrix.det_fin_two_of,
    ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

/-- The real Jacobian of a complex derivative is its squared norm. -/
theorem complex_hasDerivAt_real_det {f : ℂ → ℂ} {z d : ℂ}
    (h : HasDerivAt f d z) :
    LinearMap.det ((fderiv ℝ f z).toLinearMap) = ‖d‖ ^ 2 := by
  rw [h.complexToReal_fderiv.fderiv]
  exact complex_mul_real_det d

#print axioms complex_mul_real_det
#print axioms complex_hasDerivAt_real_det

/-- The difference of two exterior levels is exactly the image of the
half-open annulus. No boundary-null assumption is needed for this identity. -/
theorem exteriorLevel_sdiff_eq_image_annulus {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    exteriorLevel F R \ exteriorLevel F r =
      F.φ '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R} := by
  ext w
  constructor
  · rintro ⟨hR, hr'⟩
    have hw : w ∈ F.φ '' {z : ℂ | r < ‖z‖} := by
      simpa [exteriorLevel] using hr'
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    apply le_of_not_gt
    intro hzR
    exact hR ⟨z, hzR, rfl⟩
  · rintro ⟨z, ⟨hzr, hzR⟩, rfl⟩
    constructor
    · intro h
      obtain ⟨w, hwR, heq⟩ := h
      have hw : w ∈ exteriorDisk := lt_trans hr (lt_trans hrR hwR)
      have hz : z ∈ exteriorDisk := lt_trans hr hzr
      have hwz : w = z := F.bijective.injOn hw hz heq
      subst w
      exact (not_lt_of_ge hzR) hwR
    · intro h
      apply h
      exact ⟨z, hzr, rfl⟩

#print axioms exteriorLevel_sdiff_eq_image_annulus

theorem exteriorAnnulus_jacobian {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    (volume (exteriorLevel F R)).toReal - (volume (exteriorLevel F r)).toReal =
      (∫⁻ z in {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R},
        ENNReal.ofReal (‖deriv F.φ z‖ ^ 2)).toReal := by
  let A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ ≤ R}
  have hA : MeasurableSet A := by
    exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hAext : A ⊆ exteriorDisk := by
    intro z hz
    exact lt_trans hr hz.1
  have hF : ∀ z ∈ A, HasFDerivWithinAt F.φ (fderiv ℝ F.φ z) A z := by
    intro z hz
    exact ((F.analytic z (hAext hz)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn F.φ A := F.bijective.injOn.mono hAext
  have hJ : volume (F.φ '' A) = ∫⁻ z in A, ENNReal.ofReal (‖deriv F.φ z‖ ^ 2) := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℂ)
      hA hF hinj (fun _ => 1)
    rw [setLIntegral_one] at h
    calc
      volume (F.φ '' A) = ∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ F.φ z).det| := by
        simpa only [mul_one] using h
      _ = ∫⁻ z in A, ENNReal.ofReal (‖deriv F.φ z‖ ^ 2) := by
        apply setLIntegral_congr_fun hA
        intro z hz
        dsimp only
        change ENNReal.ofReal |LinearMap.det (fderiv ℝ F.φ z).toLinearMap| =
          ENNReal.ofReal (‖deriv F.φ z‖ ^ 2)
        rw [complex_hasDerivAt_real_det ((F.analytic z (hAext hz)).differentiableAt.hasDerivAt)]
        rw [abs_of_nonneg (sq_nonneg _)]
  have hsub : exteriorLevel F r ⊆ exteriorLevel F R := by
    intro z hz hzR
    apply hz
    obtain ⟨w, hw, rfl⟩ := hzR
    exact ⟨w, lt_trans hrR hw, rfl⟩
  have hfinR : volume (exteriorLevel F R) ≠ ⊤ :=
    ne_of_lt ((exteriorLevel_isCompact hE F (lt_trans hr hrR)).measure_lt_top)
  have hfinr : volume (exteriorLevel F r) ≠ ⊤ :=
    ne_of_lt ((exteriorLevel_isCompact hE F hr).measure_lt_top)
  have hdiff : volume (exteriorLevel F R \ exteriorLevel F r) =
      volume (exteriorLevel F R) - volume (exteriorLevel F r) :=
    measure_sdiff hsub (exteriorLevel_isCompact hE F hr).isClosed.measurableSet.nullMeasurableSet hfinr
  have hreal := congrArg ENNReal.toReal hdiff
  rw [ENNReal.toReal_sub_of_le (measure_mono hsub) hfinR] at hreal
  rw [exteriorLevel_sdiff_eq_image_annulus F hr hrR, hJ] at hreal
  exact hreal.symm

#print axioms exteriorAnnulus_jacobian

/-- The derivative-square density is continuous throughout the exterior disk. -/
theorem exteriorDerivative_normSq_continuousOn {E : Set ℂ} (F : ExteriorMap E) :
    ContinuousOn (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) exteriorDisk := by
  exact F.analytic.deriv.continuousOn.norm.pow 2

/-- The derivative-square density is integrable on every closed exterior annulus. -/
theorem exteriorDerivative_normSq_integrableOn_annulus {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) :
    IntegrableOn (fun z : ℂ => ‖deriv F.φ z‖ ^ 2)
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R} := by
  let K : Set ℂ := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hclosed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hcompact : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed
    intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hsub : K ⊆ exteriorDisk := by
    intro z hz
    change 1 < ‖z‖
    exact lt_of_lt_of_le hr hz.1
  exact ((exteriorDerivative_normSq_continuousOn F).mono hsub).integrableOn_compact hcompact |>.mono_set
    (fun z hz => ⟨hz.1.le, hz.2⟩)

/-- The lower integral on an exterior annulus is the corresponding real integral. -/
theorem exteriorDerivative_normSq_lintegral_toReal {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) :
    (∫⁻ z in {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R},
      ENNReal.ofReal (‖deriv F.φ z‖ ^ 2)).toReal =
    ∫ z in {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R}, ‖deriv F.φ z‖ ^ 2 := by
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · exact Filter.Eventually.of_forall (fun z => sq_nonneg _)
  · exact (exteriorDerivative_normSq_integrableOn_annulus F hr).aestronglyMeasurable

/-- The radial circle-average integrand is continuous on a compact exterior interval. -/
theorem exteriorDerivative_circleAverage_continuousOn {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) :
    ContinuousOn (fun s : ℝ => s * Real.circleAverage
      (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 s) (Set.Icc r R) := by
  have hc : ContinuousOn (fun z : ℂ => ‖deriv F.φ z‖ ^ 2)
      {z : ℂ | ‖z - 0‖ ∈ Set.Icc r R} := by
    apply (exteriorDerivative_normSq_continuousOn F).mono
    intro z hz
    change 1 < ‖z‖
    exact lt_of_lt_of_le hr (by simpa using hz.1)
  have hmean := Real.ContinuousOn.circleAverage hc (c := (0 : ℂ)) (fun s hs => le_trans (by linarith) hs.1)
  exact continuousOn_id.mul hmean

#print axioms exteriorDerivative_normSq_lintegral_toReal
#print axioms exteriorDerivative_circleAverage_continuousOn

/-- Polar change of variables for a measurable planar set. -/
theorem setIntegral_eq_polar (A : Set ℂ) (hA : MeasurableSet A) (f : ℂ → ℝ) :
    (∫ z in A, f z) = ∫ p in Complex.polarCoord.target,
      p.1 * A.indicator f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator hA, ← Complex.integral_comp_polarCoord_symm]
  simp only [smul_eq_mul]
  rfl

/-- A full polar angle gives the normalized circle average. -/
theorem polar_angle_eq_circleAverage (f : ℂ → ℝ) (s : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (s, θ))) =
      2 * Real.pi * Real.circleAverage f 0 s := by
  let g : ℝ → ℝ := fun θ => f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp [g]
    have h := Complex.exp_mul_I_periodic (θ : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add] at h ⊢
    rw [h]
  have hp := hg.intervalIntegral_add_eq (-Real.pi) 0
  have ha : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hp' : (∫ θ in (-Real.pi)..Real.pi, g θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    simpa only [ha, zero_add] using hp
  calc
    _ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      simp [g, Complex.polarCoord_symm_apply, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := hp'
    _ = 2 * Real.pi * Real.circleAverage f 0 s := by
      simp [Real.circleAverage, circleMap, g, smul_eq_mul, mul_assoc]

/-- The real polar-coordinate expression on an exterior annulus. -/
theorem exteriorAnnulus_polar_real {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    (∫ z in {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R}, ‖deriv F.φ z‖ ^ 2) =
      2 * Real.pi * (∫ s in r..R,
        s * Real.circleAverage (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 s) := by
  classical
  let A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ ≤ R}
  let B : Set ℝ := Set.Ioc r R
  let T : Set ℝ := Set.Ioo (-Real.pi) Real.pi
  let K : Set (ℝ × ℝ) := Set.Icc r R ×ˢ Set.Icc (-Real.pi) Real.pi
  let f : ℂ → ℝ := fun z => ‖deriv F.φ z‖ ^ 2
  let g : ℝ × ℝ → ℝ := fun p => p.1 * f (Complex.polarCoord.symm p)
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hp : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)) :=
      funext Complex.polarCoord_symm_apply
    rw [heq]
    fun_prop
  have hmap : Set.MapsTo Complex.polarCoord.symm K exteriorDisk := by
    intro p hpK
    change 1 < ‖Complex.polarCoord.symm p‖
    rw [Complex.norm_polarCoord_symm, abs_of_pos (lt_of_lt_of_le (by linarith) hpK.1.1)]
    exact lt_of_lt_of_le hr hpK.1.1
  have hg : ContinuousOn g K := by
    dsimp [g, f]
    exact continuous_fst.continuousOn.mul
      ((exteriorDerivative_normSq_continuousOn F).comp hp.continuousOn hmap)
  have hcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hint : IntegrableOn g (B ×ˢ T) := by
    apply (hg.integrableOn_compact hcomp).mono_set
    intro p hpB
    exact ⟨⟨hpB.1.1.le, hpB.1.2⟩, ⟨hpB.2.1.le, hpB.2.2.le⟩⟩
  have hrestrict : (∫ p in Complex.polarCoord.target,
      p.1 * A.indicator f (Complex.polarCoord.symm p)) = ∫ p in B ×ˢ T, g p := by
    have hsub : B ×ˢ T ⊆ Complex.polarCoord.target := by
      intro p hpB
      change 0 < p.1 ∧ p.2 ∈ T
      exact ⟨lt_trans (by linarith) hpB.1.1, hpB.2⟩
    calc
      _ = ∫ p in Complex.polarCoord.target, (B ×ˢ T).indicator g p := by
        apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
        intro p hpT
        by_cases hpB : p ∈ B ×ˢ T
        · have hz : Complex.polarCoord.symm p ∈ A := by
            change r < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ ≤ R
            rw [Complex.norm_polarCoord_symm, abs_of_pos hpT.1]
            exact hpB.1
          simp only [Set.indicator_of_mem hpB, Set.indicator_of_mem hz, g]
        · have hz : Complex.polarCoord.symm p ∉ A := by
            intro hz
            apply hpB
            have hz' : r < p.1 ∧ p.1 ≤ R := by
              simpa [A, Complex.norm_polarCoord_symm, abs_of_pos hpT.1] using hz
            exact ⟨hz', hpT.2⟩
          simp only [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hz, mul_zero]
      _ = _ := by
        rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
          Set.inter_eq_right.mpr hsub]
  calc
    _ = ∫ p in B ×ˢ T, g p := (setIntegral_eq_polar A hA f).trans hrestrict
    _ = ∫ s in B, ∫ θ in T, s * f (Complex.polarCoord.symm (s, θ)) := by
      have hint' : IntegrableOn g (B ×ˢ T)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        simpa only [← Measure.volume_eq_prod ℝ ℝ] using hint
      simpa only [← Measure.volume_eq_prod ℝ ℝ, g] using (setIntegral_prod g hint')
    _ = 2 * Real.pi * (∫ s in r..R, s * Real.circleAverage f 0 s) := by
      rw [intervalIntegral.integral_of_le hrR.le, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only [T]
      rw [restrict_Ioo_eq_restrict_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        intervalIntegral.integral_const_mul, polar_angle_eq_circleAverage]
      ring

theorem exteriorAnnulus_polar {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    (∫⁻ z in {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ R},
      ENNReal.ofReal (‖deriv F.φ z‖ ^ 2)).toReal =
      2 * Real.pi * (∫ s in r..R,
        s * Real.circleAverage (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 s) := by
  rw [exteriorDerivative_normSq_lintegral_toReal F hr]
  exact exteriorAnnulus_polar_real F hr hrR

/-- The squared derivative coefficients converge at every exterior radius. -/
theorem exteriorDerivative_coeffSeries_summable {E : Set ℂ} (F : ExteriorMap E)
    {s : ℝ} (hs : 1 < s) : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 / s ^ (2 * (n + 2))) := by
  obtain ⟨D, hD, _⟩ := exteriorDerivative_diskSeries F
  have hs0 : 0 < 1 / s := by positivity
  have hs1 : 1 / s < 1 := by simpa using (one_div_lt_one_div_of_lt zero_lt_one hs)
  have hq := diskSeries_squared_summable hD hs0.le hs1
  have ht := (summable_nat_add_iff 2).2 hq
  convert ht using 1
  funext n
  simp only [exteriorDerivativeCoeff, norm_mul, norm_neg, Complex.norm_natCast]
  simp [div_eq_mul_inv, mul_pow, mul_comm]

/-- Integrating one radial coefficient gives half the difference of damped coefficients. -/
theorem exteriorAnnulus_single_coefficient {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) (n : ℕ) :
    (∫ s in r..R, s * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 /
      s ^ (2 * (n + 2)))) =
      (exteriorDampedCoeff F r n - exteriorDampedCoeff F R n) / 2 := by
  let k : ℤ := -(((2 * (n + 1) : ℕ) : ℤ)) - 1
  have hk : k ≠ -1 := by dsimp [k]; omega
  have hzero : (0 : ℝ) ∉ [[r, R]] := by
    rw [Set.uIcc_of_le hrR.le]
    intro h
    have := h.1
    linarith
  have hp := integral_zpow (a := r) (b := R) (n := k) (Or.inr ⟨hk, hzero⟩)
  let q : ℕ := 2 * (n + 1)
  let C : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2
  have hk1 : k + 1 = -(q : ℤ) := by dsimp [k, q]; omega
  have hk2 : k = -((q + 1 : ℕ) : ℤ) := by dsimp [k, q]; omega
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpow (s : ℝ) (hs : 0 < s) :
      s * (C / s ^ (2 * (n + 2))) = C * s ^ k := by
    rw [hk2, zpow_neg, zpow_natCast]
    have hexp : 2 * (n + 2) = (q + 1) + 1 := by dsimp [q]; omega
    rw [hexp, pow_succ]
    field_simp [ne_of_gt hs]
  have hint : (∫ s in r..R, s * (C / s ^ (2 * (n + 2)))) =
      C * ∫ s in r..R, s ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc r R := by simpa [Set.uIcc_of_le hrR.le] using hs
    exact hpow s (lt_of_lt_of_le hr0 hs'.1)
  change (∫ s in r..R, s * (C / s ^ (2 * (n + 2)))) = _
  have hkcast : (k : ℝ) + 1 = -(q : ℝ) := by exact_mod_cast hk1
  rw [hint, hp, hk1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hkcast]
  dsimp [C, q, exteriorDampedCoeff, exteriorWeightedCoeff]
  push_cast
  field_simp [ne_of_gt hr0, ne_of_gt hR0, ne_of_gt hn]
  ring

/-- Radial integrands are bounded uniformly by the series at the inner radius. -/
theorem exteriorAnnulus_coefficient_bound {E : Set ℂ} (F : ExteriorMap E)
    {r R s : ℝ} (hr : 1 < r) (hs : s ∈ Set.Icc r R) (n : ℕ) :
    0 ≤ s * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 /
      s ^ (2 * (n + 2))) ∧
    s * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 /
      s ^ (2 * (n + 2))) ≤ R * (((n + 1 : ℕ) : ℝ) ^ 2 *
      ‖F.β (n + 1)‖ ^ 2 / r ^ (2 * (n + 2))) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hs.1
  have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 := by positivity
  have hpow : r ^ (2 * (n + 2)) ≤ s ^ (2 * (n + 2)) :=
    pow_le_pow_left₀ hr0.le hs.1 _
  have hquot := div_le_div_of_nonneg_left hn (pow_pos hr0 _) hpow
  constructor
  · positivity
  · exact mul_le_mul hs.2 hquot (by positivity) (le_trans hs0.le hs.2)

/-- A series of continuous functions with a summable uniform bound is interval integrable. -/
theorem intervalIntegrable_tsum_of_summable_bound {a b : ℝ} {f : ℕ → ℝ → ℝ}
    {M : ℕ → ℝ} (hf : ∀ n, ContinuousOn (f n) (Set.uIcc a b)) (hM : Summable M)
    (hbound : ∀ n s, s ∈ Set.uIcc a b → ‖f n s‖ ≤ M n) :
    IntervalIntegrable (fun s => ∑' n, f n s) volume a b := by
  exact (continuousOn_tsum hf hM hbound).intervalIntegrable

/-- A summable uniform bound permits termwise interval integration of continuous functions. -/
theorem intervalIntegral_tsum_of_summable_bound {a b : ℝ} {f : ℕ → ℝ → ℝ}
    {M : ℕ → ℝ} (hf : ∀ n, ContinuousOn (f n) (Set.uIcc a b)) (hM : Summable M)
    (hbound : ∀ n s, s ∈ Set.uIcc a b → ‖f n s‖ ≤ M n) :
    (∫ s in a..b, ∑' n, f n s) = ∑' n, ∫ s in a..b, f n s := by
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (a := a) (b := b)
    (F := f) (f := fun s => ∑' n, f n s) (fun n _ => M n)
    (fun n => (hf n).intervalIntegrable.aestronglyMeasurable_restrict_uIoc)
    (fun n => Filter.Eventually.of_forall fun s hs => hbound n s (Set.uIoc_subset_uIcc hs))
    (Filter.Eventually.of_forall fun _ _ => hM)
    (by simp)
    (Filter.Eventually.of_forall fun s hs =>
      (hM.of_norm_bounded (fun n => hbound n s (Set.uIoc_subset_uIcc hs))).hasSum)
  exact hsum.tsum_eq.symm

/-- The radial coefficient series is integrable term by term on an exterior annulus. -/
theorem exteriorAnnulus_coeffSeries_integral {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    IntervalIntegrable (fun s : ℝ => s * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 / s ^ (2 * (n + 2)))
      volume r R ∧
    (∫ s in r..R, s * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 / s ^ (2 * (n + 2))) =
      ((∑' n, exteriorDampedCoeff F r n) - (∑' n, exteriorDampedCoeff F R n)) / 2 := by
  let g (n : ℕ) (s : ℝ) : ℝ :=
    ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 / s ^ (2 * (n + 2))
  let f (n : ℕ) (s : ℝ) : ℝ := s * g n s
  have hf (n : ℕ) : ContinuousOn (f n) (Set.uIcc r R) := by
    have hpow : ContinuousOn (fun s : ℝ => s ^ (2 * (n + 2))) (Set.uIcc r R) :=
      continuous_id.continuousOn.pow _
    have hne : ∀ s ∈ Set.uIcc r R, s ^ (2 * (n + 2)) ≠ 0 := by
      intro s hs
      rw [Set.uIcc_of_le hrR.le] at hs
      exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (lt_trans zero_lt_one hr) hs.1))
    have hg : ContinuousOn (g n) (Set.uIcc r R) := continuousOn_const.div hpow hne
    exact continuous_id.continuousOn.mul hg
  have hM : Summable (fun n : ℕ => R * g n r) :=
    (exteriorDerivative_coeffSeries_summable F hr).mul_left R
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Set.uIcc r R) : ‖f n s‖ ≤ R * g n r := by
    rw [Set.uIcc_of_le hrR.le] at hs
    obtain ⟨hnonneg, hle⟩ := exteriorAnnulus_coefficient_bound F hr hs n
    calc
      ‖f n s‖ = f n s := Real.norm_of_nonneg hnonneg
      _ ≤ R * g n r := hle
  simp_rw [← tsum_mul_left]
  refine ⟨intervalIntegrable_tsum_of_summable_bound hf hM hbound, ?_⟩
  calc
    (∫ s in r..R, ∑' n, f n s) = ∑' n, ∫ s in r..R, f n s :=
      intervalIntegral_tsum_of_summable_bound hf hM hbound
    _ = ∑' n, (exteriorDampedCoeff F r n - exteriorDampedCoeff F R n) / 2 :=
      tsum_congr (exteriorAnnulus_single_coefficient F hr hrR)
    _ = _ := by
      rw [tsum_div_const, (exteriorDampedCoeff_summable F hr).tsum_sub
        (exteriorDampedCoeff_summable F (lt_trans hr hrR))]

theorem exteriorAnnulus_integrate_coeffs {E : Set ℂ} (F : ExteriorMap E)
    {r R : ℝ} (hr : 1 < r) (hrR : r < R) :
    2 * Real.pi * (∫ s in r..R,
      s * Real.circleAverage (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 s) =
      Real.pi * F.c ^ 2 *
        (R ^ 2 - r ^ 2 + (∑' n, exteriorDampedCoeff F r n) -
          (∑' n, exteriorDampedCoeff F R n)) := by
  have ht := exteriorAnnulus_coeffSeries_integral F hr hrR
  have hs : IntervalIntegrable (fun s : ℝ => s) volume r R :=
    continuous_id.intervalIntegrable r R
  have heq : (∫ s in r..R, s * Real.circleAverage
      (fun z : ℂ => ‖deriv F.φ z‖ ^ 2) 0 s) =
      F.c ^ 2 * (∫ s in r..R, s + s * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) ^ 2 * ‖F.β (n + 1)‖ ^ 2 / s ^ (2 * (n + 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs'
    have hsleft : r ≤ s := (show s ∈ Set.Icc r R from by
      simpa [Set.uIcc_of_le hrR.le] using hs').1
    have hs'' : 1 < s := lt_of_lt_of_le hr hsleft
    dsimp only
    rw [exteriorDerivative_circleAverage F hs'']
    ring
  rw [heq, intervalIntegral.integral_add hs ht.1, ht.2,
    integral_id]
  ring

theorem exteriorDampedCoeff_tsum_tendsto_zero {E : Set ℂ} (F : ExteriorMap E) :
    Tendsto (fun R : ℝ => ∑' n, exteriorDampedCoeff F R n) atTop (𝓝 0) := by
  have hs : Summable (exteriorDampedCoeff F 2) :=
    exteriorDampedCoeff_summable F (by norm_num)
  have hpoint (n : ℕ) : Tendsto (fun R : ℝ => exteriorDampedCoeff F R n) atTop (𝓝 0) := by
    have hn : 2 * (n + 1) ≠ 0 := by omega
    have h := (tendsto_inv_atTop_zero.pow (2 * (n + 1))).const_mul
      (exteriorWeightedCoeff F n)
    simpa [exteriorDampedCoeff, div_eq_mul_inv, inv_pow, zero_pow hn] using h
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ n,
      ‖exteriorDampedCoeff F R n‖ ≤ exteriorDampedCoeff F 2 n := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR n
    have hw : 0 ≤ exteriorWeightedCoeff F n := by
      simp [exteriorWeightedCoeff]; positivity
    have hp : (0 : ℝ) < (2 : ℝ) ^ (2 * (n + 1)) := by positivity
    have hpow : (2 : ℝ) ^ (2 * (n + 1)) ≤ R ^ (2 * (n + 1)) :=
      pow_le_pow_left₀ (by norm_num) hR _
    have hn : 0 ≤ exteriorDampedCoeff F R n := by
      unfold exteriorDampedCoeff
      exact div_nonneg hw (pow_nonneg (by linarith) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact div_le_div_of_nonneg_left hw hp hpow
  simpa using (tendsto_tsum_of_dominated_convergence hs hpoint hbound)


end RigidityBubbles

#print axioms RigidityBubbles.diskSeries_squared_summable
#print axioms RigidityBubbles.circleAverage_inv_reciprocal
#print axioms RigidityBubbles.exteriorDerivative_circleAverage_reciprocal
#print axioms RigidityBubbles.exteriorDerivative_circleAverage
#print axioms RigidityBubbles.exteriorDampedCoeff_summable
#print axioms RigidityBubbles.exteriorDampedCoeff_tsum_tendsto_zero
#print axioms RigidityBubbles.setIntegral_eq_polar
#print axioms RigidityBubbles.polar_angle_eq_circleAverage
#print axioms RigidityBubbles.exteriorAnnulus_polar_real
#print axioms RigidityBubbles.exteriorAnnulus_polar
#print axioms RigidityBubbles.exteriorDerivative_coeffSeries_summable
#print axioms RigidityBubbles.exteriorAnnulus_coefficient_bound
#print axioms RigidityBubbles.exteriorAnnulus_single_coefficient
#print axioms RigidityBubbles.intervalIntegrable_tsum_of_summable_bound
#print axioms RigidityBubbles.intervalIntegral_tsum_of_summable_bound
#print axioms RigidityBubbles.exteriorAnnulus_coeffSeries_integral
#print axioms RigidityBubbles.exteriorAnnulus_integrate_coeffs
