module

public import RigidityBubbles.Analytic.HarmonicRemovable
public import RigidityBubbles.Conformal.ExteriorBoundaryExtension
public import RigidityBubbles.Conformal.HardyTrace
public import RigidityBubbles.Conformal.HardyCoefficientLeaves
public import RigidityBubbles.Geometry.FilledClosure
public import RigidityBubbles.Geometry.Minkowski
public import RigidityBubbles.Geometry.Pohozaev
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Conformal boundary coordinates for global rigidity

This module supplies the boundary coordinates and pressure identity for
`thm:globalWe3` (Theorem 1.1).
The conformal map and its derivative have independent continuous extensions
from their respective domains. Boundary derivatives in the complex variable
refer to these traces. The arc-length coordinate transports the original
almost-everywhere normal and curvature data.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The real average over a full positive angular period. -/
def rigidityAngleMean (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi), f t) / (2 * Real.pi)

/-- Disk points at inverse angle for the positive exterior boundary coordinate. -/
def rigidityRadialPoint (r t : ℝ) : ℂ :=
  (r : ℂ) * hardyCirclePoint (-t)

theorem rigidityRadialPoint_one (t : ℝ) : rigidityRadialPoint 1 t = hardyCirclePoint (-t) := by
  rw [rigidityRadialPoint, Complex.ofReal_one, one_mul]

theorem norm_rigidityRadialPoint_one (t : ℝ) : ‖rigidityRadialPoint 1 t‖ = 1 := by
  rw [rigidityRadialPoint_one]
  exact Complex.norm_exp_ofReal_mul_I _

theorem rigidityRadialPoint_one_mem (t : ℝ) :
    rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_rigidityRadialPoint_one t).le

theorem continuous_rigidityRadialPoint (r : ℝ) : Continuous (rigidityRadialPoint r) := by
  unfold rigidityRadialPoint hardyCirclePoint
  fun_prop

/-- Boundary points add their angles under multiplication. -/
theorem rigidityRadialPoint_one_add (t h : ℝ) :
    rigidityRadialPoint 1 (t + h) = hardyCirclePoint (-h) * rigidityRadialPoint 1 t := by
  simp only [rigidityRadialPoint_one, hardyCirclePoint, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rigidityRadialPoint_one_periodic :
    Function.Periodic (rigidityRadialPoint 1) (2 * Real.pi) := by
  intro t
  have h : hardyCirclePoint (-(2 * Real.pi)) = 1 := by
    rw [hardyCirclePoint, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    simp
  rw [rigidityRadialPoint_one_add, h, one_mul]

/-- The mean over a full period does not depend on the starting angle. -/
theorem rigidityAngleMean_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (h : ℝ) :
    rigidityAngleMean (fun t => f (t + h)) = rigidityAngleMean f := by
  have := hf.intervalIntegral_add_eq h 0
  rw [zero_add] at this
  simp only [rigidityAngleMean]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) h, this]

theorem rigidityAngleMean_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≤ g t) : rigidityAngleMean f ≤ rigidityAngleMean g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun t _ => h t) Real.two_pi_pos.le

theorem rigidityAngleMean_const_mul (c : ℝ) (f : ℝ → ℝ) :
    rigidityAngleMean (fun t => c * f t) = c * rigidityAngleMean f := by
  simp only [rigidityAngleMean, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem rigidityAngleMean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    rigidityAngleMean (fun t => f t + g t) = rigidityAngleMean f + rigidityAngleMean g := by
  simp only [rigidityAngleMean, ← add_div]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

theorem rigidityAngleMean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    rigidityAngleMean (fun t => f t - g t) = rigidityAngleMean f - rigidityAngleMean g := by
  simp only [rigidityAngleMean, ← sub_div]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

theorem rigidityAngleMean_const (c : ℝ) : rigidityAngleMean (fun _ => c) = c := by
  have := Real.two_pi_pos.ne'
  simp only [rigidityAngleMean, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- A boundary extension of a normalized exterior map, with the reciprocal
complex derivative continued to the closed disk. -/
structure RigidityExteriorTrace (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) where
  /-- Extension of the exterior position. -/
  Φ : ℂ → ℂ
  /-- Continuous position on the closed exterior. -/
  Φ_continuous : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖}
  /-- Position agrees with the original map on its domain. -/
  Φ_eq : EqOn Φ F.φ exteriorDisk
  /-- The position restricts to a bijection of the two boundaries. -/
  Φ_boundary : BijOn Φ (Metric.sphere (0 : ℂ) 1) (range D.curve)
  /-- The complex derivative in the reciprocal coordinate. -/
  G : ℂ → ℂ
  /-- The derivative is analytic on the open disk, including its center. -/
  G_analytic : AnalyticOnNhd ℂ G unitDisk
  /-- The derivative has a continuous trace on the closed disk. -/
  G_continuous : ContinuousOn G (Metric.closedBall (0 : ℂ) 1)
  /-- The closed-disk extension is zero-free. -/
  G_nonzero : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, G z ≠ 0
  /-- Reciprocal identification of the complex derivative on the exterior. -/
  G_eq : ∀ z ∈ exteriorDisk, G z⁻¹ = deriv F.φ z

/-- The reciprocal derivative is analytic and zero-free on the open disk,
including its value at the origin. -/
theorem rigidity_reciprocal_derivative_interior {E : Set ℂ} (F : ExteriorMap E) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H unitDisk ∧
      (∀ z ∈ unitDisk, H z ≠ 0) ∧ H 0 = (F.c : ℂ) ∧
      (∀ z ∈ exteriorDisk, H z⁻¹ = deriv F.φ z) := by
  obtain ⟨Q, hQ, hderiv⟩ := exteriorDerivative_diskSeries F
  obtain ⟨_, hcoeff0, _, hnonzero⟩ := exteriorCoefficientFunction_analytic_data F hQ hderiv
  have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hQ0 : Q 0 = 1 := by
    have h := (exteriorCoefficientFunction_eq F hQ h0).2
    rw [hcoeff0] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
  refine ⟨fun z => (F.c : ℂ) * Q z, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact analyticAt_const.mul (diskSeries_analytic hQ z hz)
  · intro z hz
    have h := hnonzero z hz
    rw [(exteriorCoefficientFunction_eq F hQ hz).2, sub_sub_cancel] at h
    exact mul_ne_zero hc h
  · simp [hQ0]
  · intro z hz
    exact (hderiv z hz).symm

/-- The logarithmic potential has continuous complex gradient up to the boundary.
Its signed normal coefficient is strictly positive. -/
def PositiveExteriorGradient (D : JordanInterior) (F : ExteriorMap (closure D.interior)) : Prop :=
  ∃ u : ℂ → ℝ, (∀ z ∈ exteriorDisk, u (F.φ z) = Real.log ‖z‖) ∧
    ∃ P : ℂ → ℂ, ContinuousOn P (closure D.exterior) ∧
      EqOn P (pohozaevComplexPartial u) D.exterior ∧
      (∀ z ∈ exteriorDisk, P (F.φ z) * z * deriv F.φ z = 1) ∧
      ∀ s, ∃ a : ℝ, 0 < a ∧ P (D.curve s) = (a : ℂ) * star (D.normal s)

/-- The gradient construction also yields the inverse extension and
a bound on the source derivative for the boundary regularity theorem. -/
private theorem rigidity_position_and_gradient (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) :
    ∃ Φ P : ℂ → ℂ, ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖} ∧ EqOn Φ F.φ exteriorDisk ∧
      BijOn Φ (Metric.sphere (0 : ℂ) 1) (range D.curve) ∧
      ContinuousOn P (closure D.exterior) ∧ (∀ p ∈ range D.curve, P p ≠ 0) ∧
      (∀ z ∈ exteriorDisk, P (F.φ z) * z * deriv F.φ z = 1) ∧
      PositiveExteriorGradient D F := by
  obtain ⟨J, u, hJ, hleft, hright, hucont, huharm, hupos, huzero, hinfty⟩ :=
    rigidity_exterior_inverse_log_potential D F
  obtain ⟨T⟩ := rigidity_boundary_normal_on_frontier D
  have huboundary : ∀ p ∈ range D.curve, u p = 0 := by
    intro p hp
    have hpfr : p ∈ frontier D.interior := by rwa [D.boundary_eq]
    apply huzero p
    intro hpe
    exact hpe (frontier_subset_closure hpfr)
  have hubarrier : ∀ p ∈ range D.curve, ∀ w ∈ closure D.exterior,
      |u w| ≤ 2 * Real.log
        (‖w - (p - (T.radius : ℂ) * T.normal p)‖ / T.radius) := by
    intro p hp w hw
    obtain ⟨t, rfl⟩ := hp
    have hball : Metric.ball (D.curve t - (T.radius : ℂ) * D.normal t)
        T.radius ⊆ D.interior := by
      simpa only [T.normal_curve] using T.inner_disk (D.curve t) (mem_range_self t)
    have hb := rigidity_exterior_inner_disk_log_barrier D u T.radius t
      T.radius_pos hball hucont huharm (fun z hz => (hupos z hz).2.le)
      huboundary hinfty w hw
    have hnonneg : 0 ≤ u w := by
      by_cases hwe : w ∈ D.exterior
      · exact (hupos w hwe).2.le
      · exact le_of_eq (huzero w hwe).symm
    rw [abs_of_nonneg hnonneg]
    simpa only [T.normal_curve] using hb
  obtain ⟨a, P, hacont, hPcont, hPeq, hPtrace, haformula, hPradial⟩ :=
    rigidity_tangent_disk_gradient_trace D T u hucont huharm huboundary hubarrier
  have hapos : ∀ p ∈ range D.curve, 0 < a p :=
    rigidity_tangent_disk_gradient_positive D T u a
      (fun w hw => (hupos w hw).2)
      (rigidity_exterior_tangent_circle_quadratic D T u hubarrier) haformula hucont
  have hPne : ∀ p ∈ range D.curve, P p ≠ 0 := by
    intro p hp
    rw [hPtrace p hp]
    apply mul_ne_zero
    · exact_mod_cast (ne_of_gt (hapos p hp))
    · apply star_ne_zero.mpr
      intro hn
      have hunit := T.normal_unit p hp
      simp [hn] at hunit
  have hJext : ∀ w ∈ D.exterior, J w ∈ exteriorDisk :=
    fun w hw => (hright w hw).2
  have hlog : ∀ w ∈ D.exterior, u w = Real.log ‖J w‖ :=
    fun w hw => (hupos w hw).1
  obtain ⟨hpartial, hproductPartial⟩ :=
    rigidity_inverse_log_complex_partial D F J u hJ hleft hJext hlog
  have hJlog : ∀ w ∈ D.exterior, u w = Real.log ‖J w‖ ∧ J w ≠ 0 := by
    intro w hw
    refine ⟨hlog w hw, ?_⟩
    have hnorm : 1 < ‖J w‖ := hJext w hw
    intro hz
    norm_num [hz] at hnorm
  have hJderiv : ∀ w ∈ D.exterior, deriv J w = J w * P w := by
    intro w hw
    rw [hPeq hw, hpartial w hw]
    field_simp [(hJlog w hw).2]
  obtain ⟨Jbar, hJbar, hJbareq, hJbarunit⟩ :=
    rigidity_exterior_inverse_position_extension D T J u P hJ hucont huboundary
      hJlog hPcont hJderiv
  have hmap : ∀ z ∈ exteriorDisk, u (F.φ z) = Real.log ‖z‖ := by
    intro z hz
    have hFz : F.φ z ∈ D.exterior := by
      simpa only [JordanInterior.exterior] using F.bijective.mapsTo hz
    rw [hlog _ hFz, hleft z hz]
  have hproduct : ∀ z ∈ exteriorDisk, P (F.φ z) * z * deriv F.φ z = 1 := by
    intro z hz
    have hFz : F.φ z ∈ D.exterior := by
      simpa only [JordanInterior.exterior] using F.bijective.mapsTo hz
    rw [hPeq hFz]
    exact hproductPartial z hz
  have hbound := rigidity_exterior_map_source_collar_derivative_bound D F P u
    hucont (fun w hw => (hupos w hw).2) huboundary hmap hPcont hPne hproduct
  obtain ⟨Φ, hΦ, hΦeq, hΦbij, hΦleft, hΦright⟩ :=
    rigidity_exterior_position_boundary_bijection D F J Jbar u hleft hright
      hJbar hJbareq hJbarunit hucont (fun w hw => (hupos w hw).2)
      huboundary hmap hbound
  refine ⟨Φ, P, hΦ, hΦeq, hΦbij, hPcont, hPne, hproduct,
    u, hmap, P, hPcont, hPeq, hproduct, ?_⟩
  intro s
  exact ⟨a (D.curve s), hapos _ (mem_range_self s), by
    rw [hPtrace _ (mem_range_self s), T.normal_curve]⟩

/-- The signed gradient trace of the inverse logarithmic potential is positive. -/
theorem rigidity_positive_gradient (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) : PositiveExteriorGradient D F := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := rigidity_position_and_gradient D F
  exact h

/-- First-derivative Kellogg–Warschawski boundary regularity for the position
and the already constructed reciprocal derivative. -/
theorem rigidity_exterior_boundary_regularity (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H unitDisk)
    (_hHne : ∀ z ∈ unitDisk, H z ≠ 0)
    (hHeq : ∀ z ∈ exteriorDisk, H z⁻¹ = deriv F.φ z) :
    ∃ Φ G : ℂ → ℂ,
      ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖} ∧ EqOn Φ F.φ exteriorDisk ∧
      BijOn Φ (Metric.sphere (0 : ℂ) 1) (range D.curve) ∧
      ContinuousOn G (Metric.closedBall (0 : ℂ) 1) ∧ EqOn G H unitDisk ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, G z ≠ 0) := by
  obtain ⟨Φ, P, hΦ, hΦeq, hΦbij, hPcont, hPne, hproduct, _⟩ :=
    rigidity_position_and_gradient D F
  obtain ⟨G, hG, hGeq, hGne⟩ :=
    rigidity_reciprocal_boundary_gradient_assembly D F H Φ P hH hHeq
      hΦ hΦeq hΦbij.1 hPcont hPne hproduct
  exact ⟨Φ, G, hΦ, hΦeq, hΦbij, hG, hGeq, hGne⟩

/-- The (C^1) Kellogg–Warschawski extension for a normalized exterior map
of a (C^{1,1}) Jordan boundary. -/
theorem rigidity_exterior_trace_exists (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) : Nonempty (RigidityExteriorTrace D F) := by
  obtain ⟨H, hH, hHne, hH0, hHeq⟩ := rigidity_reciprocal_derivative_interior F
  obtain ⟨Φ, G, hΦ, hΦeq, hΦboundary, hG, hGeq, hGboundary⟩ :=
    rigidity_exterior_boundary_regularity D F H hH hHne hHeq
  have hopen : IsOpen unitDisk := by
    simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
      IsOpen {z : ℂ | ‖z‖ < (1 : ℝ)})
  refine ⟨⟨Φ, hΦ, hΦeq, hΦboundary, G, ?_, hG, ?_, ?_⟩⟩
  · intro z hz
    have heq : G =ᶠ[nhds z] H := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact hGeq hw
    exact (analyticAt_congr heq).2 (hH z hz)
  · intro z hz
    have hzle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    by_cases hlt : ‖z‖ < 1
    · have hz' : z ∈ unitDisk := hlt
      rw [hGeq hz']
      exact hHne z hz'
    · apply hGboundary z
      apply mem_sphere_zero_iff_norm.mpr
      exact le_antisymm hzle (le_of_not_gt hlt)
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro heq
      simp [exteriorDisk, heq] at hz
      linarith
    have hz' : z⁻¹ ∈ unitDisk := by
      change ‖z⁻¹‖ < 1
      rw [norm_inv]
      exact (inv_lt_one₀ (norm_pos_iff.mpr hz0)).2 hz
    rw [hGeq hz']
    exact hHeq z hz

/-- The speed of the conformal boundary parametrization. -/
def rigidityBoundarySpeed {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) (t : ℝ) : ℝ :=
  ‖tr.G (rigidityRadialPoint 1 t)‖

/-- The exterior gradient product extends to the circle by continuity of
the boundary position and reciprocal derivative. -/
theorem rigidity_product_on_circle {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) (P : ℂ → ℂ)
    (hP : ContinuousOn P (closure D.exterior))
    (hprod : ∀ z ∈ exteriorDisk, P (F.φ z) * z * deriv F.φ z = 1) (t : ℝ) :
    P (tr.Φ (hardyCirclePoint t)) * hardyCirclePoint t * tr.G (rigidityRadialPoint 1 t) = 1 := by
  have hcl : closure exteriorDisk = {z : ℂ | 1 ≤ ‖z‖} := by
    have hs : exteriorDisk = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      ext z
      simp [exteriorDisk]
    rw [hs, closure_compl, interior_closedBall']
    ext z
    simp
  have hΦ : ContinuousOn tr.Φ (closure exteriorDisk) := hcl.symm ▸ tr.Φ_continuous
  have hmap : MapsTo tr.Φ exteriorDisk D.exterior := by
    intro z hz
    rw [tr.Φ_eq hz]
    exact F.bijective.mapsTo hz
  have hG : ContinuousOn (fun z => tr.G z⁻¹) (closure exteriorDisk) := by
    rw [hcl]
    apply tr.G_continuous.comp' (continuousOn_id.inv₀ ?_) ?_
    · intro z hz
      exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
    · intro z hz
      apply mem_closedBall_zero_iff.mpr
      change ‖z⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz
  have h : EqOn (fun z => P (tr.Φ z) * z * tr.G z⁻¹) (fun _ => 1) exteriorDisk := by
    intro z hz
    change P (tr.Φ z) * z * tr.G z⁻¹ = 1
    rw [tr.Φ_eq hz, tr.G_eq z hz]
    exact hprod z hz
  have hc := h.of_subset_closure
    (((hP.comp' hΦ (hmap.closure_of_continuousOn hΦ)).mul continuousOn_id).mul hG)
    continuousOn_const subset_closure Set.Subset.rfl
  have ht : hardyCirclePoint t ∈ closure exteriorDisk := by
    rw [hcl]
    exact (Complex.norm_exp_ofReal_mul_I t).ge
  have hinv : rigidityRadialPoint 1 t = (hardyCirclePoint t)⁻¹ := by
    rw [rigidityRadialPoint, Complex.ofReal_one, one_mul, hardyCirclePoint,
      Complex.ofReal_neg, neg_mul, Complex.exp_neg, hardyCirclePoint]
  rw [hinv]
  exact hc ht

/-- A lift from exterior angle to the model's positive arc-length coordinate. -/
structure RigidityArcCoordinate {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) where
  /-- Arc-length parameter of the boundary position. -/
  s : ℝ → ℝ
  /-- Its derivative is the positive conformal speed. -/
  s_deriv : ∀ t, HasDerivAt s (rigidityBoundarySpeed tr t) t
  /-- A full angular period advances one arc-length period. -/
  s_period : ∀ t, s (t + 2 * Real.pi) = s t + D.length
  /-- The two boundary positions agree. -/
  curve_eq : ∀ t, D.curve (s t) = tr.Φ (hardyCirclePoint t)
  /-- The outward normal is the normalized radial derivative. -/
  normal_eq : ∀ t, D.normal (s t) =
    hardyCirclePoint t * tr.G (rigidityRadialPoint 1 t) / (rigidityBoundarySpeed tr t : ℂ)

/-- The boundary speed is continuous and positive because the reciprocal
derivative has a continuous, nonvanishing trace. -/
theorem rigidity_speed_regular {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) :
    Continuous (rigidityBoundarySpeed tr) ∧ ∀ t, 0 < rigidityBoundarySpeed tr t := by
  exact ⟨(tr.G_continuous.comp_continuous (continuous_rigidityRadialPoint 1)
      rigidityRadialPoint_one_mem).norm,
    fun t => norm_pos_iff.mpr (tr.G_nonzero _ (rigidityRadialPoint_one_mem t))⟩

/-- Angular differentiation passes to the boundary because the reciprocal
derivative is continuous on the closed disk. -/
theorem rigidity_angular_trace_deriv {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F) (t : ℝ) :
    HasDerivAt (fun y => tr.Φ (hardyCirclePoint y))
      (Complex.I * (hardyCirclePoint t * tr.G (rigidityRadialPoint 1 t))) t := by
  let S := {z : ℂ | 1 ≤ ‖z‖}
  let Z : ℝ → ℝ → ℂ := fun r y => (r : ℂ) * hardyCirclePoint y
  let d : ℂ → ℂ := fun z => Complex.I * (z * tr.G z⁻¹)
  have hc : Continuous hardyCirclePoint := by
    unfold hardyCirclePoint
    fun_prop
  have hmem (y : ℝ) : hardyCirclePoint y ∈ S := (Complex.norm_exp_ofReal_mul_I y).ge
  have hnorm (r y : ℝ) (hr : 1 ≤ r) : ‖Z r y‖ = r := by
    unfold Z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr),
      hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hZ {α : Type} {l : Filter α} {r y : α → ℝ} {a : ℝ}
      (hr : Tendsto r l (𝓝 1)) (hr' : ∀ᶠ p in l, 1 ≤ r p) (hy : Tendsto y l (𝓝 a)) :
      Tendsto (fun p => Z (r p) (y p)) l (𝓝[S] (hardyCirclePoint a)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Z, Function.comp_def, Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto _).comp hr).mul ((hc.tendsto _).comp hy)
    · filter_upwards [hr'] with p hp
      change 1 ≤ ‖Z (r p) (y p)‖
      rwa [hnorm _ _ hp]
  have hd : ContinuousOn d S := by
    have hG : ContinuousOn (fun z => tr.G z⁻¹) S := by
      apply tr.G_continuous.comp' (continuousOn_id.inv₀ ?_) ?_
      · intro z hz
        exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
      · intro z hz
        apply mem_closedBall_zero_iff.mpr
        change ‖z⁻¹‖ ≤ 1
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hz
    exact continuousOn_const.mul (continuousOn_id.mul hG)
  have hderiv (r : ℝ) (hr : 1 < r) (y : ℝ) :
      HasDerivAt (fun x => tr.Φ (Z r x)) (d (Z r y)) y := by
    have hext (x : ℝ) : Z r x ∈ exteriorDisk := by
      change 1 < ‖Z r x‖
      rwa [hnorm r x hr.le]
    have hz : HasDerivAt (Z r) (Z r y * Complex.I) y := by
      simpa [Z, hardyCirclePoint, mul_assoc] using
        (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).cexp.const_mul (r : ℂ))
    have hd' : d (Z r y) = deriv F.φ (Z r y) * (Z r y * Complex.I) := by
      unfold d
      rw [tr.G_eq _ (hext y)]
      ring
    rw [hd']
    apply ((F.analytic _ (hext y)).differentiableAt.hasDerivAt.comp y hz).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => tr.Φ_eq (hext x)
  have hr : ∀ᶠ p in (𝓝[>] (1 : ℝ)) ×ˢ 𝓝 t, 1 < p.1 :=
    (eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)).prod_inl _
  have hunif : TendstoUniformlyOnFilter (fun r y => d (Z r y))
      (fun y => d (hardyCirclePoint y)) (𝓝[>] (1 : ℝ)) (𝓝 t) := by
    have hZt : Tendsto (fun p : ℝ × ℝ => Z p.1 p.2)
        ((𝓝[>] (1 : ℝ)) ×ˢ 𝓝 t) (𝓝[S] (hardyCirclePoint t)) :=
      hZ (tendsto_fst.mono_right nhdsWithin_le_nhds) (hr.mono fun _ h => h.le) tendsto_snd
    have h₁ := ((hd.comp_continuous hc hmem).tendsto t).comp
      (tendsto_snd (f := 𝓝[>] (1 : ℝ)))
    have h₂ := (hd _ (hmem t)).tendsto.comp hZt
    have hh := h₁.dist h₂
    rw [Function.comp_apply, dist_self] at hh
    exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => hh.eventually_lt_const hε
  have hlim (y : ℝ) : Tendsto (fun r => tr.Φ (Z r y))
      (𝓝[>] (1 : ℝ)) (𝓝 (tr.Φ (hardyCirclePoint y))) := by
    apply (tr.Φ_continuous _ (hmem y)).tendsto.comp
    exact hZ (tendsto_id.mono_right nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ h => le_of_lt h) tendsto_const_nhds
  have hinv : rigidityRadialPoint 1 t = (hardyCirclePoint t)⁻¹ := by
    rw [rigidityRadialPoint, Complex.ofReal_one, one_mul, hardyCirclePoint,
      Complex.ofReal_neg, neg_mul, Complex.exp_neg, hardyCirclePoint]
  rw [hinv]
  exact hasDerivAt_of_tendstoUniformlyOnFilter (f := fun r y => tr.Φ (Z r y))
    (g := fun y => tr.Φ (hardyCirclePoint y)) hunif
    (hr.mono fun p hp => hderiv p.1 hp p.2) (Eventually.of_forall hlim)

/-- Lift a continuous boundary path to the original arc-length parameter.
Any two parameters representing the same point differ by a whole period. -/
private theorem rigidity_arc_lift (D : JordanInterior) (q : ℝ → ℂ) (hq : Continuous q)
    (hr : ∀ t, q t ∈ range D.curve) :
    ∃ s : ℝ → ℝ, Continuous s ∧ (∀ t, D.curve (s t) = q t) ∧
      ∀ t u, q t = q u → ∃ n : ℤ, (n : ℝ) * D.length = s t - s u := by
  let : Fact (0 < D.length) := ⟨D.length_pos⟩
  have hp : Function.Periodic D.curve D.length := D.periodic
  let f : AddCircle D.length → ℂ := hp.lift
  have hfc : Continuous f := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples D.length)).continuous_iff.mpr
    exact D.curve_C1.continuous
  let e := AddCircle.equivIco D.length 0
  have he (u : AddCircle D.length) : D.curve (e u) = f u := by
    rw [← hp.lift_coe, show ((e u : ℝ) : AddCircle D.length) = u from AddCircle.coe_equivIco]
  have hfi : Function.Injective f := by
    intro u v h
    apply e.injective
    apply Subtype.ext
    exact D.simple _ (by simpa only [zero_add] using (e u).property)
      _ (by simpa only [zero_add] using (e v).property) ((he u).trans (h.trans (he v).symm))
  change ∀ t, ∃ r : ℝ, D.curve r = q t at hr
  choose r hr' using hr
  let g := fun t => (r t : AddCircle D.length)
  have hg : f ∘ g = q := funext hr'
  have hgc : Continuous g := by
    apply (hfc.isClosedEmbedding hfi).toIsEmbedding.continuous_iff.mpr
    rwa [hg]
  have hc := AddCircle.isCoveringMap_coe D.length
  obtain ⟨s, ⟨_, hs⟩, _⟩ := hc.existsUnique_continuousMap_lifts
    (⟨g, hgc⟩ : C(ℝ, AddCircle D.length)) 0 (r 0) rfl
  have hq' (t : ℝ) : f (s t) = q t := (congrArg f (congrFun hs t)).trans (congrFun hg t)
  refine ⟨s, s.continuous, hq', ?_⟩
  intro t u h
  have heq := hfi ((hq' t).trans (h.trans (hq' u).symm))
  have hd : ((s t - s u : ℝ) : AddCircle D.length) = 0 := by
    rw [AddCircle.coe_sub, heq, sub_self]
  simpa only [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff _).mp hd

/-- Positive inverse normal derivative fixes the orientation of the angular tangent. -/
private theorem rigidity_normal_speed {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) {s t : ℝ}
    (heq : D.curve s = tr.Φ (hardyCirclePoint t)) :
    hardyCirclePoint t * tr.G (rigidityRadialPoint 1 t) =
      D.normal s * (rigidityBoundarySpeed tr t : ℂ) := by
  obtain ⟨_, _, P, hP, _, hprod, hnormal⟩ := rigidity_positive_gradient D F
  obtain ⟨a, ha, hpa⟩ := hnormal s
  have he := rigidity_product_on_circle tr P hP hprod t
  rw [← heq, hpa, mul_assoc] at he
  have hnorm : ‖hardyCirclePoint t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hn : a * rigidityBoundarySpeed tr t = 1 := by
    have h := congrArg norm he
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      D.pohozaev_normal_norm, hnorm, rigidityBoundarySpeed] using h
  have hm : (a : ℂ) * star (D.normal s) * (D.normal s * (rigidityBoundarySpeed tr t : ℂ)) = 1 := by
    rw [mul_assoc, ← mul_assoc (star _), Complex.star_def, Complex.conj_mul',
      D.pohozaev_normal_norm, Complex.ofReal_one, one_pow, one_mul]
    exact_mod_cast hn
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he) (he.trans hm.symm)

/-- A continuous lift through the unit-speed curve inherits the angular derivative. -/
private theorem rigidity_lift_hasDerivAt (D : JordanInterior) {s : ℝ → ℝ} (hs : Continuous s)
    (t d : ℝ) (hh : HasDerivAt (D.curve ∘ s) (d • deriv D.curve (s t)) t) :
    HasDerivAt s d t := by
  let v := deriv D.curve (s t)
  have hv : v ≠ 0 := norm_pos_iff.mp (by simp [v, D.unit_speed])
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L v ≠ 0 := by
    by_cases hr : v.re = 0
    · exact ⟨Complex.imCLM, fun hi => hv (Complex.ext hr hi)⟩
    · exact ⟨Complex.reCLM, hr⟩
  have hf := (D.curve_C1.differentiable (by norm_num) (s t)).hasDerivAt
  have hd := HasDerivAt.of_comp_left hs.continuousAt
    (L.hasFDerivAt.comp_hasDerivAt _ hf)
    (L.hasFDerivAt.comp_hasDerivAt _ hh) hL Filter.EventuallyEq.rfl
  have hne : L (deriv D.curve (s t)) ≠ 0 := hL
  simpa only [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hne] using hd

/-- A positive regular parametrisation of the same simple curve traverses it
exactly once over the angular period. -/
private theorem rigidity_lift_period {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) (s : ℝ → ℝ) (hs : Continuous s)
    (hinc : StrictMono s) (he : ∀ t, D.curve (s t) = tr.Φ (hardyCirclePoint t))
    (hd : ∀ t u, tr.Φ (hardyCirclePoint t) = tr.Φ (hardyCirclePoint u) →
      ∃ n : ℤ, (n : ℝ) * D.length = s t - s u) (t : ℝ) :
    s (t + 2 * Real.pi) = s t + D.length := by
  have hp : t < t + 2 * Real.pi := by linarith [Real.pi_pos]
  have hcircle : hardyCirclePoint = circleMap 0 1 := by
    funext y
    simp [circleMap, hardyCirclePoint]
  have hper : hardyCirclePoint (t + 2 * Real.pi) = hardyCirclePoint t := by
    rw [hcircle]
    exact periodic_circleMap 0 1 t
  obtain ⟨n, hn⟩ := hd (t + 2 * Real.pi) t (by rw [hper])
  have hnpos : 0 < (n : ℝ) := by
    by_contra! h
    linarith [hinc hp, mul_nonpos_of_nonpos_of_nonneg h D.length_pos.le]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n from
    Int.add_one_le_of_lt (Int.cast_pos.mp hnpos))
  have hl : s t + D.length ≤ s (t + 2 * Real.pi) := by
    linarith [mul_le_mul_of_nonneg_right hn1 D.length_pos.le]
  apply le_antisymm _ hl
  by_contra! h
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hp.le hs.continuousOn
    (show s t + D.length ∈ Icc (s t) (s (t + 2 * Real.pi)) from
      ⟨by linarith [D.length_pos], hl⟩)
  have hu' : u < t + 2 * Real.pi := hinc.lt_iff_lt.mp (heq ▸ h)
  have hh : tr.Φ (hardyCirclePoint u) = tr.Φ (hardyCirclePoint t) := by
    rw [← he u, ← he t, heq, D.periodic]
  have hm (y : ℝ) : hardyCirclePoint y ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I _)
  have eq := tr.Φ_boundary.injOn (hm u) (hm t) hh
  rw [hcircle] at eq
  have hi : InjOn (circleMap (0 : ℂ) 1) (Ico t (t + 2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' (by norm_num) (by linarith)
  have hut := hi ⟨hu.1, hu'⟩ ⟨le_rfl, hp⟩ eq
  rw [hut] at heq
  linarith [D.length_pos]

/-- Match the positive conformal boundary parametrization with the positive
arc-length parametrization, retaining its unspecified starting point. -/
theorem rigidity_arc_coordinate_exists {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F) :
    Nonempty (RigidityArcCoordinate tr) := by
  have angular := rigidity_angular_trace_deriv tr
  have hc : Continuous (fun t => tr.Φ (hardyCirclePoint t)) :=
    continuous_iff_continuousAt.mpr fun t => (angular t).continuousAt
  have hr : ∀ t, tr.Φ (hardyCirclePoint t) ∈ range D.curve :=
    fun t => tr.Φ_boundary.mapsTo (mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t))
  obtain ⟨s, hs, he, hd⟩ := rigidity_arc_lift D _ hc hr
  have hn (t : ℝ) := rigidity_normal_speed tr (he t)
  have hder (t : ℝ) : HasDerivAt s (rigidityBoundarySpeed tr t) t := by
    apply rigidity_lift_hasDerivAt D hs
    have h : D.curve ∘ s = fun t => tr.Φ (hardyCirclePoint t) := funext he
    rw [h]
    have ht := angular t
    rw [hn t] at ht
    convert ht using 1
    rw [Complex.real_smul, JordanInterior.normal]
    linear_combination (deriv D.curve (s t) * (rigidityBoundarySpeed tr t : ℂ)) * Complex.I_sq
  have hinc : StrictMono s := strictMono_of_deriv_pos fun t => by
    rw [(hder t).deriv]
    exact (rigidity_speed_regular tr).2 t
  refine ⟨s, hder, rigidity_lift_period tr s hs hinc he hd, he, ?_⟩
  intro t
  apply (eq_div_iff (by exact_mod_cast ((rigidity_speed_regular tr).2 t).ne')).mpr
  exact (hn t).symm

/-- Positive angular speed has average equal to the normalized perimeter. -/
theorem rigidity_arc_speed_mean {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    {tr : RigidityExteriorTrace D F} (coord : RigidityArcCoordinate tr) :
    rigidityAngleMean (rigidityBoundarySpeed tr) = D.length / (2 * Real.pi) := by
  unfold rigidityAngleMean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => coord.s_deriv t)
    ((rigidity_speed_regular tr).1.intervalIntegrable _ _)]
  have h := coord.s_period 0
  rw [zero_add] at h
  rw [h, add_sub_cancel_left]

/-- Change of variables with positive speed shows that arc-length null sets
have angular null preimages. -/
theorem rigidity_arc_ae {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    {tr : RigidityExteriorTrace D F} (coord : RigidityArcCoordinate tr)
    {P : ℝ → Prop} (hP : ∀ᵐ s ∂(volume : Measure ℝ), P s) :
    ∀ᵐ t ∂(volume : Measure ℝ), P (coord.s t) := by
  obtain ⟨hc, hv⟩ := rigidity_speed_regular tr
  have hm : Monotone coord.s :=
    (strictMono_of_deriv_pos fun t => by rw [(coord.s_deriv t).deriv]; exact hv t).monotone
  obtain ⟨N, hsub, hN, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hpre := hN.preimage hm.measurable
  have him := lintegral_deriv_eq_volume_image_of_monotoneOn hpre
    (fun t _ => (coord.s_deriv t).hasDerivWithinAt) (hm.monotoneOn _)
  have hnull := him.trans (measure_mono_null (image_preimage_subset coord.s N) hzero)
  refine ((setLIntegral_eq_zero_iff hpre hc.measurable.ennreal_ofReal).mp hnull).mono ?_
  intro t ht
  exact Classical.byContradiction fun h => (ne_of_gt (ENNReal.ofReal_pos.mpr (hv t))) (ht (hsub h))

/-- The difference `ψ ∘ Φ - log |ζ|` is bounded near infinity, in the inverted
coordinate. -/
private theorem rigidity_log_remainder_bounded (b : BubbleSolution)
    (F : ExteriorMap (closure b.domain.interior)) :
    ∃ A r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      |b.ψ (F.φ z⁻¹) + Real.log ‖z‖| ≤ A := by
  obtain ⟨C, S, -, hS, hC⟩ := b.log_remainder_bounded_at_infinity
  obtain ⟨R, hR, _, hRφ⟩ := F.exists_analytic_laurent_regular_part
  -- `z Φ(1 / z) = c (1 + z R z)` tends to `c`.
  let h : ℂ → ℂ := fun z => (F.c : ℂ) * (1 + z * R z)
  have h0 : h 0 = F.c := by simp [h]
  have hc : ContinuousAt h 0 :=
    continuousAt_const.mul (continuousAt_const.add
      (continuousAt_id.mul (hR 0 (by simp [unitDisk])).continuousAt))
  have hlog : Tendsto (fun z => Real.log ‖h z‖) (𝓝 0) (𝓝 (Real.log F.c)) := by
    have hn : ‖h 0‖ ≠ 0 := by rw [h0]; simpa using F.positive.ne'
    have := (hc.norm.log hn).tendsto
    rwa [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos F.positive] at this
  have hlarge : Tendsto (fun z : ℂ => ‖h z‖) (𝓝 0) (𝓝 F.c) := by
    have := hc.norm.tendsto
    rwa [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos F.positive] at this
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (((Metric.tendsto_nhds.1 hlog) 1 one_pos).and
      (hlarge.eventually (lt_mem_nhds (half_lt_self F.positive))))
  let ρ := min (min r (1 / 2)) (F.c / (2 * S))
  have hρ : 0 < ρ := lt_min (lt_min hr (by norm_num)) (div_pos F.positive (by positivity))
  refine ⟨C + (|Real.log F.c| + 1), ρ, hρ,
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num), fun z hz hzρ => ?_⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz1 : ‖z‖ < 1 :=
    hzρ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
  have hext : z⁻¹ ∈ exteriorDisk := by
    change 1 < ‖z⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ hzpos).2 hz1
  have hφ : F.φ z⁻¹ = h z / z := by
    have hc0 : (F.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr F.positive.ne'
    have he := hRφ z⁻¹ hext
    rw [inv_inv, eq_sub_iff_add_eq, eq_div_iff hc0] at he
    rw [← he]
    simp only [h]
    field_simp
    ring
  obtain ⟨hd, hbig⟩ := hball (mem_ball_zero_iff.mpr
    (hzρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have hhpos : 0 < ‖h z‖ := (half_pos F.positive).trans hbig
  have hfar : S < ‖F.φ z⁻¹‖ := by
    rw [hφ, norm_div, lt_div_iff₀ hzpos]
    have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * S)).1 (hzρ.trans_le (min_le_right _ _))
    linarith
  have hb := hC _ hfar
  have hl : Real.log ‖F.φ z⁻¹‖ + Real.log ‖z‖ = Real.log ‖h z‖ := by
    rw [hφ, norm_div, Real.log_div hhpos.ne' hzpos.ne', sub_add_cancel]
  rw [Real.dist_eq] at hd
  have hsplit : b.ψ (F.φ z⁻¹) + Real.log ‖z‖ =
      (b.ψ (F.φ z⁻¹) - Real.log ‖F.φ z⁻¹‖) + Real.log ‖h z‖ := by
    rw [← hl]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add hb ?_)
  have h3 := abs_sub_abs_le_abs_sub (Real.log ‖h z‖) (Real.log F.c)
  linarith

/-- The potential in the exterior conformal coordinate: `ψ ∘ Φ = log |ζ|`.
As in the paper, `ψ ∘ Φ - log |ζ|` is a bounded harmonic function on the exterior
disk with zero boundary values. After the inversion `ζ = 1 / z` its singularity
at the origin is removable, and the maximum principle shows that it vanishes. -/
theorem rigidity_pullback_potential (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} (tr : RigidityExteriorTrace b.domain F) :
    ∀ z ∈ exteriorDisk, b.ψ (F.φ z) = Real.log ‖z‖ := by
  let f := b.domain.exterior.indicator b.ψ
  have hf : Continuous f := b.pohozaev_zero_extension_continuous
  have hfψ {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) : f (tr.Φ ζ) = b.ψ (F.φ ζ) := by
    rw [tr.Φ_eq hζ]
    exact indicator_of_mem (F.bijective.mapsTo hζ) b.ψ
  let u : ℂ → ℝ := fun z => f (tr.Φ z⁻¹) + Real.log ‖z‖
  let D := Metric.ball (0 : ℂ) 1
  let K := Metric.closedBall (0 : ℂ) 1
  have hinv {z : ℂ} (hz : z ∈ D \ {0}) : z⁻¹ ∈ exteriorDisk := by
    change 1 < ‖z⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz.2)).2 (mem_ball_zero_iff.mp hz.1)
  -- `u` is harmonic in the punctured disk.
  have hopen : IsOpen (D \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hharm : InnerProductSpace.HarmonicOnNhd u (D \ {0}) := by
    intro z hz
    have hφ : AnalyticAt ℂ (fun w : ℂ => F.φ w⁻¹) z :=
      (F.analytic _ (hinv hz)).comp (f := fun w : ℂ => w⁻¹) (analyticAt_inv hz.2)
    have h₁ := harmonicAt_comp_analyticAt (u := b.ψ) (f := fun w : ℂ => F.φ w⁻¹)
      (b.harmonicAt_exterior (F.bijective.mapsTo (hinv hz))) hφ
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
      (h₁.add (unitCirclePotential_harmonicAt hz.2))
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [u, hfψ (hinv hw), Pi.add_apply, unitCirclePotential]
  -- It is continuous up to the circle and vanishes there.
  have hcont : ContinuousOn u (K \ {0}) := by
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) (K \ {0}) :=
      continuousOn_id.inv₀ fun z hz => hz.2
    have hm : MapsTo (fun z : ℂ => z⁻¹) (K \ {0}) {z : ℂ | 1 ≤ ‖z‖} := by
      intro z hz
      change 1 ≤ ‖z⁻¹‖
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hz.2)).2 (mem_closedBall_zero_iff.mp hz.1)
    exact (hf.comp_continuousOn (tr.Φ_continuous.comp hi hm)).add
      (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.mpr hz.2)
  have hzero {z : ℂ} (hz : ‖z‖ = 1) : u z = 0 := by
    have hb : tr.Φ z⁻¹ ∈ range b.domain.curve :=
      tr.Φ_boundary.mapsTo (by simp [hz])
    have hnot : tr.Φ z⁻¹ ∉ b.domain.exterior := by
      rw [← b.domain.boundary_eq] at hb
      exact fun h => h (frontier_subset_closure hb)
    simp [u, f, indicator_of_notMem hnot, hz]
  -- It is bounded near the origin by the growth condition, hence bounded.
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ D \ {0}, |u z| ≤ M := by
    obtain ⟨A, r, hr, hr1, hA⟩ := rigidity_log_remainder_bounded b F
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_right
      (isClosed_le continuous_const continuous_norm : IsClosed {z : ℂ | r ≤ ‖z‖})
        ).exists_bound_of_continuousOn (hcont.mono fun z hz => ⟨hz.1, by
          rintro rfl
          exact (hr.trans_le hz.2).ne' norm_zero⟩)
    refine ⟨max A B, fun z hz => ?_⟩
    rcases lt_or_ge ‖z‖ r with h | h
    · have := hA z hz.2 h
      simp only [u, hfψ (hinv hz)]
      exact this.trans (le_max_left _ _)
    · exact (hB z ⟨Metric.ball_subset_closedBall hz.1, h⟩).trans (le_max_right _ _)
  obtain ⟨v, hv, hvu⟩ := harmonic_removable_singularity one_pos hharm hM
  -- Maximum principle for the extension and its negative.
  let w : ℂ → ℝ := Function.update u 0 (v 0)
  have hwv : EqOn w v D := by
    intro z hz
    by_cases h : z = 0
    · simp [w, h]
    · rw [show w z = u z from Function.update_of_ne h _ _, hvu ⟨hz, h⟩]
  have hwh : InnerProductSpace.HarmonicOnNhd w D := by
    intro z hz
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hv z hz)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx using hwv hx
  have hwc : ContinuousOn w (closure D) := by
    rw [closure_ball _ one_ne_zero]
    intro z hz
    by_cases h : z = 0
    · subst h
      exact (hwh 0 (Metric.mem_ball_self one_pos)).1.continuousAt.continuousWithinAt
    · have hK := hcont z ⟨hz, h⟩
      have hK' : ContinuousWithinAt u K z :=
        (continuousWithinAt_inter (isOpen_ne.mem_nhds h)).1 hK
      refine hK'.congr_of_eventuallyEq ?_ (Function.update_of_ne h _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)] with x hx
      exact Function.update_of_ne hx _ _
  have hwf : ∀ z ∈ frontier D, w z = 0 := by
    intro z hz
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have h : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    rw [show w z = u z from Function.update_of_ne h _ _, hzero hz]
  intro ζ hζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact absurd hζ (by simp [exteriorDisk])
  have hz : ζ⁻¹ ∈ D \ {0} := by
    refine ⟨?_, inv_ne_zero hζ0⟩
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have h₁ : w ζ⁻¹ ≤ 0 := pohozaev_harmonic_nonpos_of_frontier Metric.isOpen_ball
    Metric.isBounded_ball hwc hwh (fun z hz => (hwf z hz).le) hz.1
  have h₂ : (-w) ζ⁻¹ ≤ 0 := pohozaev_harmonic_nonpos_of_frontier Metric.isOpen_ball
    Metric.isBounded_ball hwc.neg hwh.neg (fun z hz => by simp [hwf z hz]) hz.1
  have hw0 : u ζ⁻¹ = 0 := by
    rw [← Function.update_of_ne hz.2 (v 0) u]
    exact le_antisymm h₁ (neg_nonpos.1 h₂)
  have h := hw0
  simp only [u, inv_inv, hfψ hζ, norm_inv, Real.log_inv] at h
  linarith

/-- Identify the model's one-sided normal quotient after null-set transport
through the boundary coordinate. -/
theorem rigidity_pullback_normal_derivative (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr)
    (hψ : ∀ z ∈ exteriorDisk, b.ψ (F.φ z) = Real.log ‖z‖) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      b.normalDerivative (coord.s t) = (rigidityBoundarySpeed tr t)⁻¹ := by
  obtain ⟨u, hu, P, hP, hPeq, hprod, _⟩ := rigidity_positive_gradient b.domain F
  have hagree : EqOn u b.ψ b.domain.exterior := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := F.bijective.surjOn hw
    exact (hu z hz).trans (hψ z hz).symm
  have heq : EqOn P (pohozaevComplexPartial b.ψ) b.domain.exterior := by
    intro w hw
    have he : u =ᶠ[𝓝 w] b.ψ := by
      filter_upwards [b.domain.exterior_isOpen.mem_nhds hw] with z hz
      exact hagree hz
    rw [hPeq hw]
    simp only [pohozaevComplexPartial, he.fderiv_eq (𝕜 := ℝ)]
  obtain ⟨ρ, hρ, -, hout⟩ := b.domain.pohozaev_tangent_disks
  have hlim := b.pohozaev_offset_partial_trace hρ hout
  have htrace : ∀ᵐ s ∂(volume : Measure ℝ),
      P (b.domain.curve s) = (b.normalDerivative s : ℂ) * star (b.domain.normal s) := by
    filter_upwards [hlim] with s hs
    have hp : b.domain.curve s ∈ closure b.domain.exterior := by
      rw [JordanInterior.exterior, closure_compl]
      apply b.domain.frontier_not_mem_interior_closure
      rw [b.domain.boundary_eq]
      exact mem_range_self s
    have hray : Filter.Tendsto (fun r => b.domain.pohozaevOffset r s)
        (𝓝[>] (0 : ℝ)) (𝓝[closure b.domain.exterior] (b.domain.curve s)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : Continuous (fun r => b.domain.pohozaevOffset r s) := by
          unfold JordanInterior.pohozaevOffset
          fun_prop
        simpa [JordanInterior.pohozaevOffset] using
          (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
      · filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
        exact subset_closure (b.domain.pohozaev_offset_exterior hout r hr s)
    apply tendsto_nhds_unique _ hs
    apply ((hP _ hp).tendsto.comp hray).congr'
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact heq (b.domain.pohozaev_offset_exterior hout r hr s)
  filter_upwards [rigidity_arc_ae coord htrace] with t ht
  have hn : b.domain.normal (coord.s t) * (rigidityBoundarySpeed tr t : ℂ) =
      hardyCirclePoint t * tr.G (rigidityRadialPoint 1 t) := by
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr
      ((rigidity_speed_regular tr).2 t).ne')).mp (coord.normal_eq t)
  have h := rigidity_product_on_circle tr P hP hprod t
  apply eq_inv_of_mul_eq_one_left
  apply Complex.ofReal_injective
  rw [mul_assoc, ← hn, ← coord.curve_eq t, ht, mul_assoc, ← mul_assoc (star _),
    Complex.star_def, Complex.conj_mul', b.domain.pohozaev_normal_norm,
    Complex.ofReal_one, one_pow, one_mul] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_one] using h

/-- The actual (unnormalized) reciprocal exterior derivative has the
normalized Laurent coefficients multiplied by the positive scale. -/
theorem rigidity_exterior_derivative_series {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F) :
    DiskSeries tr.G (fun n => (F.c : ℂ) * exteriorDerivativeCoeff F n) := by
  obtain ⟨Q, hQ, hderiv⟩ := exteriorDerivative_diskSeries F
  have hp : ∀ w ∈ unitDisk, w ≠ 0 → tr.G w = (F.c : ℂ) * Q w := by
    intro w hw hw0
    have hw1 : ‖w‖ < 1 := hw
    have hz : w⁻¹ ∈ exteriorDisk := by
      change 1 < ‖w⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).2 hw1
    simpa only [inv_inv] using (tr.G_eq w⁻¹ hz).trans (hderiv w⁻¹ hz)
  have hconn : IsPreconnected unitDisk := by
    have heq : unitDisk = Metric.ball (0 : ℂ) 1 := by
      ext z
      simp [unitDisk, Metric.mem_ball, dist_zero_right]
    rw [heq]
    exact (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
  have ha : AnalyticOnNhd ℂ (fun w => (F.c : ℂ) * Q w) unitDisk := by
    intro w hw
    exact analyticAt_const.mul (diskSeries_analytic hQ w hw)
  have hpoint : (1 / 2 : ℂ) ∈ unitDisk := by
    norm_num [unitDisk, norm_div]
  have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hevent : tr.G =ᶠ[𝓝 (1 / 2 : ℂ)] (fun w => (F.c : ℂ) * Q w) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hpoint,
      isOpen_ne.mem_nhds hne] with w hw hw0
    exact hp w hw hw0
  have heq := tr.G_analytic.eqOn_of_preconnected_of_eventuallyEq ha hconn hpoint hevent
  intro w hw
  have hs := (hQ w hw).mul_left (F.c : ℂ)
  simpa only [mul_assoc, ← heq hw] using hs

end RigidityBubbles
