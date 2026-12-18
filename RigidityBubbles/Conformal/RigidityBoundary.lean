module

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

open Set MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The real average over a full positive angular period. -/
def rigidityAngleMean (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi), f t) / (2 * Real.pi)

/-- Disk points at inverse angle for the positive exterior boundary coordinate. -/
def rigidityRadialPoint (r t : ℝ) : ℂ :=
  (r : ℂ) * hardyCirclePoint (-t)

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

#print axioms rigidity_reciprocal_derivative_interior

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

#print axioms rigidity_product_on_circle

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
  have hp : Continuous (rigidityRadialPoint 1) := by
    unfold rigidityRadialPoint hardyCirclePoint
    fun_prop
  have hm : ∀ t, rigidityRadialPoint 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro t
    simp [Metric.mem_closedBall, dist_zero_right, rigidityRadialPoint,
      hardyCirclePoint, -Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  exact ⟨(tr.G_continuous.comp_continuous hp hm).norm,
    fun t => norm_pos_iff.mpr (tr.G_nonzero _ (hm t))⟩

open Filter in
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

#print axioms rigidity_angular_trace_deriv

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

/-- A zero-boundary harmonic function bounded above at infinity is nonpositive.
Compare arbitrarily large multiples with a logarithmically growing potential. -/
private theorem exterior_nonpos_of_bounded (D : JordanInterior) (v u : ℂ → ℝ)
    (hv : Continuous v) (hu : Continuous u)
    (hhv : InnerProductSpace.HarmonicOnNhd v D.exterior)
    (hhu : InnerProductSpace.HarmonicOnNhd u D.exterior)
    (hzv : ∀ w ∉ D.exterior, v w = 0) (hzu : ∀ w ∉ D.exterior, u w = 0)
    (hb : ∃ C R : ℝ, ∀ w ∈ D.exterior, R ≤ ‖w‖ → v w ≤ C)
    (hg : ∃ C R : ℝ, ∀ w ∈ D.exterior, R ≤ ‖w‖ → |u w - Real.log ‖w‖| ≤ C)
    (z : ℂ) (hz : z ∈ D.exterior) : v z ≤ 0 := by
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (u z / v z)
  have hn' := (div_lt_iff₀ hp).mp hn
  obtain ⟨B, S, hB⟩ := hb
  obtain ⟨C, T, hC⟩ := hg
  let R := max (‖z‖ + 1) (max (max S T) (Real.exp (n * B + C)))
  let U := D.exterior ∩ Metric.ball (0 : ℂ) R
  have hopen : IsOpen U := D.exterior_isOpen.inter Metric.isOpen_ball
  have hbounded : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
  have hzU : z ∈ U := by
    refine ⟨hz, Metric.mem_ball.mpr ?_⟩
    rw [dist_zero_right]
    exact lt_of_lt_of_le (by linarith : ‖z‖ < ‖z‖ + 1) (le_max_left _ _)
  have hh : InnerProductSpace.HarmonicOnNhd ((n : ℝ) • v - u) U :=
    fun w hw => (hhv.const_smul.sub hhu) w hw.1
  have hc : Continuous ((n : ℝ) • v - u) := (continuous_const.smul hv).sub hu
  have hf : ∀ w ∈ frontier U, ((n : ℝ) • v - u) w ≤ 0 := by
    intro w hw
    change (n : ℝ) * v w - u w ≤ 0
    by_cases he : w ∈ D.exterior
    · have hr : R ≤ ‖w‖ := by
        have hnmem := (show w ∉ U from (hopen.frontier_eq ▸ hw : w ∈ closure U \ U).2)
        by_contra! h
        exact hnmem ⟨he, by simpa [Metric.mem_ball, dist_zero_right] using h⟩
      obtain ⟨_, hr⟩ := max_le_iff.mp hr
      obtain ⟨hr, hlarge⟩ := max_le_iff.mp hr
      obtain ⟨hs, ht⟩ := max_le_iff.mp hr
      have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlarge)).mpr hlarge
      have hvw := mul_le_mul_of_nonneg_left (hB w he hs) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith [(abs_le.mp (hC w he ht)).1]
    · rw [hzv w he, hzu w he, mul_zero, sub_zero]
  exact (not_le_of_gt hn') (sub_nonpos.mp
    (pohozaev_harmonic_nonpos_of_frontier hopen hbounded hc.continuousOn hh hf hzU))

/-- The zero-trace stream function in the exterior disk is the logarithmic
potential with zero boundary value. The conclusion is only on the open exterior. -/
theorem rigidity_pullback_potential (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} (_tr : RigidityExteriorTrace b.domain F) :
    ∀ z ∈ exteriorDisk, b.ψ (F.φ z) = Real.log ‖z‖ := by
  obtain ⟨J, u, _, hleft, _, hu, hhu, hlog, hzero, hg⟩ :=
    rigidity_exterior_inverse_log_potential b.domain F
  let f := b.domain.exterior.indicator b.ψ
  have hf : Continuous f := b.pohozaev_zero_extension_continuous
  have hhf : InnerProductSpace.HarmonicOnNhd f b.domain.exterior := by
    intro w hw
    have he : f =ᶠ[𝓝 w] b.ψ := by
      filter_upwards [b.domain.exterior_isOpen.mem_nhds hw] with x hx
      exact indicator_of_mem hx b.ψ
    exact (InnerProductSpace.harmonicAt_congr_nhds he).mpr (b.harmonicAt_exterior hw)
  have hz : ∀ w ∉ b.domain.exterior, f w = 0 := fun _ hw => indicator_of_notMem hw _
  obtain ⟨B, S, hB⟩ := b.infinity
  obtain ⟨C, T, hC⟩ := hg
  have hb (w : ℂ) (hw : w ∈ b.domain.exterior) (hr : max S T ≤ ‖w‖) :
      f w - u w ≤ B + C ∧ u w - f w ≤ B + C := by
    rw [show f w = b.ψ w from indicator_of_mem hw _]
    obtain ⟨hs, ht⟩ := max_le_iff.mp hr
    constructor <;> linarith [abs_le.mp (hB w hw hs), abs_le.mp (hC w hw ht)]
  intro z hz'
  have hw : F.φ z ∈ b.domain.exterior := F.bijective.mapsTo hz'
  have h₁ := exterior_nonpos_of_bounded b.domain (f - u) u (hf.sub hu) hu (hhf.sub hhu) hhu
    (fun w h => by simp [hz w h, hzero w h]) hzero
    ⟨B + C, max S T, fun w h hr => (hb w h hr).1⟩ ⟨C, T, hC⟩ _ hw
  have h₂ := exterior_nonpos_of_bounded b.domain (u - f) u (hu.sub hf) hu (hhu.sub hhf) hhu
    (fun w h => by simp [hz w h, hzero w h]) hzero
    ⟨B + C, max S T, fun w h hr => (hb w h hr).2⟩ ⟨C, T, hC⟩ _ hw
  have heq : f (F.φ z) = u (F.φ z) := le_antisymm (sub_nonpos.mp h₁) (sub_nonpos.mp h₂)
  rwa [show f (F.φ z) = b.ψ (F.φ z) from indicator_of_mem hw _, (hlog _ hw).1, hleft z hz'] at heq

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
  obtain ⟨ρ, hρ, hin, hout⟩ := b.domain.pohozaev_tangent_disks
  have hlim := b.pohozaev_offset_partial_trace hρ hout
    (b.pohozaev_log_barrier hρ hin) pohozaev_halfPlane_deriv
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

/-- The real conformal factor in the support-weighted normal flux after
changing from arc length to angle. -/
def rigidityBoundaryFluxWeight {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) (t : ℝ) : ℝ :=
  (tr.Φ (hardyCirclePoint t) /
    (hardyCirclePoint t * tr.G (rigidityRadialPoint 1 t))).re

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

/-- The holomorphic function obtained by removing the pole of the exterior
position and dividing by the reciprocal derivative has value one at zero. -/
theorem rigidity_conformal_flux_mean {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F) :
    rigidityAngleMean (rigidityBoundaryFluxWeight tr) = 1 := by
  classical
  obtain ⟨R, hR, _, hr⟩ := F.exists_analytic_laurent_regular_part
  have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast F.positive.ne'
  have hG0 : tr.G 0 = (F.c : ℂ) := by
    have h0 := rigidity_exterior_derivative_series tr 0 (by simp [unitDisk])
    have hs := hasSum_single (f := fun n => (F.c : ℂ) * exteriorDerivativeCoeff F n *
      (0 : ℂ) ^ n) 0 (by intro n hn; simp [hn])
    simpa [exteriorDerivativeCoeff] using h0.unique hs
  let A := fun z : ℂ => if z = 0 then (F.c : ℂ) else z * tr.Φ z⁻¹
  let B := fun z : ℂ => (F.c : ℂ) * (1 + z * R z)
  have hab : EqOn A B unitDisk := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [A, B, hz0]
    have hi : z⁻¹ ∈ exteriorDisk := by
      change 1 < ‖z⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
    have he := hr z⁻¹ hi
    rw [inv_inv] at he
    simp only [A, B, ite_eq_right hz0, tr.Φ_eq hi, he]
    field_simp
    ring
  have ha : AnalyticOnNhd ℂ A unitDisk := by
    have hopen : IsOpen unitDisk := isOpen_lt continuous_norm continuous_const
    intro z hz
    have hba : AnalyticAt ℂ B z :=
      analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul (hR z hz)))
    apply hba.congr
    filter_upwards [hopen.mem_nhds hz] with w hw using (hab hw).symm
  have hAc : ContinuousOn A (Metric.closedBall (0 : ℂ) 1) := by
    let K := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | z ≠ 0}
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) K :=
      continuousOn_id.inv₀ (fun _ hz => hz.2)
    have hmap : MapsTo (fun z : ℂ => z⁻¹) K {z | 1 ≤ ‖z‖} := by
      intro z hz
      change 1 ≤ ‖z⁻¹‖
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hz.2)).mpr (mem_closedBall_zero_iff.mp hz.1)
    have hK : ContinuousOn A K := by
      apply (continuousOn_id.mul (tr.Φ_continuous.comp' hi hmap)).congr
      intro z hz
      exact ite_eq_right hz.2
    intro z hz
    by_cases hz0 : z = 0
    · exact (ha z (by simp [unitDisk, hz0])).continuousAt.continuousWithinAt
    exact (continuousWithinAt_inter (isOpen_ne.mem_nhds hz0)).mp (hK z ⟨hz, hz0⟩)
  let f := fun z => A z / tr.G z
  have hf : AnalyticOnNhd ℂ f unitDisk := by
    intro z hz
    exact (ha z hz).div (tr.G_analytic z hz) (tr.G_nonzero z
      (mem_closedBall_zero_iff.mpr (le_of_lt hz)))
  have hfc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1) :=
    hAc.div tr.G_continuous tr.G_nonzero
  have hf0 : f 0 = 1 := by simp [f, A, hG0, hc]
  have heq : rigidityBoundaryFluxWeight tr =
      fun t => (f (hardyCirclePoint t)⁻¹).re := by
    funext t
    have ht : hardyCirclePoint (-t) = (hardyCirclePoint t)⁻¹ := by
      rw [hardyCirclePoint, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hardyCirclePoint]
    have hn : hardyCirclePoint t ≠ 0 := Complex.exp_ne_zero _
    unfold rigidityBoundaryFluxWeight rigidityRadialPoint
    simp only [f, A, ite_eq_right (inv_ne_zero hn), inv_inv, Complex.ofReal_one, one_mul, ht]
    rw [div_mul_eq_div_div, div_eq_inv_mul (tr.Φ _)]
  rw [heq]
  unfold rigidityAngleMean
  have hm : Real.circleAverage f 0 1 = f 0 := by
    apply DiffContOnCl.circleAverage
    rw [abs_one]
    refine ⟨?_, hfc.mono Metric.closure_ball_subset_closedBall⟩
    simpa [unitDisk, Metric.ball, dist_zero_right] using hf.differentiableOn
  have hi : CircleIntegrable f 0 1 :=
    (hfc.mono Metric.sphere_subset_closedBall).circleIntegrable zero_le_one
  have hreal := (Real.circleAverage_zero_one_congr_inv (f := Complex.reCLM ∘ f)).trans
    (Complex.reCLM.circleAverage_comp_comm hi)
  rw [hm, hf0] at hreal
  rw [div_eq_mul_inv, mul_comm]
  simpa only [Real.circleAverage, smul_eq_mul, Function.comp_apply, circleMap, zero_add,
    Complex.ofReal_one, one_mul, hardyCirclePoint, Complex.reCLM_apply, Complex.one_re] using hreal

/-- The support-weighted normal flux has the real-part expression in angular
coordinates. Its original arc-length integrand is integrable. -/
theorem rigidity_flux_change_of_variables (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr)
    (_hq : ∀ᵐ t ∂(volume : Measure ℝ),
      b.normalDerivative (coord.s t) = (rigidityBoundarySpeed tr t)⁻¹) :
    IntervalIntegrable (fun s =>
      planarDot (b.domain.curve s) (b.domain.normal s) * (b.normalDerivative s)^2)
      volume 0 b.domain.length ∧
    boundaryFluxIntegral b =
      (2 * Real.pi) * rigidityAngleMean (rigidityBoundaryFluxWeight tr) := by
  have hflux := pohozaev_identity b
  rw [rigidity_conformal_flux_mean tr, mul_one]
  refine ⟨?_, hflux⟩
  by_contra h
  unfold boundaryFluxIntegral boundaryIntegral at hflux
  rw [intervalIntegral.integral_undef h] at hflux
  exact Real.two_pi_pos.ne hflux

/-- Integrating the jump against the support function determines the pressure
from the normalized support flux and the two Minkowski identities. -/
theorem rigidity_pressure_of_flux (b : BubbleSolution)
    (hIntegrable : IntervalIntegrable (fun s =>
      planarDot (b.domain.curve s) (b.domain.normal s) * (b.normalDerivative s)^2)
      volume 0 b.domain.length)
    (hflux : boundaryFluxIntegral b = 2 * Real.pi) :
    b.pressure = b.domain.length / (2 * Real.pi) - b.weber / 2 := by
  let S := fun t => planarDot (b.domain.curve t) (b.domain.normal t)
  obtain ⟨ha, hk⟩ := minkowski_identities b
  unfold boundaryIntegral at ha hk
  unfold boundaryFluxIntegral boundaryIntegral at hflux
  have hs : IntervalIntegrable S volume 0 b.domain.length := by
    by_contra h
    exact Real.two_pi_pos.ne (by rw [← ha]; exact (intervalIntegral.integral_undef h).symm)
  have heq : b.domain.length = b.pressure * (2 * Real.pi) + b.weber / 2 * (2 * Real.pi) := by
    calc
      b.domain.length = ∫ t in 0..b.domain.length, b.curvature t * S t := hk.symm
      _ = ∫ t in 0..b.domain.length,
          b.pressure * S t + b.weber / 2 * (S t * b.normalDerivative t ^ 2) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [b.jump_ae] with t ht _
        rw [← ht]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hs.const_mul _) (hIntegrable.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [show (∫ t in 0..b.domain.length, S t) = 2 * Real.pi from ha, hflux]
  have hdiv : b.pressure + b.weber / 2 = b.domain.length / (2 * Real.pi) :=
    (eq_div_iff Real.two_pi_pos.ne').mpr (by rw [add_mul]; exact heq.symm)
  linarith

end RigidityBubbles

#print axioms RigidityBubbles.rigidity_exterior_trace_exists
#print axioms RigidityBubbles.rigidity_arc_coordinate_exists
#print axioms RigidityBubbles.rigidity_arc_speed_mean
#print axioms RigidityBubbles.rigidity_arc_ae
#print axioms RigidityBubbles.rigidity_pullback_potential
#print axioms RigidityBubbles.rigidity_pullback_normal_derivative
#print axioms RigidityBubbles.rigidity_flux_change_of_variables
#print axioms RigidityBubbles.rigidity_conformal_flux_mean
#print axioms RigidityBubbles.rigidity_pressure_of_flux
