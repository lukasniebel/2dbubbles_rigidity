module

public import RigidityBubbles.Geometry.Isoperimetric
public import RigidityBubbles.Geometry.GreenMinkowskiArea
public import RigidityBubbles.Main

/-!
# Isoperimetric inequality for Jordan domains

The sharp area bound and its equality case used in Proposition 2.1 follow
by applying the planar loop estimates to the normalized Green curve.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace RigidityBubbles

/-- The area of the domain is the signed coordinate integral of its positively
oriented boundary. -/
theorem JordanInterior.area_eq_green_coordinate_integral (D : JordanInterior) :
    (volume D.interior).toReal =
      (∫ t in (0 : ℝ)..D.length,
        D.greenCurve t 0 * deriv (fun s ↦ D.greenCurve s 1) t -
        D.greenCurve t 1 * deriv (fun s ↦ D.greenCurve s 0) t) / 2 := by
  rw [← D.green_area_eq, ← D.green_signedArea_eq,
    D.green_signedArea_eq_coordinate_integral]

/-- The normalized boundary parametrisation is continuously differentiable. -/
theorem JordanInterior.normalized_greenCurve_C1 (D : JordanInterior) :
    ContDiff ℝ 1 (fun t : ℝ ↦ D.greenCurve (D.length * t)) := by
  exact D.greenCurve_C1.comp (contDiff_const.mul contDiff_id)

/-- The normalized boundary parametrisation has equal endpoints. -/
theorem JordanInterior.normalized_greenCurve_closed (D : JordanInterior) :
    D.greenCurve (D.length * (0 : ℝ)) = D.greenCurve (D.length * 1) := by
  simpa using D.greenCurve_period.symm

/-- The Green boundary reparametrized from its arc-length period to period one. -/
def JordanInterior.normalizedGreenCurve (D : JordanInterior) : ℝ → Winding.Plane :=
  fun t ↦ D.greenCurve (D.length * t)

/-- The normalized tangent is the original Green tangent multiplied by the period. -/
theorem JordanInterior.normalizedGreenCurve_hasDerivAt (D : JordanInterior) (t : ℝ) :
    HasDerivAt D.normalizedGreenCurve (D.length • deriv D.greenCurve (D.length * t)) t := by
  have hg := D.greenCurve_hasDerivAt (D.length * t)
  have hd : HasDerivAt D.greenCurve (deriv D.greenCurve (D.length * t))
      (D.length * t) := by simpa only [hg.deriv] using hg
  with_unfolding_all exact hd.scomp t (hasDerivAt_const_mul D.length)

/-- The normalized boundary is an absolutely continuous loop with square-integrable tangent. -/
theorem JordanInterior.normalizedGreenCurve_isACLoop (D : JordanInterior) :
    Winding.ACLoop D.normalizedGreenCurve := by
  refine ⟨?_, ?_, ?_⟩
  · exact D.normalized_greenCurve_C1.contDiffOn.absolutelyContinuousOnInterval
  · exact D.normalized_greenCurve_closed
  · have hc : ContinuousOn (deriv D.normalizedGreenCurve) (Icc (0 : ℝ) 1) :=
      D.normalized_greenCurve_C1.continuous_deriv_one.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- The energy over the normalized period is the squared boundary length. -/
theorem JordanInterior.normalizedGreenCurve_energy (D : JordanInterior) :
    Winding.loopEnergy D.normalizedGreenCurve = D.length ^ 2 := by
  have hs (t : ℝ) : ‖deriv D.normalizedGreenCurve t‖ = D.length := by
    rw [(D.normalizedGreenCurve_hasDerivAt t).deriv,
      (D.greenCurve_hasDerivAt (D.length * t)).deriv, norm_smul,
      Winding.planeComplex.symm.norm_map, D.unit_speed, mul_one,
      Real.norm_eq_abs, abs_of_pos D.length_pos]
  simp only [Winding.loopEnergy, hs, intervalIntegral.integral_const, sub_zero,
    one_smul]

/-- The signed-area integrand gains the Jacobian of the change from arc length. -/
theorem JordanInterior.normalizedGreenCurve_determinant (D : JordanInterior) (t : ℝ) :
    Winding.determinant (D.normalizedGreenCurve t) (deriv D.normalizedGreenCurve t) =
      D.length *
        (D.greenCurve (D.length * t) 0 *
            deriv (fun s ↦ D.greenCurve s 1) (D.length * t) -
          D.greenCurve (D.length * t) 1 *
            deriv (fun s ↦ D.greenCurve s 0) (D.length * t)) := by
  have hcoord (i : Fin 2) (s : ℝ) :
      deriv (fun u ↦ D.greenCurve u i) s = deriv D.greenCurve s i := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
      (D.greenCurve_hasDerivAt s)
    have he : ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ D.greenCurve) =
        (fun u ↦ D.greenCurve u i) := rfl
    rw [← he, (D.greenCurve_hasDerivAt s).deriv]
    exact hp.deriv
  rw [(D.normalizedGreenCurve_hasDerivAt t).deriv]
  simp only [Winding.determinant, JordanInterior.normalizedGreenCurve,
    PiLp.smul_apply, smul_eq_mul, hcoord]
  ring

/-- The signed area of the normalized boundary is the Lebesgue area of the domain. -/
theorem JordanInterior.normalizedGreenCurve_signedArea (D : JordanInterior) :
    Winding.signedBoundaryArea D.normalizedGreenCurve = (volume D.interior).toReal := by
  let F : ℝ → ℝ := fun s ↦
    D.greenCurve s 0 * deriv (fun u ↦ D.greenCurve u 1) s -
      D.greenCurve s 1 * deriv (fun u ↦ D.greenCurve u 0) s
  have hsub : D.length * (∫ t in (0 : ℝ)..1, F (D.length * t)) =
      ∫ s in (0 : ℝ)..D.length, F s := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left F D.length (a := 0) (b := 1))
  rw [D.area_eq_green_coordinate_integral]
  unfold Winding.signedBoundaryArea
  congr 1
  calc
    (∫ t in (0 : ℝ)..1,
        Winding.determinant (D.normalizedGreenCurve t)
          (deriv D.normalizedGreenCurve t)) =
        ∫ t in (0 : ℝ)..1, D.length * F (D.length * t) := by
            apply intervalIntegral.integral_congr
            intro t ht
            exact D.normalizedGreenCurve_determinant t
    _ = D.length * (∫ t in (0 : ℝ)..1, F (D.length * t)) :=
      intervalIntegral.integral_const_mul _ _
    _ = ∫ s in (0 : ℝ)..D.length, F s := hsub

/-- The normalized boundary takes distinct values on one period. -/
theorem JordanInterior.normalizedGreenCurve_nonconstant (D : JordanInterior) :
    ∃ t ∈ Icc (0 : ℝ) 1, D.normalizedGreenCurve t ≠ D.normalizedGreenCurve 0 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro h
  have hp := D.length_pos
  have hleft : D.length * (1 / 2 : ℝ) ∈ Ico (0 : ℝ) D.length := by
    constructor <;> nlinarith
  have hright : D.length * (0 : ℝ) ∈ Ico (0 : ℝ) D.length := by
    constructor <;> nlinarith
  have heq := D.greenCurve_injOn hleft hright h
  nlinarith

/-- The image of one normalized period maps back to the entire complex boundary. -/
theorem JordanInterior.normalizedGreenCurve_image (D : JordanInterior) :
    Winding.planeComplex '' (D.normalizedGreenCurve '' Icc (0 : ℝ) 1) = Set.range D.curve := by
  have hscale : (fun t : ℝ ↦ D.length * t) '' Icc 0 1 = Icc 0 D.length := by
    simpa using (continuous_const.mul continuous_id).continuousOn.image_Icc_of_monotoneOn
      (by norm_num : (0 : ℝ) ≤ 1)
      (fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left hxy D.length_pos.le)
  have hfun : Winding.planeComplex ∘ D.normalizedGreenCurve =
      D.curve ∘ (fun t : ℝ ↦ D.length * t) := by
    funext t
    exact planeComplex_greenPlaneHomeomorph (D.curve (D.length * t))
  have hp : Function.Periodic D.curve D.length := D.periodic
  rw [← Set.image_comp, hfun, Set.image_comp, hscale]
  simpa using hp.image_Icc D.length_pos 0

/-- The sharp isoperimetric inequality for the modeled Jordan domains. -/
theorem JordanInterior.area_le_length_sq (D : JordanInterior) :
    4 * Real.pi * (volume D.interior).toReal ≤ D.length ^ 2 := by
  have h := Winding.ACLoop.signedArea_le_energy D.normalizedGreenCurve_isACLoop 1 (by norm_num)
  simpa only [D.normalizedGreenCurve_signedArea, D.normalizedGreenCurve_energy, mul_one] using h

/-- Equality in the isoperimetric inequality forces the boundary to be a circle. -/
theorem JordanInterior.circle_of_area_equality (D : JordanInterior)
    (heq : 4 * Real.pi * (volume D.interior).toReal = D.length ^ 2) :
    IsCircle (Set.range D.curve) := by
  have h : Winding.loopEnergy D.normalizedGreenCurve =
      4 * Real.pi * (1 : ℝ) * Winding.signedBoundaryArea D.normalizedGreenCurve := by
    simpa only [D.normalizedGreenCurve_energy, D.normalizedGreenCurve_signedArea,
      mul_one] using heq.symm
  obtain ⟨c, r, hr, hcircle⟩ := Winding.ACLoop.circle_of_signedArea_equality
    D.normalizedGreenCurve_isACLoop D.normalizedGreenCurve_nonconstant 1 (by norm_num) h
  refine ⟨Winding.planeComplex c, r, hr, ?_⟩
  calc
    Set.range D.curve = Winding.planeComplex '' (D.normalizedGreenCurve '' Icc (0 : ℝ) 1) :=
      D.normalizedGreenCurve_image.symm
    _ = Winding.planeComplex '' Metric.sphere c r := by rw [hcircle]
    _ = Metric.sphere (Winding.planeComplex c) r := Winding.planeComplex.image_sphere c r

/-- A noncircular solution has length strictly greater than `2π`, by the sharp
isoperimetric inequality with its equality case and the area `π`. -/
theorem BubbleSolution.two_pi_lt_length (b : BubbleSolution)
    (hnc : ¬ IsCircle (Set.range b.domain.curve)) : 2 * Real.pi < b.domain.length := by
  have harea : (volume b.domain.interior).toReal = Real.pi := by
    have h := congrArg ENNReal.toReal b.area
    simpa [planarArea, ENNReal.toReal_ofReal Real.pi_pos.le] using h
  have hle := b.domain.area_le_length_sq
  rw [harea] at hle
  have hne : 4 * Real.pi * Real.pi ≠ b.domain.length ^ 2 := by
    intro heq
    exact hnc (b.domain.circle_of_area_equality (by rwa [harea]))
  have hstrict : 4 * Real.pi * Real.pi < b.domain.length ^ 2 := lt_of_le_of_ne hle hne
  nlinarith [Real.pi_pos, b.domain.length_pos]

end RigidityBubbles
