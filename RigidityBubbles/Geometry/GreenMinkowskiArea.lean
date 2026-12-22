module

public import RigidityBubbles.Geometry.GreenOrientationBridge
public import RigidityBubbles.Geometry.Integrals
public import RigidityBubbles.Geometry.Green.Curve.Jordan.SignedArea
public import RigidityBubbles.Geometry.Winding.Statement
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Separation
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Orientation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength
public import Mathlib.Analysis.ConstantSpeed
public import RigidityBubbles.Geometry.Winding.StieltjesDensity
public import RigidityBubbles.Geometry.Green.Curve.Area
public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Continuous
public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.DensityIntegration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The C¹ boundary and Green's signed-area functional. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RigidityBubbles

/-- The Green curve coordinates agree with the real and imaginary parts. -/
theorem JordanInterior.greenCurve_coordinates (D : JordanInterior) (t : ℝ) :
    D.greenCurve t 0 = (D.curve t).re ∧ D.greenCurve t 1 = (D.curve t).im := by
  have h := planeComplex_greenPlaneHomeomorph (D.curve t)
  constructor
  · simpa [JordanInterior.greenCurve, Function.comp_def] using congrArg Complex.re h
  · simpa [JordanInterior.greenCurve, Function.comp_def] using congrArg Complex.im h

/-- Each real coordinate of the Green curve is continuously differentiable. -/
theorem JordanInterior.greenCurve_coordinate_C1 (D : JordanInterior) (i : Fin 2) :
    ContDiff ℝ 1 (fun t ↦ D.greenCurve t i) := by
  fin_cases i
  · have he : (fun t ↦ D.greenCurve t 0) = fun t ↦ (D.curve t).re :=
      funext (fun t ↦ (D.greenCurve_coordinates t).1)
    change ContDiff ℝ 1 (fun t ↦ D.greenCurve t (0 : Fin 2))
    rw [he]
    exact Complex.reCLM.contDiff.comp D.curve_C1
  · have he : (fun t ↦ D.greenCurve t 1) = fun t ↦ (D.curve t).im :=
      funext (fun t ↦ (D.greenCurve_coordinates t).2)
    change ContDiff ℝ 1 (fun t ↦ D.greenCurve t (1 : Fin 2))
    rw [he]
    exact Complex.imCLM.contDiff.comp D.curve_C1

/-- Each real coordinate is absolutely continuous over one period. -/
theorem JordanInterior.greenCurve_coordinate_ac (D : JordanInterior) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t ↦ D.greenCurve t i) 0 D.length :=
  (D.greenCurve_coordinate_C1 i).contDiffOn.absolutelyContinuousOnInterval

/-- The transported closed-period curve as a continuous bounded-variation path. -/
def JordanInterior.greenBVPath (D : JordanInterior) : Green.ContinuousBVPaths 0 D.length := by
  refine ⟨D.greenPeriod, D.greenPeriod_closed.1, ?_⟩
  intro i
  have hb : BoundedVariationOn (fun t ↦ D.greenCurve t i) (Icc 0 D.length) := by
    simpa [uIcc_of_le D.length_pos.le] using (D.greenCurve_coordinate_ac i).boundedVariationOn
  change BoundedVariationOn ((fun t ↦ D.greenCurve t i) ∘ Subtype.val) univ
  exact ne_top_of_le_ne_top hb (eVariationOn.comp_le_of_monotoneOn
    (fun t ↦ D.greenCurve t i) Subtype.val (fun _ _ _ _ hst ↦ hst)
    (fun t _ ↦ t.property))

/-- Green's signed area is the area of the bounded component for the model curve. -/
theorem JordanInterior.green_signedArea_eq (D : JordanInterior) :
    Green.curveAreaFunctional D.greenBVPath =
      Green.ClassicalResults.area (greenPlaneHomeomorph '' D.interior) := by
  have h := Green.curveArea_eq_jordanInterior_area 0 D.length D.length_pos.le
    (greenPlaneHomeomorph '' frontier D.interior) D.greenBVPath D.green_positive_orientation
  rw [← D.greenInterior_eq] at h
  exact h

/-- The right-normal support function is the coordinate determinant. -/
theorem JordanInterior.support_eq_coordinate_determinant (D : JordanInterior) (t : ℝ) :
    planarDot (D.curve t) (D.normal t) =
      (D.curve t).re * (deriv D.curve t).im -
        (D.curve t).im * (deriv D.curve t).re := by
  simp only [planarDot, JordanInterior.normal, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- A Green coordinate has its ordinary coordinate derivative as Stieltjes density. -/
theorem JordanInterior.green_stieltjes_coordinate (D : JordanInterior) (i j : Fin 2) :
    Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath i)
      (fun t ↦ D.greenCurve t j) univ =
      ∫ t in (0 : ℝ)..D.length,
        D.greenCurve t j * deriv (fun s ↦ D.greenCurve s i) t := by
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ D.greenCurve t i) 0 D.length :=
    D.greenCurve_coordinate_ac i
  have hd := Winding.hasIntervalStieltjesDensity_of_absolutelyContinuous D.length_pos.le
    (Green.continuousBVCoordinate D.greenBVPath i)
    (fun t ↦ D.greenCurve t i) (fun _ ↦ rfl) hac
  have hq : Continuous (fun t : Icc (0 : ℝ) D.length ↦ D.greenCurve t j) :=
    (PiLp.continuous_apply 2 _ j).comp D.greenBVPath.property.1
  rw [Green.intervalStieltjesIntegral_eq_integral_mul_of_density _ hd hq univ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have hsub := integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) D.length)
    measurableSet_Icc (f := fun t : ℝ ↦ D.greenCurve t j *
      deriv (fun s ↦ D.greenCurve s i) t)
  calc
    _ = ∫ t in Icc (0 : ℝ) D.length,
        D.greenCurve t j * deriv (fun s ↦ D.greenCurve s i) t := hsub
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le D.length_pos.le]

/-- The Green signed area is half the ordinary coordinate line integral. -/
theorem JordanInterior.green_signedArea_eq_coordinate_integral (D : JordanInterior) :
    Green.curveAreaFunctional D.greenBVPath =
      (∫ t in (0 : ℝ)..D.length,
        D.greenCurve t 0 * deriv (fun s ↦ D.greenCurve s 1) t -
        D.greenCurve t 1 * deriv (fun s ↦ D.greenCurve s 0) t) / 2 := by
  have hac (i : Fin 2) : AbsolutelyContinuousOnInterval (fun t ↦ D.greenCurve t i) 0 D.length :=
    D.greenCurve_coordinate_ac i
  have hint (i j : Fin 2) : IntervalIntegrable
      (fun t ↦ D.greenCurve t j * deriv (fun s ↦ D.greenCurve s i) t) volume 0 D.length :=
    (hac i).intervalIntegrable_deriv.continuousOn_mul (hac j).continuousOn
  unfold Green.curveAreaFunctional
  change (Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath 1)
      (fun t ↦ D.greenCurve t 0) univ -
    Green.intervalStieltjesIntegral (Green.continuousBVCoordinate D.greenBVPath 0)
      (fun t ↦ D.greenCurve t 1) univ) / 2 = _
  rw [D.green_stieltjes_coordinate 1 0, D.green_stieltjes_coordinate 0 1,
    intervalIntegral.integral_sub (hint 1 0) (hint 0 1)]

/-- The Green coordinate velocities agree with the real and imaginary tangent. -/
theorem JordanInterior.greenCurve_coordinate_derivatives (D : JordanInterior) (t : ℝ) :
    deriv (fun s ↦ D.greenCurve s 0) t = (deriv D.curve t).re ∧
    deriv (fun s ↦ D.greenCurve s 1) t = (deriv D.curve t).im := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
    (D.greenCurve_hasDerivAt t)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
    (D.greenCurve_hasDerivAt t)
  have hp := Winding.planeComplex.apply_symm_apply (deriv D.curve t)
  constructor
  · have hp0 : (Winding.planeComplex.symm (deriv D.curve t)) 0 =
        (deriv D.curve t).re := by
      calc
        _ = (Winding.planeComplex (Winding.planeComplex.symm (deriv D.curve t))).re :=
          (Winding.planeComplex_re _).symm
        _ = _ := congrArg Complex.re hp
    have he : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ D.greenCurve) =
        (fun s ↦ D.greenCurve s 0) := rfl
    rw [← he]
    exact h0.deriv.trans hp0
  · have hp1 : (Winding.planeComplex.symm (deriv D.curve t)) 1 =
        (deriv D.curve t).im := by
      calc
        _ = (Winding.planeComplex (Winding.planeComplex.symm (deriv D.curve t))).im :=
          (Winding.planeComplex_im _).symm
        _ = _ := congrArg Complex.im hp
    have he : ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ D.greenCurve) =
        (fun s ↦ D.greenCurve s 1) := rfl
    rw [← he]
    exact h1.deriv.trans hp1

/-- Green's signed area is half the support-function boundary integral. -/
theorem JordanInterior.green_signedArea_eq_support (D : JordanInterior) :
    Green.curveAreaFunctional D.greenBVPath =
      boundaryIntegral D (fun t ↦ planarDot (D.curve t) (D.normal t)) / 2 := by
  rw [D.green_signedArea_eq_coordinate_integral]
  unfold boundaryIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change D.greenCurve t 0 * deriv (fun s ↦ D.greenCurve s 1) t -
    D.greenCurve t 1 * deriv (fun s ↦ D.greenCurve s 0) t =
      planarDot (D.curve t) (D.normal t)
  rw [D.support_eq_coordinate_determinant t,
    (D.greenCurve_coordinates t).1, (D.greenCurve_coordinates t).2,
    (D.greenCurve_coordinate_derivatives t).1, (D.greenCurve_coordinate_derivatives t).2]

/-- The coordinate isometry preserves planar area. -/
theorem JordanInterior.green_area_eq (D : JordanInterior) :
    Green.ClassicalResults.area (greenPlaneHomeomorph '' D.interior) =
      (volume D.interior).toReal := by
  have himage : greenPlaneHomeomorph '' D.interior =
      Winding.planeComplex ⁻¹' D.interior := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [planeComplex_greenPlaneHomeomorph]
      exact hz
    · intro hx
      refine ⟨Winding.planeComplex x, hx, ?_⟩
      rw [greenPlaneHomeomorph_eq_planeComplex_symm]
      exact Winding.planeComplex.symm_apply_apply x
  unfold Green.ClassicalResults.area
  rw [himage, Winding.planeComplex.measurePreserving.measure_preimage D.interior_open.measurableSet.nullMeasurableSet]

/-- The area form of the Minkowski identity for the model Jordan domain. -/
theorem JordanInterior.minkowski_area_identity (D : JordanInterior) :
    boundaryIntegral D (fun t ↦ planarDot (D.curve t) (D.normal t)) =
      2 * (volume D.interior).toReal := by
  have h := D.green_signedArea_eq
  rw [D.green_signedArea_eq_support, D.green_area_eq] at h
  linarith

end RigidityBubbles
