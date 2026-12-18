module
public import RigidityBubbles.Variational.PerimeterCapacity
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength

/-! # Perimeter and Hausdorff length of filled rectifiable Jordan sets

This supplies the boundary length identification in Lemma 5.3
(`lem:perimeter-hardy`). We split the conformal trace into two simple
arcs, compare their Hausdorff lengths with their variations, and use the
integrable boundary velocity to recover the distributional perimeter.
`FilledRectifiableJordanSet.deGiorgiPerimeter_eq_hausdorffMeasure` removes
the centering hypothesis by translation. No area normalization is needed.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory MeasureTheory.Measure

namespace RigidityBubbles

/-- The planar arc-length theorem in complex coordinates. -/
theorem hausdorffMeasure_complex_arc {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hv : BoundedVariationOn γ (Icc a b)) :
    hausdorffMeasure 1 (γ '' Icc a b) = eVariationOn γ (Icc a b) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he : eVariationOn (e ∘ γ) (Icc a b) = eVariationOn γ (Icc a b) := by
    simp only [eVariationOn, Function.comp_apply, e.isometry.edist_eq]
  have hi' : InjOn (e ∘ γ) (Icc a b) := fun _ hx _ hy h => hi hx hy (e.injective h)
  have hv' : BoundedVariationOn (e ∘ γ) (Icc a b) := by
    unfold BoundedVariationOn
    rwa [he]
  have h := hausdorffMeasure_image_Icc_eq_eVariationOn (e ∘ γ) hab
    (e.continuous.comp_continuousOn hc) hi' hv'
  rw [image_comp, e.isometry.hausdorffMeasure_image (Or.inl zero_le_one), he] at h
  exact h

/-- The conformal trace has variation equal to the Hausdorff length of the frontier. -/
theorem exterior_boundary_hausdorffMeasure {E : Set ℂ} (hE : FilledRectifiableJordanSet E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (hb : BijOn Φ (Metric.sphere (0 : ℂ) 1) (frontier E)) :
    hausdorffMeasure 1 (frontier E) =
      eVariationOn (hardyExteriorCircle Φ 1) (Icc 0 (2 * Real.pi)) := by
  let γ := Φ ∘ circleMap 0 1
  have heq : hardyExteriorCircle Φ 1 = γ := by
    funext t
    simp [γ, hardyExteriorCircle, hardyCirclePoint, circleMap]
  have hc : Continuous γ := by
    apply hΦ.comp_continuous (by fun_prop)
    intro t
    simp
  have hv : BoundedVariationOn γ (Icc 0 (2 * Real.pi)) := by
    rw [← heq]
    exact (exterior_boundary_variation_finite hE hΦ hb).ne
  have hi : InjOn γ (Ioc 0 (2 * Real.pi)) := by
    apply hb.injOn.comp
    · rw [← uIoc_of_le Real.two_pi_pos.le]
      exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)
    · exact fun t _ => circleMap_mem_sphere 0 zero_le_one t
  have harc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ 2 * Real.pi)
      (hlt : b - a < 2 * Real.pi) :
      hausdorffMeasure 1 (γ '' Icc a b) = eVariationOn γ (Icc a b) := by
    apply hausdorffMeasure_complex_arc hab hc.continuousOn _ (hv.mono (Icc_subset_Icc ha hbt))
    intro x hx y hy hxy
    apply Circle.exp_injOn_Icc hlt hx hy
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    have he := hb.injOn (circleMap_mem_sphere 0 zero_le_one x)
      (circleMap_mem_sphere 0 zero_le_one y) hxy
    simpa [circleMap] using he
  have hπ : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  let A := γ '' Icc 0 Real.pi
  let B := γ '' Icc Real.pi (2 * Real.pi)
  have hu : A ∪ B = frontier E := by
    have hcircle : circleMap 0 1 '' Icc 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
      simpa only [zero_add, range_circleMap, abs_one] using
        (periodic_circleMap 0 1).image_Icc Real.two_pi_pos 0
    unfold A B γ
    rw [← image_union, Icc_union_Icc_eq_Icc Real.pi_pos.le hπ, image_comp, hcircle,
      hb.image_eq]
  have hnull : hausdorffMeasure 1 (A ∩ B) = 0 := by
    have hsub : A ∩ B ⊆ {γ 0} ∪ {γ Real.pi} := by
      rintro _ ⟨⟨t, ht, rfl⟩, ⟨u, hu', he⟩⟩
      rcases ht.1.eq_or_lt with h | h
      · exact Or.inl (congrArg γ h.symm)
      · have he' := hi ⟨h, ht.2.trans hπ⟩ ⟨Real.pi_pos.trans_le hu'.1, hu'.2⟩ he.symm
        exact Or.inr (congrArg γ (le_antisymm ht.2 (hu'.1.trans he'.ge)))
    let : NullSingletonClass (hausdorffMeasure 1 : Measure ℂ) :=
      nullSingletonClass_hausdorff ℂ zero_lt_one
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
  have hm : MeasurableSet B := (isCompact_Icc.image hc).measurableSet
  rw [heq, ← hu, measure_union₀ hm.nullMeasurableSet hnull,
    harc le_rfl Real.pi_pos.le hπ (by linarith [Real.pi_pos]),
    harc Real.pi_pos.le hπ le_rfl (by linarith [Real.pi_pos])]
  simpa using eVariationOn.Icc_add_Icc γ Real.pi_pos.le hπ (mem_univ _)

/-- For a centered domain, integrated speed computes both the distributional
perimeter and the Hausdorff length of its conformal boundary trace. -/
theorem exterior_perimeter_eq_hausdorffMeasure {E : Set ℂ} (hE : FilledRectifiableJordanSet E)
    (hzero : (0 : ℂ) ∈ interior E) (F : ExteriorMap E) :
    deGiorgiPerimeter E = hausdorffMeasure 1 (frontier E) := by
  obtain ⟨Φ, hΦ, heq, hb⟩ := exterior_jordan_extension hE hzero F
  obtain ⟨D, hD, hderiv⟩ := exteriorDerivative_diskSeries F
  obtain ⟨hq, hq0, hq1, hqz⟩ := exteriorCoefficientFunction_analytic_data F hD hderiv
  obtain ⟨g, hg, _, _, hsq⟩ :=
    exists_normalized_disk_square_root (exteriorCoefficientFunction F) hq hq0 hq1 hqz
  have hA : AnalyticOnNhd ℂ (fun z => 1 - exteriorCoefficientFunction F z) unitDisk :=
    analyticOnNhd_const.sub hq
  have hder := exteriorDerivative_eq_one_sub_coeff F hD hderiv
  have hH := exterior_hardy_of_boundary_variation F hΦ heq
    (exterior_boundary_variation_finite hE hΦ hb) hA hg hsq hder
  obtain ⟨v, hv, hlim, _⟩ := exterior_tangent_L1_limit F hH hg hsq hder
  rw [exterior_perimeter_eq_boundary_speed hE.1 F hΦ heq hb hv hlim,
    exterior_boundary_hausdorffMeasure hE hΦ hb,
    (exterior_boundary_velocity F hΦ heq hv hlim).2.2]

/-- Translation preserves filling, connectedness, and rectifiability of the frontier. -/
theorem FilledRectifiableJordanSet.add_right {E : Set ℂ} (hE : FilledRectifiableJordanSet E)
    (a : ℂ) : FilledRectifiableJordanSet (Homeomorph.addRight a '' E) := by
  let T := Homeomorph.addRight a
  refine ⟨hE.1.image T.continuous, ?_, ?_, ?_⟩
  · rw [← Homeomorph.image_interior, ← Homeomorph.image_closure, ← hE.2.1]
  · rw [← Homeomorph.image_interior]
    exact hE.2.2.1.image _ T.continuous.continuousOn
  · rw [← Homeomorph.image_frontier]
    obtain ⟨⟨γ, hc, hp, hi, hr⟩, hl⟩ := hE.2.2.2
    refine ⟨⟨T ∘ γ, T.continuous.comp hc, ?_, ?_, ?_⟩, ?_⟩
    · intro t
      simp only [Function.comp_apply, hp]
    · intro x hx y hy hxy
      exact hi hx hy (T.injective hxy)
    · rw [range_comp, hr]
    · exact lt_of_eq_of_lt ((IsometryEquiv.addRight a).hausdorffMeasure_image 1
        (frontier E)) hl

/-- The De Giorgi perimeter of a filled rectifiable Jordan set equals the
one-dimensional Hausdorff measure of its frontier. -/
theorem FilledRectifiableJordanSet.deGiorgiPerimeter_eq_hausdorffMeasure {E : Set ℂ}
    (hE : FilledRectifiableJordanSet E) :
    deGiorgiPerimeter E = hausdorffMeasure 1 (frontier E) := by
  obtain ⟨p, hp⟩ := hE.2.2.1.nonempty
  let T := Homeomorph.addRight (-p)
  have hS := hE.add_right (-p)
  have hzero : (0 : ℂ) ∈ interior (T '' E) := by
    rw [← T.image_interior]
    exact ⟨p, hp, add_neg_cancel p⟩
  obtain ⟨F⟩ := exteriorMap_exists _ hS
  have h := exterior_perimeter_eq_hausdorffMeasure hS hzero F
  rw [← Homeomorph.image_frontier] at h
  exact (perimeter_add E (-p)).symm.trans
    (h.trans ((IsometryEquiv.addRight (-p)).hausdorffMeasure_image 1 (frontier E)))

/-- Rectifiability alone gives finite perimeter, independently of the enclosed area. -/
theorem FilledRectifiableJordanSet.deGiorgiPerimeter_lt_top {E : Set ℂ}
    (hE : FilledRectifiableJordanSet E) : deGiorgiPerimeter E < ⊤ := by
  rw [hE.deGiorgiPerimeter_eq_hausdorffMeasure]
  exact hE.2.2.2.2

end RigidityBubbles

#print axioms RigidityBubbles.exterior_perimeter_eq_hausdorffMeasure
#print axioms RigidityBubbles.FilledRectifiableJordanSet.deGiorgiPerimeter_eq_hausdorffMeasure
#print axioms RigidityBubbles.FilledRectifiableJordanSet.deGiorgiPerimeter_lt_top
