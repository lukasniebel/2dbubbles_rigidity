module
public import RigidityBubbles.Geometry.Rectifiable
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength

/-! # Arclength measure on a Jordan interior

This verifies the arclength convention of the boundary conditions in
the free-boundary model and in Theorem 1.1. On a half-open period of the
unit-speed parametrization each boundary point is counted once. We apply
the planar arc-length theorem to closed subarcs and extend from intervals
to Borel sets. The main result is
`JordanInterior.arclength_map_eq_hausdorffMeasure`.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace RigidityBubbles.JordanInterior

/-- A closed subarc inside the half-open period has length equal to its duration. -/
theorem hausdorffMeasure_curve_Icc (D : JordanInterior) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < D.length) :
    hausdorffMeasure 1 (D.curve '' Icc a b) = ENNReal.ofReal (b - a) := by
  let e := Complex.orthonormalBasisOneI.repr
  have hL : LipschitzWith 1 (e ∘ D.curve) := by
    simpa using e.isometry.lipschitzWith.comp D.curve_lipschitz
  have hi : InjOn (e ∘ D.curve) (Icc a b) := by
    have hsub : Icc a b ⊆ Ico 0 D.length :=
      fun _ hx => ⟨ha.trans hx.1, hx.2.trans_lt hb⟩
    exact fun x hx y hy h => D.simple x (hsub hx) y (hsub hy) (e.injective h)
  have hs (t : ℝ) : ‖deriv (e ∘ D.curve) t‖ = 1 := by
    have hd := (D.curve_C1.differentiable one_ne_zero t).hasDerivAt
    rw [(e.hasFDerivAt.comp_hasDerivAt t hd).deriv]
    exact (e.norm_map _).trans (D.unit_speed _)
  have h := hausdorffMeasure_image_Icc_eq_ofReal_integral_norm_deriv hab
    hL.lipschitzOnWith hi
  rw [image_comp, e.isometry.hausdorffMeasure_image (Or.inl zero_le_one)] at h
  simpa only [hs, intervalIntegral.integral_const, smul_eq_mul, mul_one] using h

/-- Half-open subarcs also have the correct length, including at the seam. -/
theorem hausdorffMeasure_curve_Ico (D : JordanInterior) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ D.length) :
    hausdorffMeasure 1 (D.curve '' Ico a b) = volume (Ico a b) := by
  refine le_antisymm ?_ ?_
  · simpa [hausdorffMeasure_real] using
      D.curve_lipschitz.hausdorffMeasure_image_le zero_le_one (Ico a b)
  · by_cases hab : a < b
    · rw [Real.volume_Ico]
      have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (t - a)) (𝓝[<] b)
          (𝓝 (ENNReal.ofReal (b - a))) :=
        ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds |>.sub_const a)
      apply le_of_tendsto ht
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)] with t ht₁ ht₂
      have ht₃ : t < b := ht₁
      have hat : a < t := ht₂
      rw [← D.hausdorffMeasure_curve_Icc ha hat.le (ht₃.trans_le hb)]
      exact measure_mono (image_mono (fun u hu => ⟨hu.1, hu.2.trans_lt ht₃⟩))
    · simp [Ico_eq_empty_of_le (le_of_not_gt hab)]

/-- A single half-open period traces the entire frontier. -/
theorem curve_image_Ico_eq_frontier (D : JordanInterior) :
    D.curve '' Ico 0 D.length = frontier D.interior := by
  have hp : Function.Periodic D.curve D.length := D.periodic
  have hr : D.curve '' Icc 0 D.length = range D.curve := by
    simpa using hp.image_Icc D.length_pos 0
  rw [D.boundary_eq, ← hr]
  refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.eq_or_lt with rfl | h
  · exact ⟨0, ⟨le_rfl, D.length_pos⟩, by simpa using (D.periodic 0).symm⟩
  · exact ⟨t, ⟨ht.1, h⟩, rfl⟩

/-- Pushing Lebesgue measure on one period forward by the unit-speed curve
gives one-dimensional Hausdorff measure restricted to the actual boundary. -/
theorem arclength_map_eq_hausdorffMeasure (D : JordanInterior) :
    (volume.restrict (Ico 0 D.length)).map D.curve =
      (hausdorffMeasure 1).restrict (frontier D.interior) := by
  let S := Ico 0 D.length
  let γ := S.domRestrict D.curve
  have he : MeasurableEmbedding γ := D.curve_C1.continuous.continuousOn.measurableEmbedding
    measurableSet_Ico (fun _ hx _ hy h => D.simple _ hx _ hy h)
  let ν := Measure.comap γ (hausdorffMeasure 1)
  have htime : volume.restrict S = ν.map (Subtype.val : S → ℝ) := by
    apply Measure.ext_of_Ico
    intro a b _
    rw [Measure.restrict_apply measurableSet_Ico,
      Measure.map_apply measurable_subtype_coe measurableSet_Ico]
    unfold ν
    rw [he.comap_apply]
    have him : γ '' ((Subtype.val : S → ℝ) ⁻¹' Ico a b) = D.curve '' (Ico a b ∩ S) := by
      change (D.curve ∘ (Subtype.val : S → ℝ)) '' _ = _
      rw [image_comp, image_preimage_eq_inter_range, Subtype.range_val]
    rw [him]
    unfold S
    rw [Ico_inter_Ico]
    exact (D.hausdorffMeasure_curve_Ico (le_max_right _ _) (min_le_right _ _)).symm
  have hr : range γ = frontier D.interior := by
    rw [show γ = S.domRestrict D.curve from rfl, range_domRestrict]
    exact D.curve_image_Ico_eq_frontier
  change (volume.restrict S).map D.curve = _
  rw [htime, Measure.map_map D.curve_C1.continuous.measurable measurable_subtype_coe]
  change ν.map γ = _
  rw [show ν = Measure.comap γ (hausdorffMeasure 1) from rfl, he.map_comap, hr]

/-- The recorded arclength period is exactly the length of the boundary. -/
theorem hausdorffMeasure_frontier_eq_length (D : JordanInterior) :
    hausdorffMeasure 1 (frontier D.interior) = ENNReal.ofReal D.length := by
  rw [← D.curve_image_Ico_eq_frontier, D.hausdorffMeasure_curve_Ico le_rfl le_rfl,
    Real.volume_Ico, sub_zero]

end RigidityBubbles.JordanInterior

#print axioms RigidityBubbles.JordanInterior.arclength_map_eq_hausdorffMeasure
#print axioms RigidityBubbles.JordanInterior.hausdorffMeasure_frontier_eq_length
