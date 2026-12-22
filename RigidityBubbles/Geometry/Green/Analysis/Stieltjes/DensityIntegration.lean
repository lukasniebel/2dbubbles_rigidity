module

public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.AbsoluteContinuity
public import RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Green signed-area source port: Analysis/Stieltjes/DensityIntegration

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/Analysis/Stieltjes/DensityIntegration.lean (Git blob 068139b3c3611521af8d0dabd5decd3b8df3c091). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace RigidityBubbles.Green

/-- A continuous integrand against an interval Stieltjes measure with an ordinary density is
the corresponding weighted Lebesgue integral on the interval subtype. -/
theorem intervalStieltjesIntegral_eq_integral_mul_of_density
    {a b : ℝ} (F : RightContinuousIntervalBV a b) {r : ℝ → ℝ}
    (hr : HasIntervalStieltjesDensity F r) {q : Icc a b → ℝ} (hq : Continuous q)
    (E : Set (Icc a b)) (hE : MeasurableSet E) :
    intervalStieltjesIntegral F q E =
      ∫ t in E, q t * r t ∂volume.comap (Subtype.val : Icc a b → ℝ) := by
  have hri : Integrable (fun t : Icc a b ↦ r t)
      (volume.comap (Subtype.val : Icc a b → ℝ)) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hr.1
  have hmeasure : intervalStieltjesMeasure F =
      (volume.comap (Subtype.val : Icc a b → ℝ)).withDensityᵥ
        (fun t : Icc a b ↦ r t) := by
    ext S hS
    have himage : MeasurableSet ((Subtype.val : Icc a b → ℝ) '' S) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hS
    have hpre : {t : Icc a b | (t : ℝ) ∈ (Subtype.val : Icc a b → ℝ) '' S} = S :=
      Set.preimage_image_eq S Subtype.val_injective
    rw [withDensityᵥ_apply hri hS, ← hpre,
      integral_subtype_preimage measurableSet_Icc himage]
    exact hr.2 _ himage
  let _ : IsFiniteMeasure (volume.comap (Subtype.val : Icc a b → ℝ)) :=
    ⟨by
      rw [comap_subtype_coe_apply measurableSet_Icc]
      simp only [image_univ, Subtype.range_val]
      exact measure_Icc_lt_top⟩
  unfold intervalStieltjesIntegral
  rw [hmeasure]
  exact VectorMeasure.setIntegral_withDensity_mul hri hq E hE

end RigidityBubbles.Green
