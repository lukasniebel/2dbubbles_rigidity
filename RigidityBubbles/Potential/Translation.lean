module

public import RigidityBubbles.Variational.PerimeterCapacity
public import RigidityBubbles.Geometry.Basic

/-!
# Translations of the logarithmic energy and the variational functional

For Theorem 1.2 (`thm:exact-threshold`), translate probability measures
as well as sets. Preservation of distances gives `logEnergy_add` and
`logCapacity_add` even for infinite energy. Translation invariance of
perimeter then gives `bubbleFunctional_add`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace RigidityBubbles

/-- Translating a set leaves the distance scale in the logarithmic kernel fixed. -/
theorem energyScale_add (E : Set ℂ) (a : ℂ) :
    energyScale ((fun z => z + a) '' E) = energyScale E := by
  have h : {r : ℝ | ∃ x ∈ (fun z => z + a) '' E, ∃ y ∈ (fun z => z + a) '' E, r = dist x y} =
      {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, r = dist x y} := by
    ext r
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, dist_add_right _ _ _⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (dist_add_right _ _ _).symm⟩
  rw [energyScale, h, energyScale]

/-- Translation preserves the shifted kernel, including the infinite diagonal. -/
theorem shiftedLogKernel_add (E : Set ℂ) (a x y : ℂ) :
    shiftedLogKernel ((fun z => z + a) '' E) (x + a) (y + a) = shiftedLogKernel E x y := by
  simp only [shiftedLogKernel, add_left_inj, energyScale_add, dist_add_right]

/-- The translated probability gives full mass to the translated set exactly when
the original probability gives full mass to the original set. -/
theorem supportedProbabilities_add (E : Set ℂ) (a : ℂ) (μ : ProbabilityMeasure ℂ) :
    μ.map (fun z => z + a) ∈ supportedProbabilities ((fun z => z + a) '' E) ↔
      μ ∈ supportedProbabilities E := by
  have he : MeasurableEmbedding (fun z => z + a) := (Homeomorph.addRight a).measurableEmbedding
  simp only [supportedProbabilities, mem_ofPred_eq, ProbabilityMeasure.toMeasure_map,
    he.map_apply, preimage_image_eq E he.injective]

/-- Translating the two variables of the energy integral preserves its extended value. -/
theorem measureLogEnergy_add (E : Set ℂ) (a : ℂ) (μ : ProbabilityMeasure ℂ) :
    measureLogEnergy ((fun z => z + a) '' E) (μ.map (fun z => z + a)) =
      measureLogEnergy E μ := by
  have he : MeasurableEmbedding (fun z => z + a) := (Homeomorph.addRight a).measurableEmbedding
  unfold measureLogEnergy
  rw [energyScale_add, ProbabilityMeasure.toMeasure_map, he.lintegral_map]
  congr 2
  apply lintegral_congr
  intro x
  rw [he.lintegral_map]
  exact lintegral_congr (fun y => shiftedLogKernel_add E a x y)

/-- Every competitor before translation gives a competitor afterwards at the same energy. -/
private theorem logEnergy_add_le (E : Set ℂ) (a : ℂ) :
    logEnergy ((fun z => z + a) '' E) ≤ logEnergy E := by
  apply sInf_le_sInf
  rintro _ ⟨μ, hμ, rfl⟩
  exact ⟨_, (supportedProbabilities_add E a μ).mpr hμ, measureLogEnergy_add E a μ⟩

/-- Logarithmic energy is invariant under translation. -/
theorem logEnergy_add (E : Set ℂ) (a : ℂ) :
    logEnergy ((fun z => z + a) '' E) = logEnergy E := by
  refine le_antisymm (logEnergy_add_le E a) ?_
  simpa only [image_image, add_neg_cancel_right, image_id'] using
    logEnergy_add_le ((fun z => z + a) '' E) (-a)

/-- Logarithmic capacity is invariant under translation. -/
theorem logCapacity_add (E : Set ℂ) (a : ℂ) :
    logCapacity ((fun z => z + a) '' E) = logCapacity E := by
  rw [logCapacity, logEnergy_add, logCapacity]

/-- Translation preserves planar area. -/
theorem planarArea_add (E : Set ℂ) (a : ℂ) :
    planarArea ((fun z => z + a) '' E) = planarArea E := by
  rw [planarArea, image_add_right, measure_preimage_add_right, planarArea]

/-- Translation preserves the convex admissible class of Theorem 1.2. -/
theorem ConvexAdmissible.add {E : Set ℂ} (hE : ConvexAdmissible E) (a : ℂ) :
    ConvexAdmissible ((fun z => z + a) '' E) := by
  refine ⟨hE.1.image (by fun_prop), ?_, (planarArea_add E a).trans hE.2.2⟩
  simpa only [add_comm a] using hE.2.1.translate a

/-- Translation preserves the functional at every Weber number, including zero. -/
theorem bubbleFunctional_add (We : ℝ) (E : Set ℂ) (a : ℂ) :
    bubbleFunctional We ((fun z => z + a) '' E) = bubbleFunctional We E := by
  simp only [bubbleFunctional, perimeter_add, logEnergy_add]

end RigidityBubbles
