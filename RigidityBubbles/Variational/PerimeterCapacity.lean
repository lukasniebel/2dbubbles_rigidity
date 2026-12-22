module

public import RigidityBubbles.Conformal.Hardy
public import RigidityBubbles.Conformal.AffineExterior
public import RigidityBubbles.Conformal.CapacityBound
public import RigidityBubbles.Analytic.HardyBergman
public import RigidityBubbles.Variational.Admissible
public import RigidityBubbles.Geometry.Circle
public import RigidityBubbles.Geometry.Rectifiable
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Area-constrained perimeter–capacity estimate

Proposition 5.1 (`prop:critical-three`), including finiteness needed for the
real-valued formula. Translating the test fields proves perimeter invariance.
Translating the exterior map changes only the constant Laurent coefficient,
so Lemma 5.3 applies after moving an interior point to the origin.
The Hardy–Bergman inequality and its equality case then give
`perimeter_capacity_estimate`. The values for unit disks, capacity one and
perimeter `2π`, are read off the affine exterior map.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- Pulling back test fields by a translation bounds the translated perimeter. -/
private theorem perimeter_add_le (E : Set ℂ) (a : ℂ) :
    deGiorgiPerimeter ((fun z => z + a) '' E) ≤ deGiorgiPerimeter E := by
  unfold deGiorgiPerimeter
  refine iSup₂_le fun V hV => ?_
  have hVa : PerimeterTestField (fun z => V (z + a)) :=
    ⟨hV.1.comp (by fun_prop), hV.2.1.comp_homeomorph (Homeomorph.addRight a),
      fun z => hV.2.2 (z + a)⟩
  refine le_iSup₂_of_le _ hVa ?_
  rw [(measurePreserving_add_right volume a).setIntegral_image_emb
    (Homeomorph.addRight a).measurableEmbedding]
  simp only [planarDivergence, fderiv_comp_add_right, le_refl]

/-- The distributional perimeter is invariant under translations. -/
theorem perimeter_add (E : Set ℂ) (a : ℂ) :
    deGiorgiPerimeter ((fun z => z + a) '' E) = deGiorgiPerimeter E := by
  refine le_antisymm (perimeter_add_le E a) ?_
  simpa only [Set.image_image, add_neg_cancel_right, Set.image_id'] using
    perimeter_add_le ((fun z => z + a) '' E) (-a)

/-- Translation preserves the Jordan and area hypotheses. -/
private theorem jordanArea_add {E : Set ℂ} (hE : JordanAreaAdmissible E) (a : ℂ) :
    JordanAreaAdmissible ((fun z => z + a) '' E) := by
  refine ⟨hE.1.image (by fun_prop), ?_, ?_⟩
  · let T := Homeomorph.addRight a
    change RectifiableJordanBoundary (frontier (T '' E))
    rw [← T.image_frontier]
    obtain ⟨⟨γ, hγ, hper, hinj, hrange⟩, hlen⟩ := hE.2.1
    refine ⟨⟨T ∘ γ, T.continuous.comp hγ, ?_, ?_, ?_⟩, ?_⟩
    · intro t
      simp only [Function.comp_apply, hper]
    · intro x hx y hy hxy
      exact hinj hx hy (T.injective hxy)
    · rw [Set.range_comp, hrange]
    · exact lt_of_eq_of_lt ((IsometryEquiv.addRight a).hausdorffMeasure_image 1
        (frontier E)) hlen
  · rw [Set.image_add_right, measure_preimage_add_right, hE.2.2]

/-- Translated unit disks are admissible. -/
theorem jordanAreaAdmissible_unit_disk (a : ℂ) :
    JordanAreaAdmissible (Metric.closedBall a 1) := by
  have h0 : JordanAreaAdmissible (Metric.closedBall (0 : ℂ) 1) := by
    refine ⟨unit_disk_admissible.1, ?_, unit_disk_admissible.2.2⟩
    rw [frontier_closedBall _ (by norm_num), ← frontier_ball _ (by norm_num)]
    exact unitCircleDomain.frontier_rectifiable
  have h := jordanArea_add h0 a
  change JordanAreaAdmissible (IsometryEquiv.addRight a '' Metric.closedBall (0 : ℂ) 1) at h
  rwa [IsometryEquiv.image_closedBall, IsometryEquiv.addRight_apply, zero_add] at h

/-- The Hardy and Bergman identities after translating an interior point to zero. -/
private theorem perimeter_hardy_translated {E : Set ℂ} (hE : JordanAreaAdmissible E)
    (F : ExteriorMap E) :
    MemHardyH1 (fun z => 1 - exteriorCoefficientFunction F z) ∧
    deGiorgiPerimeter E < ⊤ ∧
    (bergmanA2Sq (quadraticQuotient (exteriorCoefficientFunction F))).toReal =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) ∧
    (deGiorgiPerimeter E).toReal / (2 * Real.pi * F.c) =
      (hardyH1 (fun z => 1 - exteriorCoefficientFunction F z)).toReal := by
  obtain ⟨p, hp⟩ := hE.interior_nonempty
  let a := -p
  let S := (fun z => z + a) '' E
  have hS : JordanAreaAdmissible S := jordanArea_add hE a
  have hzero : (0 : ℂ) ∈ interior S := by
    change (0 : ℂ) ∈ interior (Homeomorph.addRight a '' E)
    rw [← Homeomorph.image_interior]
    exact ⟨p, hp, show p + -p = 0 by simp⟩
  let G : ExteriorMap S :=
    { φ := fun z => F.φ z + a
      c := F.c
      β := Function.update F.β 0 (F.β 0 + a / (F.c : ℂ))
      analytic := F.analytic.add analyticOnNhd_const
      bijective := by
        let T := Homeomorph.addRight a
        change Set.BijOn (T ∘ F.φ) exteriorDisk (T '' E)ᶜ
        rw [← Set.image_compl_eq T.bijective]
        exact T.injective.bijOn_image.comp F.bijective
      positive := F.positive
      laurent := by
        intro z hz
        have heq : (F.φ z + a) / (F.c : ℂ) - z - (F.β 0 + a / (F.c : ℂ)) =
            F.φ z / (F.c : ℂ) - z - F.β 0 := by ring
        simpa [Function.update, heq] using F.laurent z hz }
  have hβ (n : ℕ) : G.β (n + 1) = F.β (n + 1) := by simp [G, Function.update]
  have hq : exteriorCoefficientFunction G = exteriorCoefficientFunction F := by
    funext z
    simp only [exteriorCoefficientFunction, hβ]
  have harea : (volume S).toReal = Real.pi := by
    rw [hS.2.2, ENNReal.toReal_ofReal Real.pi_pos.le]
  obtain ⟨_, _, _, _, _, hH, _, hpfin, _, hB, _, hP⟩ :=
    perimeter_hardy S hS.toFilledRectifiableJordanSet harea hzero G
  have hper : deGiorgiPerimeter S = deGiorgiPerimeter E := perimeter_add E a
  simp only [hq, hβ, hper] at hH hpfin hB hP
  exact ⟨hH, hpfin, hB, hP⟩

/-- The scalar step in the proof of Proposition 5.1. Since `M ≥ 1`, the bound
`η ≤ (M - 1) * (M + 3)` is equivalent to `M ≥ -1 + √(4 + η)`, and `η = 1 - c⁻²`
turns `c * √(4 + η)` into `√(5 * c ^ 2 - 1)`. -/
private theorem perimeter_capacity_scalar {c P M η : ℝ}
    (hc : 1 ≤ c) (hM : 1 ≤ M) (hP : P / (2 * Real.pi * c) = M)
    (hη : η = 1 - (c ^ 2)⁻¹) (hb : η ≤ (M - 1) * (M + 3)) :
    P - 2 * Real.pi ≥ 2 * Real.pi * (Real.sqrt (5 * c ^ 2 - 1) - c - 1) ∧
    (P - 2 * Real.pi = 2 * Real.pi * (Real.sqrt (5 * c ^ 2 - 1) - c - 1) ↔
      η = (M - 1) * (M + 3)) := by
  have hc0 : 0 < c := by linarith
  have hη0 : 0 ≤ 4 + η := by
    have hinv : (c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hc)
    linarith
  have hM1 : 0 ≤ M + 1 := by linarith
  have hsquare : (M + 1) ^ 2 = 4 + (M - 1) * (M + 3) := by ring
  have hMbound : Real.sqrt (4 + η) ≤ M + 1 := by
    rw [Real.sqrt_le_left hM1, hsquare]
    linarith
  have hMeq : Real.sqrt (4 + η) = M + 1 ↔ η = (M - 1) * (M + 3) := by
    rw [Real.sqrt_eq_iff_eq_sq hη0 hM1, hsquare]
    constructor <;> intro h <;> linarith
  have hroot : Real.sqrt (5 * c ^ 2 - 1) = c * Real.sqrt (4 + η) := by
    have heq : 5 * c ^ 2 - 1 = c ^ 2 * (4 + η) := by
      rw [hη]
      field_simp
      ring
    rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0.le]
  have hP' : P = 2 * Real.pi * (c * M) := by
    rw [(div_eq_iff (mul_pos Real.two_pi_pos hc0).ne').mp hP]
    ring
  refine ⟨?_, ?_⟩
  · rw [hroot, hP']
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMbound hc0.le)
      Real.two_pi_pos.le
    linarith
  · rw [← hMeq, hroot, hP']
    constructor
    · intro h
      apply mul_left_cancel₀ (mul_pos Real.two_pi_pos hc0).ne'
      linarith
    · intro h
      rw [h]
      ring

/-- The unit disk at any centre has logarithmic capacity one. -/
theorem logCapacity_unit_disk (a : ℂ) : logCapacity (Metric.closedBall a 1) = 1 := by
  have h := (exterior_area _ (jordanAreaAdmissible_unit_disk a).toFilledRectifiableJordanSet
    (discExteriorMap a)).1
  simpa [discExteriorMap] using h

/-- The unit disk at any centre has perimeter `2π`. For the centred disk the
coefficient function of Lemma 5.3 vanishes, and translation does the rest. -/
theorem deGiorgiPerimeter_unit_disk (a : ℂ) :
    deGiorgiPerimeter (Metric.closedBall a 1) = ENNReal.ofReal (2 * Real.pi) := by
  have hq : exteriorCoefficientFunction (discExteriorMap a) = fun _ => 0 := by
    funext z
    simp [exteriorCoefficientFunction, discExteriorMap]
  obtain ⟨_, hfin, _, hP⟩ := perimeter_hardy_translated (jordanAreaAdmissible_unit_disk a)
    (discExteriorMap a)
  rw [hq, (hardy_bergman_zero_values (fun _ => 0) (fun _ _ => rfl)).1] at hP
  have hc : (discExteriorMap a).c = 1 := rfl
  rw [hc, mul_one, ENNReal.toReal_one, div_eq_one_iff_eq Real.two_pi_pos.ne'] at hP
  rw [← hP, ENNReal.ofReal_toReal hfin.ne]

/-- A vanishing coefficient function forces all negative Laurent coefficients
to vanish, so the omitted set is a translated unit disk. -/
private theorem exterior_coeff_zero_iff_disk {E : Set ℂ} (hE : JordanAreaAdmissible E)
    (F : ExteriorMap E) (hc : (logCapacity E).toReal = F.c)
    (hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2))
    (hB : (bergmanA2Sq (quadraticQuotient (exteriorCoefficientFunction F))).toReal =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2))
    (hη : (bergmanA2Sq (quadraticQuotient
      (exteriorCoefficientFunction F))).toReal = 1 - (F.c ^ 2)⁻¹) :
    (∀ z ∈ unitDisk, exteriorCoefficientFunction F z = 0) ↔
      ∃ a : ℂ, E = Metric.closedBall a 1 := by
  have hcoeff (hc1 : F.c = 1) : ∀ n, F.β (n + 1) = 0 := by
    have hzero : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) = 0 := by
      simpa [hc1, hB] using hη
    intro n
    have hle := hs.le_tsum n (fun j _ => by positivity)
    rw [hzero] at hle
    have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    exact le_of_mul_le_mul_left (by simpa using hle) hp
  constructor
  · intro hq
    have hzero := (hardy_bergman_zero_values _ hq).2
    rw [hzero] at hη
    have hc1 : F.c = 1 := by
      rw [ENNReal.toReal_zero, eq_comm, sub_eq_zero, eq_comm, inv_eq_one] at hη
      exact (pow_eq_one_iff_of_nonneg F.positive.le two_ne_zero).mp hη
    refine ⟨(F.c : ℂ) * F.β 0, ?_⟩
    exact (F.closedBall_of_coeff_zero (hcoeff hc1)).trans (by rw [hc1])
  · rintro ⟨a, rfl⟩
    have hc1 : F.c = 1 := by rw [← hc, logCapacity_unit_disk, ENNReal.toReal_one]
    intro z _
    simp [exteriorCoefficientFunction, hcoeff hc1]

/-- Proposition 5.1: the sharp perimeter–capacity estimate and equality case.
The first three conclusions state the finiteness and positivity implicit in
interpreting the paper's capacity and perimeter as real numbers. -/
theorem perimeter_capacity_estimate (E : Set ℂ) (hE : JordanAreaAdmissible E) :
    0 < logCapacity E ∧ logCapacity E < ⊤ ∧ deGiorgiPerimeter E < ⊤ ∧
    let c := (logCapacity E).toReal
    let P := (deGiorgiPerimeter E).toReal
    P - 2 * Real.pi ≥ 2 * Real.pi * (Real.sqrt (5 * c ^ 2 - 1) - c - 1) ∧
    (P - 2 * Real.pi = 2 * Real.pi * (Real.sqrt (5 * c ^ 2 - 1) - c - 1) ↔
      ∃ a : ℂ, E = Metric.closedBall a 1) := by
  obtain ⟨F⟩ := exteriorMap_exists E hE.toFilledRectifiableJordanSet
  obtain ⟨hcap, hs, harea⟩ := exterior_area E hE.toFilledRectifiableJordanSet F
  have hpos : 0 < logCapacity E := by rw [hcap]; exact ENNReal.ofReal_pos.mpr F.positive
  have hfin : logCapacity E < ⊤ := by rw [hcap]; exact ENNReal.ofReal_lt_top
  have hc : (logCapacity E).toReal = F.c := by
    rw [hcap, ENNReal.toReal_ofReal F.positive.le]
  have hc1 : 1 ≤ F.c := by
    simpa only [ENNReal.toReal_one, hc] using
      (ENNReal.toReal_le_toReal (by simp) hfin.ne).2 (one_le_capacity E hE)
  obtain ⟨hH, hpfin, hB, hP⟩ := perimeter_hardy_translated hE F
  obtain ⟨D, hD, hd⟩ := exteriorDerivative_diskSeries F
  obtain ⟨hq, hq0, hq1, hz⟩ := exteriorCoefficientFunction_analytic_data F hD hd
  obtain ⟨_, hM, hb, heq⟩ := hardy_bergman_estimate _ hq hq0 hq1 hz hH
  have hη : (bergmanA2Sq (quadraticQuotient
      (exteriorCoefficientFunction F))).toReal = 1 - (F.c ^ 2)⁻¹ := by
    rw [hB]
    rw [hE.2.2, ENNReal.toReal_ofReal Real.pi_pos.le] at harea
    have hc0 := F.positive.ne'
    have h := mul_left_cancel₀ Real.pi_pos.ne' (show Real.pi * 1 = Real.pi * (F.c ^ 2 *
      (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2)) by linarith only [harea])
    field_simp
    linarith only [h]
  obtain ⟨hbound, hsharp⟩ := perimeter_capacity_scalar hc1 hM hP hη hb
  refine ⟨hpos, hfin, hpfin, ?_⟩
  dsimp only
  rw [hc]
  exact ⟨hbound, hsharp.trans (heq.trans (exterior_coeff_zero_iff_disk hE F hc hs hB hη))⟩

end RigidityBubbles
