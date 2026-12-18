module

public import RigidityBubbles.Conformal.ExteriorEllipseTopology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Large-radius ellipse comparison

These unchanged supporting statements for Lemma 3.1 compare exterior level
areas with affine ellipses. Their separate module allows the geometric
asymptotic argument to develop independently of the annular integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace RigidityBubbles

/-- The inner closed disk lies in a compact set containing the origin if its
frontier lies in the open annulus, and the outer disk contains the set. -/
private theorem compact_set_sandwiched_by_closedBalls {K : Set ℂ} (hK : IsCompact K)
    (hzero : (0 : ℂ) ∈ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfront : ∀ z ∈ frontier K, a < ‖z‖ ∧ ‖z‖ < b) :
    Metric.closedBall 0 a ⊆ K ∧ K ⊆ Metric.closedBall 0 b := by
  have hin : Disjoint (Metric.closedBall (0 : ℂ) a) (frontier K) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hf
    have hza : ‖z‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (not_lt_of_ge hza) (hfront z hf).1
  have hout : Disjoint (Metric.closedBall (0 : ℂ) b)ᶜ (frontier K) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hf
    apply hz
    simpa [Metric.mem_closedBall, dist_zero_right] using (hfront z hf).2.le
  constructor
  · obtain h | h := preconnected_avoiding_closed_frontier hK.isClosed
        Metric.isPreconnected_closedBall hin
    · exact h
    · exact False.elim (h (Metric.mem_closedBall_self ha) hzero)
  · obtain h | h := preconnected_avoiding_closed_frontier hK.isClosed
        (complex_isPreconnected_compl_closedBall hb) hout
    · obtain ⟨z, hz, hzK⟩ := complex_exists_outside_compact_of_radius hK b
      have hzout : z ∈ (Metric.closedBall (0 : ℂ) b)ᶜ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using not_le_of_gt hz
      exact False.elim (hzK (h hzout))
    · intro z hz
      by_contra hzout
      exact h hzout hz

/-- The compact exterior level lies between the two comparison ellipses eventually. -/
theorem exteriorLevel_sandwiched_by_ellipses {E : Set ℂ} (hE : IsCompact E)
    (F : ExteriorMap E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      exteriorLinearEllipse F R (R - C / R ^ 2) ⊆ exteriorLevel F R ∧
        exteriorLevel F R ⊆ exteriorLinearEllipse F R (R + C / R ^ 2) := by
  obtain ⟨C, hC, htail⟩ := exteriorMap_laurent_tail_bound F
  let D : ℝ := 2 * C + 1
  have hD : 2 * C < D := by dsimp [D]; linarith
  have hD0 : 0 ≤ D := by dsimp [D]; linarith
  refine ⟨D, hD0, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 D), exteriorLinearEllipse_coeff_eventually_small F,
    exteriorLevel_ellipse_center_eventually F] with R hR hq hc
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hDR : D ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  have hRsq : 1 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 2)]
  have hDRsq : D / R ^ 2 ≤ D := by
    apply (div_le_iff₀ (sq_pos_of_pos hRpos)).2
    simpa using mul_le_mul_of_nonneg_left hRsq hD0
  have ha : 0 ≤ R - D / R ^ 2 := sub_nonneg.mpr (hDRsq.trans hDR)
  have hb : 0 ≤ R + D / R ^ 2 := add_nonneg hRpos.le (div_nonneg hD0 (sq_nonneg R))
  obtain ⟨A, hA⟩ := exteriorLinearEllipse_affine_homeomorph F R hq
  have hK : IsCompact (A ⁻¹' exteriorLevel F R) := A.isCompact_preimage.2
    (exteriorLevel_isCompact hE F (by linarith))
  have hzero : (0 : ℂ) ∈ A ⁻¹' exteriorLevel F R := by
    change A 0 ∈ exteriorLevel F R
    rw [hA]
    simpa using hc
  have hfront := exteriorLevel_affine_frontier_annulus hE F hR2 hC hD hq htail A hA
  obtain ⟨hin, hout⟩ := compact_set_sandwiched_by_closedBalls hK hzero ha hb hfront
  have hellipse (r : ℝ) : exteriorLinearEllipse F R r = A '' Metric.closedBall 0 r := by
    rw [exteriorLinearEllipse, ← hA]
  constructor
  · rw [hellipse, ← A.image_preimage (exteriorLevel F R)]
    exact Set.image_mono hin
  · rw [hellipse, ← A.image_preimage (exteriorLevel F R)]
    exact Set.image_mono hout

/-- The area correction from an ellipse with radius `R + d/R²` tends to zero. -/
theorem ellipse_area_correction_tendsto_zero (b d : ℝ) :
    Tendsto (fun R : ℝ => (1 - b / R ^ 4) * (R + d / R ^ 2) ^ 2 - R ^ 2)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun R : ℝ =>
      2 * d * R⁻¹ + d ^ 2 * (R⁻¹) ^ 4 - b * (R⁻¹) ^ 2 -
        2 * b * d * (R⁻¹) ^ 5 - b * d ^ 2 * (R⁻¹) ^ 8) atTop (𝓝 0) := by
    have h := (((ht.const_mul (2 * d)).add ((ht.pow 4).const_mul (d ^ 2))).sub
      ((ht.pow 2).const_mul b)).sub ((ht.pow 5).const_mul (2 * b * d))
    simpa using h.sub ((ht.pow 8).const_mul (b * d ^ 2))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR0 : R ≠ 0 := by linarith
  field_simp [hR0]
  ring

theorem exteriorLevel_area_asymptotic {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E) :
    Tendsto (fun R : ℝ =>
      (volume (exteriorLevel F R)).toReal - Real.pi * F.c ^ 2 * R ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hsandwich⟩ := exteriorLevel_sandwiched_by_ellipses hE F
  let b : ℝ := ‖F.β 1‖ ^ 2
  let K : ℝ := Real.pi * F.c ^ 2
  have hlo : Tendsto (fun R : ℝ => K *
      ((1 - b / R ^ 4) * (R + (-C) / R ^ 2) ^ 2 - R ^ 2)) atTop (𝓝 0) := by
    simpa using (ellipse_area_correction_tendsto_zero b (-C)).const_mul K
  have hhi : Tendsto (fun R : ℝ => K *
      ((1 - b / R ^ 4) * (R + C / R ^ 2) ^ 2 - R ^ 2)) atTop (𝓝 0) := by
    simpa using (ellipse_area_correction_tendsto_zero b C).const_mul K
  have hbound : ∀ᶠ R : ℝ in atTop,
      K * ((1 - b / R ^ 4) * (R + (-C) / R ^ 2) ^ 2 - R ^ 2) ≤
        (volume (exteriorLevel F R)).toReal - Real.pi * F.c ^ 2 * R ^ 2 ∧
      (volume (exteriorLevel F R)).toReal - Real.pi * F.c ^ 2 * R ^ 2 ≤
        K * ((1 - b / R ^ 4) * (R + C / R ^ 2) ^ 2 - R ^ 2) := by
    filter_upwards [hsandwich, exteriorLinearEllipse_coeff_eventually_small F,
      eventually_ge_atTop (max 2 (max C (‖F.β 1‖ + 1)))] with R hS hq hR
    have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
    have hRC : C ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
    have hRβ : ‖F.β 1‖ + 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
    have hR0 : 0 < R := by linarith
    have hsq : 1 ≤ R ^ 2 := by nlinarith
    have hCdiv : C / R ^ 2 ≤ C := by
      apply (div_le_iff₀ (sq_pos_of_pos hR0)).2
      simpa using mul_le_mul_of_nonneg_left hsq hC
    have hinner : 0 ≤ R - C / R ^ 2 := by linarith
    have houter : 0 ≤ R + C / R ^ 2 := by positivity
    have hβ : ‖F.β 1‖ < R ^ 2 := by nlinarith
    obtain ⟨A, hA⟩ := exteriorLinearEllipse_affine_homeomorph F R hq
    have hcompact (u : ℝ) : IsCompact (exteriorLinearEllipse F R u) := by
      rw [exteriorLinearEllipse, ← hA]
      exact (isCompact_closedBall (0 : ℂ) u).image A.continuous
    have hfinK : volume (exteriorLevel F R) ≠ ⊤ :=
      (exteriorLevel_isCompact hE F (by linarith)).measure_lt_top.ne
    have hfinO : volume (exteriorLinearEllipse F R (R + C / R ^ 2)) ≠ ⊤ :=
      (hcompact _).measure_lt_top.ne
    have hl := ENNReal.toReal_mono hfinK (measure_mono hS.1)
    have hu := ENNReal.toReal_mono hfinO (measure_mono hS.2)
    rw [exteriorLinearEllipse_area F hR0 hβ hinner] at hl
    rw [exteriorLinearEllipse_area F hR0 hβ houter] at hu
    dsimp [K, b]
    constructor
    · convert sub_le_sub_right hl (Real.pi * F.c ^ 2 * R ^ 2) using 1
      ring
    · convert sub_le_sub_right hu (Real.pi * F.c ^ 2 * R ^ 2) using 1
      ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbound.mono fun R h => h.1) (hbound.mono fun R h => h.2)

end RigidityBubbles

#print axioms RigidityBubbles.exteriorLevel_sandwiched_by_ellipses
#print axioms RigidityBubbles.exteriorLevel_area_asymptotic
#print axioms RigidityBubbles.ellipse_area_correction_tendsto_zero
