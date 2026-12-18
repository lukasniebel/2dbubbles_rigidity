module

public import RigidityBubbles.Potential.LogEnergyApproximation
public import RigidityBubbles.Potential.FiniteEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Finite logarithmic energy from planar area

This supports the logarithmic-capacity convention of Section 5 and
`thm:exact-threshold` (Theorem 1.2). The auxiliary
`area_probability_finite_energy` compares the kernel with the locally
integrable planar inverse radius. Thus `logEnergy_lt_top_of_volume_pos`
also applies to compact sets without a Jordan hypothesis.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace RigidityBubbles

/-- A fixed compact set admits a uniform bound on the integral of its
shifted kernel against unnormalised area, for poles in the set. -/
theorem shiftedLogKernel_area_bound {E : Set ℂ} (hE : IsCompact E) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ x ∈ E, (∫⁻ y in E, shiftedLogKernel E x y) ≤ M := by
  let K := energyScale E
  have hp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let B := ball (0:ℂ) (K+1)
  let g (w : ℂ) : ℝ := K / ‖w‖
  have hi : IntegrableOn g B := by
    refine integrableOn_ball_of_norm_le_rpow (C := K) (α := 1) ?_ ?_ ?_ ?_
    · simp [Complex.finrank_real_complex]
    · norm_num [Complex.finrank_real_complex]
    · filter_upwards with x
      simp [g,Real.rpow_neg_one,Real.norm_eq_abs,abs_of_pos hp,div_eq_mul_inv]
    · exact (by unfold g; fun_prop : Measurable g).aestronglyMeasurable
  let G := B.indicator (fun z => ‖g z‖ₑ)
  refine ⟨∫⁻ w, G w, ?_, ?_⟩
  · unfold G B
    rw [lintegral_indicator isOpen_ball.measurableSet]
    exact hi.hasFiniteIntegral
  intro x hx
  have hn : ∀ᵐ y : ℂ, x ≠ y := by
    rw [ae_iff]
    simp
  rw [← lintegral_sub_left_eq_self G x]
  apply le_trans _ (setLIntegral_le_lintegral E (fun y => G (x-y)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hE.measurableSet,ae_restrict_of_ae hn] with y hy hne
  have hm : x-y ∈ B := by
    unfold B
    rw [mem_ball,dist_zero_right, ← dist_eq_norm]
    exact (dist_le_energyScale_of_isCompact hE hx hy).trans_lt (lt_add_one K)
  rw [shiftedLogKernel,ite_eq_right hne,show G (x-y) = _ from indicator_of_mem hm _,
    ← ofReal_norm, Real.norm_eq_abs]
  unfold g
  rw [← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((Real.log_le_self (div_nonneg hp.le dist_nonneg)).trans
    (le_abs_self _))

/-- The restriction of area, divided by the nonzero area of the compact
set, is a supported probability of finite logarithmic energy. -/
theorem area_probability_finite_energy {E : Set ℂ} (hE : IsCompact E)
    (hpos : 0 < volume E) :
    ∃ μ ∈ supportedProbabilities E, (μ : Measure ℂ) = (volume E)⁻¹ • volume.restrict E ∧
      measureLogEnergy E μ < ⊤ := by
  let ν := (volume E)⁻¹ • volume.restrict E
  have h1 : ν Set.univ = 1 := by
    simp [ν, ENNReal.inv_mul_cancel hpos.ne' hE.measure_lt_top.ne]
  let μ : ProbabilityMeasure ℂ := ⟨ν,⟨h1⟩⟩
  have hm : μ ∈ supportedProbabilities E := by
    change ν E = 1
    simp [ν, ENNReal.inv_mul_cancel hpos.ne' hE.measure_lt_top.ne]
  obtain ⟨M,hM,hb⟩ := shiftedLogKernel_area_bound hE
  have hc := ENNReal.inv_lt_top.mpr hpos
  have hi : (∫⁻ x, ∫⁻ y, shiftedLogKernel E x y ∂ν ∂ν) < ∞ := by
    unfold ν
    rw [lintegral_smul_measure,smul_eq_mul]
    apply ENNReal.mul_lt_top hc
    apply lt_of_le_of_lt (b := ∫⁻ _ in E, (volume E)⁻¹ * M)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
      rw [lintegral_smul_measure,smul_eq_mul]
      exact mul_le_mul_right (hb x hx) _
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hc hM) hE.measure_lt_top
  refine ⟨μ,hm,rfl,?_⟩
  unfold measureLogEnergy
  rw [show (μ : Measure ℂ) = ν from rfl, ennreal_toEReal_eq_toReal _ hi.ne,← EReal.coe_sub]
  exact EReal.coe_lt_top _

/-- Positive planar area rules out infinite minimum logarithmic energy. -/
theorem logEnergy_lt_top_of_volume_pos {E : Set ℂ} (hE : IsCompact E)
    (hpos : 0 < volume E) : logEnergy E < ⊤ := by
  obtain ⟨μ,hm,_,hh⟩ := area_probability_finite_energy hE hpos
  exact (sInf_le (Set.mem_image_of_mem (measureLogEnergy E) hm)).trans_lt hh

end RigidityBubbles

#print axioms RigidityBubbles.logEnergy_lt_top_of_volume_pos
