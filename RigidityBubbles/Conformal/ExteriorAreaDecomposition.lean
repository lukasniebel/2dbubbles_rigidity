module

public import RigidityBubbles.Conformal.ExteriorCapacityLeaves
public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import RigidityBubbles.Conformal.ExteriorAreaAsymptotics
public import RigidityBubbles.Conformal.ExteriorAreaBoundaryLimit
public import RigidityBubbles.Potential.LogEnergyContinuity
public import Mathlib.Tactic.LinearCombination

/-! Proof of Lemma 3.1 from the capacity and area identities. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace RigidityBubbles

theorem exteriorLevel_logEnergy {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    logEnergy (exteriorLevel F r) = ((-Real.log (F.c * r) : ℝ) : EReal) := by
  obtain ⟨μ, hμ, hsupp⟩ := exteriorLevelCircleMeasure_probability hE F hr
  obtain ⟨hscale, hpotential⟩ := exteriorLevel_const_shiftedPotential hE F hr μ hμ
  exact logEnergy_eq_of_constant_shiftedPotential (exteriorLevel_isCompact hE F hr)
    hsupp (mul_pos F.positive (zero_lt_one.trans hr)) hscale hpotential

theorem exteriorMap_logEnergy {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E) :
    logEnergy E = ((-Real.log F.c : ℝ) : EReal) := by
  calc
    logEnergy E = logEnergy (⋂ n : ℕ, exteriorLevel F (exteriorLevelRadius n)) :=
      congrArg logEnergy (exteriorLevel_iInter_eq F).symm
    _ = ⨆ n : ℕ, logEnergy (exteriorLevel F (exteriorLevelRadius n)) :=
      logEnergy_iInter_of_isCompact _ (fun n =>
        exteriorLevel_isCompact hE F (exteriorLevelRadius_one_lt n))
        (exteriorLevel_antitone_radius_sequence F)
    _ = ⨆ n : ℕ, ((-Real.log (F.c * exteriorLevelRadius n) : ℝ) : EReal) :=
      congrArg (fun a : ℕ → EReal => ⨆ n, a n)
        (funext fun n => exteriorLevel_logEnergy hE F (exteriorLevelRadius_one_lt n))
    _ = ((-Real.log F.c : ℝ) : EReal) := iSup_neg_log_exteriorLevelRadius F.positive

theorem exteriorLevel_area_identity {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    (volume (exteriorLevel F r)).toReal =
      Real.pi * F.c ^ 2 * (r ^ 2 - ∑' n, exteriorDampedCoeff F r n) := by
  let A : ℝ → ℝ := fun R => (volume (exteriorLevel F R)).toReal
  let S : ℝ → ℝ := fun R => ∑' n, exteriorDampedCoeff F R n
  let k : ℝ := Real.pi * F.c ^ 2
  have hz : Tendsto (fun R : ℝ => A R - k * R ^ 2 + k * S R) atTop (𝓝 0) := by
    simpa only [A, S, k, mul_zero, add_zero] using
      (exteriorLevel_area_asymptotic hE F).add
        ((exteriorDampedCoeff_tsum_tendsto_zero F).const_mul k)
  have heq : (fun _ : ℝ => A r - k * r ^ 2 + k * S r) =ᶠ[atTop]
      (fun R => A R - k * R ^ 2 + k * S R) := by
    filter_upwards [eventually_gt_atTop r] with R hrR
    have ha := (exteriorAnnulus_jacobian hE F hr hrR).trans
      ((exteriorAnnulus_polar F hr hrR).trans (exteriorAnnulus_integrate_coeffs F hr hrR))
    change A R - A r = k * (R ^ 2 - r ^ 2 + S r - S R) at ha
    change A r - k * r ^ 2 + k * S r = A R - k * R ^ 2 + k * S R
    linear_combination -ha
  have hconstant : A r - k * r ^ 2 + k * S r = 0 :=
    tendsto_nhds_unique tendsto_const_nhds ((tendsto_congr' heq).mpr hz)
  change A r = k * (r ^ 2 - S r)
  linear_combination hconstant

theorem exteriorMap_gronwall_area {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) ∧
    (volume E).toReal = Real.pi * F.c ^ 2 *
      (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) := by
  have h := gronwall_area_boundary_limit
    (mul_pos Real.pi_pos (pow_pos F.positive 2)) (exteriorWeightedCoeff F)
    (fun n => by unfold exteriorWeightedCoeff; positivity)
    (fun r => (volume (exteriorLevel F r)).toReal)
    (fun _ hr => ⟨exteriorDampedCoeff_summable F hr, exteriorLevel_area_identity hE F hr⟩)
    (exteriorLevel_area_tendsto hE F)
  refine ⟨?_, ?_⟩
  · change Summable (exteriorWeightedCoeff F)
    exact h.1
  · simpa only [exteriorWeightedCoeff] using h.2

/-- Assembly with the frozen statement of Lemma 3.1. -/
theorem exterior_area_of_decomposition (E : Set ℂ) (hE : FilledRectifiableJordanSet E)
    (F : ExteriorMap E) :
    logCapacity E = ENNReal.ofReal F.c ∧
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) ∧
    (volume E).toReal = Real.pi * F.c ^ 2 *
      (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) := by
  refine ⟨?_, exteriorMap_gronwall_area hE.1 F⟩
  unfold logCapacity
  rw [exteriorMap_logEnergy hE.1 F, ← EReal.coe_neg, neg_neg, EReal.exp_coe,
    Real.exp_log F.positive]

end RigidityBubbles
