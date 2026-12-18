module

public import RigidityBubbles.Potential.LogEnergyApproximation

/-!
# Signed logarithmic energy of a compactly supported probability

In the variational problem of Theorem 1.2 (`thm:exact-threshold`),
the kernel is minus the logarithm of distance, with value `⊤` on
the diagonal. Its negative part is bounded on a compact set.
`measureLogEnergy_eq_signed` removes the finite shift and identifies
the energy with the difference of the two product integrals.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- Joint measurability of the shifted logarithmic kernel with its infinite diagonal. -/
theorem shiftedLogKernel_measurable (E : Set ℂ) :
    Measurable (fun p : ℂ × ℂ => shiftedLogKernel E p.1 p.2) := by
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    (measurable_const.div (measurable_fst.dist measurable_snd)).log.ennreal_ofReal

/-- Tonelli identifies the iterated shifted energy with the product integral. -/
theorem shiftedLogPairIntegral_eq_prod (E : Set ℂ) (μ ν : ProbabilityMeasure ℂ) :
    shiftedLogPairIntegral E μ ν =
      ∫⁻ p, shiftedLogKernel E p.1 p.2 ∂(μ : Measure ℂ).prod (ν : Measure ℂ) := by
  exact (lintegral_prod _ (shiftedLogKernel_measurable E).aemeasurable).symm

/-- Positive part of minus log distance, including the infinite singularity. -/
def logKernelPositive (p : ℂ × ℂ) : ENNReal :=
  if p.1 = p.2 then ⊤ else ENNReal.ofReal (-Real.log (dist p.1 p.2))

/-- Negative part of minus log distance, zero on the diagonal since `Real.log 0 = 0`. -/
def logKernelNegative (p : ℂ × ℂ) : ENNReal :=
  ENNReal.ofReal (Real.log (dist p.1 p.2))

/-- The positive part of the logarithmic kernel is measurable. -/
theorem logKernelPositive_measurable : Measurable logKernelPositive := by
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    (measurable_fst.dist measurable_snd).log.neg.ennreal_ofReal

/-- The negative part of the logarithmic kernel is measurable. -/
theorem logKernelNegative_measurable : Measurable logKernelNegative := by
  exact (measurable_fst.dist measurable_snd).log.ennreal_ofReal

/-- The two nonnegative decompositions agree on the compact set. Keeping the
negative part on the left avoids any subtraction of infinite values. -/
theorem shiftedLogKernel_add_negative {E : Set ℂ} (hE : IsCompact E)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) :
    shiftedLogKernel E x y + logKernelNegative (x, y) =
      logKernelPositive (x, y) + ENNReal.ofReal (Real.log (energyScale E)) := by
  by_cases hxy : x = y
  · simp [shiftedLogKernel, logKernelPositive, hxy]
  have hd := dist_pos.mpr hxy
  have hs : 1 ≤ energyScale E := le_max_left _ _
  have hs' : 0 < energyScale E := zero_lt_one.trans_le hs
  have hlog := Real.log_nonneg hs
  have hle := Real.log_le_log hd (dist_le_energyScale_of_isCompact hE hx hy)
  simp only [shiftedLogKernel, logKernelPositive, logKernelNegative, ite_eq_right hxy,
    Real.log_div hs'.ne' hd.ne']
  rcases le_total 0 (Real.log (dist x y)) with h | h
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), zero_add,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hle) h, sub_add_cancel]
  · rw [ENNReal.ofReal_eq_zero.mpr h, add_zero,
      ← ENNReal.ofReal_add (neg_nonneg.mpr h) hlog, add_comm, sub_eq_add_neg]

/-- A supported probability gives full product mass to pairs from the compact set. -/
private theorem supportedProbability_prod_ae_mem {E : Set ℂ} (hE : IsCompact E)
    {μ : ProbabilityMeasure ℂ} (hμ : μ ∈ supportedProbabilities E) :
    ∀ᵐ p ∂(μ : Measure ℂ).prod (μ : Measure ℂ), p.1 ∈ E ∧ p.2 ∈ E := by
  have hm := hE.isClosed.measurableSet
  have ha := supportedProbability_ae_mem hE μ hμ
  apply (Measure.ae_prod_iff_ae_ae (hm.prod hm)).mpr
  filter_upwards [ha] with x hx
  filter_upwards [ha] with y hy
  exact ⟨hx, hy⟩

/-- The negative part has finite integral, bounded by the logarithm of the scale. -/
theorem logKernelNegative_integral_le {E : Set ℂ} (hE : IsCompact E)
    {μ : ProbabilityMeasure ℂ} (hμ : μ ∈ supportedProbabilities E) :
    (∫⁻ p, logKernelNegative p ∂(μ : Measure ℂ).prod (μ : Measure ℂ)) ≤
      ENNReal.ofReal (Real.log (energyScale E)) := by
  refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.log (energyScale E))) ?_) ?_
  · filter_upwards [supportedProbability_prod_ae_mem hE hμ] with p hp
    apply ENNReal.ofReal_mono
    by_cases h : p.1 = p.2
    · rw [h, dist_self, Real.log_zero]
      exact Real.log_nonneg (le_max_left _ _)
    exact Real.log_le_log (dist_pos.mpr h) (dist_le_energyScale_of_isCompact hE hp.1 hp.2)
  · simp [lintegral_const]

/-- Integration preserves the nonnegative decomposition because the product has mass one. -/
private theorem shiftedLogPairIntegral_add_negative {E : Set ℂ} (hE : IsCompact E)
    {μ : ProbabilityMeasure ℂ} (hμ : μ ∈ supportedProbabilities E) :
    shiftedLogPairIntegral E μ μ +
      (∫⁻ p, logKernelNegative p ∂(μ : Measure ℂ).prod (μ : Measure ℂ)) =
    (∫⁻ p, logKernelPositive p ∂(μ : Measure ℂ).prod (μ : Measure ℂ)) +
      ENNReal.ofReal (Real.log (energyScale E)) := by
  rw [shiftedLogPairIntegral_eq_prod, ← lintegral_add_right _ logKernelNegative_measurable]
  calc
    _ = ∫⁻ p, (logKernelPositive p + ENNReal.ofReal (Real.log (energyScale E)))
        ∂(μ : Measure ℂ).prod (μ : Measure ℂ) := by
      apply lintegral_congr_ae
      filter_upwards [supportedProbability_prod_ae_mem hE hμ] with p hp
      exact shiftedLogKernel_add_negative hE hp.1 hp.2
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const]; simp

/-- The shifted energy equals the signed integral of minus log distance. The negative
part is finite, while the positive part includes the diagonal and may be infinite. -/
theorem measureLogEnergy_eq_signed {E : Set ℂ} (hE : IsCompact E)
    {μ : ProbabilityMeasure ℂ} (hμ : μ ∈ supportedProbabilities E) :
    measureLogEnergy E μ =
      ((∫⁻ p, logKernelPositive p ∂(μ : Measure ℂ).prod (μ : Measure ℂ)) : EReal) -
      ((∫⁻ p, logKernelNegative p ∂(μ : Measure ℂ).prod (μ : Measure ℂ)) : EReal) := by
  let N := ∫⁻ p, logKernelNegative p ∂(μ : Measure ℂ).prod (μ : Measure ℂ)
  let P := ∫⁻ p, logKernelPositive p ∂(μ : Measure ℂ).prod (μ : Measure ℂ)
  let L := Real.log (energyScale E)
  have hL : 0 ≤ L := Real.log_nonneg (le_max_left _ _)
  have hn : N ≠ ⊤ := (lt_of_le_of_lt (logKernelNegative_integral_le hE hμ)
    ENNReal.ofReal_lt_top).ne
  have h : (shiftedLogPairIntegral E μ μ : EReal) + (N.toReal : EReal) = (P : EReal) + L := by
    rw [EReal.coe_ennreal_toReal hn, ← EReal.coe_ennreal_add,
      shiftedLogPairIntegral_add_negative hE hμ, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
      max_eq_left hL]
  have hs (x : EReal) (a b : ℝ) : x - (a : EReal) - b = x - b - a :=
    add_right_comm x (-(a : EReal)) (-(b : EReal))
  change (shiftedLogPairIntegral E μ μ : EReal) - L = (P : EReal) - (N : EReal)
  rw [← EReal.coe_ennreal_toReal hn]
  calc
    _ = ((shiftedLogPairIntegral E μ μ : EReal) + (N.toReal : EReal)) - N.toReal - L := by
      rw [EReal.add_sub_cancel_right]
    _ = _ := by rw [h, hs, EReal.add_sub_cancel_right]

/-- The finite shift gives a lower bound for the infimum, even for the empty family. -/
theorem logEnergy_lower_bound (E : Set ℂ) :
    -(Real.log (energyScale E) : EReal) ≤ logEnergy E := by
  apply le_sInf
  rintro _ ⟨μ, _, rfl⟩
  change -(Real.log (energyScale E) : EReal) ≤
    (shiftedLogPairIntegral E μ μ : EReal) - (Real.log (energyScale E) : EReal)
  simpa only [zero_sub] using
    EReal.sub_le_sub (EReal.coe_ennreal_nonneg (shiftedLogPairIntegral E μ μ))
      (le_refl (Real.log (energyScale E) : EReal))

end RigidityBubbles
