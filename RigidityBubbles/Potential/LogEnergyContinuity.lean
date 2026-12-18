module

public import RigidityBubbles.Potential.LogEnergyApproximation
public import RigidityBubbles.Potential.ProbabilityCompactness
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Continuity of logarithmic energy

For Lemma 3.1, `measureLogEnergy_lowerSemicontinuous` proves weak lower
semicontinuity of the probability energy. `logEnergy_iInter_of_isCompact`
gives the energy of the intersection of decreasing compact sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction

namespace RigidityBubbles

/-- Each bounded truncated pair integral is continuous under weak convergence
of the probability measure. -/
theorem shiftedLogTruncation_selfIntegral_continuous (K : Set ℂ) (n : ℕ) :
    Continuous (fun μ : ProbabilityMeasure ℂ =>
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (shiftedLogTruncation K n x y)
        ∂(μ : Measure ℂ) ∂(μ : Measure ℂ)) := by
  obtain ⟨hc, C, hC⟩ := shiftedLogTruncation_continuous_bounded K n
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  let g : C(ℂ × ℂ, ℝ≥0) := ⟨fun p => Real.toNNReal (shiftedLogTruncation K n p.1 p.2),
    continuous_real_toNNReal.comp hc⟩
  have hg (p : ℂ × ℂ) : (g p : ℝ) ≤ C := by
    change (Real.toNNReal (shiftedLogTruncation K n p.1 p.2) : ℝ) ≤ C
    rw [Real.coe_toNNReal']
    exact max_le ((le_abs_self _).trans (hC p.1 p.2)) hC0
  let b : (ℂ × ℂ) →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound g (2 * C) (by
    intro p q
    rw [NNReal.dist_eq]
    apply abs_le.mpr
    have hp := hg p
    have hq := hg q
    have hp0 : 0 ≤ (g p : ℝ) := (g p).coe_nonneg
    have hq0 : 0 ≤ (g q : ℝ) := (g q).coe_nonneg
    constructor <;> linarith)
  have hprod : Continuous (fun μ : ProbabilityMeasure ℂ => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hcont := (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction b).comp hprod
  have heq (μ : ProbabilityMeasure ℂ) :
      (∫⁻ p, (b p : ENNReal) ∂((μ.prod μ : ProbabilityMeasure (ℂ × ℂ)) : Measure (ℂ × ℂ))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (shiftedLogTruncation K n x y)
        ∂(μ : Measure ℂ) ∂(μ : Measure ℂ) := by
    rw [ProbabilityMeasure.toMeasure_prod]
    rw [lintegral_prod _ (by fun_prop)]
    rfl
  change Continuous (fun μ : ProbabilityMeasure ℂ =>
    ∫⁻ p, (b p : ENNReal) ∂((μ.prod μ : ProbabilityMeasure (ℂ × ℂ)) : Measure (ℂ × ℂ))) at hcont
  convert hcont using 1
  exact funext fun μ => (heq μ).symm

theorem measureLogEnergy_lowerSemicontinuous (K : Set ℂ) :
    LowerSemicontinuous (measureLogEnergy K) := by
  have hpair : LowerSemicontinuous (fun μ : ProbabilityMeasure ℂ => shiftedLogPairIntegral K μ μ) := by
    have hsup : LowerSemicontinuous (fun μ : ProbabilityMeasure ℂ => ⨆ n : ℕ,
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (shiftedLogTruncation K n x y)
          ∂(μ : Measure ℂ) ∂(μ : Measure ℂ)) :=
      lowerSemicontinuous_iSup (fun n => (shiftedLogTruncation_selfIntegral_continuous K n).lowerSemicontinuous)
    simpa only [← shiftedLogPairIntegral_iSup_truncations] using hsup
  have he : LowerSemicontinuous (fun μ : ProbabilityMeasure ℂ => (shiftedLogPairIntegral K μ μ : EReal)) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hpair EReal.coe_ennreal_strictMono.monotone
  have hc : LowerSemicontinuous (fun _ : ProbabilityMeasure ℂ => (-(Real.log (energyScale K)) : EReal)) :=
    continuous_const.lowerSemicontinuous
  have h : LowerSemicontinuous (fun μ : ProbabilityMeasure ℂ =>
      (shiftedLogPairIntegral K μ μ : EReal) + (-(Real.log (energyScale K)) : EReal)) :=
    he.add' hc (fun μ => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
      (Or.inr (EReal.coe_ne_top _)))
  change LowerSemicontinuous (fun μ : ProbabilityMeasure ℂ =>
    (shiftedLogPairIntegral K μ μ : EReal) - (Real.log (energyScale K) : EReal))
  simpa only [sub_eq_add_neg] using h


/-- A probability supported by a set remains supported by every larger set. -/
theorem supportedProbabilities_mono {E K : Set ℂ} (hEK : E ⊆ K) :
    supportedProbabilities E ⊆ supportedProbabilities K := by
  intro μ hμ
  have hm : (μ : Measure ℂ) E = 1 := hμ
  change (μ : Measure ℂ) K = 1
  apply le_antisymm
  · simpa using (measure_mono (show K ⊆ Set.univ from Set.subset_univ K) :
      (μ : Measure ℂ) K ≤ (μ : Measure ℂ) Set.univ)
  · simpa [hm] using (measure_mono hEK : (μ : Measure ℂ) E ≤ (μ : Measure ℂ) K)

/-- Full mass on every set of a countable family is full mass on its intersection. -/
theorem supportedProbabilities_iInter (K : ℕ → Set ℂ) (hK : ∀ n, IsCompact (K n)) :
    supportedProbabilities (⋂ n, K n) = ⋂ n, supportedProbabilities (K n) := by
  ext μ
  constructor
  · intro hμ
    simp only [Set.mem_iInter]
    intro n
    exact supportedProbabilities_mono (Set.iInter_subset K n) hμ
  · intro hμ
    have ha (n : ℕ) : ∀ᵐ x ∂(μ : Measure ℂ), x ∈ K n :=
      supportedProbability_ae_mem (hK n) μ (Set.mem_iInter.mp hμ n)
    have hall : ∀ᵐ x ∂(μ : Measure ℂ), x ∈ ⋂ n, K n := by
      filter_upwards [ae_all_iff.2 ha] with x hx
      exact Set.mem_iInter.mpr hx
    have hmeas : MeasurableSet (⋂ n, K n) := MeasurableSet.iInter fun n => (hK n).isClosed.measurableSet
    exact (mem_ae_iff_prob_eq_one hmeas).1 hall

/-- Enlarging a compact set weakens its logarithmic energy infimum. -/
theorem logEnergy_antitone_of_compact_subset {E K : Set ℂ} (hE : IsCompact E)
    (hK : IsCompact K) (hEK : E ⊆ K) : logEnergy K ≤ logEnergy E := by
  unfold logEnergy
  apply le_sInf
  rintro z ⟨μ, hμ, rfl⟩
  have hμK : μ ∈ supportedProbabilities K := supportedProbabilities_mono hEK hμ
  have hle : sInf (measureLogEnergy K '' supportedProbabilities K) ≤ measureLogEnergy K μ :=
    sInf_le ⟨μ, hμK, rfl⟩
  exact hle.trans_eq (measureLogEnergy_restrict_scale hE hK hEK hμ)

theorem logEnergy_iInter_of_isCompact (K : ℕ → Set ℂ) (hK : ∀ n, IsCompact (K n))
    (hanti : Antitone K) :
    logEnergy (⋂ n : ℕ, K n) = ⨆ n : ℕ, logEnergy (K n) := by
  have hI : IsCompact (⋂ n, K n) :=
    (hK 0).of_isClosed_subset (isClosed_iInter fun n => (hK n).isClosed)
      (Set.iInter_subset K 0)
  apply le_antisymm
  · by_contra hn
    have hlt : (⨆ n, logEnergy (K n)) < logEnergy (⋂ n, K n) := lt_of_not_ge hn
    obtain ⟨b, hb, hbI⟩ := exists_between hlt
    let T : ℕ → Set (ProbabilityMeasure ℂ) := fun n =>
      supportedProbabilities (K n) ∩ {μ | measureLogEnergy (K 0) μ ≤ b}
    have hclosed (n : ℕ) : IsClosed (T n) :=
      (supportedProbabilities_isCompact (hK n)).isClosed.inter
        ((measureLogEnergy_lowerSemicontinuous (K 0)).isClosed_preimage b)
    have hnon (n : ℕ) : (T n).Nonempty := by
      have hnlt : logEnergy (K n) < b := (le_iSup (fun n => logEnergy (K n)) n).trans_lt hb
      obtain ⟨_, ⟨μ, hμ, rfl⟩, hμlt⟩ := sInf_lt_iff.mp hnlt
      refine ⟨μ, hμ, ?_⟩
      have heq := measureLogEnergy_restrict_scale (hK n) (hK 0) (hanti (Nat.zero_le n)) hμ
      exact (heq.trans_lt hμlt).le
    have hdec (n : ℕ) : T (n + 1) ⊆ T n := by
      rintro μ ⟨hμ, he⟩
      exact ⟨supportedProbabilities_mono (hanti (Nat.le_succ n)) hμ, he⟩
    have hc : IsCompact (T 0) :=
      (supportedProbabilities_isCompact (hK 0)).of_isClosed_subset (hclosed 0) Set.inter_subset_left
    obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T hdec hnon hc hclosed
    have hsupport : μ ∈ supportedProbabilities (⋂ n, K n) := by
      rw [supportedProbabilities_iInter K hK]
      exact Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hμ n).1
    have henergy : measureLogEnergy (K 0) μ ≤ b := (Set.mem_iInter.mp hμ 0).2
    have heq := measureLogEnergy_restrict_scale hI (hK 0) (Set.iInter_subset K 0) hsupport
    have hbound : logEnergy (⋂ n, K n) ≤ b := by
      calc
        logEnergy (⋂ n, K n) ≤ measureLogEnergy (⋂ n, K n) μ :=
          sInf_le ⟨μ, hsupport, rfl⟩
        _ = measureLogEnergy (K 0) μ := heq.symm
        _ ≤ b := henergy
    exact (not_le_of_gt hbI) hbound
  · exact iSup_le fun n => logEnergy_antitone_of_compact_subset hI (hK n) (Set.iInter_subset K n)

end RigidityBubbles

#print axioms RigidityBubbles.measureLogEnergy_lowerSemicontinuous
#print axioms RigidityBubbles.logEnergy_iInter_of_isCompact

#print axioms RigidityBubbles.shiftedLogTruncation_selfIntegral_continuous

#print axioms RigidityBubbles.supportedProbabilities_iInter
#print axioms RigidityBubbles.logEnergy_antitone_of_compact_subset
