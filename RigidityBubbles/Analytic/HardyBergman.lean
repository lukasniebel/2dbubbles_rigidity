module

public import RigidityBubbles.Analytic.Coefficients
public import Mathlib.Tactic.NormNum

/-! # Hardy–Bergman estimate -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- Lemma 5.4: the Hardy–Bergman estimate and its equality case. -/
theorem hardy_bergman_estimate (q : ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ q unitDisk) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hz : ∀ z ∈ unitDisk, 1 - q z ≠ 0)
    (hH : MemHardyH1 (fun z => 1 - q z)) :
    MemBergmanA2 (quadraticQuotient q) ∧
    1 ≤ (hardyH1 (fun z => 1 - q z)).toReal ∧
    (bergmanA2Sq (quadraticQuotient q)).toReal ≤
      ((hardyH1 (fun z => 1 - q z)).toReal - 1) *
        ((hardyH1 (fun z => 1 - q z)).toReal + 3) ∧
    ((bergmanA2Sq (quadraticQuotient q)).toReal =
      ((hardyH1 (fun z => 1 - q z)).toReal - 1) *
        ((hardyH1 (fun z => 1 - q z)).toReal + 3) ↔
      ∀ z ∈ unitDisk, q z = 0) := by
  obtain ⟨g, hg, hg0, hg1, hsq⟩ := exists_normalized_disk_square_root q hq hq0 hq1 hz
  let c := diskTaylorCoeff g
  let a := addConstantCoeff c 1
  let b : ℕ → ℂ := fun n => c (n + 2)
  obtain ⟨hgc', hc0', hc1'⟩ := diskTaylorCoeff_spec hg
  have hgc : DiskSeries g c := hgc'
  have hc0 : c 0 = 1 := hc0'.trans hg0
  have hc1 : c 1 = 0 := hc1'.trans hg1
  obtain ⟨v, hvb, hgv'⟩ := diskSeries_tail_two hgc
  have hgv : Set.EqOn g (fun z => 1 + z ^ 2 * v z) unitDisk := by
    intro z hz'
    simpa [hc0, hc1] using hgv' hz'
  have hga : DiskSeries (fun z => g z + 1) a := diskSeries_add_const hgc 1
  have hquot := quadraticQuotient_eq_neg_product_onDisk (diskSeries_analytic hvb) hg hsq hgv
  have hqb := diskSeries_neg_product hga hvb hquot
  have hberg : bergmanA2Sq (quadraticQuotient q) =
      weightedCoeffSqSum (diskConvolution a b) := by
    simpa [weightedCoeffSqSum] using bergmanA2Sq_eq_weightedCoeffSqSum hqb
  have hcM : coeffSqSum c = hardyH1 (fun z => 1 - q z) :=
    (hardyH2Sq_eq_coeffSqSum hgc).symm.trans (hardyH2Sq_eq_hardyH1_of_diskSquare hsq)
  have hcfin : coeffSqSum c < ⊤ := hcM.symm ▸ hH.2
  let M := (hardyH1 (fun z => 1 - q z)).toReal
  obtain ⟨hM, haM, hbM⟩ := coeffSqSum_addConst_tail c hc0 hc1 hcfin
  rw [hcM] at hM haM hbM
  have haM' : coeffSqSum a = ENNReal.ofReal (M + 3) := haM
  have hbM' : coeffSqSum b = ENNReal.ofReal (M - 1) := hbM
  have hM₁ : 0 ≤ M - 1 := sub_nonneg.mpr hM
  have hM₃ : 0 ≤ M + 3 := add_nonneg ENNReal.toReal_nonneg (by norm_num)
  have hR : 0 ≤ (M - 1) * (M + 3) := mul_nonneg hM₁ hM₃
  have hprod : coeffSqSum a * coeffSqSum b = ENNReal.ofReal ((M - 1) * (M + 3)) := by
    rw [haM', hbM', mul_comm (ENNReal.ofReal (M + 3)), ← ENNReal.ofReal_mul hM₁]
  have hle : bergmanA2Sq (quadraticQuotient q) ≤ ENNReal.ofReal ((M - 1) * (M + 3)) := by
    rw [hberg, ← hprod]
    exact weightedCoeffSqSum_convolution_le a b
  have hfin : bergmanA2Sq (quadraticQuotient q) < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
  rw [ENNReal.toReal_ofReal hR] at hreal
  refine ⟨⟨diskSeries_analytic hqb, hfin⟩, hM, hreal, ?_⟩
  constructor
  · intro heq
    have hsum : weightedCoeffSqSum (diskConvolution a b) = coeffSqSum a * coeffSqSum b := by
      rw [← hberg, hprod, ← heq, ENNReal.ofReal_toReal hfin.ne]
    have ha0 : a 0 = 2 := by norm_num [a, addConstantCoeff, hc0]
    have ha1 : a 1 = 0 := by simp [a, addConstantCoeff, hc1]
    have ha2 : a 2 = b 0 := by simp [a, b, addConstantCoeff]
    have hafin : coeffSqSum a < ⊤ := haM'.symm ▸ ENNReal.ofReal_lt_top
    have hbfin : coeffSqSum b < ⊤ := hbM'.symm ▸ ENNReal.ofReal_lt_top
    have hbzero := weightedCoeffSqSum_convolution_eq_forces_zero ha0 ha1 ha2 hafin hbfin hsum
    intro z hz'
    have hvzero := eq_zero_of_diskSeries_coeff_zero hvb hbzero z hz'
    have hgone : g z = 1 := by simpa [hvzero] using hgv hz'
    have h := hsq hz'
    change g z ^ 2 = 1 - q z at h
    rw [hgone] at h
    linear_combination h
  · intro hzero
    obtain ⟨hH1, hA2⟩ := hardy_bergman_zero_values q hzero
    simp [hH1, hA2]

end RigidityBubbles

#print axioms RigidityBubbles.hardy_bergman_estimate
