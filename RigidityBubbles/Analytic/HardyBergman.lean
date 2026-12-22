module

public import RigidityBubbles.Analytic.BurbeaProduct
public import Mathlib.Tactic.NormNum

/-!
# Hardy–Bergman estimate

Lemma 5.4 (`lem:hardy-bergman-estimate`). As in the paper, the normalised square
root `g` of `1 - q` is written as `g = 1 + z² v`, Parseval's identity gives the
Hardy norms of `v` and `g + 1`, and Burbea's product inequality is applied to
`q / z² = -(g + 1) v`. In the equality case both factors are multiples of one
Szegő kernel. The vanishing linear coefficient of `g + 1` then makes them constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RigidityBubbles

/-- The equality case of Lemma 5.4: if `g + 1` and `v` are multiples of the same
Szegő kernel, `g' 0 = 0` and `g = 1 + z² v`, then `v` vanishes. -/
private theorem szego_pair_absurd {g v : ℂ → ℂ} {C₁ C₂ ζ : ℂ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hg1 : deriv g 0 = 0)
    (hgv : Set.EqOn g (fun z => 1 + z ^ 2 * v z) unitDisk)
    (hf : Set.EqOn (fun z => g z + 1) (fun z => C₁ / (1 - conj ζ * z)) unitDisk)
    (hv : Set.EqOn v (fun z => C₂ / (1 - conj ζ * z)) unitDisk) : False := by
  have hopen : IsOpen unitDisk := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  -- The linear coefficient of `g + 1` vanishes, so `ζ = 0`.
  have hderiv : HasDerivAt (fun z : ℂ => C₁ / (1 - conj ζ * z)) (C₁ * conj ζ) 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul (conj ζ)).const_sub 1).inv (by simp)
    have h' := h.const_mul C₁
    simpa [div_eq_mul_inv] using h'
  have hlin : C₁ * conj ζ = 0 := by
    rw [← hderiv.deriv, ← (hf.eventuallyEq_of_mem (hopen.mem_nhds h0)).deriv_eq,
      deriv_add_const, hg1]
  have hζ : conj ζ = 0 := (mul_eq_zero.mp hlin).resolve_left hC₁
  -- Both functions are constant, and `g + 1 = 2 + z² v` contradicts `v ≠ 0`.
  have hhalf : (1 / 2 : ℂ) ∈ unitDisk := by norm_num [unitDisk]
  have hf0 := hf h0
  have hfh := hf hhalf
  have hvh := hv hhalf
  have hg0 := hgv h0
  have hgh := hgv hhalf
  simp only [hζ, zero_mul, sub_zero, div_one] at hf0 hfh hvh
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at hg0
  apply hC₂
  rw [← hvh]
  rw [hgh] at hfh
  rw [hg0] at hf0
  linear_combination 4 * hfh - 4 * hf0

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
  -- The normalised square root and its norm.
  obtain ⟨g, hg, hg0, hg1, hsq⟩ := exists_normalized_disk_square_root q hq hq0 hq1 hz
  obtain ⟨hgc, hc0', hc1'⟩ := diskTaylorCoeff_spec hg
  have hc0 : diskTaylorCoeff g 0 = 1 := hc0'.trans hg0
  have hc1 : diskTaylorCoeff g 1 = 0 := hc1'.trans hg1
  let M := (hardyH1 (fun z => 1 - q z)).toReal
  have hgM : hardyH2Sq g = hardyH1 (fun z => 1 - q z) := hardyH2Sq_eq_hardyH1_of_diskSquare hsq
  have hcM : coeffSqSum (diskTaylorCoeff g) = hardyH1 (fun z => 1 - q z) :=
    (hardyH2Sq_eq_coeffSqSum hgc).symm.trans hgM
  -- The factorisation `g = 1 + z² v` and `q / z² = -(g + 1) v`.
  obtain ⟨v, hvb, hgv'⟩ := diskSeries_tail_two hgc
  have hv : AnalyticOnNhd ℂ v unitDisk := diskSeries_analytic hvb
  have hgv : Set.EqOn g (fun z => 1 + z ^ 2 * v z) unitDisk := by
    intro z hz'
    simpa [hc0, hc1] using hgv' hz'
  have hga : DiskSeries (fun z => g z + 1) (addConstantCoeff (diskTaylorCoeff g) 1) :=
    diskSeries_add_const hgc 1
  have hf : AnalyticOnNhd ℂ (fun z => g z + 1) unitDisk := diskSeries_analytic hga
  have hquot : Set.EqOn (quadraticQuotient q) (fun z => -((g z + 1) * v z)) unitDisk :=
    quadraticQuotient_eq_neg_product_onDisk hv hg hsq hgv
  have hqA : AnalyticOnNhd ℂ (quadraticQuotient q) unitDisk :=
    diskSeries_analytic (diskSeries_neg_product hga hvb hquot)
  -- Parseval's identity for `v` and `g + 1`.
  obtain ⟨hM, haM, hbM⟩ := coeffSqSum_addConst_tail _ hc0 hc1 (hcM.symm ▸ hH.2)
  rw [hcM] at hM haM hbM
  have hfM : hardyH2Sq (fun z => g z + 1) = ENNReal.ofReal (M + 3) :=
    (hardyH2Sq_eq_coeffSqSum hga).trans haM
  have hvM : hardyH2Sq v = ENNReal.ofReal (M - 1) := (hardyH2Sq_eq_coeffSqSum hvb).trans hbM
  have hM₁ : 0 ≤ M - 1 := sub_nonneg.mpr hM
  have hM₃ : 0 ≤ M + 3 := add_nonneg ENNReal.toReal_nonneg (by norm_num)
  have hR : 0 ≤ (M - 1) * (M + 3) := mul_nonneg hM₁ hM₃
  have hprod : hardyH2Sq (fun z => g z + 1) * hardyH2Sq v =
      ENNReal.ofReal ((M - 1) * (M + 3)) := by
    rw [hfM, hvM, mul_comm (ENNReal.ofReal (M + 3)), ← ENNReal.ofReal_mul hM₁]
  have hberg : bergmanA2Sq (quadraticQuotient q) = bergmanA2Sq (fun z => (g z + 1) * v z) := by
    rw [bergmanA2Sq_mul_eq_weightedCoeffSqSum hga hvb,
      bergmanA2Sq_eq_weightedCoeffSqSum (diskSeries_neg_product hga hvb hquot)]
    simp [weightedCoeffSqSum]
  -- Burbea's product inequality.
  have hle : bergmanA2Sq (quadraticQuotient q) ≤ ENNReal.ofReal ((M - 1) * (M + 3)) := by
    rw [hberg, ← hprod]
    exact burbea_product_le hf hv
  have hfin : bergmanA2Sq (quadraticQuotient q) < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
  rw [ENNReal.toReal_ofReal hR] at hreal
  refine ⟨⟨hqA, hfin⟩, hM, hreal, ?_⟩
  constructor
  · intro heq
    have hvzero : ∀ z ∈ unitDisk, v z = 0 := by
      by_contra hne
      push Not at hne
      have hzero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
      have hsharp : bergmanA2Sq (fun z => (g z + 1) * v z) =
          hardyH2Sq (fun z => g z + 1) * hardyH2Sq v := by
        rw [← hberg, hprod, ← heq, ENNReal.ofReal_toReal hfin.ne]
      obtain ⟨C₁, C₂, ζ, hC₁, hC₂, _, hf', hv'⟩ := burbea_product_eq hf hv
        (hfM ▸ ENNReal.ofReal_lt_top) (hvM ▸ ENNReal.ofReal_lt_top)
        ⟨0, hzero, by norm_num [hg0]⟩ hne hsharp
      exact szego_pair_absurd hC₁ hC₂ hg1 hgv hf' hv'
    intro z hz'
    have hgone : g z = 1 := by simpa [hvzero z hz'] using hgv hz'
    have h := hsq hz'
    change g z ^ 2 = 1 - q z at h
    rw [hgone] at h
    linear_combination h
  · intro hzero
    obtain ⟨hH1, hA2⟩ := hardy_bergman_zero_values q hzero
    simp [hH1, hA2]

end RigidityBubbles
