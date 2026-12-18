module

public import RigidityBubbles.Conformal.Exterior
public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import RigidityBubbles.Conformal.HardyPerimeter
public import RigidityBubbles.Analytic.Coefficients
public import RigidityBubbles.Potential.Perimeter

/-! # Coefficients for the perimeter–Hardy bridge

The coefficient function and the area and perimeter identities of Lemma 5.3
(`lem:perimeter-hardy`). The boundary argument uses Poisson smoothing of the
Laurent boundary trace and the analytic square root of the reciprocal derivative.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The coefficient function `∑ n βₙ z^(n+1)` of a normalized exterior map.
The convergence of this total series on the disk is asserted separately below. -/
def exteriorCoefficientFunction {E : Set ℂ} (F : ExteriorMap E) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * F.β (n + 1) * z ^ (n + 2)

/-- The coefficient function is the negative tail of the reciprocal derivative
series. This is a pointwise series identity on the open disk. -/
theorem exteriorCoefficientFunction_hasSum {E : Set ℂ} (F : ExteriorMap E)
    {D : ℂ → ℂ} (hD : DiskSeries D (exteriorDerivativeCoeff F))
    {z : ℂ} (hz : z ∈ unitDisk) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * F.β (n + 1) * z ^ (n + 2))
      (1 - D z) := by
  have ht := (hasSum_nat_add_iff' 2).2 (hD z hz)
  have hn := ht.neg
  convert hn using 1
  · funext n
    simp [exteriorDerivativeCoeff]
    ring
  · simp [exteriorDerivativeCoeff, Finset.sum_range_succ]

/-- The coefficient function converges on the unit disk and identifies with
one minus the reciprocal derivative series. -/
theorem exteriorCoefficientFunction_eq {E : Set ℂ} (F : ExteriorMap E)
    {D : ℂ → ℂ} (hD : DiskSeries D (exteriorDerivativeCoeff F))
    {z : ℂ} (hz : z ∈ unitDisk) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * F.β (n + 1) * z ^ (n + 2)) ∧
      exteriorCoefficientFunction F z = 1 - D z := by
  have hs := exteriorCoefficientFunction_hasSum F hD hz
  exact ⟨hs.summable, hs.tsum_eq⟩

/-- The exterior area identity gives the normalized weighted coefficient sum. -/
theorem exterior_weighted_coeff_area (E : Set ℂ) (hE : FilledRectifiableJordanSet E)
    (F : ExteriorMap E) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) =
      1 - (volume E).toReal / (Real.pi * F.c ^ 2) := by
  obtain ⟨_, hs, ha⟩ := exterior_area E hE F
  refine ⟨hs, ?_⟩
  have hp : 0 < Real.pi * F.c ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos F.positive)
  rw [ha, mul_div_cancel_left₀ _ (ne_of_gt hp)]
  ring

/-- The reciprocal derivative is analytic on the disk and has the indicated
constant term and vanishing linear term. Injectivity gives zero-freeness. -/
theorem exteriorCoefficientFunction_analytic_data {E : Set ℂ} (F : ExteriorMap E)
    {D : ℂ → ℂ} (hD : DiskSeries D (exteriorDerivativeCoeff F))
    (hderiv : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹) :
    AnalyticOnNhd ℂ (exteriorCoefficientFunction F) unitDisk ∧
    exteriorCoefficientFunction F 0 = 0 ∧
    deriv (exteriorCoefficientFunction F) 0 = 0 ∧
    (∀ z ∈ unitDisk, 1 - exteriorCoefficientFunction F z ≠ 0) := by
  have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hopen : IsOpen unitDisk := by
    simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
      IsOpen {z : ℂ | ‖z‖ < (1 : ℝ)})
  have hlocal (z : ℂ) (hz : z ∈ unitDisk) :
      exteriorCoefficientFunction F =ᶠ[𝓝 z] (fun w => 1 - D w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (exteriorCoefficientFunction_eq F hD hw).2
  have hD0 : D 0 = 1 := by
    have hs : HasSum (fun n : ℕ => exteriorDerivativeCoeff F n * (0 : ℂ) ^ n) 1 := by
      convert hasSum_single 0 (fun n hn => ?_) using 1
      · simp [exteriorDerivativeCoeff]
      · simp [zero_pow hn]
    exact (hD 0 h0).unique hs
  have hd0 : deriv D 0 = 0 := by
    have hs : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) *
        exteriorDerivativeCoeff F (n + 1) * (0 : ℂ) ^ n) 0 := by
      convert hasSum_single 0 (fun n hn => ?_) using 1
      · simp [exteriorDerivativeCoeff]
      · simp [zero_pow hn]
    exact (diskSeries_deriv hD 0 h0).unique hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (analyticAt_congr (hlocal z hz)).2 (analyticAt_const.sub (diskSeries_analytic hD z hz))
  · rw [(exteriorCoefficientFunction_eq F hD h0).2, hD0, sub_self]
  · rw [(hlocal 0 h0).deriv_eq, deriv_const_sub, hd0, neg_zero]
  · intro z hz
    rw [(exteriorCoefficientFunction_eq F hD hz).2, sub_sub_cancel]
    by_cases hz0 : z = 0
    · simp [hz0, hD0]
    · have hzext : z⁻¹ ∈ exteriorDisk := by
        change 1 < ‖z⁻¹‖
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).2 hz
      have hextopen : IsOpen exteriorDisk := by
        simpa [exteriorDisk] using (isOpen_lt continuous_const continuous_norm :
          IsOpen {z : ℂ | (1 : ℝ) < ‖z‖})
      have hn := deriv_ne_zero_of_analyticOnNhd_injOn hextopen F.analytic F.bijective.injOn z⁻¹ hzext
      have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
      rw [hderiv z⁻¹ hzext, inv_inv] at hn
      exact fun hd => hn (by simp [hd])

/-- Rewrite the exterior derivative in terms of the coefficient function of
Lemma 5.3. -/
theorem exteriorDerivative_eq_one_sub_coeff {E : Set ℂ} (F : ExteriorMap E)
    {D : ℂ → ℂ} (hD : DiskSeries D (exteriorDerivativeCoeff F))
    (hderiv : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹) :
    ∀ z ∈ exteriorDisk,
      deriv F.φ z = (F.c : ℂ) * (1 - exteriorCoefficientFunction F z⁻¹) := by
  intro z hz
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hz1))
  have hinv : z⁻¹ ∈ unitDisk := by
    change ‖z⁻¹‖ < 1
    rw [norm_inv]
    exact (inv_lt_one₀ (norm_pos_iff.mpr hz0)).2 hz1
  rw [hderiv z hz, (exteriorCoefficientFunction_eq F hD hinv).2, sub_sub_cancel]

/-- Remove the two initial zero coefficients with the prescribed analytic
value at the origin. -/
theorem exteriorCoefficientFunction_quotient_diskSeries {E : Set ℂ} (F : ExteriorMap E)
    {D : ℂ → ℂ} (hD : DiskSeries D (exteriorDerivativeCoeff F)) :
    DiskSeries (quadraticQuotient (exteriorCoefficientFunction F))
      (fun n => ((n + 1 : ℕ) : ℂ) * F.β (n + 1)) := by
  obtain ⟨v, hv, htail⟩ := diskSeries_tail_two hD
  let w : ℂ → ℂ := fun z => -v z
  have hw : AnalyticOnNhd ℂ w unitDisk := (diskSeries_analytic hv).neg
  have hopen : IsOpen unitDisk := by
    simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
      IsOpen {z : ℂ | ‖z‖ < (1 : ℝ)})
  have hzero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hq (z : ℂ) (hz : z ∈ unitDisk) :
      exteriorCoefficientFunction F z = z ^ 2 * w z := by
    have ht := htail hz
    have he := (exteriorCoefficientFunction_eq F hD hz).2
    simp only [exteriorDerivativeCoeff, zero_mul, add_zero] at ht
    dsimp [w]
    linear_combination he - ht
  have he : exteriorCoefficientFunction F =ᶠ[𝓝 (0 : ℂ)]
      (fun z => z ^ 2 * w z) :=
    Filter.eventually_of_mem (hopen.mem_nhds hzero) (fun z hz => hq z hz)
  have hed : deriv (exteriorCoefficientFunction F) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => 2 * z * w z + z ^ 2 * deriv w z) := by
    filter_upwards [he.deriv, hopen.mem_nhds hzero] with z hz hzmem
    rw [hz, deriv_fun_mul (by fun_prop) (hw z hzmem).differentiableAt]
    simp
  have hw0 := (hw 0 hzero).differentiableAt.hasDerivAt
  have hwd0 := (hw.deriv 0 hzero).differentiableAt.hasDerivAt
  have hcalc : HasDerivAt (fun z : ℂ => 2 * z * w z + z ^ 2 * deriv w z)
      (2 * w 0) 0 := by
    convert (((hasDerivAt_const 0 (2 : ℂ)).mul (hasDerivAt_id 0)).mul hw0).add
      ((hasDerivAt_pow 2 0).mul hwd0) using 1 <;> try simp
    funext x
    rfl
  have hderiv : deriv (deriv (exteriorCoefficientFunction F)) 0 = 2 * w 0 :=
    hed.deriv_eq.trans hcalc.deriv
  intro z hz
  have hqval : quadraticQuotient (exteriorCoefficientFunction F) z = w z := by
    by_cases hz0 : z = 0
    · subst z
      simp [quadraticQuotient, hderiv]
    · rw [quadraticQuotient, ite_eq_right hz0, hq z hz]
      field_simp
  rw [hqval]
  convert (hv z hz).neg using 1
  funext n
  simp [exteriorDerivativeCoeff]
  ring

/-- The Bergman coefficient formula gives the weighted exterior coefficient
sum, with explicit finiteness and real conversion. -/
theorem exteriorCoefficientFunction_bergman {E : Set ℂ} (F : ExteriorMap E)
    (hQ : DiskSeries (quadraticQuotient (exteriorCoefficientFunction F))
      (fun n => ((n + 1 : ℕ) : ℂ) * F.β (n + 1)))
    (hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2)) :
    MemBergmanA2 (quadraticQuotient (exteriorCoefficientFunction F)) ∧
    (bergmanA2Sq (quadraticQuotient (exteriorCoefficientFunction F))).toReal =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) := by
  let a : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2
  have ha0 : ∀ n, 0 ≤ a n := by
    intro n
    dsimp [a]
    positivity
  have hterm (n : ℕ) :
      ‖((n + 1 : ℕ) : ℂ) * F.β (n + 1)‖ ^ 2 / ((n : ℝ) + 1) = a n := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcast : ‖((n + 1 : ℕ) : ℂ)‖ = ((n + 1 : ℕ) : ℝ) := Complex.norm_natCast _
    rw [norm_mul, hcast]
    dsimp [a]
    push_cast
    field_simp [hn]
  have hnorm : bergmanA2Sq (quadraticQuotient (exteriorCoefficientFunction F)) =
      ENNReal.ofReal (∑' n, a n) := by
    rw [bergmanA2Sq_eq_weightedCoeffSqSum hQ, weightedCoeffSqSum,
      ENNReal.ofReal_tsum_of_nonneg ha0 hs]
    apply tsum_congr
    intro n
    rw [hterm]
  refine ⟨⟨diskSeries_analytic hQ, ?_⟩, ?_⟩
  · rw [hnorm]
    exact ENNReal.ofReal_lt_top
  · rw [hnorm, ENNReal.toReal_ofReal (tsum_nonneg ha0)]


end RigidityBubbles

#print axioms RigidityBubbles.exteriorCoefficientFunction_hasSum
#print axioms RigidityBubbles.exteriorCoefficientFunction_eq
#print axioms RigidityBubbles.exteriorCoefficientFunction_analytic_data
#print axioms RigidityBubbles.exteriorDerivative_eq_one_sub_coeff
#print axioms RigidityBubbles.exteriorCoefficientFunction_quotient_diskSeries
#print axioms RigidityBubbles.exteriorCoefficientFunction_bergman
