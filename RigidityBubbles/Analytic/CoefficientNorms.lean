module

public import RigidityBubbles.Analytic.DiskSeries
public import RigidityBubbles.Analytic.CoefficientTail
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FunProp
public import RigidityBubbles.Analytic.SquareRoot
public import RigidityBubbles.Analytic.HardyProduct
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal


/-! Coefficient infrastructure for the Hardy–Bergman estimate. -/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open MeasureTheory

namespace RigidityBubbles

/-- The radial power series converges uniformly in the angular parameter. -/
theorem radialSeries_hasSumUniformly {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasSumUniformlyOn
      (fun n : ℕ => fun t : ℝ => a n * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n)
      (fun t : ℝ => ∑' n : ℕ, a n * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n)
      Set.univ := by
  apply HasSumUniformlyOn.of_norm_le_summable (summable_of_diskSeries_radius h hr.le hr')
  intro n t ht
  simp [norm_pow, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le]

/-- For continuous functions, the normalized radial lintegral is the
extended value of the real circle average of the squared norm. -/
theorem radialMean_two_eq_circleAverage {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) :
    radialMean 2 f r = ENNReal.ofReal (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  let u : ℝ → ℝ := fun t => ‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2
  have hu : Continuous u := by
    dsimp [u]
    fun_prop
  have hui : IntegrableOn u (Set.Ioc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hu.intervalIntegrable 0 (2 * Real.pi))
  have hu0 : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] u :=
    Filter.Eventually.of_forall (fun t => sq_nonneg _)
  have hnorm : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  rw [radialMean, ← ofReal_integral_eq_lintegral_ofReal hui hu0,
    ← ENNReal.ofReal_mul hnorm]
  congr 1
  simp [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    circleMap, u, one_div, smul_eq_mul]

/-- Polynomial Parseval in the normalized radial integral at unit radius. -/
theorem radialMean_polynomial_unit (p : Polynomial ℂ) :
    radialMean 2 (fun z => p.eval z) 1 =
      ∑ n ∈ p.support, ENNReal.ofReal (‖p.coeff n‖ ^ 2) := by
  rw [radialMean_two_eq_circleAverage p.continuous,
    ← p.sum_sq_norm_coeff_eq_circleAverage,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

/-- The polynomial of the first `N` radial coefficients. -/
def radialPartialPolynomial (a : ℕ → ℂ) (r : ℝ) (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range N, Polynomial.monomial n (a n * (r : ℂ) ^ n)

/-- Coefficients of a radial partial-sum polynomial. -/
theorem radialPartialPolynomial_coeff (a : ℕ → ℂ) (r : ℝ) (N n : ℕ) :
    (radialPartialPolynomial a r N).coeff n =
      if n < N then a n * (r : ℂ) ^ n else 0 := by
  classical
  simp [radialPartialPolynomial,
    Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']

/-- Evaluation of a radial partial-sum polynomial on the unit circle. -/
theorem radialPartialPolynomial_eval (a : ℕ → ℂ) (r : ℝ) (N : ℕ) (z : ℂ) :
    (radialPartialPolynomial a r N).eval z =
      ∑ n ∈ Finset.range N, a n * ((r : ℂ) * z) ^ n := by
  simp [radialPartialPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    mul_pow, mul_assoc]

/-- Radial partial polynomials converge pointwise to the represented function. -/
theorem radialPartialPolynomial_tendsto {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (t : ℝ) :
    Filter.Tendsto
      (fun N => (radialPartialPolynomial a r N).eval (Complex.exp ((t : ℂ) * Complex.I)))
      Filter.atTop (𝓝 (f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))) := by
  have hz : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ unitDisk := by
    simpa [unitDisk, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.le] using hr'
  simpa [radialPartialPolynomial_eval] using (h _ hz).tendsto_sum_nat

/-- A summable majorant bounds every angular partial polynomial uniformly. -/
theorem radialPartialPolynomial_norm_le {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (N : ℕ) (t : ℝ) :
    ‖(radialPartialPolynomial a r N).eval (Complex.exp ((t : ℂ) * Complex.I))‖ ≤
      ∑' n, ‖a n‖ * r ^ n := by
  rw [radialPartialPolynomial_eval]
  calc
    ‖∑ n ∈ Finset.range N, a n * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n‖
        ≤ ∑ n ∈ Finset.range N, ‖a n * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n‖ :=
          norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, ‖a n‖ * r ^ n := by
      simp [norm_pow, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr.le]
    _ ≤ ∑' n, ‖a n‖ * r ^ n :=
      (summable_of_diskSeries_radius h hr.le hr').sum_le_tsum _
        (fun n _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))

/-- Polynomial Parseval written as a sum over the truncation range. -/
theorem radialMean_partialPolynomial (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    radialMean 2 (fun z => (radialPartialPolynomial a r N).eval z) 1 =
      ∑ n ∈ Finset.range N, ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n)) := by
  rw [radialMean_polynomial_unit]
  have hs : (radialPartialPolynomial a r N).support ⊆ Finset.range N := by
    intro n hn
    simp only [Polynomial.mem_support_iff, radialPartialPolynomial_coeff] at hn
    simp only [Finset.mem_range]
    by_contra hnn
    simp [hnn] at hn
  rw [Finset.sum_subset hs]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [radialPartialPolynomial_coeff, ite_eq_left (Finset.mem_range.mp hn)]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    congr 1
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
  · intro n hn hn'
    have hzero : (radialPartialPolynomial a r N).coeff n = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hn'
    simp [hzero]

/-- Angular Parseval at a fixed radius, with the frozen radial normalization. -/
theorem radialMean_two_eq_coeffSqSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    radialMean 2 f r = ∑' n, ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n)) := by
  let B : ℝ := ∑' n, ‖a n‖ * r ^ n
  let F : ℕ → ℝ → ENNReal := fun N t =>
    ENNReal.ofReal (‖(radialPartialPolynomial a r N).eval
      (Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2)
  let G : ℝ → ENNReal := fun t => ENNReal.ofReal
    (‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2)
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hB : 0 ≤ B := by
    dsimp [B]
    exact tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
  have hF : ∀ N, Measurable (F N) := by
    intro N
    change Measurable (fun t : ℝ => ENNReal.ofReal
      (‖(radialPartialPolynomial a r N).eval (Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2))
    exact (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
  have hbound : ∀ N, F N ≤ᵐ[μ] fun _ => ENNReal.ofReal (B ^ 2) := by
    intro N
    apply Filter.Eventually.of_forall
    intro t
    apply ENNReal.ofReal_le_ofReal
    exact (sq_le_sq₀ (norm_nonneg _) hB).2
      (radialPartialPolynomial_norm_le h hr hr' N t)
  have hfinite : (∫⁻ _ : ℝ, ENNReal.ofReal (B ^ 2) ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    simpa [μ] using (measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ))
      (b := 2 * Real.pi)).ne
  have hlim : ∀ᵐ t ∂μ, Filter.Tendsto (fun N => F N t) Filter.atTop (𝓝 (G t)) := by
    apply Filter.Eventually.of_forall
    intro t
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((radialPartialPolynomial_tendsto h hr hr' t).norm.pow 2)
  have hi := tendsto_lintegral_of_dominated_convergence
    (μ := μ) (fun _ => ENNReal.ofReal (B ^ 2)) hF hbound hfinite hlim
  have hn := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (2 * Real.pi)))
    hi (Or.inr ENNReal.ofReal_ne_top)
  have hp : Filter.Tendsto
      (fun N => ∑ n ∈ Finset.range N, ENNReal.ofReal (‖a n‖ ^ 2 * r ^ (2 * n)))
      Filter.atTop (𝓝 (radialMean 2 f r)) := by
    convert hn using 1
    · funext N
      rw [← radialMean_partialPolynomial a hr.le N]
      simp [radialMean, F, μ]
    · rfl
  exact tendsto_nhds_unique hp (CompleteLattice.summable.hasSum.tendsto_sum_nat)


end RigidityBubbles

#print axioms RigidityBubbles.radialMean_two_eq_coeffSqSum
