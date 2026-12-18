module

public import RigidityBubbles.Analytic.DiskSeries
public import RigidityBubbles.Analytic.CoefficientBasics
public import RigidityBubbles.Analytic.SquareRoot
public import RigidityBubbles.Analytic.HardyProduct
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal


/-! Coefficient infrastructure for the Hardy–Bergman estimate. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace RigidityBubbles

/-- Removing the constant and linear terms gives the two-step tail series. -/
theorem diskSeries_tail_two {f : ℂ → ℂ} {a : ℕ → ℂ} (h : DiskSeries f a) :
    ∃ v : ℂ → ℂ, DiskSeries v (fun n => a (n + 2)) ∧
      Set.EqOn f (fun z => a 0 + a 1 * z + z ^ 2 * v z) unitDisk := by
  let v : ℂ → ℂ := fun z => ∑' n : ℕ, a (n + 2) * z ^ n
  have hv : ∀ z ∈ unitDisk, Summable (fun n : ℕ => a (n + 2) * z ^ n) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      apply (hasSum_single 0 (fun n hn => ?_)).summable
      simp [zero_pow hn]
    · have hs := ((summable_nat_add_iff 2).2 (h z hz).summable).mul_left (z ^ 2)⁻¹
      apply hs.congr
      intro n
      simp [pow_add, mul_assoc, mul_left_comm, mul_comm, hz0]
  refine ⟨v, ?_, ?_⟩
  · intro z hz
    exact (hv z hz).hasSum
  · intro z hz
    have htail : (∑' n : ℕ, a (n + 2) * z ^ (n + 2)) = z ^ 2 * v z := by
      dsimp [v]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp [pow_add, mul_assoc, mul_left_comm, mul_comm]
    have hs := (h z hz).summable.sum_add_tsum_nat_add 2
    rw [htail] at hs
    simpa [Finset.sum_range_succ] using (hs.trans (h z hz).tsum_eq).symm


/-- The representation after adding a scalar constant. -/
theorem diskSeries_add_const {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) (c : ℂ) :
    DiskSeries (fun z => f z + c) (addConstantCoeff a c) := by
  intro z hz
  convert (h z hz).add (hasSum_ite_eq 0 c) using 1
  funext n
  by_cases hn : n = 0
  · subst n
    simp [addConstantCoeff]
  · simp [addConstantCoeff, hn]


/-- The Cauchy product also represents its negative and any disk-local extension. -/
theorem diskSeries_neg_product {f g u : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : DiskSeries f a) (hg : DiskSeries g b)
    (hu : Set.EqOn u (fun z => -(f z * g z)) unitDisk) :
    DiskSeries u (fun n => -diskConvolution a b n) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := hz
  have ha : Summable (fun n : ℕ => ‖a n * z ^ n‖) := by
    simpa only [norm_mul, norm_pow] using
      (summable_of_diskSeries_radius hf (norm_nonneg z) hz1)
  have hb : Summable (fun n : ℕ => ‖b n * z ^ n‖) := by
    simpa only [norm_mul, norm_pow] using
      (summable_of_diskSeries_radius hg (norm_nonneg z) hz1)
  have hp := hasSum_sum_range_mul_of_summable_norm ha hb
  rw [(hf z hz).tsum_eq, (hg z hz).tsum_eq] at hp
  have hconv (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), (a j * z ^ j) * (b (n - j) * z ^ (n - j))) =
        diskConvolution a b n * z ^ n := by
    rw [diskConvolution, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      (a j * z ^ j) * (b (n - j) * z ^ (n - j)) =
          (a j * b (n - j)) * (z ^ j * z ^ (n - j)) := by ring
      _ = (a j * b (n - j)) * z ^ n := by rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [hu hz]
  convert hp.neg using 1
  funext n
  simp only [neg_mul, hconv]


/-- Vanishing coefficients force vanishing on the disk. -/
theorem eq_zero_of_diskSeries_coeff_zero {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) (ha : ∀ n, a n = 0) : ∀ z ∈ unitDisk, f z = 0 := by
  intro z hz
  simpa only [ha, zero_mul, tsum_zero] using (h z hz).tsum_eq.symm


/-- Normalize the zero-free square root and differentiate its square at zero. -/
theorem exists_normalized_disk_square_root (q : ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ q unitDisk) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hqz : ∀ z ∈ unitDisk, 1 - q z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g unitDisk ∧ g 0 = 1 ∧ deriv g 0 = 0 ∧
      Set.EqOn (fun z => g z ^ 2) (fun z => 1 - q z) unitDisk := by
  have hDisk : unitDisk = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [unitDisk, Metric.mem_ball, dist_zero_right]
  have hOpen : IsOpen unitDisk := by
    rw [hDisk]
    exact Metric.isOpen_ball
  have hSimply : IsSimplyConnected unitDisk := by
    rw [hDisk]
    let : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      Metric.contractibleSpace_ball (by norm_num)
    exact SimplyConnectedSpace.ofContractible _
  have hz : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hf : AnalyticOnNhd ℂ (fun z => 1 - q z) unitDisk :=
    analyticOnNhd_const.sub hq
  obtain ⟨g, hg, hsq, hg0⟩ :=
    exists_normalized_analytic_square_root hOpen hSimply hf hqz (by simp [hq0])
  have heq : g ^ 2 = (fun z => 1 - q z) := funext hsq
  have hd := ((hg 0 hz).differentiableAt.hasDerivAt.pow 2).deriv
  rw [heq, deriv_const_sub, hq1] at hd
  have hmul : (2 : ℂ) * deriv g 0 = 0 := by
    simpa [hg0] using hd.symm
  have hg1 : deriv g 0 = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact ⟨g, hg, hg0, hg1, fun z _ => hsq z⟩

/-- The quadratic quotient agrees with its factored form at every disk point. -/
theorem quadraticQuotient_eq_neg_product_onDisk {q g v : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v unitDisk)
    (hg : AnalyticOnNhd ℂ g unitDisk)
    (hsq : Set.EqOn (fun z => g z ^ 2) (fun z => 1 - q z) unitDisk)
    (hgv : Set.EqOn g (fun z => 1 + z ^ 2 * v z) unitDisk) :
    Set.EqOn (quadraticQuotient q) (fun z => -((g z + 1) * v z)) unitDisk := by
  let w : ℂ → ℂ := fun z => -((g z + 1) * v z)
  have hw : AnalyticOnNhd ℂ w unitDisk := by
    dsimp [w]
    exact ((hg.add analyticOnNhd_const).mul hv).neg
  have hopen : IsOpen unitDisk := by
    simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
      IsOpen {z : ℂ | ‖z‖ < (1 : ℝ)})
  have hzero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have he : q =ᶠ[nhds (0 : ℂ)] (fun z => z ^ 2 * w z) := by
    apply Filter.eventually_of_mem (hopen.mem_nhds hzero)
    intro z hz
    dsimp [w]
    have h1 := hsq hz
    have h2 := hgv hz
    linear_combination h1 - (g z + 1) * h2
  have hed : deriv q =ᶠ[nhds (0 : ℂ)]
      (fun z => 2 * z * w z + z ^ 2 * deriv w z) := by
    filter_upwards [he.deriv, hopen.mem_nhds hzero] with z hz hzmem
    rw [hz]
    rw [deriv_fun_mul (by fun_prop) (hw z hzmem).differentiableAt]
    simp
  have hw0 := (hw 0 hzero).differentiableAt.hasDerivAt
  have hwd0 := (hw.deriv 0 hzero).differentiableAt.hasDerivAt
  have hcalc : HasDerivAt (fun z : ℂ => 2 * z * w z + z ^ 2 * deriv w z)
      (2 * w 0) 0 := by
    convert (((hasDerivAt_const 0 (2 : ℂ)).mul (hasDerivAt_id 0)).mul hw0).add
      ((hasDerivAt_pow 2 0).mul hwd0) using 1 <;> try simp
    funext x
    rfl
  have hderiv : deriv (deriv q) 0 = 2 * w 0 := hed.deriv_eq.trans hcalc.deriv
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    simp [quadraticQuotient, hderiv, w]
    ring
  · rw [quadraticQuotient_eq_product_of_square q g v z hz0 (hsq hz) (hgv hz)]
    ring


/-- Squaring pointwise identifies the `H²` square and `H¹` power exactly. -/
theorem hardyH2Sq_eq_hardyH1_of_diskSquare {f g : ℂ → ℂ}
    (h : Set.EqOn (fun z => g z ^ 2) f unitDisk) : hardyH2Sq g = hardyH1 f := by
  unfold hardyH2Sq hardyH1 hardyPower
  apply iSup_congr
  intro r
  unfold radialMean
  apply congrArg (fun x => ENNReal.ofReal (1 / (2 * Real.pi)) * x)
  apply lintegral_congr
  intro t
  have hz : (r.1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ unitDisk := by
    change ‖(r.1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.2.1,
      Complex.norm_exp_ofReal_mul_I] using r.2.2
  rw [← h hz, norm_pow, pow_one]


/-- Evaluation of both frozen norm quantities for the disk-local zero case. -/
theorem hardy_bergman_zero_values (q : ℂ → ℂ) (hq : ∀ z ∈ unitDisk, q z = 0) :
    hardyH1 (fun z => 1 - q z) = 1 ∧ bergmanA2Sq (quadraticQuotient q) = 0 := by
  have hopen : IsOpen unitDisk := by
    simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
      IsOpen {z : ℂ | ‖z‖ < (1 : ℝ)})
  have hzero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have he : q =ᶠ[nhds (0 : ℂ)] (fun _ => 0) :=
    Filter.eventually_of_mem (hopen.mem_nhds hzero) (fun z hz => hq z hz)
  have hd : deriv (deriv q) 0 = 0 := by
    simpa using he.deriv.deriv_eq
  have hquot : ∀ z ∈ unitDisk, quadraticQuotient q z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [quadraticQuotient, hz0, hd]
    · simp [quadraticQuotient, hz0, hq z hz]
  have hrad (r : {r : ℝ // 0 < r ∧ r < 1}) :
      radialMean 1 (fun z => 1 - q z) r.1 = 1 := by
    unfold radialMean
    have h_int : (∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (‖1 - q ((r.1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 1)) =
        ENNReal.ofReal (2 * Real.pi) := by
      calc
        _ = ∫⁻ _t in Set.Ioc (0 : ℝ) (2 * Real.pi), (1 : ENNReal) := by
          apply lintegral_congr
          intro t
          have ht : (r.1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ unitDisk := by
            change ‖(r.1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1
            simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.2.1,
              Complex.norm_exp_ofReal_mul_I] using r.2.2
          simp [hq _ ht]
        _ = ENNReal.ofReal (2 * Real.pi) := by
          simp [lintegral_const, Real.volume_Ioc]
    rw [h_int, ← ENNReal.ofReal_mul (by positivity)]
    have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp [hp]
    rw [this, ENNReal.ofReal_one]
  constructor
  · unfold hardyH1 hardyPower
    simp_rw [hrad]
    let : Nonempty {r : ℝ // 0 < r ∧ r < 1} := ⟨⟨1 / 2, by norm_num⟩⟩
    exact iSup_const
  · unfold bergmanA2Sq
    have hi : (∫⁻ z in unitDisk, ENNReal.ofReal (‖quadraticQuotient q z‖ ^ 2)) = 0 := by
      apply setLIntegral_eq_zero hopen.measurableSet
      intro z hz
      simp [hquot z hz]
    rw [hi, mul_zero]


end RigidityBubbles
