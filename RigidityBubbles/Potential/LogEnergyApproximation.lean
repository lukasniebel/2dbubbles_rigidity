module

public import RigidityBubbles.Potential.Basic
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Gaussian approximation and compactness for the frozen logarithmic energy. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace RigidityBubbles

/-- Mixed integral of the frozen shifted kernel. -/
def shiftedLogPairIntegral (E : Set ℂ) (μ ν : ProbabilityMeasure ℂ) : ENNReal :=
  ∫⁻ x, ∫⁻ y, shiftedLogKernel E x y ∂(ν : Measure ℂ) ∂(μ : Measure ℂ)

/-- Finite-interval approximation to the shifted logarithmic kernel. -/
def shiftedLogTruncation (E : Set ℂ) (n : ℕ) (x y : ℂ) : ℝ :=
  ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
    (Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t)

/-- Bilinear Gaussian integral at a positive parameter. -/
def gaussianPairIntegral (t : ℝ) (μ ν : ProbabilityMeasure ℂ) : ℝ :=
  ∫ x, ∫ y, Real.exp (-t * dist x y ^ 2) ∂(ν : Measure ℂ) ∂(μ : Measure ℂ)

theorem dist_le_energyScale_of_isCompact {E : Set ℂ} (hE : IsCompact E)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) : dist x y ≤ energyScale E := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hE.isBounded
  have hb : BddAbove {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, r = dist x y} := by
    refine ⟨C + C, ?_⟩
    rintro r ⟨u, hu, v, hv, rfl⟩
    exact (dist_le_norm_add_norm u v).trans (add_le_add (hC u hu) (hC v hv))
  have hsup := le_csSup hb (show dist x y ∈
    {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, r = dist x y} from ⟨x, hx, y, hy, rfl⟩)
  exact hsup.trans (le_max_right _ _)

/-- The integral of an isotropic Gaussian on the complex plane. -/
theorem planar_gaussian_integral {c : ℝ} (hc : 0 < c) :
    (∫ z : ℂ, Real.exp (-c * ‖z‖ ^ 2)) = Real.pi / c := by
  calc
    _ = ∫ p : ℝ × ℝ, Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2)) := by
      rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
      congr 1
      funext p
      change Real.exp (-c * ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2) =
        Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2))
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, pow_two]
    _ = ∫ p : ℝ × ℝ, Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2) := by
      congr 1
      funext p
      rw [← Real.exp_add]
      congr 1
      ring
    _ = (∫ x : ℝ, Real.exp (-c * x ^ 2)) ^ 2 := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      calc
        _ = (∫ x : ℝ, Real.exp (-c * x ^ 2)) * (∫ x : ℝ, Real.exp (-c * x ^ 2)) :=
          integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            (fun x : ℝ => Real.exp (-c * x ^ 2)) (fun x : ℝ => Real.exp (-c * x ^ 2))
        _ = _ := (pow_two _).symm
    _ = Real.pi / c := by
      rw [integral_gaussian, Real.sq_sqrt (div_nonneg Real.pi_pos.le hc.le)]

/-- Completing the square in the two-dimensional Euclidean metric. -/
theorem gaussian_midpoint_identity (x y w : ℂ) :
    2 * dist x w ^ 2 + 2 * dist y w ^ 2 =
      4 * ‖w - (x + y) / 2‖ ^ 2 + dist x y ^ 2 := by
  simp [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem gaussian_kernel_convolution {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    (∫ w : ℂ, Real.exp (-(2 * t) * dist x w ^ 2) *
      Real.exp (-(2 * t) * dist y w ^ 2)) =
      (Real.pi / (4 * t)) * Real.exp (-t * dist x y ^ 2) := by
  let m : ℂ := (x + y) / 2
  have hpoint (w : ℂ) :
      Real.exp (-(2 * t) * dist x w ^ 2) * Real.exp (-(2 * t) * dist y w ^ 2) =
      Real.exp (-(4 * t) * ‖w - m‖ ^ 2) * Real.exp (-t * dist x y ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hmid := gaussian_midpoint_identity x y w
    dsimp [m]
    nlinarith
  calc
    _ = ∫ w : ℂ, Real.exp (-(4 * t) * ‖w - m‖ ^ 2) * Real.exp (-t * dist x y ^ 2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ w : ℂ, Real.exp (-(4 * t) * ‖w - m‖ ^ 2)) * Real.exp (-t * dist x y ^ 2) := by
      rw [integral_mul_const]
    _ = (∫ w : ℂ, Real.exp (-(4 * t) * ‖w‖ ^ 2)) * Real.exp (-t * dist x y ^ 2) := by
      congr 1
      simpa only [sub_eq_add_neg] using
        (integral_add_right_eq_self (μ := (volume : Measure ℂ))
          (fun w : ℂ => Real.exp (-(4 * t) * ‖w‖ ^ 2)) (-m))
    _ = _ := by rw [planar_gaussian_integral (by positivity : 0 < 4 * t)]

/-- Every fixed Gaussian section is integrable against a finite measure. -/
theorem gaussian_section_integrable {t : ℝ} (ht : 0 ≤ t) (w : ℂ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Integrable (fun x : ℂ => Real.exp (-(2 * t) * dist x w ^ 2)) μ := by
  have hc : Continuous (fun x : ℂ => Real.exp (-(2 * t) * dist x w ^ 2)) := by
    fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_one_iff.mpr
  have hsq : 0 ≤ dist x w ^ 2 := sq_nonneg _
  nlinarith

/-- Gaussian averages of a probability measure lie between zero and one. -/
theorem gaussian_section_average_bounds {t : ℝ} (ht : 0 ≤ t) (w : ℂ)
    (μ : ProbabilityMeasure ℂ) :
    0 ≤ (∫ x, Real.exp (-(2 * t) * dist x w ^ 2) ∂(μ : Measure ℂ)) ∧
      (∫ x, Real.exp (-(2 * t) * dist x w ^ 2) ∂(μ : Measure ℂ)) ≤ 1 := by
  constructor
  · exact integral_nonneg fun x => (Real.exp_pos _).le
  · calc
      _ ≤ ∫ _ : ℂ, (1 : ℝ) ∂(μ : Measure ℂ) := by
        apply integral_mono (gaussian_section_integrable ht w _) (integrable_const 1)
        intro x
        apply Real.exp_le_one_iff.mpr
        have hs := sq_nonneg (dist x w)
        nlinarith
      _ = 1 := by simp

/-- The integrated square difference controls the mixed integral whenever
all three products are integrable. -/
theorem gaussian_smoothed_square_inequality {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ)
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    2 * (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) := by
  have hleft : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
  have hright : Integrable (fun x => f x ^ 2 + g x ^ 2) μ := hf.add hg
  have h := integral_mono hleft hright (fun x => by nlinarith [sq_nonneg (f x - g x)])
  simpa only [integral_const_mul, integral_add hf hg] using h

/-- Products of Gaussian averages are integrable on the plane, and their
integral is the Gaussian pair integral multiplied by the convolution factor. -/
theorem gaussian_smoothed_product_integral {t : ℝ} (ht : 0 < t)
    (μ ν : ProbabilityMeasure ℂ) :
    Integrable (fun w : ℂ =>
      (∫ x, Real.exp (-(2 * t) * dist x w ^ 2) ∂(μ : Measure ℂ)) *
      (∫ y, Real.exp (-(2 * t) * dist y w ^ 2) ∂(ν : Measure ℂ))) ∧
    (∫ w : ℂ,
      (∫ x, Real.exp (-(2 * t) * dist x w ^ 2) ∂(μ : Measure ℂ)) *
      (∫ y, Real.exp (-(2 * t) * dist y w ^ 2) ∂(ν : Measure ℂ))) =
      (Real.pi / (4 * t)) * gaussianPairIntegral t μ ν := by
  let ρ : Measure (ℂ × ℂ) := (μ : Measure ℂ).prod (ν : Measure ℂ)
  let c : ℝ := Real.pi / (4 * t)
  have hc : 0 < c := div_pos Real.pi_pos (mul_pos (by norm_num) ht)
  let F : (ℂ × ℂ) × ℂ → ℝ := fun p =>
    Real.exp (-(2 * t) * dist p.1.1 p.2 ^ 2) *
    Real.exp (-(2 * t) * dist p.1.2 p.2 ^ 2)
  let k : ℂ × ℂ → ℝ := fun p => c * Real.exp (-t * dist p.1 p.2 ^ 2)
  have hconv (p : ℂ × ℂ) : (∫ w : ℂ, F (p, w)) = k p :=
    gaussian_kernel_convolution ht p.1 p.2
  have hpos (p : ℂ × ℂ) : 0 < k p := mul_pos hc (Real.exp_pos _)
  have hk : Integrable k ρ := by
    have hkcont : Continuous k := by
      dsimp [k]
      fun_prop
    refine Integrable.of_bound hkcont.aestronglyMeasurable c
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hpos p).le]
    change c * Real.exp (-t * dist p.1 p.2 ^ 2) ≤ c
    calc
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr ht.le) (sq_nonneg _))) hc.le
      _ = c := mul_one _
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  -- The convolution evaluates both the section integral and its integral of norms.
  have hnorm : (fun p : ℂ × ℂ => ∫ w : ℂ, ‖F (p, w)‖) = k := by
    funext p
    calc
      _ = ∫ w : ℂ, F (p, w) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun w =>
          Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = k p := hconv p
  have hF : Integrable F (ρ.prod volume) := by
    apply (integrable_prod_iff hFcont.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · apply Integrable.of_integral_ne_zero
      rw [hconv p]
      exact (hpos p).ne'
    · rw [hnorm]
      exact hk
  let s : ℂ → ℝ := fun w =>
    (∫ x, Real.exp (-(2 * t) * dist x w ^ 2) ∂(μ : Measure ℂ)) *
    (∫ y, Real.exp (-(2 * t) * dist y w ^ 2) ∂(ν : Measure ℂ))
  have hs : (fun w : ℂ => ∫ p, F (p, w) ∂ρ) = s := by
    funext w
    exact integral_prod_mul (μ := (μ : Measure ℂ)) (ν := (ν : Measure ℂ))
      (fun x : ℂ => Real.exp (-(2 * t) * dist x w ^ 2))
      (fun y : ℂ => Real.exp (-(2 * t) * dist y w ^ 2))
  change Integrable s volume ∧ (∫ w, s w) = c * gaussianPairIntegral t μ ν
  constructor
  · rw [← hs]
    exact hF.integral_prod_right
  · calc
      (∫ w, s w) = ∫ w : ℂ, ∫ p, F (p, w) ∂ρ := by rw [hs]
      _ = ∫ p, (∫ w : ℂ, F (p, w)) ∂ρ :=
        (integral_prod_symm F hF).symm.trans (integral_prod F hF)
      _ = ∫ p, k p ∂ρ :=
        integral_congr_ae (Filter.Eventually.of_forall hconv)
      _ = c * gaussianPairIntegral t μ ν := by
        simpa only [k, integral_const_mul, gaussianPairIntegral] using
          (integral_prod k hk)

theorem gaussianPairIntegral_comparison {t : ℝ} (ht : 0 < t)
    (μ ν : ProbabilityMeasure ℂ) :
    2 * gaussianPairIntegral t μ ν ≤
      gaussianPairIntegral t μ μ + gaussianPairIntegral t ν ν := by
  let f : ℂ → ℝ := fun w =>
    ∫ x, Real.exp (-(2 * t) * dist x w ^ 2) ∂(μ : Measure ℂ)
  let g : ℂ → ℝ := fun w =>
    ∫ y, Real.exp (-(2 * t) * dist y w ^ 2) ∂(ν : Measure ℂ)
  have hmm := gaussian_smoothed_product_integral ht μ μ
  have hmn := gaussian_smoothed_product_integral ht μ ν
  have hnn := gaussian_smoothed_product_integral ht ν ν
  have h := gaussian_smoothed_square_inequality volume f g
    (by simpa [f, pow_two] using hmm.1)
    (by simpa [g, pow_two] using hnn.1)
    (by simpa [f, g] using hmn.1)
  have h' : 2 * ((Real.pi / (4 * t)) * gaussianPairIntegral t μ ν) ≤
      (Real.pi / (4 * t)) * gaussianPairIntegral t μ μ +
        (Real.pi / (4 * t)) * gaussianPairIntegral t ν ν := by
    simp only [pow_two] at h
    change 2 * (∫ w, f w * g w) ≤ (∫ w, f w * f w) + (∫ w, g w * g w) at h
    rw [hmn.2, hmm.2, hnn.2] at h
    exact h
  have hc : 0 < Real.pi / (4 * t) := div_pos Real.pi_pos (by positivity)
  nlinarith

theorem shiftedLogTruncation_continuous_bounded (E : Set ℂ) (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => shiftedLogTruncation E n p.1 p.2) ∧
      ∃ C : ℝ, ∀ x y, |shiftedLogTruncation E n x y| ≤ C := by
  let N : ℝ := (n : ℝ) + 1
  let l : ℝ := 1 / N
  let F : (ℂ × ℂ) → ℝ → ℝ := fun p t =>
    (Real.exp (-t * dist p.1 p.2 ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t)
  have hN : 1 ≤ N := by dsimp [N]; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hNpos : 0 < N := by linarith
  have hlpos : 0 < l := by dsimp [l]; positivity
  have hlN : l ≤ N := by
    dsimp [l]
    apply (div_le_iff₀ hNpos).2
    nlinarith
  have hbound : ∀ p : ℂ × ℂ, ∀ t ∈ Set.uIoc l N, ‖F p t‖ ≤ N := by
    intro p t ht
    rw [Set.uIoc_of_le hlN] at ht
    have htpos : 0 < t := lt_trans hlpos ht.1
    have htN : 1 ≤ N * t := by
      have h := (div_le_iff₀ hNpos).1 (le_of_lt ht.1)
      nlinarith
    have hA0 : 0 ≤ Real.exp (-t * dist p.1 p.2 ^ 2) := (Real.exp_pos _).le
    have hB0 : 0 ≤ Real.exp (-t * energyScale E ^ 2) := (Real.exp_pos _).le
    have hA1 : Real.exp (-t * dist p.1 p.2 ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg (dist p.1 p.2)]
    have hB1 : Real.exp (-t * energyScale E ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg (energyScale E)]
    dsimp [F]
    rw [abs_div, abs_of_pos (show 0 < 2 * t by positivity)]
    apply (div_le_iff₀ (show 0 < 2 * t by positivity)).2
    have hnum : |Real.exp (-t * dist p.1 p.2 ^ 2) - Real.exp (-t * energyScale E ^ 2)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    nlinarith
  have hcont : Continuous (fun p : ℂ × ℂ => ∫ t in l..N, F p t) := by
    apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => N)
    · intro p
      have hm : Measurable (F p) := by dsimp [F]; fun_prop
      exact hm.aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall (fun t ht => hbound p t ht)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun t ht => by dsimp [F]; fun_prop)
  constructor
  · simpa [shiftedLogTruncation, F, l, N] using hcont
  · refine ⟨N * |N - l|, ?_⟩
    intro x y
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f := F (x, y))
      (C := N) (hbound (x, y))
    simpa [shiftedLogTruncation, F, l, N, Real.norm_eq_abs] using hh

/-- The shifted logarithmic integrand has a fixed sign on positive times,
determined by the comparison between distance and scale. -/
theorem shiftedLog_integrand_nonpos {E : Set ℂ} {x y : ℂ}
    (h : energyScale E ≤ dist x y) {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t) ≤ 0 := by
  have hs : 0 ≤ energyScale E := le_trans (by norm_num) (le_max_left 1 _)
  have hsq : energyScale E ^ 2 ≤ dist x y ^ 2 :=
    (sq_le_sq₀ hs (dist_nonneg)).2 h
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply sub_nonpos.mpr
  apply Real.exp_le_exp.mpr
  nlinarith

/-- When distance exceeds the scale, all nonnegative truncations vanish. -/
theorem shiftedLogTruncation_ofReal_eq_zero_of_scale_le {E : Set ℂ} {x y : ℂ}
    (h : energyScale E ≤ dist x y) (n : ℕ) :
    ENNReal.ofReal (shiftedLogTruncation E n x y) = 0 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hleft : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have horder : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ hpos).2
    nlinarith
  apply ENNReal.ofReal_eq_zero.mpr
  unfold shiftedLogTruncation
  have hh : 0 ≤ ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
      -((Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t)) := by
    apply intervalIntegral.integral_nonneg horder
    intro t ht
    exact neg_nonneg.mpr (shiftedLog_integrand_nonpos h (le_trans hleft.le ht.1))
  rw [intervalIntegral.integral_neg] at hh
  linarith

/-- Below the scale the logarithmic integrand is nonnegative at positive times. -/
theorem shiftedLog_integrand_nonneg {E : Set ℂ} {x y : ℂ}
    (h : dist x y ≤ energyScale E) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t) := by
  have hs : 0 ≤ energyScale E := le_trans (by norm_num) (le_max_left 1 _)
  have hsq : dist x y ^ 2 ≤ energyScale E ^ 2 :=
    (sq_le_sq₀ dist_nonneg hs).2 h
  apply div_nonneg _ (by positivity)
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The truncation integrand is interval integrable away from zero. -/
theorem shiftedLog_integrand_intervalIntegrable (E : Set ℂ) (x y : ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ =>
      (Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t))
      volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  have hnum : Continuous (fun t : ℝ =>
      Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) := by
    fun_prop
  have hden : Continuous (fun t : ℝ => 2 * t) := by fun_prop
  apply hnum.continuousOn.div hden.continuousOn
  intro t ht
  have : 0 < t := lt_of_lt_of_le ha ht.1
  positivity

/-- Truncations increase with their index when distance is below the scale. -/
theorem shiftedLogTruncation_mono_of_le_scale {E : Set ℂ} {x y : ℂ}
    (h : dist x y ≤ energyScale E) : Monotone (fun n => shiftedLogTruncation E n x y) := by
  intro m n hmn
  have hcast : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hleft : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le hmpos (by linarith)
  have hright : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
  have horder : 1 / ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
    apply (div_le_iff₀ hmpos).2
    have : (1 : ℝ) ≤ (m : ℝ) + 1 := by have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    nlinarith
  have hnorder : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := hleft.trans (horder.trans hright)
  unfold shiftedLogTruncation
  apply intervalIntegral.integral_mono_interval hleft horder hright
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact shiftedLog_integrand_nonneg h (le_trans (by positivity) ht.1.le)
  · exact shiftedLog_integrand_intervalIntegrable E x y (by positivity) hnorder

/-- The nonnegative truncations form a monotone sequence for every pair. -/
theorem shiftedLogTruncation_ofReal_monotone (E : Set ℂ) (x y : ℂ) :
    Monotone (fun n => ENNReal.ofReal (shiftedLogTruncation E n x y)) := by
  by_cases h : dist x y ≤ energyScale E
  · intro m n hmn
    exact ENNReal.ofReal_le_ofReal (shiftedLogTruncation_mono_of_le_scale h hmn)
  · have h' : energyScale E ≤ dist x y := le_of_not_ge h
    simp only [shiftedLogTruncation_ofReal_eq_zero_of_scale_le h']
    exact monotone_const

/-- Each finite truncation decreases when the distance between its arguments increases. -/
theorem shiftedLogTruncation_antitone_distance (E : Set ℂ) (n : ℕ)
    {x y u v : ℂ} (h : dist x y ≤ dist u v) :
    shiftedLogTruncation E n u v ≤ shiftedLogTruncation E n x y := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hab : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ hp).2
    nlinarith
  unfold shiftedLogTruncation
  apply intervalIntegral.integral_mono_on hab
    (shiftedLog_integrand_intervalIntegrable E u v ha hab)
    (shiftedLog_integrand_intervalIntegrable E x y ha hab)
  intro t ht
  have ht0 : 0 ≤ t := le_trans ha.le ht.1
  have hsq : dist x y ^ 2 ≤ dist u v ^ 2 :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).2 h
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : Real.exp (-t * dist u v ^ 2) ≤ Real.exp (-t * dist x y ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

/-- Frullani's formula supplies the limiting truncation away from the diagonal. -/
theorem shiftedLogTruncation_tendsto_off_diagonal (E : Set ℂ) {x y : ℂ} (hxy : x ≠ y) :
    Filter.Tendsto (fun n : ℕ => shiftedLogTruncation E n x y) Filter.atTop
      (𝓝 (Real.log (energyScale E / dist x y))) := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hc : 0 < energyScale E := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hf : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
  have hF := Frullani.tendsto_intervalIntegral
    (hf.locallyIntegrable.locallyIntegrableOn (Set.Ioi 0))
    (sq_pos_of_pos hd) (sq_pos_of_pos hc)
    (by simpa using (hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hleft : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Filter.Eventually.of_forall (fun n => by simp; positivity)
  have hright : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := (hF.comp (hleft.prodMk hright)).const_mul (1 / 2 : ℝ)
  have hlog : (1 / 2 : ℝ) * Real.log (energyScale E ^ 2 / dist x y ^ 2) =
      Real.log (energyScale E / dist x y) := by
    rw [← div_pow, Real.log_pow]
    ring
  have heq (n : ℕ) : shiftedLogTruncation E n x y =
      (1 / 2 : ℝ) * ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
        t⁻¹ * (Real.exp (-(dist x y ^ 2 * t)) -
          Real.exp (-(energyScale E ^ 2 * t))) := by
    unfold shiftedLogTruncation
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [show -(dist x y ^ 2 * t) = -t * dist x y ^ 2 by ring,
      show -(energyScale E ^ 2 * t) = -t * energyScale E ^ 2 by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [heq, Function.comp_apply, smul_eq_mul, sub_zero, mul_one, hlog] using h

/-- The diagonal truncations diverge to the singular value. -/
theorem shiftedLogTruncation_tendsto_diagonal (E : Set ℂ) (x : ℂ) :
    Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (shiftedLogTruncation E n x x))
      Filter.atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_ofReal_atTop.comp
  apply tendsto_atTop.2
  intro b
  let d : ℝ := energyScale E * Real.exp (-(b + 1))
  have hc : 0 < energyScale E := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hd : 0 < d := mul_pos hc (Real.exp_pos _)
  have hdne : (0 : ℂ) ≠ (d : ℂ) := by
    exact_mod_cast (ne_of_lt hd)
  have hdist : dist (0 : ℂ) (d : ℂ) = d := by
    simp [dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hlog : Real.log (energyScale E / dist (0 : ℂ) (d : ℂ)) = b + 1 := by
    rw [hdist]
    have he : energyScale E / d = Real.exp (b + 1) := by
      simp [d, div_eq_mul_inv, mul_comm, mul_left_comm,
        ne_of_gt hc]
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [he, Real.log_exp]
  have hlim := shiftedLogTruncation_tendsto_off_diagonal E hdne
  rw [hlog] at hlim
  filter_upwards [hlim.eventually (eventually_gt_nhds (show b < b + 1 by linarith))] with n hn
  have hcmp := shiftedLogTruncation_antitone_distance E n
    (x := x) (y := x) (u := 0) (v := (d : ℂ)) (by simp)
  exact le_trans hn.le hcmp

theorem shiftedLogKernel_iSup_truncations (E : Set ℂ) (x y : ℂ) :
    Monotone (fun n => ENNReal.ofReal (shiftedLogTruncation E n x y)) ∧
      shiftedLogKernel E x y = ⨆ n : ℕ, ENNReal.ofReal (shiftedLogTruncation E n x y) := by
  have hm := shiftedLogTruncation_ofReal_monotone E x y
  refine ⟨hm, ?_⟩
  by_cases hxy : x = y
  · subst y
    simp only [shiftedLogKernel]
    exact tendsto_nhds_unique (shiftedLogTruncation_tendsto_diagonal E x)
      (tendsto_atTop_iSup hm)
  · simp only [shiftedLogKernel, ite_eq_right hxy]
    exact tendsto_nhds_unique (ENNReal.tendsto_ofReal
      (shiftedLogTruncation_tendsto_off_diagonal E hxy)) (tendsto_atTop_iSup hm)

/-- The Gaussian comparison persists after subtracting the common reference
and applying the positive Frullani weight. -/
theorem gaussianPairIntegral_weighted_comparison {t D : ℝ} (ht : 0 < t)
    (μ ν : ProbabilityMeasure ℂ) :
    2 * ((gaussianPairIntegral t μ ν - Real.exp (-t * D ^ 2)) / (2 * t)) ≤
      (gaussianPairIntegral t μ μ - Real.exp (-t * D ^ 2)) / (2 * t) +
      (gaussianPairIntegral t ν ν - Real.exp (-t * D ^ 2)) / (2 * t) := by
  have h := gaussianPairIntegral_comparison ht μ ν
  have hn : 2 * (gaussianPairIntegral t μ ν - Real.exp (-t * D ^ 2)) ≤
      (gaussianPairIntegral t μ μ - Real.exp (-t * D ^ 2)) +
      (gaussianPairIntegral t ν ν - Real.exp (-t * D ^ 2)) := by linarith
  have hd := div_le_div_of_nonneg_right hn (show 0 ≤ 2 * t by positivity)
  convert hd using 1 <;> ring

#print axioms gaussianPairIntegral_weighted_comparison

/-- The finite truncation is nonnegative on a compact support. -/
theorem shiftedLogTruncation_nonneg_on_compact {E : Set ℂ} (hE : IsCompact E)
    (n : ℕ) {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) :
    0 ≤ shiftedLogTruncation E n x y := by
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hab : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ hpos).2
    nlinarith
  unfold shiftedLogTruncation
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  exact shiftedLog_integrand_nonneg (dist_le_energyScale_of_isCompact hE hx hy)
    (le_trans ha.le ht.1)

#print axioms shiftedLogTruncation_nonneg_on_compact

/-- A probability measure supported on a compact set belongs to that set almost everywhere. -/
theorem supportedProbability_ae_mem {E : Set ℂ} (hE : IsCompact E)
    (μ : ProbabilityMeasure ℂ) (hμ : μ ∈ supportedProbabilities E) :
    ∀ᵐ x ∂(μ : Measure ℂ), x ∈ E := by
  have hm : (μ : Measure ℂ) E = 1 := hμ
  exact (mem_ae_iff_prob_eq_one hE.isClosed.measurableSet).2 hm

/-- For supported probabilities the nested lower integral of a truncation is
its ordinary real double integral, converted to the extended nonnegative reals. -/
theorem shiftedLogTruncation_lintegral_eq_ofReal {E : Set ℂ} (hE : IsCompact E)
    (μ ν : ProbabilityMeasure ℂ) (hμ : μ ∈ supportedProbabilities E)
    (hν : ν ∈ supportedProbabilities E) (n : ℕ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (shiftedLogTruncation E n x y)
      ∂(ν : Measure ℂ) ∂(μ : Measure ℂ)) =
    ENNReal.ofReal (∫ x, ∫ y, shiftedLogTruncation E n x y
      ∂(ν : Measure ℂ) ∂(μ : Measure ℂ)) := by
  let f : ℂ × ℂ → ℝ := fun p => shiftedLogTruncation E n p.1 p.2
  obtain ⟨hc, C, hC⟩ := shiftedLogTruncation_continuous_bounded E n
  have hf : Integrable f ((μ : Measure ℂ).prod (ν : Measure ℂ)) := by
    apply Integrable.of_bound hc.aestronglyMeasurable C
    exact Filter.Eventually.of_forall (fun p => by simpa [f, Real.norm_eq_abs] using hC p.1 p.2)
  have hsec (x : ℂ) : Integrable (fun y => f (x, y)) (ν : Measure ℂ) := by
    apply Integrable.of_bound ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) C
    exact Filter.Eventually.of_forall (fun y => by simpa [f, Real.norm_eq_abs] using hC x y)
  have hx := supportedProbability_ae_mem hE μ hμ
  have hy := supportedProbability_ae_mem hE ν hν
  have hnonneg : ∀ᵐ x ∂(μ : Measure ℂ), 0 ≤ᵐ[(ν : Measure ℂ)] fun y => f (x, y) := by
    filter_upwards [hx] with x hx'
    filter_upwards [hy] with y hy'
    exact shiftedLogTruncation_nonneg_on_compact hE n hx' hy'
  have houter : 0 ≤ᵐ[(μ : Measure ℂ)] fun x => ∫ y, f (x, y) ∂(ν : Measure ℂ) := by
    filter_upwards [hnonneg] with x hx'
    exact integral_nonneg_of_ae hx'
  rw [ofReal_integral_eq_lintegral_ofReal hf.integral_prod_left houter]
  apply lintegral_congr_ae
  filter_upwards [hnonneg] with x hx'
  exact (ofReal_integral_eq_lintegral_ofReal (hsec x) hx').symm

/-- A single integral against a finite measure commutes with the truncated
positive-time integral. -/
theorem shiftedLogTruncation_integral_swap (E : Set ℂ) (n : ℕ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ) :
    (∫ y, shiftedLogTruncation E n x y ∂μ) =
      ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
        ∫ y, (Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t) ∂μ := by
  let N : ℝ := (n : ℝ) + 1
  let l : ℝ := 1 / N
  let F : ℝ → ℂ → ℝ := fun t y =>
    (Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t)
  have hN : 1 ≤ N := by dsimp [N]; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hNpos : 0 < N := by linarith
  have hlpos : 0 < l := by dsimp [l]; positivity
  have hlN : l ≤ N := by
    dsimp [l]
    apply (div_le_iff₀ hNpos).2
    nlinarith
  have hbound : ∀ t ∈ Set.uIoc l N, ∀ y, ‖F t y‖ ≤ N := by
    intro t ht y
    rw [Set.uIoc_of_le hlN] at ht
    have htpos : 0 < t := lt_trans hlpos ht.1
    have htN : 1 ≤ N * t := by
      have hh := (div_le_iff₀ hNpos).1 (le_of_lt ht.1)
      nlinarith
    have hA0 : 0 ≤ Real.exp (-t * dist x y ^ 2) := (Real.exp_pos _).le
    have hB0 : 0 ≤ Real.exp (-t * energyScale E ^ 2) := (Real.exp_pos _).le
    have hA1 : Real.exp (-t * dist x y ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg (dist x y)]
    have hB1 : Real.exp (-t * energyScale E ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg (energyScale E)]
    dsimp [F]
    rw [abs_div, abs_of_pos (show 0 < 2 * t by positivity)]
    apply (div_le_iff₀ (show 0 < 2 * t by positivity)).2
    have hnum : |Real.exp (-t * dist x y ^ 2) - Real.exp (-t * energyScale E ^ 2)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    nlinarith
  have hm : Measurable (Function.uncurry F) := by dsimp [F, Function.uncurry]; fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.uIoc l N)) := by
    rw [Set.uIoc_of_le hlN]
    infer_instance
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc l N)).prod μ) := by
    apply Integrable.of_bound (C := N) hm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).2
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact Filter.Eventually.of_forall (hbound t ht)
  simpa [shiftedLogTruncation, F, l, N] using (intervalIntegral_integral_swap hf).symm

/-- The shifted Gaussian is jointly integrable over the truncation interval and a finite measure on pairs. -/
theorem shiftedLogIntegrand_integrable_time_prod (E : Set ℂ) (n : ℕ)
    (ρ : Measure (ℂ × ℂ)) [IsFiniteMeasure ρ] :
    Integrable
      (fun p : ℝ × (ℂ × ℂ) =>
        (Real.exp (-p.1 * dist p.2.1 p.2.2 ^ 2) - Real.exp (-p.1 * energyScale E ^ 2)) /
          (2 * p.1))
      ((volume.restrict (Set.uIoc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1))).prod ρ) := by
  let N : ℝ := (n : ℝ) + 1
  let l : ℝ := 1 / N
  let F : ℝ → (ℂ × ℂ) → ℝ := fun t y =>
    (Real.exp (-t * dist y.1 y.2 ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t)
  have hN : 1 ≤ N := by dsimp [N]; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hNpos : 0 < N := by linarith
  have hlpos : 0 < l := by dsimp [l]; positivity
  have hlN : l ≤ N := by
    dsimp [l]
    apply (div_le_iff₀ hNpos).2
    nlinarith
  have hbound : ∀ t ∈ Set.uIoc l N, ∀ y, ‖F t y‖ ≤ N := by
    intro t ht y
    rw [Set.uIoc_of_le hlN] at ht
    have htpos : 0 < t := lt_trans hlpos ht.1
    have htN : 1 ≤ N * t := by
      have hh := (div_le_iff₀ hNpos).1 (le_of_lt ht.1)
      nlinarith
    have hA0 : 0 ≤ Real.exp (-t * dist y.1 y.2 ^ 2) := (Real.exp_pos _).le
    have hB0 : 0 ≤ Real.exp (-t * energyScale E ^ 2) := (Real.exp_pos _).le
    have hA1 : Real.exp (-t * dist y.1 y.2 ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg (dist y.1 y.2)]
    have hB1 : Real.exp (-t * energyScale E ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg (energyScale E)]
    dsimp [F]
    rw [abs_div, abs_of_pos (show 0 < 2 * t by positivity)]
    apply (div_le_iff₀ (show 0 < 2 * t by positivity)).2
    have hnum : |Real.exp (-t * dist y.1 y.2 ^ 2) - Real.exp (-t * energyScale E ^ 2)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    nlinarith
  have hm : Measurable (Function.uncurry F) := by dsimp [F, Function.uncurry]; fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.uIoc l N)) := by
    rw [Set.uIoc_of_le hlN]
    infer_instance
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc l N)).prod ρ) := by
    apply Integrable.of_bound (C := N) hm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).2
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact Filter.Eventually.of_forall (hbound t ht)
  exact hf


/-- Averaging the shifted Gaussian over a product probability preserves its reference term. -/
theorem shiftedLogIntegrand_integral_prod_eq_weighted (E : Set ℂ) {t : ℝ} (ht : 0 ≤ t)
    (μ ν : ProbabilityMeasure ℂ) :
    (∫ p : ℂ × ℂ,
      (Real.exp (-t * dist p.1 p.2 ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t)
      ∂((μ : Measure ℂ).prod (ν : Measure ℂ))) =
      (gaussianPairIntegral t μ ν - Real.exp (-t * energyScale E ^ 2)) / (2 * t) := by
  let ρ : Measure (ℂ × ℂ) := (μ : Measure ℂ).prod (ν : Measure ℂ)
  let G : ℂ × ℂ → ℝ := fun p => Real.exp (-t * dist p.1 p.2 ^ 2)
  have hGcont : Continuous G := by dsimp [G]; fun_prop
  have hG : Integrable G ρ := by
    apply Integrable.of_bound hGcont.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro p
    dsimp [G]
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    nlinarith [sq_nonneg (dist p.1 p.2)]
  change (∫ p, (G p - Real.exp (-t * energyScale E ^ 2)) / (2 * t) ∂ρ) = _
  rw [integral_div, integral_sub hG (integrable_const _)]
  have hGP : (∫ p, G p ∂ρ) = gaussianPairIntegral t μ ν := by
    simpa [ρ, G, gaussianPairIntegral] using (integral_prod G hG)
  rw [hGP]
  simp [ρ, integral_const]


/-- The real double integral of a truncation is an interval integral of weighted Gaussian averages. -/
theorem shiftedLogTruncation_integral_eq_weighted_gaussian (E : Set ℂ) (n : ℕ)
    (μ ν : ProbabilityMeasure ℂ) :
    (∫ x, ∫ y, shiftedLogTruncation E n x y ∂(ν : Measure ℂ) ∂(μ : Measure ℂ)) =
      ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
        (gaussianPairIntegral t μ ν - Real.exp (-t * energyScale E ^ 2)) / (2 * t) := by
  let ρ : Measure (ℂ × ℂ) := (μ : Measure ℂ).prod (ν : Measure ℂ)
  let F : ℝ → (ℂ × ℂ) → ℝ := fun t p =>
    (Real.exp (-t * dist p.1 p.2 ^ 2) - Real.exp (-t * energyScale E ^ 2)) / (2 * t)
  let H : ℂ × ℂ → ℝ := fun p => shiftedLogTruncation E n p.1 p.2
  obtain ⟨hc, C, hC⟩ := shiftedLogTruncation_continuous_bounded E n
  have hH : Integrable H ρ := by
    apply Integrable.of_bound hc.aestronglyMeasurable C
    exact Filter.Eventually.of_forall (fun p => by simpa [H, Real.norm_eq_abs] using hC p.1 p.2)
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1))).prod ρ) := by
    exact shiftedLogIntegrand_integrable_time_prod E n ρ
  have ha : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hab : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ hnpos).2
    nlinarith
  calc
    _ = ∫ p, H p ∂ρ := by
      simpa [H, ρ] using (integral_prod H hH).symm
    _ = ∫ p, (∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), F t p) ∂ρ := by
      rfl
    _ = ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1), ∫ p, F t p ∂ρ :=
      (intervalIntegral_integral_swap hF).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : 0 ≤ t := by
        rw [Set.uIcc_of_le hab] at ht
        exact le_trans ha.le ht.1
      exact shiftedLogIntegrand_integral_prod_eq_weighted E ht' μ ν

/-- The weighted Gaussian average is integrable over each truncation interval. -/
theorem weightedGaussianPair_intervalIntegrable (E : Set ℂ) (n : ℕ)
    (μ ν : ProbabilityMeasure ℂ) :
    IntervalIntegrable
      (fun t : ℝ => (gaussianPairIntegral t μ ν - Real.exp (-t * energyScale E ^ 2)) / (2 * t))
      volume (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  let ρ : Measure (ℂ × ℂ) := (μ : Measure ℂ).prod (ν : Measure ℂ)
  let F : ℝ × (ℂ × ℂ) → ℝ := fun p =>
    (Real.exp (-p.1 * dist p.2.1 p.2.2 ^ 2) - Real.exp (-p.1 * energyScale E ^ 2)) / (2 * p.1)
  have hF := shiftedLogIntegrand_integrable_time_prod E n ρ
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hab : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ hpos).2
    nlinarith
  apply intervalIntegrable_iff.mpr
  change Integrable (fun t : ℝ => (gaussianPairIntegral t μ ν - Real.exp (-t * energyScale E ^ 2)) / (2 * t))
    (volume.restrict (Set.uIoc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)))
  apply hF.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le hab] at ht
  have ht0 : 0 ≤ t := le_trans ha.le ht.1.le
  exact shiftedLogIntegrand_integral_prod_eq_weighted E ht0 μ ν

/-- Integrating the weighted Gaussian comparison gives a comparison on each truncation interval. -/
theorem weightedGaussianPair_interval_comparison (E : Set ℂ) (n : ℕ)
    (μ ν : ProbabilityMeasure ℂ) :
    let I := fun (a b : ProbabilityMeasure ℂ) =>
      ∫ t in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
        (gaussianPairIntegral t a b - Real.exp (-t * energyScale E ^ 2)) / (2 * t)
    2 * I μ ν ≤ I μ μ + I ν ν := by
  dsimp only
  let W : ProbabilityMeasure ℂ → ProbabilityMeasure ℂ → ℝ → ℝ := fun a b t =>
    (gaussianPairIntegral t a b - Real.exp (-t * energyScale E ^ 2)) / (2 * t)
  have hmn : IntervalIntegrable (W μ ν) volume (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    weightedGaussianPair_intervalIntegrable E n μ ν
  have hmm : IntervalIntegrable (W μ μ) volume (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    weightedGaussianPair_intervalIntegrable E n μ μ
  have hnn : IntervalIntegrable (W ν ν) volume (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    weightedGaussianPair_intervalIntegrable E n ν ν
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hab : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ hpos).2
    nlinarith
  have h := intervalIntegral.integral_mono_on hab (hmn.const_mul 2) (hmm.add hnn)
    (fun t ht => gaussianPairIntegral_weighted_comparison (lt_of_lt_of_le ha ht.1) μ ν)
  simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hmm hnn, W] using h

theorem shiftedLogTruncation_pair_comparison {E : Set ℂ} (hE : IsCompact E)
    {μ ν : ProbabilityMeasure ℂ} (hμ : μ ∈ supportedProbabilities E)
    (hν : ν ∈ supportedProbabilities E) (n : ℕ) :
    let J := fun (a b : ProbabilityMeasure ℂ) =>
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (shiftedLogTruncation E n x y)
        ∂(b : Measure ℂ) ∂(a : Measure ℂ)
    2 * J μ ν ≤ J μ μ + J ν ν := by
  dsimp only
  rw [shiftedLogTruncation_lintegral_eq_ofReal hE μ ν hμ hν n,
    shiftedLogTruncation_lintegral_eq_ofReal hE μ μ hμ hμ n,
    shiftedLogTruncation_lintegral_eq_ofReal hE ν ν hν hν n]
  simp only [shiftedLogTruncation_integral_eq_weighted_gaussian]
  have h := weightedGaussianPair_interval_comparison E n μ ν
  dsimp only at h
  have h' := (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le
  simpa only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat] using h'

/-- The mixed shifted-log lower integral is the supremum of the finite
truncation lower integrals, including infinite values. -/
theorem shiftedLogPairIntegral_iSup_truncations (E : Set ℂ)
    (μ ν : ProbabilityMeasure ℂ) :
    shiftedLogPairIntegral E μ ν = ⨆ n : ℕ,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (shiftedLogTruncation E n x y)
        ∂(ν : Measure ℂ) ∂(μ : Measure ℂ) := by
  let K : ℕ → ℂ × ℂ → ENNReal := fun n p =>
    ENNReal.ofReal (shiftedLogTruncation E n p.1 p.2)
  have hK : ∀ n, Measurable (K n) := by
    intro n
    exact ENNReal.continuous_ofReal.measurable.comp
      (shiftedLogTruncation_continuous_bounded E n).1.measurable
  have hmono : Monotone K := by
    intro i j hij p
    exact (shiftedLogKernel_iSup_truncations E p.1 p.2).1 hij
  have hinner (x : ℂ) :
      (∫⁻ y, shiftedLogKernel E x y ∂(ν : Measure ℂ)) =
        ⨆ n, ∫⁻ y, K n (x, y) ∂(ν : Measure ℂ) := by
    calc
      _ = ∫⁻ y, ⨆ n, K n (x, y) ∂(ν : Measure ℂ) := by
        apply lintegral_congr
        intro y
        exact (shiftedLogKernel_iSup_truncations E x y).2
      _ = _ := by
        apply lintegral_iSup
        · intro n
          exact (hK n).comp (measurable_const.prodMk measurable_id)
        · intro i j hij y
          exact hmono hij (x, y)
  unfold shiftedLogPairIntegral
  calc
    _ = ∫⁻ x, ⨆ n, ∫⁻ y, K n (x, y) ∂(ν : Measure ℂ) ∂(μ : Measure ℂ) := by
      apply lintegral_congr
      exact hinner
    _ = _ := by
      apply lintegral_iSup
      · intro n
        exact (hK n).lintegral_prod_right'
      · intro i j hij x
        apply lintegral_mono
        intro y
        exact hmono hij (x, y)

theorem shiftedLogPairIntegral_comparison {E : Set ℂ} (hE : IsCompact E)
    {μ ν : ProbabilityMeasure ℂ} (hμ : μ ∈ supportedProbabilities E)
    (hν : ν ∈ supportedProbabilities E) :
    2 * shiftedLogPairIntegral E μ ν ≤
      shiftedLogPairIntegral E μ μ + shiftedLogPairIntegral E ν ν := by
  rw [shiftedLogPairIntegral_iSup_truncations E μ ν, ENNReal.mul_iSup]
  apply iSup_le
  intro n
  have h := shiftedLogTruncation_pair_comparison hE hμ hν n
  dsimp only at h
  apply le_trans h
  apply add_le_add
  · rw [shiftedLogPairIntegral_iSup_truncations E μ μ]
    exact le_iSup (fun k : ℕ => ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (shiftedLogTruncation E k x y) ∂(μ : Measure ℂ) ∂(μ : Measure ℂ)) n
  · rw [shiftedLogPairIntegral_iSup_truncations E ν ν]
    exact le_iSup (fun k : ℕ => ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (shiftedLogTruncation E k x y) ∂(ν : Measure ℂ) ∂(ν : Measure ℂ)) n

/-- A potential constant on the support has that same mixed integral against
every probability supported on the set. -/
theorem shiftedLogPairIntegral_eq_of_constant_potential {E : Set ℂ} (hE : IsCompact E)
    (μ ν : ProbabilityMeasure ℂ) (hν : ν ∈ supportedProbabilities E) {κ : ENNReal}
    (hpotential : ∀ x ∈ E, (∫⁻ y, shiftedLogKernel E x y ∂(μ : Measure ℂ)) = κ) :
    shiftedLogPairIntegral E ν μ = κ := by
  unfold shiftedLogPairIntegral
  calc
    _ = ∫⁻ _ : ℂ, κ ∂(ν : Measure ℂ) := by
      apply lintegral_congr_ae
      filter_upwards [supportedProbability_ae_mem hE ν hν] with x hx
      exact hpotential x hx
    _ = κ := by simp

theorem logEnergy_eq_of_constant_shiftedPotential {E : Set ℂ} (hE : IsCompact E)
    {μ : ProbabilityMeasure ℂ} (hμ : μ ∈ supportedProbabilities E)
    {m : ℝ} (hm : 0 < m) (hscale : m ≤ energyScale E)
    (hpotential : ∀ x ∈ E, (∫⁻ y, shiftedLogKernel E x y ∂(μ : Measure ℂ)) =
      ENNReal.ofReal (Real.log (energyScale E / m))) :
    logEnergy E = ((-Real.log m : ℝ) : EReal) := by
  let κ : ENNReal := ENNReal.ofReal (Real.log (energyScale E / m))
  have hscale0 : 0 < energyScale E := lt_of_lt_of_le hm hscale
  have hratio : 1 ≤ energyScale E / m := (le_div_iff₀ hm).2 (by simpa using hscale)
  have hlog : 0 ≤ Real.log (energyScale E / m) := Real.log_nonneg hratio
  have hκ : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmix (ν : ProbabilityMeasure ℂ) (hν : ν ∈ supportedProbabilities E) :
      shiftedLogPairIntegral E ν μ = κ :=
    shiftedLogPairIntegral_eq_of_constant_potential hE μ ν hν hpotential
  have hself : shiftedLogPairIntegral E μ μ = κ := hmix μ hμ
  have hmin (ν : ProbabilityMeasure ℂ) (hν : ν ∈ supportedProbabilities E) :
      κ ≤ shiftedLogPairIntegral E ν ν := by
    have h := shiftedLogPairIntegral_comparison hE hν hμ
    rw [hmix ν hν, hself, two_mul] at h
    exact (ENNReal.add_le_add_iff_right hκ).mp h
  have hkE : (κ : EReal) = (Real.log (energyScale E / m) : EReal) := by
    simp [κ, EReal.coe_ennreal_ofReal, max_eq_left hlog]
  have hshift : (κ : EReal) - (Real.log (energyScale E) : EReal) =
      ((-Real.log m : ℝ) : EReal) := by
    rw [hkE, ← EReal.coe_sub, Real.log_div hscale0.ne' hm.ne']
    congr 1
    ring
  have hlower (ν : ProbabilityMeasure ℂ) (hν : ν ∈ supportedProbabilities E) :
      ((-Real.log m : ℝ) : EReal) ≤ measureLogEnergy E ν := by
    rw [← hshift]
    unfold measureLogEnergy
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmin ν hν)) le_rfl
  have hattain : measureLogEnergy E μ = ((-Real.log m : ℝ) : EReal) := by
    unfold measureLogEnergy
    change (shiftedLogPairIntegral E μ μ : EReal) - _ = _
    rw [hself, hshift]
  unfold logEnergy
  apply le_antisymm
  · exact (sInf_le (show measureLogEnergy E μ ∈
      measureLogEnergy E '' supportedProbabilities E from ⟨μ, hμ, rfl⟩)).trans_eq hattain
  · apply le_sInf
    rintro z ⟨ν, hν, rfl⟩
    exact hlower ν hν

/-- Enlarging a compact set cannot decrease its distance scale, provided the
smaller set is nonempty. -/
theorem energyScale_le_of_subset_compact {E K : Set ℂ} (hK : IsCompact K)
    (hEK : E ⊆ K) (hne : E.Nonempty) : energyScale E ≤ energyScale K := by
  unfold energyScale at *
  apply max_le
  · exact le_max_left _ _
  · apply csSup_le
    · obtain ⟨x, hx⟩ := hne
      exact ⟨0, x, hx, x, hx, by simp⟩
    · rintro r ⟨x, hx, y, hy, rfl⟩
      exact dist_le_energyScale_of_isCompact hK (hEK hx) (hEK hy)

/-- On the smaller compact support, changing scale adds one nonnegative
constant to the extended logarithmic kernel. -/
theorem shiftedLogKernel_scale_shift {E K : Set ℂ} (hE : IsCompact E)
    (_hEK : E ⊆ K) (hscale : energyScale E ≤ energyScale K)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) :
    shiftedLogKernel K x y = shiftedLogKernel E x y +
      ENNReal.ofReal (Real.log (energyScale K) - Real.log (energyScale E)) := by
  have hEpos : 0 < energyScale E := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hKpos : 0 < energyScale K := lt_of_lt_of_le hEpos hscale
  have hC : 0 ≤ Real.log (energyScale K) - Real.log (energyScale E) :=
    sub_nonneg.mpr (Real.log_le_log hEpos hscale)
  by_cases hxy : x = y
  · simp [shiftedLogKernel, hxy]
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hdist := dist_le_energyScale_of_isCompact hE hx hy
    have hratio : 1 ≤ energyScale E / dist x y := (le_div_iff₀ hd).2 (by simpa using hdist)
    have hlog : 0 ≤ Real.log (energyScale E / dist x y) := Real.log_nonneg hratio
    have heq : Real.log (energyScale K / dist x y) =
        Real.log (energyScale E / dist x y) + (Real.log (energyScale K) - Real.log (energyScale E)) := by
      rw [Real.log_div hKpos.ne' hd.ne', Real.log_div hEpos.ne' hd.ne']
      ring
    simp only [shiftedLogKernel, ite_eq_right hxy, heq, ENNReal.ofReal_add hlog hC]

theorem measureLogEnergy_restrict_scale {E K : Set ℂ} (hE : IsCompact E)
    (hK : IsCompact K) (hEK : E ⊆ K) {μ : ProbabilityMeasure ℂ}
    (hμ : μ ∈ supportedProbabilities E) :
    measureLogEnergy K μ = measureLogEnergy E μ := by
  have hae := supportedProbability_ae_mem hE μ hμ
  have hne : E.Nonempty := by
    obtain ⟨x, hx⟩ := hae.exists
    exact ⟨x, hx⟩
  have hscale := energyScale_le_of_subset_compact hK hEK hne
  let c : ℝ := Real.log (energyScale K) - Real.log (energyScale E)
  let k : ENNReal := ENNReal.ofReal c
  have hepos : 0 < energyScale E := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.log_le_log hepos hscale)
  have hpair : shiftedLogPairIntegral K μ μ = shiftedLogPairIntegral E μ μ + k := by
    unfold shiftedLogPairIntegral
    calc
      _ = ∫⁻ x, ∫⁻ y, (shiftedLogKernel E x y + k) ∂(μ : Measure ℂ) ∂(μ : Measure ℂ) := by
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        apply lintegral_congr_ae
        filter_upwards [hae] with y hy
        exact shiftedLogKernel_scale_shift hE hEK hscale hx hy
      _ = ∫⁻ x, ((∫⁻ y, shiftedLogKernel E x y ∂(μ : Measure ℂ)) + k) ∂(μ : Measure ℂ) := by
        apply lintegral_congr
        intro x
        rw [lintegral_add_right _ measurable_const, lintegral_const]
        simp
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const]; simp
  unfold measureLogEnergy
  change (shiftedLogPairIntegral K μ μ : EReal) - (Real.log (energyScale K) : EReal) =
    (shiftedLogPairIntegral E μ μ : EReal) - (Real.log (energyScale E) : EReal)
  rw [hpair, EReal.coe_ennreal_add]
  have hk : (k : EReal) = (c : EReal) := by simp [k, EReal.coe_ennreal_ofReal, max_eq_left hc]
  rw [hk]
  have hcEq : (c : EReal) = (Real.log (energyScale K) : EReal) - (Real.log (energyScale E) : EReal) := by
    simp [c, EReal.coe_sub]
  rw [hcEq]
  cases h : (shiftedLogPairIntegral E μ μ : EReal) <;> simp [← EReal.coe_sub, ← EReal.coe_add]
  ring


end RigidityBubbles

#print axioms RigidityBubbles.gaussian_kernel_convolution
#print axioms RigidityBubbles.gaussian_section_integrable
#print axioms RigidityBubbles.gaussian_section_average_bounds
#print axioms RigidityBubbles.gaussian_smoothed_square_inequality
#print axioms RigidityBubbles.gaussian_smoothed_product_integral
#print axioms RigidityBubbles.gaussianPairIntegral_comparison
#print axioms RigidityBubbles.shiftedLogTruncation_ofReal_eq_zero_of_scale_le
#print axioms RigidityBubbles.shiftedLogTruncation_ofReal_monotone
#print axioms RigidityBubbles.shiftedLogTruncation_tendsto_off_diagonal
#print axioms RigidityBubbles.shiftedLogTruncation_tendsto_diagonal
#print axioms RigidityBubbles.shiftedLogKernel_iSup_truncations

#print axioms RigidityBubbles.shiftedLogTruncation_continuous_bounded

#print axioms RigidityBubbles.dist_le_energyScale_of_isCompact

#print axioms RigidityBubbles.shiftedLogTruncation_pair_comparison
#print axioms RigidityBubbles.shiftedLogIntegrand_integrable_time_prod
#print axioms RigidityBubbles.shiftedLogIntegrand_integral_prod_eq_weighted
#print axioms RigidityBubbles.shiftedLogTruncation_integral_eq_weighted_gaussian
#print axioms RigidityBubbles.weightedGaussianPair_intervalIntegrable
#print axioms RigidityBubbles.weightedGaussianPair_interval_comparison

#print axioms RigidityBubbles.shiftedLogPairIntegral_comparison

#print axioms RigidityBubbles.logEnergy_eq_of_constant_shiftedPotential

#print axioms RigidityBubbles.measureLogEnergy_restrict_scale
