module

public import RigidityBubbles.Analytic.CoefficientBasics
public import RigidityBubbles.Analytic.SquareRoot
public import RigidityBubbles.Analytic.HardyProduct
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal


/-!
# Taylor and convergence facts for disk power series

This module supplies `diskTaylorCoeff_spec`, `summable_of_diskSeries_radius`,
and `diskSeries_analytic` for Lemma 5.4 (`lem:hardy-bergman-estimate`). These
coefficient facts support the proof without changing the manuscript's
Hardy or Bergman norms.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace RigidityBubbles

/-- Taylor expansion on the disk, with the stated constant and linear coefficients. -/
theorem diskTaylorCoeff_spec {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f unitDisk) :
    DiskSeries f (diskTaylorCoeff f) ∧
    diskTaylorCoeff f 0 = f 0 ∧ diskTaylorCoeff f 1 = deriv f 0 := by
  have hball : Metric.ball (0 : ℂ) 1 = unitDisk := by
    ext z
    simp [unitDisk, Metric.mem_ball, dist_zero_right]
  have hd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := by
    rw [hball]
    exact hf.differentiableOn
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [hball]
    simpa only [diskTaylorCoeff, sub_zero, smul_eq_mul, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using Complex.hasSum_taylorSeries_on_ball hd hzball
  · simp [diskTaylorCoeff, iteratedDeriv_zero]
  · simp [diskTaylorCoeff, iteratedDeriv_one]


/-- A disk series is absolutely convergent on any smaller closed disk. -/
theorem summable_of_diskSeries_radius {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : DiskSeries f a) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n => ‖a n‖ * r ^ n) := by
  let R : ℝ := (r + 1) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hRdisk : (R : ℂ) ∈ unitDisk := by
    simpa [unitDisk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] using hR1
  have hc := (h (R : ℂ) hRdisk).tendsto_sum_nat.cauchySeq
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq hc
  have hratio : 0 ≤ r / R := div_nonneg hr hR.le
  have hlt : r / R < 1 := (div_lt_one hR).2 hrR
  have hg : Summable (fun n : ℕ => C * (r / R) ^ n) :=
    (summable_geometric_of_lt_one hratio hlt).mul_left C
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) _ hg
  intro n
  have hbound : ‖a n‖ * R ^ n ≤ C := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] using hC n
  have heq : R * (r / R) = r := by field_simp [ne_of_gt hR]
  calc
    ‖a n‖ * r ^ n = (‖a n‖ * R ^ n) * (r / R) ^ n := by
      rw [mul_assoc, ← mul_pow, heq]
    _ ≤ C * (r / R) ^ n := mul_le_mul_of_nonneg_right hbound (pow_nonneg hratio n)


/-- A convergent power series on the disk defines an analytic function there. -/
theorem diskSeries_analytic {f : ℂ → ℂ} {a : ℕ → ℂ} (h : DiskSeries f a) :
    AnalyticOnNhd ℂ f unitDisk := by
  intro z hz
  have hz1 : ‖z‖ < 1 := hz
  let s : NNReal := NNReal.mk ((‖z‖ + 1) / 2) (by positivity)
  have hspos : 0 < (s : ℝ) := by
    simp only [s, NNReal.coe_mk]
    positivity
  have hsz : ‖z‖ < (s : ℝ) := by
    simp only [s, NNReal.coe_mk]
    linarith
  have hs1 : (s : ℝ) < 1 := by
    simp only [s, NNReal.coe_mk]
    linarith
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hsum : Summable (fun n => ‖p n‖ * (s : ℝ) ^ n) := by
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using
      (summable_of_diskSeries_radius h hspos.le hs1)
  have hp : HasFPowerSeriesOnBall f p 0 (s : ENNReal) := by
    refine ⟨p.le_radius_of_summable hsum, ?_, ?_⟩
    · exact ENNReal.coe_pos.mpr (by exact_mod_cast hspos)
    · intro y hy
      have hydisk : y ∈ unitDisk := by
        rw [Metric.eball_coe] at hy
        have hy' : ‖y‖ < (s : ℝ) := by
          simpa [Metric.mem_ball, dist_zero_right] using hy
        exact lt_trans hy' hs1
      simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h y hydisk
  apply hp.analyticAt_of_mem
  rw [Metric.eball_coe]
  simpa [Metric.mem_ball, dist_zero_right] using hsz
end RigidityBubbles

#print axioms RigidityBubbles.diskTaylorCoeff_spec
#print axioms RigidityBubbles.diskSeries_analytic
