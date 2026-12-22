module

public import RigidityBubbles.Conformal.BoundaryCurvature

/-!
# Boundary energy and the analytic square root

This module contains the energy identities in the proof of `thm:globalWe3`
(Theorem 1.1).

* `rigidity_boundary_energy`: (3.6) `eq:boundary-energy-global-three`, the average of
  the jump condition multiplied by `|Φ'|²`.
* `rigidity_square_root_series`: the square root `F = exp (L / 2)` of
  `G (z) = Φ' (1 / z)`, with `F 0 = √c` and vanishing linear coefficient.
* `rigidity_perimeter_parseval`: (3.7) `eq:perimeter-F-global-three`.
* `rigidity_weighted_parseval`: (3.8) `eq:weighted-F-global-three`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The difference between the squared-speed mean and the normalised area, the
quantity `D_Φ` of the paper. -/
def rigiditySquaredSpeedGap {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) : ℝ :=
  rigidityAngleMean (fun t => (rigidityBoundarySpeed tr t) ^ 2) - 1

/-- Multiplying the jump condition by `|Φ'|²` and averaging gives (3.6)
`eq:boundary-energy-global-three`. -/
theorem rigidity_boundary_energy (b : BubbleSolution)
    {F : ExteriorMap (closure b.domain.interior)} {tr : RigidityExteriorTrace b.domain F}
    (coord : RigidityArcCoordinate tr) (ℓ : RigidityLogarithm tr)
    (hq : ∀ᵐ t ∂(volume : Measure ℝ),
      b.normalDerivative (coord.s t) = (rigidityBoundarySpeed tr t)⁻¹) :
    rigidityAngleMean (fun t => rigidityBoundarySpeed tr t * rigidityLambdaLogSpeed tr t) =
      (b.weber / 2 - b.domain.length / (2 * Real.pi)) * rigiditySquaredSpeedGap tr := by
  obtain ⟨hc, hv⟩ := rigidity_speed_regular tr
  have hvΛ : Continuous fun t => rigidityBoundarySpeed tr t * rigidityLambdaLogSpeed tr t :=
    hc.mul ℓ.continuous_lambdaLogSpeed
  have hdiff : Continuous fun t => rigidityBoundarySpeed tr t -
      rigidityBoundarySpeed tr t * rigidityLambdaLogSpeed tr t := hc.sub hvΛ
  have h : rigidityAngleMean (fun t => rigidityBoundarySpeed tr t -
      rigidityBoundarySpeed tr t * rigidityLambdaLogSpeed tr t - b.weber / 2) =
      rigidityAngleMean (fun t => (b.domain.length / (2 * Real.pi) - b.weber / 2) *
        rigidityBoundarySpeed tr t ^ 2) := by
    simp only [rigidityAngleMean]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [rigidity_jump_conformal b coord ℓ hq] with t ht _
    rw [← ht]
    have := (hv t).ne'
    field_simp
  rw [rigidityAngleMean_sub hdiff continuous_const, rigidityAngleMean_sub hc hvΛ,
    rigidityAngleMean_const,
    rigidityAngleMean_const_mul, rigidity_arc_speed_mean coord] at h
  rw [rigiditySquaredSpeedGap]
  linarith

section SquareRoot

variable {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
  {tr : RigidityExteriorTrace D F}

private theorem exp_half_mul_self (w : ℂ) :
    Complex.exp (w / 2) * Complex.exp (w / 2) = Complex.exp w := by
  rw [← Complex.exp_add, add_halves]

/-- The analytic square root of `G (z) = Φ' (1 / z)`. Its square has the coefficients
of `G`, its value at the origin is `√c`, and its linear coefficient vanishes. -/
theorem rigidity_square_root_series (ℓ : RigidityLogarithm tr) :
    ∃ a : ℕ → ℂ, DiskSeries (fun z => Complex.exp (ℓ.L z / 2)) a ∧
      (∀ n, diskConvolution a a n = (F.c : ℂ) * exteriorDerivativeCoeff F n) ∧
      a 0 = (√F.c : ℝ) ∧ a 1 = 0 := by
  have hs : AnalyticOnNhd ℂ (fun z => Complex.exp (ℓ.L z / 2)) unitDisk := fun z hz =>
    ((diskSeries_analytic ℓ.series z hz).div_const (c := 2)).cexp'
  obtain ⟨ha, ha0, -⟩ := diskTaylorCoeff_spec hs
  set a := diskTaylorCoeff fun z => Complex.exp (ℓ.L z / 2)
  have hneg : DiskSeries (fun z => -tr.G z) (fun k => -diskConvolution a a k) := by
    refine diskSeries_neg_product ha ha fun z hz => ?_
    dsimp only
    rw [exp_half_mul_self, ← ℓ.exp_eq (mem_closedBall_zero_iff.2 (le_of_lt hz))]
  have hconv := diskSeries_unique
    (fun z hz => by simpa using (hneg z hz).neg : DiskSeries tr.G (diskConvolution a a))
    (rigidity_exterior_derivative_series tr)
  have h0 : a 0 = (√F.c : ℝ) := by
    rw [ha0, ℓ.map_zero, Real.sqrt_eq_rpow, Real.rpow_def_of_pos F.positive]
    push_cast
    congr 1
    ring
  refine ⟨a, ha, hconv, h0, ?_⟩
  -- The coefficient of `z` in `F²` vanishes, and `c₀ ≠ 0`.
  have h1 := hconv 1
  have h00 : a 0 ≠ 0 := by
    rw [h0]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 F.positive).ne'
  simp only [diskConvolution, Finset.sum_range_succ, Finset.sum_range_zero,
    exteriorDerivativeCoeff, mul_zero, zero_add, Nat.sub_zero, Nat.sub_self] at h1
  have h2 : 2 * a 0 * a 1 = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero h00)

private theorem square_root_continuousOn (ℓ : RigidityLogarithm tr) :
    ContinuousOn (fun z => Complex.exp (ℓ.L z / 2)) (Metric.closedBall (0 : ℂ) 1) :=
  (ℓ.continuousOn.div_const 2).cexp

/-- `|Φ' (e^{it})| = |F (e^{-it})|²`. -/
theorem rigidity_speed_eq_square (ℓ : RigidityLogarithm tr) (t : ℝ) :
    rigidityBoundarySpeed tr t =
      ‖Complex.exp (ℓ.L (rigidityRadialPoint 1 t) / 2)‖ ^ 2 := by
  rw [← norm_pow, pow_two, exp_half_mul_self, rigidityBoundarySpeed,
    ← ℓ.exp_eq (rigidityRadialPoint_one_mem t)]

/-- The perimeter in terms of the coefficients of the square root, (3.7)
`eq:perimeter-F-global-three`. -/
theorem rigidity_perimeter_parseval (ℓ : RigidityLogarithm tr) {a : ℕ → ℂ}
    (ha : DiskSeries (fun z => Complex.exp (ℓ.L z / 2)) a) :
    HasSum (fun n => ‖a n‖ ^ 2) (rigidityAngleMean (rigidityBoundarySpeed tr)) := by
  rw [show rigidityBoundarySpeed tr = _ from funext (rigidity_speed_eq_square ℓ)]
  exact rigidity_boundary_parseval ha (square_root_continuousOn ℓ)

/-- The boundary energy in terms of the coefficients of the square root, (3.8)
`eq:weighted-F-global-three`. On the circle
`|Φ'| Λ log |Φ'| = |F|² 2 Re (z F' / F) = 2 Re (z F' conj F)`. -/
theorem rigidity_weighted_parseval (ℓ : RigidityLogarithm tr) {a : ℕ → ℂ}
    (ha : DiskSeries (fun z => Complex.exp (ℓ.L z / 2)) a) :
    HasSum (fun n : ℕ => 2 * ((n : ℝ) * ‖a n‖ ^ 2)) (rigidityAngleMean fun t =>
      rigidityBoundarySpeed tr t * rigidityLambdaLogSpeed tr t) := by
  -- `z F' (z)` is continuous on the closed disk and has the coefficients `n cₙ`.
  let g : ℂ → ℂ := fun z => rigidityEuler ℓ.l z / 2 * Complex.exp (ℓ.L z / 2)
  have hF := square_root_continuousOn ℓ
  have hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) :=
    ((rigidityEuler_continuousOn ℓ.summable).div_const 2).mul hF
  have hgs : DiskSeries g (fun n => (n : ℂ) * a n) := by
    intro z hz
    have hd : deriv (fun z => Complex.exp (ℓ.L z / 2)) z =
        Complex.exp (ℓ.L z / 2) * (deriv ℓ.L z / 2) :=
      ((diskSeries_analytic ℓ.series z hz).differentiableAt.hasDerivAt.div_const 2).cexp.deriv
    have he : g z = z * deriv (fun z => Complex.exp (ℓ.L z / 2)) z := by
      simp only [g, hd, rigidityEuler_eq ℓ.series hz]
      ring
    rw [he]
    apply (hasSum_nat_add_iff' 1).mp
    convert (diskSeries_deriv ha z hz).mul_left z using 1
    · funext n
      simp only [pow_succ]
      ring
    · simp
  have h := (rigidity_boundary_parseval_inner ha hgs hF hg).mul_left 2
  rw [← rigidityAngleMean_const_mul] at h
  have hval (t : ℝ) : 2 * (g (rigidityRadialPoint 1 t) *
      star (Complex.exp (ℓ.L (rigidityRadialPoint 1 t) / 2))).re =
      rigidityBoundarySpeed tr t * rigidityLambdaLogSpeed tr t := by
    simp only [g, rigidity_speed_eq_square ℓ, ℓ.lambdaLogSpeed_eq, Complex.star_def,
      mul_assoc, Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, ← Complex.ofReal_ofNat, Complex.div_ofReal_re]
    ring
  simp only [hval] at h
  refine h.congr_fun fun n => ?_
  rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

end SquareRoot

end RigidityBubbles
