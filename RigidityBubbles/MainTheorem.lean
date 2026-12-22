module

public import RigidityBubbles.Main
public import RigidityBubbles.Geometry.IsoperimetricDomain
public import RigidityBubbles.Geometry.PressureFormula
public import RigidityBubbles.Algebra.WeberThreshold
public import RigidityBubbles.Conformal.RigidityGap
public import Mathlib.Tactic.Ring

/-!
# Global rigidity theorem

The statement of `thm:globalWe3` (Theorem 1.1) is defined in `Main`.
The argument combines the conformal boundary energy, the coefficient gap
estimate, and strict isoperimetry.
-/

@[expose] public section

namespace RigidityBubbles

/-- The global rigidity assertion for the modelled free-boundary problem. -/
theorem global_rigidity_holds : GlobalRigidity := by
  intro b hnc
  let p := b.domain.length / (2 * Real.pi)
  have hp : 1 < p := (one_lt_div Real.two_pi_pos).2 (b.two_pi_lt_length hnc)
  obtain ⟨F⟩ := exteriorMap_exists _ b.domain.filled_rectifiable_closure
  obtain ⟨tr⟩ := rigidity_exterior_trace_exists b.domain F
  obtain ⟨coord⟩ := rigidity_arc_coordinate_exists tr
  have hpMean : rigidityAngleMean (rigidityBoundarySpeed tr) = p :=
    rigidity_arc_speed_mean coord
  have hPotential := rigidity_pullback_potential b tr
  have hNormal := rigidity_pullback_normal_derivative b coord hPotential
  obtain ⟨L, hL, hLCont, hExp⟩ :=
    rigidity_logarithm_exists tr.G_analytic tr.G_continuous tr.G_nonzero
  obtain ⟨hPhaseAC, hPhaseCurvature⟩ := rigidity_phase_curvature b coord hLCont hExp
  have hPhase := rigidity_phase_jump b coord hPhaseCurvature hNormal
    (rigidity_arc_ae coord b.jump_ae)
  obtain ⟨hSlopeCont, hSlopePeriod⟩ := rigidity_phase_slope_continuous b tr
  have hRadial :=
    rigidity_radial_phase_limit hL hLCont hPhaseAC hSlopeCont hSlopePeriod hPhase
  obtain ⟨a, ha, ha1⟩ := rigidity_square_root_series tr hL hExp
  have hPerimeter : HasSum (fun n => ‖a n‖ ^ 2) p := by
    rw [← hpMean]
    exact rigidity_perimeter_parseval tr ha hLCont hExp
  let gap := rigiditySquaredSpeedGap tr
  have hEnergy :
      -rigidityAngleMean (fun t =>
        ‖Complex.exp (L (rigidityRadialPoint 1 t))‖ * rigidityPhaseSlope b tr t) =
        (b.weber / 2 - p) * gap :=
    rigidity_boundary_energy b tr hExp hpMean b.pressure_formula
  have hWeighted := rigidity_weighted_parseval ha hL hLCont hSlopeCont hRadial
  rw [hEnergy] at hWeighted
  let W := (b.weber / 2 - p) * gap / 2
  have hG := rigidity_exterior_derivative_series tr
  have hLaurent := rigidity_gap_laurent_sum tr (rigidity_filled_area b)
    (rigidity_boundary_parseval hG tr.G_continuous)
  have hGapPos : 0 < gap := rigidity_gap_positive hnc hLaurent
  have hConvolution : HasSum (rigidityConvolutionGapTerm a) gap := by
    rw [← funext (rigidity_gap_term_eq_convolution tr hG ha hExp)]
    exact hLaurent
  have hMajorant : HasSum (rigidityGapMajorant a) (4 * p * W) :=
    rigidity_gap_majorant_sum ha1 hPerimeter hWeighted
  have hGapBound : gap ≤ 4 * p * W := calc
    gap = ∑' n, rigidityConvolutionGapTerm a n := hConvolution.tsum_eq.symm
    _ ≤ ∑' n, rigidityGapMajorant a n :=
      hConvolution.summable.tsum_le_tsum (rigidity_gap_term_le a ha1) hMajorant.summable
    _ = 4 * p * W := hMajorant.tsum_eq
  have hMul : 1 ≤ (b.weber / 2 - p) * (2 * p) := by
    refine le_of_mul_le_mul_right ?_ hGapPos
    calc
      1 * gap = gap := one_mul _
      _ ≤ 4 * p * W := hGapBound
      _ = ((b.weber / 2 - p) * (2 * p)) * gap := by
        dsimp [W]
        ring
  have hFrac : 1 / (2 * p) ≤ b.weber / 2 - p :=
    (div_le_iff₀ (by linarith)).2 hMul
  exact weber_gt_three_of_perimeter_bound p b.weber hp (by linarith)

end RigidityBubbles
