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

/-- Theorem 1.1 (`thm:globalWe3`): every noncircular solution of the modelled
free-boundary problem has Weber number greater than three. The steps are those of
Section 3 of the paper. -/
theorem global_rigidity_holds : GlobalRigidity := by
  intro b hnc
  -- The exterior conformal map and its boundary values.
  obtain ⟨F⟩ := exteriorMap_exists _ b.domain.filled_rectifiable_closure
  obtain ⟨tr⟩ := rigidity_exterior_trace_exists b.domain F
  obtain ⟨coord⟩ := rigidity_arc_coordinate_exists tr
  -- `ψ ∘ Φ = log |ζ|`, hence `∂ₙψ = |Φ'|⁻¹` on the boundary.
  have hNormal := rigidity_pullback_normal_derivative b coord (rigidity_pullback_potential b tr)
  -- The logarithm of `Φ'` and the boundary energy (3.6).
  obtain ⟨ℓ⟩ := rigidity_logarithm_data b coord hNormal
  have hEnergy := rigidity_boundary_energy b coord ℓ hNormal
  -- The square root `F` with (3.7) and (3.8).
  obtain ⟨a, ha, haG, -, ha1⟩ := rigidity_square_root_series ℓ
  let p := b.domain.length / (2 * Real.pi)
  have hPerimeter : HasSum (fun n => ‖a n‖ ^ 2) p := by
    rw [show p = _ from (rigidity_arc_speed_mean coord).symm]
    exact rigidity_perimeter_parseval ℓ ha
  have hWeighted := rigidity_weighted_parseval ℓ ha
  rw [hEnergy] at hWeighted
  -- The formula (3.9) for `D_Φ` and its sign.
  let D := rigiditySquaredSpeedGap tr
  have hArea := rigidity_filled_area b
  have hLaurent := rigidity_gap_laurent_sum tr hArea
    (rigidity_boundary_parseval (rigidity_exterior_derivative_series tr) tr.G_continuous)
  have hD : 0 < D := rigidity_gap_positive hnc hArea hLaurent
  -- The estimate (3.10) of `D_Φ`.
  let W := ∑' n : ℕ, (n : ℝ) * ‖a n‖ ^ 2
  have hW : HasSum (fun n : ℕ => (n : ℝ) * ‖a n‖ ^ 2) W :=
    ((summable_mul_left_iff two_ne_zero).1 hWeighted.summable).hasSum
  have hGap : D ≤ 4 * p * W :=
    hasSum_le (rigidity_gap_term_le a ha1)
      (hLaurent.congr_fun fun n => (rigidity_gap_term_eq_convolution haG n).symm)
      (rigidity_gap_majorant_sum ha1 hPerimeter hW)
  -- Division by `D_Φ` gives (3.11), and strict isoperimetry concludes.
  have hp : 1 < p := (one_lt_div Real.two_pi_pos).2 (b.two_pi_lt_length hnc)
  have hWe : b.weber / 2 = p + 2 * W / D := by
    have h : 2 * W = (b.weber / 2 - p) * D := (hW.mul_left 2).unique hWeighted
    rw [h, mul_div_cancel_right₀ _ hD.ne']
    ring
  have hLower : 1 / (2 * p) ≤ 2 * W / D := by
    rw [div_le_div_iff₀ (by linarith) hD]
    linarith
  exact weber_gt_three_of_perimeter_bound p b.weber hp (by linarith)

end RigidityBubbles
