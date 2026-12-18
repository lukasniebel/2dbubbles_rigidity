module

public import RigidityBubbles.Geometry.Integrals
public import RigidityBubbles.Geometry.UnitCirclePotential
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Exterior harmonic data for the Pohozaev identity

The frozen solution defines harmonicity using coordinate derivatives. This
module translates that condition to Mathlib's local harmonicity and identifies
an analytic complex partial derivative for the logarithmic remainder near
infinity. The decay estimate in `Geometry.PohozaevAnalytic` and the boundary
gradient trace in `Geometry.PohozaevBoundary` enter the contour argument
for `pohozaev_identity`.
-/

@[expose] public section

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- The exterior of the closed interior is open. -/
theorem JordanInterior.exterior_isOpen (D : JordanInterior) : IsOpen D.exterior := by
  exact isClosed_closure.isOpen_compl

/-- The model's two coordinate second derivatives imply Mathlib harmonicity
at every exterior point. -/
theorem BubbleSolution.harmonicAt_exterior (b : BubbleSolution) {z : ℂ}
    (hz : z ∈ b.domain.exterior) : HarmonicAt b.ψ z := by
  have hopen := b.domain.exterior_isOpen
  refine ⟨b.ψ_C2.contDiffAt (hopen.mem_nhds hz), ?_⟩
  filter_upwards [hopen.mem_nhds hz] with w hw
  have hc : ContDiffAt ℝ 2 b.ψ w := b.ψ_C2.contDiffAt (hopen.mem_nhds hw)
  have h₁ : deriv (deriv (fun x : ℝ => b.ψ (w + (x : ℂ)))) 0 =
      iteratedFDeriv ℝ 2 b.ψ w (fun _ => (1 : ℂ)) := by
    simpa using affine_line_second_deriv b.ψ w 1 hc
  have h₂ := affine_line_second_deriv b.ψ w Complex.I hc
  have hv₁ : ![(1 : ℂ), 1] = (fun _ : Fin 2 => (1 : ℂ)) := by
    ext i; fin_cases i <;> rfl
  have hv₂ : ![Complex.I, Complex.I] = (fun _ : Fin 2 => Complex.I) := by
    ext i; fin_cases i <;> rfl
  have heq := b.harmonic w hw
  rw [h₁, h₂] at heq
  change _root_.Laplacian.laplacian b.ψ w = 0
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simpa only [hv₁, hv₂] using heq

/-- Outside a sufficiently large disk every point lies in the exterior. -/
theorem JordanInterior.exists_exterior_norm_bound (D : JordanInterior) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → z ∈ D.exterior := by
  obtain ⟨R, hR⟩ := D.interior_bounded
  let S : ℝ := max R 1
  have hS : 0 < S := lt_of_lt_of_le (by norm_num) (le_max_right R 1)
  have hsub : D.interior ⊆ Metric.closedBall (0 : ℂ) S := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR z hz).trans (le_max_left R 1)
  have hcl : closure D.interior ⊆ Metric.closedBall (0 : ℂ) S :=
    closure_minimal hsub Metric.isClosed_closedBall
  refine ⟨S, hS, ?_⟩
  intro z hz
  change z ∉ closure D.interior
  intro hzin
  have hnorm := hcl hzin
  rw [Metric.mem_closedBall, dist_zero_right] at hnorm
  exact (not_le_of_gt hz) hnorm

/-- The logarithmic remainder is harmonic at every nonzero exterior point. -/
theorem BubbleSolution.log_remainder_harmonicAt (b : BubbleSolution) {z : ℂ}
    (hz : z ∈ b.domain.exterior) (hz0 : z ≠ 0) :
    HarmonicAt (fun w => b.ψ w - Real.log ‖w‖) z := by
  have h := (b.harmonicAt_exterior hz).sub (unitCirclePotential_harmonicAt hz0)
  simpa only [Pi.sub_def, unitCirclePotential] using h

/-- The complex partial derivative of the logarithmic remainder is analytic
at every nonzero exterior point. -/
theorem BubbleSolution.log_remainder_complex_partial_analytic (b : BubbleSolution)
    {z : ℂ} (hz : z ∈ b.domain.exterior) (hz0 : z ≠ 0) :
    AnalyticAt ℂ (fun w =>
      (fderiv ℝ (fun u => b.ψ u - Real.log ‖u‖) w 1 : ℂ) -
        Complex.I * (fderiv ℝ (fun u => b.ψ u - Real.log ‖u‖) w Complex.I : ℂ)) z := by
  exact HarmonicAt.analyticAt_complex_partial (b.log_remainder_harmonicAt hz hz0)

/-- The logarithmic remainder is bounded uniformly outside a large disk. -/
theorem BubbleSolution.log_remainder_bounded_at_infinity (b : BubbleSolution) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      |b.ψ z - Real.log ‖z‖| ≤ C := by
  obtain ⟨C, R, hbound⟩ := b.infinity
  obtain ⟨S, hS, hext⟩ := b.domain.exists_exterior_norm_bound
  refine ⟨max C 0, max R S, le_max_right C 0,
    lt_of_lt_of_le hS (le_max_right R S), ?_⟩
  intro z hz
  have hzS : S < ‖z‖ := lt_of_le_of_lt (le_max_right R S) hz
  have hzR : R ≤ ‖z‖ := le_of_lt (lt_of_le_of_lt (le_max_left R S) hz)
  exact (hbound z (hext z hzS) hzR).trans (le_max_left C 0)

#print axioms BubbleSolution.log_remainder_complex_partial_analytic
#print axioms BubbleSolution.log_remainder_bounded_at_infinity

end RigidityBubbles
