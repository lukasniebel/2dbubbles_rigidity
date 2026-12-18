module

public import RigidityBubbles.Geometry.UnitCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! # Logarithmic potential of the unit disk

The stream function for the circular solution is `log ‖z‖`. These candidate
lemmas give its harmonicity in Mathlib's Laplacian convention, `C²` regularity
outside the disk, continuous zero boundary trace and exact far-field formula.
The module also relates Mathlib's Laplacian to the two directional second
derivatives in `BubbleSolution` and treats the one-sided normal quotient.
The candidate proofs require compilation against the pinned project.
-/

@[expose] public section

noncomputable section

open Set Metric Filter InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- Stream function of the circular bubble, defined on the full plane. -/
def unitCirclePotential (z : ℂ) : ℝ := Real.log ‖z‖

/-- The logarithmic potential is harmonic in a neighbourhood of each nonzero point. -/
theorem unitCirclePotential_harmonicAt {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt unitCirclePotential z := by
  change HarmonicAt (fun w : ℂ => Real.log ‖w‖) z
  simpa only [id_eq] using
    (AnalyticAt.harmonicAt_log_norm (f := id) analyticAt_id hz)

/-- Every point in the exterior of the closed unit disk is nonzero. -/
theorem unitCircleDomain_exterior_ne_zero {z : ℂ} (hz : z ∈ unitCircleDomain.exterior) :
    z ≠ 0 := by
  change z ∉ closure (Metric.ball (0 : ℂ) 1) at hz
  intro h
  subst z
  apply hz
  apply subset_closure
  simp

/-- The logarithmic potential is `C²` on the exterior. -/
theorem unitCirclePotential_C2 :
    ContDiffOn ℝ 2 unitCirclePotential unitCircleDomain.exterior := by
  intro z hz
  exact (unitCirclePotential_harmonicAt (unitCircleDomain_exterior_ne_zero hz)).1.contDiffWithinAt

/-- The potential vanishes at every point of the parametrised unit circle. -/
theorem unitCirclePotential_boundary (t : ℝ) :
    unitCirclePotential (unitCircleCurve t) = 0 := by
  simp [unitCirclePotential, unitCircleCurve]

/-- The potential has the required continuous zero trace on the circle. -/
theorem unitCirclePotential_zero_trace : ∀ t ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ unitCircleDomain.exterior, ‖z - unitCircleCurve t‖ < δ →
      |unitCirclePotential z| < ε := by
  intro t ε hε
  have hc : ContinuousAt unitCirclePotential (unitCircleCurve t) :=
    (unitCirclePotential_harmonicAt (by
      have hnorm : ‖unitCircleCurve t‖ = 1 := by simp [unitCircleCurve]
      intro hzero
      simp [hzero] at hnorm)).1.continuousAt
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z _ hz
  have := hbound (by simpa [dist_eq_norm] using hz)
  simpa [Real.dist_eq, unitCirclePotential_boundary] using this

/-- The second derivative along an affine line is the Hessian in that direction. -/
theorem affine_line_second_deriv (f : ℂ → ℝ) (z v : ℂ)
    (hf : ContDiffAt ℝ 2 f z) :
    deriv (deriv (fun t : ℝ => f (z + (t : ℂ) * v))) 0 =
      iteratedFDeriv ℝ 2 f z (fun _ => v) := by
  let γ : ℝ → ℂ := fun t => z + (t : ℂ) * v
  have hγ : ContDiffAt ℝ 2 γ 0 := by
    have hcast : ContDiffAt ℝ 2 (fun t : ℝ => (t : ℂ)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt
    simpa [γ] using contDiffAt_const.add (hcast.mul contDiffAt_const)
  have hd : ∀ t : ℝ, deriv γ t = v := by
    intro t
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z
    simpa [γ] using h.deriv
  have hd' : deriv γ = fun _ => v := funext hd
  have hchain := iteratedDeriv_vcomp_two (g := f) (f := γ) (x := (0 : ℝ)) (by simpa [γ] using hf) hγ
  simpa [γ, Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one, hd'] using hchain

/-- Harmonicity implies the directional-coordinate Laplace equation used in the model. -/
theorem harmonicAt_coordinate_sum (f : ℂ → ℝ) (z : ℂ) (hf : HarmonicAt f z) :
    deriv (deriv (fun x : ℝ => f (z + (x : ℂ)))) 0 +
      deriv (deriv (fun y : ℝ => f (z + (y : ℂ) * Complex.I))) 0 = 0 := by
  have h₁ : deriv (deriv (fun x : ℝ => f (z + (x : ℂ)))) 0 =
      iteratedFDeriv ℝ 2 f z (fun _ => (1 : ℂ)) := by
    simpa using affine_line_second_deriv f z 1 hf.1
  have h₂ := affine_line_second_deriv f z Complex.I hf.1
  have hlap := hf.2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at hlap
  have hv₁ : ![(1 : ℂ), 1] = (fun _ : Fin 2 => (1 : ℂ)) := by
    ext i; fin_cases i <;> rfl
  have hv₂ : ![Complex.I, Complex.I] = (fun _ : Fin 2 => Complex.I) := by
    ext i; fin_cases i <;> rfl
  rw [hv₁, hv₂] at hlap
  change iteratedFDeriv ℝ 2 f z (fun _ => (1 : ℂ)) +
    iteratedFDeriv ℝ 2 f z (fun _ => Complex.I) = 0 at hlap
  rw [← h₁, ← h₂] at hlap
  exact hlap

/-- The far-field remainder vanishes identically. -/
theorem unitCirclePotential_infinity : ∃ C R : ℝ,
    ∀ z ∈ unitCircleDomain.exterior, R ≤ ‖z‖ →
      |unitCirclePotential z - Real.log ‖z‖| ≤ C := by
  refine ⟨0, 0, ?_⟩
  intro z _ _
  simp [unitCirclePotential]

/-- The one-sided logarithmic quotient tends to one at the origin. -/
theorem log_one_add_div_tendsto :
    Tendsto (fun r : ℝ => Real.log (1 + r) / r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : HasDerivAt (fun r : ℝ => Real.log (1 + r)) 1 0 := by
    have hx : HasDerivAt (fun r : ℝ => 1 + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hlog : HasDerivAt Real.log 1 (1 + 0) := by
      simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [Function.comp_def, one_mul] using hlog.comp (0 : ℝ) hx
  have hs := h.tendsto_slope_zero_right
  simpa [Real.log_one, div_eq_mul_inv, smul_eq_mul, mul_comm] using hs

/-- The outward normal quotient of the potential is one at every boundary point. -/
theorem unitCirclePotential_normal_trace (t ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      |unitCirclePotential (unitCircleDomain.curve t +
        (r : ℂ) * unitCircleDomain.normal t) / r - 1| < ε := by
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp log_one_add_div_tendsto ε hε
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrδ
  have hquot := hb (show r ∈ Set.Ioi (0 : ℝ) from hr)
    (by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
  have heq : unitCircleCurve t + (r : ℂ) * unitCircleCurve t =
      ((1 + r : ℝ) : ℂ) * unitCircleCurve t := by push_cast; ring
  have hp : 0 < 1 + r := by linarith
  have hnorm : ‖unitCircleCurve t + (r : ℂ) * unitCircleCurve t‖ = 1 + r := by
    rw [heq, norm_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    simp [unitCircleCurve]
  change |unitCirclePotential (unitCircleCurve t +
    (r : ℂ) * unitCircleDomain.normal t) / r - 1| < ε
  rw [unitCircleDomain_normal]
  simpa only [unitCirclePotential, hnorm, Real.dist_eq] using hquot

end RigidityBubbles
