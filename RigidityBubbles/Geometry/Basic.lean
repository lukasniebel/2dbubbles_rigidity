module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Initial free-boundary model

The model for `eq:ofbvp` uses a periodic unit-speed `C¹` immersion with
Lipschitz tangent and an explicitly specified bounded Jordan interior.
Curvature and the one-sided exterior normal derivative are prescribed
almost everywhere in arc length. The manuscript does not specify the initial
trace mode. Section A1 of `DEVIATIONS.md` explains this choice and the scope
of the resulting solution concept.
No conformal map, smoothness upgrade, or rigidity is assumed here.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RigidityBubbles

/-- A bounded Jordan interior with an anticlockwise unit-speed `C¹,¹` boundary.
The right-hand normal to the oriented tangent points into the exterior. -/
structure JordanInterior where
  /-- Open bounded interior. -/
  interior : Set ℂ
  /-- Arc-length period. -/
  length : ℝ
  /-- Periodic boundary parametrisation. -/
  curve : ℝ → ℂ
  /-- Positive length. -/
  length_pos : 0 < length
  /-- Differentiability and continuity of the tangent. -/
  curve_C1 : ContDiff ℝ 1 curve
  /-- Lipschitz tangent, expressed using an ordinary real constant. -/
  tangent_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t,
    ‖deriv curve s - deriv curve t‖ ≤ C * |s - t|
  /-- The chosen parameter is arc length. -/
  unit_speed : ∀ t, ‖deriv curve t‖ = 1
  /-- Closure of the curve. -/
  periodic : ∀ t, curve (t + length) = curve t
  /-- No boundary self-intersections in one half-open period. -/
  simple : ∀ s ∈ Ico 0 length, ∀ t ∈ Ico 0 length, curve s = curve t → s = t
  /-- The interior is open. -/
  interior_open : IsOpen interior
  /-- The interior is connected. -/
  interior_connected : IsConnected interior
  /-- The interior is bounded. -/
  interior_bounded : ∃ R : ℝ, ∀ z ∈ interior, ‖z‖ ≤ R
  /-- Its topological boundary is exactly the curve. -/
  boundary_eq : frontier interior = range curve
  /-- The right normal points outwards, fixing the orientation. -/
  outward : ∀ t, ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
    curve t + (r : ℂ) * (-(Complex.I * deriv curve t)) ∉ closure interior

/-- Exterior of the closure of the interior. -/
def JordanInterior.exterior (D : JordanInterior) : Set ℂ := (closure D.interior)ᶜ

/-- The outward unit normal along the parametrisation. -/
def JordanInterior.normal (D : JordanInterior) (t : ℝ) : ℂ :=
  -(Complex.I * deriv D.curve t)

/-- Canonical two-dimensional Lebesgue measure on the complex plane. -/
noncomputable def planarArea (E : Set ℂ) : ENNReal :=
  (volume : Measure ℂ) E

/-- The normalised stationary free-boundary problem, in the trace convention
specified in the module documentation. Curvature is signed so the unit circle
has curvature one. The stream function is represented on all of `ℂ`, but its
values off the exterior carry no meaning. -/
structure BubbleSolution where
  /-- The bounded fluid-free region and its boundary. -/
  domain : JordanInterior
  /-- Exterior stream function. -/
  ψ : ℂ → ℝ
  /-- Weber number. -/
  weber : ℝ
  /-- Pressure constant, denoted λ in the paper. -/
  pressure : ℝ
  /-- Signed curvature along the curve. -/
  curvature : ℝ → ℝ
  /-- One-sided outward normal derivative along the curve. -/
  normalDerivative : ℝ → ℝ
  /-- Normalized area. -/
  area : planarArea domain.interior = ENNReal.ofReal Real.pi
  /-- The Weber number is nonnegative. -/
  weber_nonneg : 0 ≤ weber
  /-- Classical interior harmonicity permits taking the two second partials. -/
  ψ_C2 : ContDiffOn ℝ 2 ψ domain.exterior
  /-- Sum of the two real directional second derivatives is zero. -/
  harmonic : ∀ z ∈ domain.exterior,
    deriv (deriv (fun x : ℝ => ψ (z + (x : ℂ)))) 0 +
      deriv (deriv (fun y : ℝ => ψ (z + (y : ℂ) * Complex.I))) 0 = 0
  /-- Zero continuous boundary trace from the exterior. -/
  zero_trace : ∀ t ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ domain.exterior, ‖z - domain.curve t‖ < δ → |ψ z| < ε
  /-- Logarithmic growth uniformly at infinity. -/
  infinity : ∃ C R : ℝ, ∀ z ∈ domain.exterior, R ≤ ‖z‖ →
    |ψ z - Real.log ‖z‖| ≤ C
  /-- Curvature is the almost-everywhere derivative of the unit tangent. -/
  curvature_ae : ∀ᵐ t ∂(volume : Measure ℝ),
    HasDerivAt (deriv domain.curve) (-(curvature t : ℂ) * domain.normal t) t
  /-- The normal derivative is the one-sided difference quotient of the zero trace. -/
  normal_trace_ae : ∀ᵐ t ∂(volume : Measure ℝ), ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      |ψ (domain.curve t + (r : ℂ) * domain.normal t) / r - normalDerivative t| < ε
  /-- Jump law holds almost everywhere with respect to arc length. -/
  jump_ae : ∀ᵐ t ∂(volume : Measure ℝ),
    curvature t - weber / 2 * (normalDerivative t)^2 = pressure

end RigidityBubbles
