module

public import RigidityBubbles.Geometry.Basic
public import RigidityBubbles.Geometry.Integrals
public import RigidityBubbles.Potential.Perimeter

/-! # The stationary free-boundary Euler problem

Section 1 of the manuscript starts from the free-boundary Euler equations
with surface tension,

`ρ((U·∇)U) + ∇P = 0`, `∇·U = 0` in the fluid, `−P = σκ` and `U·n = Vₙ` on the
interface,

for stationary bubbles (`Vₙ = 0`) with an irrotational outer flow. It
derives the hollow-vortex problem (1.1) `eq:hollowvortex` for the stream
function and then nondimensionalises it to (1.2) `eq:ofbvp`.

`StationaryBubbleFlow` records the stationary problem in the same boundary
conventions as `BubbleSolution` (A1 of `DEVIATIONS.md`): the bubble is a
Jordan interior with an anticlockwise unit-speed `C¹,¹` boundary, the
velocity is `C¹` in the fluid and continuous up to the interface, and the
Young–Laplace law holds almost everywhere in arc length. At infinity the
velocity is that of a point vortex of circulation `2πα` up to `o(1/|x|)`:
this is the manuscript's requirement that the velocity vanishes at infinity
with total circulation `2πα`.

`HollowVortexSolution` is the dimensional problem (1.1) for a stream
function: harmonic in the fluid, zero on the interface, `α log|x| + O(1)` at
infinity, with the jump law `−(ρ/2)(∂ₙψ)² + σκ = λ`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace RigidityBubbles

/-- The gradient of a real function on the plane, as a complex number. -/
def planarGradient (P : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ P z 1 : ℂ) + Complex.I * (fderiv ℝ P z Complex.I : ℂ)

/-- The scalar vorticity `∂₁U₂ − ∂₂U₁` of a planar vector field. -/
def planarCurl (U : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ U z 1).im - (fderiv ℝ U z Complex.I).re

/-- The skew gradient `∇⊥ψ = (−∂₂ψ, ∂₁ψ)` of a real function. -/
def skewGradient (ψ : ℂ → ℝ) (z : ℂ) : ℂ :=
  -(fderiv ℝ ψ z Complex.I : ℂ) + Complex.I * (fderiv ℝ ψ z 1 : ℂ)

/-- A stationary bubble: the stationary free-boundary Euler equations with
surface tension and irrotational outer flow, in the trace conventions of
`BubbleSolution`. Velocities are complex numbers `U₁ + i U₂`. -/
structure StationaryBubbleFlow where
  /-- The bubble `B_in` and its interface `S`. -/
  domain : JordanInterior
  /-- The radius `R` of the disc of equal area. -/
  radius : ℝ
  /-- The density `ρ` of the fluid. -/
  density : ℝ
  /-- The surface tension `σ`. -/
  tension : ℝ
  /-- The circulation parameter `α`; the total circulation is `2πα`. -/
  circulation : ℝ
  /-- The fluid velocity. -/
  U : ℂ → ℂ
  /-- The pressure, relative to the constant pressure of the bubble. -/
  P : ℂ → ℝ
  /-- Signed curvature of the interface in arc length. -/
  curvature : ℝ → ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The density is positive. -/
  density_pos : 0 < density
  /-- The surface tension is positive. -/
  tension_pos : 0 < tension
  /-- The bubble has area `πR²`. -/
  area : planarArea domain.interior = ENNReal.ofReal (Real.pi * radius ^ 2)
  /-- The velocity is continuously differentiable in the fluid. -/
  U_C1 : ContDiffOn ℝ 1 U domain.exterior
  /-- The pressure is continuously differentiable in the fluid. -/
  P_C1 : ContDiffOn ℝ 1 P domain.exterior
  /-- The velocity is continuous up to the interface. -/
  U_continuous : ContinuousOn U (closure domain.exterior)
  /-- Stationary momentum balance `ρ (U·∇)U + ∇P = 0`. -/
  momentum : ∀ z ∈ domain.exterior,
    (density : ℂ) * fderiv ℝ U z (U z) + planarGradient P z = 0
  /-- Incompressibility `∇·U = 0`. -/
  incompressible : ∀ z ∈ domain.exterior, planarDivergence U z = 0
  /-- The outer flow is irrotational. -/
  irrotational : ∀ z ∈ domain.exterior, planarCurl U z = 0
  /-- Kinematic condition `U·n = Vₙ = 0` for a stationary interface. -/
  kinematic : ∀ s, planarDot (U (domain.curve s)) (domain.normal s) = 0
  /-- Young–Laplace law `−P = σκ` on the interface, as a limit from the fluid. -/
  young_laplace : ∀ᵐ s ∂(volume : Measure ℝ),
    Tendsto P (𝓝[domain.exterior] (domain.curve s)) (𝓝 (-(tension * curvature s)))
  /-- Curvature is the almost-everywhere derivative of the unit tangent. -/
  curvature_ae : ∀ᵐ s ∂(volume : Measure ℝ),
    HasDerivAt (deriv domain.curve) (-(curvature s : ℂ) * domain.normal s) s
  /-- At infinity the velocity is that of a point vortex of circulation `2πα`
  up to `o(1/|x|)`. -/
  far_field : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ domain.exterior, R ≤ ‖z‖ →
    ‖U z - ((circulation / ‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z)‖ ≤ ε / ‖z‖

/-- The dimensional hollow-vortex problem (1.1) `eq:hollowvortex`, in the trace
conventions of `BubbleSolution`. -/
structure HollowVortexSolution where
  /-- The bubble and its interface. -/
  domain : JordanInterior
  /-- The radius `R` of the disc of equal area. -/
  radius : ℝ
  /-- The density `ρ`. -/
  density : ℝ
  /-- The surface tension `σ`. -/
  tension : ℝ
  /-- The circulation parameter `α`. -/
  circulation : ℝ
  /-- The stream function. -/
  ψ : ℂ → ℝ
  /-- The constant `λ` in the jump equation. -/
  pressure : ℝ
  /-- Signed curvature along the curve. -/
  curvature : ℝ → ℝ
  /-- One-sided outward normal derivative along the curve. -/
  normalDerivative : ℝ → ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The density is positive. -/
  density_pos : 0 < density
  /-- The surface tension is nonnegative. -/
  tension_nonneg : 0 ≤ tension
  /-- The bubble has area `πR²`. -/
  area : planarArea domain.interior = ENNReal.ofReal (Real.pi * radius ^ 2)
  /-- The stream function is twice continuously differentiable in the fluid. -/
  ψ_C2 : ContDiffOn ℝ 2 ψ domain.exterior
  /-- The stream function is harmonic in the fluid. -/
  harmonic : ∀ z ∈ domain.exterior,
    deriv (deriv (fun x : ℝ => ψ (z + (x : ℂ)))) 0 +
      deriv (deriv (fun y : ℝ => ψ (z + (y : ℂ) * Complex.I))) 0 = 0
  /-- Zero continuous boundary trace from the fluid. -/
  zero_trace : ∀ t ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ domain.exterior, ‖z - domain.curve t‖ < δ → |ψ z| < ε
  /-- `ψ = α log|x| + O(1)` at infinity. -/
  infinity : ∃ C R : ℝ, ∀ z ∈ domain.exterior, R ≤ ‖z‖ →
    |ψ z - circulation * Real.log ‖z‖| ≤ C
  /-- Curvature is the almost-everywhere derivative of the unit tangent. -/
  curvature_ae : ∀ᵐ t ∂(volume : Measure ℝ),
    HasDerivAt (deriv domain.curve) (-(curvature t : ℂ) * domain.normal t) t
  /-- The normal derivative is the one-sided difference quotient of the zero trace. -/
  normal_trace_ae : ∀ᵐ t ∂(volume : Measure ℝ), ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      |ψ (domain.curve t + (r : ℂ) * domain.normal t) / r - normalDerivative t| < ε
  /-- The jump equation `−(ρ/2)(∂ₙψ)² + σκ = λ`. -/
  jump_ae : ∀ᵐ t ∂(volume : Measure ℝ),
    -(density / 2) * (normalDerivative t) ^ 2 + tension * curvature t = pressure

end RigidityBubbles
