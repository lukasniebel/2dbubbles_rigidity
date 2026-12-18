module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# The two principal rigidity statements

This independent, Mathlib-only statement realises Theorems 1.1 and 1.2
(`thm:globalWe3` and `thm:exact-threshold`) of the manuscript.

The boundary is parametrised anticlockwise by arc length with Lipschitz
tangent. The exterior harmonic stream function has continuous zero trace;
curvature, the jump law and the one-sided exterior normal difference
quotient hold almost everywhere with respect to arc length. These conventions
give precise meaning to the paper's `C¹,¹` solution class. Boundary values
assigned to the ambient stream function outside its exterior domain are unused.

The variational statement uses De Giorgi perimeter and extended logarithmic
energy, with an infinite diagonal in the logarithmic kernel. The shift in
the kernel is removed in the energy. The Weber parameter is nonnegative.
Finiteness and agreement with classical perimeter and logarithmic capacity
are separate library obligations, not hypotheses of either main statement.

Main declaration: `rigidity_bubbles_main`. Its single `sorry` is the deliberate
unproved challenge; the solution must be supplied independently by the library.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RigidityBubblesChallenge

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

open MeasureTheory

/-- A finite scale bounding all pairwise distances on a bounded set. -/
noncomputable def energyScale (E : Set ℂ) : ℝ :=
  max 1 (sSup {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, r = dist x y})

/-- Nonnegative shifted logarithmic kernel, including the singular diagonal. -/
noncomputable def shiftedLogKernel (E : Set ℂ) (x y : ℂ) : ENNReal :=
  if x = y then ⊤ else ENNReal.ofReal (Real.log (energyScale E / dist x y))

/-- Probability measures assigning full mass to the set. -/
def supportedProbabilities (E : Set ℂ) : Set (ProbabilityMeasure ℂ) :=
  {μ | (μ : Measure ℂ) E = 1}

/-- Energy of a probability measure, with a finite shift and extended values. -/
noncomputable def measureLogEnergy (E : Set ℂ) (μ : ProbabilityMeasure ℂ) : EReal :=
  ((∫⁻ x, ∫⁻ y, shiftedLogKernel E x y ∂(μ : Measure ℂ) ∂(μ : Measure ℂ) : ENNReal) : EReal) -
    (Real.log (energyScale E) : EReal)

/-- Infimum of logarithmic energy; the empty family has infimum `⊤`. -/
noncomputable def logEnergy (E : Set ℂ) : EReal :=
  sInf (measureLogEnergy E '' supportedProbabilities E)

/-- Logarithmic capacity, including zero capacity when energy is infinite. -/
noncomputable def logCapacity (E : Set ℂ) : ENNReal :=
  EReal.exp (-logEnergy E)

open MeasureTheory

/-- The real divergence of a vector field on the plane represented by `ℂ`. -/
noncomputable def planarDivergence (V : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ V z 1).re + (fderiv ℝ V z Complex.I).im

/-- Compactly supported continuously differentiable fields of norm at most one. -/
def PerimeterTestField (V : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 V ∧ HasCompactSupport V ∧ ∀ z, ‖V z‖ ≤ 1

/-- De Giorgi perimeter, the total variation of the indicator of `E`.

The supremum is taken in `ENNReal`, so it also represents infinite perimeter.
Equality with the length of the boundary needs separate hypotheses and proof.
-/
noncomputable def deGiorgiPerimeter (E : Set ℂ) : ENNReal :=
  ⨆ (V : ℂ → ℂ) (_ : PerimeterTestField V),
    ENNReal.ofReal (∫ z in E, planarDivergence V z)

/-- Extended variational functional from the paper for nonnegative Weber number.

At zero Weber number the energy term is omitted explicitly, including when
energy is infinite. The intended application is to compact sets; finiteness
and agreement with a real-valued functional require separate proofs.
-/
noncomputable def bubbleFunctional (We : ℝ) (E : Set ℂ) : EReal :=
  if We = 0 then (deGiorgiPerimeter E : EReal)
  else (deGiorgiPerimeter E : EReal) + ((We * Real.pi : ℝ) : EReal) * logEnergy E

/-- A circle is a positive-radius metric sphere in the complex plane. -/
def IsCircle (S : Set ℂ) : Prop :=
  ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ S = Metric.sphere c r

/-- Theorem 1.1: every noncircular solution has Weber number greater than 3. -/
def GlobalRigidity : Prop :=
  ∀ b : BubbleSolution, ¬ IsCircle (Set.range b.domain.curve) → 3 < b.weber

open MeasureTheory

/-- The paper's compact convex sets of planar area π. -/
def ConvexAdmissible (E : Set ℂ) : Prop :=
  IsCompact E ∧ Convex ℝ E ∧ volume E = ENNReal.ofReal Real.pi

/-- The closed unit disk in the real plane represented by `ℂ`. -/
def unitClosedDisk : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The unit disk minimizes the functional, uniquely up to translation. -/
def UniqueDiskMinimiser (We : ℝ) : Prop :=
  (∀ E : Set ℂ, ConvexAdmissible E →
    bubbleFunctional We unitClosedDisk ≤ bubbleFunctional We E) ∧
  (∀ E : Set ℂ, ConvexAdmissible E →
    bubbleFunctional We E = bubbleFunctional We unitClosedDisk →
    ∃ c : ℂ, E = Metric.closedBall c 1)

/-- Exact variational threshold, with the paper's nonnegative Weber convention. -/
def ExactVariationalThreshold : Prop :=
  ∀ We : ℝ, 0 ≤ We → (UniqueDiskMinimiser We ↔ We ≤ 3)

/-- The paper’s global rigidity and exact variational threshold. -/
theorem rigidity_bubbles_main : GlobalRigidity ∧ ExactVariationalThreshold := by
  sorry

end RigidityBubblesChallenge
