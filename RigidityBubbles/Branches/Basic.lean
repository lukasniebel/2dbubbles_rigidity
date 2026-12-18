module

public import RigidityBubbles.Geometry.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-! # Crowdy–Wegmann formulas and elementary properties

The formulas follow `eq:CW-map`, `eq:CW-area-factor`,
`eq:CW-normalised-Weber-number` and `eq:CW-pinching-data`. The function below
evaluates Mathlib's Chebyshev polynomial of the second kind over `ℝ`. Algebraic formulas are
stated as total Lean functions, including outside the parameter range where
the paper uses them. The theorem `crowdy_wegmann_univalent` in
`Branches.Univalence` proves univalence below the threshold and a collision
on the unit circle at the threshold.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- The unscaled Crowdy–Wegmann rational map. -/
def crowdyWegmannMap (m : ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  z + (4 * (m : ℂ) * (b : ℂ) * z) /
    (((m : ℂ) - 1) * (z^m + ((m : ℂ) - 1) * (b : ℂ)))

/-- The enclosed area divided by π, in the admissible regime. -/
def branchArea (m : ℕ) (b : ℝ) : ℝ :=
  1 - (16 * (m : ℝ)^2 * b^2 / ((m : ℝ) - 1)) *
    ((1 + ((m : ℝ) - 1) * b^2) / (1 - ((m : ℝ) - 1)^2 * b^2)^2)

/-- The Weber number after normalising the enclosed area to π. -/
def branchWeber (m : ℕ) (b : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((1 - ((m : ℝ) + 1)^2 * b^2) /
    (1 + ((m : ℝ) - 1) * ((m : ℝ) + 1) * b^2)) /
      Real.sqrt (branchArea m b)

/-- The map rescaled by the positive square root of the area factor. -/
def normalisedBranchMap (m : ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (branchArea m b))⁻¹ : ℝ) • crowdyWegmannMap m b z

/-- Evaluation of Mathlib’s Chebyshev polynomial of the second kind. -/
def branchChebyshevU (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x

/-- The polynomial used to locate the first boundary collision. -/
def branchD (m : ℕ) (x : ℝ) : ℝ :=
  -((m : ℝ) - 1) * branchChebyshevU m x +
    (((m : ℝ) + 1)^2 / ((m : ℝ) - 1)) * branchChebyshevU (m - 2) x

/-- Maximum of the absolute value of the pinching polynomial on `[-1,1]`. -/
def branchMaximum (m : ℕ) : ℝ :=
  sSup ((fun x : ℝ => |branchD m x|) '' Set.Icc (-1) 1)

/-- The first collision parameter, for `m ≥ 2`. -/
def branchThreshold (m : ℕ) : ℝ :=
  2 / (branchMaximum m + Real.sqrt (branchMaximum m ^ 2 - 4 * ((m : ℝ) + 1)^2))

/-- Under the usual smallness bound, the rational denominator has no zeros
on or outside the unit circle. -/
theorem crowdyWegmann_denominator_ne_zero (m : ℕ) (b : ℝ) (hm : 2 ≤ m)
    (hb : 0 ≤ b) (hsmall : ((m : ℝ) - 1) * b < 1) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    z ^ m + ((m : ℂ) - 1) * (b : ℂ) ≠ 0 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnonneg : 0 ≤ ((m : ℝ) - 1) * b := mul_nonneg (by linarith) hb
  have hnorm : ‖((m : ℂ) - 1) * (b : ℂ)‖ = ((m : ℝ) - 1) * b := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  intro hzero
  have heq : z ^ m = -(((m : ℂ) - 1) * (b : ℂ)) := eq_neg_of_add_eq_zero_left hzero
  have hpow : 1 ≤ ‖z ^ m‖ := by
    rw [Complex.norm_pow]
    exact one_le_pow₀ hz
  rw [heq, norm_neg, hnorm] at hpow
  linarith

/-- The Crowdy–Wegmann map has no poles on the exterior under the smallness bound. -/
theorem crowdyWegmann_differentiableOn_of_small (m : ℕ) (b : ℝ) (hm : 2 ≤ m)
    (hb : 0 ≤ b) (hsmall : ((m : ℝ) - 1) * b < 1) :
    DifferentiableOn ℂ (crowdyWegmannMap m b) {z | 1 < ‖z‖} := by
  have hmne : (m : ℂ) - 1 ≠ 0 := by
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hm'))
  unfold crowdyWegmannMap
  apply DifferentiableOn.add differentiableOn_id
  apply DifferentiableOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    exact mul_ne_zero hmne (crowdyWegmann_denominator_ne_zero m b hm hb hsmall z (le_of_lt hz))

/-- At zero parameter, the Crowdy–Wegmann map is the identity. -/
theorem crowdyWegmannMap_zero (m : ℕ) : crowdyWegmannMap m 0 = id := by
  funext z
  simp [crowdyWegmannMap]

/-- The zero-parameter map is analytic and injective on the exterior and circle. -/
theorem crowdyWegmann_univalent_zero (m : ℕ) :
    DifferentiableOn ℂ (crowdyWegmannMap m 0) {z | 1 < ‖z‖} ∧
    Set.InjOn (crowdyWegmannMap m 0) {z | 1 < ‖z‖} ∧
    Set.InjOn (crowdyWegmannMap m 0) {z | ‖z‖ = 1} := by
  rw [crowdyWegmannMap_zero]
  exact ⟨differentiable_id.differentiableOn, Set.injOn_id _, Set.injOn_id _⟩

end RigidityBubbles
