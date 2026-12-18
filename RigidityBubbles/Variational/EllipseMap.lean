module

public import RigidityBubbles.Variational.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Complex.Determinant

/-! Real-linear coordinate scaling for the area-preserving ellipse family. -/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- Scale the real and imaginary coordinates by reciprocal exponential factors. -/
def ellipseLinearEquiv (t : ℝ) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := ⟨Real.exp t * z.re, Real.exp (-t) * z.im⟩
  invFun z := ⟨Real.exp (-t) * z.re, Real.exp t * z.im⟩
  left_inv z := by
    apply Complex.ext <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv z := by
    apply Complex.ext <;> simp [← mul_assoc, ← Real.exp_add]
  map_add' z w := by
    apply Complex.ext <;> simp [mul_add]
  map_smul' r z := by
    apply Complex.ext <;> simp [mul_left_comm]

/-- The scaling map is diagonal in the real basis `1, I`. -/
theorem ellipseLinearEquiv_toMatrix (t : ℝ) :
    (ellipseLinearEquiv t).toLinearMap.toMatrix Complex.basisOneI Complex.basisOneI =
      !![Real.exp t, 0; 0, Real.exp (-t)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, ellipseLinearEquiv, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]

/-- Reciprocal coordinate scalings preserve oriented area. -/
theorem ellipseLinearEquiv_det (t : ℝ) :
    LinearMap.det (ellipseLinearEquiv t).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, ellipseLinearEquiv_toMatrix,
    Matrix.det_fin_two_of]
  simp [← Real.exp_add]

end RigidityBubbles
