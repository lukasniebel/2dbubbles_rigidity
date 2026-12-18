module

public import RigidityBubbles.Analytic.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Algebraic reduction for the Hardy–Bergman estimate -/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- The quotient of `q = 1 - g²` is the product occurring in the
Hardy–Bergman argument, away from the removable point. -/
theorem quadraticQuotient_eq_product_of_square
    (q g v : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hsq : g z ^ 2 = 1 - q z) (hv : g z = 1 + z ^ 2 * v z) :
    quadraticQuotient q z = -(g z + 1) * v z := by
  rw [quadraticQuotient, ite_eq_right hz]
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  apply (div_eq_iff hz2).2
  linear_combination hsq - (g z + 1) * hv

end RigidityBubbles
