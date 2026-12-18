module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Green signed-area source port: ForMathlib/Analysis/InnerProductSpace/Linear

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/ForMathlib/Analysis/InnerProductSpace/Linear.lean (Git blob ce677913c0a59ac6f8f0551979752c42c5e4ad0a). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

/-!
# Linearity of a real inner product in its left argument

`Mathlib.Analysis.InnerProductSpace.Basic` provides the continuous linear map
`innerSL ℝ v = fun x ↦ ⟪v, x⟫`; the bundled form of the symmetric slot is what the
half-space convexity lemmas `convex_halfSpace_le` and `convex_halfSpace_ge` consume.
-/

/-- `x ↦ ⟪x, v⟫` is a linear map of a real inner product space. -/
theorem isLinearMap_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : IsLinearMap ℝ fun x : E ↦ inner ℝ x v :=
  ⟨fun a b ↦ inner_add_left a b v, fun c a ↦ real_inner_smul_left a v c⟩
