module

public import RigidityBubbles.Branches.Threshold
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Scalar pinching threshold bounds

The threshold solves the quadratic pinching equation, and the associated scalar
expression decreases below the reciprocal critical parameter. The absolute
pinching polynomial is bounded by its maximum, attained inside the interval.
The main declarations are `branchThreshold_pinch_equation`,
`branch_pinch_expression_strictAnti`, `branchD_abs_le_maximum`, and
`branchMaximum_attained_interior`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace RigidityBubbles

/-- The threshold solves the scalar pinching equation. -/
theorem branchThreshold_pinch_equation (m : ℕ) (hm : 2 ≤ m) :
    (branchThreshold m)⁻¹ + ((m : ℝ) + 1) ^ 2 * branchThreshold m = branchMaximum m := by
  let M := branchMaximum m
  let a : ℝ := (m : ℝ) + 1
  let s := Real.sqrt (M ^ 2 - 4 * a ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 2 * a < M := branchMaximum_strict m hm
  have hd : 0 ≤ M ^ 2 - 4 * a ^ 2 := by nlinarith
  have hs : s ^ 2 = M ^ 2 - 4 * a ^ 2 := Real.sq_sqrt hd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hden : M + s ≠ 0 := by linarith
  change (2 / (M + s))⁻¹ + a ^ 2 * (2 / (M + s)) = M
  field_simp [hden]
  nlinarith

/-- The scalar pinching expression is strictly decreasing below `1/(m+1)`. -/
theorem branch_pinch_expression_strictAnti (m : ℕ) :
    StrictAntiOn (fun b : ℝ => b⁻¹ + ((m : ℝ) + 1) ^ 2 * b) (Set.Ioo 0 (1 / ((m : ℝ) + 1))) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  let a : ℝ := (m : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb₁a : a * b₁ < 1 := by
    have := (lt_div_iff₀ ha).mp hb₁.2
    nlinarith
  have hb₂a : a * b₂ < 1 := by
    have := (lt_div_iff₀ ha).mp hb₂.2
    nlinarith
  have hprod : a ^ 2 * (b₁ * b₂) < 1 := by
    have hp := mul_lt_mul_of_pos hb₁a hb₂a (mul_pos ha hb₁.1) (by norm_num : (0 : ℝ) < 1)
    nlinarith
  have hdiff : 0 < (b₂ - b₁) * (1 - a ^ 2 * (b₁ * b₂)) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hprod)
  change b₂⁻¹ + a ^ 2 * b₂ < b₁⁻¹ + a ^ 2 * b₁
  have hpos : 0 < b₁ * b₂ := mul_pos hb₁.1 hb₂.1
  have hid : (b₁⁻¹ + a ^ 2 * b₁) - (b₂⁻¹ + a ^ 2 * b₂) =
      (b₂ - b₁) * (1 - a ^ 2 * (b₁ * b₂)) / (b₁ * b₂) := by
    field_simp [ne_of_gt hb₁.1, ne_of_gt hb₂.1]
    ring
  have hsub : 0 < (b₁⁻¹ + a ^ 2 * b₁) - (b₂⁻¹ + a ^ 2 * b₂) := by
    rw [hid]
    exact div_pos hdiff hpos
  exact sub_pos.mp hsub

/-- The prescribed maximum bounds the pinching polynomial throughout its defining interval. -/
theorem branchD_abs_le_maximum (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |branchD m x| ≤ branchMaximum m := by
  have hc : Continuous (fun x : ℝ => |branchD m x|) := by
    unfold branchD branchChebyshevU
    exact ((continuous_const.mul (Polynomial.continuous _)).add
      (continuous_const.mul (Polynomial.continuous _))).abs
  have hbounded : BddAbove ((fun x : ℝ => |branchD m x|) '' Set.Icc (-1) 1) :=
    isCompact_Icc.bddAbove_image hc.continuousOn
  apply le_csSup hbounded
  exact ⟨x, hx, rfl⟩

/-- The strict maximum is attained at an interior point of the interval. -/
theorem branchMaximum_attained_interior (m : ℕ) (hm : 2 ≤ m) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, |branchD m x| = branchMaximum m := by
  have hc : Continuous (fun x : ℝ => |branchD m x|) := by
    unfold branchD branchChebyshevU
    exact ((continuous_const.mul (Polynomial.continuous _)).add
      (continuous_const.mul (Polynomial.continuous _))).abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hc.continuousOn
  have hgreat : IsGreatest ((fun x : ℝ => |branchD m x|) '' Set.Icc (-1) 1)
      |branchD m x| := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hmax hz
  have heq : |branchD m x| = branchMaximum m := by
    unfold branchMaximum
    exact hgreat.csSup_eq.symm
  have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    simp [pow_add]
  have hminus : branchD m (-1) = (-1 : ℝ) ^ m * branchD m 1 := by
    unfold branchD branchChebyshevU
    rw [show (-1 : ℝ) = - (1 : ℝ) by ring,
      Polynomial.Chebyshev.U_eval_neg, Polynomial.Chebyshev.U_eval_neg]
    simp only [Int.cast_negOnePow_natCast]
    rw [← hpow]
    ring
  have habsminus : |branchD m (-1)| = 2 * ((m : ℝ) + 1) := by
    rw [hminus, abs_mul, abs_pow]
    simp [branchD_one m hm, abs_of_nonneg (show 0 ≤ 2 * ((m : ℝ) + 1) by positivity)]
  have habsplus : |branchD m 1| = 2 * ((m : ℝ) + 1) := by
    rw [branchD_one m hm, abs_of_nonneg (by positivity)]
  have hstrict := branchMaximum_strict m hm
  refine ⟨x, ⟨?_, ?_⟩, heq⟩
  · have hne : x ≠ -1 := by
      intro h
      rw [h, habsminus] at heq
      linarith
    exact lt_of_le_of_ne hx.1 (Ne.symm hne)
  · have hne : x ≠ 1 := by
      intro h
      rw [h, habsplus] at heq
      linarith
    exact lt_of_le_of_ne hx.2 hne


end RigidityBubbles

#print axioms RigidityBubbles.branchThreshold_pinch_equation
#print axioms RigidityBubbles.branch_pinch_expression_strictAnti
#print axioms RigidityBubbles.branchD_abs_le_maximum
#print axioms RigidityBubbles.branchMaximum_attained_interior
