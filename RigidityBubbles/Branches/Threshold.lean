module

public import RigidityBubbles.Branches.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Compact

/-! # Crowdy–Wegmann threshold algebra

For Lemma 4.1, `branchMaximum_strict` and `branchThreshold_bounds`
give the strict bounds on the maximum and the threshold. The proof of
`crowdy_wegmann_univalent` combines them with the boundary collision
criterion and continuation of exterior injectivity.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace RigidityBubbles

/-- At the right endpoint, the pinching polynomial equals `2(m+1)`. -/
theorem branchD_one (m : ℕ) (hm : 2 ≤ m) :
    branchD m 1 = 2 * ((m : ℝ) + 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hmcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub hm]
    norm_num
  unfold branchD branchChebyshevU
  simp only [Polynomial.Chebyshev.U_eval_one, Int.cast_natCast, hmcast]
  field_simp
  ring

/-- The derivative of the pinching polynomial at one is strictly negative. -/
theorem branchD_hasDerivAt_one (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (branchD m) (-(2 * (m : ℝ)^2 * ((m : ℝ) + 1) / 3)) 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hmcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub hm]
    norm_num
  have hu := (Polynomial.Chebyshev.U ℝ (m : ℤ)).hasDerivAt 1
  have hv := (Polynomial.Chebyshev.U ℝ ((m - 2 : ℕ) : ℤ)).hasDerivAt 1
  have h := (hu.const_mul (-((m : ℝ) - 1))).add
    (hv.const_mul (((m : ℝ) + 1)^2 / ((m : ℝ) - 1)))
  rw [Polynomial.Chebyshev.derivative_U_eval_one_eq_div,
    Polynomial.Chebyshev.derivative_U_eval_one_eq_div] at h
  simp only [Int.cast_natCast, hmcast] at h
  have heq :
      -((m : ℝ) - 1) * (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m : ℝ) / 3) +
      (((m : ℝ) + 1)^2 / ((m : ℝ) - 1)) *
        (((m : ℝ) - 2 + 2) * ((m : ℝ) - 2 + 1) * ((m : ℝ) - 2) / 3) =
      -(2 * (m : ℝ)^2 * ((m : ℝ) + 1) / 3) := by
    field_simp
    ring
  rw [heq] at h
  exact h

/-- The maximum is strictly larger than the endpoint value for `m ≥ 2`. -/
theorem branchMaximum_strict (m : ℕ) (hm : 2 ≤ m) :
    2 * ((m : ℝ) + 1) < branchMaximum m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hpos : 0 < 2 * (m : ℝ)^2 * ((m : ℝ) + 1) / 3 := by positivity
  have hneg : -(2 * (m : ℝ)^2 * ((m : ℝ) + 1) / 3) < 0 := by linarith
  have hslope : ∀ᶠ x in 𝓝[<] (1 : ℝ), slope (branchD m) 1 x < 0 :=
    ((branchD_hasDerivAt_one m hm).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1))
      (Iio_mem_nhds hneg)
  have hex : ∃ x : ℝ, slope (branchD m) 1 x < 0 ∧ x ∈ Ioo 0 1 :=
    (hslope.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨x, hs, hx⟩ := hex
  rw [slope_def_field] at hs
  have hden : x - 1 < 0 := by linarith [hx.2]
  have hval : branchD m 1 < branchD m x := by
    rcases div_neg_iff.mp hs with h | h <;> linarith [h.1, h.2]
  have hc : Continuous (fun x : ℝ => |branchD m x|) := by
    unfold branchD branchChebyshevU
    exact ((continuous_const.mul (Polynomial.continuous _)).add
      (continuous_const.mul (Polynomial.continuous _))).abs
  have hbounded : BddAbove ((fun x : ℝ => |branchD m x|) '' Icc (-1) 1) :=
    isCompact_Icc.bddAbove_image hc.continuousOn
  have hle : |branchD m x| ≤ branchMaximum m := by
    apply le_csSup hbounded
    exact ⟨x, ⟨by linarith [hx.1], le_of_lt hx.2⟩, rfl⟩
  rw [branchD_one m hm] at hval
  exact lt_of_lt_of_le (lt_of_lt_of_le hval (le_abs_self _)) hle

/-- If the maximum exceeds the endpoint value, the threshold is positive
and is strictly smaller than `1/(m+1)`. -/
theorem branchThreshold_bounds_of_max (m : ℕ)
    (hmax : 2 * ((m : ℝ) + 1) < branchMaximum m) :
    0 < branchThreshold m ∧ branchThreshold m < 1 / ((m : ℝ) + 1) := by
  have ha : 0 < (m : ℝ) + 1 := by positivity
  have hM : 0 < branchMaximum m := by linarith
  have hprod : 0 < (branchMaximum m - 2 * ((m : ℝ) + 1)) *
      (branchMaximum m + 2 * ((m : ℝ) + 1)) :=
    mul_pos (by linarith) (by linarith)
  have hdisc : 0 < branchMaximum m ^ 2 - 4 * ((m : ℝ) + 1)^2 := by
    nlinarith
  have hs : 0 < Real.sqrt (branchMaximum m ^ 2 - 4 * ((m : ℝ) + 1)^2) :=
    Real.sqrt_pos.2 hdisc
  have hden : 0 < branchMaximum m +
      Real.sqrt (branchMaximum m ^ 2 - 4 * ((m : ℝ) + 1)^2) := by linarith
  unfold branchThreshold
  constructor
  · exact div_pos (by norm_num) hden
  · apply (div_lt_div_iff₀ hden ha).2
    nlinarith

/-- For a subthreshold nonnegative parameter, the rational denominator
smallness condition follows from a strict maximum bound. -/
theorem branch_small_of_threshold (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (hmax : 2 * ((m : ℝ) + 1) < branchMaximum m)
    (hbt : b < branchThreshold m) : ((m : ℝ) - 1) * b < 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < (m : ℝ) + 1 := by positivity
  have hb' : b < 1 / ((m : ℝ) + 1) :=
    lt_trans hbt (branchThreshold_bounds_of_max m hmax).2
  have hmul : b * ((m : ℝ) + 1) < 1 := by
    apply (lt_div_iff₀ ha).1
    simpa [mul_comm] using hb'
  nlinarith

/-- The first collision threshold lies strictly between zero and `1/(m+1)`. -/
theorem branchThreshold_bounds (m : ℕ) (hm : 2 ≤ m) :
    0 < branchThreshold m ∧ branchThreshold m < 1 / ((m : ℝ) + 1) :=
  branchThreshold_bounds_of_max m (branchMaximum_strict m hm)

/-- Every nonnegative subthreshold parameter satisfies the pole-free bound. -/
theorem branch_small (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (hbt : b < branchThreshold m) : ((m : ℝ) - 1) * b < 1 :=
  branch_small_of_threshold m hm b hb (branchMaximum_strict m hm) hbt

end RigidityBubbles

#print axioms RigidityBubbles.branchMaximum_strict
#print axioms RigidityBubbles.branchThreshold_bounds
#print axioms RigidityBubbles.branch_small
