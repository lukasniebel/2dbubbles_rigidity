module

public import RigidityBubbles.Branches.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Divided difference of the Crowdy–Wegmann map -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace RigidityBubbles

/-- The numerator remaining after the factor `z - w` is extracted from the difference
of the two rational map values. -/
def branchCollisionNumerator (m : ℕ) (b : ℝ) (z w : ℂ) : ℂ :=
  let A : ℂ := (m : ℂ) - 1
  (z ^ m + A * b) * (w ^ m + A * b) +
    (4 * (m : ℂ) / A) * b *
      (A * b - z * w * ∑ j ∈ Finset.range (m - 1), z ^ j * w ^ (m - 2 - j))

/-- The divided-difference factorization on the pole-free closed exterior. -/
theorem crowdyWegmann_sub_eq_collision_numerator (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (hsmall : ((m : ℝ) - 1) * b < 1) {z w : ℂ}
    (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    crowdyWegmannMap m b z - crowdyWegmannMap m b w =
      (z - w) * branchCollisionNumerator m b z w /
        ((z ^ m + ((m : ℂ) - 1) * b) * (w ^ m + ((m : ℂ) - 1) * b)) := by
  have hmne : (m : ℂ) - 1 ≠ 0 := by
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hm'))
  have hzden := crowdyWegmann_denominator_ne_zero m b hm hb hsmall z hz
  have hwden := crowdyWegmann_denominator_ne_zero m b hm hb hsmall w hw
  have hzden' : z ^ m - (b : ℂ) + (b : ℂ) * (m : ℂ) ≠ 0 := by
    convert hzden using 1
    ring
  have hwden' : -(b : ℂ) + (b : ℂ) * (m : ℂ) + w ^ m ≠ 0 := by
    convert hwden using 1
    ring
  have hexp : m - 1 - 1 = m - 2 := by omega
  have hgeom : (∑ j ∈ Finset.range (m - 1), z ^ j * w ^ (m - 2 - j)) *
      (z - w) = z ^ (m - 1) - w ^ (m - 1) := by
    simpa only [hexp] using geom_sum₂_mul z w (m - 1)
  have hpz : z ^ m = z ^ (m - 1) * z := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
    rw [pow_succ]
  have hpw : w ^ m = w ^ (m - 1) * w := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
    rw [pow_succ]
  have hpower : z * w ^ m - w * z ^ m =
      -(z - w) * z * w * (∑ j ∈ Finset.range (m - 1), z ^ j * w ^ (m - 2 - j)) := by
    rw [hpz, hpw]
    linear_combination (z * w) * hgeom
  have hcross : z * (w ^ m + ((m : ℂ) - 1) * b) -
      w * (z ^ m + ((m : ℂ) - 1) * b) =
      (z - w) * (((m : ℂ) - 1) * b - z * w *
        (∑ j ∈ Finset.range (m - 1), z ^ j * w ^ (m - 2 - j))) := by
    linear_combination hpower
  have hfrac (A Z W M B x y S : ℂ) (hA : A ≠ 0) (hZ : Z ≠ 0) (hW : W ≠ 0)
      (hc : x * W - y * Z = (x - y) * (A * B - x * y * S)) :
      x + (4 * M * B * x) / (A * Z) - (y + (4 * M * B * y) / (A * W)) =
        (x - y) * (Z * W + (4 * M / A) * B * (A * B - x * y * S)) / (Z * W) := by
    field_simp [hA, hZ, hW]
    linear_combination (4 * M * B) * hc
  simpa only [crowdyWegmannMap, branchCollisionNumerator] using
    hfrac ((m : ℂ) - 1) (z ^ m + ((m : ℂ) - 1) * b)
      (w ^ m + ((m : ℂ) - 1) * b) (m : ℂ) (b : ℂ) z w
      (∑ j ∈ Finset.range (m - 1), z ^ j * w ^ (m - 2 - j)) hmne hzden hwden hcross

/-- The upper bound for avoiding critical points also ensures that the denominator is pole free. -/
theorem branch_small_of_lt_reciprocal (m : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : b < 1 / ((m : ℝ) + 1)) : ((m : ℝ) - 1) * b < 1 := by
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have hbmul := (lt_div_iff₀ hpos).mp hsmall
  nlinarith

/-- On distinct pole-free exterior points, a collision is equivalent to vanishing of
the divided-difference numerator. -/
theorem crowdyWegmann_eq_iff_collision_numerator_zero (m : ℕ) (hm : 2 ≤ m) {b : ℝ}
    (hb : 0 ≤ b) (hsmall : ((m : ℝ) - 1) * b < 1) {z w : ℂ}
    (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) (hne : z ≠ w) :
    crowdyWegmannMap m b z = crowdyWegmannMap m b w ↔ branchCollisionNumerator m b z w = 0 := by
  have hden := mul_ne_zero (crowdyWegmann_denominator_ne_zero m b hm hb hsmall z hz)
    (crowdyWegmann_denominator_ne_zero m b hm hb hsmall w hw)
  have hsub := crowdyWegmann_sub_eq_collision_numerator m hm b hb hsmall hz hw
  constructor
  · intro h
    rw [h, sub_self] at hsub
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hsub.symm).resolve_right hden)).resolve_left
      (sub_ne_zero.mpr hne)
  · intro h
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    exact hsub

/-- The derivative has the square factorization at every point of the pole-free closed exterior. -/
theorem crowdyWegmann_hasDerivAt_factor (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (hsmall : ((m : ℝ) - 1) * b < 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    HasDerivAt (crowdyWegmannMap m b)
      (((z ^ m - ((m : ℂ) + 1) * b) / (z ^ m + ((m : ℂ) - 1) * b)) ^ 2) z := by
  have hmne : (m : ℂ) - 1 ≠ 0 := by
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hm'))
  have hzden := crowdyWegmann_denominator_ne_zero m b hm hb hsmall z hz
  have hpz : z ^ m = z ^ (m - 1) * z := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
    rw [pow_succ]
  have hid : HasDerivAt (fun x : ℂ => x) 1 z := hasDerivAt_id' z
  have hnum : HasDerivAt (fun x : ℂ => 4 * (m : ℂ) * (b : ℂ) * x)
      (4 * (m : ℂ) * (b : ℂ)) z := by
    simpa using hid.const_mul (4 * (m : ℂ) * (b : ℂ))
  have hinner : HasDerivAt (fun x : ℂ => x ^ m + ((m : ℂ) - 1) * (b : ℂ))
      ((m : ℂ) * z ^ (m - 1)) z := by
    simpa only [add_zero] using! HasDerivAt.add (hasDerivAt_pow m z)
      (hasDerivAt_const z (((m : ℂ) - 1) * (b : ℂ)))
  have hden : HasDerivAt (fun x : ℂ => ((m : ℂ) - 1) *
      (x ^ m + ((m : ℂ) - 1) * (b : ℂ)))
      (((m : ℂ) - 1) * ((m : ℂ) * z ^ (m - 1))) z :=
    hinner.const_mul ((m : ℂ) - 1)
  have hdenne : ((m : ℂ) - 1) * (z ^ m + ((m : ℂ) - 1) * (b : ℂ)) ≠ 0 :=
    mul_ne_zero hmne hzden
  have hquot := hnum.fun_div hden hdenne
  have hd : HasDerivAt (crowdyWegmannMap m b)
      (1 + ((4 * (m : ℂ) * (b : ℂ) * (((m : ℂ) - 1) *
        (z ^ m + ((m : ℂ) - 1) * (b : ℂ))) -
        4 * (m : ℂ) * (b : ℂ) * z * (((m : ℂ) - 1) *
          ((m : ℂ) * z ^ (m - 1)))) /
        (((m : ℂ) - 1) * (z ^ m + ((m : ℂ) - 1) * (b : ℂ))) ^ 2)) z := by
    simpa only [crowdyWegmannMap] using! HasDerivAt.add hid hquot
  have halgebra (M B X Z D : ℂ) (hA : M - 1 ≠ 0) (hD : D ≠ 0)
      (hDval : D = X + (M - 1) * B) (hX : X = Z) :
      ((X - (M + 1) * B) / D) ^ 2 =
        1 + (4 * M * B * ((M - 1) * D) -
          4 * M * B * Z * ((M - 1) * M)) / ((M - 1) * D) ^ 2 := by
    field_simp [hA, hD]
    rw [hDval, hX]
    ring
  convert hd using 1
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    halgebra (m : ℂ) (b : ℂ) (z ^ m) (z * z ^ (m - 1))
      (z ^ m + ((m : ℂ) - 1) * (b : ℂ)) hmne hzden rfl
      (by simpa [mul_comm] using hpz)

/-- The Crowdy–Wegmann map has no critical point in the closed exterior
if `b < 1 / (m + 1)`. -/
theorem crowdyWegmann_deriv_ne_zero_of_lt_reciprocal (m : ℕ) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 ≤ b) (hsmall : b < 1 / ((m : ℝ) + 1))
    {z : ℂ} (hz : 1 ≤ ‖z‖) : deriv (crowdyWegmannMap m b) z ≠ 0 := by
  have hmp : 0 < (m : ℝ) + 1 := by positivity
  have hmb : ((m : ℝ) + 1) * b < 1 := by simpa [mul_comm] using (lt_div_iff₀ hmp).mp hsmall
  have hn : 0 ≤ ((m : ℝ) + 1) * b := mul_nonneg hmp.le hb
  have hnorm : ‖((m : ℂ) + 1) * (b : ℂ)‖ = ((m : ℝ) + 1) * b := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hn]
  have hnum : z ^ m - ((m : ℂ) + 1) * b ≠ 0 := by
    intro he
    have heq : z ^ m = ((m : ℂ) + 1) * b := sub_eq_zero.mp he
    have hp : 1 ≤ ‖z ^ m‖ := by
      rw [Complex.norm_pow]
      exact one_le_pow₀ hz
    rw [heq, hnorm] at hp
    linarith
  have hs := branch_small_of_lt_reciprocal m hb hsmall
  have hden := crowdyWegmann_denominator_ne_zero m b hm hb hs z hz
  rw [(crowdyWegmann_hasDerivAt_factor m hm b hb hs hz).deriv]
  exact pow_ne_zero _ (div_ne_zero hnum hden)

end RigidityBubbles
