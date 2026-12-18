module

public import RigidityBubbles.Branches.Collision
public import RigidityBubbles.Branches.Threshold
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Circle collisions and the pinching criterion

This module connects pairs of unit-circle points to mean and half angles,
rewrites the divided-difference numerator as a quadratic, and relates its
unit-modulus roots to the real pinching equation. Main declarations are
`branch_unit_circle_pair_angles`, `branch_geom_sum_eq_chebyshev`,
`branch_pinch_equation_of_unit_root`, and the two collision implications.
These identities support the verified collision and continuation proof of Lemma 4.1.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace RigidityBubbles

/-- Distinct points of the unit circle have a mean angle and a half-angle in `(0, π)`. -/
theorem branch_unit_circle_pair_angles {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    ∃ φ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi ∧
      z = Complex.exp (↑(φ + θ) * Complex.I) ∧ w = Complex.exp (↑(φ - θ) * Complex.I) := by
  have harg : z.arg ≠ w.arg := by
    intro h
    exact hne (Complex.ext_norm_arg (hz.trans hw.symm) h)
  have hzexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have hwexp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
  by_cases hzw : w.arg < z.arg
  · refine ⟨(z.arg + w.arg) / 2, (z.arg - w.arg) / 2, ?_, ?_, ?_⟩
    · constructor <;> linarith [Complex.arg_lt_arg_add_two_pi z w]
    · have h : (z.arg + w.arg) / 2 + (z.arg - w.arg) / 2 = z.arg := by ring
      rw [h]
      exact hzexp.symm
    · have h : (z.arg + w.arg) / 2 - (z.arg - w.arg) / 2 = w.arg := by ring
      rw [h]
      exact hwexp.symm
  · have hlt : z.arg < w.arg := lt_of_le_of_ne (le_of_not_gt hzw) harg
    have hzshift : Complex.exp (↑(z.arg + 2 * Real.pi) * Complex.I) = z := by
      have hp := periodic_circleMap (0 : ℂ) 1 z.arg
      simpa [circleMap, hzexp] using hp
    refine ⟨(z.arg + 2 * Real.pi + w.arg) / 2,
      (z.arg + 2 * Real.pi - w.arg) / 2, ?_, ?_, ?_⟩
    · constructor <;> linarith [Complex.arg_lt_arg_add_two_pi w z]
    · have h : (z.arg + 2 * Real.pi + w.arg) / 2 +
          (z.arg + 2 * Real.pi - w.arg) / 2 = z.arg + 2 * Real.pi := by ring
      rw [h]
      exact hzshift.symm
    · have h : (z.arg + 2 * Real.pi + w.arg) / 2 -
          (z.arg + 2 * Real.pi - w.arg) / 2 = w.arg := by ring
      rw [h]
      exact hwexp.symm

/-- The two-variable geometric sum on a pair of circle points is a Chebyshev value. -/
theorem branch_geom_sum_eq_chebyshev (n : ℕ) (φ θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (∑ j ∈ Finset.range (n + 1),
      Complex.exp (↑(φ + θ) * Complex.I) ^ j * Complex.exp (↑(φ - θ) * Complex.I) ^ (n - j)) =
      Complex.exp ((n : ℂ) * φ * Complex.I) * (branchChebyshevU n (Real.cos θ) : ℂ) := by
  have hphase (a d : ℝ) :
      Complex.exp (↑(a + d) * Complex.I) - Complex.exp (↑(a - d) * Complex.I) =
        Complex.exp ((a : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin d : ℂ)) := by
    have hp : (↑(a + d) : ℂ) * Complex.I = (a : ℂ) * Complex.I + (d : ℂ) * Complex.I := by push_cast; ring
    have hm : (↑(a - d) : ℂ) * Complex.I = (a : ℂ) * Complex.I + (-(d : ℂ)) * Complex.I := by push_cast; ring
    rw [hp, hm, Complex.exp_add, Complex.exp_add]
    rw [Complex.exp_mul_I (d : ℂ), Complex.exp_mul_I (-(d : ℂ))]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  have hpow (k : ℕ) (a : ℝ) :
      Complex.exp ((a : ℂ) * Complex.I) ^ k =
        Complex.exp (↑((k : ℝ) * a) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hu : (branchChebyshevU n (Real.cos θ) : ℂ) * (Real.sin θ : ℂ) =
      (Real.sin (((n : ℝ) + 1) * θ) : ℂ) := by
    exact_mod_cast (Polynomial.Chebyshev.U_real_cos θ (n : ℤ))
  have hdiff : Complex.exp (↑(φ + θ) * Complex.I) -
      Complex.exp (↑(φ - θ) * Complex.I) ≠ 0 := by
    rw [hphase]
    apply mul_ne_zero (Complex.exp_ne_zero _)
    apply mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact_mod_cast (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  apply (mul_right_cancel₀ hdiff)
  have hgeom := geom_sum₂_mul (Complex.exp (↑(φ + θ) * Complex.I))
    (Complex.exp (↑(φ - θ) * Complex.I)) (n + 1)
  simp only [Nat.add_sub_cancel] at hgeom
  rw [hgeom]
  rw [hpow, hpow]
  have hp : ((n + 1 : ℕ) : ℝ) * (φ + θ) = ((n : ℝ) + 1) * φ + ((n : ℝ) + 1) * θ := by push_cast; ring
  have hm : ((n + 1 : ℕ) : ℝ) * (φ - θ) = ((n : ℝ) + 1) * φ - ((n : ℝ) + 1) * θ := by push_cast; ring
  rw [hp, hm, hphase, hphase]
  have he : Complex.exp (↑(((n : ℝ) + 1) * φ) * Complex.I) =
      Complex.exp ((n : ℂ) * φ * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← hu]
  ring

/-- The divided-difference numerator on the circle is quadratic in the mean phase. -/
theorem branch_collision_numerator_on_circle (m : ℕ) (hm : 2 ≤ m) (b φ θ : ℝ)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    branchCollisionNumerator m b (Complex.exp (↑(φ + θ) * Complex.I))
      (Complex.exp (↑(φ - θ) * Complex.I)) =
      Complex.exp ((m : ℂ) * φ * Complex.I) ^ 2 -
        (b : ℂ) * (branchD m (Real.cos θ) : ℂ) * Complex.exp ((m : ℂ) * φ * Complex.I) +
        ((m : ℂ) + 1) ^ 2 * (b : ℂ) ^ 2 := by
  let z : ℂ := Complex.exp (↑(φ + θ) * Complex.I)
  let w : ℂ := Complex.exp (↑(φ - θ) * Complex.I)
  let P : ℂ := Complex.exp ((m : ℂ) * φ * Complex.I)
  let Q : ℂ := Complex.exp (((m - 2 : ℕ) : ℂ) * φ * Complex.I)
  let S : ℂ := ∑ j ∈ Finset.range (m + 1), z ^ j * w ^ (m - j)
  let T : ℂ := ∑ j ∈ Finset.range (m - 1), z ^ j * w ^ (m - 2 - j)
  have hne : z - w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hd : |(φ + θ) - (φ - θ)| < 2 * Real.pi := by
      rw [abs_of_pos (by linarith [hθ.1] : 0 < (φ + θ) - (φ - θ))]
      linarith [hθ.2]
    have hc : circleMap (0 : ℂ) 1 (φ + θ) = circleMap 0 1 (φ - θ) := by
      simpa [z, w, circleMap] using heq
    have he := eq_of_circleMap_eq (by norm_num : (1 : ℝ) ≠ 0) hd hc
    linarith [hθ.1]
  have hs : S = P * (branchChebyshevU m (Real.cos θ) : ℂ) := by
    exact branch_geom_sum_eq_chebyshev m φ θ hθ
  have ht : T = Q * (branchChebyshevU (m - 2) (Real.cos θ) : ℂ) := by
    have h := branch_geom_sum_eq_chebyshev (m - 2) φ θ hθ
    have he : m - 2 + 1 = m - 1 := by omega
    simpa only [he] using h
  have hZW : z * w = Complex.exp (2 * (φ : ℂ) * Complex.I) := by
    dsimp [z, w]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hQP : z * w * Q = P := by
    dsimp [Q, P]
    rw [hZW, ← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hm]
    push_cast
    ring
  have hprod : z ^ m * w ^ m = P ^ 2 := by
    dsimp [P]
    rw [← mul_pow, hZW, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum : z ^ m + w ^ m = S - z * w * T := by
    apply (mul_right_cancel₀ hne)
    have h1 := geom_sum₂_mul z w (m + 1)
    have h2 := geom_sum₂_mul z w (m - 1)
    have he : m - 1 - 1 = m - 2 := by omega
    have h3 : m - 1 + 1 = m := by omega
    simp only [Nat.add_sub_cancel] at h1
    simp only [he] at h2
    change S * (z - w) = z ^ (m + 1) - w ^ (m + 1) at h1
    change T * (z - w) = z ^ (m - 1) - w ^ (m - 1) at h2
    have hz : z ^ (m - 1) * z = z ^ m := by rw [← pow_succ, h3]
    have hw : w ^ (m - 1) * w = w ^ m := by rw [← pow_succ, h3]
    rw [pow_succ, pow_succ] at h1
    calc
      (z ^ m + w ^ m) * (z - w) =
          (z ^ m * z - w ^ m * w) - z * w *
            (z ^ (m - 1) - w ^ (m - 1)) := by rw [← hz, ← hw]; ring
      _ = (S - z * w * T) * (z - w) := by rw [← h1, ← h2]; ring
  have hmne : (m : ℂ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have h' : ((m : ℝ) - 1) ≠ 0 := by linarith
    exact_mod_cast h'
  change (z ^ m + ((m : ℂ) - 1) * b) * (w ^ m + ((m : ℂ) - 1) * b) +
    (4 * (m : ℂ) / ((m : ℂ) - 1)) * b *
      (((m : ℂ) - 1) * b - z * w * T) = _
  have hsum' : z ^ m + w ^ m = P * (branchChebyshevU m (Real.cos θ) : ℂ) -
      P * (branchChebyshevU (m - 2) (Real.cos θ) : ℂ) := by
    rw [hsum, hs, ht]
    rw [← mul_assoc, hQP]
  unfold branchD
  push_cast
  have hT : z * w * T = P * (branchChebyshevU (m - 2) (Real.cos θ) : ℂ) := by
    rw [ht, ← mul_assoc, hQP]
  rw [hT]
  field_simp [hmne]
  linear_combination ((m : ℂ) - 1) * hprod +
    ((m : ℂ) - 1)^2 * (b : ℂ) * hsum'

/-- A root on the unit circle of the boundary quadratic forces the real pinching equation. -/
theorem branch_pinch_equation_of_unit_root {m : ℕ} {b D : ℝ} {t : ℂ}
    (hb : 0 < b) (hsmall : b < 1 / ((m : ℝ) + 1)) (ht : ‖t‖ = 1)
    (hroot : t ^ 2 - (b : ℂ) * (D : ℂ) * t + ((m : ℂ) + 1) ^ 2 * (b : ℂ) ^ 2 = 0) :
    |D| = b⁻¹ + ((m : ℝ) + 1) ^ 2 * b := by
  have hmpos : 0 < (m : ℝ) + 1 := by positivity
  have hmb : ((m : ℝ) + 1) * b < 1 := by
    have h := (lt_div_iff₀ hmpos).mp hsmall
    simpa [mul_comm] using h
  have hc : ((m : ℝ) + 1)^2 * b^2 < 1 := by
    have hp : 0 ≤ ((m : ℝ) + 1) * b := mul_nonneg hmpos.le hb.le
    nlinarith [sq_nonneg (((m : ℝ) + 1) * b)]
  have hn : t.re^2 + t.im^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq t
    rw [ht] at h
    simpa [Complex.normSq_apply, pow_two] using h
  have hre := congrArg Complex.re hroot
  have him := congrArg Complex.im hroot
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re,
    Complex.one_im, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.zero_im, pow_two] at hre him
  have hy : t.im = 0 := by
    by_contra hy
    have he : 2 * t.re = b * D := by
      have h : t.im * (2 * t.re - b * D) = 0 := by nlinarith [him]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)
    rw [← he] at hre
    nlinarith [hre, hn]
  have hx : t.re = 1 ∨ t.re = -1 := by
    have h : t.re^2 = 1 := by nlinarith [hn]
    exact sq_eq_one_iff.mp h
  have hb0 : b ≠ 0 := ne_of_gt hb
  rcases hx with hx | hx
  · have hD : 0 ≤ D := by rw [hy, hx] at hre; nlinarith [hre]
    rw [abs_of_nonneg hD]
    rw [hy, hx] at hre
    field_simp
    nlinarith [hre]
  · have hD : D ≤ 0 := by rw [hy, hx] at hre; nlinarith [hre]
    rw [abs_of_nonpos hD]
    rw [hy, hx] at hre
    field_simp
    nlinarith [hre]

/-- Both circle angles obtained from a half-angle in `(0, π)` give distinct points. -/
theorem branch_circle_exp_pair_ne (φ θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.exp (↑(φ + θ) * Complex.I) ≠ Complex.exp (↑(φ - θ) * Complex.I) := by
  intro heq
  have hdist : |(φ + θ) - (φ - θ)| < 2 * Real.pi := by
    rw [abs_of_pos (by linarith [hθ.1] : 0 < (φ + θ) - (φ - θ))]
    linarith [hθ.2]
  have hc : circleMap (0 : ℂ) 1 (φ + θ) = circleMap 0 1 (φ - θ) := by
    simpa [circleMap] using heq
  have he : φ + θ = φ - θ := eq_of_circleMap_eq (by norm_num : (1 : ℝ) ≠ 0) hdist hc
  linarith [hθ.1]

/-- The pinching equation permits a choice of mean angle for which the boundary numerator vanishes. -/
theorem branch_mean_angle_of_pinch_equation (m : ℕ) (hm : 2 ≤ m) {b D : ℝ}
    (hb : 0 < b) (hpinch : |D| = b⁻¹ + ((m : ℝ) + 1) ^ 2 * b) :
    ∃ φ : ℝ, Complex.exp ((m : ℂ) * φ * Complex.I) ^ 2 -
      (b : ℂ) * (D : ℂ) * Complex.exp ((m : ℂ) * φ * Complex.I) +
        ((m : ℂ) + 1) ^ 2 * (b : ℂ) ^ 2 = 0 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases hD : 0 ≤ D
  · refine ⟨0, ?_⟩
    rw [abs_of_nonneg hD] at hpinch
    have heq : b * D = 1 + ((m : ℝ) + 1)^2 * b^2 := by
      rw [hpinch]
      field_simp
    have heq' : (b : ℂ) * (D : ℂ) = 1 + ((m : ℂ) + 1)^2 * (b : ℂ)^2 := by
      exact_mod_cast heq
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_pow, mul_one,
      zero_mul]
    linear_combination -heq'
  · refine ⟨Real.pi / (m : ℝ), ?_⟩
    have hDneg : D < 0 := lt_of_not_ge hD
    rw [abs_of_neg hDneg] at hpinch
    have heq : b * D = -(1 + ((m : ℝ) + 1)^2 * b^2) := by
      have h := hpinch
      field_simp at h
      nlinarith
    have heq' : (b : ℂ) * (D : ℂ) = -(1 + ((m : ℂ) + 1)^2 * (b : ℂ)^2) := by
      exact_mod_cast heq
    have hphase : (m : ℂ) * (↑(Real.pi / (m : ℝ)) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by
      have hr : (m : ℝ) * (Real.pi / (m : ℝ)) = Real.pi := by field_simp
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
        congrArg (fun t : ℝ => (t : ℂ) * Complex.I) hr
    rw [hphase, Complex.exp_pi_mul_I]
    linear_combination heq'

/-- A half-angle satisfying the pinching equation gives a pair of distinct colliding points. -/
theorem branch_circle_collision_of_pinch_equation (m : ℕ) (hm : 2 ≤ m) {b θ : ℝ}
    (hb : 0 < b) (hsmall : b < 1 / ((m : ℝ) + 1)) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hpinch : |branchD m (Real.cos θ)| = b⁻¹ + ((m : ℝ) + 1) ^ 2 * b) :
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ≠ w ∧
      crowdyWegmannMap m b z = crowdyWegmannMap m b w := by
  obtain ⟨φ, hφ⟩ := branch_mean_angle_of_pinch_equation m hm hb hpinch
  have hz := Complex.norm_exp_ofReal_mul_I (φ + θ)
  have hw := Complex.norm_exp_ofReal_mul_I (φ - θ)
  have hne := branch_circle_exp_pair_ne φ θ hθ
  refine ⟨_, _, hz, hw, hne, (crowdyWegmann_eq_iff_collision_numerator_zero m hm hb.le
    (branch_small_of_lt_reciprocal m hb.le hsmall) hz.ge hw.ge hne).mpr ?_⟩
  rw [branch_collision_numerator_on_circle m hm b φ θ hθ]
  exact hφ

/-- Every pair of distinct colliding circle points satisfies the pinching equation at its half-angle. -/
theorem branch_pinch_equation_of_circle_collision (m : ℕ) (hm : 2 ≤ m) {b : ℝ}
    (hb : 0 < b) (hsmall : b < 1 / ((m : ℝ) + 1)) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) (hzw : crowdyWegmannMap m b z = crowdyWegmannMap m b w) :
    ∃ θ : ℝ, θ ∈ Set.Ioo 0 Real.pi ∧
      |branchD m (Real.cos θ)| = b⁻¹ + ((m : ℝ) + 1) ^ 2 * b := by
  obtain ⟨φ, θ, hθ, hz', hw'⟩ := branch_unit_circle_pair_angles hz hw hne
  have hnum := (crowdyWegmann_eq_iff_collision_numerator_zero m hm hb.le
    (branch_small_of_lt_reciprocal m hb.le hsmall) hz.ge hw.ge hne).mp hzw
  rw [hz', hw', branch_collision_numerator_on_circle m hm b φ θ hθ] at hnum
  have ht : ‖Complex.exp ((m : ℂ) * φ * Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
      Complex.norm_exp_ofReal_mul_I ((m : ℝ) * φ)
  exact ⟨θ, hθ, branch_pinch_equation_of_unit_root hb hsmall ht hnum⟩


#print axioms branch_unit_circle_pair_angles
#print axioms branch_geom_sum_eq_chebyshev
#print axioms branch_collision_numerator_on_circle
#print axioms branch_pinch_equation_of_unit_root
#print axioms branch_circle_exp_pair_ne
#print axioms branch_mean_angle_of_pinch_equation

end RigidityBubbles
