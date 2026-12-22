module

public import RigidityBubbles.Branches.PinchThreshold
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Admissibility of the test interval in Proposition 4.2

We clear the sine in the trigonometric identity before differentiating. At
an extremum a two-dimensional determinant eliminates both multiple angles.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

open Real

/-- The trigonometric formula eq:CW-D-trigonometric, with denominators cleared. -/
theorem branchD_trig_mul (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    ((m : ℝ) - 1) * branchD m (cos t) * sin t =
      4 * m * cos t * sin (m * t) - 2 * ((m : ℝ)^2 + 1) * sin t * cos (m * t) := by
  have h : (0:ℝ) < (m:ℝ)-1 := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h₁ := Polynomial.Chebyshev.U_real_cos t (m:ℤ)
  have h₂ := Polynomial.Chebyshev.U_real_cos t ((m-2:ℕ):ℤ)
  rw [Int.cast_natCast,add_mul,one_mul,sin_add] at h₁
  rw [Int.cast_natCast, show (((m-2:ℕ):ℝ)+1)*t = (m:ℝ)*t-t by
    rw [Nat.cast_sub hm,Nat.cast_ofNat]; ring,sin_sub] at h₂
  unfold branchD branchChebyshevU
  rw [mul_assoc,add_mul,mul_assoc,mul_assoc,h₁,h₂]
  field_simp
  ring

/-- The trigonometric formula `eq:CW-D-trigonometric` for `0 < θ < π`. -/
theorem branchD_trig (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    branchD m (cos t) = 2 / ((m : ℝ) - 1) *
      (2 * m * cot t * sin (m * t) - ((m : ℝ) ^ 2 + 1) * cos (m * t)) := by
  have hs : sin t ≠ 0 := (sin_pos_of_mem_Ioo ht).ne'
  have hm' : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h := branchD_trig_mul m hm t
  rw [cot_eq_cos_div_sin]
  field_simp
  linear_combination h

/-- At a maximum of the absolute value, the signed trigonometric function is stationary. -/
theorem branchD_stationary (m : ℕ) {t : ℝ}
    (ht : |branchD m (cos t)| = branchMaximum m) :
    HasDerivAt (fun x => branchD m (cos x)) 0 t := by
  let f (x : ℝ) := branchD m (cos x)
  have hd : DifferentiableAt ℝ f t := by
    unfold f branchD branchChebyshevU
    have hu := (Polynomial.Chebyshev.U ℝ (m:ℤ)).hasDerivAt (cos t) |>.differentiableAt
    have hv := (Polynomial.Chebyshev.U ℝ ((m-2:ℕ):ℤ)).hasDerivAt (cos t) |>.differentiableAt
    exact ((hu.comp t (hasDerivAt_cos t).differentiableAt).const_mul _).add
      ((hv.comp t (hasDerivAt_cos t).differentiableAt).const_mul _)
  have he (x : ℝ) : |f x| ≤ |f t| := by
    unfold f
    rw [ht]
    exact branchD_abs_le_maximum m (abs_le.mp (abs_cos_le_one x))
  have h : deriv f t = 0 := by
    rcases le_total 0 (f t) with h|h
    · have hm : IsLocalMax f t := Filter.Eventually.of_forall (fun x =>
        (le_abs_self (f x)).trans ((he x).trans_eq (abs_of_nonneg h)))
      exact hm.deriv_eq_zero
    · have hm : IsLocalMin f t := Filter.Eventually.of_forall (fun x => by
        have hw := he x
        rw [abs_of_nonpos h] at hw
        linarith [neg_le_abs (f x)])
      exact hm.deriv_eq_zero
  exact h ▸ hd.hasDerivAt

/-- Differentiating the cleared formula eliminates the derivative at a stationary angle. -/
theorem branchD_stationary_relation (m : ℕ) (hm : 2 ≤ m) {t : ℝ}
    (hd : HasDerivAt (fun x => branchD m (cos x)) 0 t) :
    (((m : ℝ)^2 + 1) * sin t ^ 2 - 2) * sin (m * t) +
      2 * m * sin t * cos t * cos (m * t) = 0 := by
  have ht := (hasDerivAt_id' t).const_mul (m:ℝ)
  have hl := (hd.const_mul ((m:ℝ)-1)).mul (hasDerivAt_sin t)
  have hr := (((hasDerivAt_cos t).const_mul (4*(m:ℝ))).mul ht.sin).sub
    (((hasDerivAt_sin t).const_mul (2*((m:ℝ)^2+1))).mul ht.cos)
  have h := hl.unique (hr.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (branchD_trig_mul m hm)))
  have h0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply mul_left_cancel₀ (show (2*(m:ℝ)) ≠ 0 by positivity)
  linear_combination -(sin t) * h + cos t * branchD_trig_mul m hm t +
    4 * (m:ℝ) * sin (m*t) * sin_sq_add_cos_sq t

/-- Elimination using the determinant and the two unit-circle equations. -/
theorem branchD_stationary_sq {a s c u v d : ℝ} (hs : 0 < s)
    (hsc : s^2 + c^2 = 1) (huv : u^2 + v^2 = 1)
    (hf : (a - 1) * d * s = 4 * a * c * u - 2 * (a^2 + 1) * s * v)
    (hg : ((a^2 + 1) * s^2 - 2) * u + 2 * a * s * c * v = 0) :
    (a - 1)^2 * d^2 * ((a^2 - 1)^2 * (s^2)^2 - 4 * s^2 + 4) =
      4 * (a^2 - 1)^2 * ((a^2 - 1) * s^2 + 2)^2 := by
  let X := (a^2+1)*s^2-2
  let Y := 2*a*s*c
  let D := 2*(a^2-1)*s*((a^2-1)*s^2+2)
  have det : 4*a*c*Y + 2*(a^2+1)*s*X = D := by
    unfold X Y D
    linear_combination 8*a^2*s*hsc
  have norm : X^2+Y^2 = (a^2-1)^2*(s^2)^2 - 4*s^2 + 4 := by
    unfold X Y
    linear_combination 4*a^2*s^2*hsc
  change X*u + Y*v = 0 at hg
  have hx : (a-1)*d*s*X = -D*v := by
    rw [hf,← det]
    linear_combination 4*a*c*hg
  have hy : (a-1)*d*s*Y = D*u := by
    rw [hf,← det]
    linear_combination -2*(a^2+1)*s*hg
  apply mul_left_cancel₀ (sq_pos_of_pos hs).ne'
  rw [← norm]
  calc
    _ = ((a-1)*d*s*X)^2 + ((a-1)*d*s*Y)^2 := by ring
    _ = D^2*(u^2+v^2) := by rw [hx,hy]; ring
    _ = _ := by rw [huv]; unfold D; ring

/-- The discriminant estimate from Proposition 4.2, with an arbitrary real argument. -/
theorem branchD_quadratic_pos {h : ℝ} (hh : 9 < h) (y : ℝ) :
    0 < 5 * h^2 * y^2 - (16 * h + 36) * y + 20 := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 20*h^2 by positivity)
  have hpos : 0 < (20*h)^2 - (16*h+36)^2 := by nlinarith
  linarith [sq_nonneg (10*h^2*y-(16*h+36))]

/-- Comparison of the stationary value with the target, using the quadratic estimate. -/
theorem branchD_abs_le_of_stationary_sq {a d y : ℝ} (ha : 4 ≤ a)
    (hsq : (a - 1)^2 * d^2 * ((a^2 - 1)^2 * y^2 - 4 * y + 4) =
      4 * (a^2 - 1)^2 * ((a^2 - 1) * y + 2)^2) :
    |d| ≤ 3 * (a + 1) := by
  have h := branchD_quadratic_pos (show 9 < a^2 - 1 by nlinarith) y
  let T := (a^2-1)^2*y^2-4*y+4
  have hp : 4*((a^2-1)*y+2)^2 < 9*T := by unfold T; linarith
  have ht : 0 < T := by linarith [sq_nonneg ((a^2-1)*y+2)]
  have h1 : 0 < a-1 := by linarith
  rw [← sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ 3 * (a+1)), sq_abs]
  apply (mul_le_mul_iff_left₀ ht).mp
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h1)).mp
  unfold T
  rw [← mul_assoc, hsq]
  convert (mul_le_mul_of_nonneg_left hp.le (sq_nonneg (a^2-1))) using 1 <;> ring

/-- The Chebyshev maximum estimate of Proposition 4.2. -/
theorem branchMaximum_le_three (m : ℕ) (hm : 4 ≤ m) :
    branchMaximum m ≤ 3 * ((m : ℝ) + 1) := by
  have hm' : 2 ≤ m := by omega
  obtain ⟨x, hx, hmax⟩ := branchMaximum_attained_interior m hm'
  let t := arccos x
  have hs : 0 < sin t :=
    sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hx.2) (arccos_lt_pi.mpr hx.1)
  have ht : |branchD m (cos t)| = branchMaximum m := by
    rw [show cos t = x from cos_arccos hx.1.le hx.2.le, hmax]
  have hd := branchD_stationary m ht
  rw [← ht]
  exact branchD_abs_le_of_stationary_sq (by exact_mod_cast hm)
    (branchD_stationary_sq hs (sin_sq_add_cos_sq t) (sin_sq_add_cos_sq (m * t))
      (branchD_trig_mul m hm' t) (branchD_stationary_relation m hm' hd))

/-- The explicit lower bound for the threshold in the proof of Proposition 4.2. -/
theorem branchThreshold_ge (m : ℕ) (hm : 4 ≤ m) :
    (3 - √5) / (2 * ((m : ℝ) + 1)) ≤ branchThreshold m := by
  have hM := branchMaximum_strict m (by omega)
  have hu := branchMaximum_le_three m hm
  have hx : 0 < (m : ℝ) + 1 := by positivity
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : √(branchMaximum m ^ 2 - 4 * ((m : ℝ) + 1) ^ 2) ≤ √5 * ((m : ℝ) + 1) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, h5]
    nlinarith
  have hden : 0 < branchMaximum m + √(branchMaximum m ^ 2 - 4 * ((m : ℝ) + 1) ^ 2) := by
    linarith [Real.sqrt_nonneg (branchMaximum m ^ 2 - 4 * ((m : ℝ) + 1) ^ 2)]
  have h : (3 - √5) / (2 * ((m : ℝ) + 1)) = 2 / (3 * ((m : ℝ) + 1) + √5 * ((m : ℝ) + 1)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -((m : ℝ) + 1) * h5
  rw [h, branchThreshold]
  exact div_le_div_of_nonneg_left (by norm_num) hden (add_le_add hu hs)

/-- The test endpoint lies strictly before the first pinch. -/
theorem branch_test_lt_threshold (m : ℕ) (hm : 4 ≤ m) :
    1 / (3 * ((m : ℝ) + 1)) < branchThreshold m := by
  refine lt_of_lt_of_le ?_ (branchThreshold_ge m hm)
  have h5 : √5 < 7 / 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]

end RigidityBubbles
