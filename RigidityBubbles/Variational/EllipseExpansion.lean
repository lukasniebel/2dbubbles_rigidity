module

public import RigidityBubbles.Variational.EllipsePerimeter
public import RigidityBubbles.Variational.Minimality
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Second-order expansion of the energy of the ellipses

The expansions in the proof of Proposition 5.7 (`prop:localvar`). As `t → 0`,

* the logarithmic energy of `E_t` is `-log (cosh t) = -t² / 2 + O(t⁴)`,
* the perimeter integral `eq:P-integral` is `2π + (3π / 2) t² + O(t⁴)`,
* the energy difference to the unit disk is `-(π / 2) (We - 3) t² + O(t⁴)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Asymptotics
open scoped Topology

namespace RigidityBubbles

/-- The fourth-order remainder of the hyperbolic cosine at zero. -/
theorem cosh_expansion :
    (fun x : ℝ => Real.cosh x - 1 - x ^ 2 / 2) =O[𝓝 0] (fun x => x ^ 4) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  have hx1 : |x| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hx).le
  have h₁ := Real.exp_bound hx1 (n := 4) (by norm_num)
  have h₂ := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h₁ h₂
  norm_num at h₁ h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul, Real.cosh_eq]
  rw [abs_le] at h₁ h₂ ⊢
  have hx4 : 0 ≤ |x| ^ 4 := by positivity
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Rescaling the argument in the expansion of the hyperbolic cosine. -/
private theorem cosh_mul_expansion (k : ℝ) :
    (fun t : ℝ => Real.cosh (k * t) - 1 - (k * t) ^ 2 / 2) =O[𝓝 0] (fun t => t ^ 4) := by
  have hk : Tendsto (fun t : ℝ => k * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul k).tendsto (0 : ℝ)
  refine (cosh_expansion.comp_tendsto hk).trans ?_
  simp only [Function.comp_def, mul_pow]
  exact isBigO_const_mul_self _ _ _

/-- The logarithmic energy of the ellipse: `log (cosh t) = t² / 2 + O(t⁴)`. -/
theorem log_cosh_expansion :
    (fun t : ℝ => Real.log (Real.cosh t) - t ^ 2 / 2) =O[𝓝 0] (fun t => t ^ 4) := by
  have hu2 : (fun t : ℝ => Real.cosh t - 1) =O[𝓝 0] (fun t => t ^ 2) := by
    have h := (cosh_expansion.trans (isLittleO_pow_pow (by norm_num : 2 < 4)).isBigO).add
      ((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left (1 / 2))
    exact h.congr_left fun t => by ring
  have hlog : (fun t : ℝ => Real.log (Real.cosh t) - (Real.cosh t - 1)) =O[𝓝 0]
      (fun t => (Real.cosh t - 1) ^ 2) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    have hu : 0 ≤ Real.cosh t - 1 := sub_nonneg.mpr (Real.one_le_cosh t)
    have hlow := Real.le_log_one_add_of_nonneg hu
    have hupp := Real.log_le_sub_one_of_pos (Real.cosh_pos t)
    rw [add_sub_cancel] at hlow
    generalize Real.cosh t - 1 = u at hu hlow hupp ⊢
    have hfrac : u - u ^ 2 ≤ 2 * u / (u + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg hu 3, pow_nonneg hu 2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u), one_mul, abs_le]
    constructor <;> linarith [sq_nonneg u]
  have h4 : (fun t : ℝ => (Real.cosh t - 1) ^ 2) =O[𝓝 0] (fun t => t ^ 4) := by
    refine (hu2.pow 2).congr_right fun t => ?_
    ring
  exact ((hlog.trans h4).add cosh_expansion).congr_left fun t => by ring

/-- The cubic Taylor polynomial of `√(1 + w)`. -/
private def sqrtTaylor (w : ℝ) : ℝ := 1 + w / 2 - w ^ 2 / 8 + w ^ 3 / 16

/-- The Taylor remainder of the square root is of fourth order. -/
private theorem abs_sqrt_sub_sqrtTaylor_le {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.sqrt (1 + w) - sqrtTaylor w| ≤ |w| ^ 4 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hw
  have hs : 0 ≤ Real.sqrt (1 + w) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 + w) ^ 2 = 1 + w := Real.sq_sqrt (by linarith)
  have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith
  have hp : 1 / 2 ≤ sqrtTaylor w := by
    unfold sqrtTaylor
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ w + 1 / 2 by linarith)]
  have heq : (Real.sqrt (1 + w) - sqrtTaylor w) * (Real.sqrt (1 + w) + sqrtTaylor w) =
      -(w ^ 4 * (5 / 64 - w / 64 + w ^ 2 / 256)) := by
    have : (Real.sqrt (1 + w) - sqrtTaylor w) * (Real.sqrt (1 + w) + sqrtTaylor w) =
        Real.sqrt (1 + w) ^ 2 - sqrtTaylor w ^ 2 := by ring
    rw [this, hs2]
    unfold sqrtTaylor
    ring
  have hsum : 1 / 2 ≤ Real.sqrt (1 + w) + sqrtTaylor w := by linarith
  have habs := congrArg abs heq
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ w ^ 4 by positivity),
    abs_of_nonneg (show 0 ≤ Real.sqrt (1 + w) + sqrtTaylor w by linarith),
    abs_of_nonneg (show 0 ≤ 5 / 64 - w / 64 + w ^ 2 / 256 by nlinarith [sq_nonneg w])] at habs
  have hw4 : |w| ^ 4 = w ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [hw4]
  have hd := abs_nonneg (Real.sqrt (1 + w) - sqrtTaylor w)
  have hfac : 5 / 64 - w / 64 + w ^ 2 / 256 ≤ 1 / 2 := by nlinarith
  have hw4n : 0 ≤ w ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hd, mul_le_mul_of_nonneg_left hfac hw4n]

/-- The radicand of `eq:P-integral` in double-angle form. -/
private theorem ellipse_radicand (t θ : ℝ) :
    Real.exp (2 * t) * Real.sin θ ^ 2 + Real.exp (-2 * t) * Real.cos θ ^ 2 =
      1 + ((Real.cosh (2 * t) - 1) - Real.sinh (2 * t) * Real.cos (2 * θ)) := by
  rw [show -2 * t = -(2 * t) by ring, ← Real.cosh_add_sinh, ← Real.cosh_sub_sinh,
    Real.cos_two_mul]
  linear_combination (Real.cosh (2 * t) + Real.sinh (2 * t)) * Real.sin_sq_add_cos_sq θ

/-- The first three moments of `cos 2θ` over a period. -/
private theorem integral_cos_two_mul_moments :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (2 * θ)) = 0 ∧
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (2 * θ) ^ 2) = Real.pi ∧
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (2 * θ) ^ 3) = 0 := by
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) two_ne_zero,
      integral_cos, hs4]
    simp
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) two_ne_zero,
      integral_cos_sq, hs4]
    simp
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 3) two_ne_zero,
      integral_cos_pow, hs4]
    simp [hs4]

/-- The integral of the cubic Taylor polynomial along `w = a - s cos 2θ`. -/
private theorem integral_sqrtTaylor (a s : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, sqrtTaylor (a - s * Real.cos (2 * θ))) =
      2 * Real.pi * sqrtTaylor a - Real.pi * s ^ 2 / 8 + 3 * Real.pi * a * s ^ 2 / 16 := by
  obtain ⟨h₁, h₂, h₃⟩ := integral_cos_two_mul_moments
  have hexp : (fun θ : ℝ => sqrtTaylor (a - s * Real.cos (2 * θ))) = fun θ =>
      sqrtTaylor a + (-(s / 2) + a * s / 4 - 3 * a ^ 2 * s / 16) * Real.cos (2 * θ) +
        (-(s ^ 2 / 8) + 3 * a * s ^ 2 / 16) * Real.cos (2 * θ) ^ 2 +
        (-(s ^ 3 / 16)) * Real.cos (2 * θ) ^ 3 := by
    funext θ
    unfold sqrtTaylor
    ring
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      IntervalIntegrable f volume 0 (2 * Real.pi) := hf.intervalIntegrable _ _
  rw [hexp, intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h₁, h₂, h₃, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The perimeter expansion `P(E_t) = 2π + (3π / 2) t² + O(t⁴)`. -/
theorem ellipse_perimeter_expansion :
    (fun t : ℝ => (deGiorgiPerimeter (ellipse t)).toReal - 2 * Real.pi -
      3 * Real.pi / 2 * t ^ 2) =O[𝓝 0] (fun t => t ^ 4) := by
  let a : ℝ → ℝ := fun t => Real.cosh (2 * t) - 1
  let s : ℝ → ℝ := fun t => Real.sinh (2 * t)
  -- The coefficients `a = 2t² + O(t⁴)` and `s² = 4t² + O(t⁴)`.
  have ha : (fun t => a t - 2 * t ^ 2) =O[𝓝 0] (fun t => t ^ 4) :=
    (cosh_mul_expansion 2).congr_left fun t => by unfold a; ring
  have hs : (fun t => s t ^ 2 - 4 * t ^ 2) =O[𝓝 0] (fun t => t ^ 4) := by
    refine ((cosh_mul_expansion 4).const_mul_left (1 / 2)).congr_left fun t => ?_
    have h₁ := Real.cosh_two_mul (2 * t)
    have h₂ := Real.cosh_sq (2 * t)
    rw [show 2 * (2 * t) = 4 * t by ring] at h₁
    unfold s
    linear_combination (1 / 2) * h₁ + (1 / 2) * h₂
  have h42 : (fun t : ℝ => t ^ 4) =O[𝓝 0] (fun t => t ^ 2) :=
    (isLittleO_pow_pow (by norm_num)).isBigO
  have h21 : (fun t : ℝ => t ^ 2) =O[𝓝 0] (fun t => t) := by
    simpa using ((isLittleO_pow_pow (by norm_num)).isBigO :
      (fun t : ℝ => t ^ 2) =O[𝓝 0] (fun t => t ^ 1))
  have hsq : (fun t : ℝ => t ^ 2) =O[𝓝 0] (fun t => t ^ 2) := isBigO_refl _ _
  have ha2 : a =O[𝓝 0] (fun t => t ^ 2) :=
    ((ha.trans h42).add (hsq.const_mul_left 2)).congr_left fun t => by ring
  have hs2 : (fun t => s t ^ 2) =O[𝓝 0] (fun t => t ^ 2) :=
    ((hs.trans h42).add (hsq.const_mul_left 4)).congr_left fun t => by ring
  have hs1 : s =O[𝓝 0] (fun t => t) := IsBigO.of_pow two_ne_zero hs2
  -- The Taylor remainder is integrated over one period.
  have hbound : (fun t => |a t| + |s t|) =O[𝓝 0] (fun t => t) :=
    (ha2.trans h21).abs_left.add hs1.abs_left
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |a t| + |s t| ≤ 1 / 2 := by
    have hc : ContinuousAt (fun t => |a t| + |s t|) 0 := by unfold a s; fun_prop
    refine (hc.tendsto.eventually (ge_mem_nhds ?_))
    norm_num [a, s]
  have hrem : (fun t : ℝ => (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.sqrt (1 + (a t - s t * Real.cos (2 * θ)))) -
      ∫ θ in (0 : ℝ)..2 * Real.pi, sqrtTaylor (a t - s t * Real.cos (2 * θ))) =O[𝓝 0]
      (fun t => t ^ 4) := by
    refine IsBigO.trans (IsBigO.of_bound (2 * Real.pi) ?_) (hbound.pow 4)
    filter_upwards [hsmall] with t ht
    have hw (θ : ℝ) : |a t - s t * Real.cos (2 * θ)| ≤ |a t| + |s t| := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hc₁ : Continuous fun θ : ℝ => Real.sqrt (1 + (a t - s t * Real.cos (2 * θ))) := by
      fun_prop
    have hc₂ : Continuous fun θ : ℝ => sqrtTaylor (a t - s t * Real.cos (2 * θ)) := by
      unfold sqrtTaylor
      fun_prop
    rw [← intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _)
      (hc₂.intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := (|a t| + |s t|) ^ 4)
      (f := fun θ => Real.sqrt (1 + (a t - s t * Real.cos (2 * θ))) -
        sqrtTaylor (a t - s t * Real.cos (2 * θ))) fun θ _ =>
      (abs_sqrt_sub_sqrtTaylor_le ((hw θ).trans ht)).trans
        (pow_le_pow_left₀ (abs_nonneg _) (hw θ) 4)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    rw [Real.norm_eq_abs ((|a t| + |s t|) ^ 4), abs_of_nonneg (by positivity),
      mul_comm (2 * Real.pi)]
    exact h
  -- The Taylor polynomial contributes `2π + (3π / 2) t² + O(t⁴)`.
  have ha22 : (fun t => a t ^ 2) =O[𝓝 0] (fun t => t ^ 4) :=
    (ha2.pow 2).congr_right fun t => by ring
  have ha3 : (fun t => a t ^ 3) =O[𝓝 0] (fun t => t ^ 4) :=
    ((ha2.pow 3).congr_right fun t => (pow_mul t 2 3).symm).trans
      (isLittleO_pow_pow (by norm_num)).isBigO
  have has : (fun t => a t * s t ^ 2) =O[𝓝 0] (fun t => t ^ 4) :=
    (ha2.mul hs2).congr_right fun t => by ring
  have hmain : (fun t => (∫ θ in (0 : ℝ)..2 * Real.pi,
      sqrtTaylor (a t - s t * Real.cos (2 * θ))) - 2 * Real.pi -
      3 * Real.pi / 2 * t ^ 2) =O[𝓝 0] (fun t => t ^ 4) := by
    refine ((((ha.const_mul_left Real.pi).add (ha22.const_mul_left (-(Real.pi / 4)))).add
      (ha3.const_mul_left (Real.pi / 8))).add ((hs.const_mul_left (-(Real.pi / 8))).add
      (has.const_mul_left (3 * Real.pi / 16)))).congr_left fun t => ?_
    rw [integral_sqrtTaylor]
    unfold sqrtTaylor
    ring
  refine (hrem.add hmain).congr_left fun t => ?_
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.sqrt (Real.exp (2 * t) * Real.sin θ ^ 2 + Real.exp (-2 * t) * Real.cos θ ^ 2) :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => Real.sqrt_nonneg _
  rw [deGiorgiPerimeter_ellipse, ENNReal.toReal_ofReal hnonneg]
  simp only [ellipse_radicand, a, s]
  ring

/-- The energy of an ellipse in terms of its perimeter and `cosh t`. -/
theorem bubbleFunctional_ellipse (We t : ℝ) :
    bubbleFunctional We (ellipse t) =
      (((deGiorgiPerimeter (ellipse t)).toReal - We * Real.pi * Real.log (Real.cosh t) : ℝ) :
        EReal) := by
  rw [bubbleFunctional_eq_real_of_finite _ We, logCapacity_ellipse,
    ENNReal.toReal_ofReal (Real.cosh_pos t).le]
  · rw [logCapacity_ellipse]
    exact ENNReal.ofReal_pos.mpr (Real.cosh_pos t)
  · rw [logCapacity_ellipse]
    exact ENNReal.ofReal_lt_top
  · rw [deGiorgiPerimeter_ellipse]
    exact ENNReal.ofReal_lt_top

/-- The energy expansion
`F(E_t) - F(E_0) = -(π / 2) (We - 3) t² + O(t⁴)` of Proposition 5.7. -/
theorem ellipse_energy_expansion (We : ℝ) :
    (fun t : ℝ => (bubbleFunctional We (ellipse t)).toReal -
      (bubbleFunctional We unitClosedDisk).toReal +
      Real.pi / 2 * (We - 3) * t ^ 2) =O[𝓝 0] (fun t => t ^ 4) := by
  refine (ellipse_perimeter_expansion.add
    (log_cosh_expansion.const_mul_left (-(We * Real.pi)))).congr_left fun t => ?_
  rw [bubbleFunctional_ellipse, bubbleFunctional_unitClosedDisk, EReal.toReal_coe,
    EReal.toReal_coe]
  ring

end RigidityBubbles
