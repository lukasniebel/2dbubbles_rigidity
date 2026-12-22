module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The Fourier multiplier `Λ`

The operator `Λ = (-∂ₜ²)^{1/2}` on `2π`-periodic functions, given by
(3.4) `eq:fourier-frac`: `Λ e^{ikt} = |k| e^{ikt}` for every integer `k`.

`fourierLambda f` is the series with the Fourier coefficients of `f` multiplied
by `|k|`. For boundary values of an analytic function `L (z) = ∑ ℓₙ zⁿ` on the
circle `z = e^{-it}` with `∑ n |ℓₙ| < ∞` it acts as
`Λ (Re L) = Re (z L' (z))` (`fourierLambda_re_series`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- The exponential `e^{ikt}`. -/
def angleMode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)

/-- The Fourier coefficient of a function on one period `[0, 2π]`. -/
def angleFourierCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (∫ s in (0 : ℝ)..(2 * Real.pi), f s * angleMode (-k) s) / (2 * Real.pi)

/-- The operator `Λ` of (3.4) `eq:fourier-frac` on `2π`-periodic functions. -/
def fourierLambda (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, ((|k| : ℤ) : ℂ) * (angleFourierCoeff f k * angleMode k t)

theorem norm_angleMode (k : ℤ) (t : ℝ) : ‖angleMode k t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_angleMode (k : ℤ) : Continuous (angleMode k) := by
  unfold angleMode
  fun_prop

theorem angleMode_mul (j k : ℤ) (t : ℝ) :
    angleMode j t * angleMode k t = angleMode (j + k) t := by
  simp only [angleMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Orthogonality of the exponentials. -/
theorem integral_angleMode (k : ℤ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), angleMode k s = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · simp [h, angleMode]
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero
    have he (s : ℝ) : angleMode k s = Complex.exp ((k : ℂ) * Complex.I * s) := by
      simp only [angleMode]
      congr 1
      push_cast
      ring
    simp only [he]
    rw [integral_exp_mul_complex hc]
    have hp : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        k * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- The coefficients of an absolutely convergent Fourier series are its Fourier
coefficients. -/
theorem angleFourierCoeff_of_series {c : ℤ → ℂ} (hc : Summable fun k => ‖c k‖) {f : ℝ → ℂ}
    (hf : ∀ t, HasSum (fun k => c k * angleMode k t) (f t)) (k : ℤ) :
    angleFourierCoeff f k = c k := by
  have h : HasSum (fun j => ∫ s in (0 : ℝ)..(2 * Real.pi), c j * angleMode (j - k) s)
      (∫ s in (0 : ℝ)..(2 * Real.pi), f s * angleMode (-k) s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => ‖c j‖)
      (fun j => (continuous_const.mul (continuous_angleMode _)).aestronglyMeasurable)
      (fun j => ?_) ?_ ?_ ?_
    · filter_upwards with s _
      rw [norm_mul, norm_angleMode, mul_one]
    · filter_upwards with s _ using hc
    · exact intervalIntegrable_const
    · filter_upwards with s _
      refine ((hf s).mul_right (angleMode (-k) s)).congr_fun fun j => ?_
      rw [mul_assoc, angleMode_mul, sub_eq_add_neg]
  have hs : HasSum (fun j => ∫ s in (0 : ℝ)..(2 * Real.pi), c j * angleMode (j - k) s)
      (c k * (2 * Real.pi)) := by
    refine (hasSum_ite_eq k (c k * (2 * Real.pi : ℂ))).congr_fun fun j => ?_
    rw [intervalIntegral.integral_const_mul, integral_angleMode]
    by_cases hj : j = k
    · simp [hj]
    · simp [hj, sub_eq_zero]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  rw [angleFourierCoeff, h.unique hs, mul_div_cancel_right₀ _ hpi]

/-- `Λ` multiplies the modes of an absolutely convergent Fourier series by the
absolute values of the frequencies. -/
theorem fourierLambda_of_series {c : ℤ → ℂ} (hc : Summable fun k => ‖c k‖) {f : ℝ → ℂ}
    (hf : ∀ t, HasSum (fun k => c k * angleMode k t) (f t)) (t : ℝ) :
    fourierLambda f t = ∑' k : ℤ, ((|k| : ℤ) : ℂ) * (c k * angleMode k t) := by
  simp only [fourierLambda, angleFourierCoeff_of_series hc hf]

/-- The defining relation (3.4) `eq:fourier-frac` of `Λ`. -/
theorem fourierLambda_angleMode (k : ℤ) (t : ℝ) :
    fourierLambda (angleMode k) t = ((|k| : ℤ) : ℂ) * angleMode k t := by
  have hs (s : ℝ) : HasSum (fun j => (if j = k then (1 : ℂ) else 0) * angleMode j s)
      (angleMode k s) := by
    refine (hasSum_ite_eq k (angleMode k s)).congr_fun fun j => ?_
    by_cases h : j = k <;> simp [h]
  rw [fourierLambda_of_series (c := fun j => if j = k then 1 else 0)
    (summable_of_ne_finset_zero (s := {k}) fun j hj => by simp_all) hs]
  rw [tsum_eq_single k fun j hj => by simp [hj]]
  simp

/-- Two-sided form of a series in the nonnegative powers of `e^{-it}`. -/
private theorem hasSum_int_of_neg {g : ℤ → ℂ} {a : ℂ} (h : HasSum (fun n : ℕ => g (-n)) a) :
    HasSum (fun k : ℤ => if k ≤ 0 then g k else 0) a := by
  have hinj : Function.Injective fun n : ℕ => (-(n : ℤ)) := fun m n h => by simpa using h
  refine (hinj.hasSum_iff fun k hk => ?_).1 (h.congr_fun fun n => by simp)
  split_ifs with hk0
  · exact absurd ⟨k.natAbs, by simp [abs_of_nonpos hk0]⟩ hk
  · rfl

/-- Two-sided form of a series in the nonnegative powers of `e^{it}`. -/
private theorem hasSum_int_of_nonneg {g : ℤ → ℂ} {a : ℂ} (h : HasSum (fun n : ℕ => g n) a) :
    HasSum (fun k : ℤ => if 0 ≤ k then g k else 0) a := by
  refine (Nat.cast_injective.hasSum_iff fun k hk => ?_).1 (h.congr_fun fun n => by simp)
  split_ifs with hk0
  · exact absurd ⟨k.natAbs, by simp [abs_of_nonneg hk0]⟩ hk
  · rfl

/-- `Λ` on the real part of the boundary values of an analytic function: for
`L (z) = ∑ ℓₙ zⁿ` with `∑ n |ℓₙ| < ∞` and `z = e^{-it}`,
`Λ (Re L) = Re (z L' (z))`. -/
theorem fourierLambda_re_series {l : ℕ → ℂ} (hl : Summable fun n : ℕ => (n : ℝ) * ‖l n‖)
    {f : ℝ → ℂ} (hf : ∀ t, HasSum (fun n : ℕ => l n * angleMode (-n) t) (f t))
    {g : ℝ → ℂ} (hg : ∀ t, HasSum (fun n : ℕ => (n : ℂ) * l n * angleMode (-n) t) (g t))
    (t : ℝ) :
    fourierLambda (fun s => ((f s).re : ℂ)) t = ((g t).re : ℂ) := by
  have hl' : Summable fun n : ℕ => ‖l n‖ := by
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => ?_) ((summable_nat_add_iff 1).2 hl))
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    exact le_mul_of_one_le_left (norm_nonneg _) this
  -- The two-sided coefficients of a real part.
  let c : (ℕ → ℂ) → ℤ → ℂ := fun a k =>
    ((if k ≤ 0 then a k.natAbs else 0) + (if 0 ≤ k then star (a k.natAbs) else 0)) / 2
  have hre {a : ℕ → ℂ} {F : ℂ} {s : ℝ} (h : HasSum (fun n : ℕ => a n * angleMode (-n) s) F) :
      HasSum (fun k => c a k * angleMode k s) ((F.re : ℝ) : ℂ) := by
    have h₁ := hasSum_int_of_neg (g := fun k => a k.natAbs * angleMode k s)
      (h.congr_fun fun n => by simp)
    have h₂ := hasSum_int_of_nonneg (g := fun k => star (a k.natAbs) * angleMode k s)
      ((h.star).congr_fun fun n => by
        have : star (angleMode (-n) s) = angleMode n s := by
          simp only [angleMode, Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp
        rw [star_mul', this]
        simp)
    have hsum := (h₁.add h₂).div_const 2
    have hval : (F + star F) / 2 = ((F.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    rw [hval] at hsum
    refine hsum.congr_fun fun k => ?_
    simp only [c]
    split_ifs <;> ring
  have hcs : Summable fun k => ‖c l k‖ := by
    have h₁ : Summable fun k : ℤ => ‖l k.natAbs‖ := by
      refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using hl'
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h₁
    simp only [c, norm_div, Complex.norm_two]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h0 := norm_nonneg (l k.natAbs)
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp <;> linarith
  rw [fourierLambda_of_series hcs (fun s => hre (hf s))]
  refine HasSum.tsum_eq ((hre (hg t)).congr_fun fun k => ?_)
  have hk : ((k.natAbs : ℕ) : ℂ) = ((|k| : ℤ) : ℂ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  simp only [c, star_mul', hk]
  have hs : star ((|k| : ℤ) : ℂ) = ((|k| : ℤ) : ℂ) := by simp
  rw [hs]
  split_ifs <;> ring

end RigidityBubbles
