module

public import RigidityBubbles.Branches.BranchArea

/-! # Explicit pressure in the Crowdy–Wegmann boundary law

Write `A = (m+1)b`, `B = (m-1)b`, and `N,D` for the squared moduli
of the numerator and denominator in the derivative factor. The relation
`(m-1)N + (m+1)D = 2m(1+AB)` cancels the angle dependence of the jump.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace RigidityBubbles

/-- Numerator parameter in the square factor of the spatial derivative. -/
def cwA (m : ℕ) (b : ℝ) := ((m : ℝ) + 1) * b

/-- Denominator parameter in the square factor of the spatial derivative. -/
def cwB (m : ℕ) (b : ℝ) := ((m : ℝ) - 1) * b

/-- Squared numerator modulus on the circle. -/
def cwN (m : ℕ) (b : ℝ) (z : ℂ) := ‖z ^ m - ↑(cwA m b)‖ ^ 2

/-- Squared denominator modulus on the circle. -/
def cwD (m : ℕ) (b : ℝ) (z : ℂ) := ‖z ^ m + ↑(cwB m b)‖ ^ 2

/-- Positive dilation of the original rational map. -/
def cwScale (m : ℕ) (b : ℝ) := (Real.sqrt (branchArea m b))⁻¹

/-- The pressure is scaled inversely to the dilation. -/
def cwPressure (m : ℕ) (b : ℝ) :=
  -((m : ℝ) - 1) * (1 - (cwB m b)^2) / (2 * (1 + cwA m b * cwB m b) * cwScale m b)

/-- The scale is positive below the threshold. -/
theorem cwScale_pos (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) : 0 < cwScale m b :=
  inv_pos.mpr (Real.sqrt_pos.mpr (branchArea_pos m hm b hb ht))

/-- Both factors are nonzero by the pre-pinch derivative formula. -/
private theorem cw_factor_ne (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) {z : ℂ} (hz : ‖z‖ = 1) :
    z ^ m - ↑(cwA m b) ≠ 0 ∧ z ^ m + ↑(cwB m b) ≠ 0 := by
  have h := crowdyWegmann_deriv_ne_zero_of_lt_reciprocal m hm hb
    (ht.trans (branchThreshold_bounds m hm).2) hz.ge
  rw [(crowdyWegmann_hasDerivAt_factor m hm b hb (branch_small m hm b hb ht) hz.ge).deriv]
    at h
  simp only [cwA, cwB, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast]
  constructor <;> intro he <;> simp [he] at h

/-- Neither squared modulus vanishes on the unit circle before pinching. -/
theorem cw_moduli_pos (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) {z : ℂ} (hz : ‖z‖ = 1) :
    0 < cwN m b z ∧ 0 < cwD m b z := by
  obtain ⟨hn, hd⟩ := cw_factor_ne m hm b hb ht hz
  exact ⟨pow_pos (norm_pos_iff.mpr hn) _, pow_pos (norm_pos_iff.mpr hd) _⟩

/-- The mixed real parts in the two squared norms cancel. -/
theorem cw_moduli_affine (m : ℕ) (b : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((m : ℝ) - 1) * cwN m b z + ((m : ℝ) + 1) * cwD m b z =
      2 * m * (1 + cwA m b * cwB m b) := by
  have hsq : (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_pow, hz, one_pow, one_pow]
  simp only [cwN, cwD, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    cwA, cwB]
  linear_combination 2 * (m : ℝ) * hsq

/-- The derivative factorisation on an open neighbourhood, so it may be differentiated. -/
theorem cw_deriv_near (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ᶠ w in 𝓝 z, deriv (normalisedBranchMap m b) w =
      ↑(cwScale m b) * ((w ^ m - ↑(cwA m b)) / (w ^ m + ↑(cwB m b)))^2 := by
  have hd := (cw_factor_ne m hm b hb ht hz).2
  have h₁ := ((normalisedBranchMap_cwRegular m hm b hb ht).analytic z hz.ge).deriv
  have h₂ : AnalyticAt ℂ (fun w : ℂ =>
      ↑(cwScale m b) * ((w ^ m - ↑(cwA m b)) / (w ^ m + ↑(cwB m b)))^2) z := by
    apply AnalyticAt.fun_mul analyticAt_const
    apply AnalyticAt.fun_pow
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) hd
  apply (h₁.frequently_eq_iff_eventually_eq h₂).mp
  rw [frequently_nhdsWithin_iff]
  have hcl : z ∈ closure (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [closure_compl, interior_closedBall']
    simp [Metric.mem_ball, hz]
  apply (mem_closure_iff_frequently.mp hcl).mono
  intro w hw
  have hw' : 1 < ‖w‖ := by simpa [Metric.mem_closedBall] using hw
  refine ⟨?_, ?_⟩
  · have hf := crowdyWegmann_hasDerivAt_factor m hm b hb (branch_small m hm b hb ht) hw'.le
    have hderiv := (hf.const_smul (cwScale m b)).deriv
    rw [Complex.real_smul] at hderiv
    simpa only [cwA, cwB, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast] using! hderiv
  · intro he
    change w = z at he
    exact (ne_of_gt hw') (he ▸ hz)

/-- The scale times the quotient of squared moduli is the angular speed. -/
theorem cw_deriv_norm (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖deriv (normalisedBranchMap m b) z‖ = cwScale m b * cwN m b z / cwD m b z := by
  have hc : 0 ≤ cwScale m b := by unfold cwScale; positivity
  rw [(cw_deriv_near m hm b hb ht hz).self_of_nhds, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc, norm_pow, norm_div, div_pow, ← mul_div_assoc]
  rfl

/-- Differentiate the squared factor logarithmically and split into simple fractions. -/
theorem cw_log_deriv (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) {z : ℂ} (hz : ‖z‖ = 1) :
    z * deriv (deriv (normalisedBranchMap m b)) z / deriv (normalisedBranchMap m b) z =
      2 * m * (↑(cwA m b) / (z^m - ↑(cwA m b)) + ↑(cwB m b) / (z^m + ↑(cwB m b))) := by
  obtain ⟨hn, hd⟩ := cw_factor_ne m hm b hb ht hz
  have hnear := cw_deriv_near m hm b hb ht hz
  have hscale : (cwScale m b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cwScale_pos m hm b hb ht).ne'
  have hpow := hasDerivAt_pow m z
  have hquot := (hpow.sub_const (cwA m b : ℂ)).fun_div (hpow.add_const (cwB m b : ℂ)) hd
  have hdiff := ((hquot.fun_pow 2).const_mul (cwScale m b : ℂ)).congr_of_eventuallyEq
    (show deriv (normalisedBranchMap m b) =ᶠ[𝓝 z] _ from hnear)
  rw [hdiff.deriv, hnear.self_of_nhds]
  have hp : z ^ (m - 1) * z = z ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  norm_num
  field_simp
  linear_combination (m : ℂ) * ((cwA m b : ℂ) + ↑(cwB m b)) * hp

/-- A real part on the unit circle is a shifted Poisson kernel. -/
theorem cw_fraction_re (a : ℝ) {x : ℂ} (hx : ‖x‖ = 1) (hne : x - ↑a ≠ 0) :
    2 * ((a : ℂ) / (x - ↑a)).re = (1 - a^2) / ‖x - ↑a‖^2 - 1 := by
  have hn : ‖x - ↑a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  have hs : ‖x - ↑a‖ ^ 2 = 1 - 2 * a * x.re + a^2 := by
    have hx' : x.re * x.re + x.im * x.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hx, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination hx'
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, add_zero, Complex.sub_re, Complex.ofReal_re]
  field_simp
  linear_combination hs

/-- The real part of the logarithmic derivative gives the curvature in terms of `N,D`. -/
theorem cw_curvature_formula (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) {z : ℂ} (hz : ‖z‖ = 1) :
    cwCurvature (normalisedBranchMap m b) z =
      (1 + m * ((1 - cwA m b ^ 2) / cwN m b z - (1 - cwB m b ^ 2) / cwD m b z)) /
        (cwScale m b * cwN m b z / cwD m b z) := by
  obtain ⟨hn, hd⟩ := cw_factor_ne m hm b hb ht hz
  have hp : ‖z ^ m‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hn' := cw_fraction_re (cwA m b) hp hn
  have hd' : 2 * ((cwB m b : ℂ) / (z ^ m + ↑(cwB m b))).re =
      1 - (1 - cwB m b ^ 2) / cwD m b z := by
    have h := cw_fraction_re (-(cwB m b)) hp (by simpa using hd)
    simp only [Complex.ofReal_neg, sub_neg_eq_add, neg_div, Complex.neg_re, neg_sq] at h
    unfold cwD
    linear_combination -h
  unfold cwCurvature cwTurn
  rw [Complex.div_ofReal_re, cw_deriv_norm m hm b hb ht hz, cw_log_deriv m hm b hb ht hz]
  congr 1
  have hu (w : ℂ) : (2 * (m : ℂ) * w).re = 2 * (m : ℝ) * w.re := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [Complex.add_re, Complex.one_re, hu, Complex.add_re]
  unfold cwN
  linear_combination (m : ℝ) * hn' + (m : ℝ) * hd'

/-- Cancellation of the two angular terms after clearing the positive denominators. -/
theorem cw_jump_real (x A B c N D : ℝ) (hc : 0 < c) (hn : 0 < N) (hd : 0 < D)
    (hk : 0 < 1 + A * B) (hab : (x + 1) * B = (x - 1) * A)
    (hline : (x - 1) * N + (x + 1) * D = 2 * x * (1 + A * B)) :
    (1 + x * ((1 - A ^ 2) / N - (1 - B ^ 2) / D)) / (c * N / D) -
      ((x + 1) * ((1 - A ^ 2) / (1 + A * B)) * c) / 2 * ((c * N / D)⁻¹)^2 =
      -(x - 1) * (1 - B ^ 2) / (2 * (1 + A * B) * c) := by
  field_simp
  linear_combination ((1 - B^2) * N - (1 - A^2) * D) * hline +
    N * D * (A + B) * hab

/-- The normalized Weber number has the jump-law scaling factor. -/
theorem cw_weber_formula (m : ℕ) (b : ℝ) :
    branchWeber m b =
      ((m : ℝ) + 1) * ((1 - cwA m b ^ 2) / (1 + cwA m b * cwB m b)) * cwScale m b := by
  unfold branchWeber cwScale cwA cwB
  simp only [div_eq_mul_inv]
  ring

/-- The Weber number is positive for every parameter below the threshold. -/
theorem branchWeber_pos (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) : 0 < branchWeber m b := by
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : cwA m b < 1 := by
    have h := ht.trans (branchThreshold_bounds m hm).2
    rw [lt_div_iff₀ (by positivity)] at h
    unfold cwA
    linarith
  have hA0 : 0 ≤ cwA m b := by unfold cwA; positivity
  have hB0 : 0 ≤ cwB m b := mul_nonneg (by linarith) hb
  have h1 : 0 < 1 - cwA m b ^ 2 := by nlinarith
  rw [cw_weber_formula]
  have := cwScale_pos m hm b hb ht
  positivity

/-- The pointwise boundary jump law with an explicit constant, in the sign convention
of the free-boundary model. -/
theorem cw_jump (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) {z : ℂ} (hz : ‖z‖ = 1) :
    cwCurvature (normalisedBranchMap m b) z -
      branchWeber m b / 2 * (‖deriv (normalisedBranchMap m b) z‖⁻¹)^2 = cwPressure m b := by
  obtain ⟨hn, hd⟩ := cw_moduli_pos m hm b hb ht hz
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < 1 + cwA m b * cwB m b := by
    have h₁ : 0 ≤ (m : ℝ) - 1 := by linarith
    unfold cwA cwB
    positivity
  rw [cw_curvature_formula m hm b hb ht hz, cw_deriv_norm m hm b hb ht hz,
    cw_weber_formula]
  exact cw_jump_real _ _ _ _ _ _ (cwScale_pos m hm b hb ht) hn hd hk
    (by unfold cwA cwB; ring) (cw_moduli_affine m b hz)

end RigidityBubbles
