module

public import RigidityBubbles.Conformal.BoundaryParseval
public import RigidityBubbles.Conformal.BoundaryPhase
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries

/-!
# Regularity of the logarithmic derivative up to the unit circle

The proof of Theorem 1.1 uses that the exterior conformal map is smooth up to the
unit circle. The paper takes this from the regularity theorem of Koch, Leoni and
Morini for the free boundary and from the Kellogg–Warschawski theorem. The proof of
the theorem needs two derivatives, and this module gives a direct argument for them.

Let `L` be the logarithm of `G (z) = Φ' (1 / z)` with Taylor coefficients `ℓₙ`. The
jump condition says that the derivative of the phase `θ = Im L` in the boundary
angle is a function `k` which depends in a Lipschitz way on `u = Re L`. Parseval's
identity for difference quotients gives first `∑ n² |ℓₙ|² < ∞` and then
`∑ n⁴ |ℓₙ|² < ∞`. Hence `∑ n |ℓₙ| < ∞`, and `z L' (z)` is continuous on the closed
disk (`rigidityEuler`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RigidityBubbles

/-- The multiplier of a rotation in the `n`-th coefficient is a point of the circle. -/
private theorem rotation_pow (h : ℝ) (n : ℕ) :
    hardyCirclePoint (-h) ^ n = Complex.exp (Complex.I * ((-(n * h) : ℝ) : ℂ)) := by
  rw [hardyCirclePoint, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem norm_rotation_pow_sub_one_le (h : ℝ) (n : ℕ) :
    ‖hardyCirclePoint (-h) ^ n - 1‖ ≤ n * |h| := by
  rw [rotation_pow]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, Nat.abs_cast]

private theorem tendsto_rotation_quotient (n : ℕ) :
    Tendsto (fun h : ℝ => ‖hardyCirclePoint (-h) ^ n - 1‖ ^ 2 / h ^ 2) (𝓝[≠] 0)
      (𝓝 ((n : ℝ) ^ 2)) := by
  have hd : HasDerivAt (fun h : ℝ => hardyCirclePoint (-h) ^ n) (-(n : ℂ) * Complex.I) 0 := by
    have h₀ : HasDerivAt (fun h : ℝ => Complex.exp ((h : ℂ) * (-(n : ℂ) * Complex.I)))
        (Complex.exp (((0 : ℝ) : ℂ) * (-(n : ℂ) * Complex.I)) *
          (1 * (-(n : ℂ) * Complex.I))) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _).cexp
    have he : (fun h : ℝ => hardyCirclePoint (-h) ^ n) =
        fun h : ℝ => Complex.exp ((h : ℂ) * (-(n : ℂ) * Complex.I)) := by
      funext h
      rw [rotation_pow]
      congr 1
      push_cast
      ring
    rw [he]
    simpa using h₀
  have h := (hd.tendsto_slope_zero.norm).pow 2
  rw [norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_I, mul_one] at h
  refine h.congr fun x => ?_
  rw [zero_add, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  simp [hardyCirclePoint, div_eq_inv_mul]

/-- Bounds for the squared differences under all small rotations give a bound with
the squared degree as weight. -/
private theorem summable_degree_sq {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) {m : ℝ → ℝ} {B : ℝ}
    (hm : Tendsto m (𝓝[≠] 0) (𝓝 B))
    (hs : ∀ h : ℝ, h ≠ 0 → ∀ N : ℕ,
      ∑ n ∈ Finset.range N, q n * ‖hardyCirclePoint (-h) ^ n - 1‖ ^ 2 ≤ m h * h ^ 2) :
    Summable (fun n : ℕ => (n : ℝ) ^ 2 * q n) ∧ ∑' n : ℕ, (n : ℝ) ^ 2 * q n ≤ B := by
  have hfin (N : ℕ) : ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * q n ≤ B := by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun n _ =>
      (tendsto_rotation_quotient n).mul_const (q n)) hm ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    have h2 : 0 < h ^ 2 := by positivity
    rw [← mul_le_mul_iff_of_pos_right h2, Finset.sum_mul]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (hs h hh N)
    field_simp
  have h0 (n : ℕ) : 0 ≤ (n : ℝ) ^ 2 * q n := mul_nonneg (sq_nonneg _) (hq n)
  exact ⟨summable_of_sum_range_le h0 hfin, Real.tsum_le_of_sum_range_le h0 hfin⟩

/-- Difference of a disk series and its rotation. -/
private theorem rotation_series {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : DiskSeries f a) (h : ℝ) :
    DiskSeries (fun z => f (hardyCirclePoint (-h) * z) - f z)
      (fun n => a n * (hardyCirclePoint (-h) ^ n - 1)) := by
  intro z hz
  have hz' : hardyCirclePoint (-h) * z ∈ unitDisk := by
    change ‖hardyCirclePoint (-h) * z‖ < 1
    rw [norm_mul, hardyCirclePoint, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hz
  exact ((ha _ hz').sub (ha z hz)).congr_fun fun n => by rw [mul_pow]; ring

private theorem rotation_continuousOn {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) (h : ℝ) :
    ContinuousOn (fun z => f (hardyCirclePoint (-h) * z) - f z)
      (Metric.closedBall (0 : ℂ) 1) := by
  refine (hf.comp (by fun_prop) fun z hz => ?_).sub hf
  rw [mem_closedBall_zero_iff, norm_mul, hardyCirclePoint, Complex.norm_exp_ofReal_mul_I,
    one_mul]
  exact mem_closedBall_zero_iff.1 hz

/-- Parseval's identity for the derivative of the boundary phase, as an inequality:
if the imaginary part of the boundary values has the bounded continuous derivative
`k`, then `∑ n² |aₙ|²` is at most twice the mean of `k²`. -/
theorem rigidity_phase_derivative_parseval {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : DiskSeries f a)
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) {k : ℝ → ℝ} {K : ℝ}
    (hK : ∀ t, |k t| ≤ K)
    (hd : ∀ t, HasDerivAt (fun t => (f (rigidityRadialPoint 1 t)).im) (k t) t) :
    Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖a n‖ ^ 2) ∧
      ∑' n : ℕ, (n : ℝ) ^ 2 * ‖a n‖ ^ 2 ≤ 2 * rigidityAngleMean fun t => k t ^ 2 := by
  let φ : ℝ → ℝ := fun t => (f (rigidityRadialPoint 1 t)).im
  have hφ : Continuous φ := Complex.continuous_im.comp (rigidity_boundary_continuous hf)
  have hlip (t h : ℝ) : |φ (t + h) - φ t| ≤ K * |h| := by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hK x) (mem_univ t) (mem_univ (t + h))
    simpa using this
  refine summable_degree_sq (fun n => sq_nonneg _)
    (m := fun h => 2 * rigidityAngleMean fun t => (h⁻¹ • (φ (t + h) - φ t)) ^ 2) ?_ ?_
  · refine Tendsto.const_mul 2 (Tendsto.div_const ?_ _)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K ^ 2)
      (Eventually.of_forall fun h => (((hφ.comp (continuous_add_const h)).sub hφ).const_smul
        h⁻¹ |>.pow 2).aestronglyMeasurable)
      ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards with t _
      have hh' : 0 < |h| := abs_pos.2 hh
      rw [Real.norm_eq_abs, abs_pow, smul_eq_mul, abs_mul, abs_inv]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [inv_mul_le_iff₀ hh', mul_comm]
      exact hlip t h
    · filter_upwards with t _ using ((hd t).tendsto_slope_zero).pow 2
  · intro h hh N
    have hp := rigidity_im_parseval (rotation_series ha h) (by simp)
      (rotation_continuousOn hf h)
    have hterm (n : ℕ) : ‖a n‖ ^ 2 * ‖hardyCirclePoint (-h) ^ n - 1‖ ^ 2 =
        ‖a n * (hardyCirclePoint (-h) ^ n - 1)‖ ^ 2 := by rw [norm_mul, mul_pow]
    simp only [hterm]
    refine (hp.summable.sum_le_tsum _ fun n _ => sq_nonneg _).trans_eq ?_
    rw [hp.tsum_eq, mul_assoc, mul_comm _ (h ^ 2), ← rigidityAngleMean_const_mul (h ^ 2)]
    congr 2
    funext t
    rw [← rigidityRadialPoint_one_add, Complex.sub_im, smul_eq_mul, mul_pow, inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hh)]

/-- If the derivative of the boundary phase `Im L` depends in a Lipschitz way on
`Re L`, then `∑ n |ℓₙ| < ∞`. -/
theorem rigidity_summable_degree {L : ℂ → ℂ} {l : ℕ → ℂ} (hl : DiskSeries L l)
    (hL : ContinuousOn L (Metric.closedBall (0 : ℂ) 1)) {k : ℝ → ℝ} {K C : ℝ}
    (hk : Continuous k) (hK : ∀ t, |k t| ≤ K)
    (hd : ∀ t, HasDerivAt (rigidityBoundaryPhase L) (k t) t)
    (hC : ∀ s t, |k s - k t| ≤
      C * |(L (rigidityRadialPoint 1 s)).re - (L (rigidityRadialPoint 1 t)).re|) :
    Summable fun n : ℕ => (n : ℝ) * ‖l n‖ := by
  obtain ⟨h₁, -⟩ := rigidity_phase_derivative_parseval hl hL hK hd
  set S := ∑' n : ℕ, (n : ℝ) ^ 2 * ‖l n‖ ^ 2
  have hLb := rigidity_boundary_continuous hL
  have h₂ : Summable fun n : ℕ => (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ‖l n‖ ^ 2) := by
    refine (summable_degree_sq (m := fun _ => C ^ 2 * S) (fun n => by positivity)
      tendsto_const_nhds fun h _ N => ?_).1
    -- The rotated difference has phase derivative `k (t + h) - k t`.
    have hrot := rotation_series hl h
    have hd' (t : ℝ) : HasDerivAt (fun t =>
        (L (hardyCirclePoint (-h) * rigidityRadialPoint 1 t) -
          L (rigidityRadialPoint 1 t)).im) (k (t + h) - k t) t := by
      have := ((hd (t + h)).comp_add_const t h).sub (hd t)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp [rigidityBoundaryPhase, rigidityRadialPoint_one_add]
    obtain ⟨hs, hle⟩ := rigidity_phase_derivative_parseval hrot (rotation_continuousOn hL h)
      (K := K + K) (fun t => (abs_sub _ _).trans (add_le_add (hK _) (hK _))) hd'
    have hre := rigidity_re_parseval hrot (by simp) (rotation_continuousOn hL h)
    have hterm (n : ℕ) : (n : ℝ) ^ 2 * ‖l n‖ ^ 2 * ‖hardyCirclePoint (-h) ^ n - 1‖ ^ 2 =
        (n : ℝ) ^ 2 * ‖l n * (hardyCirclePoint (-h) ^ n - 1)‖ ^ 2 := by
      rw [norm_mul, mul_pow, mul_assoc]
    simp only [hterm]
    have hc₁ : Continuous fun t => (k (t + h) - k t) ^ 2 := by fun_prop
    have hc₂ : Continuous fun t => (L (hardyCirclePoint (-h) * rigidityRadialPoint 1 t) -
        L (rigidityRadialPoint 1 t)).re ^ 2 := by
      simp only [← rigidityRadialPoint_one_add]
      exact (Complex.continuous_re.comp ((hLb.comp (continuous_add_const h)).sub hLb)).pow 2
    calc
      _ ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * ‖l n * (hardyCirclePoint (-h) ^ n - 1)‖ ^ 2 :=
        hs.sum_le_tsum _ fun n _ => by positivity
      _ ≤ 2 * rigidityAngleMean fun t => (k (t + h) - k t) ^ 2 := hle
      _ ≤ 2 * rigidityAngleMean fun t => C ^ 2 *
          (L (hardyCirclePoint (-h) * rigidityRadialPoint 1 t) -
            L (rigidityRadialPoint 1 t)).re ^ 2 := by
        refine mul_le_mul_of_nonneg_left (rigidityAngleMean_mono hc₁
          (continuous_const.mul hc₂) fun t => ?_) zero_le_two
        rw [← rigidityRadialPoint_one_add, Complex.sub_re, ← mul_pow, ← sq_abs,
          ← sq_abs (C * _), abs_mul C]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hC _ _).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))) 2
      _ = C ^ 2 * ∑' n : ℕ, ‖l n * (hardyCirclePoint (-h) ^ n - 1)‖ ^ 2 := by
        rw [rigidityAngleMean_const_mul, hre.tsum_eq]
        ring
      _ ≤ C ^ 2 * (S * h ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        rw [← tsum_mul_right]
        refine hre.summable.tsum_le_tsum (fun n => ?_) (h₁.mul_right _)
        rw [norm_mul, mul_pow, mul_right_comm, mul_comm (‖l n‖ ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs h, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_rotation_pow_sub_one_le h n) 2
      _ = C ^ 2 * S * h ^ 2 := by ring
  have h₃ : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h₃.add h₂)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h := two_mul_le_add_sq (1 / (n : ℝ)) ((n : ℝ) ^ 2 * ‖l n‖)
    have he : 1 / (n : ℝ) * ((n : ℝ) ^ 2 * ‖l n‖) = n * ‖l n‖ := by
      field_simp
    have h0 : 0 ≤ (n : ℝ) * ‖l n‖ := by positivity
    rw [mul_assoc, he, one_div_pow] at h
    rw [show (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ‖l n‖ ^ 2) = ((n : ℝ) ^ 2 * ‖l n‖) ^ 2 by ring]
    linarith

/-- The function `z L' (z)` on the closed disk, given by its Taylor series. -/
def rigidityEuler (l : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) * l n * z ^ n

section Euler

variable {L : ℂ → ℂ} {l : ℕ → ℂ}

private theorem euler_term_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖(n : ℂ) * l n * z ^ n‖ ≤ (n : ℝ) * ‖l n‖ := by
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)

theorem rigidityEuler_hasSum (hs : Summable fun n : ℕ => (n : ℝ) * ‖l n‖) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : HasSum (fun n : ℕ => (n : ℂ) * l n * z ^ n) (rigidityEuler l z) :=
  (Summable.of_norm_bounded hs (euler_term_bound hz)).hasSum

/-- `z L' (z)` is continuous on the closed disk. -/
theorem rigidityEuler_continuousOn (hs : Summable fun n : ℕ => (n : ℝ) * ‖l n‖) :
    ContinuousOn (rigidityEuler l) (Metric.closedBall (0 : ℂ) 1) :=
  continuousOn_tsum (fun n => by fun_prop) hs fun n z hz =>
    euler_term_bound (mem_closedBall_zero_iff.1 hz) n

theorem rigidityEuler_eq (hl : DiskSeries L l) {z : ℂ} (hz : z ∈ unitDisk) :
    rigidityEuler l z = z * deriv L z := by
  refine HasSum.tsum_eq ?_
  apply (hasSum_nat_add_iff' 1).mp
  convert (diskSeries_deriv hl z hz).mul_left z using 1
  · funext n
    simp only [pow_succ]
    ring
  · simp

/-- The Taylor series of `L` represents `L` on the closed disk. -/
theorem rigidity_series_closed (hl : DiskSeries L l)
    (hL : ContinuousOn L (Metric.closedBall (0 : ℂ) 1))
    (hs : Summable fun n : ℕ => (n : ℝ) * ‖l n‖) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => l n * z ^ n) (L z) := by
  have hs' : Summable fun n : ℕ => ‖l n‖ := by
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => ?_) ((summable_nat_add_iff 1).2 hs))
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    exact le_mul_of_one_le_left (norm_nonneg _) this
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
      ‖l n * w ^ n‖ ≤ ‖l n‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw))
  have hc : ContinuousOn (fun w => ∑' n : ℕ, l n * w ^ n) (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_tsum (fun n => by fun_prop) hs' hb
  have he : EqOn (fun w => ∑' n : ℕ, l n * w ^ n) L (Metric.closedBall (0 : ℂ) 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hc hL ⊢
    refine EqOn.of_subset_closure (fun w hw => (hl w ?_).tsum_eq) hc hL subset_closure
      subset_rfl
    exact mem_ball_zero_iff.1 hw
  have hz' := mem_closedBall_zero_iff.2 hz
  rw [← he hz']
  exact (Summable.of_norm_bounded hs' fun n => hb n z hz').hasSum

/-- The angular derivative of the boundary values of `L` on `z = e^{-it}` is
`-i z L' (z)`. -/
theorem rigidity_boundary_log_hasDerivAt (hl : DiskSeries L l)
    (hL : ContinuousOn L (Metric.closedBall (0 : ℂ) 1))
    (hs : Summable fun n : ℕ => (n : ℝ) * ‖l n‖) (t : ℝ) :
    HasDerivAt (fun t => L (rigidityRadialPoint 1 t))
      (-Complex.I * rigidityEuler l (rigidityRadialPoint 1 t)) t := by
  have hz (t : ℝ) := (norm_rigidityRadialPoint_one t).le
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (fun t => l n * rigidityRadialPoint 1 t ^ n)
      (-Complex.I * ((n : ℂ) * l n * rigidityRadialPoint 1 t ^ n)) t := by
    have he (t : ℝ) : rigidityRadialPoint 1 t ^ n =
        Complex.exp ((t : ℂ) * (-(n : ℂ) * Complex.I)) := by
      rw [rigidityRadialPoint_one, rotation_pow]
      congr 1
      push_cast
      ring
    simp only [he]
    refine (((hasDerivAt_id' t).ofReal_comp.mul_const _).cexp.const_mul (l n)).congr_deriv ?_
    push_cast
    ring
  have h := hasDerivAt_tsum hs hd (fun n t => by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact euler_term_bound (hz t) n) (rigidity_series_closed hl hL hs (hz 0)).summable t
  rw [tsum_mul_left] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (rigidity_series_closed hl hL hs (hz s)).tsum_eq.symm

end Euler

end RigidityBubbles
