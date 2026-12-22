module

public import RigidityBubbles.Analytic.CoefficientBasics
public import RigidityBubbles.Analytic.SquareRoot
public import RigidityBubbles.Analytic.HardyProduct
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Coefficient infrastructure for the Hardy–Bergman estimate. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace RigidityBubbles

/-- Equality in the finite quadratic mean bound makes a real sequence constant. -/
theorem real_sum_squares_eq_imp_constant (x : ℕ → ℝ) (n : ℕ)
    (h : (∑ i ∈ Finset.range (n + 1), x i) ^ 2 =
      ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), x i ^ 2) :
    ∀ j k, j ≤ n → k ≤ n → x j = x k := by
  let c : ℝ := (n : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hw : ∑ i ∈ Finset.range (n + 1), (1 / c : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, one_div]
    change c * c⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt hc)
  have hjensen := (Even.strictConvexOn_pow (n := 2) (by decide) (by decide)).eq_of_le_map_sum
    (t := Finset.range (n + 1)) (w := fun _ => 1 / c) (p := x)
    (by intros; positivity) hw (by simp)
  have he : (∑ i ∈ Finset.range (n + 1), (1 / c) • x i ^ 2) ≤
      (∑ i ∈ Finset.range (n + 1), (1 / c) • x i) ^ 2 := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
    have hc0 : c ≠ 0 := ne_of_gt hc
    dsimp [c] at h ⊢
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    nlinarith [h]
  intro j k hj hk
  exact hjensen he (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The finite complex quadratic mean inequality, with its equality case. -/
theorem complex_sum_squares_bound (x : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ Finset.range (n + 1), x i‖ ^ 2 ≤
        ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), ‖x i‖ ^ 2 ∧
    (‖∑ i ∈ Finset.range (n + 1), x i‖ ^ 2 =
        ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), ‖x i‖ ^ 2 →
      ∀ j k, j ≤ n → k ≤ n → x j = x k) := by
  have hr := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
    (f := fun i => (x i).re)
  have hi := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
    (f := fun i => (x i).im)
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at hr hi
  have hs : ‖∑ i ∈ Finset.range (n + 1), x i‖ ^ 2 =
      (∑ i ∈ Finset.range (n + 1), (x i).re) ^ 2 +
      (∑ i ∈ Finset.range (n + 1), (x i).im) ^ 2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two]
  have hm : (∑ i ∈ Finset.range (n + 1), ‖x i‖ ^ 2) =
      (∑ i ∈ Finset.range (n + 1), (x i).re ^ 2) +
      (∑ i ∈ Finset.range (n + 1), (x i).im ^ 2) := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]
  constructor
  · rw [hs, hm]; nlinarith
  · intro he j k hj hk
    rw [hs, hm] at he
    have her : (∑ i ∈ Finset.range (n + 1), (x i).re) ^ 2 =
        ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), (x i).re ^ 2 := by nlinarith
    have hei : (∑ i ∈ Finset.range (n + 1), (x i).im) ^ 2 =
        ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), (x i).im ^ 2 := by nlinarith
    apply Complex.ext
    · exact real_sum_squares_eq_imp_constant (fun i => (x i).re) n her j k hj hk
    · exact real_sum_squares_eq_imp_constant (fun i => (x i).im) n hei j k hj hk

/-- Cauchy–Schwarz on one antidiagonal, with its equality case. -/
theorem convolution_degree_bound (a b : ℕ → ℂ) (n : ℕ) :
    ENNReal.ofReal (‖diskConvolution a b n‖ ^ 2 / ((n : ℝ) + 1)) ≤
      convolutionDegreeMass a b n ∧
    (ENNReal.ofReal (‖diskConvolution a b n‖ ^ 2 / ((n : ℝ) + 1)) =
      convolutionDegreeMass a b n →
      ∀ j k : ℕ, j ≤ n → k ≤ n → a j * b (n - j) = a k * b (n - k)) := by
  let x : ℕ → ℂ := fun j => a j * b (n - j)
  have hc : 0 < (n : ℝ) + 1 := by positivity
  have hmass : convolutionDegreeMass a b n =
      ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), ‖x j‖ ^ 2) := by
    simp only [convolutionDegreeMass, x]
    symm
    exact ENNReal.ofReal_sum_of_nonneg (by intros; positivity)
  have hb := complex_sum_squares_bound x n
  have hdiv : ‖diskConvolution a b n‖ ^ 2 / ((n : ℝ) + 1) ≤
      ∑ j ∈ Finset.range (n + 1), ‖x j‖ ^ 2 := by
    apply (div_le_iff₀ hc).2
    simpa [diskConvolution, x, mul_comm] using hb.1
  constructor
  · rw [hmass]
    exact ENNReal.ofReal_le_ofReal hdiv
  · intro he j k hj hk
    rw [hmass] at he
    have hre := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hre
    have hsq : ‖∑ i ∈ Finset.range (n + 1), x i‖ ^ 2 =
        ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), ‖x i‖ ^ 2 := by
      have := (div_eq_iff (ne_of_gt hc)).1 hre
      simpa [diskConvolution, x, mul_comm] using this
    exact hb.2 hsq j k hj hk

/-- Regroup the product of the two coefficient energies by total degree. -/
theorem tsum_convolutionDegreeMass (a b : ℕ → ℂ) :
    (∑' n, convolutionDegreeMass a b n) = coeffSqSum a * coeffSqSum b := by
  let f : ℕ → ENNReal := fun n => ENNReal.ofReal (‖a n‖ ^ 2)
  let g : ℕ → ENNReal := fun n => ENNReal.ofReal (‖b n‖ ^ 2)
  have hdegree (n : ℕ) : convolutionDegreeMass a b n =
      ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    unfold convolutionDegreeMass
    apply Finset.sum_congr rfl
    intro k hk
    simp only [f, g, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  calc
    (∑' n, convolutionDegreeMass a b n) =
        ∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
          exact tsum_congr hdegree
    _ = ∑' n, ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2 := by
          apply tsum_congr
          intro n
          exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n).symm
    _ = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
          rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
            (_ : ℕ × ℕ → ENNReal), tsum_sigma']
          congr 1
          funext n
          rw [tsum_fintype]
          change (∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2) =
            ∑ ij : (Finset.antidiagonal n), f ij.1.1 * g ij.1.2
          exact (Finset.sum_coe_sort (Finset.antidiagonal n)
            (fun ij : ℕ × ℕ => f ij.1 * g ij.2)).symm
    _ = coeffSqSum a * coeffSqSum b := by
          rw [tsum_prod' (f := fun p : ℕ × ℕ => f p.1 * g p.2)]
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right]
          rfl

/-- Summing the degreewise inequalities gives the sharp product bound. -/
theorem weightedCoeffSqSum_convolution_le (a b : ℕ → ℂ) :
    weightedCoeffSqSum (diskConvolution a b) ≤ coeffSqSum a * coeffSqSum b := by
  rw [← tsum_convolutionDegreeMass a b]
  exact tsum_le_tsum (fun n => (convolution_degree_bound a b n).1)

/-- Equality of finite sums of nonnegative ordered terms forces termwise equality. -/
theorem eq_terms_of_tsum_eq_of_le {u v : ℕ → ENNReal}
    (hle : ∀ n, u n ≤ v n) (hfin : (∑' n, v n) < ⊤)
    (heq : (∑' n, u n) = ∑' n, v n) : ∀ n, u n = v n := by
  have hu : (∑' n, u n) ≠ ⊤ := by
    rw [heq]
    exact ne_of_lt hfin
  have hzero : (∑' n, (v n - u n)) = 0 := by
    rw [ENNReal.tsum_sub hu hle, heq, tsub_self]
  intro n
  exact le_antisymm (hle n) (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hzero n))

/-- Two nonzero sequences whose products are constant along every antidiagonal are
geometric with a common ratio and nonzero first terms. -/
theorem geometric_of_const_antidiagonal {a b : ℕ → ℂ}
    (ha : ∃ n, a n ≠ 0) (hb : ∃ n, b n ≠ 0)
    (hdiag : ∀ n j k : ℕ, j ≤ n → k ≤ n → a j * b (n - j) = a k * b (n - k)) :
    a 0 ≠ 0 ∧ b 0 ≠ 0 ∧
      ∃ r : ℂ, (∀ n, a n = a 0 * r ^ n) ∧ ∀ n, b n = b 0 * r ^ n := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have hpq : a p * b q ≠ 0 := mul_ne_zero hp hq
  have h0 : a 0 * b (p + q) ≠ 0 := by
    have h := hdiag (p + q) p 0 (Nat.le_add_right p q) (Nat.zero_le _)
    rw [Nat.add_sub_cancel_left, Nat.sub_zero] at h
    rwa [← h]
  have h1 : a (p + q) * b 0 ≠ 0 := by
    have h := hdiag (p + q) p (p + q) (Nat.le_add_right p q) le_rfl
    rw [Nat.add_sub_cancel_left, Nat.sub_self] at h
    rwa [← h]
  have ha0 : a 0 ≠ 0 := left_ne_zero_of_mul h0
  have hb0 : b 0 ≠ 0 := right_ne_zero_of_mul h1
  have hratio : a 0 * b 1 = a 1 * b 0 := by
    simpa using hdiag 1 0 1 (Nat.zero_le 1) le_rfl
  refine ⟨ha0, hb0, a 1 / a 0, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h := hdiag (n + 1) (n + 1) n le_rfl (Nat.le_succ n)
        rw [Nat.sub_self, Nat.add_sub_cancel_left] at h
        apply mul_right_cancel₀ hb0
        rw [h, ih, pow_succ]
        field_simp
        linear_combination (a 1 / a 0) ^ n * hratio
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h := hdiag (n + 1) 0 1 (Nat.zero_le _) (Nat.succ_le_succ (Nat.zero_le n))
        rw [Nat.sub_zero, Nat.add_sub_cancel] at h
        apply mul_left_cancel₀ ha0
        rw [h, ih, pow_succ]
        field_simp

/-- A geometric sequence with nonzero first term and finite energy has ratio of
modulus below one. -/
theorem norm_lt_one_of_geometric_coeffSqSum {a : ℕ → ℂ} {r : ℂ} (ha0 : a 0 ≠ 0)
    (har : ∀ n, a n = a 0 * r ^ n) (ha : coeffSqSum a < ⊤) : ‖r‖ < 1 := by
  by_contra hr
  have hr1 : 1 ≤ ‖r‖ := not_lt.mp hr
  have hc : 0 < ENNReal.ofReal (‖a 0‖ ^ 2) :=
    ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr ha0) 2)
  have hle : (∑' _ : ℕ, ENNReal.ofReal (‖a 0‖ ^ 2)) ≤ coeffSqSum a := by
    refine tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
    rw [har n, norm_mul, norm_pow, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hr1))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hc.ne'] at hle
  exact absurd (hle.trans_lt ha) (lt_irrefl _)

/-- Equality in the product estimate for two nonzero sequences of finite energy
makes both geometric with a common ratio in the open unit disk. -/
theorem weightedCoeffSqSum_convolution_eq_geometric {a b : ℕ → ℂ}
    (ha0 : ∃ n, a n ≠ 0) (hb0 : ∃ n, b n ≠ 0)
    (ha : coeffSqSum a < ⊤) (hb : coeffSqSum b < ⊤)
    (heq : weightedCoeffSqSum (diskConvolution a b) = coeffSqSum a * coeffSqSum b) :
    a 0 ≠ 0 ∧ b 0 ≠ 0 ∧
      ∃ r : ℂ, ‖r‖ < 1 ∧ (∀ n, a n = a 0 * r ^ n) ∧ ∀ n, b n = b 0 * r ^ n := by
  have hm : (∑' n, convolutionDegreeMass a b n) < ⊤ := by
    rw [tsum_convolutionDegreeMass]
    exact ENNReal.mul_lt_top ha hb
  have hs : weightedCoeffSqSum (diskConvolution a b) =
      ∑' n, convolutionDegreeMass a b n := by
    rwa [tsum_convolutionDegreeMass]
  have hterms := eq_terms_of_tsum_eq_of_le
    (fun n => (convolution_degree_bound a b n).1) hm hs
  obtain ⟨ha', hb', r, har, hbr⟩ := geometric_of_const_antidiagonal ha0 hb0
    (fun n => (convolution_degree_bound a b n).2 (hterms n))
  exact ⟨ha', hb', r, norm_lt_one_of_geometric_coeffSqSum ha' har ha, har, hbr⟩

end RigidityBubbles
