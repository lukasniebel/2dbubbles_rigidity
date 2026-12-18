module

public import RigidityBubbles.Conformal.RigidityEnergy
public import RigidityBubbles.Analytic.Convolution
public import RigidityBubbles.Conformal.AffineExterior
public import RigidityBubbles.Analytic.Series
public import RigidityBubbles.Geometry.JordanFill
public import RigidityBubbles.Main
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The squared-speed gap and the Hardy estimate

This module supplies the coefficient gap estimate for `thm:globalWe3`
(Theorem 1.1).
Subtracting the normalized omitted area from the squared boundary speed
gives a positive weighted Laurent coefficient sum. The analytic square
root turns this into an estimate on a sequence and its self-convolution.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators Topology

namespace RigidityBubbles

/-- Filling in the boundary does not change the normalized area. -/
theorem rigidity_filled_area (b : BubbleSolution) :
    (volume (closure b.domain.interior)).toReal = Real.pi := by
  have hzero : volume (frontier b.domain.interior) = 0 :=
    planar_volume_zero_of_finite_length _ b.domain.frontier_rectifiable.2
  rw [measure_closure_of_null_frontier hzero]
  simpa [planarArea, ENNReal.toReal_ofReal Real.pi_pos.le] using
    congrArg ENNReal.toReal b.area

/-- The difference between the squared-speed mean and the normalized area. -/
def rigiditySquaredSpeedGap {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
    (tr : RigidityExteriorTrace D F) : ℝ :=
  rigidityAngleMean (fun t => (rigidityBoundarySpeed tr t)^2) - 1

/-- The summand in the squared-speed gap in terms of a Laurent coefficient. -/
def rigidityLaurentGapTerm {E : Set ℂ} (F : ExteriorMap E) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * F.c ^ 2 * ‖F.β (n + 1)‖ ^ 2

/-- Subtract the normalized exterior area identity from ordinary Parseval for
the boundary speed to get the positive Laurent sum. -/
theorem rigidity_gap_laurent_sum {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F)
    (harea : (volume (closure D.interior)).toReal = Real.pi)
    (hParseval : HasSum (fun n => ‖(F.c : ℂ) * exteriorDerivativeCoeff F n‖ ^ 2)
      (rigidityAngleMean (fun t => (rigidityBoundarySpeed tr t)^2))) :
    HasSum (rigidityLaurentGapTerm F) (rigiditySquaredSpeedGap tr) := by
  obtain ⟨_, hs, hareaEq⟩ := exterior_area (closure D.interior)
    D.filled_rectifiable_closure F
  rw [harea] at hareaEq
  have harea' : 1 = F.c ^ 2 *
      (1 - ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖F.β (k + 1)‖ ^ 2) := by
    apply mul_left_cancel₀ (ne_of_gt Real.pi_pos)
    simpa [mul_assoc] using hareaEq
  have hs' : HasSum (fun k : ℕ => F.c ^ 2 *
      (((k + 1 : ℕ) : ℝ) * ‖F.β (k + 1)‖ ^ 2)) (F.c ^ 2 - 1) := by
    have h := hs.hasSum.mul_left (F.c ^ 2)
    convert h using 1
    nlinarith [harea']
  have ht := (hasSum_nat_add_iff' 2).2 hParseval
  have ht' : HasSum (fun k : ℕ => ‖(F.c : ℂ) * exteriorDerivativeCoeff F (k + 2)‖ ^ 2)
      (rigidityAngleMean (fun t => (rigidityBoundarySpeed tr t)^2) - F.c ^ 2) := by
    simpa [Finset.sum_range_succ, exteriorDerivativeCoeff, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos F.positive] using ht
  have h := ht'.add hs'
  convert h using 1
  · funext k
    simp only [rigidityLaurentGapTerm, exteriorDerivativeCoeff, norm_mul, norm_neg,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos F.positive,
      mul_pow]
    push_cast
    ring
  · simp only [rigiditySquaredSpeedGap]
    ring


/-- A noncircular boundary has at least one nonzero negative Laurent
coefficient, so its squared-speed gap is positive. -/
theorem rigidity_gap_positive {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} {tr : RigidityExteriorTrace D F}
    (hnc : ¬ IsCircle (range D.curve))
    (hgap : HasSum (rigidityLaurentGapTerm F) (rigiditySquaredSpeedGap tr)) :
    0 < rigiditySquaredSpeedGap tr := by
  have hnonneg : ∀ n, 0 ≤ rigidityLaurentGapTerm F n := by
    intro n
    unfold rigidityLaurentGapTerm
    positivity
  have hgap_nonneg : 0 ≤ rigiditySquaredSpeedGap tr := hgap.nonneg hnonneg
  by_contra hnpos
  have hgap_zero : rigiditySquaredSpeedGap tr = 0 := by linarith
  have hterm : ∀ n, rigidityLaurentGapTerm F n = 0 := by
    intro n
    have hle := hgap.summable.le_tsum n (fun j _ => hnonneg j)
    rw [hgap.tsum_eq, hgap_zero] at hle
    exact le_antisymm hle (hnonneg n)
  have hβ : ∀ n, F.β (n + 1) = 0 := by
    intro n
    have hc := F.positive
    have hp : 0 < ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * F.c ^ 2 := by
      positivity
    have hz : ‖F.β (n + 1)‖ ^ 2 = 0 := by
      have ht := hterm n
      unfold rigidityLaurentGapTerm at ht
      exact (mul_eq_zero.mp ht).resolve_left hp.ne'
    have hn : ‖F.β (n + 1)‖ = 0 := by nlinarith [norm_nonneg (F.β (n + 1))]
    exact norm_eq_zero.mp hn
  have hfilled := F.closedBall_of_coeff_zero hβ
  have hfront : frontier (closure D.interior) = frontier D.interior := by
    change closure (closure D.interior) \ _root_.interior (closure D.interior) =
      closure D.interior \ _root_.interior D.interior
    rw [closure_closure, D.interior_closure_eq, D.interior_open.interior_eq]
  have hcircle : IsCircle (range D.curve) := by
    refine ⟨(F.c : ℂ) * F.β 0, F.c, F.positive, ?_⟩
    rw [← D.boundary_eq, ← hfront]
    exact (congrArg frontier hfilled).trans (frontier_closedBall _ F.positive.ne')
  exact hnc hcircle

/-- The gap summand at degree `n + 2` in terms of the square-root coefficients. -/
def rigidityConvolutionGapTerm (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * ‖diskConvolution a a (n + 2)‖ ^ 2

/-- A disk series has unique coefficients. -/
theorem rigidity_diskSeries_unique {f : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : DiskSeries f a) (hb : DiskSeries f b) : ∀ n, a n = b n := by
  intro n
  induction n generalizing f a b with
  | zero =>
      have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
      have hsa : HasSum (fun k : ℕ => a k * (0 : ℂ) ^ k) (a 0) := by
        convert hasSum_single 0 (fun k hk => ?_) using 1
        · simp
        · simp [zero_pow hk]
      have hsb : HasSum (fun k : ℕ => b k * (0 : ℂ) ^ k) (b 0) := by
        convert hasSum_single 0 (fun k hk => ?_) using 1
        · simp
        · simp [zero_pow hk]
      exact ((ha 0 h0).unique hsa).symm.trans ((hb 0 h0).unique hsb)
  | succ n ih =>
      have he := ih (diskSeries_deriv ha) (diskSeries_deriv hb)
      have hn : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_succ n))
      exact mul_left_cancel₀ hn he

/-- Comparing the Cauchy product of the analytic square root to the
reciprocal derivative identifies each gap summand. -/
theorem rigidity_gap_term_eq_convolution {D : JordanInterior}
    {F : ExteriorMap (closure D.interior)} (tr : RigidityExteriorTrace D F)
    {L : ℂ → ℂ} {a : ℕ → ℂ}
    (hG : DiskSeries tr.G (fun n => (F.c : ℂ) * exteriorDerivativeCoeff F n))
    (ha : DiskSeries (fun z => Complex.exp (L z / 2)) a)
    (hexp : EqOn (fun z => Complex.exp (L z)) tr.G (Metric.closedBall (0 : ℂ) 1))
    (n : ℕ) :
    rigidityLaurentGapTerm F n = rigidityConvolutionGapTerm a n := by
  have hneg : DiskSeries (fun z => -tr.G z) (fun k => -diskConvolution a a k) := by
    apply diskSeries_neg_product ha ha
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      change ‖z‖ < 1 at hz
      simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hz
    dsimp only
    rw [← hexp hz', ← Complex.exp_add]
    congr 2
    ring_nf
  have hprod : DiskSeries tr.G (diskConvolution a a) := by
    intro z hz
    simpa using (hneg z hz).neg
  have hcoeff := rigidity_diskSeries_unique hprod hG (n + 2)
  unfold rigidityLaurentGapTerm rigidityConvolutionGapTerm
  rw [hcoeff]
  simp only [exteriorDerivativeCoeff, norm_mul, norm_neg, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos F.positive, mul_pow]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp


/-- The doubled degree-weighted squared products on the antidiagonal of
degree `n + 2`. -/
def rigidityGapMajorant (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  2 * ((n + 2 : ℕ) : ℝ) *
    ∑ j ∈ Finset.range (n + 3), ‖a j‖ ^ 2 * ‖a (n + 2 - j)‖ ^ 2

/-- One vanishing linear coefficient removes a term in every degree under
consideration, giving the finite Cauchy–Schwarz bound for the gap. -/
theorem rigidity_gap_term_le (a : ℕ → ℂ) (ha1 : a 1 = 0) (n : ℕ) :
    rigidityConvolutionGapTerm a n ≤ rigidityGapMajorant a n := by
  let s := (Finset.range (n + 3)).erase 1
  let x : ℕ → ℂ := fun j => a j * a (n + 2 - j)
  have hmem : 1 ∈ Finset.range (n + 3) := by simp
  have hcard : s.card = n + 2 := by
    simp [s, Finset.card_erase_of_mem hmem]
  have hx : x 1 = 0 := by simp [x, ha1]
  have hr := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (x i).re)
  have hi := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (x i).im)
  rw [hcard] at hr hi
  have hs : ‖∑ i ∈ s, x i‖ ^ 2 =
      (∑ i ∈ s, (x i).re) ^ 2 + (∑ i ∈ s, (x i).im) ^ 2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two]
  have hm : (∑ i ∈ s, ‖x i‖ ^ 2) =
      (∑ i ∈ s, (x i).re ^ 2) + (∑ i ∈ s, (x i).im ^ 2) := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two,
      Finset.sum_add_distrib]
  have hb : ‖∑ i ∈ s, x i‖ ^ 2 ≤ ((n : ℝ) + 2) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
    rw [hs, hm]
    push_cast at hr hi
    nlinarith
  have hsum : (∑ i ∈ s, x i) = diskConvolution a a (n + 2) := by
    simpa [s, diskConvolution, x, Nat.add_assoc] using
      (Finset.sum_erase (Finset.range (n + 3)) hx)
  have hmass : (∑ i ∈ s, ‖x i‖ ^ 2) =
      ∑ i ∈ Finset.range (n + 3), ‖a i‖ ^ 2 * ‖a (n + 2 - i)‖ ^ 2 := by
    simpa [s, x, norm_mul, mul_pow] using
      (Finset.sum_erase (Finset.range (n + 3))
        (show ‖x 1‖ ^ 2 = 0 by simp [hx]))
  rw [hsum, hmass] at hb
  have hm0 : 0 ≤ ∑ i ∈ Finset.range (n + 3),
      ‖a i‖ ^ 2 * ‖a (n + 2 - i)‖ ^ 2 := by positivity
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn2 : 0 ≤ (n : ℝ) + 2 := by positivity
  unfold rigidityConvolutionGapTerm rigidityGapMajorant
  push_cast
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hn).2
  have hprod := mul_nonneg (show 0 ≤ (n : ℝ) by positivity) hm0
  nlinarith [mul_le_mul_of_nonneg_left hb hn2, mul_nonneg hn2 hprod]

/-- Sum the doubled degree-weighted products by antidiagonals, then use
`i + j` to factor the double sum into ordinary and weighted energies. -/
theorem rigidity_gap_majorant_sum {a : ℕ → ℂ} {p W : ℝ} (ha1 : a 1 = 0)
    (hp : HasSum (fun n => ‖a n‖ ^ 2) p)
    (hW : HasSum (fun n : ℕ => (n : ℝ) * ‖a n‖ ^ 2) W) :
    HasSum (rigidityGapMajorant a) (4 * p * W) := by
  let q : ℕ → ℝ := fun k => ‖a k‖ ^ 2
  let w : ℕ → ℝ := fun k => (k : ℝ) * q k
  have hq : Summable (fun k => ‖q k‖) := by
    have heq : (fun k => ‖q k‖) = (fun k => ‖a k‖ ^ 2) := by
      funext k
      dsimp [q]
      exact abs_of_nonneg (sq_nonneg (‖a k‖))
    rw [heq]
    exact hp.summable
  have hw : Summable (fun k => ‖w k‖) := by
    have heq : (fun k => ‖w k‖) = (fun (k : ℕ) => (k : ℝ) * ‖a k‖ ^ 2) := by
      funext k
      dsimp [w, q]
      exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (‖a k‖)))
    rw [heq]
    exact hW.summable
  have h₁ := hasSum_sum_range_mul_of_summable_norm hw hq
  have h₂ := hasSum_sum_range_mul_of_summable_norm hq hw
  rw [hW.tsum_eq, hp.tsum_eq] at h₁
  rw [hp.tsum_eq, hW.tsum_eq] at h₂
  let d : ℕ → ℝ := fun k => 2 * (k : ℝ) *
    ∑ j ∈ Finset.range (k + 1), q j * q (k - j)
  have hd : HasSum d (4 * p * W) := by
    have h := (h₁.add h₂).mul_left 2
    convert h using 1
    · funext k
      dsimp [d]
      calc
        2 * (k : ℝ) * (∑ j ∈ Finset.range (k + 1), q j * q (k - j)) =
            2 * ((k : ℝ) * ∑ j ∈ Finset.range (k + 1), q j * q (k - j)) := by ring
        _ = _ := by
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          dsimp [w]
          rw [Nat.cast_sub hjk]
          ring
    · ring
  have hd0 : d 0 = 0 := by simp [d]
  have hd1 : d 1 = 0 := by simp [d, q, ha1, Finset.sum_range_succ]
  have ht := (hasSum_nat_add_iff' 2).2 hd
  have htail : HasSum (fun n => d (n + 2)) (4 * p * W) := by
    simpa [Finset.sum_range_succ, hd0, hd1] using ht
  convert htail using 1
  funext n
  simp [rigidityGapMajorant, d, q, Nat.add_assoc]


end RigidityBubbles

#print axioms RigidityBubbles.rigidity_filled_area
#print axioms RigidityBubbles.rigidity_exterior_derivative_series
#print axioms RigidityBubbles.rigidity_gap_laurent_sum
#print axioms RigidityBubbles.rigidity_gap_positive
#print axioms RigidityBubbles.rigidity_gap_term_eq_convolution
#print axioms RigidityBubbles.rigidity_gap_term_le
#print axioms RigidityBubbles.rigidity_gap_majorant_sum
