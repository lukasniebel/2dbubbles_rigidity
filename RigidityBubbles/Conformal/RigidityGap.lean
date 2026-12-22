module

public import RigidityBubbles.Conformal.RigidityEnergy
public import RigidityBubbles.Analytic.Convolution
public import RigidityBubbles.Conformal.AffineExterior
public import RigidityBubbles.Conformal.ExteriorEllipseTopology
public import RigidityBubbles.Conformal.ExteriorUniqueness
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

section GapZero

variable {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
  {tr : RigidityExteriorTrace D F}

private theorem laurentGapTerm_nonneg {E : Set ℂ} (F : ExteriorMap E) (n : ℕ) :
    0 ≤ rigidityLaurentGapTerm F n := by
  unfold rigidityLaurentGapTerm
  positivity

/-- The gap vanishes if and only if all negative Laurent coefficients vanish. -/
private theorem gap_eq_zero_iff_coeff
    (hgap : HasSum (rigidityLaurentGapTerm F) (rigiditySquaredSpeedGap tr)) :
    rigiditySquaredSpeedGap tr = 0 ↔ ∀ n, F.β (n + 1) = 0 := by
  constructor
  · intro h0 n
    rw [h0, hasSum_zero_iff_of_nonneg (laurentGapTerm_nonneg F)] at hgap
    have hp : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * F.c ^ 2 ≠ 0 := by
      have := F.positive
      positivity
    have h := congrFun hgap n
    simp only [rigidityLaurentGapTerm, Pi.zero_apply] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left hp))
  · intro hβ
    refine hgap.unique ?_
    rw [show rigidityLaurentGapTerm F = fun _ => 0 from funext fun n => by
      simp [rigidityLaurentGapTerm, hβ]]
    exact hasSum_zero

/-- `D_Φ` vanishes if and only if `Φ'` is constant. -/
theorem rigidity_gap_eq_zero_iff_const
    (hgap : HasSum (rigidityLaurentGapTerm F) (rigiditySquaredSpeedGap tr)) :
    rigiditySquaredSpeedGap tr = 0 ↔ ∃ w : ℂ, ∀ ζ ∈ exteriorDisk, deriv F.φ ζ = w := by
  have hG := rigidity_exterior_derivative_series tr
  have hin {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) : ζ⁻¹ ∈ unitDisk := by
    change ‖ζ⁻¹‖ < 1
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have hconst (w : ℂ) : DiskSeries (fun _ => w) (fun n => if n = 0 then w else 0) :=
    fun z _ => (hasSum_ite_eq 0 w).congr_fun fun n => by by_cases hn : n = 0 <;> simp [hn]
  rw [gap_eq_zero_iff_coeff hgap]
  constructor
  · intro hβ
    refine ⟨F.c, fun ζ hζ => ?_⟩
    rw [← tr.G_eq ζ hζ]
    refine (hG _ (hin hζ)).unique ((hconst F.c _ (hin hζ)).congr_fun fun n => ?_)
    match n with
    | 0 => simp [exteriorDerivativeCoeff]
    | 1 => simp [exteriorDerivativeCoeff]
    | n + 2 => simp [exteriorDerivativeCoeff, hβ n]
  · rintro ⟨w, hw⟩ n
    have hGw : EqOn tr.G (fun _ => w) unitDisk := by
      have hne : ∀ z ∈ unitDisk, z ≠ 0 → tr.G z = w := by
        intro z hz hz0
        have hζ : z⁻¹ ∈ exteriorDisk := by
          change 1 < ‖z⁻¹‖
          rw [norm_inv]
          exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 hz
        rw [← inv_inv z, tr.G_eq _ hζ, hw _ hζ]
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0
        have hball : unitDisk ∈ 𝓝 (0 : ℂ) :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hz
        refine tendsto_nhds_unique ((tr.G_analytic 0 hz).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds.congr' ?_)
        filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with x hx hx0 using
          (hne x hx hx0).symm
      · exact hne z hz hz0
    have h := diskSeries_unique hG
      (fun z hz => by rw [hGw hz]; exact hconst w z hz) (n + 2)
    have hc : (F.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 F.positive.ne'
    simp only [exteriorDerivativeCoeff, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ite_false] at h
    have hn : -((n + 1 : ℕ) : ℂ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 n.succ_ne_zero)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc)).resolve_left hn

/-- A Jordan interior bounded by a circle is the disk. -/
private theorem interior_eq_ball {a : ℂ} (h : range D.curve = Metric.sphere a 1) :
    closure D.interior = Metric.closedBall a 1 := by
  have hf : frontier D.interior = Metric.sphere a 1 := D.boundary_eq.trans h
  have hdis (T : Set ℂ) (hT : IsPreconnected T) (hTs : T ∩ Metric.sphere a 1 = ∅)
      (hne : (T ∩ D.interior).Nonempty) : T ⊆ D.interior := by
    refine hT.subset_of_closure_inter_subset D.interior_open hne fun x hx => ?_
    by_contra hxn
    have hxf : x ∈ frontier D.interior := by
      rw [D.interior_open.frontier_eq]
      exact ⟨hx.1, hxn⟩
    rw [hf] at hxf
    exact notMem_empty x (hTs ▸ ⟨hx.2, hxf⟩)
  have hout : D.interior ⊆ Metric.ball a 1 := by
    intro x hx
    by_contra hxb
    have hxs : x ∉ Metric.sphere a 1 := by
      rw [← hf, D.interior_open.frontier_eq]
      exact fun hh => hh.2 hx
    -- The complement of the closed disk is connected and unbounded.
    let T := {z : ℂ | 1 < ‖z - a‖}
    have hT : IsPreconnected T := by
      have h1 := (complex_isPreconnected_compl_closedBall zero_le_one).image
        (fun z : ℂ => z + a) (by fun_prop)
      convert h1 using 1
      ext z
      simp only [T, mem_ofPred_eq, mem_image]
      exact ⟨fun hz => ⟨z - a, by simpa using hz, by ring⟩, by
        rintro ⟨y, hy, rfl⟩
        simpa using hy⟩
    have hTs : T ∩ Metric.sphere a 1 = ∅ := by
      ext z
      simp only [T, mem_inter_iff, mem_ofPred_eq, mem_sphere_iff_norm, mem_empty_iff_false,
        iff_false, not_and]
      exact fun h1 h2 => h1.ne' h2
    have hxT : x ∈ T := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hxb
      exact lt_of_le_of_ne hxb fun hh => hxs (mem_sphere_iff_norm.2 hh.symm)
    have hsub := hdis T hT hTs ⟨x, hxT, hx⟩
    obtain ⟨R, hR⟩ := D.interior_bounded
    have hfar : a + ((|R| + ‖a‖ + 2 : ℝ) : ℂ) ∈ T := by
      simp only [T, mem_ofPred_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      linarith [abs_nonneg R, norm_nonneg a]
    have h1 := hR _ (hsub hfar)
    have h2 := norm_sub_norm_le ((|R| + ‖a‖ + 2 : ℝ) : ℂ) (-a)
    rw [sub_neg_eq_add, add_comm _ a, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h2
    linarith [le_abs_self R]
  obtain ⟨x, hx⟩ := D.interior_connected.nonempty
  have hin : Metric.ball a 1 ⊆ D.interior :=
    hdis _ (convex_ball a 1).isPreconnected Metric.sphere_disjoint_ball.symm.inter_eq
      ⟨x, hout hx, hx⟩
  rw [hout.antisymm hin, closure_ball a one_ne_zero]

/-- With the area normalisation, `D_Φ` vanishes if and only if the boundary is a unit
circle. -/
theorem rigidity_gap_eq_zero_iff_circle
    (harea : (volume (closure D.interior)).toReal = Real.pi)
    (hgap : HasSum (rigidityLaurentGapTerm F) (rigiditySquaredSpeedGap tr)) :
    rigiditySquaredSpeedGap tr = 0 ↔ ∃ a : ℂ, range D.curve = Metric.sphere a 1 := by
  rw [gap_eq_zero_iff_coeff hgap]
  constructor
  · intro hβ
    have hfilled := F.closedBall_of_coeff_zero hβ
    have hc : F.c = 1 := by
      rw [hfilled, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal F.positive.le] at harea
      have h2 : F.c ^ 2 = 1 := by
        refine mul_right_cancel₀ Real.pi_ne_zero ?_
        rw [one_mul]
        simpa using harea
      exact (pow_eq_one_iff_of_nonneg F.positive.le two_ne_zero).1 h2
    have hfront : frontier (closure D.interior) = frontier D.interior := by
      change closure (closure D.interior) \ _root_.interior (closure D.interior) =
        closure D.interior \ _root_.interior D.interior
      rw [closure_closure, D.interior_closure_eq, D.interior_open.interior_eq]
    refine ⟨(F.c : ℂ) * F.β 0, ?_⟩
    rw [← D.boundary_eq, ← hfront]
    refine (congrArg frontier hfilled).trans ?_
    rw [hc, frontier_closedBall _ one_ne_zero]
  · rintro ⟨a, ha⟩ n
    have key {E : Set ℂ} (G : ExteriorMap E) (hE : E = Metric.closedBall a 1) :
        G.β (n + 1) = 0 := by
      subst hE
      rw [(exteriorMap_unique G (discExteriorMap a)).2.2]
      simp [discExteriorMap]
    exact key F (interior_eq_ball ha)

/-- `D_Φ` is positive if the boundary is not a circle. -/
theorem rigidity_gap_positive (hnc : ¬ IsCircle (range D.curve))
    (harea : (volume (closure D.interior)).toReal = Real.pi)
    (hgap : HasSum (rigidityLaurentGapTerm F) (rigiditySquaredSpeedGap tr)) :
    0 < rigiditySquaredSpeedGap tr := by
  refine lt_of_le_of_ne (hgap.nonneg (laurentGapTerm_nonneg F)) fun h => hnc ?_
  obtain ⟨a, ha⟩ := (rigidity_gap_eq_zero_iff_circle harea hgap).1 h.symm
  exact ⟨a, 1, one_pos, ha⟩

end GapZero

/-- The gap summand at degree `n + 2` in terms of the square-root coefficients. -/
def rigidityConvolutionGapTerm (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * ‖diskConvolution a a (n + 2)‖ ^ 2

/-- The coefficients of `F² = G` identify each summand of the gap. -/
theorem rigidity_gap_term_eq_convolution {E : Set ℂ} {F : ExteriorMap E} {a : ℕ → ℂ}
    (ha : ∀ n, diskConvolution a a n = (F.c : ℂ) * exteriorDerivativeCoeff F n) (n : ℕ) :
    rigidityLaurentGapTerm F n = rigidityConvolutionGapTerm a n := by
  unfold rigidityLaurentGapTerm rigidityConvolutionGapTerm
  rw [ha]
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
