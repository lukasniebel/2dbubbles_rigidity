module

public import RigidityBubbles.Analytic.Coefficients
public import RigidityBubbles.Conformal.HardyCoefficientLeaves
public import RigidityBubbles.Conformal.RigidityBoundary
public import Mathlib.Analysis.Complex.MeanValue

/-!
# Parseval identities on the unit circle

Let `f` be continuous on the closed unit disk and analytic inside, with Taylor
coefficients `aₙ`. Means are taken over the exterior angle `t`, with boundary point
`z = e^{-it}`.

* `rigidity_boundary_parseval`: the mean of `|f|²` is `∑ |aₙ|²`.
* `rigidity_boundary_parseval_inner`: the mean of `Re (g conj f)` is
  `∑ Re (bₙ conj aₙ)`.
* `rigidity_im_parseval`: if `f 0 = 0`, twice the mean of `(Im f)²` is `∑ |aₙ|²`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace RigidityBubbles

/-- Ordinary Parseval at the boundary of the disk, obtained by radial
limits from the disk series. -/
theorem rigidity_boundary_parseval {f : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : DiskSeries f a)
    (hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    HasSum (fun n => ‖a n‖ ^ 2)
      (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)) := by
  have hradial : hardyH2Sq f = coeffSqSum a := by
    exact hardyH2Sq_eq_coeffSqSum ha
  have hboundary : hardyH2Sq f = ENNReal.ofReal
      (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)) := by
    let R : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hR : ∀ k, 0 < R k ∧ R k < 1 := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hd : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one hd).2 (by linarith)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      dsimp [R]
      constructor <;> linarith
    have hRt : Tendsto R atTop (𝓝 1) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      have ht' : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        convert ht using 1
        funext k
        norm_num [Function.comp_def, Nat.cast_add, add_assoc]
      simpa [R] using (tendsto_const_nhds.sub ht')
    have hsq : EqOn (fun z => f z ^ 2) (fun z => f z ^ 2) unitDisk := by
      intro z hz
      rfl
    have hfirst : Tendsto (fun n => radialMean 1 (fun z => f z ^ 2) (R n))
        atTop (𝓝 (hardyH2Sq f)) := by
      have ht := disk_square_radialMean_tendsto (diskSeries_analytic ha) hsq hR hRt
      rwa [hardyH2Sq_eq_hardyH1_of_diskSquare hsq]
    have hsecond : Tendsto (fun n => radialMean 1 (fun z => f z ^ 2) (R n))
        atTop (𝓝 (ENNReal.ofReal
          (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)))) := by
      let q : ℝ → ℝ := fun t => ‖f (hardyCirclePoint t)‖ ^ 2
      have hper : Function.Periodic q (2 * Real.pi) := by
        intro t
        have he := congrArg (fun z : Circle => (z : ℂ)) (Circle.periodic_exp t)
        have hp : hardyCirclePoint (t + 2 * Real.pi) = hardyCirclePoint t := by
          exact he
        simp only [q, hp]
      have hangle : (∫ t in (0 : ℝ)..(2 * Real.pi), q (-t)) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), q t := by
        rw [intervalIntegral.integral_comp_neg]
        have hi := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
        simpa using hi
      obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ ^ 2 ≤ B := by
        obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) 1).bddAbove_image (hcont.norm.pow 2))
        exact ⟨B, fun z hz => hB ⟨z, hz, rfl⟩⟩
      let p : ℝ → ℝ → ℂ := fun r t => (r : ℂ) * hardyCirclePoint t
      have hp_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℝ) :
          p r t ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [p, Metric.mem_closedBall, dist_zero_right, hardyCirclePoint,
          Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_of_nonneg hr0, hr1]
      have hp_cont (r : ℝ) : Continuous (p r) := by
        dsimp [p, hardyCirclePoint]
        fun_prop
      let V : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (‖f (p (R n) t)‖ ^ 2)
      let W : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖f (p 1 t)‖ ^ 2)
      let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
      have hv (n : ℕ) : Measurable (V n) := by
        have hc := hcont.comp_continuous (hp_cont (R n)) (hp_mem (R n) (hR n).1.le (hR n).2.le)
        exact (ENNReal.continuous_ofReal.comp (hc.norm.pow 2)).measurable
      have hb (n : ℕ) : V n ≤ᵐ[μ] fun _ => ENNReal.ofReal B := by
        exact Filter.Eventually.of_forall (fun t => ENNReal.ofReal_le_ofReal
          (hB _ (hp_mem (R n) (hR n).1.le (hR n).2.le t)))
      have hfin : (∫⁻ _ : ℝ, ENNReal.ofReal B ∂μ) ≠ ⊤ := by
        rw [lintegral_const]
        apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        simpa [μ] using (measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ))
          (b := 2 * Real.pi)).ne
      have hpoint : ∀ᵐ t ∂μ, Tendsto (fun n => V n t) atTop (𝓝 (W t)) := by
        apply Filter.Eventually.of_forall
        intro t
        have hp : Tendsto (fun n => p (R n) t) atTop (𝓝 (p 1 t)) := by
          exact ((Complex.continuous_ofReal.tendsto 1).comp hRt).mul_const _
        have hf := (hcont (p 1 t) (hp_mem 1 (by norm_num) (by norm_num) t)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
            (Filter.Eventually.of_forall (fun n => hp_mem (R n) (hR n).1.le (hR n).2.le t)))
        exact (ENNReal.continuous_ofReal.tendsto _).comp (hf.norm.pow 2)
      have hi := tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal B)
        hv hb hfin hpoint
      have hi' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / (2 * Real.pi)))
        hi (Or.inr ENNReal.ofReal_ne_top)
      have hq : Continuous q := by
        have hc := hcont.comp_continuous (hp_cont 1) (hp_mem 1 (by norm_num) (by norm_num))
        simpa only [q, p, Pi.pow_def, Function.comp_def, Complex.ofReal_one, one_mul] using
          hc.norm.pow 2
      have hqi : IntegrableOn q (Set.Ioc 0 (2 * Real.pi)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (hq.intervalIntegrable 0 (2 * Real.pi))
      have hq0 : 0 ≤ᵐ[μ] q := Filter.Eventually.of_forall (fun _ => sq_nonneg _)
      have hW : (∫⁻ t, W t ∂μ) = ENNReal.ofReal (∫ t, q t ∂μ) := by
        simpa [W, p, q] using (ofReal_integral_eq_lintegral_ofReal hqi hq0).symm
      convert hi' using 1
      · funext n
        simp [radialMean, V, μ, p, hardyCirclePoint, norm_pow]
      · rw [hW, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
        congr 1
        simp only [rigidityAngleMean, rigidityRadialPoint, Complex.ofReal_one, one_mul]
        dsimp only [q] at hangle
        rw [hangle, intervalIntegral.integral_of_le Real.two_pi_pos.le]
        simp [μ, q, div_eq_mul_inv, mul_comm]
    exact tendsto_nhds_unique hfirst hsecond
  have hsum : Summable (fun n => ‖a n‖ ^ 2) := by
    have hc : coeffSqSum a ≠ ⊤ := by
      rw [← hradial, hboundary]
      exact ENNReal.ofReal_ne_top
    unfold coeffSqSum at hc
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hc
  have hnonneg : 0 ≤ rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2) := by
    unfold rigidityAngleMean
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall Real.two_pi_pos.le
      (fun _ => sq_nonneg _)) Real.two_pi_pos.le
  have heq : (∑' n, ‖a n‖ ^ 2) =
      rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2) := by
    have he : ENNReal.ofReal (∑' n, ‖a n‖ ^ 2) = ENNReal.ofReal
        (rigidityAngleMean (fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsum]
      exact hradial.symm.trans hboundary
    have ht := congrArg ENNReal.toReal he
    simpa [ENNReal.toReal_ofReal (tsum_nonneg (fun n => sq_nonneg _)),
      ENNReal.toReal_ofReal hnonneg] using ht
  simpa only [heq] using hsum.hasSum

/-- Boundary values of a function which is continuous on the closed disk. -/
theorem rigidity_boundary_continuous {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    Continuous fun t => f (rigidityRadialPoint 1 t) :=
  hf.comp_continuous (continuous_rigidityRadialPoint 1) rigidityRadialPoint_one_mem

/-- Parseval's identity for the pairing of two boundary functions, by polarisation. -/
theorem rigidity_boundary_parseval_inner {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : DiskSeries f a) (hb : DiskSeries g b)
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1)) :
    HasSum (fun n => (b n * star (a n)).re) (rigidityAngleMean fun t =>
      (g (rigidityRadialPoint 1 t) * star (f (rigidityRadialPoint 1 t))).re) := by
  have hpol (z w : ℂ) : (z * star w).re = 1 / 4 * (‖z + w‖ ^ 2 - ‖z - w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h₁ : DiskSeries (fun z => g z + f z) (fun n => b n + a n) := fun z hz =>
    ((hb z hz).add (ha z hz)).congr_fun fun n => by ring
  have h₂ : DiskSeries (fun z => g z - f z) (fun n => b n - a n) := fun z hz =>
    ((hb z hz).sub (ha z hz)).congr_fun fun n => by ring
  have h := ((rigidity_boundary_parseval h₁ (hg.add hf)).sub
    (rigidity_boundary_parseval h₂ (hg.sub hf))).mul_left (1 / 4)
  have hf' := rigidity_boundary_continuous hf
  have hg' := rigidity_boundary_continuous hg
  have hsub := rigidityAngleMean_sub
    (f := fun t => ‖g (rigidityRadialPoint 1 t) + f (rigidityRadialPoint 1 t)‖ ^ 2)
    (g := fun t => ‖g (rigidityRadialPoint 1 t) - f (rigidityRadialPoint 1 t)‖ ^ 2)
    ((hg'.add hf').norm.pow 2) ((hg'.sub hf').norm.pow 2)
  rw [← hsub, ← rigidityAngleMean_const_mul] at h
  simpa only [hpol] using h

/-- The mean value property on the unit circle. -/
theorem rigidity_boundary_mean_re {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitDisk)
    (hc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1)) :
    rigidityAngleMean (fun t => (g (rigidityRadialPoint 1 t)).re) = (g 0).re := by
  obtain ⟨hb, hb0, -⟩ := diskTaylorCoeff_spec hg
  have h1 : DiskSeries (fun _ => 1) (fun n => if n = 0 then 1 else 0) := fun z _ =>
    (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n => by by_cases hn : n = 0 <;> simp [hn]
  have h := rigidity_boundary_parseval_inner h1 hb continuousOn_const hc
  have hs : HasSum (fun n => (diskTaylorCoeff g n * star (if n = 0 then (1 : ℂ) else 0)).re)
      (g 0).re := by
    refine (hasSum_ite_eq 0 (g 0).re).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [hn, hb0]
  simpa using h.unique hs

/-- If `f 0 = 0`, the imaginary part of the boundary values carries half of the
squared mean. -/
theorem rigidity_im_parseval {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : DiskSeries f a) (h0 : f 0 = 0)
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    HasSum (fun n => ‖a n‖ ^ 2)
      (2 * rigidityAngleMean fun t => (f (rigidityRadialPoint 1 t)).im ^ 2) := by
  have hf' := rigidity_boundary_continuous hf
  have hm := rigidity_boundary_mean_re ((diskSeries_analytic ha).pow 2) (hf.pow 2)
  have hsq (w : ℂ) : 2 * w.im ^ 2 = ‖w‖ ^ 2 - (w ^ 2).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two w, Complex.mul_re]
    ring
  rw [← rigidityAngleMean_const_mul]
  simp only [hsq]
  rw [rigidityAngleMean_sub (f := fun t => ‖f (rigidityRadialPoint 1 t)‖ ^ 2)
    (g := fun t => (f (rigidityRadialPoint 1 t) ^ 2).re)
    (hf'.norm.pow 2) (Complex.continuous_re.comp (hf'.pow 2))]
  have h2 : rigidityAngleMean (fun t => (f (rigidityRadialPoint 1 t) ^ 2).re) = 0 := by
    simpa [h0] using hm
  rw [h2, sub_zero]
  exact rigidity_boundary_parseval ha hf

/-- If `f 0 = 0`, the real and imaginary parts of the boundary values have the
same squared mean. -/
theorem rigidity_re_parseval {f : ℂ → ℂ} {a : ℕ → ℂ} (ha : DiskSeries f a) (h0 : f 0 = 0)
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    HasSum (fun n => ‖a n‖ ^ 2)
      (2 * rigidityAngleMean fun t => (f (rigidityRadialPoint 1 t)).re ^ 2) := by
  have h : DiskSeries (fun z => Complex.I * f z) (fun n => Complex.I * a n) := fun z hz =>
    ((ha z hz).mul_left Complex.I).congr_fun fun n => by ring
  simpa using rigidity_im_parseval h (by simp [h0]) (continuousOn_const.mul hf)

end RigidityBubbles
