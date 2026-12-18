module

public import RigidityBubbles.Branches.BranchExterior
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The outward ray in conformal coordinates

The local analytic inverse lifts a short straight outward normal ray to an
exterior path. Its logarithmic derivative both determines the orientation
and gives the one-sided derivative of the stream function.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace RigidityBubbles

/-- The exterior radial direction after conformal transport and normalisation. -/
def cwNormal (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z / ↑‖deriv f z‖

/-- Lift the normal line using the local analytic inverse, differentiating at its base. -/
theorem cw_normal_lift {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) :
    ∃ q : ℝ → ℂ, q 0 = z ∧ HasDerivAt q (z / ↑‖deriv f z‖) 0 ∧
      ∀ᶠ r : ℝ in 𝓝 0, f (q r) = f z + (r : ℂ) * cwNormal f z := by
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hd
  let p : ℝ → ℂ := fun r => f z + (r : ℂ) * cwNormal f z
  have hp : HasDerivAt p (cwNormal f z) 0 := by
    simpa [p] using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const
      (cwNormal f z)).const_add (f z))
  have h0 : p 0 = f z := by simp [p]
  have hi : HasDerivAt g (deriv f z)⁻¹ (p 0) := by
    rw [h0]
    exact (ha.hasStrictDerivAt.to_localInverse hd).hasDerivAt
  refine ⟨g ∘ p, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, h0]
    exact (ha.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  · apply (hi.scomp (0 : ℝ) hp).congr_deriv
    rw [smul_eq_mul, cwNormal, div_mul_eq_mul_div, mul_inv_cancel_right₀ hd]
  · have ht : Tendsto p (𝓝 0) (𝓝 (f z)) := h0 ▸ hp.continuousAt.tendsto
    exact ht.eventually (ha.hasStrictDerivAt.eventually_right_inverse hd)

/-- The logarithm of the radius has derivative the radial speed at a unit point. -/
theorem cw_log_radius_derivative {q : ℝ → ℂ} {a : ℝ} (_ha : 0 < a)
    (hz : ‖q 0‖ = 1) (hd : HasDerivAt q (q 0 / ↑a) 0) :
    HasDerivAt (fun r => Real.log ‖q r‖) a⁻¹ 0 := by
  have hinner : inner ℝ (q 0) (q 0 / ↑a) = a⁻¹ := by
    have he : q 0 / (a : ℂ) = a⁻¹ • q 0 := by
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hz, one_pow, mul_one]
  have h := (hd.norm_sq.log (by simp [hz])).div_const 2
  rw [hinner, hz] at h
  convert h using 1
  · funext r
    rw [Real.log_pow]
    norm_num
  · ring

/-- A strictly positive first derivative forces the lifted ray into the exterior. -/
theorem cw_log_radius_outside {q : ℝ → ℂ} {d : ℝ} (hd : 0 < d) (hz : ‖q 0‖ = 1)
    (hq : HasDerivAt (fun r => Real.log ‖q r‖) d 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      q r ∈ exteriorDisk ∧ |Real.log ‖q r‖ / r - d| < ε := by
  have ht : Tendsto (fun r => Real.log ‖q r‖ / r) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa [hz, Real.log_one, div_eq_mul_inv, smul_eq_mul, mul_comm] using
      hq.tendsto_slope_zero_right
  apply (eventually_nhdsWithin_iff (s := Set.Ioi (0 : ℝ))).mp
  filter_upwards [ht.eventually_const_lt hd, Metric.tendsto_nhds.mp ht ε hε,
    self_mem_nhdsWithin] with r hp he hr
  have hr' : 0 < r := hr
  refine ⟨(Real.log_pos_iff (norm_nonneg _)).mp ((div_pos_iff_of_pos_right hr').mp hp), ?_⟩
  simpa only [Real.dist_eq] using he

/-- The same exterior lifts certify both the orientation and the normal trace. -/
theorem CWRegular.normal_approach {f : ℂ → ℂ} (hf : CWRegular f)
    {z : ℂ} (hz : ‖z‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ w ∈ exteriorDisk, f w = f z + (r : ℂ) * cwNormal f z ∧
        |Real.log ‖w‖ / r - ‖deriv f z‖⁻¹| < ε := by
  have hd := hf.regular z hz.ge
  have hp := norm_pos_iff.mpr hd
  obtain ⟨q, hq, hq', he⟩ := cw_normal_lift (hf.analytic z hz.ge) hd
  have h0 : ‖q 0‖ = 1 := by rw [hq, hz]
  have hs := cw_log_radius_outside (inv_pos.mpr hp) h0
    (cw_log_radius_derivative hp h0 (by rw [hq]; exact hq')) ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (he.and hs)
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨h1, h2⟩ := h (y := r) (by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
  exact ⟨q r, (h2 hr).1, h1, (h2 hr).2⟩

end RigidityBubbles
