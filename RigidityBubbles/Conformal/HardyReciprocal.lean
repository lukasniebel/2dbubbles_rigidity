module

public import RigidityBubbles.Conformal.HardyPoisson
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The reciprocal map in Lemma 5.3

For Lemma 5.3 (`lem:perimeter-hardy`) the paper works with
`f z = 1 / Φ (1 / z)` and `h z = z * Φ (1 / z)`. The functions are constructed in
`exterior_reciprocal_factor`, together with the identity
`Φ' (1 / z) = h z ^ 2 * f' z`. Inversion is Lipschitz away from the origin, so `f` has
boundary values of bounded variation, and `f'` lies in `H¹` by the
rectifiable-boundary theorem. Since `h` is bounded, `exterior_hardy_of_boundary_variation`
gives `1 - q ∈ H¹`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace RigidityBubbles

/-- Removing the pole of `Φ (1 / w)` leaves a function analytic in the disk and
continuous on its closure. -/
private theorem hardy_regular_part {E : Set ℂ} (F : ExteriorMap E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : EqOn Φ F.φ exteriorDisk) :
    ∃ H : ℂ → ℂ, DiffContOnCl ℂ H (Metric.ball 0 1) ∧
      ∀ w : ℂ, w ≠ 0 → H w = Φ w⁻¹ - (F.c : ℂ) * w⁻¹ := by
  obtain ⟨R, hR, _, hreg⟩ := F.exists_analytic_laurent_regular_part
  let H := fun w : ℂ => if w = 0 then (F.c : ℂ) * R 0 else Φ w⁻¹ - (F.c : ℂ) * w⁻¹
  have he (w : ℂ) (hw : w ≠ 0) : H w = Φ w⁻¹ - (F.c : ℂ) * w⁻¹ := ite_eq_right hw
  have hd : DifferentiableOn ℂ H (Metric.ball 0 1) := by
    apply DifferentiableOn.congr (f := fun w => (F.c : ℂ) * R w)
    · intro w hw
      have hw' : w ∈ unitDisk := by simpa [unitDisk] using hw
      exact ((hR _ hw').differentiableAt.const_mul _).differentiableWithinAt
    intro w hw
    by_cases hw0 : w = 0
    · simp [H, hw0]
    have hi : w⁻¹ ∈ exteriorDisk := by
      change 1 < ‖w⁻¹‖
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hw0)]
      simpa using hw
    have h := hreg _ hi
    rw [inv_inv] at h
    rw [he w hw0, heq hi, h, mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr F.positive.ne')]
  refine ⟨H, ⟨hd, ?_⟩, he⟩
  rw [closure_ball _ one_ne_zero]
  let K := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | z ≠ 0}
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) K :=
    continuousOn_id.inv₀ (fun _ hz => hz.2)
  have hmap : MapsTo (fun z : ℂ => z⁻¹) K {z | 1 ≤ ‖z‖} := by
    intro z hz
    change 1 ≤ ‖z⁻¹‖
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hz.2)).mpr (mem_closedBall_zero_iff.mp hz.1)
  have hK : ContinuousOn H K := by
    apply ((hΦ.comp' hi hmap).sub (continuousOn_const.mul hi)).congr
    exact fun z hz => he z hz.2
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    exact (hd.continuousOn.continuousAt (Metric.ball_mem_nhds 0 zero_lt_one)).continuousWithinAt
  exact (continuousWithinAt_inter (isOpen_ne.mem_nhds hz0)).mp (hK z ⟨hz, hz0⟩)

/-- The functions `f z = 1 / Φ (1 / z)` and `h z = z * Φ (1 / z)` of Lemma 5.3, with
their removable values at the origin, and the identity `Φ' (1 / z) = h z ^ 2 * f' z`. -/
theorem exterior_reciprocal_factor {E : Set ℂ} (F : ExteriorMap E)
    {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : EqOn Φ F.φ exteriorDisk) (hne : ∀ z : ℂ, 1 ≤ ‖z‖ → Φ z ≠ 0) :
    ∃ f h : ℂ → ℂ, DiffContOnCl ℂ f (Metric.ball 0 1) ∧
      DiffContOnCl ℂ h (Metric.ball 0 1) ∧ f 0 = 0 ∧ h 0 = F.c ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, w ≠ 0 → f w = (Φ w⁻¹)⁻¹ ∧ h w = w * Φ w⁻¹) ∧
      ∀ w ∈ unitDisk, w ≠ 0 → deriv F.φ w⁻¹ = h w ^ 2 * deriv f w := by
  obtain ⟨H, hH, hHe⟩ := hardy_regular_part F hΦ heq
  have hc : (F.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr F.positive.ne'
  let h : ℂ → ℂ := fun w => (F.c : ℂ) + w * H w
  let f : ℂ → ℂ := fun w => w / h w
  have hd : DiffContOnCl ℂ h (Metric.ball 0 1) :=
    diffContOnCl_const.add (differentiable_id.diffContOnCl.smul hH)
  have hhe (w : ℂ) (hw0 : w ≠ 0) : h w = w * Φ w⁻¹ := by
    unfold h
    rw [hHe w hw0]
    field_simp
    ring
  have hout (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (hw0 : w ≠ 0) : 1 ≤ ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr (mem_closedBall_zero_iff.mp hw)
  have hhne (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : h w ≠ 0 := by
    by_cases hw0 : w = 0
    · simpa [h, hw0] using hc
    · rw [hhe w hw0]
      exact mul_ne_zero hw0 (hne _ (hout w hw hw0))
  have hfe (w : ℂ) (hw0 : w ≠ 0) : f w = (Φ w⁻¹)⁻¹ := by
    unfold f
    rw [hhe w hw0, div_mul_eq_div_div, div_self hw0, one_div]
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball _ one_ne_zero
  have hfd : DiffContOnCl ℂ f (Metric.ball 0 1) := by
    have hi := hd.inv (fun w hw => hhne w (hcl ▸ hw))
    exact differentiable_id.diffContOnCl.smul hi
  refine ⟨f, h, hfd, hd, by simp [f], by simp [h], fun w _ hw0 => ⟨hfe w hw0, hhe w hw0⟩, ?_⟩
  intro w hw hw0
  have hwb : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [unitDisk] using hw
  have hz : w⁻¹ ∈ exteriorDisk := by
    change 1 < ‖w⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
  have hz0 : w⁻¹ ≠ 0 := inv_ne_zero hw0
  have hfw : f w ≠ 0 := div_ne_zero hw0 (hhne w (Metric.ball_subset_closedBall hwb))
  -- Near `1 / w` the exterior map is the reciprocal of `f (1 / z)`.
  have hloc : F.φ =ᶠ[𝓝 w⁻¹] fun z => (f z⁻¹)⁻¹ := by
    have hopen : IsOpen exteriorDisk := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hz] with z hz'
    have hzn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz')
    rw [hfe _ (inv_ne_zero hzn), inv_inv, inv_inv, heq hz']
  have hfderiv : HasDerivAt f (deriv f w) w :=
    (hfd.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hwb)).hasDerivAt
  have hcomp : HasDerivAt (fun z : ℂ => (f z⁻¹)⁻¹)
      (-(deriv f w * -(w⁻¹ ^ 2)⁻¹) / f w ^ 2) w⁻¹ := by
    have h₁ : HasDerivAt f (deriv f w) (w⁻¹)⁻¹ := by rwa [inv_inv]
    have h₂ := (h₁.comp w⁻¹ (hasDerivAt_inv hz0)).inv (by simpa using hfw)
    exact (show HasDerivAt (fun z : ℂ => (f z⁻¹)⁻¹) _ w⁻¹ from h₂).congr_deriv (by simp)
  rw [hloc.deriv_eq, hcomp.deriv]
  have hfh : f w * h w = w := div_mul_cancel₀ _ (hhne w (Metric.ball_subset_closedBall hwb))
  have hhw : h w = w / f w := by rw [eq_div_iff hfw, mul_comm, hfh]
  rw [hhw]
  field_simp

/-- Inversion is Lipschitz on the image of the circle, so the reciprocal map has
boundary values of bounded variation. -/
private theorem reciprocal_variation_finite {Φ f : ℂ → ℂ}
    (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖}) (hne : ∀ z : ℂ, 1 ≤ ‖z‖ → Φ z ≠ 0)
    (hf : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, w ≠ 0 → f w = (Φ w⁻¹)⁻¹)
    (hBV : eVariationOn (hardyExteriorCircle Φ 1) (Icc 0 (2 * Real.pi)) < ⊤) :
    eVariationOn (fun t => f (hardyCirclePoint t)) (Icc 0 (2 * Real.pi)) < ⊤ := by
  have hsphere (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : 1 ≤ ‖z‖ :=
    (mem_sphere_zero_iff_norm.mp hz).ge
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (hΦ.mono hsphere).norm
  let m := ‖Φ z₀‖
  have hm : 0 < m := norm_pos_iff.mpr (hne z₀ (hsphere z₀ hz₀))
  have hlow (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : m ≤ ‖Φ z‖ := hmin hz
  have hlip : LipschitzOnWith (Real.toNNReal (m⁻¹ ^ 2)) (fun w : ℂ => w⁻¹) {w | m ≤ ‖w‖} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : m ≤ ‖x‖ := hx
    have hy' : m ≤ ‖y‖ := hy
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hm.trans_le hx')
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hm.trans_le hy')
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, inv_sub_inv hx0 hy0, norm_div,
      norm_mul, norm_sub_rev, dist_eq_norm, div_eq_inv_mul, inv_pow]
    gcongr
    rw [pow_two]
    exact mul_le_mul hx' hy' hm.le (norm_nonneg _)
  have hpoint (t : ℝ) : hardyCirclePoint t ∈ Metric.sphere (0 : ℂ) 1 := by
    simp [hardyCirclePoint, Complex.norm_exp_ofReal_mul_I]
  have hrev : (fun t => f (hardyCirclePoint t)) =
      (fun w : ℂ => w⁻¹) ∘ (hardyExteriorCircle Φ 1 ∘ fun t => 2 * Real.pi - t) := by
    funext t
    have hinv : (hardyCirclePoint t)⁻¹ = hardyCirclePoint (2 * Real.pi - t) := by
      unfold hardyCirclePoint
      rw [← Complex.exp_neg]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, Complex.exp_neg]
    rw [hf _ (Metric.sphere_subset_closedBall (hpoint t)) (Complex.exp_ne_zero _), hinv]
    simp [hardyExteriorCircle]
  have hanti : AntitoneOn (fun t : ℝ => 2 * Real.pi - t) (Icc 0 (2 * Real.pi)) :=
    fun _ _ _ _ h => sub_le_sub_left h _
  have hvar := eVariationOn.comp_eq_of_antitoneOn (hardyExteriorCircle Φ 1) _ hanti
  rw [image_const_sub_Icc, sub_self, sub_zero] at hvar
  rw [hrev]
  refine (hlip.comp_eVariationOn_le ?_).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (hvar ▸ hBV))
  intro t _
  change m ≤ ‖Φ _‖
  apply hlow
  simpa [hardyExteriorCircle] using hpoint (2 * Real.pi - t)

/-- The membership `1 - q ∈ H¹` of Lemma 5.3. The boundary values of the reciprocal
map `f` have bounded variation, so `f' ∈ H¹`, and `1 - q = c⁻¹ h² f'` with `h`
bounded. -/
theorem exterior_hardy_of_boundary_variation {E : Set ℂ} (F : ExteriorMap E)
    {Φ D : ℂ → ℂ} (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (heq : EqOn Φ F.φ exteriorDisk) (hne : ∀ z : ℂ, 1 ≤ ‖z‖ → Φ z ≠ 0)
    (hBV : eVariationOn (hardyExteriorCircle Φ 1) (Icc 0 (2 * Real.pi)) < ⊤)
    (hD : AnalyticOnNhd ℂ D unitDisk)
    (hderiv : ∀ z ∈ exteriorDisk, deriv F.φ z = (F.c : ℂ) * D z⁻¹) :
    MemHardyH1 D := by
  obtain ⟨f, h, hf, hh, _, _, hval, hfactor⟩ := exterior_reciprocal_factor F hΦ heq hne
  have hfH := memHardyH1_deriv_of_boundedVariation hf
    (reciprocal_variation_finite hΦ hne (fun w hw hw0 => (hval w hw hw0).1) hBV)
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball _ one_ne_zero
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hcl ▸ hh.continuousOn)
  have hbound (w : ℂ) (hw : w ∈ unitDisk) (hw0 : w ≠ 0) :
      ‖D w‖ ≤ F.c⁻¹ * B ^ 2 * ‖deriv f w‖ := by
    have hz : w⁻¹ ∈ exteriorDisk := by
      change 1 < ‖w⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
    have hcD := (hderiv _ hz).symm.trans (hfactor w hw hw0)
    rw [inv_inv] at hcD
    have hnorm := congrArg norm hcD
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos F.positive] at hnorm
    have hhB : ‖h w‖ ≤ B := hB w (by simpa using (show ‖w‖ < 1 from hw).le)
    have hD' : ‖D w‖ = F.c⁻¹ * (‖h w‖ ^ 2 * ‖deriv f w‖) := by
      rw [← hnorm, inv_mul_cancel_left₀ F.positive.ne']
    rw [hD', mul_assoc]
    have := F.positive
    gcongr
  refine ⟨hD, lt_of_le_of_lt (b := ENNReal.ofReal (F.c⁻¹ * B ^ 2) * hardyH1 (deriv f)) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfH.2)⟩
  have hK : 0 ≤ F.c⁻¹ * B ^ 2 := mul_nonneg (inv_nonneg.mpr F.positive.le) (sq_nonneg B)
  refine iSup_le fun r => ?_
  refine le_trans ?_ (mul_le_mul_right (le_iSup (fun r : {r : ℝ // 0 < r ∧ r < 1} =>
    radialMean 1 (deriv f) r.1) r) _)
  unfold radialMean
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.ofReal_mul hK, pow_one, pow_one]
  apply ENNReal.ofReal_le_ofReal
  have hr0 : (r.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.2.1.ne'
  refine hbound _ ?_ (mul_ne_zero hr0 (Complex.exp_ne_zero _))
  change ‖(r.1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1
  simpa [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos r.2.1] using r.2.2

end RigidityBubbles
