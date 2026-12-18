module

public import RigidityBubbles.Geometry.PohozaevAnalytic
public import RigidityBubbles.Conformal.Exterior

/-! # Exterior primitives for the Pohozaev stress

For Lemma 2.2 (`lem:pohozaev`), inversion turns a holomorphic differential
with inverse-square decay into one with a removable singularity. An
exterior primitive then removes the simple pole from the stress. These two
statements are moved unchanged from `PohozaevAnalytic` so this analytic
construction can be developed independently of the stress estimate.
-/

@[expose] public section

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- Far from zero, translation lands in the exterior and preserves at least
half the norm. -/
private theorem pohozaev_far_translate (D : JordanInterior) (p : ℂ)
    {R : ℝ} (hR : 0 < R) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℂ, T < ‖t‖ →
      p + t ∈ D.exterior ∧ R < ‖p + t‖ ∧ ‖t‖ ≤ 2 * ‖p + t‖ := by
  obtain ⟨S, hS, hext⟩ := D.exists_exterior_norm_bound
  let T := 2 * max R (max S ‖p‖)
  have hRmax : R ≤ max R (max S ‖p‖) := le_max_left _ _
  have hSmax : S ≤ max R (max S ‖p‖) := (le_max_left S ‖p‖).trans (le_max_right _ _)
  have hpmax : ‖p‖ ≤ max R (max S ‖p‖) := (le_max_right S ‖p‖).trans (le_max_right _ _)
  refine ⟨T, by dsimp [T]; linarith, ?_⟩
  intro t ht
  have hn : ‖t‖ ≤ ‖p + t‖ + ‖p‖ := by
    have h := norm_sub_le (p + t) p
    have heq : p + t - p = t := by abel
    rw [heq] at h
    exact h
  dsimp [T] at ht
  have hS' : S < ‖p + t‖ := by linarith
  exact ⟨hext _ hS', by linarith, by linarith⟩

/-- One linear factor reduces inverse-square decay to inverse-radius decay
after a translation with the indicated norm comparison. -/
private theorem pohozaev_shifted_rescale_bound {f : ℂ → ℂ} {p t : ℂ} {C : ℝ}
    (hC : 0 ≤ C) (ht : 0 < ‖t‖) (hshift : ‖t‖ ≤ 2 * ‖p + t‖)
    (hbound : ‖f (p + t)‖ ≤ C / ‖p + t‖ ^ 2) :
    ‖-t * f (p + t)‖ ≤ (4 * C) / ‖t‖ := by
  have hb : 0 < ‖p + t‖ := by
    have := norm_nonneg (p + t)
    linarith
  have hsq : ‖t‖ ^ 2 ≤ (2 * ‖p + t‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg t) (by positivity)).2 hshift
  have hc := mul_le_mul_of_nonneg_left hsq hC
  have hdiv : ‖t‖ * (C / ‖p + t‖ ^ 2) ≤ (4 * C) / ‖t‖ := by
    conv_lhs => rw [← mul_div_assoc]
    rw [div_le_div_iff₀ (sq_pos_of_pos hb) ht]
    nlinarith [hc]
  calc
    ‖-t * f (p + t)‖ = ‖t‖ * ‖f (p + t)‖ := by rw [norm_mul, norm_neg]
    _ ≤ ‖t‖ * (C / ‖p + t‖ ^ 2) := mul_le_mul_of_nonneg_left hbound (norm_nonneg t)
    _ ≤ (4 * C) / ‖t‖ := hdiv

/-- Inversion gives an analytic pullback at each nonzero inverted exterior
point. -/
private theorem pohozaev_inverted_pullback_analytic_off_zero (D : JordanInterior) (p : ℂ)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f D.exterior) :
    ∀ w ∈ ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' D.exterior), w ≠ 0 →
      AnalyticAt ℂ (fun w : ℂ => -w⁻¹ ^ 2 * f (p + w⁻¹)) w := by
  intro w hw hwne
  have hext : p + w⁻¹ ∈ D.exterior := by
    rcases hw with hzero | ⟨z, hz, hwz⟩
    · exact False.elim (hwne (Set.mem_singleton_iff.mp hzero))
    · rw [← hwz]
      simpa using hz
  have hinv : AnalyticAt ℂ (fun x : ℂ => x⁻¹) w := analyticAt_id.inv hwne
  have htranslate : AnalyticAt ℂ (fun x : ℂ => p + x⁻¹) w :=
    analyticAt_const.add hinv
  exact ((hinv.pow 2).neg).mul ((hf (p + w⁻¹) hext).comp (f := fun x : ℂ => p + x⁻¹) (x := w) htranslate)

/-- A differentiable local extension supplies the analytic function's value
at a deleted origin. -/
private theorem pohozaev_glue_analytic_at_zero {U : Set ℂ} {q A : ℂ → ℂ} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hA : DifferentiableAt ℂ A 0)
    (hlocal : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r → A w = q w)
    (hq : ∀ w ∈ U, w ≠ 0 → AnalyticAt ℂ q w) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q U ∧ ∀ w ∈ U, w ≠ 0 → Q w = q w := by
  classical
  let Q : ℂ → ℂ := Function.update q 0 (A 0)
  have hQA : Q =ᶠ[𝓝 0] A := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    by_cases hwzero : w = 0
    · subst w
      simp [Q]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hwzero
      have hsmall : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [show Q w = q w from Function.update_of_ne hwzero (A 0) q]
      exact (hlocal w hpos hsmall).symm
  have hdiff0 : DifferentiableAt ℂ Q 0 := hA.congr_of_eventuallyEq hQA
  have hdiff : DifferentiableOn ℂ Q U := by
    intro w hw
    by_cases hwzero : w = 0
    · subst w
      exact hdiff0.differentiableWithinAt
    · have hQq : Q =ᶠ[𝓝 w] q := by
        filter_upwards [eventually_ne_nhds hwzero] with x hx
        exact Function.update_of_ne hx (A 0) q
      exact ((hq w hw hwzero).differentiableAt.congr_of_eventuallyEq hQq).differentiableWithinAt
  refine ⟨Q, (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hdiff, ?_⟩
  intro w hw hwne
  exact Function.update_of_ne hwne (A 0) q

/-- A holomorphic exterior differential with inverse-square decay has a
primitive. Under inversion its apparent singularity is removable. -/
theorem JordanInterior.pohozaev_primitive_of_decay (D : JordanInterior) {p : ℂ}
    (hp : p ∈ D.interior) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f D.exterior)
    (hdecay : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → ‖f z‖ ≤ C / ‖z‖ ^ 2) :
    ∃ F : ℂ → ℂ, ∀ z ∈ D.exterior, HasDerivAt F (f z) z := by
  let E : Set ℂ := closure D.interior
  have hE : FilledRectifiableJordanSet E := D.filled_rectifiable_closure
  have hpE : p ∈ _root_.interior E := by simpa [E, D.interior_closure_eq] using hp
  obtain ⟨γ, hγ, hperiod, hinj, hγrange⟩ := hE.2.2.2.1
  have hregions := jordan_curve_compl_two_regions hγ hperiod hinj
  rw [hγrange] at hregions
  obtain ⟨A, B, hA, hAc, hB, hBc, hAB, hcover⟩ := hregions
  have hEc : IsConnected Eᶜ :=
    isConnected_exterior_of_two_regions hE.1.isClosed hE.2.2.1 hA hAc hB hBc hAB hcover
  let U : Set ℂ := {0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ
  have hUo : IsOpen U := isOpen_inverted_exterior hE.1 hpE
  have hUc : IsSimplyConnected U := isSimplyConnected_of_bounded_connected_compl hUo
    (isConnected_inverted_exterior (interior_subset hpE) hEc hUo)
    (inverted_exterior_subset_ball hpE) (isConnected_compl_inverted_exterior hpE hE.2.1 hE.2.2.1)
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  obtain ⟨a, ha, hab, ha0⟩ := riemann_mapping hUo hUc (inverted_exterior_ne_univ E p hpE) h0
  have haa := (Complex.analyticOnNhd_iff_differentiableOn hUo).mpr ha
  obtain ⟨b, hb, hbb, hba⟩ := exists_analytic_inverse_of_bijOn hUo haa hab
    (deriv_ne_zero_of_analyticOnNhd_injOn hUo haa hab.injOn)
  have hcoord : ∀ z ∈ D.exterior, (z - p)⁻¹ ∈ U ∧ (z - p)⁻¹ ≠ 0 ∧
      p + ((z - p)⁻¹)⁻¹ = z := by
    intro z hz
    have hzE : z ∈ Eᶜ := by simpa [E, JordanInterior.exterior] using hz
    have hzp : z - p ≠ 0 := by
      intro h
      have hzp' := sub_eq_zero.mp h
      apply hzE
      rw [hzp']
      exact subset_closure hp
    refine ⟨Or.inr ⟨z, hzE, rfl⟩, inv_ne_zero hzp, ?_⟩
    simp
  have hinv_deriv : ∀ w ∈ U, deriv b (a w) * deriv a w = 1 := by
    intro w hw
    have haw : a w ∈ Metric.ball (0 : ℂ) 1 := hab.mapsTo hw
    have had : HasDerivAt a (deriv a w) w := (haa w hw).differentiableAt.hasDerivAt
    have hbd : HasDerivAt b (deriv b (a w)) (a w) :=
      (hb (a w) haw).differentiableAt.hasDerivAt
    have hcomp := hbd.comp w had
    have heq : (fun x => b (a x)) =ᶠ[nhds w] id := by
      filter_upwards [hUo.mem_nhds hw] with x hx
      exact hba.1 hx
    exact hcomp.unique (hasDerivAt_id w |>.congr_of_eventuallyEq heq)
  let q : ℂ → ℂ := fun w => -w⁻¹ ^ 2 * f (p + w⁻¹)
  have hq : ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q U ∧
      ∀ w ∈ U, w ≠ 0 → Q w = q w := by
    obtain ⟨C, R, hC, hR, hbound⟩ := hdecay
    obtain ⟨T, hT, hfar⟩ := pohozaev_far_translate D p hR
    let g : ℂ → ℂ := fun t => -t * f (p + t)
    have hg (t : ℂ) (ht : T < ‖t‖) : AnalyticAt ℂ g t := by
      obtain ⟨hext, _, _⟩ := hfar t ht
      have htranslate : AnalyticAt ℂ (fun s : ℂ => p + s) t :=
        analyticAt_const.add analyticAt_id
      have hneg : AnalyticAt ℂ (fun s : ℂ => -s) t := analyticAt_id.neg
      exact hneg.mul ((hf (p + t) hext).comp htranslate)
    have hg_bound (t : ℂ) (ht : T < ‖t‖) : ‖g t‖ ≤ (4 * C) / ‖t‖ := by
      obtain ⟨_, htR, htshift⟩ := hfar t ht
      exact pohozaev_shifted_rescale_bound hC (hT.trans ht) htshift (hbound (p + t) htR)
    obtain ⟨A, hA, hagree⟩ := pohozaev_inverted_rescaling_extension g hT hg hg_bound
    have hlocal (w : ℂ) (hwpos : 0 < ‖w‖) (hwsmall : ‖w‖ < T⁻¹) : A w = q w := by
      calc
        A w = w⁻¹ * g w⁻¹ := hagree w hwpos hwsmall
        _ = q w := by dsimp [g, q]; ring
    exact pohozaev_glue_analytic_at_zero hUo (inv_pos.mpr hT) hA hlocal
      (pohozaev_inverted_pullback_analytic_off_zero D p f hf)
  obtain ⟨Q, hQ, hQeq⟩ := hq
  let k : ℂ → ℂ := fun v => Q (b v) * deriv b v
  have hk : DifferentiableOn ℂ k (Metric.ball 0 1) := by
    intro v hv
    exact (((hQ (b v) (hbb.mapsTo hv)).comp (hb v hv)).mul
      (hb.deriv v hv)).differentiableAt.differentiableWithinAt
  obtain ⟨H, hH⟩ := hk.isExactOn_ball
  refine ⟨fun z => H (a ((z - p)⁻¹)), ?_⟩
  intro z hz
  obtain ⟨hw, hwne, hwz⟩ := hcoord z hz
  have hzp : z - p ≠ 0 := by
    intro h
    apply hwne
    simp [h]
  have hi : HasDerivAt (fun x : ℂ => (x - p)⁻¹) (-1 / (z - p) ^ 2) z := by
    with_unfolding_all exact ((hasDerivAt_id z).sub_const p).inv hzp
  have had : HasDerivAt a (deriv a ((z - p)⁻¹)) ((z - p)⁻¹) :=
    (haa _ hw).differentiableAt.hasDerivAt
  have hHd := hH (a ((z - p)⁻¹)) (hab.mapsTo hw)
  have hc := (hHd.comp _ had).comp z hi
  have hscalar : k (a ((z - p)⁻¹)) * deriv a ((z - p)⁻¹) *
      (-1 / (z - p) ^ 2) = f z := by
    rw [show k (a ((z - p)⁻¹)) = Q ((z - p)⁻¹) * deriv b (a ((z - p)⁻¹)) by
      simp [k, hba.1 hw]]
    rw [hQeq _ hw hwne]
    have hd := hinv_deriv _ hw
    dsimp [q]
    rw [hwz]
    field_simp [hzp]
    calc
      _ = f z * (deriv b (a (z - p)⁻¹) * deriv a (z - p)⁻¹) := by ring_nf
      _ = f z := by rw [hd, mul_one]
  rw [hscalar] at hc
  with_unfolding_all exact hc

/-- Removing the pole from the stress leaves an exact differential in the exterior. -/
theorem BubbleSolution.pohozaev_stress_primitive (b : BubbleSolution) {p : ℂ}
    (hp : p ∈ b.domain.interior) (hstress : AnalyticOnNhd ℂ (pohozaevStress b) b.domain.exterior)
    (hdecay : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖pohozaevStress b z - (z - p)⁻¹‖ ≤ C / ‖z‖ ^ 2) :
    ∃ F : ℂ → ℂ, ∀ z ∈ b.domain.exterior,
      HasDerivAt F (pohozaevStress b z - (z - p)⁻¹) z := by
  refine b.domain.pohozaev_primitive_of_decay hp (fun z => pohozaevStress b z - (z - p)⁻¹)
    ?_ hdecay
  intro z hz
  have hzp : z - p ≠ 0 := by
    intro h
    have hzp' := sub_eq_zero.mp h
    apply hz
    rw [hzp']
    exact subset_closure hp
  have hpole : AnalyticAt ℂ (fun w : ℂ => (w - p)⁻¹) z :=
    (analyticAt_id.sub analyticAt_const).inv hzp
  exact (hstress z hz).sub hpole

#print axioms pohozaev_inverted_pullback_analytic_off_zero
#print axioms pohozaev_glue_analytic_at_zero
#print axioms pohozaev_far_translate
#print axioms pohozaev_shifted_rescale_bound

end RigidityBubbles

#print axioms RigidityBubbles.JordanInterior.pohozaev_primitive_of_decay
#print axioms RigidityBubbles.BubbleSolution.pohozaev_stress_primitive
