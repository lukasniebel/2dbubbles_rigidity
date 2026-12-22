module

public import RigidityBubbles.Conformal.ExteriorTopology
public import RigidityBubbles.Conformal.ExteriorAnalytic
public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import RigidityBubbles.Conformal.JordanInjection
public import RigidityBubbles.Analytic.Basic
public import Mathlib.Topology.ExtendFrom

/-! # Conformal extension to a Jordan boundary

The boundary-extension step of Lemma 5.3 (`lem:perimeter-hardy`).
The short-crosscut estimate and Jordan separation yield Carathéodory's
extension in the required setting, after which inversion returns to the exterior.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace RigidityBubbles

/-- The area formula for an injective holomorphic map on a measurable subset
of the unit disk. The real Jacobian is the squared complex derivative. -/
theorem conformal_image_area_eq {A : Set ℂ} (hA : MeasurableSet A)
    (hAD : A ⊆ unitDisk) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) (hinj : Set.InjOn f A) :
    volume (f '' A) = ∫⁻ z in A, ENNReal.ofReal (‖deriv f z‖ ^ 2) := by
  have hF : ∀ z ∈ A, HasFDerivWithinAt f (fderiv ℝ f z) A z := by
    intro z hz
    exact ((hf z (hAD hz)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℂ)
    hA hF hinj (fun _ => 1)
  rw [setLIntegral_one] at h
  calc
    volume (f '' A) = ∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ f z).det| := by
      simpa only [mul_one] using h
    _ = ∫⁻ z in A, ENNReal.ofReal (‖deriv f z‖ ^ 2) := by
      apply setLIntegral_congr_fun hA
      intro z hz
      dsimp only
      change ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| =
        ENNReal.ofReal (‖deriv f z‖ ^ 2)
      rw [complex_hasDerivAt_real_det ((hf z (hAD hz)).differentiableAt.hasDerivAt)]
      rw [abs_of_nonneg (sq_nonneg _)]

/-- The derivative energy on each measurable subset is bounded by the area
of the bounded target. -/
theorem conformal_derivative_energy_lt_top {U A : Set ℂ}
    (hbounded : Bornology.IsBounded U) (hA : MeasurableSet A)
    (hAD : A ⊆ unitDisk) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) (hb : Set.BijOn f unitDisk U) :
    (∫⁻ z in A, ENNReal.ofReal (‖deriv f z‖ ^ 2)) < ∞ := by
  rw [← conformal_image_area_eq hA hAD hf (hb.injOn.mono hAD)]
  have hfinite : volume U < ∞ := hbounded.measure_lt_top
  apply lt_of_le_of_lt _ hfinite
  apply measure_mono
  rintro y ⟨z, hz, rfl⟩
  exact hb.mapsTo (hAD hz)

/-- The image of a sufficiently small circular crosscut can be made arbitrarily small.
Finite image length provides both endpoints on the target frontier. -/
theorem conformal_short_crosscut {U : Set ℂ} (hU : IsOpen U)
    (hbounded : Bornology.IsBounded U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) (hb : Set.BijOn f unitDisk U)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r ∈ Set.Ioo 0 δ, ∃ η : ℝ → ℂ,
      ContinuousOn η (Set.Icc 0 1) ∧ Set.InjOn η (Set.Ioo 0 1) ∧
      η '' Set.Ioo 0 1 = f '' (unitDisk ∩ Metric.sphere ζ r) ∧
      η 0 ∈ frontier U ∧ η 1 ∈ frontier U ∧
      Metric.diam (η '' Set.Icc 0 1) < ε := by
  let R := min δ 2
  let E : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖deriv f z‖ ^ 2)
  have hR : 0 < R := lt_min hδ (by norm_num)
  have hE : Measurable E := ((measurable_deriv f).norm.pow_const 2).ennreal_ofReal
  have hD : IsOpen unitDisk := isOpen_lt continuous_norm continuous_const
  have henergy : (∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal r * diskCrosscutEnergy E ζ r) < ∞ := by
    rw [lintegral_diskCrosscutEnergy hE hζ R]
    exact conformal_derivative_energy_lt_top hbounded
      (hD.measurableSet.inter Metric.isOpen_ball.measurableSet) Set.inter_subset_left hf hb
  obtain ⟨r, hr, hsmall⟩ := exists_radius_small_crosscut_energy hR hε henergy
  have hr₂ : r < 2 := hr.2.trans_le (min_le_right δ 2)
  let a := -diskCrosscutAngle r
  let b := diskCrosscutAngle r
  obtain ⟨hangle, _, _, hsourceLeft, hsourceRight⟩ := diskCrosscutPoint_disk_angles hζ hr.1 hr₂
  have hab : a < b := (neg_neg_of_pos hangle).trans hangle
  obtain ⟨hγc, hγinj, himage⟩ := diskCrosscutPoint_image hζ hr.1 hr₂
  have hγmap : Set.MapsTo (diskCrosscutPoint ζ r) (Set.Ioo a b) unitDisk := by
    intro t ht
    have hm : diskCrosscutPoint ζ r t ∈
        diskCrosscutPoint ζ r '' Set.Ioo (-diskCrosscutAngle r) (diskCrosscutAngle r) :=
      ⟨t, ht, rfl⟩
    rw [himage] at hm
    exact hm.1
  obtain ⟨v, hderiv, hvc, hvsq⟩ := diskCrosscut_velocity_energy hf hζ hr.1 hr₂
  obtain ⟨hv, hlength⟩ := integrableOn_speed_of_small_square hab hε hvc
    (hvsq.trans_lt hsmall)
  obtain ⟨η, hη, heq, hinc⟩ := continuous_extension_of_integrable_velocity hab hderiv hv
  have hηinj : Set.InjOn η (Set.Ioo a b) := (hb.injOn.comp hγinj hγmap).congr heq.symm
  have hopenImage : η '' Set.Ioo a b = f '' (unitDisk ∩ Metric.sphere ζ r) := by
    calc
      _ = (f ∘ diskCrosscutPoint ζ r) '' Set.Ioo a b := heq.image_eq
      _ = f '' (diskCrosscutPoint ζ r '' Set.Ioo a b) := (Set.image_image f _ _).symm
      _ = _ := congrArg (fun s : Set ℂ => f '' s) himage
  have hfopen := analytic_injOn_unitDisk_isOpenMap hf hb.injOn
  have hleft : η a ∈ frontier U := disk_arc_endpoint_mem_frontier hU hb hfopen hab
    ⟨le_rfl, hab.le⟩ hγc hη hγmap heq
    (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hsourceLeft).ge)
  have hright : η b ∈ frontier U := disk_arc_endpoint_mem_frontier hU hb hfopen hab
    ⟨hab.le, le_rfl⟩ hγc hη hγmap heq
    (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hsourceRight).ge)
  have hdiam := (diam_image_le_integral_velocity hv hinc).trans_lt hlength
  obtain ⟨η', hc, hi, ho, hclosed, hzero, hone⟩ := rescale_crosscut_to_unitInterval hab hη hηinj
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left δ 2)⟩, η', hc, hi, ho.trans hopenImage, ?_, ?_, ?_⟩
  · rwa [hzero]
  · rwa [hone]
  · rwa [hclosed]

/-- Jordan separation locates the image of a small disk cap on the bounded side
of the short crosscut and its small target boundary arc. -/
theorem conformal_jordan_small_cap {U : Set ℂ} (hU : IsOpen U)
    (hbounded : Bornology.IsBounded U)
    (hJ : Nonempty (Metric.sphere (0 : ℂ) 1 ≃ₜ frontier U))
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f unitDisk) (hb : Set.BijOn f unitDisk U)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ unitDisk, ∀ w ∈ unitDisk,
      dist z ζ < δ → dist w ζ < δ → dist (f z) (f w) < ε := by
  have h0 : (0:ℂ) ∈ unitDisk := by simp [unitDisk]
  obtain ⟨d,hd,hdu⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hb.mapsTo h0))
  let a := min (ε/3) (d/2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨b,hb',hloop⟩ := JordanCrosscut.close_crosscut hU hJ ha
  obtain ⟨r,hr,η,hc,hi,he,h₀,h₁,hs⟩ :=
    conformal_short_crosscut hU hbounded hf hb hζ hb' zero_lt_one
  have him : η '' Set.Ioo 0 1 ⊆ U := by
    rw [he]
    exact (hb.mapsTo.mono_left Set.inter_subset_left).image_subset
  obtain ⟨K,hK,hsub,hsmall,hcut⟩ := hloop η hc hi him h₀ h₁ hs
  obtain ⟨A,hA,_,hAU,hfr⟩ := hK.inside hsub hU hbounded ⟨_, hb.mapsTo h0⟩ hJ
  have hbound (z : ℂ) (hz : z ∈ A) : dist z (η 0) ≤ a := by
    rw [dist_eq_norm]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (hbounded.subset hAU)
      (f := fun w => w - η 0) (differentiable_id.sub_const _).diffContOnCl _ (subset_closure hz)
    intro w hw
    rw [hfr] at hw
    exact (dist_eq_norm w (η 0)) ▸ (Metric.mem_ball.mp (hsmall hw)).le
  have hout : f 0 ∉ A := by
    intro h
    have hdist : dist (η 0) (f 0) < d := by
      rw [dist_comm]
      exact (hbound _ h).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    rw [hU.frontier_eq] at h₀
    exact h₀.2 (hdu hdist)
  have hs' := JordanCrosscut.cap_inside hA hf hb hζ hr
    (by rw [hfr,hcut,he]) hout
  refine ⟨r,hr.1,?_⟩
  intro z hz w hw hzd hwd
  have h1 := hbound _ (hs' ⟨z,⟨hz,hzd⟩,rfl⟩)
  have h2 := hbound _ (hs' ⟨w,⟨hw,hwd⟩,rfl⟩)
  linarith [dist_triangle_right (f z) (f w) (η 0), show a ≤ ε/3 from min_le_left _ _]

/-- Small cap images give a continuous extension, and properness and compactness
identify its sphere image as the entire target frontier. -/
theorem conformal_extension_of_small_caps {U : Set ℂ} (hU : IsOpen U)
    (_hbounded : Bornology.IsBounded U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) (hb : Set.BijOn f unitDisk U)
    (hcaps : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ ε > 0,
      ∃ δ > 0, ∀ z ∈ unitDisk, ∀ w ∈ unitDisk,
        dist z ζ < δ → dist w ζ < δ → dist (f z) (f w) < ε) :
    ∃ G : ℂ → ℂ, ContinuousOn G (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn G f unitDisk ∧
      G '' Metric.sphere (0 : ℂ) 1 = frontier U := by
  have hD : unitDisk = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [unitDisk, Metric.mem_ball]
  have hcl : closure unitDisk = Metric.closedBall (0 : ℂ) 1 := by
    rw [hD, closure_ball _ one_ne_zero]
  have hs : Metric.sphere (0 : ℂ) 1 = closure unitDisk \ unitDisk := by
    rw [hD, ← Metric.isOpen_ball.frontier_eq, frontier_ball _ one_ne_zero]
  let G := extendFrom unitDisk f
  have heq : Set.EqOn G f unitDisk := fun z hz => extendFrom_extends hf.continuousOn z hz
  have hG : ContinuousOn G (closure unitDisk) := by
    apply continuousOn_extendFrom Set.Subset.rfl
    intro z hz
    by_cases h : z ∈ unitDisk
    · exact ⟨f z, hf.continuousOn z h⟩
    have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := by rw [hs]; exact ⟨hz, h⟩
    apply CompleteSpace.complete
    refine Metric.cauchy_iff.mpr ⟨(mem_closure_iff_nhdsWithin_neBot.mp hz).map _, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hdiam⟩ := hcaps z hz' ε hε
    have hm : Metric.ball z δ ∩ unitDisk ∈ 𝓝[unitDisk] z :=
      Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Set.Subset.rfl⟩
    refine ⟨_, Filter.image_mem_map hm, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hdiam x hx.2 y hy.2 hx.1 hy.1
  have hmap : Set.MapsTo G unitDisk U := fun z hz => heq hz ▸ hb.mapsTo hz
  have him : G '' unitDisk = U := heq.image_eq.trans hb.image_eq
  have hcompact : IsCompact (closure unitDisk) := by rw [hcl]; exact isCompact_closedBall _ _
  have hsurj : closure U ⊆ G '' closure unitDisk :=
    closure_minimal (him ▸ Set.image_mono subset_closure) (hcompact.image_of_continuousOn hG).isClosed
  refine ⟨G, hcl ▸ hG, heq, ?_⟩
  rw [hs, hU.frontier_eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hmap.closure_of_continuousOn hG hx.1, ?_⟩
    intro hxu
    obtain ⟨z, hz, he⟩ := hb.surjOn hxu
    have hne : z ≠ x := fun h => hx.2 (h ▸ hz)
    have hd := dist_pos.mpr hne
    let S : Set unitDisk := {w | (w : ℂ) ∈ Metric.ball z (dist z x / 2)}
    have hS : IsOpen S := Metric.isOpen_ball.preimage continuous_subtype_val
    have hop := analytic_injOn_unitDisk_isOpenMap hf hb.injOn S hS
    have hm : G x ∈ (fun w : unitDisk => f w) '' S := by
      exact ⟨⟨z,hz⟩, by simp [S, Metric.mem_ball, hd], he⟩
    have hxlim : Filter.Tendsto G (𝓝[unitDisk] x) (𝓝 (G x)) :=
      (hG x hx.1).mono subset_closure
    have := mem_closure_iff_nhdsWithin_neBot.mp hx.1
    have hball : Metric.ball x (dist z x / 2) ∈ 𝓝[unitDisk] x :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (half_pos hd))
    obtain ⟨y, hy, hyb, w, hw, hwy⟩ :=
      (eventually_mem_nhdsWithin.and
        ((Filter.eventually_mem_set.mpr hball).and (hxlim.eventually
          (hop.eventually_mem hm)))).exists
    have he' : (w : ℂ) = y := hb.injOn w.property hy (hwy.trans (heq hy))
    have hw' : dist (w : ℂ) z < dist z x / 2 := hw
    rw [he', dist_comm] at hw'
    have hy' : dist y x < dist z x / 2 := hyb
    linarith [dist_triangle z y x]
  · rintro y ⟨hy, hy'⟩
    obtain ⟨z, hz, rfl⟩ := hsurj hy
    exact ⟨z, ⟨hz, fun h => hy' (hmap h)⟩, rfl⟩

/-- A conformal map with a continuous Jordan extension cannot identify two
sphere points. Such an identification would collapse a full boundary arc. -/
theorem conformal_jordan_extension_injOn {U : Set ℂ} (hU : IsOpen U)
    (hbounded : Bornology.IsBounded U)
    (hJ : Nonempty (Metric.sphere (0 : ℂ) 1 ≃ₜ frontier U))
    {f G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f unitDisk) (hb : Set.BijOn f unitDisk U)
    (hG : ContinuousOn G (Metric.closedBall (0 : ℂ) 1)) (heq : Set.EqOn G f unitDisk)
    (hrange : G '' Metric.sphere (0 : ℂ) 1 = frontier U) :
    Set.InjOn G (Metric.sphere (0 : ℂ) 1) := by
  exact JordanCrosscut.no_chord hU hbounded hJ (hb.congr heq.symm)
    (hf.differentiableOn.congr heq) hG (Set.mapsTo_iff_image_subset.mpr hrange.subset)

/-- Carathéodory extension for a disk map onto a bounded Jordan domain. -/
theorem conformal_jordan_extension {U : Set ℂ} (hU : IsOpen U)
    (hbounded : Bornology.IsBounded U)
    (hJ : Nonempty (Metric.sphere (0 : ℂ) 1 ≃ₜ frontier U))
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f unitDisk) (hb : Set.BijOn f unitDisk U) :
    ∃ G : ℂ → ℂ, ContinuousOn G (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn G f unitDisk ∧ Set.BijOn G (Metric.sphere (0 : ℂ) 1) (frontier U) := by
  obtain ⟨G, hG, heq, hImage⟩ := conformal_extension_of_small_caps hU hbounded hf hb
    (fun ζ hζ ε hε => conformal_jordan_small_cap hU hbounded hJ hf hb hζ hε)
  refine ⟨G, hG, heq, ?_⟩
  refine ⟨?_, conformal_jordan_extension_injOn hU hbounded hJ hf hb hG heq hImage, ?_⟩
  · intro z hz
    rw [← hImage]
    exact ⟨z, hz, rfl⟩
  · intro y hy
    rw [← hImage] at hy
    exact hy

/-- Inversion carries the Jordan frontier bijectively onto the frontier of
the inverted exterior. Adjoining zero makes it an interior point. -/
private theorem exterior_inverted_frontier {E : Set ℂ} (hE : IsClosed E)
    (hzero : (0 : ℂ) ∈ interior E) (hU : IsOpen ({0} ∪ Inv.inv '' Eᶜ)) :
    Set.BijOn Inv.inv (frontier E) (frontier ({0} ∪ Inv.inv '' Eᶜ)) := by
  let U := {0} ∪ Inv.inv '' Eᶜ
  have hout : Set.MapsTo Inv.inv Eᶜ U := fun z hz => Or.inr ⟨z, hz, rfl⟩
  have hback : Set.MapsTo Inv.inv ({0}ᶜ ∩ U) Eᶜ := by
    rintro w ⟨hw0, hw | ⟨z, hz, rfl⟩⟩
    · exact (hw0 hw).elim
    · simpa only [inv_inv] using hz
  have hf : Set.MapsTo Inv.inv (frontier E) (frontier U) := by
    intro z hz
    have hz0 : z ≠ 0 := fun he => hz.2 (he.symm ▸ hzero)
    rw [← frontier_compl E, hE.isOpen_compl.frontier_eq] at hz
    change IsOpen U at hU
    rw [hU.frontier_eq]
    refine ⟨(continuousAt_inv₀ hz0).continuousWithinAt.mem_closure hz.1 hout, ?_⟩
    intro hi
    have h := hback (show z⁻¹ ∈ {0}ᶜ ∩ U from ⟨inv_ne_zero hz0, hi⟩)
    rw [inv_inv] at h
    exact hz.2 h
  have hg : Set.MapsTo Inv.inv (frontier U) (frontier E) := by
    intro w hw
    change IsOpen U at hU
    rw [hU.frontier_eq] at hw
    have hw0 : w ≠ 0 := fun he => hw.2 (Or.inl he)
    have hcl : w ∈ closure ({0}ᶜ ∩ U) := isOpen_compl_singleton.inter_closure ⟨hw0, hw.1⟩
    rw [← frontier_compl E, hE.isOpen_compl.frontier_eq]
    refine ⟨(continuousAt_inv₀ hw0).continuousWithinAt.mem_closure hcl hback, ?_⟩
    intro hi
    exact hw.2 (Or.inr ⟨w⁻¹, hi, inv_inv w⟩)
  exact ⟨hf, Set.injOn_of_injective inv_injective, fun z hz => ⟨z⁻¹, hg hz, inv_inv z⟩⟩

/-- The inverted boundary has a circle parametrization by compactness. -/
private theorem exterior_inverted_jordan {E U : Set ℂ} (hE : FilledRectifiableJordanSet E)
    (hzero : (0 : ℂ) ∈ interior E) (hfront : Set.BijOn Inv.inv (frontier E) (frontier U)) :
    Nonempty (Metric.sphere (0 : ℂ) 1 ≃ₜ frontier U) := by
  obtain ⟨γ, hγ, hp, hi, hr⟩ := hE.2.2.2.1
  obtain ⟨f, hf, hfi, hfr⟩ := periodic_circle_parametrization hγ hp hi
  have hc : Continuous (Inv.inv ∘ f) := by
    apply hf.inv₀
    intro x hx
    have hfx : f x ∈ frontier E := by rw [← hr, ← hfr]; exact Set.mem_range_self x
    exact hfx.2 (hx.symm ▸ hzero)
  have himage : Set.range (Inv.inv ∘ f) = frontier U := by
    rw [Set.range_comp, hfr, hr, hfront.image_eq]
  have he := (hc.isClosedEmbedding (inv_injective.comp hfi)).isEmbedding.toHomeomorph
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  exact ⟨e.symm.trans (he.trans (Homeomorph.setCongr himage))⟩

/-- Reciprocal coordinates remove the Laurent pole and give an analytic
disk bijection whose value at the center is zero. -/
private theorem exterior_inverted_disk_map {E : Set ℂ} (hzero : (0 : ℂ) ∈ E)
    (F : ExteriorMap E) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f unitDisk ∧ Set.BijOn f unitDisk ({0} ∪ Inv.inv '' Eᶜ) ∧
      f 0 = 0 ∧ ∀ z ∈ exteriorDisk, f z⁻¹ = (F.φ z)⁻¹ := by
  obtain ⟨R, hR, _, hreg⟩ := F.exists_analytic_laurent_regular_part
  let B := fun w : ℂ => (F.c : ℂ) * (1 + w * R w)
  let f := fun w : ℂ => w / B w
  have hc : (F.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr F.positive.ne'
  have hne (z : ℂ) (hz : z ∈ exteriorDisk) : z ≠ 0 :=
    norm_pos_iff.mp (lt_trans zero_lt_one hz)
  have hφ (z : ℂ) (hz : z ∈ exteriorDisk) : F.φ z ≠ 0 := by
    intro he
    exact F.bijective.mapsTo hz (he.symm ▸ hzero)
  have hin (z : ℂ) (hz : z ∈ exteriorDisk) : z⁻¹ ∈ unitDisk := by
    change ‖z⁻¹‖ < 1
    rw [norm_inv]
    exact (inv_lt_one₀ (norm_pos_iff.mpr (hne z hz))).mpr hz
  have hout (w : ℂ) (hw : w ∈ unitDisk) (hw0 : w ≠ 0) : w⁻¹ ∈ exteriorDisk := by
    change 1 < ‖w⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
  have hB (z : ℂ) (hz : z ∈ exteriorDisk) : B z⁻¹ = z⁻¹ * F.φ z := by
    unfold B
    rw [hreg z hz]
    field_simp [hne z hz]
    ring
  have hBne (w : ℂ) (hw : w ∈ unitDisk) : B w ≠ 0 := by
    by_cases hw0 : w = 0
    · simp [B, hw0, hc]
    · have h := hout w hw hw0
      have he := hB _ h
      rw [inv_inv] at he
      rw [he]
      exact mul_ne_zero hw0 (hφ _ h)
  have ha : AnalyticOnNhd ℂ f unitDisk := by
    intro w hw
    have hBw : AnalyticAt ℂ B w :=
      analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul (hR w hw)))
    exact analyticAt_id.div hBw (hBne w hw)
  have heq (z : ℂ) (hz : z ∈ exteriorDisk) : f z⁻¹ = (F.φ z)⁻¹ := by
    unfold f
    rw [hB z hz, div_mul_eq_div_div, div_self (inv_ne_zero (hne z hz)), one_div]
  have hf (w : ℂ) (hw : w ∈ unitDisk) (hw0 : w ≠ 0) : f w = (F.φ w⁻¹)⁻¹ := by
    simpa only [inv_inv] using heq _ (hout w hw hw0)
  have hf0 : f 0 = 0 := zero_div _
  have hfn (w : ℂ) (hw : w ∈ unitDisk) (hw0 : w ≠ 0) : f w ≠ 0 :=
    div_ne_zero hw0 (hBne w hw)
  have hmap : Set.MapsTo f unitDisk ({0} ∪ Inv.inv '' Eᶜ) := by
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl (hw0.symm ▸ hf0)
    · exact Or.inr ⟨F.φ w⁻¹, F.bijective.mapsTo (hout w hw hw0), (hf w hw hw0).symm⟩
  have hinj : Set.InjOn f unitDisk := by
    intro w hw v hv he
    by_cases hw0 : w = 0
    · subst w
      by_contra h
      exact hfn v hv (fun e => h e.symm) (he.symm.trans hf0)
    by_cases hv0 : v = 0
    · subst v
      exact (hfn w hw hw0 (he.trans hf0)).elim
    rw [hf w hw hw0, hf v hv hv0] at he
    exact inv_injective (F.bijective.injOn (hout w hw hw0) (hout v hv hv0)
      (inv_injective he))
  have hsurj : Set.SurjOn f unitDisk ({0} ∪ Inv.inv '' Eᶜ) := by
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact ⟨0, by simp [unitDisk], hf0.trans (Set.mem_singleton_iff.mp hy).symm⟩
    · obtain ⟨z, hz, rfl⟩ := F.bijective.surjOn hx
      exact ⟨z⁻¹, hin z hz, heq z hz⟩
  exact ⟨f, ha, ⟨hmap, hinj, hsurj⟩, hf0, heq⟩

/-- The normalized exterior map has a continuous extension to the closed
exterior with a bijective restriction to the Jordan boundary. -/
theorem exterior_jordan_extension {E : Set ℂ} (hE : FilledRectifiableJordanSet E)
    (hzero : (0 : ℂ) ∈ interior E) (F : ExteriorMap E) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖} ∧
      Set.EqOn Φ F.φ exteriorDisk ∧
      Set.BijOn Φ (Metric.sphere (0 : ℂ) 1) (frontier E) := by
  let U := {0} ∪ Inv.inv '' Eᶜ
  have ho : IsOpen U := by
    simpa only [U, sub_zero] using isOpen_inverted_exterior hE.1 hzero
  have hb : Bornology.IsBounded U := by
    obtain ⟨r, hr⟩ := inverted_exterior_subset_ball hzero
    apply (Metric.isBounded_ball (x := (0 : ℂ)) (r := r)).subset
    simpa only [U, sub_zero] using hr
  have hfront : Set.BijOn Inv.inv (frontier E) (frontier U) :=
    exterior_inverted_frontier hE.1.isClosed hzero ho
  have hJ := exterior_inverted_jordan hE hzero hfront
  obtain ⟨f, ha, hbij, hf0, hf⟩ := exterior_inverted_disk_map (interior_subset hzero) F
  obtain ⟨G, hG, heq, hGbij⟩ := conformal_jordan_extension ho hb hJ ha hbij
  have hs : Set.BijOn Inv.inv (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
    have hm : Set.MapsTo Inv.inv (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp hz, inv_one]
    exact ⟨hm, Set.injOn_of_injective inv_injective, fun z hz => ⟨z⁻¹, hm hz, inv_inv z⟩⟩
  have hext (z : ℂ) (hz : z ∈ exteriorDisk) : G z⁻¹ = (F.φ z)⁻¹ := by
    have hi : z⁻¹ ∈ unitDisk := by
      change ‖z⁻¹‖ < 1
      rw [norm_inv]
      exact (inv_lt_one₀ (lt_trans zero_lt_one hz)).mpr hz
    exact (heq hi).trans (hf z hz)
  have hne (z : ℂ) (hz : 1 ≤ ‖z‖) : G z⁻¹ ≠ 0 := by
    rcases lt_or_eq_of_le hz with hlt | hnorm
    · have hi : z⁻¹ ∈ unitDisk := by
        change ‖z⁻¹‖ < 1
        rw [norm_inv]
        exact (inv_lt_one₀ (lt_trans zero_lt_one hlt)).mpr hlt
      rw [heq hi]
      intro h
      have hinv := hbij.injOn hi (show (0 : ℂ) ∈ unitDisk by simp [unitDisk])
        (h.trans hf0.symm)
      exact inv_ne_zero (norm_pos_iff.mp (lt_trans zero_lt_one hlt)) hinv
    · have hw := hGbij.mapsTo (hs.mapsTo (mem_sphere_zero_iff_norm.mpr hnorm.symm))
      rw [ho.frontier_eq] at hw
      intro h
      exact hw.2 (Or.inl h)
  have hc : ContinuousOn (fun z : ℂ => (G z⁻¹)⁻¹) {z | 1 ≤ ‖z‖} := by
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z | 1 ≤ ‖z‖} :=
      continuousOn_id.inv₀ fun _ hz => norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
    have hm : Set.MapsTo (fun z : ℂ => z⁻¹) {z | 1 ≤ ‖z‖}
        (Metric.closedBall (0 : ℂ) 1) := by
      intro z hz
      apply mem_closedBall_zero_iff.mpr
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz
    exact (hG.comp' hi hm).inv₀ hne
  have hinv : Set.BijOn Inv.inv (frontier U) (frontier E) :=
    hfront.symm ⟨fun z _ => inv_inv z, fun z _ => inv_inv z⟩
  refine ⟨fun z => (G z⁻¹)⁻¹, hc, ?_, hinv.comp (hGbij.comp hs)⟩
  intro z hz
  exact (congrArg Inv.inv (hext z hz)).trans (inv_inv _)

/-- If the origin lies inside the omitted set, the boundary extension of the exterior
map has no zeros. -/
theorem exterior_extension_ne_zero {E : Set ℂ} (hzero : (0 : ℂ) ∈ interior E)
    (F : ExteriorMap E) {Φ : ℂ → ℂ} (heq : Set.EqOn Φ F.φ exteriorDisk)
    (hb : Set.BijOn Φ (Metric.sphere (0 : ℂ) 1) (frontier E)) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → Φ z ≠ 0 := by
  intro z hz h0
  rcases lt_or_eq_of_le hz with hlt | hnorm
  · have h := F.bijective.mapsTo (show z ∈ exteriorDisk from hlt)
    rw [← heq (show z ∈ exteriorDisk from hlt), h0] at h
    exact h (interior_subset hzero)
  · have h := hb.mapsTo (mem_sphere_zero_iff_norm.mpr hnorm.symm)
    rw [h0] at h
    exact h.2 hzero

end RigidityBubbles
