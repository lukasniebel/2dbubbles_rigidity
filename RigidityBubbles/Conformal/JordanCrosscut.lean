module

public import RigidityBubbles.Geometry.Green.Curve.Jordan.Separation
public import RigidityBubbles.Conformal.ShortCrosscut
public import Mathlib.Analysis.Complex.AbsMax

/-! # Separation by a Jordan loop in the closure of a Jordan domain

These lemmas convert the planar separation theorem to complex coordinates.
They apply both to the small loops made by circular crosscuts and to the
image of a chord whose endpoints have the same boundary value.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Topology

namespace RigidityBubbles.JordanCrosscut

/-- A simple closed curve in complex coordinates. -/
def Simple (K : Set ℂ) : Prop :=
  ∃ g : Circle → ℂ, Continuous g ∧ Function.Injective g ∧ range g = K

/-- The two open sides in the complex plane, with the bounded side first. -/
theorem Simple.sides {K : Set ℂ} (hK : Simple K) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B ∧ Disjoint A B ∧
      A ∪ B = Kᶜ ∧ frontier A = K ∧ frontier B = K := by
  obtain ⟨g,hg,hgi,rfl⟩ := hK
  let L := JordanCurve.Arcs.complexLIE
  let H : ℂ ≃ₜ Green.Point := L.toHomeomorph
  have hJ : Green.IsJordanCurve (H '' range g) :=
    ⟨H ∘ g, H.continuous.comp hg, H.injective.comp hgi, range_comp _ _⟩
  obtain ⟨A,B,hA,hB,hAc,hBc,hAb,hBb,hd,hc,ha,hb,-⟩ := Green.jordan_separation hJ
  have hI : H.symm '' (H '' range g) = range g := by simp [image_image]
  refine ⟨H.symm '' A, H.symm '' B, H.symm.isOpenMap _ hA, H.symm.isOpenMap _ hB,
    hAc.image _ H.symm.continuous.continuousOn, hBc.image _ H.symm.continuous.continuousOn,
    L.symm.isometry.lipschitzWith.isBounded_image hAb, ?_,
    disjoint_image_of_injective H.symm.injective hd, ?_, ?_, ?_⟩
  · intro h
    apply hBb
    have hi : H '' (H.symm '' B) = B := by simp [image_image]
    rw [← hi]
    exact L.isometry.lipschitzWith.isBounded_image h
  · rw [← image_union, hc, H.symm.image_compl, hI]
  · rw [← H.symm.image_frontier, ha, hI]
  · rw [← H.symm.image_frontier, hb, hI]

/-- Removing the closure of a bounded Jordan domain leaves a connected,
unbounded exterior with the entire complementary set as its closure. -/
theorem outside {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hn : U.Nonempty) (hj : Nonempty (sphere (0 : ℂ) 1 ≃ₜ frontier U)) :
    ∃ B : Set ℂ, B ⊆ (closure U)ᶜ ∧ IsConnected B ∧ ¬ Bornology.IsBounded B ∧
      Uᶜ ⊆ closure B := by
  obtain ⟨e⟩ := hj
  have hJ : Simple (frontier U) := by
    refine ⟨fun x => e x, continuous_subtype_val.comp e.continuous,
      Subtype.val_injective.comp e.injective, ?_⟩
    ·
      ext z
      exact ⟨by rintro ⟨x,rfl⟩; exact (e x).property,
        fun hz => ⟨e.symm ⟨z,hz⟩, by simp⟩⟩
  obtain ⟨A,B,-,-,hAc,hBc,-,hBb,-,hc,-,hfr⟩ := hJ.sides
  have hcov : A ∪ B = U ∪ (closure U)ᶜ := by
    rw [hc, compl_frontier_eq_union_interior, ho.interior_eq, interior_compl]
  have hdis : Disjoint U (closure U)ᶜ := disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
  have hsep (X : Set ℂ) (hx : IsConnected X) (hs : X ⊆ A ∪ B) :
      X ⊆ U ∨ X ⊆ (closure U)ᶜ :=
    hx.isPreconnected.subset_or_subset ho isClosed_closure.isOpen_compl hdis (hcov ▸ hs)
  have hBo := (hsep B hBc subset_union_right).resolve_left (fun h => hBb (hb.subset h))
  have hAi := (hsep A hAc subset_union_left).resolve_right (by
    intro h
    obtain ⟨z,hz⟩ := hn
    have hz' : z ∈ A ∪ B := hcov.symm.subset (Or.inl hz)
    exact (union_subset h hBo hz') (subset_closure hz))
  refine ⟨B,hBo,hBc,hBb,?_⟩
  intro x hx
  by_cases h : x ∈ frontier U
  · exact frontier_subset_closure (hfr.symm ▸ h : x ∈ frontier B)
  rcases hc.symm.subset h with ha|hb'
  · exact (hx (hAi ha)).elim
  · exact subset_closure hb'

/-- The bounded side of a loop in the closure stays inside the original
domain. This only uses connectedness of the original exterior. -/
theorem Simple.inside {U K : Set ℂ} (hK : Simple K) (hk : K ⊆ closure U)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hj : Nonempty (sphere (0 : ℂ) 1 ≃ₜ frontier U)) :
    ∃ A : Set ℂ, IsOpen A ∧ A.Nonempty ∧ A ⊆ U ∧ frontier A = K := by
  obtain ⟨A,B,hA,hB,hAc,-,hAb,-,hd,hc,ha,-⟩ := hK.sides
  obtain ⟨V,hV,hVc,hVb,hcl⟩ := outside ho hb hn hj
  have hVK : V ⊆ A ∪ B := by rw [hc]; exact hV.trans (compl_subset_compl.mpr hk)
  have hVB := (hVc.isPreconnected.subset_or_subset hA hB hd hVK).resolve_left
    (fun h => hVb (hAb.subset h))
  have hsub : closure V ⊆ Aᶜ := closure_minimal
    (fun _ hx hy => disjoint_left.mp hd hy (hVB hx)) hA.isClosed_compl
  exact ⟨A,hA,hAc.nonempty,fun _ hx => Classical.byContradiction fun h => hsub (hcl h) hx,ha⟩

/-- A loop injective up to identification of its endpoints descends to a circle. -/
theorem simple_interval {T : ℝ} (hT : 0 < T) {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc 0 T)) (hi : InjOn γ (Ico 0 T)) (he : γ 0 = γ T) :
    Simple (γ '' Ico 0 T) := by
  let : Fact (0 < T) := ⟨hT⟩
  let f : AddCircle T → ℂ := AddCircle.liftIco T 0 γ
  have hfc : Continuous f := AddCircle.liftIco_zero_continuous he hc
  have hfi : Function.Injective f := by
    intro s t hst
    apply (AddCircle.equivIco T 0).injective
    apply Subtype.ext
    exact hi (by simpa using (AddCircle.equivIco T 0 s).property)
      (by simpa using (AddCircle.equivIco T 0 t).property) hst
  let e := AddCircle.homeomorphCircle hT.ne'
  refine ⟨f ∘ e.symm, hfc.comp e.symm.continuous, hfi.comp e.symm.injective, ?_⟩
  rw [e.symm.surjective.range_comp]
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    exact ⟨AddCircle.equivIco T 0 s, by simpa using (AddCircle.equivIco T 0 s).property, rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨(t : AddCircle T), AddCircle.liftIco_zero_coe_apply ht⟩

/-- Joining two arcs with disjoint interiors gives a simple closed curve. -/
theorem simple_join {η γ : ℝ → ℂ} (hη : ContinuousOn η (Icc 0 1))
    (hi : InjOn η (Ioo 0 1)) (hγ : ContinuousOn γ (Icc 0 1))
    (hj : InjOn γ (Icc 0 1)) (h₀ : γ 0 = η 0) (h₁ : γ 1 = η 1)
    (hd : Disjoint (η '' Ioo 0 1) (γ '' Icc 0 1)) :
    Simple (η '' Ioo 0 1 ∪ γ '' Icc 0 1) := by
  let F (t : ℝ) := if t ≤ 1 then γ t else η (2 - t)
  have hF : ContinuousOn F (Icc 0 2) := by
    apply ContinuousOn.if
    · rintro x ⟨_, hx⟩
      change x ∈ frontier (Iic (1 : ℝ)) at hx
      rw [frontier_Iic, mem_singleton_iff] at hx
      simpa [hx, show (2 : ℝ)-1 = 1 by norm_num] using h₁
    · refine hγ.mono fun t ht => ⟨ht.1.1,?_⟩
      exact closure_minimal (Subset.refl (Iic 1)) isClosed_Iic ht.2
    · apply hη.comp (by fun_prop : ContinuousOn (fun t : ℝ => 2 - t) _)
      rintro t ⟨ht, ht'⟩
      have h : 1 ≤ t := closure_minimal (t := Ici 1)
        (fun _ ha => le_of_not_ge ha) isClosed_Ici ht'
      exact ⟨by linarith [ht.2], by linarith⟩
  have hx (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 2) (h : ¬t ≤ 1) : 2-t ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [ht.2],by linarith⟩
  have hinj : InjOn F (Ico 0 2) := by
    intro x hxx y hyy he
    unfold F at he
    split_ifs at he with h h' h'
    · exact hj ⟨hxx.1,h⟩ ⟨hyy.1,h'⟩ he
    · exact (disjoint_left.mp hd ⟨_,hx y hyy h',he.symm⟩ ⟨x,⟨hxx.1,h⟩,rfl⟩).elim
    · exact (disjoint_left.mp hd ⟨_,hx x hxx h,rfl⟩ ⟨y,⟨hyy.1,h'⟩,he.symm⟩).elim
    · linarith [hi (hx x hxx h) (hx y hyy h') he]
  have him : F '' Ico 0 2 = η '' Ioo 0 1 ∪ γ '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      unfold F
      split_ifs with h
      · exact Or.inr ⟨t,⟨ht.1,h⟩,rfl⟩
      · exact Or.inl ⟨_,hx t ht h,rfl⟩
    · rintro _ (⟨t,⟨ht,ht'⟩,rfl⟩|⟨t,⟨ht,ht'⟩,rfl⟩)
      · exact ⟨2-t,⟨by linarith,by linarith⟩, by simp [F, show ¬ 2-t ≤ 1 by linarith]⟩
      · exact ⟨t,⟨ht,by linarith⟩,by simp [F,ht']⟩
  rw [← him]
  exact simple_interval (by norm_num) hF hinj (by norm_num [F,h₀])

/-- Nearby distinct points of a Jordan curve are joined on the curve by an
injective arc of uniformly small diameter. -/
theorem small_arc {K : Set ℂ} (e : Circle ≃ₜ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y < δ →
      ∃ γ : ℝ → ℂ, Continuous γ ∧ InjOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        γ '' Icc 0 1 ⊆ K ∩ ball x ε := by
  have hm (u v w : Circle) : dist (u*v) (u*w) = dist v w := by
    change dist (↑(u*v) : ℂ) (↑(u*w) : ℂ) = dist (v:ℂ) (w:ℂ)
    simp only [Circle.coe_mul, dist_eq_norm, ← mul_sub, norm_mul,
      Circle.norm_coe,one_mul]
  have : CompactSpace K := e.compactSpace
  obtain ⟨d,hd,hde⟩ := uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) ε hε
  obtain ⟨b,hb,hb'⟩ := continuousAt_iff.mp (Circle.exp.continuous.continuousAt (x := 0)) d hd
  obtain ⟨c,hc,hc'⟩ := continuousAt_iff.mp (Complex.continuousAt_arg Complex.one_mem_slitPlane)
    (min b Real.pi) (lt_min hb Real.pi_pos)
  obtain ⟨δ,hδ,hδ'⟩ := uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) c hc
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hne hxy
  let u := e.symm ⟨x,hx⟩
  let v := e.symm ⟨y,hy⟩
  let a := (↑(v/u) : ℂ).arg
  have ha : |a| < min b Real.pi := by
    have hv : dist (v/u) (1 : Circle) < c := by
      rw [← hm u, mul_div_cancel, mul_one]
      exact (hδ' (a := ⟨y,hy⟩) (b := ⟨x,hx⟩)
        (by rw [Subtype.dist_eq, dist_comm]; exact hxy))
    have hh := hc' (x := (↑(v/u) : ℂ)) hv
    simpa [a,Real.dist_eq] using hh
  have he : Circle.exp a = v/u := Circle.exp_arg _
  have hne' : a ≠ 0 := by
    intro hz
    rw [hz,Circle.exp_zero,eq_comm,div_eq_one] at he
    apply hne
    exact congrArg Subtype.val (e.symm.injective he.symm)
  let γ (t : ℝ) := u * Circle.exp (t*a)
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t*a| < min b Real.pi := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg a) ht.2).trans_lt ha
  have ht' (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : t*a ∈ Ioc (-Real.pi) Real.pi :=
    let p := abs_lt.mp (lt_min_iff.mp (ht t h)).2
    ⟨p.1,p.2.le⟩
  refine ⟨fun t => e (γ t), continuous_subtype_val.comp (e.continuous.comp
    (continuous_const.mul (Circle.exp.continuous.comp (continuous_id.mul continuous_const)))),
    ?_, ?_, ?_, ?_⟩
  · intro s hs t ht'₀ hst
    have h : γ s = γ t := e.injective (Subtype.ext hst)
    apply mul_right_cancel₀ hne'
    exact Circle.exp_injOn_Ioc (by linarith) (ht' s hs) (ht' t ht'₀) (mul_left_cancel h)
  · simp [γ,u]
  · simp [γ,he,mul_div_cancel,v]
  · rintro _ ⟨t,ht₀,rfl⟩
    refine ⟨(e _).property,?_⟩
    have hl := hb' (x := t*a) (by simpa [Real.dist_eq] using (lt_min_iff.mp (ht t ht₀)).1)
    have hl' : dist (γ t) u < d := by simpa [γ] using (hm u _ _).trans_lt hl
    have he' := hde hl'
    rw [Subtype.dist_eq, show e u = ⟨x,hx⟩ from e.apply_symm_apply _] at he'
    exact he'

/-- A crosscut with close endpoints can be closed by a short boundary arc.
If the two limits coincide no extra arc is needed. -/
theorem close_crosscut {U : Set ℂ} (ho : IsOpen U)
    (hj : Nonempty (sphere (0:ℂ) 1 ≃ₜ frontier U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ η : ℝ → ℂ, ContinuousOn η (Icc 0 1) → InjOn η (Ioo 0 1) →
      η '' Ioo 0 1 ⊆ U → η 0 ∈ frontier U → η 1 ∈ frontier U →
      diam (η '' Icc 0 1) < δ → ∃ K : Set ℂ, Simple K ∧ K ⊆ closure U ∧
        K ⊆ ball (η 0) ε ∧ K ∩ U = η '' Ioo 0 1 := by
  obtain ⟨d,hd,harc⟩ := small_arc hj.some hε
  refine ⟨min d ε, lt_min hd hε, ?_⟩
  intro η hc hi hu h₀ h₁ hs
  have hb := (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (η t) (η 0) < min d ε :=
    (dist_le_diam_of_mem hb ⟨_,ht,rfl⟩ ⟨0,by norm_num,rfl⟩).trans_lt hs
  have hη : η '' Ioo 0 1 ⊆ ball (η 0) ε := by
    rintro _ ⟨t,ht,rfl⟩
    exact (lt_min_iff.mp (hm t (Ioo_subset_Icc_self ht))).2
  have hfu : ∀ z ∈ frontier U, z ∉ U := by
    rw [ho.frontier_eq]
    exact fun _ h => h.2
  suffices ∃ L : Set ℂ, L ⊆ frontier U ∩ ball (η 0) ε ∧ Simple (η '' Ioo 0 1 ∪ L) by
    obtain ⟨L,hL,hj'⟩ := this
    refine ⟨_,hj',union_subset (hu.trans subset_closure)
      ((hL.trans inter_subset_left).trans frontier_subset_closure),
      union_subset hη (hL.trans inter_subset_right),?_⟩
    exact Subset.antisymm (fun z hz => hz.1.resolve_right fun h => hfu z (hL h).1 hz.2)
      (fun _ h => ⟨Or.inl h, hu h⟩)
  by_cases he : η 0 = η 1
  · have hni (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : η t ≠ η 0 := fun h =>
      hfu _ h₀ (h ▸ hu ⟨t,ht,rfl⟩)
    have hi' : InjOn η (Ico 0 1) := by
      rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ h
      rcases hx.eq_or_lt with rfl|hx <;> rcases hy.eq_or_lt with rfl|hy
      · rfl
      · exact (hni _ ⟨hy,hy'⟩ h.symm).elim
      · exact (hni _ ⟨hx,hx'⟩ h).elim
      · exact hi ⟨hx,hx'⟩ ⟨hy,hy'⟩ h
    refine ⟨{η 0}, singleton_subset_iff.mpr ⟨h₀,mem_ball_self hε⟩,?_⟩
    have hset : Ico (0:ℝ) 1 = Ioo 0 1 ∪ {0} := by ext t; simp
    have h := simple_interval zero_lt_one hc hi' he
    rwa [hset, image_union, image_singleton] at h
  · obtain ⟨γ,hγ,hγi,hγ₀,hγ₁,hL⟩ := harc _ h₀ _ h₁ he
      (by rw [dist_comm]; exact (lt_min_iff.mp (hm 1 (by norm_num))).1)
    exact ⟨_,hL,simple_join hc hi hγ.continuousOn hγi hγ₀ hγ₁
      (disjoint_left.mpr fun z hz hy => hfu z (hL hy).1 (hu hz))⟩

/-- A connected image missing the frontier of an open set stays on the side
where it starts. -/
theorem same_side {A T : Set ℂ} (ho : IsOpen A) (hc : IsPreconnected T)
    (hd : ∀ z ∈ T, z ∉ frontier A) {z : ℂ} (hz : z ∈ T) (ha : z ∈ A) : T ⊆ A := by
  have hcover : T ⊆ A ∪ (closure A)ᶜ := by
    have h : T ⊆ (frontier A)ᶜ := fun _ h => hd _ h
    rwa [compl_frontier_eq_union_interior, ho.interior_eq, interior_compl] at h
  exact (hc.subset_or_subset ho isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)) hcover).resolve_right
      (fun h => h hz (subset_closure ha))

/-- The image of the cap lies on the bounded side if the origin maps outside.
Near the innermost point of the crosscut the radial segment to zero stays
on the far side whenever its starting point is on that side. -/
theorem cap_inside {A U : Set ℂ} (ho : IsOpen A)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f unitDisk) (hb : BijOn f unitDisk U)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0:ℂ) 1) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (hcut : frontier A ∩ U = f '' (unitDisk ∩ sphere ζ r)) (hout : f 0 ∉ A) :
    f '' (unitDisk ∩ ball ζ r) ⊆ A := by
  have hn := mem_sphere_zero_iff_norm.mp hζ
  have hev (z : ℂ) (hz : z ∈ unitDisk) (h : f z ∈ frontier A) : dist z ζ = r := by
    obtain ⟨w,hw,he⟩ := hcut.subset ⟨h,hb.mapsTo hz⟩
    rw [← hb.injOn hw.1 hz he]
    exact hw.2
  have hco : Convex ℝ unitDisk := by
    rw [show unitDisk = ball (0:ℂ) 1 by ext; simp [unitDisk,mem_ball]]
    exact convex_ball _ _
  have hpre := (hco.inter (convex_ball ζ r)).isPreconnected.image f
    (hf.continuousOn.mono inter_subset_left)
  have havoid : ∀ z ∈ f '' (unitDisk ∩ ball ζ r), z ∉ frontier A := by
    rintro _ ⟨z,hz,rfl⟩ h
    exact (mem_ball.mp hz.2).ne (hev z hz.1 h)
  let S := {z : unitDisk | ‖(z : ℂ)‖^2 < inner ℝ (z : ℂ) ζ}
  have hop : IsOpen S := isOpen_lt (continuous_subtype_val.norm.pow 2)
    (continuous_subtype_val.inner continuous_const)
  let x := (1-r) • ζ
  have hx : x ∈ unitDisk := by
    change ‖(1-r) • ζ‖ < 1
    rw [norm_smul,hn,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hr.2),mul_one]
    linarith [hr.1]
  have hxs : x ∈ sphere ζ r := by
    rw [mem_sphere,dist_eq_norm, show x - ζ = (-r) • ζ by unfold x; rw [sub_smul,one_smul,neg_smul]; abel,
      norm_smul,hn,Real.norm_eq_abs,abs_neg,abs_of_pos hr.1,mul_one]
  have hmem : f x ∈ closure A :=
    frontier_subset_closure (hcut.symm.subset ⟨x,⟨hx,hxs⟩,rfl⟩).1
  have hxS : (⟨x,hx⟩ : unitDisk) ∈ S := by
    change ‖(1-r) • ζ‖^2 < inner ℝ ((1-r) • ζ) ζ
    rw [norm_smul,real_inner_smul_left, real_inner_self_eq_norm_sq,
      hn, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr.2)]
    nlinarith [hr.1,hr.2]
  obtain ⟨_,⟨⟨z,hz⟩,hzS,rfl⟩,hza⟩ := mem_closure_iff.mp hmem _
    (analytic_injOn_unitDisk_isOpenMap hf hb.injOn S hop) ⟨_,hxS,rfl⟩
  change ‖z‖^2 < inner ℝ z ζ at hzS
  change f z ∈ A at hza
  have hd : dist z ζ < r := by
    by_contra! h
    have h' : r < dist z ζ := h.lt_of_ne (by
      intro he
      have hm := (hcut.symm.subset ⟨z,⟨hz,mem_sphere.mpr he.symm⟩,rfl⟩).1
      rw [ho.frontier_eq] at hm
      exact hm.2 hza)
    let g (t : ℝ) := t • z
    have hg : MapsTo g (Icc 0 1) unitDisk := by
      intro t ht
      change ‖t • z‖ < 1
      rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
    have hpre' := isPreconnected_Icc.image (f ∘ g)
      (hf.continuousOn.comp (by unfold g; fun_prop) hg)
    have hav : ∀ w ∈ (f ∘ g) '' Icc 0 1, w ∉ frontier A := by
      rintro _ ⟨t,ht,rfl⟩ hf'
      have hh := hev (t • z) (hg ht) hf'
      have hdist : dist z ζ ≤ dist (t • z) ζ := by
        rw [← sq_le_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm,norm_sub_sq_real,
          norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        nlinarith [mul_nonneg (sq_nonneg (1-t)) (sq_nonneg ‖z‖),
          mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hzS.le)]
      exact h'.not_ge (hdist.trans_eq hh)
    exact hout (same_side ho hpre' hav ⟨1,by norm_num,by simp [g]⟩ hza
      ⟨0,by norm_num,by simp [g]⟩)
  exact same_side ho hpre havoid ⟨z,⟨hz,hd⟩,rfl⟩ hza

end RigidityBubbles.JordanCrosscut
