module

public import RigidityBubbles.Conformal.JordanCrosscut

/-! # Injectivity at a Jordan boundary

If the image of a chord forms a loop, the bounded side forces the collapse
of a sphere arc. A finite product of rotations then contradicts the
maximum principle inside the disk.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Topology
namespace RigidityBubbles.JordanCrosscut

/-- A continuous boundary trace constant on an open arc must take that value
at zero. Rotations of the arc cover the sphere, so a finite product of the
rotated differences vanishes on the whole sphere. -/
theorem arc_unique {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G unitDisk)
    (hc : ContinuousOn G (closedBall (0:ℂ) 1)) {V : Set ℂ} (ho : IsOpen V)
    (hn : (V ∩ sphere (0:ℂ) 1).Nonempty) {p : ℂ}
    (hp : ∀ z ∈ V ∩ sphere (0:ℂ) 1, G z = p) : G 0 = p := by
  obtain ⟨w,hw,hs⟩ := hn
  let U (u : Circle) := (fun z : ℂ => (u:ℂ) * z) ⁻¹' V
  have hU (u : Circle) : IsOpen (U u) := ho.preimage (continuous_const.mul continuous_id)
  have cc : sphere (0:ℂ) 1 ⊆ ⋃ u, U u := by
    intro z hz
    let v : Circle := ⟨z,hz⟩
    let a : Circle := ⟨w,hs⟩
    refine mem_iUnion.mpr ⟨a/v,?_⟩
    change (↑(a/v) : ℂ) * (v:ℂ) ∈ V
    rw [← Circle.coe_mul,div_mul_cancel]
    exact hw
  obtain ⟨s,hcov⟩ := (isCompact_sphere _ _).elim_finite_subcover U hU cc
  let g (u : Circle) (z : ℂ) := G ((u:ℂ)*z) - p
  let F (z : ℂ) := ∏ u ∈ s, g u z
  have he : unitDisk = ball (0:ℂ) 1 := by ext z; simp [unitDisk,mem_ball]
  have hF : DiffContOnCl ℂ F unitDisk := by
    constructor
    · apply DifferentiableOn.fun_finsetProd (f := g)
      intro u _
      apply DifferentiableOn.sub_const
      exact hd.comp (differentiable_id.const_mul (u:ℂ)).differentiableOn
        (fun z hz => by simpa [unitDisk,norm_mul] using hz)
    · rw [he, closure_ball _ one_ne_zero]
      apply continuousOn_finsetProd (f := g)
      intro u _
      exact (hc.comp' (continuous_const.mul continuous_id).continuousOn
        (fun z hz => by simpa [mem_closedBall,norm_mul] using hz)).sub continuousOn_const
  have hz : EqOn F (fun _ => 0) (frontier unitDisk) := by
    rw [he,frontier_ball _ one_ne_zero]
    intro z hz
    obtain ⟨u,hu,hv⟩ := mem_iUnion₂.mp (hcov hz)
    exact Finset.prod_eq_zero hu (sub_eq_zero.mpr (hp _ ⟨hv,by
      simpa [mem_sphere_zero_iff_norm,norm_mul] using hz⟩))
  have hzero : F 0 = 0 := Complex.eqOn_of_eqOn_frontier (he ▸ isBounded_ball)
    hF diffContOnCl_const hz (by simp [unitDisk])
  by_contra h
  exact (Finset.prod_ne_zero_iff.mpr (fun u (_ : u ∈ s) =>
    show g u 0 ≠ 0 by simpa [g] using sub_ne_zero.mpr h)) hzero

/-- Squared distance to the origin along a secant of the unit circle. -/
theorem chord_disk {x y : ℂ} (hx : x ∈ sphere (0:ℂ) 1) (hy : y ∈ sphere (0:ℂ) 1)
    (hne : x ≠ y) (t : ℝ) : x + t • (y-x) ∈ unitDisk ↔ t ∈ Ioo (0:ℝ) 1 := by
  have hn := mem_sphere_zero_iff_norm.mp hx
  have hm := mem_sphere_zero_iff_norm.mp hy
  have hv := norm_add_sq_real x (y-x)
  rw [add_sub_cancel,hn,hm] at hv
  have h : ‖x + t • (y-x)‖ ^ 2 = 1 + (t * (t-1)) * ‖y-x‖^2 := by
    rw [norm_add_sq_real,hn,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
    linarith [congrArg (fun u : ℝ => t * u) hv]
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  change ‖x + t • (y-x)‖ < 1 ↔ _
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,h,one_pow,add_lt_iff_neg_left,
    mul_neg_iff]
  constructor
  · intro h'
    have hv' : t * (t - 1) < 0 := by rcases h' with ⟨_,_⟩|⟨_,_⟩ <;> linarith
    exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg (t-1)]⟩
  · rintro ⟨ht,ht'⟩
    exact (mul_neg_iff.mp (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg ht (sub_neg.mpr ht')) hp))

/-- Each point off a secant lies in an open convex half-plane disjoint
from the secant and meeting the unit circle. -/
theorem chord_half_plane {x y z : ℂ} (hx : x ∈ sphere (0:ℂ) 1)
    (hne : x ≠ y) (hz : z ∈ unitDisk)
    (hoff : ∀ t : ℝ, x + t • (y-x) ≠ z) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ z ∈ V ∧ (V ∩ sphere (0:ℂ) 1).Nonempty ∧
      ∀ t : ℝ, x + t • (y-x) ∉ V := by
  let a (w : ℂ) := (w-x)/(y-x)
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hne' : (a z).im ≠ 0 := by
    intro h
    have he := Complex.re_add_im (a z)
    rw [h,Complex.ofReal_zero,zero_mul,add_zero] at he
    apply hoff (a z).re
    rw [Complex.real_smul,he]
    unfold a
    rw [div_mul_cancel₀ _ hd,add_sub_cancel]
  let V := {w : ℂ | 0 < (a w).im * (a z).im}
  have hop : IsOpen V := by unfold V a; apply isOpen_lt <;> fun_prop
  have hv : Convex ℝ V := by
    intro u hu v hv r s hr hs hrs
    change 0 < (a u).im * (a z).im at hu
    change 0 < (a v).im * (a z).im at hv
    change 0 < (a (r • u + s • v)).im * (a z).im
    have he : a (r • u + s • v) = (r : ℂ)*a u + (s : ℂ)*a v := by
      have h : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
      simp only [a, Complex.real_smul, ← mul_div_assoc, ← add_div]
      congr 1
      linear_combination x*h
    rw [he,Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
    rcases hr.eq_or_lt with hr|hr
    · rw [← hr,zero_add] at hrs
      simpa [← hr,hrs] using hv
    · nlinarith [mul_pos hr hu, mul_nonneg hs hv.le]
  refine ⟨V,hop,hv,mul_self_pos.mpr hne',?_,?_⟩
  · have hp : 0 < ‖z-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro h
      exact hoff 0 (by simp [h])))
    let T := 3 / ‖z-x‖
    let g (t : ℝ) := x + t • (z-x)
    have hT : 1 ≤ T := by
      apply (le_div_iff₀ hp).mpr
      have hz' : ‖z‖ < 1 := hz
      linarith [norm_sub_le z x, mem_sphere_zero_iff_norm.mp hx]
    have ht : 1 ≤ ‖g T‖ := by
      have h := norm_sub_le (g T) x
      rw [show g T - x = T • (z-x) by unfold g; abel,norm_smul,Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans_le hT),show T * ‖z-x‖ = 3 from div_mul_cancel₀ _ hp.ne',
        mem_sphere_zero_iff_norm.mp hx] at h
      linarith
    obtain ⟨t,ht',he⟩ := intermediate_value_Icc hT (f := fun t => ‖g t‖)
      (by unfold g; fun_prop) (show (1:ℝ) ∈ Icc ‖g 1‖ ‖g T‖ from
        ⟨by simpa [g] using (show ‖z‖ < 1 from hz).le,ht⟩)
    refine ⟨g t,?_,mem_sphere_zero_iff_norm.mpr he⟩
    change 0 < (a (g t)).im * (a z).im
    have hh : a (g t) = (t:ℂ)*a z := by
      simp [a,g,Complex.real_smul,mul_div_assoc]
    rw [hh,Complex.im_ofReal_mul,mul_assoc]
    exact mul_pos (zero_lt_one.trans_le ht'.1) (mul_self_pos.mpr hne')
  · intro t
    change ¬ 0 < (a (x + t • (y-x))).im * (a z).im
    simp [a,Complex.real_smul,hd]

/-- A chord of the open disk cannot close up under a conformal map extending
to the frontier of a Jordan domain. -/
theorem no_chord {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hj : Nonempty (sphere (0:ℂ) 1 ≃ₜ frontier U)) {G : ℂ → ℂ}
    (hG : BijOn G unitDisk U) (hd : DifferentiableOn ℂ G unitDisk)
    (hc : ContinuousOn G (closedBall (0:ℂ) 1))
    (hs : MapsTo G (sphere (0:ℂ) 1) (frontier U)) :
    InjOn G (sphere (0:ℂ) 1) := by
  intro x hx y hy he
  by_contra hne
  change x ≠ y at hne
  have heD : unitDisk = ball (0:ℂ) 1 := by ext; simp [unitDisk,mem_ball]
  have hcl : closure unitDisk = closedBall (0:ℂ) 1 := by rw [heD,closure_ball _ one_ne_zero]
  let c (t : ℝ) := x + t • (y-x)
  have h0 : c 0 = x := by simp [c]
  have h1 : c 1 = y := by simp [c]
  have hcD (t : ℝ) : c t ∈ unitDisk ↔ t ∈ Ioo (0:ℝ) 1 := chord_disk hx hy hne t
  have hc' : MapsTo c (Icc 0 1) (closedBall 0 1) := by
    rintro t ⟨ha,hb'⟩
    rcases ha.eq_or_lt with rfl|ha
    · rw [h0]; exact sphere_subset_closedBall hx
    rcases hb'.eq_or_lt with rfl|hb'
    · rw [h1]; exact sphere_subset_closedBall hy
    exact hcl ▸ subset_closure ((hcD t).mpr ⟨ha,hb'⟩)
  have hx' : G x ∉ U := by
    have h := hs hx
    rw [ho.frontier_eq] at h
    exact h.2
  have hi : InjOn (G ∘ c) (Ico 0 1) := by
    rintro s ⟨ha,hb'⟩ t ⟨ha',hb''⟩ h
    change G (c s) = G (c t) at h
    rcases ha.eq_or_lt with rfl|ha <;> rcases ha'.eq_or_lt with rfl|ha'
    · rfl
    · rw [h0] at h
      exact (hx' (h.symm ▸ hG.mapsTo ((hcD t).mpr ⟨ha',hb''⟩))).elim
    · rw [h0] at h
      exact (hx' (h ▸ hG.mapsTo ((hcD s).mpr ⟨ha,hb'⟩))).elim
    · have hh := hG.injOn ((hcD s).mpr ⟨ha,hb'⟩) ((hcD t).mpr ⟨ha',hb''⟩) h
      unfold c at hh
      exact smul_left_injective ℝ (sub_ne_zero.mpr hne.symm) (add_left_cancel hh)
  let K := (G ∘ c) '' Ico 0 1
  have hk : Simple K := simple_interval zero_lt_one (hc.comp (by unfold c; fun_prop) hc') hi
    (by simp [h0,h1,he])
  have hk' : K ⊆ closure U := by
    rintro _ ⟨t,ht,rfl⟩
    exact hG.mapsTo.closure_of_continuousOn (hcl.symm ▸ hc) (hcl.symm ▸ hc' (Ico_subset_Icc_self ht))
  have hz : (0:ℂ) ∈ unitDisk := by simp [unitDisk]
  obtain ⟨A,hA,⟨q,hq⟩,hAU,hfr⟩ := hk.inside hk' ho hb ⟨_,hG.mapsTo hz⟩ hj
  obtain ⟨z,hzD,rfl⟩ := hG.surjOn (hAU hq)
  have hoff : ∀ t : ℝ, c t ≠ z := by
    intro t h
    have ht := (hcD t).mp (h.symm ▸ hzD)
    have hm : G z ∈ frontier A := hfr.symm.subset
      ⟨t,Ioo_subset_Ico_self ht,congrArg G h⟩
    rw [hA.frontier_eq] at hm
    exact hm.2 hq
  obtain ⟨V,hV,hcv,hzV,hVs,hVo⟩ := chord_half_plane hx hne hzD hoff
  have hpre := (hcv.inter (show Convex ℝ unitDisk by rw [heD]; exact convex_ball _ _)).isPreconnected.image
    G (hd.continuousOn.mono inter_subset_right)
  have havoid : ∀ w ∈ G '' (V ∩ unitDisk), w ∉ frontier A := by
    rintro _ ⟨w,⟨hw,hw'⟩,rfl⟩ h
    obtain ⟨t,⟨ht,ht'⟩,het⟩ := hfr.subset h
    change G (c t) = G w at het
    rcases ht.eq_or_lt with rfl|ht
    · rw [h0] at het
      exact hx' (het.symm ▸ hG.mapsTo hw')
    · apply hVo t
      change c t ∈ V
      rwa [hG.injOn ((hcD t).mpr ⟨ht,ht'⟩) hw' het]
  have hside : MapsTo G (V ∩ unitDisk) A :=
    mapsTo_iff_image_subset.mpr (same_side hA hpre havoid ⟨z,⟨hzV,hzD⟩,rfl⟩ hq)
  have hca : MapsTo G (closure (V ∩ unitDisk)) (closure A) :=
    hside.closure_of_continuousOn (hc.mono (by
      rw [← hcl]; exact closure_mono inter_subset_right))
  apply hx'
  have hcst : G 0 = G x := by
    apply arc_unique hd hc hV hVs
    rintro w ⟨hw,hws⟩
    have hwU := hs hws
    rw [ho.frontier_eq] at hwU
    have hwA := hca (hV.inter_closure ⟨hw,hcl.symm ▸ sphere_subset_closedBall hws⟩)
    have hf : G w ∈ frontier A := by
      rw [hA.frontier_eq]
      exact ⟨hwA,fun h => hwU.2 (hAU h)⟩
    obtain ⟨t,⟨ht,ht'⟩,het⟩ := hfr.subset hf
    change G (c t) = G w at het
    rcases ht.eq_or_lt with rfl|ht
    · rwa [h0,eq_comm] at het
    · exact (hwU.2 (het ▸ hG.mapsTo ((hcD t).mpr ⟨ht,ht'⟩))).elim
  exact hcst ▸ hG.mapsTo hz

end RigidityBubbles.JordanCrosscut
