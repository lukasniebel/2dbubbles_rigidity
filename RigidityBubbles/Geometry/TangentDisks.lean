module

public import RigidityBubbles.Geometry.Integrals
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected

/-! # Uniform tangent disks for a model boundary

A quadratic bound on the normal projection of boundary chords gives disks
that avoid the frontier. A nearest boundary point to an interior point,
together with connectedness, identifies the side of the inward disks.
-/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- The outward normal has unit norm at every parameter. -/
theorem JordanInterior.pohozaev_normal_norm (D : JordanInterior) (t : ℝ) :
    ‖D.normal t‖ = 1 := by
  simp [JordanInterior.normal, D.unit_speed]

/-- The outward normal inherits the global Lipschitz bound of the unit tangent. -/
theorem JordanInterior.pohozaev_normal_lipschitz (D : JordanInterior) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t,
      ‖D.normal s - D.normal t‖ ≤ C * |s - t| := by
  obtain ⟨C, hC, hLip⟩ := D.tangent_lipschitz
  refine ⟨C, hC, ?_⟩
  intro s t
  have heq : D.normal s - D.normal t =
      -(Complex.I * (deriv D.curve s - deriv D.curve t)) := by
    simp only [JordanInterior.normal]
    ring
  rw [heq, norm_neg, norm_mul, Complex.norm_I, one_mul]
  exact hLip s t

/-- The model's unit tangent and right normal are perpendicular. -/
theorem JordanInterior.pohozaev_tangent_normal_orthogonal (D : JordanInterior) (t : ℝ) :
    planarDot (deriv D.curve t) (D.normal t) = 0 := by
  simp only [planarDot, JordanInterior.normal, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

#print axioms JordanInterior.pohozaev_normal_norm
#print axioms JordanInterior.pohozaev_normal_lipschitz
#print axioms JordanInterior.pohozaev_tangent_normal_orthogonal

/-- The first-order tangent remainder has a uniform quadratic bound. -/
theorem JordanInterior.pohozaev_curve_tangent_remainder (D : JordanInterior) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t,
      ‖D.curve s - D.curve t - (s - t) • deriv D.curve t‖ ≤ C * |s - t| ^ 2 := by
  obtain ⟨C₀, hC₀, hLip⟩ := D.tangent_lipschitz
  let C := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro s t
  let f : ℝ → ℂ := fun x => D.curve x - (x - t) • deriv D.curve t
  have hd : ∀ x ∈ uIcc t s, HasDerivWithinAt f
      (deriv D.curve x - deriv D.curve t) (uIcc t s) x := by
    intro x hx
    have h : HasDerivWithinAt (fun y : ℝ => D.curve y - (y - t) • deriv D.curve t)
        (deriv D.curve x - (1 : ℝ) • deriv D.curve t) (uIcc t s) x :=
      ((D.curve_C1.differentiable_one x).hasDerivAt.sub
        (((hasDerivAt_id x).sub_const t).smul_const (deriv D.curve t))).hasDerivWithinAt
    simpa [f] using h
  have hb : ∀ x ∈ uIcc t s, ‖deriv D.curve x - deriv D.curve t‖ ≤ C * |s - t| := by
    intro x hx
    calc
      ‖deriv D.curve x - deriv D.curve t‖ ≤ C₀ * |x - t| := hLip x t
      _ ≤ C * |x - t| := mul_le_mul_of_nonneg_right hC₀C (abs_nonneg _)
      _ ≤ C * |s - t| := mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) (le_of_lt hC)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc t s)
    (left_mem_uIcc : t ∈ uIcc t s) (right_mem_uIcc : s ∈ uIcc t s)
  have heq : f s - f t = D.curve s - D.curve t - (s - t) • deriv D.curve t := by
    simp only [f, sub_self, zero_smul, sub_zero]
    abel
  rw [heq, Real.norm_eq_abs] at hm
  simpa [pow_two, mul_assoc] using hm

/-- Short chords have normal projection bounded by a constant times their squared length. -/
theorem JordanInterior.pohozaev_local_normal_chord_bound (D : JordanInterior) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 < K ∧ ∀ s t, |s - t| ≤ δ →
      |planarDot (D.curve s - D.curve t) (D.normal t)| ≤
        K * ‖D.curve s - D.curve t‖ ^ 2 := by
  obtain ⟨C, hC, hrem⟩ := D.pohozaev_curve_tangent_remainder
  refine ⟨(2 * C)⁻¹, inv_pos.mpr (by positivity), 4 * C, by positivity, ?_⟩
  intro s t hst
  let d := D.curve s - D.curve t
  let e := d - (s - t) • deriv D.curve t
  let a := |s - t|
  have ha : 0 ≤ a := abs_nonneg _
  have hd : 0 ≤ ‖d‖ := norm_nonneg _
  have he : ‖e‖ ≤ C * a ^ 2 := hrem s t
  have hscale : ‖(s - t) • deriv D.curve t‖ = a := by
    simp only [norm_smul, D.unit_speed, mul_one, Real.norm_eq_abs, a]
  have htri : a ≤ ‖d‖ + ‖e‖ := by
    have h := norm_sub_le d e
    have heq : d - e = (s - t) • deriv D.curve t := by dsimp [e]; abel
    rw [heq, hscale] at h
    exact h
  have hsmall : C * a ≤ 1 / 2 := by
    have hi : a ≤ (2 * C)⁻¹ := hst
    have hp : 0 < 2 * C := by positivity
    have hi' : a ≤ 1 / (2 * C) := by simpa [one_div] using hi
    have := (le_div_iff₀ hp).mp hi'
    nlinarith
  have hchord : a ≤ 2 * ‖d‖ := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hsmall)]
  have hdot : planarDot d (D.normal t) = planarDot e (D.normal t) := by
    have ho := D.pohozaev_tangent_normal_orthogonal t
    have ho' : (s - t) * planarDot (deriv D.curve t) (D.normal t) = 0 := by rw [ho, mul_zero]
    simp only [e, planarDot, Complex.sub_re, Complex.sub_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at ho' ⊢
    nlinarith
  have hbound : |planarDot e (D.normal t)| ≤ ‖e‖ := by
    have h := Complex.abs_re_le_norm (e * starRingEnd ℂ (D.normal t))
    have heq : (e * starRingEnd ℂ (D.normal t)).re = planarDot e (D.normal t) := by
      simp [planarDot, Complex.mul_re]
    rw [heq, norm_mul] at h
    simpa [D.pohozaev_normal_norm] using h
  rw [hdot]
  calc
    |planarDot e (D.normal t)| ≤ ‖e‖ := hbound
    _ ≤ C * a ^ 2 := he
    _ ≤ 4 * C * ‖d‖ ^ 2 := by
      have hsquare : a ^ 2 ≤ 4 * ‖d‖ ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_left hsquare (le_of_lt hC)
      nlinarith

#print axioms JordanInterior.pohozaev_curve_tangent_remainder
#print axioms JordanInterior.pohozaev_local_normal_chord_bound

/-- A positive gap strictly shorter than one period cannot close a chord. -/
theorem JordanInterior.pohozaev_curve_ne_of_period_gap (D : JordanInterior) {t h : ℝ}
    (ht : t ∈ Icc 0 D.length) (hh : h ∈ Ioo 0 D.length) :
    D.curve (t + h) ≠ D.curve t := by
  have hbase : ∀ u ∈ Ico 0 D.length, D.curve (u + h) ≠ D.curve u := by
    intro u hu heq
    by_cases hu' : u + h < D.length
    · have he := D.simple (u + h) ⟨by linarith [hu.1, hh.1], hu'⟩ u hu heq
      linarith [hh.1]
    · have hv : u + h - D.length ∈ Ico 0 D.length := ⟨by linarith, by linarith [hu.2, hh.2]⟩
      have hp := D.periodic (u + h - D.length)
      have heq' : D.curve (u + h - D.length) = D.curve u := by
        rw [← hp]
        convert heq using 1
        congr 1
        ring
      have he := D.simple (u + h - D.length) hv u hu heq'
      linarith [hh.2]
  by_cases ht' : t < D.length
  · exact hbase t ⟨ht.1, ht'⟩
  · have htL : t = D.length := by linarith [ht.2]
    subst t
    have he := hbase 0 ⟨le_refl 0, D.length_pos⟩
    have hp0 : D.curve D.length = D.curve 0 := by simpa using D.periodic 0
    rw [add_comm D.length h, D.periodic h, hp0]
    simpa only [zero_add] using he

/-- Chords with parameter gap bounded away from zero and the period have a
uniform positive lower bound in length. -/
theorem JordanInterior.pohozaev_nonlocal_chord_bound (D : JordanInterior) {δ : ℝ}
    (hδ : 0 < δ) (hδL : δ ≤ D.length / 2) :
    ∃ m : ℝ, 0 < m ∧ ∀ t h : ℝ, h ∈ Icc δ (D.length - δ) →
      m ≤ ‖D.curve (t + h) - D.curve t‖ := by
  let S : Set (ℝ × ℝ) := Icc 0 D.length ×ˢ Icc δ (D.length - δ)
  let f : ℝ × ℝ → ℝ := fun p => ‖D.curve (p.1 + p.2) - D.curve p.1‖
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty := ⟨(0, δ), ⟨⟨le_refl _, le_of_lt D.length_pos⟩, ⟨le_refl _, by linarith⟩⟩⟩
  have hcont : Continuous f := ((D.curve_C1.continuous.comp (continuous_fst.add continuous_snd)).sub
    (D.curve_C1.continuous.comp continuous_fst)).norm
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < f p := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    apply D.pohozaev_curve_ne_of_period_gap hp.1
    exact ⟨lt_of_lt_of_le hδ hp.2.1, by linarith [hp.2.2]⟩
  refine ⟨f p, hpos, ?_⟩
  intro t h hh
  let g : ℝ → ℝ := fun x => ‖D.curve (x + h) - D.curve x‖
  have hg : Function.Periodic g D.length := by
    intro x
    dsimp [g]
    rw [show x + D.length + h = (x + h) + D.length by ring, D.periodic, D.periodic]
  obtain ⟨u, hu, heq⟩ := hg.exists_mem_Ico₀ D.length_pos t
  have hu' : (u, h) ∈ S := ⟨Ico_subset_Icc_self hu, hh⟩
  have hm := hmin hu'
  change f p ≤ g u at hm
  rw [← heq] at hm
  exact hm

/-- The quadratic normal-projection bound holds on the entire boundary. -/
theorem JordanInterior.pohozaev_global_normal_chord_bound (D : JordanInterior) :
    ∃ K : ℝ, 0 < K ∧ ∀ s t,
      |planarDot (D.curve s - D.curve t) (D.normal t)| ≤
        K * ‖D.curve s - D.curve t‖ ^ 2 := by
  obtain ⟨δ₀, hδ₀, K₀, hK₀, hlocal⟩ := D.pohozaev_local_normal_chord_bound
  let δ := min δ₀ (D.length / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith [D.length_pos])
  have hδ₁ : δ ≤ δ₀ := min_le_left _ _
  have hδ₂ : δ ≤ D.length / 2 := min_le_right _ _
  obtain ⟨m, hm, hnonlocal⟩ := D.pohozaev_nonlocal_chord_bound hδ hδ₂
  let K := max K₀ m⁻¹
  have hK : 0 < K := lt_of_lt_of_le hK₀ (le_max_left _ _)
  have hK₀K : K₀ ≤ K := le_max_left _ _
  have hmK : m⁻¹ ≤ K := le_max_right _ _
  refine ⟨K, hK, ?_⟩
  intro s t
  have hp : Function.Periodic D.curve D.length := D.periodic
  obtain ⟨u, hu, hsu⟩ := hp.exists_mem_Ico D.length_pos s t
  rw [hsu]
  by_cases hnear : u - t ≤ δ
  · have huabs : |u - t| ≤ δ₀ := by rw [abs_of_nonneg (by linarith [hu.1])]; linarith
    exact (hlocal u t huabs).trans (mul_le_mul_of_nonneg_right hK₀K (sq_nonneg _))
  by_cases hwrap : D.length - δ ≤ u - t
  · have huabs : |(u - D.length) - t| ≤ δ₀ := by
      rw [abs_of_nonpos (by linarith [hu.2])]
      linarith
    have hl := hlocal (u - D.length) t huabs
    have heq : D.curve (u - D.length) = D.curve u := by
      have h := D.periodic (u - D.length)
      simpa using h.symm
    rw [heq] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hK₀K (sq_nonneg _))
  · have hgap : u - t ∈ Icc δ (D.length - δ) := ⟨le_of_not_ge hnear, le_of_not_ge hwrap⟩
    have hlower : m ≤ ‖D.curve u - D.curve t‖ := by
      have h := hnonlocal t (u - t) hgap
      simpa using h
    have hdot : |planarDot (D.curve u - D.curve t) (D.normal t)| ≤ ‖D.curve u - D.curve t‖ := by
      have h := Complex.abs_re_le_norm ((D.curve u - D.curve t) * starRingEnd ℂ (D.normal t))
      have heq : ((D.curve u - D.curve t) * starRingEnd ℂ (D.normal t)).re =
          planarDot (D.curve u - D.curve t) (D.normal t) := by simp [planarDot, Complex.mul_re]
      rw [heq, norm_mul] at h
      simpa [D.pohozaev_normal_norm] using h
    have hmul : 1 ≤ m⁻¹ * ‖D.curve u - D.curve t‖ := by
      have h := mul_le_mul_of_nonneg_left hlower (le_of_lt (inv_pos.mpr hm))
      simpa [inv_mul_cancel₀ (ne_of_gt hm)] using h
    have hnorm : 0 ≤ ‖D.curve u - D.curve t‖ := norm_nonneg _
    have hsq := mul_le_mul_of_nonneg_left hmul hnorm
    calc
      _ ≤ ‖D.curve u - D.curve t‖ := hdot
      _ ≤ m⁻¹ * ‖D.curve u - D.curve t‖ ^ 2 := by nlinarith
      _ ≤ K * ‖D.curve u - D.curve t‖ ^ 2 := mul_le_mul_of_nonneg_right hmK (sq_nonneg _)

/-- The quadratic chord bound gives a uniform radius for the two open disks
to avoid the frontier. -/
theorem JordanInterior.pohozaev_tangent_disks_avoid_frontier (D : JordanInterior) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ t, Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ ⊆ (frontier D.interior)ᶜ) ∧
      (∀ t, Metric.ball (D.curve t + (ρ : ℂ) * D.normal t) ρ ⊆ (frontier D.interior)ᶜ) := by
  obtain ⟨K, hK, hglobal⟩ := D.pohozaev_global_normal_chord_bound
  let ρ : ℝ := (4 * K)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (by positivity)
  have hρK : 2 * ρ * K = 1 / 2 := by
    dsimp [ρ]
    field_simp [ne_of_gt hK]
    ring
  have havoid : ∀ s t, ρ ^ 2 ≤ ‖D.curve s - (D.curve t - (ρ : ℂ) * D.normal t)‖ ^ 2 ∧
      ρ ^ 2 ≤ ‖D.curve s - (D.curve t + (ρ : ℂ) * D.normal t)‖ ^ 2 := by
    intro s t
    let d := D.curve s - D.curve t
    let n := D.normal t
    have hn : n.re ^ 2 + n.im ^ 2 = 1 := by
      have h := D.pohozaev_normal_norm t
      have hs : Complex.normSq n = 1 := by rw [Complex.normSq_eq_norm_sq, show ‖n‖ = 1 from h]; norm_num
      simpa [Complex.normSq_apply, pow_two] using hs
    have hnρ : ρ ^ 2 * (n.re ^ 2 + n.im ^ 2) = ρ ^ 2 := by rw [hn, mul_one]
    have hdot : |planarDot d n| ≤ K * ‖d‖ ^ 2 := hglobal s t
    have hlo := (abs_le.mp hdot).1
    have hhi := (abs_le.mp hdot).2
    have hscaledlo := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2 * ρ by positivity)
    have hscaledhi := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 2 * ρ by positivity)
    have hcoeff := congrArg (fun x : ℝ => x * ‖d‖ ^ 2) hρK
    have hminus : ‖D.curve s - (D.curve t - (ρ : ℂ) * D.normal t)‖ ^ 2 =
        ‖d‖ ^ 2 + 2 * ρ * planarDot d n + ρ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, d, n, planarDot, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      dsimp [n] at hnρ
      nlinarith [hnρ]
    have hplus : ‖D.curve s - (D.curve t + (ρ : ℂ) * D.normal t)‖ ^ 2 =
        ‖d‖ ^ 2 - 2 * ρ * planarDot d n + ρ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, d, n, planarDot, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      dsimp [n] at hnρ
      nlinarith [hnρ]
    constructor <;> [rw [hminus]; rw [hplus]] <;> nlinarith [sq_nonneg ‖d‖]
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro t z hz hfront
    rw [D.boundary_eq] at hfront
    obtain ⟨s, rfl⟩ := hfront
    have hdist : ‖D.curve s - (D.curve t - (ρ : ℂ) * D.normal t)‖ < ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsquare := (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hρ)).2 hdist
    linarith [(havoid s t).1]
  · intro t z hz hfront
    rw [D.boundary_eq] at hfront
    obtain ⟨s, rfl⟩ := hfront
    have hdist : ‖D.curve s - (D.curve t + (ρ : ℂ) * D.normal t)‖ < ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsquare := (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hρ)).2 hdist
    linarith [(havoid s t).2]

#print axioms JordanInterior.pohozaev_curve_ne_of_period_gap
#print axioms JordanInterior.pohozaev_nonlocal_chord_bound
#print axioms JordanInterior.pohozaev_global_normal_chord_bound
#print axioms JordanInterior.pohozaev_tangent_disks_avoid_frontier

end RigidityBubbles
