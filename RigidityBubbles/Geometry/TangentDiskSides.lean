module

public import RigidityBubbles.Geometry.TangentDisks
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Sides of uniform tangent disks

The boundary-avoidance estimates for Lemma 2.2 (`lem:pohozaev`) give two
normal disks. Connectedness, the specified outward direction, and a nearest
boundary point identify their exterior and interior sides. These auxiliary
statements are moved unchanged from `TangentDisks` so their proofs can be
checked independently of the chord estimates.
-/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- A preconnected set disjoint from the frontier lies on a single side. -/
theorem JordanInterior.pohozaev_preconnected_subset_side (D : JordanInterior)
    {S : Set ℂ} (hS : IsPreconnected S) (havoid : S ⊆ (frontier D.interior)ᶜ) :
    S ⊆ D.interior ∨ S ⊆ D.exterior := by
  have hd : Disjoint D.interior D.exterior := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy (subset_closure hx)
  have hc : S ⊆ D.interior ∪ D.exterior := by
    simpa only [compl_frontier_eq_union_interior, D.interior_open.interior_eq,
      interior_compl, JordanInterior.exterior] using havoid
  exact IsPreconnected.subset_or_subset D.interior_open
    isClosed_closure.isOpen_compl hd hc hS

/-- A short displacement along either normal ray lies in the corresponding disk. -/
theorem JordanInterior.pohozaev_normal_point_mem_tangent_disk (D : JordanInterior)
    (t : ℝ) {ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    D.curve t - (r : ℂ) * D.normal t ∈ Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ ∧
    D.curve t + (r : ℂ) * D.normal t ∈ Metric.ball (D.curve t + (ρ : ℂ) * D.normal t) ρ := by
  have hnorm : ‖((ρ - r : ℝ) : ℂ) * D.normal t‖ = ρ - r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hrρ),
      D.pohozaev_normal_norm, mul_one]
  constructor
  · rw [Metric.mem_ball, dist_eq_norm]
    have heq : D.curve t - (r : ℂ) * D.normal t -
        (D.curve t - (ρ : ℂ) * D.normal t) =
        ((ρ - r : ℝ) : ℂ) * D.normal t := by push_cast; ring
    rw [heq, hnorm]
    linarith
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    have heq : D.curve t + (ρ : ℂ) * D.normal t -
        (D.curve t + (r : ℂ) * D.normal t) =
        ((ρ - r : ℝ) : ℂ) * D.normal t := by push_cast; ring
    rw [heq, hnorm]
    linarith

/-- A short outward normal ray identifies the exterior side for the outward disk. -/
theorem JordanInterior.pohozaev_outer_tangent_disk_subset (D : JordanInterior) {ρ : ℝ}
    (hρ : 0 < ρ)
    (havoid : ∀ t, Metric.ball (D.curve t + (ρ : ℂ) * D.normal t) ρ ⊆ (frontier D.interior)ᶜ) :
    ∀ t, Metric.ball (D.curve t + (ρ : ℂ) * D.normal t) ρ ⊆ D.exterior := by
  intro t
  obtain ⟨ε, hε, hout⟩ := D.outward t
  let r : ℝ := min ρ ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; have := min_le_left ρ ε; linarith
  have hrε : r < ε := by dsimp [r]; have := min_le_right ρ ε; linarith
  have hm := (D.pohozaev_normal_point_mem_tangent_disk t hr hrρ).2
  have he : D.curve t + (r : ℂ) * D.normal t ∈ D.exterior := by
    simpa [JordanInterior.exterior, JordanInterior.normal] using hout r hr hrε
  rcases D.pohozaev_preconnected_subset_side (convex_ball _ _).isPreconnected
      (havoid t) with hi | hext
  · exact False.elim (he (subset_closure (hi hm)))
  · exact hext

/-- The squared distance to a point attains its minimum along the boundary. -/
theorem JordanInterior.pohozaev_boundary_nearest_parameter (D : JordanInterior) (z : ℂ) :
    ∃ t : ℝ, ∀ s : ℝ, ‖D.curve t - z‖ ^ 2 ≤ ‖D.curve s - z‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖D.curve t - z‖ ^ 2
  have hcont : Continuous f := ((D.curve_C1.continuous.sub continuous_const).norm).pow 2
  have hperiod : Function.Periodic f D.length := by
    intro x
    simp only [f, D.periodic]
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, ⟨le_refl _, le_of_lt D.length_pos⟩⟩ hcont.continuousOn
  refine ⟨t, ?_⟩
  intro s
  obtain ⟨u, hu, heq⟩ := hperiod.exists_mem_Ico₀ D.length_pos s
  have hm := hmin (Ico_subset_Icc_self hu)
  change f t ≤ f s
  rw [heq]
  exact hm

/-- A displacement from a nearest boundary point is a real multiple of the normal. -/
theorem JordanInterior.pohozaev_nearest_parameter_normal (D : JordanInterior) {z : ℂ} {t : ℝ}
    (hmin : ∀ s : ℝ, ‖D.curve t - z‖ ^ 2 ≤ ‖D.curve s - z‖ ^ 2) :
    ∃ r : ℝ, z = D.curve t + (r : ℂ) * D.normal t := by
  let f : ℝ → ℝ := fun x => ‖D.curve x - z‖ ^ 2
  have hl : IsLocalMin f t := (isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem
  have hc : HasDerivAt (fun x => D.curve x - z) (deriv D.curve t) t := by
    simpa using ((D.curve_C1.differentiable (by norm_num) t).hasDerivAt.sub_const z)
  have hre : HasDerivAt (fun x => (D.curve x - z).re) (deriv D.curve t).re t := by
    with_unfolding_all
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have him : HasDerivAt (fun x => (D.curve x - z).im) (deriv D.curve t).im t := by
    with_unfolding_all
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hf : HasDerivAt f
      (2 * (D.curve t - z).re * (deriv D.curve t).re +
       2 * (D.curve t - z).im * (deriv D.curve t).im) t := by
    have h := (hre.pow 2).add (him.pow 2)
    convert h using 1 <;>
      (try simp only [f, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]) <;>
      (try (funext x; simp only [Pi.add_apply, Pi.pow_apply, sub_eq_add_neg, add_comm])) <;> ring
  have horth := hl.hasDerivAt_eq_zero hf
  have hunit : (deriv D.curve t).re ^ 2 + (deriv D.curve t).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (deriv D.curve t)
    rw [D.unit_speed t] at h
    simpa [Complex.normSq_apply, pow_two] using h
  have hunit_re := congrArg (fun x : ℝ => x * (z - D.curve t).re) hunit
  have hunit_im := congrArg (fun x : ℝ => x * (z - D.curve t).im) hunit
  have horth_re := congrArg (fun x : ℝ => x * (deriv D.curve t).re) horth
  have horth_im := congrArg (fun x : ℝ => x * (deriv D.curve t).im) horth
  refine ⟨(z - D.curve t).re * (deriv D.curve t).im -
    (z - D.curve t).im * (deriv D.curve t).re, ?_⟩
  apply Complex.ext <;>
    simp only [JordanInterior.normal, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im] at * <;>
    nlinarith [sq_nonneg ((deriv D.curve t).re), sq_nonneg ((deriv D.curve t).im)]

/-- At least one inward disk meets the interior, by taking a nearest boundary
point to a nearby interior point. -/
theorem JordanInterior.pohozaev_interior_meets_inner_tangent_disk (D : JordanInterior) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hout : ∀ t, Metric.ball (D.curve t + (ρ : ℂ) * D.normal t) ρ ⊆ D.exterior) :
    ∃ t : ℝ, ∃ z ∈ D.interior,
      z ∈ Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ := by
  have hb : D.curve 0 ∈ frontier D.interior := by
    rw [D.boundary_eq]
    exact ⟨0, rfl⟩
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp
    (frontier_subset_closure hb) ρ hρ
  obtain ⟨t, ht⟩ := D.pohozaev_boundary_nearest_parameter z
  have hn : ‖D.curve t - z‖ < ρ := by
    have hm := ht 0
    have hd : ‖D.curve 0 - z‖ < ρ := by simpa [dist_eq_norm] using hdist
    nlinarith [norm_nonneg (D.curve t - z), norm_nonneg (D.curve 0 - z)]
  obtain ⟨r, hr⟩ := D.pohozaev_nearest_parameter_normal ht
  have habs : |r| < ρ := by
    have heq : ‖D.curve t - z‖ = |r| := by
      have hs : D.curve t - z = -((r : ℂ) * D.normal t) := by rw [hr]; ring
      rw [hs, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        D.pohozaev_normal_norm, mul_one]
    rwa [heq] at hn
  have hrne : r ≠ 0 := by
    intro hzero
    have hzt : z = D.curve t := by simpa [hzero] using hr
    have hfront : z ∈ frontier D.interior := by
      rw [hzt, D.boundary_eq]
      exact ⟨t, rfl⟩
    rw [D.interior_open.frontier_eq] at hfront
    exact hfront.2 hz
  have hrneg : r < 0 := by
    by_contra h
    have hrpos : 0 < r := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hrne)
    have hrρ : r < ρ := lt_of_le_of_lt (le_abs_self r) habs
    have hm := (D.pohozaev_normal_point_mem_tangent_disk t hrpos hrρ).2
    have he := hout t hm
    apply he
    rw [← hr]
    exact subset_closure hz
  refine ⟨t, z, hz, ?_⟩
  have hm := (D.pohozaev_normal_point_mem_tangent_disk t (neg_pos.mpr hrneg)
    (by simpa [abs_of_neg hrneg] using habs)).1
  convert hm using 1
  simp [hr]

/-- The inward disk centers form a preconnected set, so one inward disk
meeting the interior puts every inward disk on the interior side. -/
theorem JordanInterior.pohozaev_inner_tangent_disk_subset (D : JordanInterior) {ρ : ℝ}
    (hρ : 0 < ρ)
    (havoid : ∀ t, Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ ⊆ (frontier D.interior)ᶜ)
    (hmeet : ∃ t : ℝ, ∃ z ∈ D.interior,
      z ∈ Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ) :
    ∀ t, Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ ⊆ D.interior := by
  let c : ℝ → ℂ := fun t => D.curve t - (ρ : ℂ) * D.normal t
  have hc : Continuous c := by
    have hn : Continuous D.normal := by
      change Continuous (fun t : ℝ => -(Complex.I * deriv D.curve t))
      exact ((continuous_const : Continuous (fun _ : ℝ => Complex.I)).mul
        D.curve_C1.continuous_deriv_one).neg
    exact D.curve_C1.continuous.sub (continuous_const.mul hn)
  have hcavoid : range c ⊆ (frontier D.interior)ᶜ := by
    rintro x ⟨t, rfl⟩
    exact havoid t (Metric.mem_ball_self hρ)
  obtain ⟨t₀, z, hz, hzdisk⟩ := hmeet
  have hseed : c t₀ ∈ D.interior := by
    rcases D.pohozaev_preconnected_subset_side (convex_ball _ _).isPreconnected
        (havoid t₀) with hi | he
    · exact hi (Metric.mem_ball_self hρ)
    · exact False.elim (he hzdisk (subset_closure hz))
  have hcenters : range c ⊆ D.interior := by
    rcases D.pohozaev_preconnected_subset_side (isPreconnected_range hc) hcavoid with hi | he
    · exact hi
    · exact False.elim (he ⟨t₀, rfl⟩ (subset_closure hseed))
  intro t
  rcases D.pohozaev_preconnected_subset_side (convex_ball _ _).isPreconnected
      (havoid t) with hi | he
  · exact hi
  · exact False.elim (he (Metric.mem_ball_self hρ) (subset_closure (hcenters ⟨t, rfl⟩)))

#print axioms JordanInterior.pohozaev_preconnected_subset_side
#print axioms JordanInterior.pohozaev_normal_point_mem_tangent_disk
#print axioms JordanInterior.pohozaev_outer_tangent_disk_subset
#print axioms JordanInterior.pohozaev_boundary_nearest_parameter
#print axioms JordanInterior.pohozaev_nearest_parameter_normal
#print axioms JordanInterior.pohozaev_interior_meets_inner_tangent_disk
#print axioms JordanInterior.pohozaev_inner_tangent_disk_subset

end RigidityBubbles
