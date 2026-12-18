module

public import RigidityBubbles.Geometry.PohozaevAnalytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Continuous limits in a collar

Generic endpoint and parameter-limit support for `thm:globalWe3`
(Theorem 1.1). The declaration is moved unchanged from
`Conformal.ExteriorBoundaryExtension` so its proof can be checked
independently of the inverse-potential and Poisson branches.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace RigidityBubbles

/-- Uniformly bounded radial derivatives yield a continuous boundary limit,
for `thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_bounded_collar_paths_have_continuous_limits
    (S : Set ℂ) (V : ℂ → ℝ → ℂ) (δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hcont : ∀ r ∈ Ioo (0 : ℝ) δ, ContinuousOn (fun p => V p r) S)
    (hderiv : ∀ p ∈ S, ∀ r ∈ Ioo (0 : ℝ) δ,
      DifferentiableAt ℝ (V p) r ∧ ‖deriv (V p) r‖ ≤ M) :
    ∃ V₀ : ℂ → ℂ, ContinuousOn V₀ S ∧
      (∀ p ∈ S, ∀ r ∈ Ioo (0 : ℝ) δ, ‖V p r - V₀ p‖ ≤ M * r) ∧
      (∀ p ∈ S, Tendsto (fun q : ℂ × ℝ => V q.1 q.2)
        (𝓝[S ×ˢ Ioo (0 : ℝ) δ] (p, 0)) (𝓝 (V₀ p))) := by
  have hbound : ∀ p ∈ S, ∀ r ∈ Ioo (0 : ℝ) δ, ∀ t ∈ Ioo (0 : ℝ) δ,
      ‖V p t - V p r‖ ≤ M * ‖t - r‖ := by
    intro p hp r hr t ht
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hderiv p hp x hx).1)
      (fun x hx => (hderiv p hp x hx).2) (convex_Ioo 0 δ) hr ht
  have hlim : ∀ p ∈ S, ∃ z : ℂ,
      Tendsto (V p) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    intro p hp
    have hlip : LipschitzOnWith ⟨M, hM⟩ (V p) (Ioo (0 : ℝ) δ) := by
      apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun x hx => (hderiv p hp x hx).1) ?_ (convex_Ioo 0 δ)
      intro x hx
      exact_mod_cast (hderiv p hp x hx).2
    let : NeBot (𝓝[Ioo (0 : ℝ) δ] (0 : ℝ)) := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hδ]
      infer_instance
    have hc : Cauchy (𝓝[Ioo (0 : ℝ) δ] (0 : ℝ)) :=
      cauchy_nhds.mono inf_le_left
    have hm : Cauchy (Filter.map (V p) (𝓝[Ioo (0 : ℝ) δ] (0 : ℝ))) :=
      hc.map_of_le hlip.uniformContinuousOn inf_le_right
    obtain ⟨z, hz⟩ := cauchy_map_iff_exists_tendsto.mp hm
    exact ⟨z, by simpa only [nhdsWithin_Ioo_eq_nhdsGT hδ] using hz⟩
  have hlim' : ∀ p : ℂ, ∃ z : ℂ, p ∈ S →
      Tendsto (V p) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨z, hz⟩ := hlim p hp
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose V₀ hV₀ using hlim'
  have herror : ∀ p ∈ S, ∀ r ∈ Ioo (0 : ℝ) δ,
      ‖V p r - V₀ p‖ ≤ M * r := by
    intro p hp r hr
    have hl : Tendsto (fun t : ℝ => ‖V p r - V p t‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖V p r - V₀ p‖) :=
      (tendsto_const_nhds.sub (hV₀ p hp)).norm
    have hr' : Tendsto (fun t : ℝ => M * ‖r - t‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (M * r)) := by
      have ht : Tendsto (fun t : ℝ => r - t) (𝓝[>] (0 : ℝ)) (𝓝 (r - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hconst : Tendsto (fun _ : ℝ => M) (𝓝[>] (0 : ℝ)) (𝓝 M) :=
        tendsto_const_nhds
      simpa [Real.norm_eq_abs, abs_of_pos hr.1] using hconst.mul ht.norm
    apply le_of_tendsto_of_tendsto hl hr'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht htδ
    exact hbound p hp t ⟨ht, htδ⟩ r hr
  have hcontinuous : ContinuousOn V₀ S := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    obtain ⟨c, hc, hMc⟩ := exists_pos_mul_lt (show 0 < ε / 3 by linarith) M
    let r := min (δ / 2) (c / 2)
    have hr : r ∈ Ioo (0 : ℝ) δ := by
      dsimp [r]; constructor <;> linarith [min_le_left (δ / 2) (c / 2),
        min_le_right (δ / 2) (c / 2), lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < c / 2)]
    have hMr : M * r < ε / 3 := by
      have hrc : r ≤ c := by dsimp [r]; linarith [min_le_right (δ / 2) (c / 2)]
      nlinarith [mul_le_mul_of_nonneg_left hrc hM]
    obtain ⟨d, hd, hdist⟩ := (Metric.continuousOn_iff.mp (hcont r hr)) p hp (ε / 3) (by linarith)
    refine ⟨d, hd, ?_⟩
    intro q hq hqp
    have hq' : dist (V₀ q) (V q r) ≤ M * r := by
      rw [dist_comm, dist_eq_norm]
      exact herror q hq r hr
    have hp' : dist (V p r) (V₀ p) ≤ M * r := by
      rw [dist_eq_norm]
      exact herror p hp r hr
    have hmid := hdist q hq hqp
    have htri := dist_triangle (V₀ q) (V q r) (V₀ p)
    have htri' := dist_triangle (V q r) (V p r) (V₀ p)
    linarith
  refine ⟨V₀, hcontinuous, herror, ?_⟩
  intro p hp
  have hfst : Tendsto (fun q : ℂ × ℝ => q.1)
      (𝓝[S ×ˢ Ioo (0 : ℝ) δ] (p, 0)) (𝓝[S] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_fst.tendsto (p, (0 : ℝ))).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hq.1
  have hV : Tendsto (fun q : ℂ × ℝ => V₀ q.1)
      (𝓝[S ×ˢ Ioo (0 : ℝ) δ] (p, 0)) (𝓝 (V₀ p)) :=
    (show Tendsto V₀ (𝓝[S] p) (𝓝 (V₀ p)) from hcontinuous p hp).comp hfst
  have hsmall : Tendsto (fun q : ℂ × ℝ => M * q.2)
      (𝓝[S ×ˢ Ioo (0 : ℝ) δ] (p, 0)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((continuous_snd.tendsto (p, (0 : ℝ))).mono_left nhdsWithin_le_nhds)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv := (Metric.tendsto_nhds.mp hV) (ε / 2) (by linarith)
  have hs : ∀ᶠ q in 𝓝[S ×ˢ Ioo (0 : ℝ) δ] (p, 0), M * q.2 < ε / 2 :=
    hsmall.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hv, hs] with q hq hvq hsq
  have hq' : dist (V q.1 q.2) (V₀ q.1) ≤ M * q.2 := by
    rw [dist_eq_norm]
    exact herror q.1 hq.1 q.2 hq.2
  have ht := dist_triangle (V q.1 q.2) (V₀ q.1) (V₀ p)
  linarith

#print axioms rigidity_bounded_collar_paths_have_continuous_limits

end RigidityBubbles
