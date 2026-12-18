module

public import RigidityBubbles.Branches.BranchCurvature
public import RigidityBubbles.Conformal.ExteriorEllipseTopology
public import RigidityBubbles.Geometry.JordanFill

/-! # Jordan region bounded by a regular exterior trace

We identify the frontier by closed-exterior injectivity and boundedness of
preimages. Jordan separation gives a connected interior whose closure is
the omitted set. The local inverse fixes the outward orientation.
-/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

variable {E : Set ℂ} (F : ExteriorMap E)

include F in
/-- The omitted set of an exterior map is compact, by openness and coverage at infinity. -/
theorem cw_omitted_compact : IsCompact E := by
  have hclosed : IsClosed E := by
    rw [← isOpen_compl_iff, ← F.bijective.image_eq, image_eq_range]
    exact (exteriorMap_isOpenMap F).isOpen_range
  obtain ⟨R, hR⟩ := exteriorMap_image_contains_exterior F (by norm_num : (1 : ℝ) < 2)
  apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_not_gt
  intro h
  obtain ⟨w, hw, rfl⟩ := hR h
  exact (F.bijective.mapsTo (lt_trans (by norm_num : (1 : ℝ) < 2) hw)) hz

include F in
/-- The open exterior image is connected. -/
theorem cw_exterior_connected : IsConnected Eᶜ := by
  have hconn : IsConnected exteriorDisk := by
    refine ⟨⟨2, by norm_num [exteriorDisk]⟩, ?_⟩
    have heq : exteriorDisk = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      ext z
      simp [exteriorDisk, Metric.mem_closedBall]
    rw [heq]
    exact complex_isPreconnected_compl_closedBall zero_le_one
  rw [← F.bijective.image_eq]
  exact hconn.image _ F.analytic.continuousOn

/-- The limiting level set at radius one, using analytic extension to the circle. -/
theorem cw_exterior_closure (hf : CWRegular F.φ) :
    closure Eᶜ = F.φ '' {z | 1 ≤ ‖z‖} := by
  rw [← F.bijective.image_eq]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto v ht).exists_norm_le
    obtain ⟨M, hM⟩ := exteriorMap_large_preimage_bound F
    let K := Metric.closedBall (0 : ℂ) (max 2 (B / F.c + M)) ∩ {z | 1 ≤ ‖z‖}
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)
    have hc : ContinuousOn F.φ K := fun z hz => (hf.analytic z hz.2).continuousAt.continuousWithinAt
    have hin (n : ℕ) : v n ∈ F.φ '' K := by
      obtain ⟨z, hz, he⟩ := hv n
      refine ⟨z, ⟨?_, (show 1 < ‖z‖ from hz).le⟩, he⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases h : 2 ≤ ‖z‖
      · have hb : ‖F.φ z‖ ≤ B := he ▸ hB (v n) (mem_range_self n)
        exact (hM _ h).trans ((add_le_add_left
          (div_le_div_of_nonneg_right hb F.positive.le) M).trans (le_max_right _ _))
      · exact (le_of_not_ge h).trans (le_max_left _ _)
    exact image_mono (show K ⊆ {z | 1 ≤ ‖z‖} from inter_subset_right)
      ((hK.image_of_continuousOn hc).isClosed.mem_of_tendsto ht (Filter.Eventually.of_forall hin))
  · have hcl : closure exteriorDisk = {z | 1 ≤ ‖z‖} := by
      have heq : exteriorDisk = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
        ext z
        simp [exteriorDisk, Metric.mem_closedBall]
      rw [heq, closure_compl, interior_closedBall']
      ext z
      simp [Metric.mem_ball]
    rintro _ ⟨z, hz, rfl⟩
    apply mem_closure_image (hf.analytic z hz).continuousAt
    rw [hcl]
    exact hz

/-- Closed-exterior injectivity identifies the frontier with the image of the unit circle. -/
theorem cw_omitted_frontier (hf : CWRegular F.φ) :
    frontier E = F.φ '' Metric.sphere (0 : ℂ) 1 := by
  rw [← frontier_compl, frontier, (cw_omitted_compact F).isClosed.isOpen_compl.interior_eq,
    cw_exterior_closure F hf]
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    refine ⟨z, mem_sphere_zero_iff_norm.mpr (le_antisymm ?_ hz), rfl⟩
    exact le_of_not_gt fun h => hnot (F.bijective.mapsTo h)
  · rintro ⟨z, hz, rfl⟩
    have hz' := mem_sphere_zero_iff_norm.mp hz
    refine ⟨⟨z, hz'.ge, rfl⟩, ?_⟩
    intro h
    obtain ⟨w, hw, he⟩ := F.bijective.surjOn h
    have hw' : 1 < ‖w‖ := hw
    have heq : w = z := hf.injective hw'.le hz'.ge he
    exact hw'.ne (heq ▸ hz'.symm)

/-- Rescale the angular parameter to the unit period for Jordan separation. -/
theorem cw_frontier_periodic (hf : CWRegular F.φ) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      Set.InjOn γ (Ico 0 1) ∧ Set.range γ = frontier E := by
  let p : ℝ → ℝ := fun t => (2 * Real.pi) * t
  have hm (t : ℝ) : 1 ≤ ‖unitCircleCurve t‖ := by simp [unitCircleCurve]
  refine ⟨F.φ ∘ (unitCircleCurve ∘ p), ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn F.φ {z | 1 ≤ ‖z‖} :=
      fun z hz => (hf.analytic z hz).continuousAt.continuousWithinAt
    exact hc.comp_continuous
      (unitCircleCurve_C1.continuous.comp (show Continuous p by unfold p; fun_prop))
      (fun t => hm (p t))
  · intro t
    simp only [Function.comp_apply, p, mul_add, mul_one, unitCircleCurve_periodic]
  · intro x hx y hy hxy
    have hp (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : p t ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg Real.two_pi_pos.le ht.1,
        by simpa [p] using mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos⟩
    exact mul_right_injective₀ Real.two_pi_pos.ne' (unitCircleCurve_simple (hp x hx) (hp y hy)
      (hf.injective (hm (p x)) (hm (p y)) hxy))
  · have hp : Function.Surjective p := by
      intro t
      exact ⟨t / (2 * Real.pi), by unfold p; field_simp [Real.pi_ne_zero]⟩
    rw [range_comp, hp.range_comp, cw_omitted_frontier F hf]
    simp [unitCircleCurve]

/-- In either open partition into two connected regions, one region equals the connected
exterior. The other region is the whole interior. -/
theorem cw_interior_of_partition {A B : Set ℂ} (he : IsClosed E)
    (hc : IsConnected Eᶜ) (ha : IsOpen A) (hac : IsConnected A)
    (hb : IsOpen B) (hbc : IsConnected B) (hd : Disjoint A B)
    (hu : A ∪ B = (frontier E)ᶜ) : IsConnected (interior E) := by
  rw [compl_frontier_eq_union_interior, interior_compl, he.closure_eq] at hu
  have hdis : Disjoint (interior E) Eᶜ := disjoint_left.mpr
    fun _ hx hy => hy (interior_subset hx)
  have hside (X Y : Set ℂ) (hx : IsConnected X) (hy : IsConnected Y)
      (hd' : Disjoint X Y) (hxy : X ∪ Y = interior E ∪ Eᶜ) (hex : Eᶜ ⊆ X) :
      IsConnected (interior E) := by
    have hsub : X ⊆ interior E ∪ Eᶜ := by rw [← hxy]; exact subset_union_left
    have hxout : X ⊆ Eᶜ := by
      rcases IsPreconnected.subset_or_subset isOpen_interior he.isOpen_compl
        hdis hsub hx.isPreconnected with h | h
      · obtain ⟨z, hz⟩ := hc.nonempty
        exact False.elim (hz (interior_subset (h (hex hz))))
      · exact h
    have heq : interior E = Y := by
      ext z
      constructor
      · intro hz
        have hz' : z ∈ X ∪ Y := by rw [hxy]; exact Or.inl hz
        exact hz'.resolve_left (fun hx' => hxout hx' (interior_subset hz))
      · intro hz
        have hz' : z ∈ interior E ∪ Eᶜ := by rw [← hxy]; exact Or.inr hz
        exact hz'.resolve_right (fun he' => disjoint_left.mp hd' (hex he') hz)
    rw [heq]
    exact hy
  have hsub : Eᶜ ⊆ A ∪ B := by rw [hu]; exact subset_union_right
  rcases IsPreconnected.subset_or_subset ha hb hd hsub hc.isPreconnected with h | h
  · exact hside A B hac hbc hd hu h
  · exact hside B A hbc hac hd.symm ((union_comm _ _).trans hu) h

/-- The omitted set has connected, nonempty interior. -/
theorem cw_omitted_connected (hf : CWRegular F.φ) : IsConnected (interior E) := by
  obtain ⟨γ, hc, hp, hi, he⟩ := cw_frontier_periodic F hf
  obtain ⟨A, B, ha, hac, hb, hbc, hd, hu⟩ := jordan_curve_periodic_two_regions hc hp hi
  rw [he] at hu
  exact cw_interior_of_partition (cw_omitted_compact F).isClosed
    (cw_exterior_connected F) ha hac hb hbc hd hu

/-- The connected interior is a Jordan complement component. -/
theorem cw_interior_component (he : IsClosed E) (hc : IsConnected (interior E))
    {x : ℂ} (hx : x ∈ interior E) :
    connectedComponentIn (frontier E)ᶜ x = interior E := by
  have hu : (frontier E)ᶜ = interior E ∪ Eᶜ := by
    rw [compl_frontier_eq_union_interior, interior_compl, he.closure_eq]
  have hi : interior E ⊆ (frontier E)ᶜ := by rw [hu]; exact subset_union_left
  apply Subset.antisymm _ (hc.isPreconnected.subset_connectedComponentIn hx hi)
  have hdis : Disjoint (interior E) Eᶜ := disjoint_left.mpr
    fun _ hp hq => hq (interior_subset hp)
  have hsub : connectedComponentIn (frontier E)ᶜ x ⊆ interior E ∪ Eᶜ := by
    rw [← hu]
    exact connectedComponentIn_subset _ _
  rcases IsPreconnected.subset_or_subset isOpen_interior he.isOpen_compl
      hdis hsub isPreconnected_connectedComponentIn with h | h
  · exact h
  · exact False.elim (h (mem_connectedComponentIn (hi hx)) (interior_subset hx))

/-- The Jordan frontier theorem identifies the interior frontier with the full trace. -/
theorem cw_interior_frontier (hf : CWRegular F.φ) :
    frontier (interior E) = frontier E := by
  have hc := cw_omitted_connected F hf
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨y, hy⟩ := (cw_exterior_connected F).nonempty
  obtain ⟨γ, hγ, hp, hi, hr⟩ := cw_frontier_periodic F hf
  have he := (cw_omitted_compact F).isClosed
  have hu : (range γ)ᶜ = interior E ∪ Eᶜ := by
    rw [hr, compl_frontier_eq_union_interior, interior_compl, he.closure_eq]
  have hx' : x ∈ (range γ)ᶜ := by rw [hu]; exact Or.inl hx
  have hy' : y ∈ (range γ)ᶜ := by rw [hu]; exact Or.inr hy
  have hcomp : connectedComponentIn (range γ)ᶜ x = interior E := by
    rw [hr, cw_interior_component he hc hx]
  have hne : connectedComponentIn (range γ)ᶜ y ≠ connectedComponentIn (range γ)ᶜ x := by
    intro h
    have hyc := mem_connectedComponentIn hy'
    rw [h, hcomp] at hyc
    exact hy (interior_subset hyc)
  have hf' := jordan_periodic_component_frontier hγ hp hi hx' hy' hne
  rwa [hcomp, hr] at hf'

/-- The omitted set is exactly the closure of its interior. -/
theorem cw_omitted_filled (hf : CWRegular F.φ) : E = closure (interior E) := by
  apply closed_eq_closure_interior_of_frontier_subset (cw_omitted_compact F).isClosed
  rw [← cw_interior_frontier F hf]
  exact frontier_subset_closure

/-- The omitted interior with its positively oriented arc-length parametrisation. -/
def cwDomain (hf : CWRegular F.φ) : JordanInterior where
  interior := interior E
  length := cwLength F.φ
  curve := cwCurve F.φ
  length_pos := hf.length_pos
  curve_C1 := hf.curve_C1
  tangent_lipschitz := hf.tangent_lipschitz
  unit_speed := hf.unit_speed
  periodic := hf.curve_periodic
  simple := fun _ hs _ ht => hf.curve_simple hs ht
  interior_open := isOpen_interior
  interior_connected := cw_omitted_connected F hf
  interior_bounded := ((cw_omitted_compact F).isBounded.subset interior_subset).exists_norm_le
  boundary_eq := by rw [cw_interior_frontier F hf, cw_omitted_frontier F hf, hf.curve_range]
  outward := by
    intro s
    obtain ⟨δ, hδ, h⟩ := hf.normal_approach (cwPoint_norm F.φ s) 1 zero_lt_one
    refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
    obtain ⟨w, hw, he, _⟩ := h r hr hrδ
    rw [← cw_omitted_filled F hf, hf.normal_eq]
    change F.φ (cwPoint F.φ s) + (r : ℂ) * cwNormal F.φ (cwPoint F.φ s) ∉ E
    rw [← he]
    exact F.bijective.mapsTo hw

end RigidityBubbles
