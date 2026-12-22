module

public import RigidityBubbles.Conformal.ExteriorEllipseTopology
public import RigidityBubbles.Topology.JordanFrontier
public import RigidityBubbles.Topology.JordanSeparation

/-! # The bounded and the unbounded component of a Jordan curve -/

@[expose] public section

open Set

namespace RigidityBubbles

/-- The complement of a Jordan curve consists of a bounded and an unbounded region. The
curve is the frontier of both. -/
theorem jordan_curve_bounded_unbounded {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hperiod : ∀ t, γ (t + 1) = γ t) (hinj : InjOn γ (Ico 0 1)) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsConnected A ∧ IsOpen B ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (range γ)ᶜ ∧ (∃ R : ℝ, 0 < R ∧ {w | R < ‖w‖} ⊆ A) ∧
      Bornology.IsBounded B ∧ frontier A = range γ ∧ frontier B = range γ := by
  obtain ⟨A, B, hA, hAc, hB, hBc, hd, hu⟩ := jordan_curve_periodic_two_regions hγ hperiod hinj
  have hcomp : IsCompact (range γ) :=
    Function.Periodic.compact_of_continuous (show Function.Periodic γ 1 from hperiod)
      one_ne_zero hγ
  obtain ⟨R, hR, hsub⟩ := hcomp.isBounded.subset_closedBall_lt 0 0
  -- A region is a connected component of the complement.
  have hcomponent {X Y : Set ℂ} (hX : IsOpen X) (hXc : IsConnected X) (hY : IsOpen Y)
      (hXY : Disjoint X Y) (hXu : X ∪ Y = (range γ)ᶜ) {x : ℂ} (hx : x ∈ X) :
      connectedComponentIn (range γ)ᶜ x = X := by
    have hxm : x ∈ (range γ)ᶜ := hXu ▸ Or.inl hx
    refine Subset.antisymm ?_ (hXc.isPreconnected.subset_connectedComponentIn hx
      (hXu ▸ subset_union_left))
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hX hY hXY
      (hXu ▸ connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hxm, hx⟩
  have hfrontier {X Y : Set ℂ} (hX : IsOpen X) (hXc : IsConnected X) (hY : IsOpen Y)
      (hYc : IsConnected Y) (hXY : Disjoint X Y) (hXu : X ∪ Y = (range γ)ᶜ) :
      frontier X = range γ := by
    obtain ⟨x, hx⟩ := hXc.nonempty
    obtain ⟨y, hy⟩ := hYc.nonempty
    have hcx := hcomponent hX hXc hY hXY hXu hx
    have hcy := hcomponent hY hYc hX hXY.symm ((union_comm _ _).trans hXu) hy
    have h := jordan_periodic_component_frontier hγ hperiod hinj (x := x) (y := y)
      (hXu ▸ Or.inl hx) (hXu ▸ Or.inr hy) (by
        rw [hcx, hcy]
        rintro rfl
        exact disjoint_left.1 hXY hx hx)
    rwa [hcx] at h
  have hfar : {w : ℂ | R < ‖w‖} ⊆ A ∪ B := by
    intro w hw
    rw [hu]
    exact fun h => (not_lt_of_ge (mem_closedBall_zero_iff.1 (hsub h))) hw
  have hfarc : IsPreconnected {w : ℂ | R < ‖w‖} := by
    have h := complex_isPreconnected_compl_closedBall hR.le
    convert h using 1
    ext w
    simp
  have hfar0 : (((R + 1 : ℝ) : ℂ)) ∈ {w : ℂ | R < ‖w‖} := by
    simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    linarith
  have hbdd {X Y : Set ℂ} (hXY : Disjoint X Y) (h : {w : ℂ | R < ‖w‖} ⊆ X) :
      Bornology.IsBounded Y := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 fun hlt => disjoint_left.1 hXY (h hlt) hw
  rcases hfarc.subset_or_subset hA hB hd hfar with h | h
  · exact ⟨A, B, hA, hAc, hB, hBc, hd, hu, ⟨R, hR, h⟩, hbdd hd h,
      hfrontier hA hAc hB hBc hd hu,
      hfrontier hB hBc hA hAc hd.symm ((union_comm _ _).trans hu)⟩
  · exact ⟨B, A, hB, hBc, hA, hAc, hd.symm, (union_comm _ _).trans hu, ⟨R, hR, h⟩,
      hbdd hd.symm h, hfrontier hB hBc hA hAc hd.symm ((union_comm _ _).trans hu),
      hfrontier hA hAc hB hBc hd hu⟩

end RigidityBubbles
