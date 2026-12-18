module

public import RigidityBubbles.Topology.PuncturedPlaneDomain
public import Mathlib.Topology.Connected.Clopen

/-! Removing a point from a connected open planar domain. -/

@[expose] public section

open Set

namespace RigidityBubbles

/-- If the punctured neighborhood lies in the left side of an open cover, adjoining
the neighborhood to that side extends the cover across the removed point. -/
private theorem subset_left_of_punctured_open_cover {α : Type*} [TopologicalSpace α]
    {U V A B : Set α} {p : α} (hU : IsPreconnected U) (hpU : p ∈ U)
    (hV : IsOpen V) (hpV : p ∈ V) (hA : IsOpen A) (hB : IsOpen B)
    (hpB : p ∉ B) (hAB : Disjoint A B) (hcover : U \ {p} ⊆ A ∪ B)
    (hlocal : V \ {p} ⊆ A) : U \ {p} ⊆ A := by
  have hdis : Disjoint (A ∪ V) B := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxB
    rcases hx with hxA | hxV
    · exact (Set.disjoint_left.mp hAB) hxA hxB
    · have hxp : x ∉ ({p} : Set α) := by
        intro hx
        have hx' : x = p := Set.mem_singleton_iff.mp hx
        exact hpB (hx' ▸ hxB)
      exact (Set.disjoint_left.mp hAB) (hlocal ⟨hxV, hxp⟩) hxB
  have hcover' : U ⊆ (A ∪ V) ∪ B := by
    intro x hx
    by_cases hxp : x = p
    · subst x
      exact Or.inl (Or.inr hpV)
    · have hx' : x ∈ U \ {p} := ⟨hx, fun h => hxp (Set.mem_singleton_iff.mp h)⟩
      rcases hcover hx' with hxA | hxB
      · exact Or.inl (Or.inl hxA)
      · exact Or.inr hxB
  rcases IsPreconnected.subset_or_subset (hA.union hV) hB hdis hcover' hU with hleft | hright
  · intro x hx
    rcases hleft hx.1 with hxA | hxV
    · exact hxA
    · exact hlocal ⟨hxV, hx.2⟩
  · exact (hpB (hright hpU)).elim

/-- One connected punctured open neighborhood suffices to remove a point from a
connected open set in a `T₁` space. -/
theorem isConnected_sdiff_singleton_of_open_punctured_neighborhood {α : Type*}
    [TopologicalSpace α] [T1Space α] {U V : Set α} {p : α}
    (hUo : IsOpen U) (hU : IsConnected U) (hpU : p ∈ U)
    (hVo : IsOpen V) (hpV : p ∈ V) (hVU : V ⊆ U)
    (hVc : IsConnected (V \ {p})) : IsConnected (U \ {p}) := by
  have hsub : V \ {p} ⊆ U \ {p} := by
    intro x hx
    exact ⟨hVU hx.1, hx.2⟩
  have hDo : IsOpen (U \ {p}) := hUo.sdiff isClosed_singleton
  refine ⟨hVc.nonempty.mono hsub, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro A B hAo hBo hcover hdis
  let L := (U \ {p}) ∩ A
  let R := (U \ {p}) ∩ B
  have hLo : IsOpen L := hDo.inter hAo
  have hRo : IsOpen R := hDo.inter hBo
  have hpL : p ∉ L := fun h => h.1.2 (Set.mem_singleton p)
  have hpR : p ∉ R := fun h => h.1.2 (Set.mem_singleton p)
  have hLR : Disjoint L R := by
    refine Set.disjoint_left.mpr ?_
    intro x hxL hxR
    have hx : x ∈ (U \ {p}) ∩ (A ∩ B) := ⟨hxL.1, hxL.2, hxR.2⟩
    rw [hdis] at hx
    exact (Set.mem_empty_iff_false x).mp hx
  have hcov : U \ {p} ⊆ L ∪ R := by
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact Or.inl ⟨hx, hxA⟩
    · exact Or.inr ⟨hx, hxB⟩
  rcases IsPreconnected.subset_or_subset hLo hRo hLR (hsub.trans hcov) hVc.isPreconnected with
    hleft | hright
  · left
    have h := subset_left_of_punctured_open_cover hU.isPreconnected hpU hVo hpV
      hLo hRo hpR hLR hcov hleft
    intro x hx
    exact (h hx).2
  · right
    have hcov' : U \ {p} ⊆ R ∪ L := by rwa [Set.union_comm]
    have h := subset_left_of_punctured_open_cover hU.isPreconnected hpU hVo hpV
      hRo hLo hpL hLR.symm hcov' hright
    intro x hx
    exact (h hx).2

/-- Removing any point of an open connected subset of the complex plane leaves
a connected set. -/
theorem punctured_complex_domain_isConnected {U : Set ℂ} {p : ℂ}
    (hUo : IsOpen U) (hU : IsConnected U) (hp : p ∈ U) : IsConnected (U \ {p}) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo p hp
  exact isConnected_sdiff_singleton_of_open_punctured_neighborhood hUo hU hp
    Metric.isOpen_ball (Metric.mem_ball_self hr) hball
    (punctured_complex_ball_pathConnected p hr).isConnected

end RigidityBubbles
