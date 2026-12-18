module

public import RigidityBubbles.Topology.JordanSeparation
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Thickening

/-! Connected complements cannot enter a bounded side of a separating curve. -/

@[expose] public section

open Set

namespace RigidityBubbles

/-- If a curve is contained in a bounded set with connected complement, then
any complementary region opposite an unbounded region lies in that set. -/
theorem bounded_set_contains_region_of_unbounded_other
    {U C A B : Set ℂ} (hUC : C ⊆ U)
    (hU : Bornology.IsBounded U) (hconn : IsConnected Uᶜ)
    (hA : IsOpen A) (hB : IsOpen B) (hdis : Disjoint A B)
    (hcover : A ∪ B = Cᶜ) (hBu : ¬ Bornology.IsBounded B) : A ⊆ U := by
  have hnot : ¬ B ⊆ U := fun hsub => hBu (hU.subset hsub)
  obtain ⟨b, hbB, hbU⟩ := Set.not_subset.mp hnot
  have hcomp : Uᶜ ⊆ A ∪ B := by
    rw [hcover]
    exact Set.compl_subset_compl.mpr hUC
  have hsides := hconn.isPreconnected.subset_or_subset hA hB hdis hcomp
  have hsideB : Uᶜ ⊆ B := by
    rcases hsides with hsideA | hsideB
    · exfalso
      exact (Set.disjoint_left.mp hdis) (hsideA hbU) hbB
    · exact hsideB
  intro z hzA
  by_contra hzU
  exact (Set.disjoint_left.mp hdis) hzA (hsideB hzU)

/-- A continuous loop in an open set has uniform positive clearance: any
point sufficiently close to some point of the loop remains in the set. -/
theorem compact_range_uniform_clearance {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : X → ℂ} {U : Set ℂ} (hf : Continuous f)
    (hU : IsOpen U) (hsub : Set.range f ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, Metric.ball (f x) ε ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range hf).exists_thickening_subset_open hU hsub
  refine ⟨ε, hε, fun x => ?_⟩
  exact (Metric.ball_subset_thickening (Set.mem_range_self x) ε).trans hεU

end RigidityBubbles

#print axioms RigidityBubbles.bounded_set_contains_region_of_unbounded_other

#print axioms RigidityBubbles.compact_range_uniform_clearance
